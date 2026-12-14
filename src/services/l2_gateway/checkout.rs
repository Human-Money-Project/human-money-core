use super::*;

/// Collects one verified [`EquivocationProof`] per server `LockPubKey` that equivocated on
/// any `(bucket, slot)` in `receipts` (two validly signed `FirstWrite` claims committing
/// distinct `(child_lock, entry_hash)`), running in O(R) time via keyed grouping.
pub fn collect_equivocation_proofs(receipts: &[LockReceipt]) -> Vec<EquivocationProof> {
    type EquivocationSlotKey = (LockPubKey, [u8; 32], [u8; 32]);
    let mut first_by_key: std::collections::HashMap<EquivocationSlotKey, &LockReceipt> =
        std::collections::HashMap::new();
    let mut seen_pubs = std::collections::HashSet::new();
    let mut proofs = Vec::new();
    for r in receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || seen_pubs.contains(&r.lock_pub)
            || !r.verify_signature()
        {
            continue;
        }
        let key = (r.lock_pub, r.bucket, r.slot);
        match first_by_key.get(&key) {
            None => {
                first_by_key.insert(key, r);
            }
            Some(prev) => {
                if prev.child_lock == r.child_lock && prev.entry_hash == r.entry_hash {
                    continue;
                }
                let proof = EquivocationProof {
                    receipt_a: (*prev).clone(),
                    receipt_b: r.clone(),
                };
                if proof.verify().is_ok() {
                    seen_pubs.insert(r.lock_pub);
                    proofs.push(proof);
                }
            }
        }
    }
    proofs
}

/// Bucket-scoped O(R) equivocation proof collector for a specific `anchor_id` (`#2`).
/// Only considers receipts whose `bucket == derive_bucket(anchor_id, &r.lock_pub)`.
pub fn collect_equivocation_proofs_for_anchor(
    anchor_id: &[u8; 32],
    receipts: &[LockReceipt],
) -> Vec<EquivocationProof> {
    let scoped: Vec<LockReceipt> = receipts
        .iter()
        .filter(|r| r.bucket == derive_bucket(anchor_id, &r.lock_pub))
        .cloned()
        .collect();
    collect_equivocation_proofs(&scoped)
}

/// Returns the set of all server `LockPubKey`s that equivocated on any `(bucket, slot, manifest_revision)`
/// in `receipts` (two validly signed `FirstWrite` claims committing distinct `(child_lock, entry_hash)`),
/// running in O(R) time via keyed grouping (`#2a`).
pub fn detect_all_equivocations(receipts: &[LockReceipt]) -> std::collections::HashSet<LockPubKey> {
    collect_equivocation_proofs(receipts)
        .into_iter()
        .map(|p| p.receipt_a.lock_pub)
        .collect()
}

/// Bucket-scoped O(R) equivocation detection for a specific `anchor_id` (`#2a`).
/// Only considers receipts whose `bucket == derive_bucket(anchor_id, &r.lock_pub)`.
pub fn detect_equivocations_for_anchor(
    anchor_id: &[u8; 32],
    receipts: &[LockReceipt],
) -> std::collections::HashSet<LockPubKey> {
    collect_equivocation_proofs_for_anchor(anchor_id, receipts)
        .into_iter()
        .map(|p| p.receipt_a.lock_pub)
        .collect()
}

/// Checks whether local hop `hop_index` of `voucher` matches a concrete L2 lock claim
/// `(child_lock, entry_hash)` using locally cached `causal_outputs`.
pub fn local_hop_matches_lock_claim(
    voucher: &Voucher,
    hop_index: usize,
    causal_outputs: &BTreeMap<String, CausalOutputProof>,
    init_mig_sig: Option<[u8; 64]>,
    claimed_child_lock: &[u8; 32],
    claimed_entry_hash: &[u8; 32],
) -> bool {
    let Some(hop_tx) = voucher.transactions.get(hop_index) else {
        return false;
    };
    let Ok(local_t_id) = crypto::decode_bs58_fixed::<32>(&hop_tx.t_id, "hop.t_id") else {
        return false;
    };
    if local_t_id != *claimed_child_lock {
        return false;
    }
    compute_expected_hop_lock(voucher, hop_index, causal_outputs, init_mig_sig)
        .is_ok_and(|exp| exp.expected_entry_hash == *claimed_entry_hash)
}

/// Checks whether local hop `hop_index` of `voucher` matches a winning 701-byte L2 `LockEntry`
/// (`#8a`/`#8b`), including an uncached fallback comparing the deterministic AEAD payload directly.
pub fn local_hop_matches_l2_entry(
    voucher: &Voucher,
    hop_index: usize,
    causal_outputs: &BTreeMap<String, CausalOutputProof>,
    init_mig_sig: Option<[u8; 64]>,
    entry: &LockEntry,
) -> bool {
    let Ok(entry_eh) = entry.entry_hash() else {
        return false;
    };
    let Some(hop_tx) = voucher.transactions.get(hop_index) else {
        return false;
    };
    let Ok(local_t_id) = crypto::decode_bs58_fixed::<32>(&hop_tx.t_id, "hop.t_id") else {
        return false;
    };
    if local_t_id != entry.child_lock {
        return false;
    }
    if causal_outputs.contains_key(&hop_tx.t_id) && (hop_index > 0 || init_mig_sig.is_some()) {
        return compute_expected_hop_lock(voucher, hop_index, causal_outputs, init_mig_sig)
            .is_ok_and(|exp| {
                exp.slot == entry.slot
                    && exp.child_lock == entry.child_lock
                    && exp.expected_entry_hash == entry_eh
            });
    }
    let Some(anchor_id) = voucher.layer2_anchor else {
        return false;
    };
    let causal = entry.causal_proof(anchor_id);
    if let Some(cached_causal) = causal_outputs.get(&hop_tx.t_id)
        && *cached_causal != causal
    {
        return false;
    }
    if crate::services::l2_causality::validate_output_proof(voucher, hop_tx, &causal).is_err() {
        return false;
    }
    if hop_index == 0 {
        if let Some(rms) = init_mig_sig {
            if entry.root_mig_sig != Some(rms) {
                return false;
            }
        } else if entry.root_mig_sig.is_none() {
            return false;
        }
    } else if entry.root_mig_sig.is_some() {
        return false;
    }
    encrypt_hop_payload_for_tx(voucher, hop_index, &anchor_id)
        .is_ok_and(|local_payload| local_payload == entry.encrypted_payload)
}

/// Scans `receipts` for two validly signed `FirstWrite` claims by the same `lock_pub` on the
/// same `(bucket, slot)` committing distinct `(child_lock, entry_hash)` values.
pub fn detect_equivocation(receipts: &[LockReceipt]) -> Option<EquivocationProof> {
    for i in 0..receipts.len() {
        let a = &receipts[i];
        if a.kind != LockReceiptKind::FirstWrite || !a.verify_signature() {
            continue;
        }
        for b in &receipts[i + 1..] {
            if b.kind != LockReceiptKind::FirstWrite
                || b.lock_pub != a.lock_pub
                || b.bucket != a.bucket
                || b.slot != a.slot
                || (b.child_lock == a.child_lock && b.entry_hash == a.entry_hash)
            {
                continue;
            }
            let proof = EquivocationProof {
                receipt_a: a.clone(),
                receipt_b: b.clone(),
            };
            if proof.verify().is_ok() {
                return Some(proof);
            }
        }
    }
    None
}

pub(super) type SlotChildPair = ([u8; 32], [u8; 32]);
pub(super) type HopChildIndex = (
    Vec<SlotChildPair>,
    std::collections::HashMap<[u8; 32], [u8; 32]>,
);

pub(super) fn build_hop_expected_child_map(
    voucher: &Voucher,
    anchor_id: &[u8; 32],
) -> Result<HopChildIndex, String> {
    let mut ordered = Vec::with_capacity(voucher.transactions.len());
    let mut map = std::collections::HashMap::with_capacity(voucher.transactions.len());
    for tx in &voucher.transactions {
        let ds_tag = derive_challenge_tag_bytes(tx)
            .map_err(|_| "failed to derive challenge ds_tag for voucher hop".to_string())?;
        let child_lock = crypto::decode_bs58_fixed::<32>(&tx.t_id, "tx.t_id")
            .map_err(|_| "invalid tx.t_id in voucher chain".to_string())?;
        let slot = derive_slot(anchor_id, &ds_tag);
        ordered.push((slot, child_lock));
        map.insert(slot, child_lock);
    }
    Ok((ordered, map))
}

pub(super) fn filter_verified_receipts(
    receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    hop_expected_child: &std::collections::HashMap<[u8; 32], [u8; 32]>,
) -> Vec<LockReceipt> {
    let expected_pub = manifest.server.lock_pub;
    let expected_bucket = derive_bucket(anchor_id, &expected_pub);
    receipts
        .iter()
        .filter(|r| {
            r.lock_pub == expected_pub
                && r.bucket == expected_bucket
                && hop_expected_child.contains_key(&r.slot)
                && (r.kind != LockReceiptKind::FirstWrite || r.write_seq > 0)
                && r.verify_signature()
        })
        .cloned()
        .collect()
}

/// Single canonical Law-2 chain checkout verifier (`N = 1`, `CORE_STABILITY_SPEC.md` §2.2, #1, #2a, B2).
///
/// Mirrors [`humoco_proto::verify::evaluate_checkout`] across EVERY hop `0..=k`:
/// 1. Invalid manifest, missing retention, same-anchor self-equivocation, `already_finalized_hops`
///    mismatch, or a verified competing `LockEntry` yields `Quarantined` regardless of server trust.
/// 2. Untrusted or excluded server (without any proof above) yields `Yellow` — never `Confirmed` and
///    never uncorroborated `Quarantined` from a bare `ConflictSeen` or mismatched claim.
/// 3. Trusted, non-excluded server: any matching-quarter `ConflictSeen` or mismatched `FirstWrite`
///    yields `Quarantined`; wrong `retain_until_quarter` yields `Yellow`; otherwise all hops `0..=k`
///    having a matching `FirstWrite` (and matching `expected_recipient_nonce` on target hop `k`) yields
///    `L2ProcessingOutcome::Confirmed { receipts }`.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_voucher_chain_checkout(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    expected_hops: &[ExpectedHopLock],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    expected_recipient_nonce: &[u8; 32],
    receipts: &[LockReceipt],
    competing_entries: &[LockEntry],
    policy: CheckoutTrustPolicy<'_>,
) -> L2ProcessingOutcome {
    evaluate_voucher_chain_checkout_with_nonce(
        voucher,
        manifest,
        expected_hops,
        already_finalized_hops,
        Some(expected_recipient_nonce),
        receipts,
        competing_entries,
        policy,
        None,
    )
    .0
}

/// Variant of [`evaluate_voucher_chain_checkout`] accepting caller-supplied bucket-scoped
/// equivocating server keys (`#2a`) discovered on sibling receipts in the same bundle.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_voucher_chain_checkout_with_excluded(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    expected_hops: &[ExpectedHopLock],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    expected_recipient_nonce: &[u8; 32],
    receipts: &[LockReceipt],
    competing_entries: &[LockEntry],
    policy: CheckoutTrustPolicy<'_>,
    extra_excluded_pubs: Option<&std::collections::HashSet<LockPubKey>>,
) -> L2ProcessingOutcome {
    evaluate_voucher_chain_checkout_with_nonce(
        voucher,
        manifest,
        expected_hops,
        already_finalized_hops,
        Some(expected_recipient_nonce),
        receipts,
        competing_entries,
        policy,
        extra_excluded_pubs,
    )
    .0
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_voucher_chain_checkout_with_nonce(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    expected_hops: &[ExpectedHopLock],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    expected_recipient_nonce: Option<&[u8; 32]>,
    receipts: &[LockReceipt],
    competing_entries: &[LockEntry],
    policy: CheckoutTrustPolicy<'_>,
    extra_excluded_pubs: Option<&std::collections::HashSet<LockPubKey>>,
) -> (L2ProcessingOutcome, Option<usize>) {
    let Some(anchor_id) = voucher.layer2_anchor else {
        return (L2ProcessingOutcome::OfflineOnly, None);
    };
    if let Err(err) = validate_external_manifest(&anchor_id, manifest, Some(voucher)) {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: err.to_string(),
            },
            None,
        );
    }
    let Some(init_del_str) = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
    else {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "init transaction missing deletable_at".to_string(),
            },
            None,
        );
    };
    let Ok(init_del_ms) = crate::services::utils::parse_timestamp_ms(init_del_str) else {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "invalid init.deletable_at timestamp".to_string(),
            },
            None,
        );
    };
    if expected_recipient_nonce.is_some_and(|n| *n == [0u8; 32]) {
        return (
            L2ProcessingOutcome::Yellow {
                reason: "missing non-zero recipient_nonce".to_string(),
            },
            None,
        );
    }

    let (ordered_hops, hop_expected_child) = match build_hop_expected_child_map(voucher, &anchor_id)
    {
        Ok(res) => res,
        Err(reason) => return (L2ProcessingOutcome::Quarantined { reason }, None),
    };
    if expected_hops.is_empty() || expected_hops.len() != ordered_hops.len() {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "expected_hops length mismatches voucher transaction chain".to_string(),
            },
            None,
        );
    }
    for (hop, &(exp_slot, exp_child)) in expected_hops.iter().zip(ordered_hops.iter()) {
        if hop.slot != exp_slot || hop.child_lock != exp_child {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: "expected_hops slot/child_lock mismatches voucher transaction chain"
                        .to_string(),
                },
                None,
            );
        }
    }

    let verified_receipts =
        filter_verified_receipts(receipts, manifest, &anchor_id, &hop_expected_child);

    // 1. Trust-independent proofs: Pool-2 mismatches and verified competing 701B LockEntry
    //    conflicts always quarantine regardless of server trust. Server self-equivocation
    //    excludes the lying server (yielding Yellow rather than falsely quarantining honest vouchers).
    let self_equiv_pubs = detect_equivocations_for_anchor(&anchor_id, receipts);
    let empty_excluded = std::collections::HashSet::new();
    if let Some((conflict_hop_idx, _, reason)) = detect_proven_chain_conflict(
        expected_hops,
        manifest,
        init_del_ms,
        &verified_receipts,
        already_finalized_hops,
        false,
        &empty_excluded,
        false,
    ) {
        return (
            L2ProcessingOutcome::Quarantined { reason },
            Some(conflict_hop_idx),
        );
    }

    for (idx, hop) in expected_hops.iter().enumerate() {
        let hop_ds_tag = voucher
            .transactions
            .get(idx)
            .and_then(|tx| derive_challenge_tag_bytes(tx).ok());
        let has_verified_competing_entry = hop_ds_tag.is_some_and(|ds_tag| {
            competing_entries.iter().any(|entry| {
                entry.slot == hop.slot
                    && verify_competing_causal_conflict(
                        &anchor_id,
                        &ds_tag,
                        entry,
                        voucher,
                        Some(&hop.expected_entry_hash),
                        Some(&manifest.creator_root_pub),
                        0,
                    )
                    .is_ok()
            })
        });
        if has_verified_competing_entry {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: "Verified competing LockEntry conflict detected on voucher slot"
                        .to_string(),
                },
                Some(idx),
            );
        }
    }

    // 2. Trust gate (LÜCKE-03 + M1 + caller exclusion of revoked/offender/equivocating keys):
    //    Untrusted/excluded servers without verified competing entries or Pool-2 mismatches
    //    never turn bare ConflictSeen into Red/Quarantined and never turn Confirmed/Green.
    let server_excluded = !self_equiv_pubs.is_empty()
        || extra_excluded_pubs.is_some_and(|extra| extra.contains(&manifest.server.lock_pub));
    if server_excluded || !is_single_server_trusted_for_voucher(voucher, manifest, policy) {
        return (
            L2ProcessingOutcome::Yellow {
                reason: "Pinned Sync Lock server is not locally trusted or is excluded".to_string(),
            },
            None,
        );
    }

    // 3. Trusted server evaluation across all hops 0..=k.
    let target_idx = expected_hops.len() - 1;
    let mut wrong_quarter_seen = false;
    let mut confirmed_receipts: Vec<LockReceipt> = Vec::with_capacity(expected_hops.len());
    let mut missing_hop_reason: Option<String> = None;

    for (idx, hop) in expected_hops.iter().enumerate() {
        let is_target = idx == target_idx;
        let mut hop_receipt: Option<LockReceipt> = None;

        for r in &verified_receipts {
            if r.slot != hop.slot {
                continue;
            }
            if r.retain_until_quarter != manifest.retain_until_quarter
                || !retention_covers(init_del_ms, r.retain_until_quarter)
            {
                wrong_quarter_seen = true;
                continue;
            }
            if r.kind == LockReceiptKind::ConflictSeen
                || r.child_lock != hop.child_lock
                || r.entry_hash != hop.expected_entry_hash
            {
                return (
                    L2ProcessingOutcome::Quarantined {
                        reason:
                            "ConflictSeen or competing FirstWrite from trusted Sync Lock server"
                                .to_string(),
                    },
                    Some(idx),
                );
            }
            if r.recipient_nonce == [0u8; 32] {
                continue;
            }
            let nonce_ok = if is_target {
                match expected_recipient_nonce {
                    Some(exp_nonce) => r.recipient_nonce == *exp_nonce,
                    None => true,
                }
            } else {
                true
            };
            if nonce_ok {
                let replace = hop_receipt
                    .as_ref()
                    .is_none_or(|prev| r.write_seq > prev.write_seq);
                if replace {
                    hop_receipt = Some(r.clone());
                }
            }
        }

        if let Some(r) = hop_receipt {
            confirmed_receipts.push(r);
        } else if missing_hop_reason.is_none() {
            missing_hop_reason = Some(if is_target {
                "Target slot confirmation from pinned Sync Lock server missing or recipient_nonce mismatch"
                    .to_string()
            } else {
                format!("Ancestor hop {idx} confirmation from pinned Sync Lock server missing")
            });
        }
    }

    if wrong_quarter_seen {
        return (
            L2ProcessingOutcome::Yellow {
                reason: "Sync Lock receipt retain_until_quarter does not match manifest/retention"
                    .to_string(),
            },
            None,
        );
    }
    if let Some(reason) = missing_hop_reason {
        return (L2ProcessingOutcome::Yellow { reason }, None);
    }

    // Place target hop receipt first (canonical tip priority) and cap to MAX_LOCK_RECEIPTS_PER_VOUCHER.
    confirmed_receipts.reverse();
    confirmed_receipts.truncate(crate::services::bundle_processor::MAX_LOCK_RECEIPTS_PER_VOUCHER);
    (
        L2ProcessingOutcome::Confirmed {
            receipts: confirmed_receipts,
        },
        None,
    )
}
