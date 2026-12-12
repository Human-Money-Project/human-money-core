use super::*;

/// Deterministic Law-2 expected lock tuple for one hop in a voucher's `0..=k` chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpectedHopLock {
    pub slot: [u8; 32],
    pub child_lock: [u8; 32],
    pub expected_entry_hash: [u8; 32],
}

/// Converts verified `ExpectedHopLock` tuples into `l2_finalized_hops` storage entries.
pub fn expected_hops_to_finalized_map(
    expected_hops: &[ExpectedHopLock],
) -> BTreeMap<String, crate::models::profile::FinalizedHopEntry> {
    expected_hops
        .iter()
        .map(|h| {
            (
                hex::encode(h.slot),
                crate::models::profile::FinalizedHopEntry {
                    child_lock: hex::encode(h.child_lock),
                    entry_hash: hex::encode(h.expected_entry_hash),
                },
            )
        })
        .collect()
}

/// Builds a `LockEntry` with `pow_nonce = 0` (zero PoW cost) and returns its canonical
/// `ExpectedHopLock` `(slot, child_lock, expected_entry_hash)` for hop `tx_index`.
pub fn compute_expected_hop_lock(
    voucher: &Voucher,
    tx_index: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
) -> Result<ExpectedHopLock, VoucherCoreError> {
    let entry = build_hop_lock_entry_inner(voucher, tx_index, outputs, root_mig_sig, None)?;
    let expected_entry_hash = entry.entry_hash().map_err(invalid_l2)?;
    Ok(ExpectedHopLock {
        slot: entry.slot,
        child_lock: entry.child_lock,
        expected_entry_hash,
    })
}

/// Computes canonical `ExpectedHopLock` tuples for EVERY hop `0..=k` of an L2-anchored `Voucher`
/// without solving PoW (`entry_hash` excludes `pow_nonce`).
pub fn compute_voucher_expected_hop_locks(
    voucher: &Voucher,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
) -> Result<Vec<ExpectedHopLock>, VoucherCoreError> {
    if voucher.transactions.is_empty() {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ));
    }
    let mut expected = Vec::with_capacity(voucher.transactions.len());
    for idx in 0..voucher.transactions.len() {
        let rms = if idx == 0 { root_mig_sig } else { None };
        expected.push(compute_expected_hop_lock(voucher, idx, outputs, rms)?);
    }
    Ok(expected)
}

fn build_hop_lock_entry_inner(
    voucher: &Voucher,
    tx_index: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
    solve_pow_base_bits: Option<u32>,
) -> Result<LockEntry, VoucherCoreError> {
    let anchor_id = voucher
        .layer2_anchor
        .ok_or_else(|| invalid_l2("cannot build Sync Lock entry for offline N=0 voucher"))?;
    let tx = voucher
        .transactions
        .get(tx_index)
        .ok_or_else(|| invalid_l2("hop transaction index out of range"))?;

    let causal = outputs
        .get(&tx.t_id)
        .ok_or_else(|| invalid_l2(format!("missing CausalOutputProof for hop '{}'", tx.t_id)))?;
    crate::services::l2_causality::validate_output_proof(voucher, tx, causal)?;
    if causal.anchor_id != anchor_id {
        return Err(invalid_l2(
            "CausalOutputProof anchor_id mismatches voucher.layer2_anchor",
        ));
    }

    if causal.depth == 0 && root_mig_sig.is_none() {
        return Err(invalid_l2(
            "depth == 0 LockEntry requires creator root_mig_sig",
        ));
    }
    if causal.depth > 0 && root_mig_sig.is_some() {
        return Err(invalid_l2(
            "depth >= 1 LockEntry must not carry root_mig_sig",
        ));
    }

    let encrypted_payload = encrypt_hop_payload_for_tx(voucher, tx_index, &anchor_id)?;
    if humoco_proto::hash_encrypted_payload(&encrypted_payload) != causal.encrypted_payload_hash {
        return Err(invalid_l2(
            "CausalOutputProof encrypted_payload_hash mismatches deterministic hop payload",
        ));
    }

    let pow_nonce = match solve_pow_base_bits {
        Some(pow_base_bits) => {
            let req_bits = required_lock_pow_bits(pow_base_bits, causal.depth);
            solve_lock_pow(
                &causal.slot,
                &causal.child_lock,
                causal.depth,
                req_bits,
                0,
                MAX_CLIENT_POW_ITERS,
            )
            .ok_or_else(|| invalid_l2("failed to solve LockEntry proof-of-work within bound"))?
        }
        None => 0,
    };

    let entry = LockEntry {
        slot: causal.slot,
        parent_slot: causal.parent_slot,
        output_branch: causal.output_branch,
        depth: causal.depth,
        child_lock: causal.child_lock,
        sender_pubkey: causal.sender_pubkey,
        receiver_pubkey_hash: causal.receiver_pubkey_hash,
        change_pubkey_hash: causal.change_pubkey_hash,
        causal_sig: causal.causal_sig,
        root_mig_sig,
        encrypted_payload,
        pow_nonce,
    };
    let _ = entry.to_wire_bytes().map_err(invalid_l2)?;
    Ok(entry)
}

/// Builds a canonical 701-byte `LockEntry` for hop `tx_index` inside an L2-anchored `Voucher`.
pub fn build_hop_lock_entry(
    voucher: &Voucher,
    tx_index: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
    pow_base_bits: u32,
) -> Result<LockEntry, VoucherCoreError> {
    build_hop_lock_entry_inner(
        voucher,
        tx_index,
        outputs,
        root_mig_sig,
        Some(pow_base_bits),
    )
}

/// Builds an ordered Sync Lock batch for hops `first_unconfirmed_depth..=k` (`SPEC.md` §6.6).
/// Under Law 2 / B2, production callers ALWAYS start at hop `0` (`0..=k`) and chunk sequentially
/// in `<= 64`-entry waves via [`build_per_server_chunked_batch_requests`] or
/// [`build_chunked_committee_batch_requests`].
pub fn build_voucher_lock_batch(
    voucher: &Voucher,
    first_unconfirmed_depth: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
    pow_base_bits: u32,
) -> Result<Vec<LockEntry>, VoucherCoreError> {
    if voucher.transactions.is_empty() {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ));
    }
    if first_unconfirmed_depth >= voucher.transactions.len() {
        return Err(invalid_l2(
            "first_unconfirmed_depth exceeds transaction chain length",
        ));
    }
    let mut entries = Vec::with_capacity(voucher.transactions.len() - first_unconfirmed_depth);
    for idx in first_unconfirmed_depth..voucher.transactions.len() {
        let rms = if idx == 0 { root_mig_sig } else { None };
        entries.push(build_hop_lock_entry(
            voucher,
            idx,
            outputs,
            rms,
            pow_base_bits,
        )?);
    }
    Ok(entries)
}

/// Validates and merges distinct `FirstWrite` server receipts into `target` `QuorumCertificate`s
/// per `(slot, child_lock, manifest_revision)` up to `committee.members.len()`.
/// Promotes any group reaching `>= committee.threshold` into a verified `QuorumCertificate`
/// (capped at `max_certs`).
pub fn merge_quorum_certificates(
    target: &mut Vec<QuorumCertificate>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
) -> Result<bool, VoucherCoreError> {
    merge_quorum_certificates_inner(
        target,
        incoming_receipts,
        manifest,
        anchor_id,
        allowed_slots,
        max_certs,
        true,
    )
}

/// Merges receipts already verified as part of `QuorumCertificate::verify_for_manifest`,
/// avoiding redundant Ed25519 verifications across callers.
pub(crate) fn merge_preverified_quorum_certificates(
    target: &mut Vec<QuorumCertificate>,
    incoming_qcs: &[QuorumCertificate],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
) -> Result<bool, VoucherCoreError> {
    let mut receipts_to_merge: Vec<LockReceipt> = Vec::new();
    for qc in incoming_qcs {
        if let Some(slots) = allowed_slots
            && !slots.contains(&qc.slot)
        {
            continue;
        }
        receipts_to_merge.extend(qc.receipts.iter().cloned());
    }
    if receipts_to_merge.is_empty() {
        return Ok(false);
    }
    merge_quorum_certificates_inner(
        target,
        &receipts_to_merge,
        manifest,
        anchor_id,
        allowed_slots,
        max_certs,
        false,
    )
}

fn merge_quorum_certificates_inner(
    target: &mut Vec<QuorumCertificate>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
    verify_receipt_sigs: bool,
) -> Result<bool, VoucherCoreError> {
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if humoco_proto::decode_quarter(manifest.retain_until_quarter).is_err() {
        return Err(invalid_l2("invalid retain_until_quarter in AnchorManifest"));
    }
    let committee = manifest.committee().map_err(invalid_l2)?;
    committee.validate().map_err(invalid_l2)?;
    let threshold = usize::from(committee.threshold);
    let mut changed = false;

    type QcMergeGroupKey = ([u8; 32], [u8; 32], [u8; 32]);
    let mut grouped: BTreeMap<QcMergeGroupKey, Vec<LockReceipt>> = BTreeMap::new();
    for r in incoming_receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || r.write_seq == 0
            || r.recipient_nonce == [0u8; 32]
            || r.retain_until_quarter != manifest.retain_until_quarter
            || r.bucket != derive_bucket(anchor_id, &r.lock_pub)
        {
            continue;
        }
        if let Some(slots) = allowed_slots
            && !slots.contains(&r.slot)
        {
            continue;
        }
        grouped
            .entry((r.slot, r.child_lock, r.entry_hash))
            .or_default()
            .push(r.clone());
    }

    // Per-server equivocation exclusion: exclude any server that signed conflicting FirstWrite
    // claims on the same slot rather than aborting the whole QC, while still failing BEFORE
    // mutating `target` if competing quorums (`quorum_groups > 1`) exist.
    let mut receipts_by_slot: BTreeMap<[u8; 32], Vec<LockReceipt>> = BTreeMap::new();
    let mut verified_groups: Vec<(QcMergeGroupKey, Vec<LockReceipt>)> =
        Vec::with_capacity(grouped.len());
    for ((slot, child_lock, entry_hash), rs) in grouped {
        let mut valid_rs: Vec<LockReceipt> = Vec::new();
        let mut seen_pubs = std::collections::HashSet::new();
        for r in rs {
            if !committee.contains(&r.lock_pub) || (verify_receipt_sigs && !r.verify_signature()) {
                continue;
            }
            if !seen_pubs.insert(r.lock_pub) {
                continue;
            }
            valid_rs.push(r);
        }
        if valid_rs.is_empty() {
            continue;
        }
        receipts_by_slot
            .entry(slot)
            .or_default()
            .extend(valid_rs.iter().cloned());
        verified_groups.push(((slot, child_lock, entry_hash), valid_rs));
    }
    let mut excluded_by_slot: std::collections::HashSet<([u8; 32], LockPubKey)> =
        std::collections::HashSet::new();
    for (slot, mut combined) in receipts_by_slot {
        for existing_qc in target.iter() {
            if existing_qc.slot == slot {
                combined.extend(existing_qc.receipts.iter().cloned());
            }
        }
        for eq_pub in detect_all_equivocations(&combined) {
            excluded_by_slot.insert((slot, eq_pub));
        }
        let mut by_branch: std::collections::HashMap<
            ([u8; 32], [u8; 32]),
            std::collections::HashSet<LockPubKey>,
        > = std::collections::HashMap::new();
        for r in &combined {
            by_branch
                .entry((r.child_lock, r.entry_hash))
                .or_default()
                .insert(r.lock_pub);
        }
        let quorum_groups = by_branch
            .values()
            .filter(|pubs| pubs.len() >= threshold)
            .count();
        if quorum_groups > 1 {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(format!(
                    "Conflicting L2 quorum certificates on slot {}",
                    hex::encode(slot),
                )),
            ));
        }
    }
    for ((slot, _, _), rs) in &mut verified_groups {
        rs.retain(|r| !excluded_by_slot.contains(&(*slot, r.lock_pub)));
    }
    verified_groups.retain(|(_, rs)| !rs.is_empty());

    // Strip excluded equivocating server receipts symmetrically from existing `target` QCs.
    if !excluded_by_slot.is_empty() {
        for existing_qc in target.iter_mut() {
            let before_len = existing_qc.receipts.len();
            existing_qc
                .receipts
                .retain(|r| !excluded_by_slot.contains(&(existing_qc.slot, r.lock_pub)));
            if existing_qc.receipts.len() != before_len {
                changed = true;
            }
        }
        target.retain(|qc| qc.receipts.len() >= threshold);
    }

    for ((slot, child_lock, entry_hash), valid_rs) in verified_groups {
        if let Some(existing_idx) = target
            .iter()
            .position(|qc| qc.slot == slot && qc.child_lock == child_lock)
        {
            let existing_eh = target[existing_idx].receipts.first().map(|r| r.entry_hash);
            if existing_eh == Some(entry_hash) {
                let mut existing_pubs: std::collections::HashSet<LockPubKey> = target[existing_idx]
                    .receipts
                    .iter()
                    .map(|r| r.lock_pub)
                    .collect();
                for r in valid_rs {
                    if target[existing_idx].receipts.len() >= committee.members.len() {
                        break;
                    }
                    if existing_pubs.insert(r.lock_pub) {
                        target[existing_idx].receipts.push(r);
                        changed = true;
                    }
                }
            } else if valid_rs.len() >= threshold {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::SecurityViolation(format!(
                        "Conflicting L2 entry_hash quorum on slot {}",
                        hex::encode(slot),
                    )),
                ));
            } else {
                log::warn!(
                    "merge_quorum_certificates: ignoring sub-quorum receipt with mismatched entry_hash on slot {:?}",
                    hex::encode(slot),
                );
            }
        } else if valid_rs.len() >= threshold && target.len() < max_certs {
            target.push(QuorumCertificate {
                slot,
                child_lock,
                receipts: valid_rs,
            });
            changed = true;
        }
    }

    Ok(changed)
}

/// Validates verified `QuorumCertificate`s against `manifest` and merges their `FirstWrite`
/// receipts cleanly into `target` (never dropping extra server receipts for an existing slot).
pub fn merge_existing_quorum_certificates(
    target: &mut Vec<QuorumCertificate>,
    incoming_qcs: &[QuorumCertificate],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
) -> Result<bool, VoucherCoreError> {
    let mut receipts_to_merge: Vec<LockReceipt> = Vec::new();
    for qc in incoming_qcs {
        if let Some(slots) = allowed_slots
            && !slots.contains(&qc.slot)
        {
            continue;
        }
        if qc.verify_against_manifest(manifest, anchor_id).is_err() {
            continue;
        }
        receipts_to_merge.extend(qc.receipts.iter().cloned());
    }
    if receipts_to_merge.is_empty() {
        return Ok(false);
    }
    merge_quorum_certificates_inner(
        target,
        &receipts_to_merge,
        manifest,
        anchor_id,
        allowed_slots,
        max_certs,
        false,
    )
}
