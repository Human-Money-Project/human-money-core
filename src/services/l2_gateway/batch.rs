use super::*;

/// Returns `true` iff `voucher`'s terminal transaction is a `redeem` addressed to the voucher
/// creator matching `recipient_user_id` (works for Public, Flexible, and Stealth/`anonymous`).
pub fn is_creator_redeem_for_recipient(voucher: &Voucher, recipient_user_id: &str) -> bool {
    voucher
        .transactions
        .last()
        .is_some_and(|tx| tx.t_type == "redeem")
        && voucher.is_to_creator(recipient_user_id)
}

/// Returns `true` iff `voucher` is eligible for post-expiry settlement / L2 verification when
/// received by `recipient_user_id`: either a creator courtesy `redeem`, OR a timely guarantor
/// `claim` (full or partial, `transactions.len() >= 3`, `last_tx.t_time < valid_until`) addressed
/// to a guarantor matching `recipient_user_id` (`#4`).
pub fn is_post_expiry_settlement_eligible_for_recipient(
    voucher: &Voucher,
    recipient_user_id: &str,
) -> bool {
    if is_creator_redeem_for_recipient(voucher, recipient_user_id) {
        return true;
    }
    voucher.transactions.len() >= 3
        && voucher
            .transactions
            .last()
            .is_some_and(|tx| tx.t_type == "claim" && !voucher.is_expired(Some(&tx.t_time)))
        && voucher.is_guarantor_user_id(recipient_user_id)
}

/// Authoritative Layer-2 bucket retention cutoff in UTC milliseconds
/// (`bucket_purge_after_secs(manifest.retain_until_quarter) * 1000`), matching Sync Lock server
/// `410 retention_expired` windows. Falls back to `init.deletable_at` when no manifest exists.
pub fn l2_retention_deadline_ms(
    voucher: &Voucher,
    manifest: Option<&AnchorManifest>,
) -> Result<u64, VoucherCoreError> {
    if let Some(m) = manifest {
        let purge_secs =
            humoco_proto::bucket_purge_after_secs(m.retain_until_quarter).map_err(invalid_l2)?;
        return Ok(purge_secs.saturating_mul(1_000));
    }
    let init_del = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
        .ok_or_else(|| invalid_l2("init transaction missing deletable_at"))?;
    crate::services::utils::parse_timestamp_ms(init_del)
}

/// Computes the L2/checkout deadline in UTC milliseconds for `voucher` when received by
/// `recipient_user_id`: extends past `voucher.valid_until` (up to `min(retention, 180d courtesy)`)
/// strictly ONLY for L2-anchored post-expiry settlements (creator courtesy `redeem`s and timely
/// guarantor `claim`s so manual `force_accept` retains online L2 verification across the 180d window).
pub fn compute_l2_deadline_ms(
    voucher: &Voucher,
    recipient_user_id: &str,
    manifest: Option<&AnchorManifest>,
) -> Result<u64, VoucherCoreError> {
    let valid_until_ms = crate::services::utils::parse_timestamp_ms(&voucher.valid_until)?;
    if is_post_expiry_settlement_eligible_for_recipient(voucher, recipient_user_id)
        && voucher.layer2_anchor.is_some()
        && manifest.is_some()
    {
        let courtesy_ms = voucher
            .courtesy_redeem_deadline()
            .and_then(|dt| u64::try_from(dt.timestamp_millis()).ok())
            .ok_or_else(|| {
                invalid_l2("invalid voucher valid_until for courtesy redeem deadline")
            })?;
        let retention_ms = l2_retention_deadline_ms(voucher, manifest)?;
        return Ok(valid_until_ms.max(retention_ms.min(courtesy_ms)));
    }
    Ok(valid_until_ms)
}

/// Verifies that an L2-anchored voucher's `valid_until` and `init.deletable_at` are covered
/// by `manifest.retain_until_quarter` (`#2b`).
pub fn verify_voucher_l2_retention_coverage(
    voucher: &Voucher,
    manifest: &AnchorManifest,
) -> Result<(), VoucherCoreError> {
    if voucher.layer2_anchor.is_none() {
        return Ok(());
    }
    let valid_until_ms = crate::services::utils::parse_timestamp_ms(&voucher.valid_until)?;
    if !retention_covers(valid_until_ms, manifest.retain_until_quarter) {
        return Err(invalid_l2(
            "manifest retain_until_quarter does not cover voucher.valid_until",
        ));
    }
    let init_del_str = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
        .ok_or_else(|| invalid_l2("init transaction missing deletable_at"))?;
    let init_del_ms = crate::services::utils::parse_timestamp_ms(init_del_str)?;
    if init_del_ms < valid_until_ms {
        return Err(invalid_l2(
            "init.deletable_at must be >= voucher.valid_until",
        ));
    }
    if !retention_covers(init_del_ms, manifest.retain_until_quarter) {
        return Err(invalid_l2(
            "manifest retain_until_quarter does not cover init.deletable_at",
        ));
    }
    Ok(())
}

/// Returns `true` when `now_ms` has reached or passed the authoritative L2 retention cutoff.
/// Always returns `Ok(false)` for offline (`N = 0`) vouchers with `layer2_anchor == None`.
pub fn is_past_l2_retention_ms(
    voucher: &Voucher,
    manifest: Option<&AnchorManifest>,
    now_ms: u64,
) -> Result<bool, VoucherCoreError> {
    if voucher.layer2_anchor.is_none() {
        return Ok(false);
    }
    Ok(now_ms >= l2_retention_deadline_ms(voucher, manifest)?)
}

/// Maximum number of `LockEntry` items per single `POST /sync.php?lock` request (`SPEC.md` §6.6).
pub const MAX_SYNC_LOCK_ENTRIES_PER_REQUEST: usize = 64;

/// Returns `true` iff `r` is a cryptographically valid server receipt for `(srv_pub, srv_bucket)`
/// and `retain_until_quarter` that both Rust and PHP `POST ?lock` accept as `known_head_receipt`.
fn is_valid_known_head_receipt(
    r: &LockReceipt,
    srv_pub: &LockPubKey,
    srv_bucket: &[u8; 32],
    retain_until_quarter: u16,
) -> bool {
    r.lock_pub == *srv_pub
        && r.bucket == *srv_bucket
        && r.retain_until_quarter == retain_until_quarter
        && r.recipient_nonce != [0u8; 32]
        && (r.kind != LockReceiptKind::FirstWrite || r.write_seq > 0)
        && r.verify_signature()
}

#[allow(clippy::too_many_arguments)]
fn build_server_batch_request_inner(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    server: &ServerEntry,
    genesis_tickets: &[GenesisTicket],
    root_slot: Option<[u8; 32]>,
    hex_entries: Vec<String>,
    recipient_nonce: &[u8; 32],
    known_head_receipt: Option<LockReceipt>,
) -> SyncLockBatchRequest {
    let bucket = derive_bucket(anchor_id, &server.lock_pub);
    let ticket = match root_slot {
        Some(rs) => genesis_tickets
            .iter()
            .find(|t| {
                t.lock_pub == server.lock_pub
                    && t.anchor_id == *anchor_id
                    && t.bound_root_slot == Some(rs)
            })
            .or_else(|| {
                genesis_tickets.iter().find(|t| {
                    t.lock_pub == server.lock_pub
                        && t.anchor_id == *anchor_id
                        && t.bound_root_slot.is_none()
                })
            })
            .cloned(),
        None => {
            let matches: Vec<&GenesisTicket> = genesis_tickets
                .iter()
                .filter(|t| t.lock_pub == server.lock_pub && t.anchor_id == *anchor_id)
                .collect();
            matches
                .iter()
                .find(|t| t.bound_root_slot.is_none())
                .copied()
                .or_else(|| (matches.len() == 1).then(|| matches[0]))
                .cloned()
        }
    };
    let known_head_receipt = known_head_receipt.filter(|r| {
        is_valid_known_head_receipt(r, &server.lock_pub, &bucket, manifest.retain_until_quarter)
    });
    SyncLockBatchRequest {
        anchor_id: *anchor_id,
        bucket,
        recipient_nonce: *recipient_nonce,
        entries: hex_entries,
        manifest: Some(manifest.clone()),
        genesis_ticket: ticket,
        known_head_receipt,
    }
}

/// Builds a single server's `SyncLockBatchRequest` payload for `1..=64` `LockEntry` records.
pub fn build_server_batch_request(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    server: &ServerEntry,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipt: Option<LockReceipt>,
) -> Result<SyncLockBatchRequest, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    if entries.len() > MAX_SYNC_LOCK_ENTRIES_PER_REQUEST {
        return Err(invalid_l2(
            "lock batch exceeds MAX_SYNC_LOCK_ENTRIES_PER_REQUEST (64); chunk via build_chunked_committee_batch_requests",
        ));
    }
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if *recipient_nonce == [0u8; 32] {
        return Err(invalid_l2("recipient_nonce must be non-zero"));
    }
    let root_slot = entries.first().filter(|e| e.depth == 0).map(|e| e.slot);
    let hex_entries: Vec<String> = entries
        .iter()
        .map(|e| e.to_wire_hex().map_err(invalid_l2))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(build_server_batch_request_inner(
        anchor_id,
        manifest,
        server,
        genesis_tickets,
        root_slot,
        hex_entries,
        recipient_nonce,
        known_head_receipt,
    ))
}

/// Prepares per-server `SyncLockBatchRequest` payloads for all committee members in `manifest`.
pub fn build_committee_batch_requests(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
) -> Result<Vec<(ServerEntry, SyncLockBatchRequest)>, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    if entries.len() > MAX_SYNC_LOCK_ENTRIES_PER_REQUEST {
        return Err(invalid_l2(
            "lock batch exceeds MAX_SYNC_LOCK_ENTRIES_PER_REQUEST (64); chunk via build_chunked_committee_batch_requests",
        ));
    }
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if *recipient_nonce == [0u8; 32] {
        return Err(invalid_l2("recipient_nonce must be non-zero"));
    }
    let root_slot = entries.first().filter(|e| e.depth == 0).map(|e| e.slot);
    let hex_entries: Vec<String> = entries
        .iter()
        .map(|e| e.to_wire_hex().map_err(invalid_l2))
        .collect::<Result<Vec<_>, _>>()?;

    let mut out = Vec::with_capacity(manifest.servers.len());
    for server in &manifest.servers {
        let known_head = known_head_receipts.get(&server.lock_pub).cloned();
        let req = build_server_batch_request_inner(
            anchor_id,
            manifest,
            server,
            genesis_tickets,
            root_slot,
            hex_entries.clone(),
            recipient_nonce,
            known_head,
        );
        out.push((server.clone(), req));
    }
    Ok(out)
}

/// Splits arbitrarily deep offline chains (up to `MAX_PATH_DEPTH + 1 = 257`) into sequential
/// waves of `<= 64` entries per `POST /sync.php?lock` packet (`SPEC.md` §6.6).
pub fn build_chunked_committee_batch_requests(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
) -> Result<Vec<Vec<(ServerEntry, SyncLockBatchRequest)>>, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    let mut waves = Vec::new();
    let empty_heads = HashMap::new();
    for (wave_idx, chunk) in entries
        .chunks(MAX_SYNC_LOCK_ENTRIES_PER_REQUEST)
        .enumerate()
    {
        let heads = if wave_idx == 0 {
            known_head_receipts
        } else {
            &empty_heads
        };
        waves.push(build_committee_batch_requests(
            anchor_id,
            manifest,
            genesis_tickets,
            chunk,
            recipient_nonce,
            heads,
        )?);
    }
    Ok(waves)
}

/// Validated, deduplicated Layer-2 sidecars for a single voucher resolved across local wallet
/// profile caches and an untrusted incoming `TransactionBundle`.
pub struct VerifiedVoucherL2Sidecars {
    pub init_mig_sig: Option<[u8; 64]>,
    pub causal_outputs: BTreeMap<String, CausalOutputProof>,
    pub quorum_certificates: Vec<QuorumCertificate>,
    pub genesis_tickets: Vec<GenesisTicket>,
    pub dual_qc_conflict_detected: bool,
    pub all_slot_receipts: Vec<LockReceipt>,
}

fn verified_root_mig_sig_for_voucher(
    voucher: &Voucher,
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    sig: [u8; 64],
) -> Option<[u8; 64]> {
    let init = voucher.transactions.first()?;
    let slot_ds = crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").ok()?;
    let sender_pub = init
        .sender_ephemeral_pub
        .as_deref()
        .and_then(|s| crypto::decode_bs58_fixed::<32>(s, "init.sender_ephemeral_pub").ok())?;
    let root_slot = derive_slot(anchor_id, &slot_ds);
    verify_root_mig_auth(
        anchor_id,
        &root_slot,
        &sender_pub,
        &manifest.creator_root_pub,
        &sig,
    )
    .then_some(sig)
}

/// Resolves and cryptographically validates voucher-scoped L2 sidecars across an untrusted
/// incoming `TransactionBundle` and local `UserProfile` caches so forged or stale bundle entries
/// cannot shadow cached data and unrelated-slot QCs under a shared series anchor cannot evict
/// this voucher's certificates.
pub fn merge_verified_voucher_l2_sidecars(
    voucher: &Voucher,
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    bundle: &crate::models::profile::TransactionBundle,
    profile: Option<&crate::models::profile::UserProfile>,
) -> VerifiedVoucherL2Sidecars {
    let anchor_hex = hex::encode(anchor_id);
    let init_tid = voucher.transactions.first().map(|t| t.t_id.as_str());
    let finalized_slots = profile.and_then(|p| init_tid.and_then(|id| p.l2_finalized_hops.get(id)));
    let hop_is_finalized = |tx: &crate::models::voucher::Transaction| -> bool {
        let Some(slots) = finalized_slots else {
            return false;
        };
        let Ok(ds) = derive_challenge_tag_bytes(tx) else {
            return false;
        };
        let Ok(child_bytes) = crypto::decode_bs58_fixed::<32>(&tx.t_id, "tx.t_id") else {
            return false;
        };
        let slot_hex = hex::encode(derive_slot(anchor_id, &ds));
        let child_hex = hex::encode(child_bytes);
        slots
            .get(&slot_hex)
            .is_some_and(|e| e.child_lock == child_hex)
    };
    let hop0_finalized = voucher.transactions.first().is_some_and(hop_is_finalized);
    let init_mig_sig = init_tid.and_then(|id| {
        let bundle_rms = || {
            bundle.root_mig_sig_for(id).and_then(|sig| {
                verified_root_mig_sig_for_voucher(voucher, anchor_id, manifest, sig)
            })
        };
        let profile_rms = || {
            profile
                .and_then(|p| p.l2_root_mig_sigs.get(id))
                .and_then(|h| humoco_proto::types::decode_hex_fixed::<64>(h).ok())
                .and_then(|sig| {
                    verified_root_mig_sig_for_voucher(voucher, anchor_id, manifest, sig)
                })
        };
        if hop0_finalized {
            profile_rms().or_else(bundle_rms)
        } else {
            bundle_rms().or_else(profile_rms)
        }
    });

    let mut causal_outputs = BTreeMap::new();
    for tx in &voucher.transactions {
        let bundle_co = bundle.causal_outputs.get(&tx.t_id);
        let profile_co = profile.and_then(|p| p.l2_causal_outputs.get(&tx.t_id));
        let chosen = if hop_is_finalized(tx) {
            profile_co.or(bundle_co)
        } else {
            bundle_co.or(profile_co)
        };
        if let Some(co) = chosen {
            causal_outputs.insert(tx.t_id.clone(), co.clone());
        }
    }
    for (k, v) in &bundle.causal_outputs {
        causal_outputs.entry(k.clone()).or_insert_with(|| v.clone());
    }

    let voucher_slots: std::collections::HashSet<[u8; 32]> = voucher
        .transactions
        .iter()
        .filter_map(|tx| {
            derive_challenge_tag_bytes(tx)
                .ok()
                .map(|ds| derive_slot(anchor_id, &ds))
        })
        .collect();
    let max_certs = crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER;
    let mut quorum_certificates = Vec::new();
    let mut all_slot_receipts: Vec<LockReceipt> = Vec::new();
    let mut dual_qc_conflict_detected = false;
    let profile_qcs_opt =
        profile.and_then(|p| init_tid.and_then(|id| p.l2_quorum_certificates.get(id)));
    if let Some(profile_qcs) = profile_qcs_opt {
        for qc in profile_qcs {
            if voucher_slots.contains(&qc.slot) {
                all_slot_receipts.extend(qc.receipts.iter().cloned());
            }
        }
        if merge_existing_quorum_certificates(
            &mut quorum_certificates,
            profile_qcs,
            manifest,
            anchor_id,
            Some(&voucher_slots),
            max_certs,
        )
        .is_err()
        {
            dual_qc_conflict_detected = true;
        }
    }
    for qc in &bundle.quorum_certificates {
        if voucher_slots.contains(&qc.slot) {
            all_slot_receipts.extend(qc.receipts.iter().cloned());
        }
    }
    if merge_existing_quorum_certificates(
        &mut quorum_certificates,
        &bundle.quorum_certificates,
        manifest,
        anchor_id,
        Some(&voucher_slots),
        max_certs,
    )
    .is_err()
    {
        dual_qc_conflict_detected = true;
    }
    let verified_slot_receipts: Vec<LockReceipt> =
        if let Ok((_, hop_expected_child)) = build_hop_expected_child_map(voucher, anchor_id) {
            filter_verified_receipts(&all_slot_receipts, manifest, anchor_id, &hop_expected_child)
                .into_iter()
                .filter(|r| {
                    r.retain_until_quarter == manifest.retain_until_quarter
                        && r.recipient_nonce != [0u8; 32]
                })
                .collect()
        } else {
            dual_qc_conflict_detected = true;
            Vec::new()
        };
    if find_quorum_conflict_slot(&verified_slot_receipts, manifest).is_some() {
        dual_qc_conflict_detected = true;
    }

    let valid_tickets: Vec<GenesisTicket> = {
        let mut combined_candidates = Vec::new();
        if let Some(profile_tickets) = profile.and_then(|p| p.l2_genesis_tickets.get(&anchor_hex)) {
            combined_candidates.extend(profile_tickets.iter().cloned());
        }
        combined_candidates.extend(bundle.genesis_tickets.iter().cloned());
        filter_valid_genesis_tickets_for_voucher(&combined_candidates, voucher, anchor_id, manifest)
    };
    let genesis_tickets = valid_tickets;

    VerifiedVoucherL2Sidecars {
        init_mig_sig,
        causal_outputs,
        quorum_certificates,
        genesis_tickets,
        dual_qc_conflict_detected,
        all_slot_receipts: verified_slot_receipts,
    }
}

/// Collects verified `QuorumCertificate`s for `intent` across cached `profile_qcs_map` entries
/// and synthesizes missing QCs from `intent.collected_receipts` (used for prefix skipping).
pub fn collect_verified_intent_heal_qcs(
    intent: &crate::models::l2_intent::L2SendIntent,
    profile_qcs_map: &BTreeMap<String, Vec<QuorumCertificate>>,
) -> Vec<QuorumCertificate> {
    let mut heal_qcs: Vec<QuorumCertificate> = Vec::new();
    let mut seen_qcs: std::collections::HashSet<([u8; 32], [u8; 32])> =
        std::collections::HashSet::new();
    let intent_slots: std::collections::HashSet<[u8; 32]> =
        intent.entries.iter().map(|e| e.slot).collect();
    if intent.manifest.verify_anchor_id(&intent.anchor_id).is_ok() {
        let mut push_if_valid = |qc: QuorumCertificate| {
            if seen_qcs.contains(&(qc.slot, qc.child_lock)) {
                return;
            }
            if qc
                .verify_against_manifest(&intent.manifest, &intent.anchor_id)
                .is_ok()
            {
                seen_qcs.insert((qc.slot, qc.child_lock));
                heal_qcs.push(qc);
            }
        };
        for qcs in profile_qcs_map.values() {
            for qc in qcs {
                if intent_slots.contains(&qc.slot)
                    || intent.entries.iter().any(|e| e.parent_slot == qc.slot)
                {
                    push_if_valid(qc.clone());
                }
            }
        }
        let _ = merge_quorum_certificates(
            &mut heal_qcs,
            &intent.collected_receipts,
            &intent.manifest,
            &intent.anchor_id,
            None,
            crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER,
        );
    }
    heal_qcs
}

/// Builds per-server chunked (`<= 64`-entry) `SyncLockBatchRequest` waves: advances `start`
/// strictly over any contiguous prefix from hop `0` already confirmed on each server.
#[allow(clippy::too_many_arguments)]
pub fn build_per_server_chunked_batch_requests(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
    heal_qcs: &[QuorumCertificate],
    collected_receipts: &[LockReceipt],
    only_missing_servers: bool,
    min_pow_base_bits: u32,
) -> Result<Vec<Vec<(ServerEntry, SyncLockBatchRequest)>>, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    if *recipient_nonce == [0u8; 32] {
        return Err(invalid_l2("recipient_nonce must be non-zero"));
    }
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;

    let target_idx = entries.len() - 1;
    let target_slot = entries[target_idx].slot;
    let target_child = entries[target_idx].child_lock;

    let valid_qcs: Vec<QuorumCertificate> = heal_qcs
        .iter()
        .filter(|qc| qc.verify_against_manifest(manifest, anchor_id).is_ok())
        .cloned()
        .collect();

    let is_valid_first_write = |r: &LockReceipt, srv_pub: &LockPubKey, srv_bucket: &[u8; 32]| {
        r.kind == LockReceiptKind::FirstWrite
            && is_valid_known_head_receipt(r, srv_pub, srv_bucket, manifest.retain_until_quarter)
    };

    struct ServerBatchPlan<'a> {
        srv: &'a ServerEntry,
        start: usize,
        best_head: Option<LockReceipt>,
    }

    let mut plans: Vec<ServerBatchPlan<'_>> = Vec::with_capacity(manifest.servers.len());
    for srv in &manifest.servers {
        let srv_bucket = derive_bucket(anchor_id, &srv.lock_pub);
        let target_eh = entries[target_idx].entry_hash().map_err(invalid_l2)?;
        let done_on_target = collected_receipts.iter().any(|r| {
            r.slot == target_slot
                && r.child_lock == target_child
                && r.entry_hash == target_eh
                && is_valid_first_write(r, &srv.lock_pub, &srv_bucket)
        });
        if only_missing_servers && done_on_target {
            continue;
        }

        // Law 2: Only advance `start` across a CONTIGUOUS prefix from hop 0 where EVERY skipped
        // hop `0..start` already has a verified exact-`entry_hash` receipt for `srv`.
        let mut start = 0usize;
        for entry in &entries[..target_idx] {
            let Ok(expected_eh) = entry.entry_hash() else {
                break;
            };
            let qc_proven = valid_qcs.iter().any(|qc| {
                qc.slot == entry.slot
                    && qc.child_lock == entry.child_lock
                    && qc
                        .receipts
                        .iter()
                        .any(|r| r.lock_pub == srv.lock_pub && r.entry_hash == expected_eh)
            });
            let receipt_proven = collected_receipts.iter().any(|r| {
                r.slot == entry.slot
                    && r.child_lock == entry.child_lock
                    && r.entry_hash == expected_eh
                    && is_valid_first_write(r, &srv.lock_pub, &srv_bucket)
            });
            if qc_proven || receipt_proven {
                start += 1;
            } else {
                break;
            }
        }

        let best_collected_head = collected_receipts
            .iter()
            .filter(|r| is_valid_first_write(r, &srv.lock_pub, &srv_bucket))
            .max_by_key(|r| r.write_seq)
            .cloned();
        let caller_known_head = known_head_receipts.get(&srv.lock_pub).filter(|r| {
            is_valid_known_head_receipt(
                r,
                &srv.lock_pub,
                &srv_bucket,
                manifest.retain_until_quarter,
            )
        });
        let best_head = match (caller_known_head, best_collected_head) {
            (Some(a), Some(b)) => Some(if a.write_seq >= b.write_seq {
                a.clone()
            } else {
                b
            }),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        plans.push(ServerBatchPlan {
            srv,
            start,
            best_head,
        });
    }

    if plans.is_empty() {
        return Ok(Vec::new());
    }

    let min_start = plans.iter().map(|p| p.start).min().unwrap_or(0);
    let mut upgraded_entries: Option<Vec<LockEntry>> = None;
    if min_pow_base_bits > 0 {
        for (idx, entry) in entries.iter().enumerate().skip(min_start) {
            let req_bits = required_lock_pow_bits(min_pow_base_bits, entry.depth);
            if !verify_lock_pow(
                &entry.slot,
                &entry.child_lock,
                entry.depth,
                entry.pow_nonce,
                req_bits,
            ) {
                let vec = upgraded_entries.get_or_insert_with(|| entries.to_vec());
                vec[idx].pow_nonce = solve_lock_pow(
                    &entry.slot,
                    &entry.child_lock,
                    entry.depth,
                    req_bits,
                    0,
                    1u64 << 24,
                )
                .ok_or_else(|| {
                    invalid_l2("failed to upgrade LockEntry proof-of-work within bound")
                })?;
            }
        }
    }
    let entries_ref: &[LockEntry] = upgraded_entries.as_deref().unwrap_or(entries);

    let mut per_server_waves: Vec<Vec<(ServerEntry, SyncLockBatchRequest)>> = Vec::new();
    for plan in plans {
        let mut srv_waves = Vec::new();
        for (wave_idx, chunk) in entries_ref[plan.start..]
            .chunks(MAX_SYNC_LOCK_ENTRIES_PER_REQUEST)
            .enumerate()
        {
            let req = build_server_batch_request(
                anchor_id,
                manifest,
                plan.srv,
                genesis_tickets,
                chunk,
                recipient_nonce,
                if wave_idx == 0 {
                    plan.best_head.clone()
                } else {
                    None
                },
            )?;
            srv_waves.push((plan.srv.clone(), req));
        }
        per_server_waves.push(srv_waves);
    }

    let max_waves = per_server_waves.iter().map(Vec::len).max().unwrap_or(0);
    let mut grouped = Vec::with_capacity(max_waves);
    for wave_idx in 0..max_waves {
        let mut wave_reqs = Vec::new();
        for srv_waves in &per_server_waves {
            if let Some(pair) = srv_waves.get(wave_idx) {
                wave_reqs.push(pair.clone());
            }
        }
        if !wave_reqs.is_empty() {
            grouped.push(wave_reqs);
        }
    }
    Ok(grouped)
}
