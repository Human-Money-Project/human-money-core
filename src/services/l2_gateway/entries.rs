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

/// Validates and merges distinct `FirstWrite` receipts from `manifest.server` into `target`
/// (one verified `FirstWrite` receipt per `slot`, capped at `max_receipts`).
/// Fails with `SecurityViolation` without mutating `target` on conflicting receipts (server equivocation).
pub fn merge_lock_receipts(
    target: &mut Vec<LockReceipt>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_receipts: usize,
) -> Result<bool, VoucherCoreError> {
    merge_lock_receipts_inner(
        target,
        incoming_receipts,
        manifest,
        anchor_id,
        allowed_slots,
        max_receipts,
        true,
    )
}

/// Validates receipts against `manifest` (verifying signatures and bucket binding) and merges
/// matching `FirstWrite` receipts cleanly into `target`.
pub(crate) fn merge_preverified_lock_receipts(
    target: &mut Vec<LockReceipt>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_receipts: usize,
) -> Result<bool, VoucherCoreError> {
    merge_lock_receipts_inner(
        target,
        incoming_receipts,
        manifest,
        anchor_id,
        allowed_slots,
        max_receipts,
        false,
    )
}

fn merge_lock_receipts_inner(
    target: &mut Vec<LockReceipt>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_receipts: usize,
    verify_receipt_sigs: bool,
) -> Result<bool, VoucherCoreError> {
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if humoco_proto::decode_quarter(manifest.retain_until_quarter).is_err() {
        return Err(invalid_l2("invalid retain_until_quarter in AnchorManifest"));
    }
    let expected_lock_pub = manifest.server.lock_pub;
    let expected_bucket = derive_bucket(anchor_id, &expected_lock_pub);

    let mut candidate_by_slot: BTreeMap<[u8; 32], LockReceipt> = BTreeMap::new();
    for r in incoming_receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || r.write_seq == 0
            || r.recipient_nonce == [0u8; 32]
            || r.retain_until_quarter != manifest.retain_until_quarter
            || r.lock_pub != expected_lock_pub
            || r.bucket != expected_bucket
        {
            continue;
        }
        if let Some(slots) = allowed_slots
            && !slots.contains(&r.slot)
        {
            continue;
        }
        if verify_receipt_sigs && !r.verify_signature() {
            continue;
        }
        if let Some(prev) = candidate_by_slot.get(&r.slot) {
            if prev.child_lock != r.child_lock || prev.entry_hash != r.entry_hash {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::SecurityViolation(format!(
                        "Conflicting L2 lock receipts (server equivocation) on slot {}",
                        hex::encode(r.slot),
                    )),
                ));
            }
            continue;
        }
        candidate_by_slot.insert(r.slot, r.clone());
    }

    if candidate_by_slot.is_empty() {
        return Ok(false);
    }

    // Check against already-stored receipts BEFORE mutating `target`.
    for (slot, candidate) in &candidate_by_slot {
        if let Some(existing) = target
            .iter()
            .find(|r| r.slot == *slot && r.lock_pub == expected_lock_pub)
            && (existing.child_lock != candidate.child_lock
                || existing.entry_hash != candidate.entry_hash)
        {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(format!(
                    "Conflicting L2 lock receipt (server equivocation) on slot {}",
                    hex::encode(slot),
                )),
            ));
        }
    }

    let mut changed = false;
    for (slot, candidate) in candidate_by_slot {
        if target
            .iter()
            .any(|r| r.slot == slot && r.lock_pub == expected_lock_pub)
        {
            continue;
        }
        if target.len() >= max_receipts {
            break;
        }
        target.push(candidate);
        changed = true;
    }

    Ok(changed)
}
