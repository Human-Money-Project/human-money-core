//! Durable exact-byte Sync Lock send intents & mandatory `1..=N` completion (`CORE-020`).
use super::{AppService, TransactionOutcome};
use crate::{
    Error,
    models::layer2_api::{
        LockEntry, LockPubKey, LockReceipt, LockReceiptKind, ServerEntry, SyncLockBatchRequest,
    },
    services::l2_gateway,
};
use humoco_proto::{EquivocationProof, derive_bucket, derive_slot};
use std::collections::{HashMap, HashSet};

pub use crate::models::l2_intent::{IntentTerminalResolution, L2SendIntent};

fn invalid(reason: &str) -> Error {
    Error::Validation(crate::error::ValidationError::SecurityViolation(
        reason.into(),
    ))
}

fn terminal_resolved_at(resolution: &IntentTerminalResolution) -> u64 {
    match resolution {
        IntentTerminalResolution::Confirmed { resolved_at_ms }
        | IntentTerminalResolution::Conflicted { resolved_at_ms, .. }
        | IntentTerminalResolution::Expired { resolved_at_ms }
        | IntentTerminalResolution::AbandonedByUser { resolved_at_ms } => *resolved_at_ms,
    }
}

impl AppService {
    /// Authenticates, reloads, and durably commits exact `LockEntry` bytes BEFORE any HTTP.
    pub fn prepare_l2_send_intent(
        &mut self,
        local_id: &str,
        pow_base_bits: u32,
        password: Option<&str>,
    ) -> Result<L2SendIntent, Error> {
        self.require_access_mode(crate::storage::AccessMode::DailyPay, password)?;
        self.with_transactional_mut(password, |wallet, _, _, _| {
            if let Some(intent) = wallet.profile.l2_send_intents.get(local_id) {
                return TransactionOutcome::Abort(intent.clone());
            }
            let voucher = wallet
                .get_voucher_instance(local_id)
                .ok_or_else(|| Error::VoucherNotFound(local_id.into()))
                .map(|instance| instance.voucher.clone());
            match voucher.and_then(|v| wallet.stage_l2_send_intent(local_id, &v, pow_base_bits)) {
                Ok(intent) => TransactionOutcome::Commit(intent),
                Err(error) => TransactionOutcome::Rollback(error),
            }
        })
    }

    /// Reads committed intent bytes. Never creates or re-signs an intent.
    pub fn pending_l2_send_intent(&self, local_id: &str) -> Result<L2SendIntent, Error> {
        self.get_wallet()?
            .profile
            .l2_send_intents
            .get(local_id)
            .cloned()
            .ok_or_else(|| invalid("pending intent missing"))
    }

    /// Enumerates every intent whose mandatory `1..=N` completion is still unresolved.
    pub fn unresolved_l2_send_intents(&self) -> Result<Vec<L2SendIntent>, Error> {
        let wallet = self.get_wallet()?;
        let mut intents: Vec<L2SendIntent> = wallet
            .profile
            .l2_send_intents
            .values()
            .filter(|intent| intent.terminal_resolution.is_none())
            .cloned()
            .collect();
        intents.sort_by(|a, b| {
            a.created_at_ms
                .cmp(&b.created_at_ms)
                .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
        });
        Ok(intents)
    }

    /// Builds exact per-server `SyncLockBatchRequest` payloads (up to `64` entries per packet
    /// starting at each server's earliest unconfirmed hop) for committee servers not yet
    /// confirmed at the target slot (or all `N`).
    pub fn build_intent_committee_requests(
        &self,
        local_id: &str,
        recipient_nonce: &[u8; 32],
        known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
        only_missing_servers: bool,
    ) -> Result<Vec<(ServerEntry, SyncLockBatchRequest)>, Error> {
        let waves = self.build_intent_committee_request_chunks(
            local_id,
            recipient_nonce,
            known_head_receipts,
            only_missing_servers,
            0,
        )?;
        if waves.len() > 1 {
            return Err(Error::Validation(
                crate::error::ValidationError::InvalidTransaction(
                    "multi-wave LockEntry batch exceeds single-request limit; use build_intent_committee_request_chunks"
                        .into(),
                ),
            ));
        }
        Ok(waves.into_iter().next().unwrap_or_default())
    }

    /// Builds ordered `<= 64`-entry request waves per server covering all remaining unconfirmed
    /// hops (supports offline chains up to `MAX_PATH_DEPTH + 1 = 257` within PHP packet limits).
    pub fn build_intent_committee_request_chunks(
        &self,
        local_id: &str,
        recipient_nonce: &[u8; 32],
        known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
        only_missing_servers: bool,
        min_pow_base_bits: u32,
    ) -> Result<Vec<Vec<(ServerEntry, SyncLockBatchRequest)>>, Error> {
        let wallet = self.get_wallet()?;
        let mut intent = wallet
            .profile
            .l2_send_intents
            .get(local_id)
            .cloned()
            .ok_or_else(|| invalid("pending intent missing"))?;
        if intent.entries.is_empty() {
            return Err(invalid("intent has no LockEntry"));
        }

        // S3-9 / Wave-8 #12b: Refresh manifest + tickets on unresolved intents before building requests.
        let anchor_hex = hex::encode(intent.anchor_id);
        if let Some(cached_manifest) = wallet.profile.l2_anchor_manifests.get(&anchor_hex) {
            let _ = crate::wallet::Wallet::sync_unresolved_intent_manifest(
                &mut intent,
                cached_manifest,
            )?;
        }
        if let Some(cached_tickets) = wallet.profile.l2_genesis_tickets.get(&anchor_hex) {
            let root_slots: Vec<[u8; 32]> = intent
                .entries
                .first()
                .map(|e| vec![e.slot])
                .unwrap_or_default();
            for t in cached_tickets {
                if !l2_gateway::is_valid_genesis_ticket_for_manifest_and_slots(
                    t,
                    &intent.anchor_id,
                    &intent.manifest,
                    &root_slots,
                ) {
                    continue;
                }
                if let Some(ex) = intent.genesis_tickets.iter_mut().find(|e| {
                    e.anchor_id == t.anchor_id
                        && e.lock_pub == t.lock_pub
                        && e.bound_root_slot == t.bound_root_slot
                }) {
                    if t.issued_at > ex.issued_at {
                        *ex = t.clone();
                    }
                } else {
                    intent.genesis_tickets.push(t.clone());
                }
            }
        }

        let heal_qcs = l2_gateway::collect_verified_intent_heal_qcs(
            &intent,
            &wallet.profile.l2_quorum_certificates,
        );

        l2_gateway::build_per_server_chunked_batch_requests(
            &intent.anchor_id,
            &intent.manifest,
            &intent.genesis_tickets,
            &intent.entries,
            recipient_nonce,
            known_head_receipts,
            &heal_qcs,
            &intent.collected_receipts,
            only_missing_servers,
            min_pow_base_bits,
        )
    }

    /// Validates incoming committee server receipts for an unresolved `L2SendIntent`, persists
    /// receipts atomically, detects equivocation, handles `ConflictSeen` (quarantining local state),
    /// and promotes Pool-2 finality only when an explicit `trust_policy` passes full chain checkout.
    #[allow(clippy::too_many_arguments)]
    pub fn record_intent_server_receipts(
        &mut self,
        local_id: &str,
        expected_nonce: &[u8; 32],
        receipts: &[LockReceipt],
        conflicting_entries: &[LockEntry],
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<(Option<IntentTerminalResolution>, Vec<EquivocationProof>), Error> {
        self.record_intent_server_receipts_with_trust_policy(
            local_id,
            expected_nonce,
            receipts,
            conflicting_entries,
            None,
            now_ms,
            password,
        )
    }

    /// Extended variant of [`Self::record_intent_server_receipts`] accepting an optional
    /// [`crate::models::l2_intent::IntentCheckoutTrustPolicy`].
    #[allow(clippy::too_many_arguments)]
    pub fn record_intent_server_receipts_with_trust_policy(
        &mut self,
        local_id: &str,
        expected_nonce: &[u8; 32],
        receipts: &[LockReceipt],
        conflicting_entries: &[LockEntry],
        trust_policy: Option<crate::models::l2_intent::IntentCheckoutTrustPolicy>,
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<(Option<IntentTerminalResolution>, Vec<EquivocationProof>), Error> {
        self.require_access_mode(crate::storage::AccessMode::ReceiveOnly, password)?;
        if *expected_nonce == [0u8; 32] {
            return Err(invalid("expected_nonce must be non-zero"));
        }
        self.with_transactional_mut(password, |wallet, identity, _, _| {
            let mut intent_snapshot = match wallet.profile.l2_send_intents.get(local_id).cloned() {
                Some(i) => i,
                None => return TransactionOutcome::Rollback(invalid("intent disappeared")),
            };
            if matches!(
                intent_snapshot.terminal_resolution,
                Some(
                    IntentTerminalResolution::Conflicted { .. }
                        | IntentTerminalResolution::Expired { .. }
                        | IntentTerminalResolution::AbandonedByUser { .. }
                )
            ) {
                return TransactionOutcome::Abort((
                    intent_snapshot.terminal_resolution,
                    Vec::new(),
                ));
            }
            let anchor_hex = hex::encode(intent_snapshot.anchor_id);
            let was_confirmed = matches!(
                intent_snapshot.terminal_resolution,
                Some(IntentTerminalResolution::Confirmed { .. })
            );
            // #12b: Unresolved intents sync via the single canonical helper; already-Confirmed
            // intents keep their historical receipts intact and compute a read-only merged
            // `eval_manifest` so post-rotation proven conflicts can still escalate to Conflicted.
            let eval_manifest = if let Some(cached) = wallet.profile.l2_anchor_manifests.get(&anchor_hex) {
                if !was_confirmed {
                    if let Err(err) = crate::wallet::Wallet::sync_unresolved_intent_manifest(
                        &mut intent_snapshot,
                        cached,
                    ) {
                        return TransactionOutcome::Rollback(err);
                    }
                    intent_snapshot.manifest.clone()
                } else {
                    match humoco_proto::AnchorManifest::merge_verified_pair(
                        &intent_snapshot.anchor_id,
                        Some(&intent_snapshot.manifest),
                        Some(cached),
                    ) {
                        Ok(Some(m)) => m,
                        Ok(None) => intent_snapshot.manifest.clone(),
                        Err(reason) => {
                            return TransactionOutcome::Rollback(invalid(&format!(
                                "Conflicting AnchorManifest on send intent: {reason}"
                            )));
                        }
                    }
                }
            } else {
                intent_snapshot.manifest.clone()
            };
            let committee = match eval_manifest.committee() {
                Ok(c) => c,
                Err(e) => return TransactionOutcome::Rollback(invalid(e)),
            };
            let target_entry = match intent_snapshot.entries.last() {
                Some(e) => e.clone(),
                None => return TransactionOutcome::Rollback(invalid("intent missing LockEntry")),
            };
            let target_child_b58 = bs58::encode(target_entry.child_lock).into_string();
            // #19: Prefer a voucher instance that already carries `target_child_b58` (preserving
            // intermediate hops on 2-hop split+redeem / split+claim intents) before falling back
            // to `created_change_local_id` or `local_id`.
            let resolved_inst_opt = wallet
                .voucher_store
                .vouchers
                .values()
                .filter(|v| {
                    v.voucher
                        .transactions
                        .iter()
                        .any(|t| t.t_id == target_child_b58)
                })
                .min_by(|a, b| a.local_instance_id.cmp(&b.local_instance_id))
                .or_else(|| {
                    intent_snapshot
                        .created_change_local_id
                        .as_deref()
                        .and_then(|cid| wallet.voucher_store.vouchers.get(cid))
                })
                .or_else(|| wallet.voucher_store.vouchers.get(local_id))
                .cloned();

            let verification_voucher_opt = resolved_inst_opt.as_ref().map(|inst| {
                let mut v = inst.voucher.clone();
                if !v.transactions.iter().any(|t| t.t_id == target_child_b58)
                    && let Ok(intent_tx) = serde_json::from_slice::<
                        crate::models::voucher::Transaction,
                    >(&intent_snapshot.transaction_bytes)
                    && !v.transactions.iter().any(|t| t.t_id == intent_tx.t_id)
                {
                    v.transactions.push(intent_tx);
                }
                v
            });

            let mut expected_by_slot: std::collections::HashMap<[u8; 32], ([u8; 32], [u8; 32])> =
                std::collections::HashMap::with_capacity(intent_snapshot.entries.len());
            for e in &intent_snapshot.entries {
                let eh = match e.entry_hash() {
                    Ok(h) => h,
                    Err(err) => return TransactionOutcome::Rollback(invalid(err)),
                };
                expected_by_slot.insert(e.slot, (e.child_lock, eh));
            }

            let mut valid_incoming = Vec::new();
            let mut conflict_receipts: Vec<LockReceipt> = Vec::new();

            for r in receipts {
                let Some(&(expected_child, expected_hash)) = expected_by_slot.get(&r.slot) else {
                    continue;
                };
                if !committee.contains(&r.lock_pub)
                    || r.bucket != derive_bucket(&intent_snapshot.anchor_id, &r.lock_pub)
                    || r.recipient_nonce != *expected_nonce
                    || (r.kind == LockReceiptKind::FirstWrite && r.write_seq == 0)
                    || r.retain_until_quarter != eval_manifest.retain_until_quarter
                    || r.manifest_revision != eval_manifest.revision
                    || !r.verify_signature()
                {
                    continue;
                }
                if r.kind == LockReceiptKind::ConflictSeen
                    || r.child_lock != expected_child
                    || (r.kind == LockReceiptKind::FirstWrite && r.entry_hash != expected_hash)
                {
                    conflict_receipts.push(r.clone());
                }
                valid_incoming.push(r.clone());
            }
            if !receipts.is_empty() && valid_incoming.is_empty() {
                return TransactionOutcome::Rollback(invalid(
                    "receipt failed strict Sync Lock verification",
                ));
            }

            type ConflictSeenKey = (LockPubKey, [u8; 32], [u8; 32], [u8; 32]);
            let mut retained_conflict_seen: Vec<LockReceipt> = Vec::new();
            let mut seen_conflict_seen: HashSet<ConflictSeenKey> = HashSet::new();
            for r in intent_snapshot
                .conflict_seen_receipts
                .iter()
                .chain(valid_incoming.iter())
            {
                if r.kind == LockReceiptKind::ConflictSeen
                    && r.manifest_revision == eval_manifest.revision
                    && r.retain_until_quarter == eval_manifest.retain_until_quarter
                    && committee.contains(&r.lock_pub)
                    && r.bucket == derive_bucket(&intent_snapshot.anchor_id, &r.lock_pub)
                    && expected_by_slot.contains_key(&r.slot)
                    && r.verify_signature()
                    && seen_conflict_seen.insert((r.lock_pub, r.slot, r.child_lock, r.entry_hash))
                {
                    if !conflict_receipts
                        .iter()
                        .any(|existing| existing == r)
                    {
                        conflict_receipts.push(r.clone());
                    }
                    retained_conflict_seen.push(r.clone());
                }
            }

            let mut combined = intent_snapshot.collected_receipts.clone();
            combined.extend(intent_snapshot.mismatched_first_write_receipts.iter().cloned());
            combined.extend(valid_incoming);

            let init_t_id_for_qc = resolved_inst_opt
                .as_ref()
                .and_then(|inst| inst.voucher.transactions.first())
                .map(|t| t.t_id.clone())
                .or_else(|| {
                    intent_snapshot
                        .entries
                        .first()
                        .filter(|e| e.depth == 0)
                        .map(|e| bs58::encode(e.child_lock).into_string())
                });

            let mut equiv_scan_receipts = combined.clone();
            if let Some(ref init_t_id) = init_t_id_for_qc
                && let Some(qcs) = wallet.profile.l2_quorum_certificates.get(init_t_id)
            {
                for qc in qcs {
                    equiv_scan_receipts.extend(qc.receipts.iter().cloned());
                }
            }

            // Keep cross-retry equivocation detection intact to return EquivocationProofs to the host
            // (so the app can ban offending servers), while never quarantining the honest sender's
            // change or mark the intent Conflicted unless a real L1 competing entry verifies.
            // #M5 / #2: Scan both intent receipts and stored QCs for bucket-scoped equivocations.
            let equiv_proofs = l2_gateway::collect_equivocation_proofs_for_anchor(
                &intent_snapshot.anchor_id,
                &equiv_scan_receipts,
            );
            let mut equivocating_pubs: HashSet<humoco_proto::LockPubKey> = intent_snapshot
                .excluded_equivocating_pubs
                .iter()
                .copied()
                .collect();
            for proof in &equiv_proofs {
                equivocating_pubs.insert(proof.receipt_a.lock_pub);
            }

            let ancestor_hop_is_confirmed_for_intent =
                |wallet: &crate::wallet::Wallet,
                 verification_voucher: &crate::models::voucher::Voucher,
                 hop_pos: usize,
                 slot: &[u8; 32],
                 expected_child_tid: &str,
                 intent_snapshot: &L2SendIntent,
                 committee: &humoco_proto::LockCommittee,
                 equivocating_pubs: &HashSet<humoco_proto::LockPubKey>,
                 conflict_receipts: &[LockReceipt]|
                 -> bool {
                    if wallet.is_hop_locally_final(verification_voucher, hop_pos) {
                        return true;
                    }
                    if committee.threshold < 2 {
                        return false;
                    }
                    let Ok(expected_child) = crate::services::crypto::decode_bs58_fixed::<32>(
                        expected_child_tid,
                        "hop_tx.t_id",
                    ) else {
                        return false;
                    };
                    let expected_eh_opt = expected_by_slot.get(slot).map(|(_, eh)| *eh);
                    wallet.profile.l2_send_intents.values().any(|prior| {
                        if prior.anchor_id != intent_snapshot.anchor_id
                            || matches!(
                                prior.terminal_resolution,
                                Some(IntentTerminalResolution::Conflicted { .. })
                            )
                        {
                            return false;
                        }
                        let Some(last) = prior.entries.last() else {
                            return false;
                        };
                        let Ok(last_eh) = last.entry_hash() else {
                            return false;
                        };
                        if last.slot != *slot
                            || last.child_lock != expected_child
                            || expected_eh_opt.is_some_and(|exp| exp != last_eh)
                        {
                            return false;
                        }
                        let valid_pubs: HashSet<LockPubKey> = prior
                            .collected_receipts
                            .iter()
                            .filter(|r| {
                                r.kind == LockReceiptKind::FirstWrite
                                    && r.slot == *slot
                                    && r.child_lock == expected_child
                                    && r.entry_hash == last_eh
                                    && r.manifest_revision == intent_snapshot.manifest.revision
                                    && r.retain_until_quarter
                                        == intent_snapshot.manifest.retain_until_quarter
                                    && committee.contains(&r.lock_pub)
                                    && !equivocating_pubs.contains(&r.lock_pub)
                                    && !conflict_receipts
                                        .iter()
                                        .any(|cr| cr.slot == *slot && cr.lock_pub == r.lock_pub)
                                    && r.verify_signature()
                            })
                            .map(|r| r.lock_pub)
                            .collect();
                        valid_pubs.len() >= usize::from(committee.threshold)
                    })
                };

            let mut verified_conflicts: Vec<(
                LockReceipt,
                humoco_proto::LockEntry,
                crate::models::voucher::Transaction,
                [u8; 32],
            )> = Vec::new();
            let mut seen_conflict_entries: HashSet<[u8; 32]> = HashSet::new();
            if let Some(ref verification_voucher) = verification_voucher_opt {
                for comp in conflicting_entries {
                    let Ok(comp_eh) = comp.entry_hash() else {
                        continue;
                    };
                    if !seen_conflict_entries.insert(comp_eh) {
                        continue;
                    }
                    let Some((hop_pos, hop_tx, hop_ds_tag)) = verification_voucher
                        .transactions
                        .iter()
                        .enumerate()
                        .rev()
                        .find_map(|(hop_pos, hop_tx)| {
                            let ds = l2_gateway::derive_challenge_tag_bytes(hop_tx).ok()?;
                            (derive_slot(&intent_snapshot.anchor_id, &ds) == comp.slot)
                                .then(|| (hop_pos, hop_tx.clone(), ds))
                        })
                    else {
                        continue;
                    };
                    let expected_local_eh = expected_by_slot.get(&comp.slot).map(|(_, eh)| *eh);
                    if expected_local_eh == Some(comp_eh) {
                        continue;
                    }
                    if hop_tx.t_id != target_child_b58
                        && ancestor_hop_is_confirmed_for_intent(
                            wallet,
                            verification_voucher,
                            hop_pos,
                            &comp.slot,
                            &hop_tx.t_id,
                            &intent_snapshot,
                            &committee,
                            &equivocating_pubs,
                            &conflict_receipts,
                        )
                    {
                        continue;
                    }
                    for conf_r in &conflict_receipts {
                        if comp.slot == conf_r.slot
                            && comp.child_lock == conf_r.child_lock
                            && comp_eh == conf_r.entry_hash
                            && l2_gateway::verify_competing_causal_conflict(
                                &intent_snapshot.anchor_id,
                                &hop_ds_tag,
                                comp,
                                verification_voucher,
                                expected_local_eh.as_ref(),
                                Some(&intent_snapshot.manifest.authority.creator_mig_pub),
                                0,
                            )
                            .is_ok()
                        {
                            verified_conflicts.push((
                                conf_r.clone(),
                                comp.clone(),
                                hop_tx.clone(),
                                hop_ds_tag,
                            ));
                            break;
                        }
                    }
                }
            }

            // #12a: Trust-independent proven chain conflict detection (Dual-QC, competing FirstWrite
            // quorum, l2_finalized_hops mismatch, or >= Q active conflict receipts) over `eval_manifest`
            // (always evaluated even when `verified_conflicts` is non-empty so Pool-2 finality is
            // revoked before quarantine when a competing LockEntry accompanies a proven quorum).
            let proven_conflict = {
                let expected_hops_vec: Vec<l2_gateway::ExpectedHopLock> = intent_snapshot
                    .entries
                    .iter()
                    .filter_map(|e| {
                        Some(l2_gateway::ExpectedHopLock {
                            slot: e.slot,
                            child_lock: e.child_lock,
                            expected_entry_hash: e.entry_hash().ok()?,
                        })
                    })
                    .collect();
                let init_del_ms_opt = verification_voucher_opt
                    .as_ref()
                    .and_then(|v| v.transactions.first())
                    .and_then(|t| t.deletable_at.as_deref())
                    .and_then(|s| crate::services::utils::parse_timestamp_ms(s).ok())
                    .or_else(|| {
                        humoco_proto::bucket_purge_after_secs(eval_manifest.retain_until_quarter)
                            .ok()
                            .map(|s| s.saturating_mul(1_000))
                    });
                let mut all_proven_receipts: Vec<LockReceipt> = equiv_scan_receipts
                    .iter()
                    .filter(|r| expected_by_slot.contains_key(&r.slot))
                    .cloned()
                    .collect();
                all_proven_receipts.extend(
                    retained_conflict_seen
                        .iter()
                        .filter(|r| expected_by_slot.contains_key(&r.slot))
                        .cloned(),
                );
                let finalized_map = init_t_id_for_qc
                    .as_deref()
                    .and_then(|id| wallet.profile.l2_finalized_hops.get(id));
                init_del_ms_opt.and_then(|init_del_ms| {
                    l2_gateway::detect_proven_chain_conflict(
                        &expected_hops_vec,
                        &eval_manifest,
                        init_del_ms,
                        &all_proven_receipts,
                        finalized_map,
                        &equivocating_pubs,
                        true,
                    )
                    .map(|(hop_idx, obs_child, reason)| {
                        let slot = expected_hops_vec[hop_idx].slot;
                        let hop_tid = verification_voucher_opt
                            .as_ref()
                            .and_then(|v| {
                                v.transactions.iter().find(|tx| {
                                    l2_gateway::derive_challenge_tag_bytes(tx)
                                        .is_ok_and(|ds| derive_slot(&intent_snapshot.anchor_id, &ds) == slot)
                                })
                            })
                            .map(|tx| tx.t_id.clone())
                            .unwrap_or_else(|| {
                                bs58::encode(expected_hops_vec[hop_idx].child_lock).into_string()
                            });
                        (slot, hop_tid, bs58::encode(obs_child).into_string(), reason)
                    })
                })
            };

            if !verified_conflicts.is_empty() || proven_conflict.is_some() {
                let observed_child = if !verified_conflicts.is_empty() {
                    let primary_conf_r = verified_conflicts
                        .iter()
                        .find(|(_, _, hop_tx, _)| hop_tx.t_id == target_child_b58)
                        .or_else(|| verified_conflicts.first())
                        .map(|(conf_r, _, _, _)| conf_r)
                        .expect("verified_conflicts checked non-empty");
                    bs58::encode(primary_conf_r.child_lock).into_string()
                } else {
                    proven_conflict.as_ref().unwrap().2.clone()
                };
                let res = IntentTerminalResolution::Conflicted {
                    resolved_at_ms: now_ms,
                    observed_child: observed_child.clone(),
                };
                let mut excluded_sorted: Vec<humoco_proto::LockPubKey> =
                    equivocating_pubs.into_iter().collect();
                excluded_sorted.sort_unstable();
                if let Some(intent_mut) = wallet.profile.l2_send_intents.get_mut(local_id) {
                    intent_mut.manifest = eval_manifest.clone();
                    intent_mut.collected_receipts = combined;
                    intent_mut.mismatched_first_write_receipts.clear();
                    intent_mut.conflict_seen_receipts = retained_conflict_seen;
                    intent_mut.excluded_equivocating_pubs = excluded_sorted;
                    intent_mut.created_change_local_id = None;
                    intent_mut.terminal_resolution = Some(res.clone());
                }
                let quarantine_for_conflict =
                    |wallet: &mut crate::wallet::Wallet,
                     lid: &str,
                     hop_tid: &str,
                     reason: String,
                     allow_pre_spend_without_hop: bool| {
                        let Some(inst) = wallet.voucher_store.vouchers.get(lid) else {
                            return;
                        };
                        let hop_pos_opt =
                            inst.voucher.transactions.iter().position(|t| t.t_id == hop_tid);
                        if let Some(pos) = hop_pos_opt
                            && wallet.is_hop_locally_final(&inst.voucher, pos)
                        {
                            // #19: Never overwrite locally Online-Green-finalized hop.
                            return;
                        }
                        let effective_tid = if hop_pos_opt.is_some() {
                            Some(hop_tid)
                        } else if allow_pre_spend_without_hop
                            && !matches!(
                                inst.status,
                                crate::wallet::instance::VoucherStatus::Archived
                            )
                        {
                            None
                        } else {
                            // Never stamp a nonexistent child `conflict_tx_id` onto an Archived
                            // pre-spend parent or unrelated sibling (#19).
                            return;
                        };
                        let mut emitted_event = None;
                        if let Some(inst_mut) = wallet.voucher_store.vouchers.get_mut(lid) {
                            let transitioned = crate::wallet::transactions::conflicts::quarantine_instance_preserving_earliest_hop(
                                inst_mut,
                                reason,
                                effective_tid,
                            );
                            if transitioned {
                                let bff_data = crate::models::wallet_event::EventBffData {
                                    display_currency: crate::wallet::format_bff_name(
                                        inst_mut
                                            .voucher
                                            .nominal_value
                                            .abbreviation
                                            .as_deref()
                                            .unwrap_or(&inst_mut.voucher.nominal_value.unit),
                                        inst_mut.voucher.non_redeemable_test_voucher,
                                    ),
                                    amount: inst_mut.voucher.nominal_value.amount.clone(),
                                    is_test_voucher: inst_mut.voucher.non_redeemable_test_voucher,
                                    counterparty_id: None,
                                    counterparty_name: None,
                                };
                                emitted_event = Some((
                                    inst_mut.local_instance_id.clone(),
                                    inst_mut.voucher.voucher_id.clone(),
                                    bff_data,
                                ));
                            }
                        }
                        if let Some((elid, evid, bff)) = emitted_event {
                            wallet.emit_event(
                                crate::models::wallet_event::WalletEventType::VoucherQuarantined,
                                &elid,
                                &evid,
                                bff,
                            );
                        }
                    };

                // #12a: Always revoke any tainted Pool-2 finality BEFORE running either conflict
                // quarantine branch so a competing LockEntry accompanying a proven quorum never
                // bypasses finality revocation and leaves split-change Active.
                if let Some((conflict_slot, _, _, _)) = &proven_conflict
                    && let Some(ref init_t_id) = init_t_id_for_qc
                    && let Some(fin_map) = wallet.profile.l2_finalized_hops.get_mut(init_t_id)
                {
                    fin_map.remove(&hex::encode(conflict_slot));
                }

                if !verified_conflicts.is_empty() {
                    let verification_voucher = verification_voucher_opt.as_ref().unwrap().clone();
                    for (conf_r, comp_entry, hop_tx, hop_ds_tag) in verified_conflicts {
                        let branch_child = bs58::encode(conf_r.child_lock).into_string();
                        let q_reason = format!(
                            "Sync Lock ConflictSeen observed competing lock {}",
                            branch_child
                        );
                        quarantine_for_conflict(wallet, local_id, &hop_tx.t_id, q_reason.clone(), true);
                        if let Some(inst) = &resolved_inst_opt
                            && inst.local_instance_id != local_id
                        {
                            quarantine_for_conflict(
                                wallet,
                                &inst.local_instance_id,
                                &hop_tx.t_id,
                                q_reason.clone(),
                                false,
                            );
                        }
                        if let Some(change_id) = &intent_snapshot.created_change_local_id {
                            quarantine_for_conflict(
                                wallet,
                                change_id,
                                &hop_tx.t_id,
                                "Parent split branch conflicted via Sync Lock ConflictSeen".to_string(),
                                false,
                            );
                        }
                        // #5 / #11 / #14d: Unified competing-entry propagation across all unfinalized
                        // siblings + best-effort SST V5 extraction with dynamic role and 5y retention.
                        wallet.apply_verified_competing_l2_entry(
                            &intent_snapshot.anchor_id,
                            &hop_ds_tag,
                            &comp_entry,
                            &hop_tx,
                            &verification_voucher,
                            Some(&eval_manifest.authority.creator_mig_pub),
                            0,
                            &q_reason,
                            Some(local_id),
                            identity,
                        );
                    }
                } else if let Some((conflict_slot, hop_tid, _, q_reason)) = proven_conflict {
                    // #12a: Committee equivocation / proven quorum conflict revokes any tainted
                    // Pool-2 finality on `conflict_slot` before quarantining local_id, change_id,
                    // and any non-archived descendants sharing `hop_tid`.
                    if let Some(ref init_t_id) = init_t_id_for_qc
                        && let Some(fin_map) = wallet.profile.l2_finalized_hops.get_mut(init_t_id)
                    {
                        fin_map.remove(&hex::encode(conflict_slot));
                    }
                    quarantine_for_conflict(wallet, local_id, &hop_tid, q_reason.clone(), true);
                    if let Some(inst) = &resolved_inst_opt
                        && inst.local_instance_id != local_id
                    {
                        quarantine_for_conflict(
                            wallet,
                            &inst.local_instance_id,
                            &hop_tid,
                            q_reason.clone(),
                            false,
                        );
                    }
                    if let Some(change_id) = &intent_snapshot.created_change_local_id {
                        quarantine_for_conflict(
                            wallet,
                            change_id,
                            &hop_tid,
                            q_reason.clone(),
                            false,
                        );
                    }
                    let affected_ids: Vec<String> = wallet
                        .voucher_store
                        .vouchers
                        .values()
                        .filter(|inst| {
                            !matches!(inst.status, crate::wallet::instance::VoucherStatus::Archived)
                                && inst.voucher.transactions.iter().any(|t| t.t_id == hop_tid)
                        })
                        .map(|inst| inst.local_instance_id.clone())
                        .collect();
                    for lid in affected_ids {
                        quarantine_for_conflict(wallet, &lid, &hop_tid, q_reason.clone(), false);
                    }
                }
                // #11: Never leave an unfinalized split-change voucher `Active` on a Conflicted
                // intent when its status was neither Quarantined nor Archived.
                if let Some(change_id) = &intent_snapshot.created_change_local_id
                    && let Some(change_inst) = wallet.voucher_store.vouchers.get(change_id)
                    && !matches!(
                        change_inst.status,
                        crate::wallet::instance::VoucherStatus::Quarantined { .. }
                            | crate::wallet::instance::VoucherStatus::Archived
                    )
                    && !(0..change_inst.voucher.transactions.len())
                        .all(|pos| wallet.is_hop_locally_final(&change_inst.voucher, pos))
                    && let Some(restore_status) =
                        crate::wallet::instance::PendingRestoreStatus::from_restorable_status(
                            &change_inst.status,
                        )
                {
                    wallet.update_voucher_status(
                        change_id,
                        crate::wallet::instance::VoucherStatus::PendingReconciliation {
                            has_l2_anchor: true,
                            restore_status,
                        },
                    );
                }
                return TransactionOutcome::Commit((Some(res), equiv_proofs));
            }

            // Dedup receipts per (lock_pub, slot) for the active manifest revision and active
            // committee only, strictly binding `(child_lock, entry_hash)` so forged/mismatched
            // FirstWrite receipts can never leak into `Confirmed`, while preserving mismatched
            // FirstWrite receipts against `eval_manifest.revision` (#8 / W8-#12a) so multi-wave
            // post-rotation competing quorums accumulate cleanly on already-Confirmed intents.
            let active_revision = intent_snapshot.manifest.revision;
            let eval_revision = eval_manifest.revision;
            let intent_slots: HashSet<[u8; 32]> = expected_by_slot.keys().copied().collect();
            let mut deduped: Vec<LockReceipt> = Vec::new();
            let mut retained_mismatched: Vec<LockReceipt> = Vec::new();
            let mut seen_pub_slots = HashSet::new();
            let mut seen_mismatched_pub_slots = HashSet::new();
            let mut target_seen_pubs = HashSet::new();
            for r in combined {
                if r.kind == LockReceiptKind::FirstWrite
                    && committee.contains(&r.lock_pub)
                    && !equivocating_pubs.contains(&r.lock_pub)
                    && let Some(&(cl, eh)) = expected_by_slot.get(&r.slot)
                {
                    if r.manifest_revision == active_revision
                        && r.child_lock == cl
                        && r.entry_hash == eh
                    {
                        if seen_pub_slots.insert((r.lock_pub, r.slot)) {
                            if r.slot == target_entry.slot {
                                target_seen_pubs.insert(r.lock_pub);
                            }
                            deduped.push(r);
                        }
                    } else if r.manifest_revision == eval_revision
                        && (r.child_lock != cl || r.entry_hash != eh)
                        && seen_mismatched_pub_slots.insert((r.lock_pub, r.slot))
                    {
                        retained_mismatched.push(r);
                    }
                }
            }

            let terminal = if target_seen_pubs.len() >= usize::from(committee.threshold) {
                Some(
                    match intent_snapshot.terminal_resolution {
                        Some(IntentTerminalResolution::Confirmed { resolved_at_ms }) => {
                            IntentTerminalResolution::Confirmed { resolved_at_ms }
                        }
                        _ => IntentTerminalResolution::Confirmed {
                            resolved_at_ms: now_ms,
                        },
                    },
                )
            } else if let Some(IntentTerminalResolution::Confirmed { resolved_at_ms }) =
                intent_snapshot.terminal_resolution
            {
                Some(IntentTerminalResolution::Confirmed { resolved_at_ms })
            } else {
                None
            };

            if let Some(init_t_id) = init_t_id_for_qc {
                if let Err(err) = wallet.merge_and_prune_l2_receipts(
                    &init_t_id,
                    &deduped,
                    &intent_snapshot.manifest,
                    &intent_snapshot.anchor_id,
                    Some(&intent_slots),
                ) {
                    return TransactionOutcome::Rollback(err);
                }
                // #9 / #2: Only promote Pool 2 (`l2_finalized_hops`) when an explicit trust policy
                // is provided AND full-chain evaluation (0..=k) passes `Confirmed` under that
                // policy; evaluate unfiltered `equiv_scan_receipts` + `retained_conflict_seen` so
                // cross-revision competing quorums remain visible before `equivocating_pubs`
                // exclusion applies to active Green-Rule counts.
                if terminal.is_some()
                    && let Some(ref tp) = trust_policy
                    && let Some(active_inst) = intent_snapshot
                        .created_change_local_id
                        .as_deref()
                        .and_then(|cid| wallet.voucher_store.vouchers.get(cid))
                        .or_else(|| wallet.voucher_store.vouchers.get(local_id))
                        .filter(|inst| {
                            !matches!(inst.status, crate::wallet::instance::VoucherStatus::Archived)
                        })
                {
                    let init_mig_sig = wallet
                        .profile
                        .l2_root_mig_sigs
                        .get(&init_t_id)
                        .map(|h| humoco_proto::types::decode_hex_fixed::<64>(h))
                        .transpose()
                        .map_err(|e| invalid(&format!("invalid root_mig_sig hex: {e}")));
                    let init_mig_sig = match init_mig_sig {
                        Ok(s) => s,
                        Err(e) => return TransactionOutcome::Rollback(e),
                    };
                    let expected_hops = match l2_gateway::compute_voucher_expected_hop_locks(
                        &active_inst.voucher,
                        &wallet.profile.l2_causal_outputs,
                        init_mig_sig,
                    ) {
                        Ok(h) => h,
                        Err(e) => return TransactionOutcome::Rollback(e),
                    };
                    let mut eval_receipts = equiv_scan_receipts;
                    eval_receipts.extend(retained_conflict_seen.iter().cloned());
                    let checkout_policy = l2_gateway::CheckoutTrustPolicy {
                        merchant_id: &identity.user_id,
                        base_trusted_keys: &tp.base_trusted_keys,
                        independently_pinned_creator_keys: &tp.independently_pinned_creator_keys,
                        trusted_guarantor_ids: &tp.trusted_guarantor_ids,
                    };
                    if matches!(
                        l2_gateway::evaluate_voucher_chain_checkout_with_nonce(
                            &active_inst.voucher,
                            &eval_manifest,
                            &expected_hops,
                            wallet.profile.l2_finalized_hops.get(&init_t_id),
                            None,
                            &eval_receipts,
                            conflicting_entries,
                            checkout_policy,
                            Some(&equivocating_pubs),
                        )
                        .0,
                        crate::models::layer2_api::L2ProcessingOutcome::Confirmed { .. }
                    ) {
                        let fin_map = l2_gateway::expected_hops_to_finalized_map(&expected_hops);
                        if let Err(err) =
                            wallet.record_l2_finalized_hop_entries(&init_t_id, &fin_map)
                        {
                            return TransactionOutcome::Rollback(err);
                        }
                    }
                }
            }

            let mut excluded_sorted: Vec<humoco_proto::LockPubKey> =
                equivocating_pubs.into_iter().collect();
            excluded_sorted.sort_unstable();
            if let Some(intent_mut) = wallet.profile.l2_send_intents.get_mut(local_id) {
                if !was_confirmed || eval_manifest.revision == intent_snapshot.manifest.revision {
                    intent_mut.manifest = eval_manifest;
                    intent_mut.collected_receipts = deduped;
                }
                intent_mut.mismatched_first_write_receipts = retained_mismatched;
                intent_mut.conflict_seen_receipts = retained_conflict_seen;
                intent_mut.excluded_equivocating_pubs = excluded_sorted;
                intent_mut.terminal_resolution = terminal.clone();
            }
            TransactionOutcome::Commit((terminal, equiv_proofs))
        })
    }

    /// Checks and marks the intent Expired if physical root validity has passed, clamping
    /// evaluation to the Law-4 conservative seal bound so moderate forward clock jumps cannot
    /// prematurely expire active L2 intents or advance `WalletSeal` timestamps (#9).
    pub fn expire_intent_if_overdue(
        &mut self,
        local_id: &str,
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<Option<IntentTerminalResolution>, Error> {
        self.require_access_mode(crate::storage::AccessMode::ReceiveOnly, password)?;
        self.with_transactional_mut(password, |wallet, _, _, _| {
            let Some(bound_ms) = wallet.conservative_cleanup_now_ms() else {
                return TransactionOutcome::Abort(None);
            };
            let effective_now_ms = now_ms.min(bound_ms);
            let Some(intent) = wallet.profile.l2_send_intents.get_mut(local_id) else {
                return TransactionOutcome::Abort(None);
            };
            if let Some(res) = &intent.terminal_resolution {
                return TransactionOutcome::Abort(Some(res.clone()));
            }
            let deadline_ms = intent
                .retention_deadline_ms()
                .unwrap_or(intent.root_valid_until_ms)
                .max(intent.root_valid_until_ms);
            if effective_now_ms >= deadline_ms {
                let res = IntentTerminalResolution::Expired {
                    resolved_at_ms: effective_now_ms,
                };
                intent.terminal_resolution = Some(res.clone());
                TransactionOutcome::CommitWithSealPolicy {
                    value: Some(res),
                    policy: crate::storage::seal_service::SealTimestampPolicy::AlwaysPreserve,
                }
            } else {
                TransactionOutcome::Abort(None)
            }
        })
    }

    /// Cleans up terminally resolved intents past `max_retain_ms`, respecting the Law-4
    /// conservative cleanup bound and preserving the `WalletSeal` timestamp (#9).
    pub fn cleanup_terminal_intents(
        &mut self,
        max_retain_ms: u64,
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<usize, Error> {
        self.require_access_mode(crate::storage::AccessMode::ReceiveOnly, password)?;
        let mut wallet_snapshot = self.get_wallet()?.clone();
        let Some(snap_bound_ms) = wallet_snapshot.conservative_cleanup_now_ms() else {
            return Ok(0);
        };
        let snap_effective_now_ms = now_ms.min(snap_bound_ms);
        let needs_cleanup = wallet_snapshot
            .profile
            .l2_send_intents
            .values()
            .any(|intent| {
                if let Some(res) = &intent.terminal_resolution {
                    !matches!(res, IntentTerminalResolution::Conflicted { .. })
                        && snap_effective_now_ms
                            >= terminal_resolved_at(res).saturating_add(max_retain_ms)
                } else {
                    false
                }
            });
        if !needs_cleanup {
            return Ok(0);
        }
        self.with_transactional_mut(password, |wallet, _, _, _| {
            let Some(bound_ms) = wallet.conservative_cleanup_now_ms() else {
                return TransactionOutcome::Abort(0);
            };
            let effective_now_ms = now_ms.min(bound_ms);
            let initial_count = wallet.profile.l2_send_intents.len();
            wallet.profile.l2_send_intents.retain(|_, intent| {
                if let Some(res) = &intent.terminal_resolution {
                    matches!(res, IntentTerminalResolution::Conflicted { .. })
                        || effective_now_ms
                            < terminal_resolved_at(res).saturating_add(max_retain_ms)
                } else {
                    true
                }
            });
            let removed = initial_count.saturating_sub(wallet.profile.l2_send_intents.len());
            if removed == 0 {
                TransactionOutcome::Abort(0)
            } else {
                TransactionOutcome::CommitWithSealPolicy {
                    value: removed,
                    policy: crate::storage::seal_service::SealTimestampPolicy::AlwaysPreserve,
                }
            }
        })
    }

    /// Explicitly marks an unconflicted pending L2 send intent as abandoned by the user
    /// when the Sync-Lock committee quorum is permanently unreachable, unblocking split change.
    pub fn abandon_dead_quorum_l2_intent(
        &mut self,
        local_id: &str,
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<IntentTerminalResolution, Error> {
        self.require_access_mode(crate::storage::AccessMode::Full, password)?;
        self.with_transactional_mut(password, |wallet, _, _, _| {
            let Some(intent) = wallet.profile.l2_send_intents.get_mut(local_id) else {
                return TransactionOutcome::Abort(Err(invalid("unknown L2 send intent")));
            };
            if let Some(existing) = &intent.terminal_resolution {
                if matches!(existing, IntentTerminalResolution::Conflicted { .. }) {
                    return TransactionOutcome::Abort(Err(invalid(
                        "conflicted L2 send intent cannot be abandoned",
                    )));
                }
                return TransactionOutcome::Abort(Ok(existing.clone()));
            }
            let res = IntentTerminalResolution::AbandonedByUser {
                resolved_at_ms: now_ms,
            };
            intent.terminal_resolution = Some(res.clone());
            TransactionOutcome::Commit(Ok(res))
        })?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        models::profile::PublicProfile,
        models::voucher::{NewVoucherData, ValueDefinition},
        test_utils::{ACTORS, FREETALER_STANDARD, setup_service_with_profile},
    };
    use ed25519_dalek::{Signer, SigningKey};
    use humoco_proto::{
        AnchorAuthority, AnchorManifest, GenesisTicket, LockReceiptKind, NominatedBy,
        derive_bucket, derive_slot, encode_quarter,
    };
    use tempfile::tempdir;

    fn intent_fixture(
        dir: &std::path::Path,
    ) -> (
        AppService,
        [SigningKey; 3],
        AnchorManifest,
        HashMap<String, String>,
    ) {
        crate::set_signature_bypass(false);
        let (standard, _) = (*FREETALER_STANDARD).clone();
        let toml = std::fs::read_to_string(format!(
            "{}/voucher_standards/freetaler_v1/standard.toml",
            env!("CARGO_MANIFEST_DIR")
        ))
        .unwrap();
        let mut standards = HashMap::new();
        standards.insert(standard.immutable.identity.uuid.clone(), toml);
        let (mut app, _) = setup_service_with_profile(dir, &ACTORS.alice, "Alice", "pw");

        let keys = [
            SigningKey::from_bytes(&[1; 32]),
            SigningKey::from_bytes(&[2; 32]),
            SigningKey::from_bytes(&[3; 32]),
        ];
        let creator_mig_sk = SigningKey::from_bytes(&[9; 32]);
        let g_mig_sk = SigningKey::from_bytes(&[10; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![
                crate::test_utils::signed_server_entry(
                    "https://s1.example/sync.php",
                    "https://s1.example/locks",
                    &keys[0],
                    keys[0].verifying_key().to_bytes(),
                    NominatedBy::Creator,
                ),
                crate::test_utils::signed_server_entry(
                    "https://s2.example/sync.php",
                    "https://s2.example/locks",
                    &keys[1],
                    keys[1].verifying_key().to_bytes(),
                    NominatedBy::Cosigner(0),
                ),
                crate::test_utils::signed_server_entry(
                    "https://s3.example/sync.php",
                    "https://s3.example/locks",
                    &keys[2],
                    keys[2].verifying_key().to_bytes(),
                    NominatedBy::Cosigner(0),
                ),
            ],
            authority: AnchorAuthority {
                creator_mig_pub: creator_mig_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![g_mig_sk.verifying_key().to_bytes()],
            },
            migration_chain: vec![],
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: retain_q,
        };
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let tickets: Vec<GenesisTicket> = keys
            .iter()
            .map(|sk| {
                let mut t = GenesisTicket {
                    anchor_id,
                    retain_until_quarter: retain_q,
                    issued_at: 1_760_000_000,
                    lock_pub: sk.verifying_key().to_bytes(),
                    bound_root_slot: None,
                    sig: [0; 64],
                };
                t.sig = sk.sign(&t.digest()).to_bytes();
                t
            })
            .collect();
        app.register_l2_anchor_template(manifest.clone(), tickets, Some("pw"))
            .unwrap();
        let toml_str = standards.values().next().unwrap().clone();
        let v = app
            .create_new_voucher(
                &toml_str,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(ACTORS.alice.identity.user_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "100.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    layer2_anchor: Some(anchor_id),
                    non_redeemable_test_voucher: true,
                    ..Default::default()
                },
                Some("pw"),
            )
            .unwrap();
        let init = &v.transactions[0];
        let root_slot = derive_slot(
            &anchor_id,
            &crate::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
        );
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            init.sender_ephemeral_pub.as_deref().unwrap(),
            "gp",
        )
        .unwrap();
        let rms = l2_gateway::sign_root_mig_auth(&creator_mig_sk, &anchor_id, &root_slot, &gen_pub);
        app.register_l2_root_mig_sig(&init.t_id, rms, Some("pw"))
            .unwrap();
        (app, keys, manifest, standards)
    }

    fn make_receipt(
        sk: &SigningKey,
        intent: &L2SendIntent,
        kind: LockReceiptKind,
        child: [u8; 32],
        eh: [u8; 32],
        nonce: [u8; 32],
    ) -> LockReceipt {
        let entry = intent.entries.last().unwrap();
        let lock_pub = sk.verifying_key().to_bytes();
        let mut r = LockReceipt {
            kind,
            lock_pub,
            bucket: derive_bucket(&intent.anchor_id, &lock_pub),
            slot: entry.slot,
            child_lock: child,
            entry_hash: eh,
            retain_until_quarter: intent.manifest.retain_until_quarter,
            manifest_revision: intent.manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        r
    }

    #[test]
    fn mandatory_1_to_n_completion_and_equivocation_detection() {
        let dir = tempdir().unwrap();
        let (mut app, keys, _manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();

        let _res = app
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: ACTORS.bob.identity.user_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: local_id.clone(),
                        amount_to_send: "40.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                &standards,
                None,
                Some("pw"),
                0,
            )
            .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let entry = intent.entries.last().unwrap().clone();
        let eh = entry.entry_hash().unwrap();
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let nonce1 = [0xAA; 32];

        // 1/3 receipt only (< Q=2): stays unresolved until quorum Q completes!
        let r0 = make_receipt(
            &keys[0],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce1,
        );
        let (term1, eq1) = app
            .record_intent_server_receipts(&local_id, &nonce1, &[r0], &[], now_ms, Some("pw"))
            .unwrap();
        assert!(term1.is_none());
        assert!(eq1.is_empty());
        assert_eq!(app.unresolved_l2_send_intents().unwrap().len(), 1);

        // Missing server requests returns S1 and S2; 2nd server reaches quorum Q=2 -> Confirmed!
        let nonce2 = [0xBB; 32];
        let remaining = app
            .build_intent_committee_requests(&local_id, &nonce2, &HashMap::new(), true)
            .unwrap();
        assert_eq!(remaining.len(), 2);

        let r1 = make_receipt(
            &keys[1],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce2,
        );
        let (term2, eq2) = app
            .record_intent_server_receipts(&local_id, &nonce2, &[r1], &[], now_ms + 1, Some("pw"))
            .unwrap();
        assert!(matches!(
            term2,
            Some(IntentTerminalResolution::Confirmed { .. })
        ));
        assert!(eq2.is_empty());
        assert!(app.unresolved_l2_send_intents().unwrap().is_empty());

        // Remaining server S2 is still selectable if best-effort delivery continues.
        let rem_after = app
            .build_intent_committee_requests(&local_id, &nonce2, &HashMap::new(), true)
            .unwrap();
        assert_eq!(rem_after.len(), 1);
        assert_eq!(rem_after[0].0.lock_pub, keys[2].verifying_key().to_bytes());
    }

    #[test]
    fn equivocating_server_during_completion_returns_equivocation_proof() {
        let dir = tempdir().unwrap();
        let (mut app, keys, _manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "100.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let entry = intent.entries.last().unwrap().clone();
        let eh = entry.entry_hash().unwrap();
        let n1 = [0x12; 32];
        let n2 = [0x34; 32];

        let r0_good = make_receipt(
            &keys[0],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            n1,
        );
        app.record_intent_server_receipts(&local_id, &n1, &[r0_good], &[], 100, Some("pw"))
            .unwrap();

        let r0_evil = make_receipt(
            &keys[0],
            &intent,
            LockReceiptKind::FirstWrite,
            [0xEE; 32],
            [0xFE; 32],
            n2,
        );
        let (term, eq) = app
            .record_intent_server_receipts(&local_id, &n2, &[r0_evil], &[], 200, Some("pw"))
            .unwrap();
        assert!(
            term.is_none(),
            "lying server equivocation without competing L1 entry must not mark intent Conflicted"
        );
        assert_eq!(eq.len(), 1, "must return EquivocationProof");
        assert_eq!(eq[0].verify().unwrap(), keys[0].verifying_key().to_bytes());
    }

    #[test]
    fn mixed_anchored_and_offline_bundle_stages_only_anchored_intent() {
        let dir = tempdir().unwrap();
        let (mut app, _keys, _manifest, standards) = intent_fixture(dir.path());
        let toml_str = standards.values().next().unwrap().clone();

        // Issue a second voucher WITHOUT layer2_anchor (offline N=0)
        app.create_new_voucher(
            &toml_str,
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: None,
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();

        let (anchored_lid, offline_lid) = app
            .with_wallet(|w| {
                let mut anchored = None;
                let mut offline = None;
                for (lid, inst) in &w.voucher_store.vouchers {
                    if inst.voucher.layer2_anchor.is_some() {
                        anchored = Some(lid.clone());
                    } else {
                        offline = Some(lid.clone());
                    }
                }
                (anchored.unwrap(), offline.unwrap())
            })
            .unwrap();

        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![
                    crate::wallet::types::SourceTransfer {
                        local_instance_id: anchored_lid.clone(),
                        amount_to_send: "100.00".into(),
                    },
                    crate::wallet::types::SourceTransfer {
                        local_instance_id: offline_lid.clone(),
                        amount_to_send: "50.00".into(),
                    },
                ],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        assert!(app.pending_l2_send_intent(&anchored_lid).is_ok());
        match app.pending_l2_send_intent(&offline_lid) {
            Err(Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg)))
                if msg == "pending intent missing" => {}
            other => panic!(
                "Expected SecurityViolation(\"pending intent missing\"), got: {:?}",
                other
            ),
        }
        assert_eq!(app.unresolved_l2_send_intents().unwrap().len(), 1);
    }

    fn setup_guarantor_signed_anchored_voucher_for_bob(
        app: &mut AppService,
        keys: &[SigningKey; 3],
        manifest: &AnchorManifest,
        standards: &HashMap<String, String>,
    ) -> (
        tempfile::TempDir,
        tempfile::TempDir,
        AppService,
        String,
        String,
    ) {
        let anchor_id = manifest.rev1_anchor_id().unwrap();

        let dir_g = tempdir().unwrap();
        let (mut app_g, _) =
            setup_service_with_profile(dir_g.path(), &ACTORS.guarantor1, "G1", "pw");
        let dir_bob = tempdir().unwrap();
        let (mut app_bob, _) = setup_service_with_profile(dir_bob.path(), &ACTORS.bob, "Bob", "pw");

        let alice_uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let bob_uid = app_bob
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();
        let g1_uid = app_g.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let (v_init, root_mig_sig) = app
            .with_wallet(|w| {
                let v = w
                    .voucher_store
                    .vouchers
                    .values()
                    .next()
                    .unwrap()
                    .voucher
                    .clone();
                let sig = w.profile.l2_root_mig_sigs[&v.transactions[0].t_id].clone();
                (v, sig)
            })
            .unwrap();
        let init_t_id = v_init.transactions[0].t_id.clone();

        // Guarantor signs v_init and Alice attaches signature
        let guarantor_details = app_g
            .with_wallet(|w| w.profile.to_public_profile_with_id(false))
            .unwrap();
        let sig_bytes = app_g
            .create_detached_signature_response_bundle(
                &v_init,
                "guarantor",
                None,
                Some(guarantor_details),
                crate::models::secure_container::ContainerConfig::TargetDid(
                    alice_uid,
                    crate::models::secure_container::PrivacyMode::TrialDecryption,
                ),
                Some("pw"),
            )
            .unwrap();
        let updated_alice_lid = app
            .process_and_attach_signature(&sig_bytes, standards, None, Some("pw"))
            .unwrap();

        // Alice transfers full 100.00 voucher to Bob using DurableIntent so we get causal proofs + entries [0, 1]
        let transfer_res = app
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: bob_uid,
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: updated_alice_lid.clone(),
                        amount_to_send: "100.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                standards,
                None,
                Some("pw"),
                0,
            )
            .unwrap();
        let alice_intent = app.pending_l2_send_intent(&updated_alice_lid).unwrap();
        assert_eq!(alice_intent.entries.len(), 2);

        app_bob
            .register_l2_anchor_template(
                manifest.clone(),
                app.with_wallet(|w| {
                    w.profile
                        .l2_genesis_tickets
                        .get(&hex::encode(anchor_id))
                        .cloned()
                        .unwrap()
                })
                .unwrap(),
                Some("pw"),
            )
            .unwrap();
        let _ = root_mig_sig;

        // Build valid QuorumCertificates for hop 0 (init) and hop 1 (transfer)
        let qc_nonce = [0x61; 32];
        let qcs: Vec<humoco_proto::QuorumCertificate> = alice_intent
            .entries
            .iter()
            .map(|entry| {
                let eh = entry.entry_hash().unwrap();
                let receipts = keys[..2]
                    .iter()
                    .map(|sk| {
                        let lock_pub = sk.verifying_key().to_bytes();
                        let mut r = LockReceipt {
                            kind: LockReceiptKind::FirstWrite,
                            lock_pub,
                            bucket: derive_bucket(&anchor_id, &lock_pub),
                            slot: entry.slot,
                            child_lock: entry.child_lock,
                            entry_hash: eh,
                            retain_until_quarter: manifest.retain_until_quarter,
                            manifest_revision: manifest.revision,
                            write_seq: 1,
                            bucket_head: [0x11; 32],
                            recipient_nonce: qc_nonce,
                            sig: [0; 64],
                        };
                        r.sig = sk.sign(&r.digest()).to_bytes();
                        r
                    })
                    .collect();
                humoco_proto::QuorumCertificate {
                    slot: entry.slot,
                    child_lock: entry.child_lock,
                    receipts,
                }
            })
            .collect();
        app_bob
            .record_l2_quorum_certificates(&init_t_id, qcs, Some("pw"))
            .unwrap();

        let recv = app_bob
            .receive_bundle(
                &transfer_res.bundle_bytes,
                standards,
                None,
                Some("pw"),
                false,
            )
            .unwrap();
        let bob_local_id = recv.involved_vouchers[0].clone();
        (dir_g, dir_bob, app_bob, bob_local_id, g1_uid)
    }

    #[test]
    fn partial_guarantor_claim_stages_durable_intent_and_quarantines_on_hop0_conflict() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let toml_str = standards.values().next().unwrap().clone();
        let (_dir_g, _dir_bob, mut app_bob, bob_local_id, g1_uid) =
            setup_guarantor_signed_anchored_voucher_for_bob(&mut app, &keys, &manifest, &standards);

        let base_bob_v = app_bob
            .with_wallet(|w| w.voucher_store.vouchers[&bob_local_id].voucher.clone())
            .unwrap();
        let (bob_holder, bob_id) = app_bob
            .with_unlocked_ref(|w, id, _| {
                Ok((w.rederive_secret_seed(&base_bob_v, id).unwrap(), id.clone()))
            })
            .unwrap();
        let comp_entry = build_valid_competing_entry_for_slot(
            &base_bob_v,
            2,
            &bob_holder,
            &bob_id,
            "30.00",
            None,
            &standards,
        );

        // Execute partial guarantor claim (40.00 of 100.00) with DurableIntent
        let (_claim_res, claim_intent_opt) = app_bob
            .create_guarantor_claim_bundle(
                &bob_local_id,
                &g1_uid,
                "40.00",
                &toml_str,
                Some(true),
                None,
                crate::wallet::L2TransferMode::DurableIntent(0),
                None,
                Some("pw"),
            )
            .unwrap();
        let claim_intent = claim_intent_opt.expect("anchored guarantor claim must stage L2 intent");
        assert_eq!(
            claim_intent.entries.len(),
            4,
            "self-contained partial claim intent must cover init..=claim hops (0..=3)"
        );
        let claim_reqs = app_bob
            .build_intent_committee_requests(
                &claim_intent.local_instance_id,
                &[0x44; 32],
                &HashMap::new(),
                true,
            )
            .unwrap();
        assert_eq!(
            claim_reqs[0].1.entries.len(),
            2,
            "Q-server S1 gets split + claim"
        );
        assert_eq!(
            claim_reqs[1].1.entries.len(),
            2,
            "Q-server S2 gets split + claim"
        );
        assert_eq!(
            claim_reqs[2].1.entries.len(),
            4,
            "lagging server S3 gets full 0..=3 catchup"
        );
        let change_id = claim_intent
            .created_change_local_id
            .clone()
            .expect("partial guarantor claim intent must track created change local ID");

        // Spending the split change must be blocked while the partial claim L2 intent is pending!
        let blocked_err = app_bob
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: ACTORS.charlie.identity.user_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: change_id.clone(),
                        amount_to_send: "20.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                &standards,
                None,
                Some("pw"),
                0,
            )
            .unwrap_err();
        assert!(
            matches!(
                blocked_err,
                Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg))
                    if msg == "Split change voucher is blocked by unresolved or conflicted parent intent"
            ),
            "Expected exact blocked split-change SecurityViolation, got: {blocked_err:?}"
        );

        // Server reports ConflictSeen on the split entry (entries[2].slot) with real competing LockEntry!
        let _split_entry = &claim_intent.entries[2];
        assert_eq!(comp_entry.slot, _split_entry.slot);
        let nonce = [0x55; 32];
        let lock_pub = keys[0].verifying_key().to_bytes();
        let mut hop0_conflict = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub,
            bucket: derive_bucket(&claim_intent.anchor_id, &lock_pub),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: claim_intent.manifest.retain_until_quarter,
            manifest_revision: claim_intent.manifest.revision,
            write_seq: 2,
            bucket_head: [0x22; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        hop0_conflict.sig = keys[0].sign(&hop0_conflict.digest()).to_bytes();

        let (term, _) = app_bob
            .record_intent_server_receipts(
                &claim_intent.local_instance_id,
                &nonce,
                &[hop0_conflict],
                std::slice::from_ref(&comp_entry),
                999,
                Some("pw"),
            )
            .unwrap();
        assert!(matches!(
            term,
            Some(IntentTerminalResolution::Conflicted { .. })
        ));

        app_bob
            .with_wallet(|w| {
                assert_eq!(
                    claim_intent.local_instance_id, bob_local_id,
                    "M7c: claim intent must be keyed by the input local_instance_id"
                );
                let target_tid =
                    bs58::encode(claim_intent.entries.last().unwrap().child_lock).into_string();
                let claimed_inst = w
                    .voucher_store
                    .vouchers
                    .values()
                    .find(|inst| {
                        inst.voucher
                            .transactions
                            .iter()
                            .any(|t| t.t_id == target_tid)
                    })
                    .expect(
                        "archived claimed voucher instance must remain present and quarantined",
                    );
                assert!(matches!(
                    claimed_inst.status,
                    crate::wallet::instance::VoucherStatus::Quarantined { .. }
                ));
                assert!(matches!(
                    w.voucher_store.vouchers[&change_id].status,
                    crate::wallet::instance::VoucherStatus::Quarantined { .. }
                ));
            })
            .unwrap();
    }

    #[test]
    fn plan03_split_change_unblocks_at_target_slot_quorum_while_intent_stays_active_for_nth_server()
    {
        let dir = tempdir().unwrap();
        let (mut app, keys, _manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();

        // Split 100.00 -> send 40.00 to Bob, keeping 60.00 split-change locally.
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let change_id = intent
            .created_change_local_id
            .clone()
            .expect("split must populate created_change_local_id");
        assert!(!intent.has_target_slot_quorum());

        // 1/3 receipts (< threshold=2) MUST keep change blocked
        let entry = intent.entries.last().unwrap().clone();
        let eh = entry.entry_hash().unwrap();
        let nonce1 = [0x41; 32];
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let r0 = make_receipt(
            &keys[0],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce1,
        );
        let (term1, eq1) = app
            .record_intent_server_receipts(&local_id, &nonce1, &[r0], &[], now_ms, Some("pw"))
            .unwrap();
        assert!(term1.is_none());
        assert!(eq1.is_empty());
        assert!(
            !app.pending_l2_send_intent(&local_id)
                .unwrap()
                .has_target_slot_quorum()
        );

        let blocked_err = app
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: ACTORS.charlie.identity.user_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: change_id.clone(),
                        amount_to_send: "60.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                &standards,
                None,
                Some("pw"),
                0,
            )
            .unwrap_err();
        assert!(
            matches!(
                blocked_err,
                Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg))
                    if msg == "Split change voucher is blocked by unresolved or conflicted parent intent"
            ),
            "Expected blocked split-change error below quorum, got: {blocked_err:?}"
        );

        // 2/3 receipts (== threshold=2) confirm intent AND unblock change spend while S3 can still receive QC!
        let r1 = make_receipt(
            &keys[1],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce1,
        );
        let (term2, eq2) = app
            .record_intent_server_receipts(&local_id, &nonce1, &[r1], &[], now_ms + 10, Some("pw"))
            .unwrap();
        assert!(
            matches!(term2, Some(IntentTerminalResolution::Confirmed { .. })),
            "2/3 quorum must confirm intent: {term2:?}"
        );
        assert!(eq2.is_empty());
        assert!(
            app.pending_l2_send_intent(&local_id)
                .unwrap()
                .has_target_slot_quorum()
        );
        assert!(app.unresolved_l2_send_intents().unwrap().is_empty());

        // Remaining request for S3 MUST also carry the synthesized QuorumCertificate from S1+S2
        let rem_reqs = app
            .build_intent_committee_requests(&local_id, &[0x42; 32], &HashMap::new(), true)
            .unwrap();
        assert_eq!(rem_reqs.len(), 1);
        assert_eq!(rem_reqs[0].0.lock_pub, keys[2].verifying_key().to_bytes());
        assert_eq!(rem_reqs[0].1.quorum_certificates.len(), 1);
        assert_eq!(rem_reqs[0].1.quorum_certificates[0].slot, entry.slot);

        // Spending change_id now SUCCEEDS at Q/N!
        let spend_res = app
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: ACTORS.charlie.identity.user_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: change_id,
                        amount_to_send: "60.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                &standards,
                None,
                Some("pw"),
                0,
            )
            .unwrap();
        assert!(!spend_res.bundle_bytes.is_empty());
        assert_eq!(app.unresolved_l2_send_intents().unwrap().len(), 1);
    }

    #[test]
    fn test_expire_intent_if_overdue_exact_boundary_and_idempotency() {
        let dir = tempdir().unwrap();
        let (mut app, _keys, _manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();

        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let deadline_ms = intent
            .retention_deadline_ms()
            .unwrap_or(intent.root_valid_until_ms)
            .max(intent.root_valid_until_ms);

        // Missing intent returns None
        assert_eq!(
            app.expire_intent_if_overdue("nonexistent", deadline_ms + 1000, Some("pw"))
                .unwrap(),
            None
        );

        // Strictly before deadline (deadline_ms - 1): stays pending -> None
        assert_eq!(
            app.expire_intent_if_overdue(&local_id, deadline_ms - 1, Some("pw"))
                .unwrap(),
            None
        );
        assert!(
            app.pending_l2_send_intent(&local_id)
                .unwrap()
                .terminal_resolution
                .is_none()
        );

        // Advance mock clock and committed WalletSeal cleanly to `deadline_ms` so Law-4
        // conservative cleanup bounds permit boundary expiry without moderate clock-jump blocking.
        let deadline_dt = chrono::DateTime::<chrono::Utc>::from_timestamp_millis(
            i64::try_from(deadline_ms).unwrap(),
        )
        .unwrap();
        struct ResetMockTime;
        impl Drop for ResetMockTime {
            fn drop(&mut self) {
                crate::services::utils::set_mock_time(None);
            }
        }
        let reset_mock = ResetMockTime;
        // Advance in <= 4-year steps (paired with a +24h confirmation commit so SealService's
        // two-step forward-jump guard advances the monotonic seal timestamp cleanly).
        let mut cursor = crate::services::utils::now_utc();
        let step_days = chrono::Duration::days(1460);
        let soak = chrono::Duration::hours(24);
        while cursor + step_days + soak < deadline_dt {
            cursor += step_days;
            crate::services::utils::set_mock_time(Some(cursor.to_rfc3339()));
            app.update_seal_after_state_change(Some("pw")).unwrap();
            cursor += soak;
            crate::services::utils::set_mock_time(Some(cursor.to_rfc3339()));
            app.update_seal_after_state_change(Some("pw")).unwrap();
        }
        crate::services::utils::set_mock_time(Some((deadline_dt - soak).to_rfc3339()));
        app.update_seal_after_state_change(Some("pw")).unwrap();
        crate::services::utils::set_mock_time(Some(deadline_dt.to_rfc3339()));
        app.update_seal_after_state_change(Some("pw")).unwrap();

        // Exact boundary (now_ms == deadline_ms): transitions to Expired { resolved_at_ms: deadline_ms }
        let expired = app
            .expire_intent_if_overdue(&local_id, deadline_ms, Some("pw"))
            .unwrap()
            .expect("must expire at exact deadline");
        assert_eq!(
            expired,
            IntentTerminalResolution::Expired {
                resolved_at_ms: deadline_ms,
            }
        );

        // Subsequent call preserves existing terminal resolution without mutating resolved_at_ms
        let repeat = app
            .expire_intent_if_overdue(&local_id, deadline_ms + 50_000, Some("pw"))
            .unwrap()
            .expect("already terminal intent returns stored resolution");
        assert_eq!(
            repeat,
            IntentTerminalResolution::Expired {
                resolved_at_ms: deadline_ms,
            }
        );
        drop(reset_mock);
    }

    #[test]
    fn test_build_intent_committee_request_chunks_attaches_heal_qcs_to_later_waves() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();

        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        // Extend the intent entries to 66 entries so chunking yields wave 0 (64) + wave 1 (2),
        // and place a valid QuorumCertificate specifically on entry #65 (in wave 1) from S1+S2.
        let mut wave1_slot = [0u8; 32];
        app.with_transactional_mut(Some("pw"), |wallet, _, _, _| {
            let intent = wallet.profile.l2_send_intents.get_mut(&local_id).unwrap();
            let base = intent.entries[0].clone();
            while intent.entries.len() < 66 {
                let mut e = base.clone();
                let idx = intent.entries.len() as u8;
                e.slot[0] ^= idx;
                e.slot[31] = idx;
                intent.entries.push(e);
            }
            let target = &intent.entries[65];
            wave1_slot = target.slot;
            let nonce = [0x99; 32];
            for sk in [&keys[0], &keys[1]] {
                let bucket = humoco_proto::derive_bucket(
                    &manifest.rev1_anchor_id().unwrap(),
                    sk.verifying_key().as_bytes(),
                );
                let mut r = LockReceipt {
                    kind: LockReceiptKind::FirstWrite,
                    lock_pub: sk.verifying_key().to_bytes(),
                    bucket,
                    slot: target.slot,
                    child_lock: target.child_lock,
                    entry_hash: target.entry_hash().unwrap(),
                    retain_until_quarter: manifest.retain_until_quarter,
                    manifest_revision: manifest.revision,
                    write_seq: 1,
                    bucket_head: [0x11; 32],
                    recipient_nonce: nonce,
                    sig: [0; 64],
                };
                r.sig = sk.sign(&r.digest()).to_bytes();
                intent.collected_receipts.push(r);
            }
            TransactionOutcome::Commit(())
        })
        .unwrap();

        let waves = app
            .build_intent_committee_request_chunks(&local_id, &[0x55; 32], &HashMap::new(), true, 0)
            .unwrap();
        assert_eq!(waves.len(), 2, "66 entries must split into 2 waves");
        assert!(
            waves[0][0].1.quorum_certificates.is_empty(),
            "wave 0 must not carry wave 1 QCs"
        );
        assert_eq!(waves[1][0].1.quorum_certificates.len(), 1);
        assert_eq!(waves[1][0].1.quorum_certificates[0].slot, wave1_slot);
    }

    #[test]
    fn record_intent_server_receipts_accepts_verified_conflict_seen_with_write_seq_zero() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        let base_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
            .unwrap();
        let base_holder =
            crate::test_utils::derive_holder_key(&base_v, &ACTORS.alice.identity.signing_key);
        let comp_entry = build_valid_competing_entry_for_slot(
            &base_v,
            1,
            &base_holder,
            &ACTORS.alice.identity,
            "30.00",
            None,
            &standards,
        );
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let target = intent.entries.last().unwrap();
        assert_eq!(comp_entry.slot, target.slot);
        let nonce = [0x33; 32];
        let sk0 = &keys[0];
        let lp0 = sk0.verifying_key().to_bytes();
        let mut c0 = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp0,
            bucket: derive_bucket(&intent.anchor_id, &lp0),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 0,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        c0.sig = sk0.sign(&c0.digest()).to_bytes();
        let (term, _) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[c0],
                std::slice::from_ref(&comp_entry),
                999,
                Some("pw"),
            )
            .unwrap();
        assert!(
            matches!(term, Some(IntentTerminalResolution::Conflicted { .. })),
            "ConflictSeen with write_seq == 0 must resolve intent as Conflicted, got: {term:?}"
        );
    }

    fn build_valid_competing_entry_for_slot(
        base_voucher: &crate::models::voucher::Voucher,
        hop_idx: usize,
        holder_key: &crate::services::crypto::EphemeralKey,
        recipient: &crate::UserIdentity,
        amount: &str,
        root_mig_sig: Option<[u8; 64]>,
        standards: &HashMap<String, String>,
    ) -> humoco_proto::LockEntry {
        let standard: crate::models::voucher_standard_definition::VoucherStandardDefinition =
            toml::from_str(standards.values().next().unwrap()).unwrap();
        let (comp_v, _) = base_voucher
            .create_transaction(
                &standard,
                &recipient.user_id,
                &recipient.signing_key,
                holder_key,
                &ACTORS.charlie.user_id,
                amount,
                Some(false),
            )
            .unwrap();
        let tx = &comp_v.transactions[hop_idx];
        let mut causal = std::collections::BTreeMap::new();
        let out_proof =
            crate::services::l2_causality::create_output_proof(&comp_v, holder_key).unwrap();
        causal.insert(tx.t_id.clone(), out_proof);
        let batch =
            l2_gateway::build_voucher_lock_batch(&comp_v, hop_idx, &causal, root_mig_sig, 0)
                .unwrap();
        batch.into_iter().next().unwrap()
    }

    #[test]
    fn test_18a_re_spent_split_change_quarantined_on_parent_split_conflict_seen() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        let base_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
            .unwrap();
        let base_holder =
            crate::test_utils::derive_holder_key(&base_v, &ACTORS.alice.identity.signing_key);

        // Split 100 -> 40 (Bob) + 60 (change_1)
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent1 = app.pending_l2_send_intent(&local_id).unwrap();
        let change_id_1 = intent1.created_change_local_id.clone().unwrap();

        // Record Q=2/3 FirstWrite receipts from S1 & S2 (unblocking change_id_1 while S3 lags)
        let nonce = [0x61; 32];
        let mut q_receipts = Vec::new();
        for sk in &keys[0..2] {
            let lp = sk.verifying_key().to_bytes();
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub: lp,
                bucket: derive_bucket(&intent1.anchor_id, &lp),
                slot: intent1.entries.last().unwrap().slot,
                child_lock: intent1.entries.last().unwrap().child_lock,
                entry_hash: intent1.entries.last().unwrap().entry_hash().unwrap(),
                retain_until_quarter: manifest.retain_until_quarter,
                manifest_revision: manifest.revision,
                write_seq: 1,
                bucket_head: [0x11; 32],
                recipient_nonce: nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            q_receipts.push(r);
        }
        app.record_intent_server_receipts(&local_id, &nonce, &q_receipts, &[], 100, Some("pw"))
            .unwrap();

        // Re-spend change_id_1 -> 20 Charlie + 40 change_id_2 (so local_id & change_id_1 are removed!)
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.charlie.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: change_id_1.clone(),
                    amount_to_send: "20.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent2 = app.pending_l2_send_intent(&change_id_1).unwrap();
        let change_id_2 = intent2.created_change_local_id.clone().unwrap();
        app.with_wallet(|w| {
            assert!(!w.voucher_store.vouchers.contains_key(&local_id));
            assert!(!w.voucher_store.vouchers.contains_key(&change_id_1));
            assert!(w.voucher_store.vouchers.contains_key(&change_id_2));
        })
        .unwrap();

        // S3 reports verified ConflictSeen + competing LockEntry on intent1's slot (split_1)!
        let comp_entry = build_valid_competing_entry_for_slot(
            &base_v,
            1,
            &base_holder,
            &ACTORS.alice.identity,
            "100.00",
            None,
            &standards,
        );
        let lp2 = keys[2].verifying_key().to_bytes();
        let mut s3_conflict = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp2,
            bucket: derive_bucket(&intent1.anchor_id, &lp2),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x22; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        s3_conflict.sig = keys[2].sign(&s3_conflict.digest()).to_bytes();

        let (term, _) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[s3_conflict],
                std::slice::from_ref(&comp_entry),
                200,
                Some("pw"),
            )
            .unwrap();
        assert!(matches!(
            term,
            Some(IntentTerminalResolution::Conflicted { .. })
        ));
        app.with_wallet(|w| {
            assert!(
                matches!(
                    w.voucher_store.vouchers[&change_id_2].status,
                    crate::wallet::instance::VoucherStatus::Quarantined { .. }
                ),
                "#18a: Descendant re-spent split change change_id_2 must be Quarantined"
            );
            assert!(
                w.gossip_cache.is_empty(),
                "Law 1: Test voucher collision must never pollute Live OfflineGossipCache"
            );
            assert!(
                w.proof_store.proofs.is_empty(),
                "#3a: Own-spend collision must not create a self-accusing ProofOfDoubleSpend"
            );
        })
        .unwrap();
    }

    #[test]
    fn test_12_unverified_conflict_seen_never_quarantines_and_preserves_valid_first_writes() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let change_id = intent.created_change_local_id.clone().unwrap();
        let target = intent.entries.last().unwrap();
        let nonce = [0x71; 32];

        let lp0 = keys[0].verifying_key().to_bytes();
        let mut fw0 = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: lp0,
            bucket: derive_bucket(&intent.anchor_id, &lp0),
            slot: target.slot,
            child_lock: target.child_lock,
            entry_hash: target.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        fw0.sig = keys[0].sign(&fw0.digest()).to_bytes();

        let lp2 = keys[2].verifying_key().to_bytes();
        let mut rogue_cs = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp2,
            bucket: derive_bucket(&intent.anchor_id, &lp2),
            slot: target.slot,
            child_lock: [0xAA; 32],
            entry_hash: [0xBB; 32],
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 0,
            bucket_head: [0x33; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        rogue_cs.sig = keys[2].sign(&rogue_cs.digest()).to_bytes();

        // Case (a): conflicting_entries = [] -> MUST preserve fw0, NOT resolve Conflicted, NOT quarantine change_id!
        let (term_a, equiv_a) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[fw0, rogue_cs.clone()],
                &[],
                300,
                Some("pw"),
            )
            .unwrap();
        assert!(
            term_a.is_none() && equiv_a.is_empty(),
            "#12: Unverified ConflictSeen must not resolve Conflicted"
        );
        app.with_wallet(|w| {
            assert_eq!(
                w.voucher_store.vouchers[&change_id].status,
                crate::wallet::instance::VoucherStatus::Active
            );
            assert!(
                w.profile.l2_send_intents[&local_id]
                    .collected_receipts
                    .iter()
                    .any(|r| r.lock_pub == lp0 && r.kind == LockReceiptKind::FirstWrite),
                "#12: Valid FirstWrite from S0 must be preserved alongside ignored unverified ConflictSeen"
            );
        })
        .unwrap();

        // Case (b): forged conflicting_entry -> MUST NOT rollback, MUST preserve fw1, MUST remain Active!
        let nonce_b = [0x72; 32];
        let lp1 = keys[1].verifying_key().to_bytes();
        let mut fw1 = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: lp1,
            bucket: derive_bucket(&intent.anchor_id, &lp1),
            slot: target.slot,
            child_lock: target.child_lock,
            entry_hash: target.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce_b,
            sig: [0; 64],
        };
        fw1.sig = keys[1].sign(&fw1.digest()).to_bytes();
        let mut rogue_cs_b = rogue_cs;
        rogue_cs_b.recipient_nonce = nonce_b;
        rogue_cs_b.sig = keys[2].sign(&rogue_cs_b.digest()).to_bytes();
        let mut forged_entry = target.clone();
        forged_entry.child_lock = [0xAA; 32];
        let (term_b, equiv_b) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce_b,
                &[fw1, rogue_cs_b],
                std::slice::from_ref(&forged_entry),
                310,
                Some("pw"),
            )
            .unwrap();
        assert!(
            !matches!(term_b, Some(IntentTerminalResolution::Conflicted { .. }))
                && equiv_b.is_empty(),
            "#12(b): Forged competing entry must not quarantine or mark Conflicted"
        );
        app.with_wallet(|w| {
            assert_eq!(
                w.voucher_store.vouchers[&change_id].status,
                crate::wallet::instance::VoucherStatus::Active
            );
            assert!(
                w.profile.l2_send_intents[&local_id]
                    .collected_receipts
                    .iter()
                    .any(|r| r.lock_pub == lp1 && r.kind == LockReceiptKind::FirstWrite),
                "#12(b): Honest FirstWrite from S1 must not be rolled back by forged competing entry"
            );
        })
        .unwrap();
    }

    #[test]
    fn test_12_earlier_unverified_conflict_does_not_shadow_later_verified_conflict() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        let base_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
            .unwrap();
        let base_holder =
            crate::test_utils::derive_holder_key(&base_v, &ACTORS.alice.identity.signing_key);
        let comp_entry = build_valid_competing_entry_for_slot(
            &base_v,
            1,
            &base_holder,
            &ACTORS.alice.identity,
            "30.00",
            None,
            &standards,
        );
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let nonce = [0x73; 32];
        let lp1 = keys[1].verifying_key().to_bytes();
        let mut rogue_s1 = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp1,
            bucket: derive_bucket(&intent.anchor_id, &lp1),
            slot: comp_entry.slot,
            child_lock: [0x99; 32],
            entry_hash: [0x88; 32],
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 0,
            bucket_head: [0x22; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        rogue_s1.sig = keys[1].sign(&rogue_s1.digest()).to_bytes();
        let lp2 = keys[2].verifying_key().to_bytes();
        let mut real_s2 = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp2,
            bucket: derive_bucket(&intent.anchor_id, &lp2),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x33; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        real_s2.sig = keys[2].sign(&real_s2.digest()).to_bytes();
        let (term, _) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[rogue_s1, real_s2],
                std::slice::from_ref(&comp_entry),
                320,
                Some("pw"),
            )
            .unwrap();
        assert!(
            matches!(term, Some(IntentTerminalResolution::Conflicted { .. })),
            "#12: Earlier unverified ConflictSeen must not shadow later verified ConflictSeen"
        );
    }

    #[test]
    fn test_12_dedup_rejects_non_committee_and_mismatched_first_write_receipts() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let target = intent.entries.last().unwrap();
        let nonce = [0x81; 32];

        // Seed 1 rogue non-committee receipt + 1 mismatched child_lock receipt directly into collected_receipts
        let rogue_sk = SigningKey::from_bytes(&[99; 32]);
        let rogue_lp = rogue_sk.verifying_key().to_bytes();
        let stale_non_committee = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: rogue_lp,
            bucket: derive_bucket(&intent.anchor_id, &rogue_lp),
            slot: target.slot,
            child_lock: target.child_lock,
            entry_hash: target.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        let lp1 = keys[1].verifying_key().to_bytes();
        let mismatched_fw = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: lp1,
            bucket: derive_bucket(&intent.anchor_id, &lp1),
            slot: target.slot,
            child_lock: [0xEE; 32],
            entry_hash: [0xFF; 32],
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        app.get_wallet_mut()
            .unwrap()
            .profile
            .l2_send_intents
            .get_mut(&local_id)
            .unwrap()
            .collected_receipts = vec![stale_non_committee, mismatched_fw];
        app.flush_wallet_and_seal_for_test(Some("pw")).unwrap();

        // Feed ONLY S0's valid FirstWrite receipt (1/3 real + 2 rogue in collected_receipts).
        let lp0 = keys[0].verifying_key().to_bytes();
        let mut r0 = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: lp0,
            bucket: derive_bucket(&intent.anchor_id, &lp0),
            slot: target.slot,
            child_lock: target.child_lock,
            entry_hash: target.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        r0.sig = keys[0].sign(&r0.digest()).to_bytes();

        let (term, _) = app
            .record_intent_server_receipts(&local_id, &nonce, &[r0], &[], 400, Some("pw"))
            .unwrap();
        assert!(
            term.is_none(),
            "#12: Stale non-committee and mismatched FirstWrite receipts must be dropped by dedup instead of reaching Confirmed (got {term:?})"
        );
        app.with_wallet(|w| {
            let deduped = &w.profile.l2_send_intents[&local_id].collected_receipts;
            assert_eq!(
                deduped.len(),
                1,
                "only the 1 valid committee FirstWrite receipt may remain"
            );
        })
        .unwrap();
    }

    fn make_intent_receipt(
        sk: &SigningKey,
        kind: LockReceiptKind,
        anchor_id: [u8; 32],
        entry: &humoco_proto::LockEntry,
        manifest: &AnchorManifest,
        nonce: [u8; 32],
    ) -> LockReceipt {
        let lp = sk.verifying_key().to_bytes();
        let mut r = LockReceipt {
            kind,
            lock_pub: lp,
            bucket: derive_bucket(&anchor_id, &lp),
            slot: entry.slot,
            child_lock: entry.child_lock,
            entry_hash: entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        r
    }

    #[test]
    fn test_18a_all_descendants_quarantined_even_when_min_by_picks_archived_sibling() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        let base_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
            .unwrap();
        let base_holder =
            crate::test_utils::derive_holder_key(&base_v, &ACTORS.alice.identity.signing_key);

        let split1_req = crate::wallet::types::MultiTransferRequest::new(
            ACTORS.bob.identity.user_id.clone(),
            vec![crate::wallet::types::SourceTransfer {
                local_instance_id: local_id.clone(),
                amount_to_send: "40.00".into(),
            }],
        );
        app.create_transfer_bundle_with_l2_intents(split1_req, &standards, None, Some("pw"), 0)
            .unwrap();
        let intent1 = app.pending_l2_send_intent(&local_id).unwrap();
        let change_id_1 = intent1.created_change_local_id.clone().unwrap();

        let nonce = [0x61; 32];
        let last1 = intent1.entries.last().unwrap();
        let q_receipts: Vec<LockReceipt> = keys[0..2]
            .iter()
            .map(|sk| {
                make_intent_receipt(
                    sk,
                    LockReceiptKind::FirstWrite,
                    intent1.anchor_id,
                    last1,
                    &manifest,
                    nonce,
                )
            })
            .collect();
        app.record_intent_server_receipts(&local_id, &nonce, &q_receipts, &[], 100, Some("pw"))
            .unwrap();

        let split2_req = crate::wallet::types::MultiTransferRequest::new(
            ACTORS.charlie.identity.user_id.clone(),
            vec![crate::wallet::types::SourceTransfer {
                local_instance_id: change_id_1.clone(),
                amount_to_send: "20.00".into(),
            }],
        );
        app.create_transfer_bundle_with_l2_intents(split2_req, &standards, None, Some("pw"), 0)
            .unwrap();
        let change_id_2 = app
            .pending_l2_send_intent(&change_id_1)
            .unwrap()
            .created_change_local_id
            .clone()
            .unwrap();
        {
            let w = app.get_wallet_mut().unwrap();
            let desc_v = w
                .voucher_store
                .vouchers
                .remove(&change_id_2)
                .unwrap()
                .voucher;
            for (lid, status) in [
                (
                    "aaa_archived_sibling",
                    crate::wallet::instance::VoucherStatus::Archived,
                ),
                (
                    "zzz_active_descendant",
                    crate::wallet::instance::VoucherStatus::Active,
                ),
            ] {
                w.voucher_store.vouchers.insert(
                    lid.into(),
                    crate::wallet::instance::VoucherInstance {
                        local_instance_id: lid.into(),
                        voucher: desc_v.clone(),
                        status,
                    },
                );
            }
        }
        app.flush_wallet_and_seal_for_test(Some("pw")).unwrap();

        let comp_entry = build_valid_competing_entry_for_slot(
            &base_v,
            1,
            &base_holder,
            &ACTORS.alice.identity,
            "100.00",
            None,
            &standards,
        );
        let s3_conflict = make_intent_receipt(
            &keys[2],
            LockReceiptKind::ConflictSeen,
            intent1.anchor_id,
            &comp_entry,
            &manifest,
            nonce,
        );

        let (term, _) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[s3_conflict],
                std::slice::from_ref(&comp_entry),
                200,
                Some("pw"),
            )
            .unwrap();
        assert!(matches!(
            term,
            Some(IntentTerminalResolution::Conflicted { .. })
        ));
        app.with_wallet(|w| {
            assert!(matches!(w.voucher_store.vouchers["aaa_archived_sibling"].status, crate::wallet::instance::VoucherStatus::Quarantined { .. }));
            assert!(
                matches!(w.voucher_store.vouchers["zzz_active_descendant"].status, crate::wallet::instance::VoucherStatus::Quarantined { .. }),
                "#18a: Active descendant sibling must ALSO be Quarantined when min_by picks aaa_archived_sibling"
            );
        })
        .unwrap();
    }

    #[test]
    fn test_3b_qc_confirmed_ancestor_conflict_seen_does_not_quarantine_new_intent() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        let base_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
            .unwrap();
        let base_holder =
            crate::test_utils::derive_holder_key(&base_v, &ACTORS.alice.identity.signing_key);

        // Split 100 -> 40 (Bob) + 60 (change_1)
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent1 = app.pending_l2_send_intent(&local_id).unwrap();
        let split1_entry = intent1.entries.last().unwrap().clone();
        let change_1 = intent1.created_change_local_id.clone().unwrap();

        // Confirm Q=2/3 on split1 so split1 has a valid QuorumCertificate in the wallet
        let nonce1 = [0x71; 32];
        let q1: Vec<LockReceipt> = keys[0..2]
            .iter()
            .map(|sk| {
                let lp = sk.verifying_key().to_bytes();
                let mut r = LockReceipt {
                    kind: LockReceiptKind::FirstWrite,
                    lock_pub: lp,
                    bucket: derive_bucket(&intent1.anchor_id, &lp),
                    slot: split1_entry.slot,
                    child_lock: split1_entry.child_lock,
                    entry_hash: split1_entry.entry_hash().unwrap(),
                    retain_until_quarter: manifest.retain_until_quarter,
                    manifest_revision: manifest.revision,
                    write_seq: 1,
                    bucket_head: [0x11; 32],
                    recipient_nonce: nonce1,
                    sig: [0; 64],
                };
                r.sig = sk.sign(&r.digest()).to_bytes();
                r
            })
            .collect();
        app.record_intent_server_receipts(&local_id, &nonce1, &q1, &[], 100, Some("pw"))
            .unwrap();

        // Re-spend change_1 -> 20 Charlie + 40 change_2; ensure split1_entry is also present in
        // intent2.entries (e.g. ancestor batch entry sent to a lagging server).
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.charlie.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: change_1.clone(),
                    amount_to_send: "20.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let change_2 = app
            .pending_l2_send_intent(&change_1)
            .unwrap()
            .created_change_local_id
            .clone()
            .unwrap();
        app.get_wallet_mut()
            .unwrap()
            .profile
            .l2_send_intents
            .get_mut(&change_1)
            .unwrap()
            .entries
            .insert(0, split1_entry.clone());
        app.flush_wallet_and_seal_for_test(Some("pw")).unwrap();

        // Lagging/rogue S3 returns ConflictSeen + competing LockEntry on QC-confirmed ancestor split1
        let comp_entry = build_valid_competing_entry_for_slot(
            &base_v,
            1,
            &base_holder,
            &ACTORS.alice.identity,
            "100.00",
            None,
            &standards,
        );
        let nonce2 = [0x72; 32];
        let lp2 = keys[2].verifying_key().to_bytes();
        let mut s3_anc_conflict = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp2,
            bucket: derive_bucket(&intent1.anchor_id, &lp2),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 1,
            bucket_head: [0x22; 32],
            recipient_nonce: nonce2,
            sig: [0; 64],
        };
        s3_anc_conflict.sig = keys[2].sign(&s3_anc_conflict.digest()).to_bytes();

        let (term2, _) = app
            .record_intent_server_receipts(
                &change_1,
                &nonce2,
                &[s3_anc_conflict],
                std::slice::from_ref(&comp_entry),
                300,
                Some("pw"),
            )
            .unwrap();
        assert!(
            term2.is_none(),
            "#3b: QC-confirmed ancestor conflict must NOT mark new intent Conflicted (got {term2:?})"
        );
        app.with_wallet(|w| {
            assert_eq!(
                w.voucher_store.vouchers[&change_2].status,
                crate::wallet::instance::VoucherStatus::Active,
                "#3b: Active change_2 backed by QC-confirmed ancestor must remain Active"
            );
        })
        .unwrap();
    }

    #[allow(clippy::too_many_arguments)]
    fn build_test_migration_step(
        aid: [u8; 32],
        from: &AnchorManifest,
        from_rev: u64,
        to_rev: u64,
        creator_sk: &SigningKey,
        cosigner_sk: Option<&SigningKey>,
        new_servers: Vec<humoco_proto::ServerEntry>,
        ack_keys: &[&SigningKey],
        commit_keys: &[&SigningKey],
        retain_q: u16,
        ts: u64,
        include_genesis: bool,
    ) -> AnchorManifest {
        let mut prop = humoco_proto::MigrationProposal {
            anchor_id: aid,
            from_rev,
            to_rev,
            new_threshold: 2,
            new_servers,
            retain_until_quarter: retain_q,
            proposed_at: ts,
            initiator: humoco_proto::ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        let pd = prop.core_digest().unwrap();
        prop.proposer_sig = creator_sk.sign(&pd).to_bytes();
        if let Some(g_sk) = cosigner_sk {
            prop.cosigner_cosigs = vec![humoco_proto::CosignerCosig {
                cosigner_index: 0,
                sig: g_sk.sign(&pd).to_bytes(),
            }];
        }
        let sh =
            humoco_proto::compute_import_union_state_hash(&aid, to_rev, None, &Default::default())
                .unwrap();
        let acks = ack_keys
            .iter()
            .map(|sk| {
                let mut a = humoco_proto::ImportAck {
                    anchor_id: aid,
                    proposal_hash: pd,
                    to_rev,
                    imported_state_hash: sh,
                    retain_until_quarter: retain_q,
                    acked_at: ts + 10,
                    lock_pub: sk.verifying_key().to_bytes(),
                    sig: [0; 64],
                };
                a.sig = sk.sign(&a.digest()).to_bytes();
                a
            })
            .collect();
        let cd = humoco_proto::MigrationCert::commit_digest(&aid, &pd, to_rev, &sh);
        let cert = humoco_proto::MigrationCert {
            anchor_id: aid,
            proposal: prop,
            genesis_manifest: include_genesis.then(|| Box::new(from.clone())),
            imported_state_hash: sh,
            import_acks: acks,
            commit_sigs: commit_keys
                .iter()
                .map(|sk| humoco_proto::CommitteeSignature {
                    lock_pub: sk.verifying_key().to_bytes(),
                    committed_at: ts + 20,
                    sig: sk.sign(&cd).to_bytes(),
                })
                .collect(),
        };
        cert.verify_step(&aid, from).unwrap().0
    }

    #[test]
    fn test_5b_propagate_manifest_rejects_forked_migration_chain() {
        let mut wallet = crate::test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);
        let creator_sk = SigningKey::from_bytes(&[0x71; 32]);
        let g_sk = SigningKey::from_bytes(&[0x72; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x73; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x74; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x75; 32]);
        let s4_sk = SigningKey::from_bytes(&[0x76; 32]);
        let q = encode_quarter(2035, 1).unwrap();
        let mk_s = |sk: &SigningKey, url: &str, nom| {
            crate::test_utils::signed_server_entry(url, url, sk, sk.verifying_key().to_bytes(), nom)
        };
        let rev1 = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![
                mk_s(&s1_sk, "https://s1.example/a", NominatedBy::Creator),
                mk_s(&s2_sk, "https://s2.example/b", NominatedBy::Cosigner(0)),
            ],
            authority: AnchorAuthority {
                creator_mig_pub: creator_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![g_sk.verifying_key().to_bytes()],
            },
            migration_chain: vec![],
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: q,
        };
        let aid = rev1.rev1_anchor_id().unwrap();
        wallet
            .propagate_l2_anchor_manifest(aid, rev1.clone())
            .unwrap();

        let rev2_a = build_test_migration_step(
            aid,
            &rev1,
            1,
            2,
            &creator_sk,
            Some(&g_sk),
            vec![
                rev1.servers[0].clone(),
                rev1.servers[1].clone(),
                mk_s(&s3_sk, "https://s3a.example/c", NominatedBy::Creator),
            ],
            &[&s1_sk, &s2_sk, &s3_sk],
            &[&s1_sk, &s2_sk],
            q,
            1_760_050_000,
            true,
        );
        let rev2_b = build_test_migration_step(
            aid,
            &rev1,
            1,
            2,
            &creator_sk,
            Some(&g_sk),
            vec![
                rev1.servers[0].clone(),
                rev1.servers[1].clone(),
                mk_s(&s4_sk, "https://s3b.example/d", NominatedBy::Creator),
            ],
            &[&s1_sk, &s2_sk, &s4_sk],
            &[&s1_sk, &s2_sk],
            q,
            1_760_060_000,
            true,
        );
        let rev3_b = build_test_migration_step(
            aid,
            &rev2_b,
            2,
            3,
            &creator_sk,
            None,
            rev2_b.servers.clone(),
            &[&s1_sk, &s2_sk, &s4_sk],
            &[&s1_sk, &s2_sk],
            q,
            1_760_070_000,
            false,
        );

        wallet.propagate_l2_anchor_manifest(aid, rev2_a).unwrap();
        let err = wallet
            .propagate_l2_anchor_manifest(aid, rev3_b)
            .unwrap_err();
        assert!(
            matches!(err, crate::Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg)) if msg.contains("fork")),
            "#5b: Higher-revision forked manifest MUST be rejected, got: {err:?}"
        );
    }

    #[test]
    fn test_20c_fail_closed_multiwave_requests_and_unverified_root_mig_sig() {
        let dir = tempdir().unwrap();
        let (mut app, _keys, manifest, _standards) = intent_fixture(dir.path());
        // Unverified root_mig_sig without matching voucher/manifest MUST fail closed.
        let err_sig = app
            .register_l2_root_mig_sig("missing-init-tid", [0x11; 64], Some("pw"))
            .unwrap_err();
        assert!(
            matches!(
                err_sig,
                crate::Error::Validation(crate::error::ValidationError::SecurityViolation(_))
            ),
            "#20c: register_l2_root_mig_sig must fail closed without voucher/manifest, got: {err_sig:?}"
        );

        let aid = manifest.rev1_anchor_id().unwrap();
        app.with_transactional_mut(Some("pw"), |w, _, _, _| {
            let mut fake_entries = Vec::new();
            for i in 0..65usize {
                fake_entries.push(humoco_proto::LockEntry {
                    slot: [(i + 1) as u8; 32],
                    parent_slot: if i == 0 { [0; 32] } else { [i as u8; 32] },
                    output_branch: 0,
                    depth: i as u32,
                    child_lock: [1; 32],
                    sender_pubkey: [2; 32],
                    receiver_pubkey_hash: [3; 32],
                    change_pubkey_hash: Some([0; 32]),
                    causal_sig: [4; 64],
                    root_mig_sig: (i == 0).then_some([7; 64]),
                    encrypted_payload: [0; 361],
                    pow_nonce: 0,
                });
            }
            w.profile.l2_send_intents.insert(
                "big-intent".into(),
                crate::models::l2_intent::L2SendIntent {
                    local_instance_id: "big-intent".into(),
                    anchor_id: aid,
                    manifest: manifest.clone(),
                    genesis_tickets: vec![],
                    entries: fake_entries,
                    transaction_bytes: vec![],
                    created_at_ms: 100,
                    root_valid_until_ms: 9_999_999_999_000,
                    collected_receipts: vec![],
                    mismatched_first_write_receipts: vec![],
                    created_change_local_id: None,
                    excluded_equivocating_pubs: vec![],
                    conflict_seen_receipts: vec![],
                    terminal_resolution: None,
                },
            );
            crate::app_service::TransactionOutcome::Commit(())
        })
        .unwrap();

        let err_wave = app
            .build_intent_committee_requests("big-intent", &[0x55; 32], &HashMap::new(), true)
            .unwrap_err();
        assert!(
            matches!(
                err_wave,
                crate::Error::Validation(crate::error::ValidationError::InvalidTransaction(_))
            ),
            "#20c: build_intent_committee_requests must fail closed when >1 wave is needed, got: {err_wave:?}"
        );
    }

    #[test]
    fn test_s3_9_register_l2_genesis_tickets_refreshes_pending_intent() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let aid = manifest.rev1_anchor_id().unwrap();
        let bob = &ACTORS.bob.identity;

        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
            .unwrap();
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::MultiTransferRequest {
                recipient_id: bob.user_id.clone(),
                sources: vec![crate::wallet::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "50.00".into(),
                }],
                use_privacy_mode: Some(false),
                ..Default::default()
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        let root_slot = app
            .with_wallet(|w| w.profile.l2_send_intents[&local_id].entries[0].slot)
            .unwrap();
        let mut refreshed_ticket = GenesisTicket {
            anchor_id: aid,
            retain_until_quarter: manifest.retain_until_quarter,
            issued_at: 1_760_099_999,
            lock_pub: keys[0].verifying_key().to_bytes(),
            bound_root_slot: Some(root_slot),
            sig: [0; 64],
        };
        refreshed_ticket.sig = keys[0].sign(&refreshed_ticket.digest()).to_bytes();
        let registered = app
            .register_l2_genesis_tickets(aid, vec![refreshed_ticket], Some("pw"))
            .unwrap();
        assert_eq!(registered, 1);

        let reqs = app
            .build_intent_committee_requests(&local_id, &[0x44; 32], &HashMap::new(), false)
            .unwrap();
        assert!(
            reqs.iter().any(|(_, req)| {
                req.genesis_ticket
                    .iter()
                    .any(|t| t.issued_at == 1_760_099_999)
            }),
            "S3-9: register_l2_genesis_tickets must refresh genesis_tickets on pending intents"
        );
    }

    #[test]
    fn h2_record_intent_server_receipts_upgrades_lagging_intent_manifest_from_profile() {
        let dir = tempdir().unwrap();
        let (mut app, keys, rev1, standards) = intent_fixture(dir.path());
        let aid = rev1.rev1_anchor_id().unwrap();
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
            .unwrap();
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::MultiTransferRequest {
                recipient_id: bob_id,
                sources: vec![crate::wallet::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "50.00".into(),
                }],
                use_privacy_mode: Some(false),
                ..Default::default()
            },
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        let rev2 = build_test_migration_step(
            aid,
            &rev1,
            1,
            2,
            &SigningKey::from_bytes(&[9; 32]),
            Some(&SigningKey::from_bytes(&[10; 32])),
            rev1.servers.clone(),
            &[&keys[0], &keys[1], &keys[2]],
            &[&keys[0], &keys[1]],
            rev1.retain_until_quarter,
            1_760_050_000,
            true,
        );
        // Simulate profile cache advancing to Rev 2 while intent.manifest lagged at Rev 1.
        app.with_transactional_mut(Some("pw"), |wallet, _, _, _| {
            wallet
                .profile
                .l2_anchor_manifests
                .insert(hex::encode(aid), rev2.clone());
            TransactionOutcome::Commit(())
        })
        .unwrap();

        let intent_rev1 = app.pending_l2_send_intent(&local_id).unwrap();
        assert_eq!(intent_rev1.manifest.revision, 1);
        let entry = intent_rev1.entries.last().unwrap();
        let nonce = [0x77; 32];
        let mut stale_rev1_receipt = make_receipt(
            &keys[0],
            &intent_rev1,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            entry.entry_hash().unwrap(),
            nonce,
        );
        stale_rev1_receipt.manifest_revision = 1;
        stale_rev1_receipt.sig = keys[0].sign(&stale_rev1_receipt.digest()).to_bytes();

        let rev2_receipts: Vec<LockReceipt> = keys
            .iter()
            .map(|sk| {
                let mut r = make_receipt(
                    sk,
                    &intent_rev1,
                    LockReceiptKind::FirstWrite,
                    entry.child_lock,
                    entry.entry_hash().unwrap(),
                    nonce,
                );
                r.manifest_revision = 2;
                r.sig = sk.sign(&r.digest()).to_bytes();
                r
            })
            .collect();

        // Negative control: stale Rev-1 receipt must be rejected once profile holds Rev 2.
        let stale_err = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[stale_rev1_receipt],
                &[],
                100,
                Some("pw"),
            )
            .unwrap_err();
        assert!(matches!(
            stale_err,
            Error::Validation(crate::error::ValidationError::SecurityViolation(_))
        ));

        let (term, eq) = app
            .record_intent_server_receipts(&local_id, &nonce, &rev2_receipts, &[], 200, Some("pw"))
            .unwrap();
        assert!(eq.is_empty());
        assert!(matches!(
            term,
            Some(IntentTerminalResolution::Confirmed { .. })
        ));
        let updated = app.pending_l2_send_intent(&local_id).unwrap();
        assert_eq!(updated.manifest.revision, 2);
    }

    #[test]
    fn h2_record_intent_server_receipts_quarantines_unfinalized_sibling_on_ancestor_tier1_conflict()
    {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let root_lid = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();

        let root_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&root_lid].voucher.clone())
            .unwrap();

        // Transfer 1: split root (100 -> 40 to Bob, 60 change in wallet).
        let res1 = app
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest::new(
                    ACTORS.bob.identity.user_id.clone(),
                    vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: root_lid,
                        amount_to_send: "40.00".into(),
                    }],
                ),
                &standards,
                None,
                Some("pw"),
                0,
            )
            .unwrap();
        let change1_lid = app
            .with_wallet(|w| {
                w.voucher_store
                    .vouchers
                    .values()
                    .find(|i| i.status == crate::VoucherStatus::Active)
                    .unwrap()
                    .local_instance_id
                    .clone()
            })
            .unwrap();
        let _ = res1;
        // Unlock `change1` without confirming `split_1` online (unfinalized ancestor hop!)
        let intent1_id = app
            .with_wallet(|w| w.profile.l2_send_intents.keys().next().unwrap().clone())
            .unwrap();
        app.abandon_dead_quorum_l2_intent(&intent1_id, 50, Some("pw"))
            .unwrap();

        // Spend from `change1_lid` (`60 -> 20 to Charlie`), keeping a pre-spend copy as an unfinalized sibling
        // sharing ancestor hop `split_1` (`transactions[1]`), NOT pointed to by `created_change_local_id`.
        let change1_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&change1_lid].voucher.clone())
            .unwrap();
        let sibling_lid = format!("{change1_lid}-unfinalized-sibling");
        app.with_transactional_mut(Some("pw"), |wallet, _, _, _| {
            wallet.add_voucher_instance(
                sibling_lid.clone(),
                change1_v.clone(),
                crate::VoucherStatus::Active,
            );
            TransactionOutcome::Commit(())
        })
        .unwrap();

        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.charlie.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: change1_lid.clone(),
                    amount_to_send: "20.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        // Build Tier-1 unreadable competing entry on ancestor hop 1 (`root_v` -> conflicting spend)
        // with re-signed B1 causal_sig over corrupted encrypted_payload so AEAD decrypt fails (Tier 1 only).
        let root_hk =
            crate::test_utils::derive_holder_key(&root_v, &ACTORS.alice.identity.signing_key);
        let mut comp_entry = build_valid_competing_entry_for_slot(
            &root_v,
            1,
            &root_hk,
            &ACTORS.alice.identity,
            "55.00",
            None,
            &standards,
        );
        comp_entry.encrypted_payload[0] ^= 0xFF;
        let poisoned_co = humoco_proto::CausalOutputProof {
            anchor_id: manifest.rev1_anchor_id().unwrap(),
            slot: comp_entry.slot,
            parent_slot: comp_entry.parent_slot,
            output_branch: comp_entry.output_branch,
            depth: comp_entry.depth,
            child_lock: comp_entry.child_lock,
            sender_pubkey: comp_entry.sender_pubkey,
            receiver_pubkey_hash: comp_entry.receiver_pubkey_hash,
            change_pubkey_hash: comp_entry.change_pubkey_hash,
            encrypted_payload_hash: humoco_proto::hash_encrypted_payload(
                &comp_entry.encrypted_payload,
            ),
            causal_sig: [0; 64],
        };
        comp_entry.causal_sig = root_hk.sign(&poisoned_co.digest().unwrap()).to_bytes();

        let nonce = [0x55; 32];
        let lp0 = keys[0].verifying_key().to_bytes();
        let mut c0 = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp0,
            bucket: derive_bucket(&manifest.rev1_anchor_id().unwrap(), &lp0),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 0,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        c0.sig = keys[0].sign(&c0.digest()).to_bytes();

        let (res, _) = app
            .record_intent_server_receipts(
                &change1_lid,
                &nonce,
                &[c0],
                &[comp_entry],
                500,
                Some("pw"),
            )
            .unwrap();
        assert!(matches!(
            res,
            Some(IntentTerminalResolution::Conflicted { .. })
        ));
        let sibling_status = app
            .with_wallet(|w| w.voucher_store.vouchers[&sibling_lid].status.clone())
            .unwrap();
        assert!(
            matches!(sibling_status, crate::VoucherStatus::Quarantined { .. }),
            "H2: unfinalized sibling sharing ancestor hop with Tier-1 ConflictSeen must be quarantined, got: {sibling_status:?}"
        );
    }

    #[test]
    fn h2_fork_key_tier1_conflict_quarantines_distinct_tid_loser_and_spares_l2_winner() {
        let dir = tempdir().unwrap();
        let (mut app, keys, manifest, standards) = intent_fixture(dir.path());
        let root_lid = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        let root_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&root_lid].voucher.clone())
            .unwrap();

        // Branch T_A: Split root 100 -> 40 Bob + 60 change1, abandon quorum so hop 1 stays unfinalized,
        // then create an L2SendIntent spending change1 -> Charlie.
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: root_lid,
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let change1_lid = app
            .with_wallet(|w| {
                w.voucher_store
                    .vouchers
                    .values()
                    .find(|i| i.status == crate::VoucherStatus::Active)
                    .unwrap()
                    .local_instance_id
                    .clone()
            })
            .unwrap();
        let intent1_id = app
            .with_wallet(|w| w.profile.l2_send_intents.keys().next().unwrap().clone())
            .unwrap();
        app.abandon_dead_quorum_l2_intent(&intent1_id, 50, Some("pw"))
            .unwrap();

        let change1_v = app
            .with_wallet(|w| w.voucher_store.vouchers[&change1_lid].voucher.clone())
            .unwrap();

        // Build competing L2 winner T_C (Tier-1 unreadable AEAD so tier2_fp == None).
        let root_hk =
            crate::test_utils::derive_holder_key(&root_v, &ACTORS.alice.identity.signing_key);
        let mut comp_entry = build_valid_competing_entry_for_slot(
            &root_v,
            1,
            &root_hk,
            &ACTORS.alice.identity,
            "55.00",
            None,
            &standards,
        );
        comp_entry.encrypted_payload[0] ^= 0xFF;
        let poisoned_co = humoco_proto::CausalOutputProof {
            anchor_id: manifest.rev1_anchor_id().unwrap(),
            slot: comp_entry.slot,
            parent_slot: comp_entry.parent_slot,
            output_branch: comp_entry.output_branch,
            depth: comp_entry.depth,
            child_lock: comp_entry.child_lock,
            sender_pubkey: comp_entry.sender_pubkey,
            receiver_pubkey_hash: comp_entry.receiver_pubkey_hash,
            change_pubkey_hash: comp_entry.change_pubkey_hash,
            encrypted_payload_hash: humoco_proto::hash_encrypted_payload(
                &comp_entry.encrypted_payload,
            ),
            causal_sig: [0; 64],
        };
        comp_entry.causal_sig = root_hk.sign(&poisoned_co.digest().unwrap()).to_bytes();
        let winner_tid_c = bs58::encode(comp_entry.child_lock).into_string();
        let loser_tid_b = bs58::encode([0x9B; 32]).into_string();
        assert_ne!(change1_v.transactions[1].t_id, loser_tid_b);
        assert_ne!(winner_tid_c, loser_tid_b);

        // Construct distinct-t_id losing branch T_B and L2 winning branch T_C sharing T_A's ForkKey.
        let mut v_loser_b = change1_v.clone();
        v_loser_b.transactions[1].t_id = loser_tid_b.clone();
        let mut v_winner_c = change1_v;
        v_winner_c.transactions[1].t_id = winner_tid_c;

        let loser_b_lid = format!("{change1_lid}-fork-loser-b");
        let winner_c_lid = format!("{change1_lid}-fork-winner-c");
        app.with_transactional_mut(Some("pw"), |wallet, _, _, _| {
            wallet.add_voucher_instance(
                loser_b_lid.clone(),
                v_loser_b.clone(),
                crate::VoucherStatus::Active,
            );
            wallet.add_voucher_instance(
                winner_c_lid.clone(),
                v_winner_c.clone(),
                crate::VoucherStatus::Active,
            );
            TransactionOutcome::Commit(())
        })
        .unwrap();

        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.charlie.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: change1_lid.clone(),
                    amount_to_send: "20.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();

        let nonce = [0x56; 32];
        let lp0 = keys[0].verifying_key().to_bytes();
        let mut c0 = LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: lp0,
            bucket: derive_bucket(&manifest.rev1_anchor_id().unwrap(), &lp0),
            slot: comp_entry.slot,
            child_lock: comp_entry.child_lock,
            entry_hash: comp_entry.entry_hash().unwrap(),
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: manifest.revision,
            write_seq: 0,
            bucket_head: [0x11; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        c0.sig = keys[0].sign(&c0.digest()).to_bytes();

        let (res, _) = app
            .record_intent_server_receipts(
                &change1_lid,
                &nonce,
                &[c0],
                &[comp_entry],
                500,
                Some("pw"),
            )
            .unwrap();
        assert!(matches!(
            res,
            Some(IntentTerminalResolution::Conflicted { .. })
        ));

        let loser_status = app
            .with_wallet(|w| w.voucher_store.vouchers[&loser_b_lid].status.clone())
            .unwrap();
        assert!(
            matches!(loser_status, crate::VoucherStatus::Quarantined { .. }),
            "H2 ReCheck: distinct-t_id losing branch T_B sharing ForkKey must be quarantined, got: {loser_status:?}"
        );
        // #8b: Because `comp_entry` has a poisoned B1 payload (mismatched `entry_hash` for
        // `winner_tid_c`), `v_winner_c` is NOT an exact `(child_lock, entry_hash)` L2 match
        // and MUST also be quarantined instead of falsely spared on `child_lock` alone.
        let winner_status = app
            .with_wallet(|w| w.voucher_store.vouchers[&winner_c_lid].status.clone())
            .unwrap();
        assert!(
            matches!(winner_status, crate::VoucherStatus::Quarantined { .. }),
            "#8b INVARIANT: B1 payload-mismatched branch T_C sharing child_lock must be quarantined, got: {winner_status:?}"
        );
    }

    #[test]
    fn m5_self_equivocating_server_excluded_while_remaining_honest_quorum_confirms() {
        let dir = tempdir().unwrap();
        let (mut app, keys, _manifest, standards) = intent_fixture(dir.path());
        let local_id = app
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().cloned())
            .unwrap()
            .unwrap();
        app.create_transfer_bundle_with_l2_intents(
            crate::wallet::types::MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![crate::wallet::types::SourceTransfer {
                    local_instance_id: local_id.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
        let intent = app.pending_l2_send_intent(&local_id).unwrap();
        let entry = intent.entries.last().unwrap();
        let eh = entry.entry_hash().unwrap();
        let nonce = [0x44; 32];

        // Keys[0] & keys[1] sign honest matching FirstWrite (2-of-3 threshold satisfied).
        let honest_r0 = make_receipt(
            &keys[0],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce,
        );
        let honest_r1 = make_receipt(
            &keys[1],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce,
        );
        // Keys[2] self-equivocates on the same (slot, manifest_revision) with matching + mismatched entry_hash.
        let bad_r2_a = make_receipt(
            &keys[2],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            eh,
            nonce,
        );
        let mut alt_eh = eh;
        alt_eh[0] ^= 0xFF;
        let bad_r2_b = make_receipt(
            &keys[2],
            &intent,
            LockReceiptKind::FirstWrite,
            entry.child_lock,
            alt_eh,
            nonce,
        );

        let (term, eq_opt) = app
            .record_intent_server_receipts(
                &local_id,
                &nonce,
                &[honest_r0, honest_r1, bad_r2_a, bad_r2_b],
                &[],
                500,
                Some("pw"),
            )
            .unwrap();
        assert!(
            !eq_opt.is_empty(),
            "M5: self-equivocation proof for malicious server keys[2] must still be returned"
        );
        assert!(
            matches!(term, Some(IntentTerminalResolution::Confirmed { .. })),
            "M5: honest 2-of-3 quorum must confirm intent despite keys[2] self-equivocating, got: {term:?}"
        );
        let stored = app.pending_l2_send_intent(&local_id).unwrap();
        let k2_pub = keys[2].verifying_key().to_bytes();
        assert!(
            stored
                .collected_receipts
                .iter()
                .all(|r| r.lock_pub != k2_pub),
            "M5: self-equivocating server key must be excluded from collected_receipts"
        );
    }
}
