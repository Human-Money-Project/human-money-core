//! Stage outbound Sync Lock intent on the same temporary wallet as its new L1 state.
use super::Wallet;
use crate::{
    Error,
    models::{l2_intent::L2SendIntent, layer2_api::AnchorManifest, voucher::Voucher},
    services::l2_gateway,
};

fn invalid(reason: &str) -> Error {
    Error::Validation(crate::error::ValidationError::SecurityViolation(
        reason.into(),
    ))
}

impl Wallet {
    /// Single canonical wallet gatekeeper for external `AnchorManifest` admission enforcing:
    /// (a) `verify_anchor_id` on both cached and incoming manifests,
    /// (b) `verify_incoming_manifest_not_future` on `incoming` (via `validate_external_manifest`),
    /// (c) `AnchorManifest::merge_verified_pair` against `self.profile.l2_anchor_manifests`
    ///     (plus optional `reject_stale_incoming` revision monotonicity check),
    /// (d) `verify_voucher_l2_retention_coverage` on the resolved manifest when `voucher` is `Some`.
    pub(crate) fn admit_external_manifest(
        &self,
        anchor_id: &[u8; 32],
        incoming: Option<&AnchorManifest>,
        voucher: Option<&Voucher>,
        reject_stale_incoming: bool,
    ) -> Result<Option<AnchorManifest>, Error> {
        let anchor_hex = hex::encode(anchor_id);
        let cached = self.profile.l2_anchor_manifests.get(&anchor_hex);
        if let Some(c) = cached {
            c.verify_anchor_id(anchor_id).map_err(|e| {
                invalid(&format!(
                    "invalid cached AnchorManifest migration chain in wallet: {e}"
                ))
            })?;
        }
        if let Some(inc) = incoming {
            l2_gateway::validate_external_manifest(anchor_id, inc, None)?;
        }
        if reject_stale_incoming
            && let (Some(c), Some(inc)) = (cached, incoming)
            && inc.revision < c.revision
        {
            return Err(invalid(&format!(
                "stale AnchorManifest revision {} rejected (wallet already knows revision {})",
                inc.revision, c.revision
            )));
        }
        let resolved = AnchorManifest::merge_verified_pair(anchor_id, cached, incoming)
            .map_err(|e| invalid(&format!("Conflicting AnchorManifest for {anchor_hex}: {e}")))?;
        if let (Some(v), Some(manifest)) = (voucher, resolved.as_ref()) {
            if v.layer2_anchor != Some(*anchor_id) {
                return Err(invalid(
                    "AnchorManifest anchor_id mismatches voucher.layer2_anchor",
                ));
            }
            l2_gateway::verify_voucher_l2_retention_coverage(v, manifest)?;
        }
        Ok(resolved)
    }

    /// Thin `N=0`-aware voucher wrapper delegating directly to `admit_external_manifest`.
    pub(crate) fn resolve_and_verify_voucher_manifest(
        &self,
        voucher: &Voucher,
        incoming: Option<&AnchorManifest>,
        reject_stale_incoming: bool,
    ) -> Result<Option<AnchorManifest>, Error> {
        let Some(anchor_id) = voucher.layer2_anchor else {
            if incoming.is_some() {
                return Err(invalid(
                    "offline (N=0) voucher cannot carry an AnchorManifest",
                ));
            }
            return Ok(None);
        };
        self.admit_external_manifest(&anchor_id, incoming, Some(voucher), reject_stale_incoming)
    }

    /// Rejects operations on vouchers blocked by an unresolved or conflicted durable Sync Lock intent,
    /// including split change branches created before their parent intent reached target-slot quorum.
    pub fn assert_no_blocking_l2_intent(&self, local_instance_id: &str) -> Result<(), Error> {
        if let Some(intent) = self.profile.l2_send_intents.get(local_instance_id)
            && (intent.terminal_resolution.is_none()
                || matches!(
                    intent.terminal_resolution,
                    Some(crate::models::l2_intent::IntentTerminalResolution::Conflicted { .. })
                ))
        {
            return Err(invalid("Output has an unresolved durable L2 send intent"));
        }
        if self.profile.l2_send_intents.values().any(|intent| {
            intent.created_change_local_id.as_deref() == Some(local_instance_id)
                && (matches!(
                    intent.terminal_resolution,
                    Some(crate::models::l2_intent::IntentTerminalResolution::Conflicted { .. })
                ) || (intent.terminal_resolution.is_none() && !intent.has_target_slot_quorum()))
        }) {
            return Err(invalid(
                "Split change voucher is blocked by unresolved or conflicted parent intent",
            ));
        }
        Ok(())
    }

    /// Rejects interactions with identities flagged as `KnownOffender` in the local proof store.
    pub fn assert_not_known_offender(&self, did: &str) -> Result<(), Error> {
        if let crate::models::conflict::TrustStatus::KnownOffender(proof_id) =
            self.check_reputation(did)
        {
            return Err(Error::KnownOffenderTransactionBlocked {
                id: did.to_string(),
                proof_id,
            });
        }
        Ok(())
    }

    /// Builds an outbound Sync Lock `L2SendIntent` for an L2-anchored voucher without persisting
    /// it into profile storage. Returns an explicit error if the voucher is offline (`N = 0`)
    /// or its `AnchorManifest` is not registered in the wallet profile.
    pub(crate) fn build_ephemeral_l2_send_intent(
        &self,
        local_id: &str,
        voucher: &Voucher,
        pow_base_bits: u32,
    ) -> Result<L2SendIntent, Error> {
        let anchor_id = voucher
            .layer2_anchor
            .ok_or_else(|| invalid("offline voucher (N=0) does not produce L2SyncIntent"))?;
        let anchor_hex = hex::encode(anchor_id);
        let manifest = self
            .resolve_and_verify_voucher_manifest(voucher, None, false)?
            .ok_or_else(|| invalid("missing AnchorManifest for voucher layer2_anchor"))?;
        let stored_tickets = self
            .profile
            .l2_genesis_tickets
            .get(&anchor_hex)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        let genesis_tickets = crate::services::l2_gateway::filter_valid_genesis_tickets_for_voucher(
            stored_tickets,
            voucher,
            &anchor_id,
            &manifest,
        );

        let root = voucher
            .transactions
            .first()
            .ok_or_else(|| invalid("intent root missing"))?;
        let transaction = voucher
            .transactions
            .last()
            .ok_or_else(|| invalid("intent transaction missing"))?;

        let root_mig_sig = self
            .profile
            .l2_root_mig_sigs
            .get(&root.t_id)
            .map(|h| humoco_proto::types::decode_hex_fixed::<64>(h))
            .transpose()
            .map_err(|e| invalid(&format!("invalid root_mig_sig hex: {e}")))?;

        let entries = l2_gateway::build_voucher_lock_batch(
            voucher,
            0,
            &self.profile.l2_causal_outputs,
            root_mig_sig,
            pow_base_bits,
        )?;
        let transaction_bytes = serde_json::to_vec(transaction)?;
        if entries.len() > crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER
            || transaction_bytes.len() > 131_072
        {
            return Err(invalid("pending intent byte budget exhausted"));
        }

        let created_at_ms = crate::services::utils::parse_timestamp_ms(&transaction.t_time)?;
        let root_valid_until_ms = crate::services::utils::parse_timestamp_ms(&voucher.valid_until)?;
        let mut created_change_local_id = None;
        if transaction.sender_remaining_amount.is_some()
            && let Some((cid, _)) = self.voucher_store.vouchers.iter().find(|(k, v)| {
                k.as_str() != local_id
                    && v.voucher.voucher_id == voucher.voucher_id
                    && v.voucher.transactions.last().map(|t| &t.t_id) == Some(&transaction.t_id)
            })
        {
            created_change_local_id = Some(cid.clone());
        }

        Ok(L2SendIntent {
            local_instance_id: local_id.into(),
            anchor_id,
            entries,
            manifest,
            genesis_tickets,
            transaction_bytes,
            created_at_ms,
            root_valid_until_ms,
            collected_receipts: Vec::new(),
            mismatched_first_write_receipts: Vec::new(),
            created_change_local_id,
            excluded_equivocating_pubs: Vec::new(),
            conflict_seen_receipts: Vec::new(),
            terminal_resolution: None,
        })
    }

    /// Returns `true` when neither the source nor any split-change voucher referenced by a
    /// `Conflicted` intent still exists as a non-Archived, non-Quarantined voucher.
    pub(crate) fn is_conflicted_intent_orphaned(&self, intent: &L2SendIntent) -> bool {
        let is_live_ref = |lid: &str| {
            self.voucher_store.vouchers.get(lid).is_some_and(|inst| {
                !matches!(
                    inst.status,
                    crate::wallet::instance::VoucherStatus::Archived
                        | crate::wallet::instance::VoucherStatus::Quarantined { .. }
                )
            })
        };
        !is_live_ref(&intent.local_instance_id)
            && !intent
                .created_change_local_id
                .as_deref()
                .is_some_and(is_live_ref)
    }

    pub(crate) fn stage_l2_send_intent(
        &mut self,
        local_id: &str,
        voucher: &Voucher,
        pow_base_bits: u32,
    ) -> Result<L2SendIntent, Error> {
        self.stage_l2_send_intent_with_change(local_id, voucher, pow_base_bits, None)
    }

    pub(crate) fn stage_l2_send_intent_with_change(
        &mut self,
        local_id: &str,
        voucher: &Voucher,
        pow_base_bits: u32,
        explicit_change_local_id: Option<String>,
    ) -> Result<L2SendIntent, Error> {
        if let Some(intent) = self.profile.l2_send_intents.get(local_id)
            && intent.terminal_resolution.is_none()
        {
            return Ok(intent.clone());
        }
        if self.profile.l2_send_intents.len() >= 256 {
            if let Some(bound_ms) = self.conservative_cleanup_now_ms() {
                self.profile.l2_send_intents.retain(|_, intent| {
                    if let Some(res) = &intent.terminal_resolution {
                        let resolved_at = match res {
                            crate::models::l2_intent::IntentTerminalResolution::Conflicted {
                                ..
                            } => {
                                return true;
                            }
                            crate::models::l2_intent::IntentTerminalResolution::Confirmed {
                                resolved_at_ms,
                            }
                            | crate::models::l2_intent::IntentTerminalResolution::Expired {
                                resolved_at_ms,
                            }
                            | crate::models::l2_intent::IntentTerminalResolution::AbandonedByUser {
                                resolved_at_ms,
                            } => *resolved_at_ms,
                        };
                        bound_ms < resolved_at.saturating_add(60_000)
                    } else {
                        true
                    }
                });
                // Capacity relief step 2: evict oldest resolved Confirmed/Expired/AbandonedByUser intents.
                if self.profile.l2_send_intents.len() >= 256 {
                    let mut evictable_terminal: Vec<(u64, String)> = self
                        .profile
                        .l2_send_intents
                        .iter()
                        .filter_map(|(id, intent)| match &intent.terminal_resolution {
                            Some(
                                crate::models::l2_intent::IntentTerminalResolution::Confirmed {
                                    resolved_at_ms,
                                }
                                | crate::models::l2_intent::IntentTerminalResolution::Expired {
                                    resolved_at_ms,
                                }
                                | crate::models::l2_intent::IntentTerminalResolution::AbandonedByUser {
                                    resolved_at_ms,
                                },
                            ) => Some((*resolved_at_ms, id.clone())),
                            _ => None,
                        })
                        .collect();
                    evictable_terminal.sort();
                    for (_, id) in evictable_terminal {
                        if self.profile.l2_send_intents.len() < 256 {
                            break;
                        }
                        self.profile.l2_send_intents.remove(&id);
                    }
                }
                // Capacity relief step 3: evict oldest orphaned Conflicted intents.
                if self.profile.l2_send_intents.len() >= 256 {
                    let mut evictable_orphans: Vec<(u64, String)> = self
                        .profile
                        .l2_send_intents
                        .iter()
                        .filter_map(|(id, intent)| match &intent.terminal_resolution {
                            Some(
                                crate::models::l2_intent::IntentTerminalResolution::Conflicted {
                                    resolved_at_ms,
                                    ..
                                },
                            ) if self.is_conflicted_intent_orphaned(intent) => {
                                Some((*resolved_at_ms, id.clone()))
                            }
                            _ => None,
                        })
                        .collect();
                    evictable_orphans.sort();
                    for (_, id) in evictable_orphans {
                        if self.profile.l2_send_intents.len() < 256 {
                            break;
                        }
                        self.profile.l2_send_intents.remove(&id);
                    }
                }
            }
            if self.profile.l2_send_intents.len() >= 256 {
                return Err(invalid("pending intent capacity exhausted"));
            }
        }
        let mut intent = self.build_ephemeral_l2_send_intent(local_id, voucher, pow_base_bits)?;
        if explicit_change_local_id.is_some() {
            intent.created_change_local_id = explicit_change_local_id;
        }
        let used: usize = self
            .profile
            .l2_send_intents
            .values()
            .map(|i| {
                i.entries.len() * humoco_proto::causal::LOCK_ENTRY_WIRE_LEN
                    + i.transaction_bytes.len()
            })
            .sum();
        if used
            .saturating_add(intent.entries.len() * humoco_proto::causal::LOCK_ENTRY_WIRE_LEN)
            .saturating_add(intent.transaction_bytes.len())
            > 8 * 1024 * 1024
        {
            return Err(invalid("pending intent byte budget exhausted"));
        }
        self.profile
            .l2_send_intents
            .insert(local_id.into(), intent.clone());
        Ok(intent)
    }

    /// Collects `(frontier_slots, non_archived_slots)` still needed for `init_t_id` on `anchor_id`
    /// across non-archived voucher instances and unresolved durable send intents.
    fn collect_protected_l2_qc_slots(
        &self,
        init_t_id: &str,
        anchor_id: &[u8; 32],
    ) -> (
        std::collections::HashSet<[u8; 32]>,
        std::collections::HashSet<[u8; 32]>,
    ) {
        use std::collections::HashSet;
        let mut frontier_slots = HashSet::new();
        let mut non_archived_slots = HashSet::new();

        for inst in self.voucher_store.vouchers.values() {
            if inst.voucher.layer2_anchor != Some(*anchor_id)
                || inst.voucher.transactions.first().map(|t| t.t_id.as_str()) != Some(init_t_id)
                || matches!(
                    inst.status,
                    crate::wallet::instance::VoucherStatus::Archived
                )
            {
                continue;
            }
            let len = inst.voucher.transactions.len();
            for (idx, tx) in inst.voucher.transactions.iter().enumerate() {
                if let Ok(ds_tag) = l2_gateway::derive_challenge_tag_bytes(tx) {
                    let slot = humoco_proto::derive_slot(anchor_id, &ds_tag);
                    non_archived_slots.insert(slot);
                    if idx + 1 == len {
                        frontier_slots.insert(slot);
                    }
                }
            }
        }

        for intent in self.profile.l2_send_intents.values() {
            if intent.terminal_resolution.is_none() && intent.anchor_id == *anchor_id {
                for entry in &intent.entries {
                    frontier_slots.insert(entry.slot);
                    non_archived_slots.insert(entry.slot);
                    if entry.parent_slot != [0u8; 32] {
                        frontier_slots.insert(entry.parent_slot);
                        non_archived_slots.insert(entry.parent_slot);
                    }
                }
            }
        }

        (frontier_slots, non_archived_slots)
    }

    /// Prunes stored `QuorumCertificate`s down to `cap` oldest-first while ensuring active
    /// `frontier_slots` strictly outrank superseded incoming intermediate hops:
    /// 1) archived and not incoming, 2) non-frontier and not incoming,
    /// 3) non-frontier (even if incoming, e.g. superseded ancestor hops),
    /// 4) remaining entries not in `incoming_keys`, 5) oldest tail overflow.
    fn prune_qcs_to_cap(
        qcs: &mut Vec<humoco_proto::QuorumCertificate>,
        incoming_keys: &std::collections::HashSet<([u8; 32], [u8; 32])>,
        frontier_slots: &std::collections::HashSet<[u8; 32]>,
        non_archived_slots: &std::collections::HashSet<[u8; 32]>,
        cap: usize,
    ) -> bool {
        if qcs.len() <= cap {
            return false;
        }
        let mut evict_where = |predicate: &dyn Fn(&humoco_proto::QuorumCertificate) -> bool| {
            let mut excess = qcs.len().saturating_sub(cap);
            if excess == 0 {
                return;
            }
            qcs.retain(|qc| {
                if excess > 0 && predicate(qc) {
                    excess -= 1;
                    false
                } else {
                    true
                }
            });
        };

        evict_where(&|qc| {
            !non_archived_slots.contains(&qc.slot)
                && !incoming_keys.contains(&(qc.slot, qc.child_lock))
        });
        evict_where(&|qc| {
            !frontier_slots.contains(&qc.slot) && !incoming_keys.contains(&(qc.slot, qc.child_lock))
        });
        evict_where(&|qc| !frontier_slots.contains(&qc.slot));
        evict_where(&|qc| !incoming_keys.contains(&(qc.slot, qc.child_lock)));

        if qcs.len() > cap {
            let overflow = qcs.len() - cap;
            qcs.drain(..overflow);
        }
        true
    }

    /// Merges verified `QuorumCertificate`s for `init_t_id` and prunes superseded archived split
    /// certificates so local profile storage stays within `MAX_QUORUM_CERTIFICATES_PER_VOUCHER`.
    pub(crate) fn merge_and_prune_l2_qcs(
        &mut self,
        init_t_id: &str,
        incoming_qcs: &[humoco_proto::QuorumCertificate],
        manifest: &humoco_proto::AnchorManifest,
        anchor_id: &[u8; 32],
    ) -> Result<bool, crate::error::VoucherCoreError> {
        let (frontier_slots, non_archived_slots) =
            self.collect_protected_l2_qc_slots(init_t_id, anchor_id);
        let incoming_keys: std::collections::HashSet<([u8; 32], [u8; 32])> = incoming_qcs
            .iter()
            .filter(|qc| {
                qc.verify_for_historical_revision(manifest, anchor_id)
                    .is_ok()
            })
            .map(|qc| (qc.slot, qc.child_lock))
            .collect();
        let entry = self
            .profile
            .l2_quorum_certificates
            .entry(init_t_id.to_string())
            .or_default();
        let changed = l2_gateway::merge_existing_quorum_certificates(
            entry,
            incoming_qcs,
            manifest,
            anchor_id,
            None,
            usize::MAX,
        )?;
        let pruned = Self::prune_qcs_to_cap(
            entry,
            &incoming_keys,
            &frontier_slots,
            &non_archived_slots,
            crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER,
        );
        Ok(changed || pruned)
    }

    /// Merges verified `LockReceipt`s into `QuorumCertificate`s for `init_t_id` and prunes
    /// superseded archived split certificates under `MAX_QUORUM_CERTIFICATES_PER_VOUCHER`.
    pub(crate) fn merge_and_prune_l2_receipts(
        &mut self,
        init_t_id: &str,
        incoming_receipts: &[humoco_proto::LockReceipt],
        manifest: &humoco_proto::AnchorManifest,
        anchor_id: &[u8; 32],
        allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    ) -> Result<bool, crate::error::VoucherCoreError> {
        let (frontier_slots, non_archived_slots) =
            self.collect_protected_l2_qc_slots(init_t_id, anchor_id);
        let entry = self
            .profile
            .l2_quorum_certificates
            .entry(init_t_id.to_string())
            .or_default();
        let before: std::collections::HashMap<([u8; 32], [u8; 32]), (u64, usize)> = entry
            .iter()
            .map(|qc| {
                (
                    (qc.slot, qc.child_lock),
                    (qc.manifest_revision().unwrap_or(0), qc.receipts.len()),
                )
            })
            .collect();
        let changed = l2_gateway::merge_quorum_certificates(
            entry,
            incoming_receipts,
            manifest,
            anchor_id,
            allowed_slots,
            usize::MAX,
        )?;
        let incoming_keys: std::collections::HashSet<([u8; 32], [u8; 32])> = entry
            .iter()
            .filter(|qc| {
                let state = (qc.manifest_revision().unwrap_or(0), qc.receipts.len());
                before.get(&(qc.slot, qc.child_lock)) != Some(&state)
            })
            .map(|qc| (qc.slot, qc.child_lock))
            .collect();
        let pruned = Self::prune_qcs_to_cap(
            entry,
            &incoming_keys,
            &frontier_slots,
            &non_archived_slots,
            crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER,
        );
        Ok(changed || pruned)
    }

    /// Validates, caches, and propagates an `AnchorManifest` (including same-revision locator
    /// additions) across cached manifests, incomplete checkout purchases, and unresolved L2 send
    /// intents. Returns `Ok(true)` if any wallet state changed.
    pub(crate) fn propagate_l2_anchor_manifest(
        &mut self,
        anchor_id: [u8; 32],
        manifest: humoco_proto::AnchorManifest,
    ) -> Result<bool, Error> {
        let effective_manifest = self
            .admit_external_manifest(&anchor_id, Some(&manifest), None, false)?
            .expect("incoming manifest argument is Some");
        let anchor_hex = hex::encode(anchor_id);
        let mut changed = false;
        if self.profile.l2_anchor_manifests.get(&anchor_hex) != Some(&effective_manifest) {
            self.profile
                .l2_anchor_manifests
                .insert(anchor_hex.clone(), effective_manifest.clone());
            changed = true;
        }

        let _eff_committee = effective_manifest.committee().map_err(invalid)?;

        for purchase in self.profile.l2_checkout_purchases.values_mut() {
            if !purchase.completed {
                for ctx in &mut purchase.contexts {
                    if ctx.anchor_id == anchor_id {
                        match AnchorManifest::merge_verified_pair(
                            &anchor_id,
                            Some(&ctx.manifest),
                            Some(&effective_manifest),
                        ) {
                            Ok(Some(merged)) => {
                                if merged != ctx.manifest {
                                    ctx.manifest = merged;
                                    changed = true;
                                }
                            }
                            Ok(None) => {}
                            Err(reason) => {
                                return Err(invalid(&format!(
                                    "Conflicting AnchorManifest on checkout purchase: {reason}"
                                )));
                            }
                        }
                    }
                }
            }
        }

        let cached_tickets = self.profile.l2_genesis_tickets.get(&anchor_hex).cloned();
        for intent in self.profile.l2_send_intents.values_mut() {
            if intent.terminal_resolution.is_none() && intent.anchor_id == anchor_id {
                if Self::sync_unresolved_intent_manifest(intent, &effective_manifest)? {
                    changed = true;
                }
                if let Some(ref tickets) = cached_tickets {
                    for t in tickets {
                        let valid = crate::services::l2_gateway::is_valid_genesis_ticket_for_manifest_and_slots(
                            t,
                            &anchor_id,
                            &intent.manifest,
                            &intent
                                .entries
                                .first()
                                .map(|e| vec![e.slot])
                                .unwrap_or_default(),
                        );
                        if !valid {
                            continue;
                        }
                        if let Some(ex) = intent.genesis_tickets.iter_mut().find(|e| {
                            e.anchor_id == t.anchor_id
                                && e.lock_pub == t.lock_pub
                                && e.bound_root_slot == t.bound_root_slot
                        }) {
                            if t.issued_at > ex.issued_at {
                                *ex = t.clone();
                                changed = true;
                            }
                        } else {
                            intent.genesis_tickets.push(t.clone());
                            changed = true;
                        }
                    }
                }
            }
        }

        Ok(changed)
    }

    /// Canonical single manifest-sync helper for unresolved `L2SendIntent`s (`#12b`).
    /// Preserves already-`Confirmed` intents' historical receipts untouched while keeping
    /// unresolved intents' receipts (including `conflict_seen_receipts`) pruned to the active rev.
    pub(crate) fn sync_unresolved_intent_manifest(
        intent: &mut L2SendIntent,
        incoming: &AnchorManifest,
    ) -> Result<bool, crate::error::VoucherCoreError> {
        if intent.terminal_resolution.is_some() {
            return Ok(false);
        }
        let merged = match AnchorManifest::merge_verified_pair(
            &intent.anchor_id,
            Some(&intent.manifest),
            Some(incoming),
        ) {
            Ok(Some(m)) => m,
            Ok(None) => return Ok(false),
            Err(reason) => {
                return Err(crate::error::VoucherCoreError::Validation(
                    crate::error::ValidationError::InvalidTransaction(format!(
                        "Conflicting AnchorManifest on send intent: {reason}"
                    )),
                ));
            }
        };
        if merged == intent.manifest {
            return Ok(false);
        }
        if merged.revision != intent.manifest.revision
            && let Ok(eff_committee) = merged.committee()
        {
            let retain_fn = |r: &humoco_proto::LockReceipt| {
                eff_committee.contains(&r.lock_pub)
                    && r.manifest_revision == merged.revision
                    && r.retain_until_quarter == merged.retain_until_quarter
            };
            intent.collected_receipts.retain(retain_fn);
            intent.mismatched_first_write_receipts.retain(retain_fn);
            intent.conflict_seen_receipts.retain(retain_fn);
        }
        intent.manifest = merged;
        Ok(true)
    }
}
