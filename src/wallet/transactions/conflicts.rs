use crate::error::VoucherCoreError;
use crate::models::profile::{FinalizedHopEntry, UserIdentity};
use crate::models::voucher::Voucher;
use crate::services::conflict_manager::{self, parse_rfc3339_nanos, strict_max_floor};
use crate::wallet::Wallet;
use crate::wallet::instance::{VoucherInstance, VoucherStatus};
use std::collections::{HashMap, HashSet};

/// Chooses the earliest conflicting transaction index in `voucher.transactions` so a later hop
/// conflict can NEVER overwrite an earlier hop's `conflict_tx_id` (#12 / #19).
pub(crate) fn choose_earliest_conflict_tx_id(
    voucher: &Voucher,
    existing_tid: Option<&str>,
    new_tid: Option<&str>,
) -> Option<String> {
    let pos_existing = existing_tid.and_then(|id| {
        voucher
            .transactions
            .iter()
            .position(|t| t.t_id == id)
            .map(|p| (p, id))
    });
    let pos_new = new_tid.and_then(|id| {
        voucher
            .transactions
            .iter()
            .position(|t| t.t_id == id)
            .map(|p| (p, id))
    });
    match (pos_existing, pos_new) {
        (Some((pe, e)), Some((pn, n))) => Some(if pe <= pn { e } else { n }.to_string()),
        (Some((_, e)), None) => Some(e.to_string()),
        (None, Some((_, n))) => Some(n.to_string()),
        (None, None) => existing_tid.or(new_tid).map(ToString::to_string),
    }
}

/// Computes a conservative Law-4 `deletable_at` deadline for a locally built proof:
/// `max(voucher.valid_until, monotonic_now + proof_retention_floor_days(offender_id))` (#14d).
pub(crate) fn compute_local_proof_deletable_at(
    ref_now: chrono::DateTime<chrono::Utc>,
    offender_id: &str,
    valid_until: &str,
) -> String {
    let min_del =
        ref_now + chrono::Duration::days(conflict_manager::proof_retention_floor_days(offender_id));
    let parsed_vu = chrono::DateTime::parse_from_rfc3339(valid_until)
        .map(|dt| dt.with_timezone(&chrono::Utc))
        .unwrap_or(min_del);
    parsed_vu
        .max(min_del)
        .to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
}

pub(crate) fn is_quarantinable_status_for_conflict(
    status: &VoucherStatus,
    voucher: &Voucher,
) -> bool {
    matches!(
        status,
        VoucherStatus::Active
            | VoucherStatus::Expired
            | VoucherStatus::PendingReconciliation { .. }
            | VoucherStatus::Endorsed { .. }
            | VoucherStatus::Quarantined { .. }
    ) || (matches!(status, VoucherStatus::Archived)
        && voucher
            .transactions
            .iter()
            .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum QuarantineScope {
    /// Standard conflict status guard: permits `Active`, `Expired`, `PendingReconciliation`,
    /// `Endorsed`, `Quarantined`, and terminal `redeem`/`claim` `Archived` vouchers.
    ConflictStatusGuard,
    /// Additionally permits non-terminal `Archived` split siblings when `new_conflict_tx_id`
    /// matches an actual transaction hop on the voucher.
    IncludeArchivedIfHopPresent,
}

pub(crate) fn build_voucher_event_bff(
    voucher: &Voucher,
) -> crate::models::wallet_event::EventBffData {
    crate::models::wallet_event::EventBffData {
        display_currency: crate::wallet::format_bff_name(
            voucher
                .nominal_value
                .abbreviation
                .as_deref()
                .unwrap_or(&voucher.nominal_value.unit),
            voucher.non_redeemable_test_voucher,
        ),
        amount: voucher.nominal_value.amount.clone(),
        is_test_voucher: voucher.non_redeemable_test_voucher,
        counterparty_id: None,
        counterparty_name: None,
    }
}

/// Transitions `inst` into `VoucherStatus::Quarantined` while preserving the earliest conflicting
/// hop's `conflict_tx_id` if already quarantined. Returns `true` iff `inst` transitioned from a
/// non-Quarantined status to `Quarantined`.
pub(in crate::wallet) fn quarantine_instance_preserving_earliest_hop(
    inst: &mut VoucherInstance,
    reason: String,
    new_conflict_tx_id: Option<&str>,
) -> bool {
    match &inst.status {
        VoucherStatus::Quarantined {
            reason: old_reason,
            conflict_tx_id: old_tid,
        } => {
            let chosen = choose_earliest_conflict_tx_id(
                &inst.voucher,
                old_tid.as_deref(),
                new_conflict_tx_id,
            );
            let next_reason = if chosen.as_deref() == new_conflict_tx_id
                && chosen.as_deref() != old_tid.as_deref()
            {
                reason
            } else {
                old_reason.clone()
            };
            inst.status = VoucherStatus::Quarantined {
                reason: next_reason,
                conflict_tx_id: chosen,
            };
            false
        }
        _ => {
            inst.status = VoucherStatus::Quarantined {
                reason,
                conflict_tx_id: new_conflict_tx_id.map(ToString::to_string),
            };
            true
        }
    }
}

impl Wallet {
    /// Canonical quarantine gatekeeper: preserves the earliest conflicting hop (#8) and
    /// unconditionally emits `WalletEventType::VoucherQuarantined` whenever transitioning from a
    /// non-`Quarantined` status.
    pub(crate) fn quarantine_voucher(
        &mut self,
        local_id: &str,
        reason: String,
        new_conflict_tx_id: Option<&str>,
        scope: QuarantineScope,
    ) -> bool {
        let event_payload = {
            let Some(inst) = self.voucher_store.vouchers.get_mut(local_id) else {
                return false;
            };
            let allowed = is_quarantinable_status_for_conflict(&inst.status, &inst.voucher)
                || (scope == QuarantineScope::IncludeArchivedIfHopPresent
                    && matches!(inst.status, VoucherStatus::Archived)
                    && new_conflict_tx_id.is_some_and(|tid| {
                        inst.voucher.transactions.iter().any(|t| t.t_id == tid)
                    }));
            if !allowed {
                return false;
            }
            if quarantine_instance_preserving_earliest_hop(inst, reason, new_conflict_tx_id) {
                Some((
                    inst.local_instance_id.clone(),
                    inst.voucher.voucher_id.clone(),
                    build_voucher_event_bff(&inst.voucher),
                ))
            } else {
                None
            }
        };
        if let Some((lid, vid, bff)) = event_payload {
            self.emit_event(
                crate::models::wallet_event::WalletEventType::VoucherQuarantined,
                &lid,
                &vid,
                bff,
            );
            return true;
        }
        false
    }

    /// Quarantines all non-archived local vouchers containing an unfinalized `hop_tid` hop.
    pub(crate) fn quarantine_non_archived_hop_siblings(
        &mut self,
        hop_tid: &str,
        reason: &str,
        skip_local_id: Option<&str>,
    ) {
        let mut affected_ids: Vec<String> = self
            .voucher_store
            .vouchers
            .values()
            .filter(|inst| {
                skip_local_id.is_none_or(|skip| skip != inst.local_instance_id)
                    && !matches!(inst.status, VoucherStatus::Archived)
                    && inst
                        .voucher
                        .transactions
                        .iter()
                        .position(|t| t.t_id == hop_tid)
                        .is_some_and(|pos| !self.is_hop_locally_final(&inst.voucher, pos))
            })
            .map(|inst| inst.local_instance_id.clone())
            .collect();
        affected_ids.sort();
        for lid in affected_ids {
            self.quarantine_voucher(
                &lid,
                reason.to_string(),
                Some(hop_tid),
                QuarantineScope::ConflictStatusGuard,
            );
        }
    }

    /// Canonical `l2_finalized_hops` slot revocation helper (also prunes empty inner maps).
    pub(crate) fn revoke_l2_finalized_hop(&mut self, init_t_id: &str, slot_hex: &str) -> bool {
        let Some(map) = self.profile.l2_finalized_hops.get_mut(init_t_id) else {
            return false;
        };
        let removed = map.remove(slot_hex).is_some();
        if map.is_empty() {
            self.profile.l2_finalized_hops.remove(init_t_id);
        }
        removed
    }

    /// Batch helper for revoking multiple `(init_t_id, slot_hex)` Pool-2 finalized entries.
    pub(crate) fn revoke_l2_finalized_hops(
        &mut self,
        slots: impl IntoIterator<Item = (String, String)>,
    ) -> usize {
        let mut revoked = 0usize;
        for (init_t_id, slot_hex) in slots {
            if self.revoke_l2_finalized_hop(&init_t_id, &slot_hex) {
                revoked += 1;
            }
        }
        revoked
    }

    /// Server-wide, fail-closed revocation of Pool-2 `l2_finalized_hops` when any server `lock_pub`
    /// or `admin_pub` is proven in `ServerOffenderList` (`F16`).
    ///
    /// Bucket isolation governs *evidence validity* (`EquivocationProof::verify`), whereas trust
    /// revocation applies server-wide across all anchors referencing the offending `lock_pub` or
    /// `admin_pub`. Prunes offending receipts from stored `l2_quorum_certificates` and revokes
    /// finality on every slot where no valid `>= threshold` stored QC remains (including slots whose
    /// older QC was pruned by `prune_qcs_to_cap`). Never quarantines honest vouchers.
    pub(crate) fn revoke_l2_finality_for_offending_servers(
        &mut self,
        revoked_lock_pubs: &[[u8; 32]],
        revoked_admin_pubs: &[[u8; 32]],
    ) -> usize {
        let revoked_locks: HashSet<[u8; 32]> = revoked_lock_pubs.iter().copied().collect();
        let revoked_admins: HashSet<[u8; 32]> = revoked_admin_pubs.iter().copied().collect();
        if (revoked_locks.is_empty() && revoked_admins.is_empty())
            || self.profile.l2_finalized_hops.is_empty()
        {
            return 0;
        }

        // Map `anchor_id` -> manifest for every stored manifest touching an offending server.
        let mut affected_manifests: HashMap<[u8; 32], humoco_proto::AnchorManifest> =
            HashMap::new();
        for manifest in self.profile.l2_anchor_manifests.values() {
            if let Ok(aid) = manifest.anchor_id()
                && manifest.servers.iter().any(|s| {
                    revoked_locks.contains(&s.lock_pub) || revoked_admins.contains(&s.admin_pub)
                })
            {
                affected_manifests.insert(aid, manifest.clone());
            }
        }

        // Map `init_t_id` -> distinct `anchor_id`s from local vouchers.
        let mut anchors_by_init_tid: HashMap<String, Vec<[u8; 32]>> = HashMap::new();
        for inst in self.voucher_store.vouchers.values() {
            if let Some(aid) = inst.voucher.layer2_anchor
                && let Some(init) = inst.voucher.transactions.first()
            {
                let vec = anchors_by_init_tid.entry(init.t_id.clone()).or_default();
                if !vec.contains(&aid) {
                    vec.push(aid);
                }
            }
        }

        let init_t_ids: Vec<String> = self.profile.l2_finalized_hops.keys().cloned().collect();
        let mut slots_to_revoke: Vec<(String, String)> = Vec::new();

        for init_t_id in init_t_ids {
            // Also infer affected anchors from stored QCs (for archived/pruned voucher edge cases).
            let mut matched_anchors: Vec<([u8; 32], humoco_proto::AnchorManifest)> = Vec::new();
            if let Some(aids) = anchors_by_init_tid.get(&init_t_id) {
                for aid in aids {
                    if let Some(m) = affected_manifests.get(aid) {
                        matched_anchors.push((*aid, m.clone()));
                    }
                }
            }
            if let Some(qcs) = self.profile.l2_quorum_certificates.get(&init_t_id) {
                for (aid, manifest) in &affected_manifests {
                    if matched_anchors.iter().any(|(existing, _)| existing == aid) {
                        continue;
                    }
                    let qc_hits_anchor = qcs.iter().any(|qc| {
                        qc.receipts.iter().any(|r| {
                            manifest.servers.iter().any(|s| s.lock_pub == r.lock_pub)
                                && humoco_proto::derive_bucket(aid, &r.lock_pub) == r.bucket
                        })
                    });
                    if qc_hits_anchor {
                        matched_anchors.push((*aid, manifest.clone()));
                    }
                }
            }

            let qc_directly_signed_by_revoked = self
                .profile
                .l2_quorum_certificates
                .get(&init_t_id)
                .is_some_and(|qcs| {
                    qcs.iter().any(|qc| {
                        qc.receipts
                            .iter()
                            .any(|r| revoked_locks.contains(&r.lock_pub))
                    })
                });

            if matched_anchors.is_empty() && !qc_directly_signed_by_revoked {
                continue;
            }

            let mut effective_offending_locks = revoked_locks.clone();
            for (_, manifest) in &matched_anchors {
                for s in &manifest.servers {
                    if revoked_locks.contains(&s.lock_pub) || revoked_admins.contains(&s.admin_pub)
                    {
                        effective_offending_locks.insert(s.lock_pub);
                    }
                }
            }

            // Strip offending servers from stored QCs and retain only QCs that still satisfy threshold.
            if let Some(qcs) = self.profile.l2_quorum_certificates.get_mut(&init_t_id) {
                for qc in qcs.iter_mut() {
                    qc.receipts
                        .retain(|r| !effective_offending_locks.contains(&r.lock_pub));
                }
                qcs.retain(|qc| {
                    !matched_anchors.is_empty()
                        && matched_anchors.iter().any(|(aid, manifest)| {
                            qc.verify_against_manifest(manifest, aid).is_ok()
                        })
                });
            }

            let surviving_qcs = self.profile.l2_quorum_certificates.get(&init_t_id);
            if let Some(fin_map) = self.profile.l2_finalized_hops.get(&init_t_id) {
                for (slot_hex, fin_entry) in fin_map {
                    let slot_ok = humoco_proto::types::decode_hex_fixed::<32>(slot_hex).ok();
                    let child_ok =
                        humoco_proto::types::decode_hex_fixed::<32>(&fin_entry.child_lock).ok();
                    let eh_ok =
                        humoco_proto::types::decode_hex_fixed::<32>(&fin_entry.entry_hash).ok();
                    let still_has_honest_qc = match (slot_ok, child_ok, eh_ok, surviving_qcs) {
                        (Some(slot), Some(child), Some(eh), Some(qcs)) => qcs.iter().any(|qc| {
                            qc.slot == slot
                                && qc.child_lock == child
                                && qc.receipts.first().is_some_and(|r| r.entry_hash == eh)
                        }),
                        _ => false,
                    };
                    if !still_has_honest_qc {
                        slots_to_revoke.push((init_t_id.clone(), slot_hex.clone()));
                    }
                }
            }
        }

        self.revoke_l2_finalized_hops(slots_to_revoke)
    }
}

pub(crate) type ExtraL2FinalizedMap =
    std::collections::BTreeMap<String, std::collections::BTreeMap<String, FinalizedHopEntry>>;

pub(crate) type StagedL2CausalContext<'a> = (
    &'a std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
    &'a std::collections::BTreeMap<String, String>,
);

impl Wallet {
    /// Unified conflict and quarantine handler.
    ///
    /// Applies offline conflict resolution (`resolve_conflict_offline`),
    /// role determination (Victim vs. Witness), and quarantine-event collection.
    #[cfg(test)]
    pub(in crate::wallet) fn handle_conflicts_and_quarantine(
        &mut self,
        fingerprints: &[crate::models::conflict::TransactionFingerprint],
        proof_opt: Option<crate::models::conflict::ProofOfDoubleSpend>,
        quarantined_events: &mut Vec<(String, String, crate::models::wallet_event::EventBffData)>,
    ) {
        self.handle_conflicts_and_quarantine_with_origin(
            fingerprints,
            proof_opt,
            None,
            None,
            quarantined_events,
        );
    }

    pub(in crate::wallet) fn handle_conflicts_and_quarantine_with_origin(
        &mut self,
        fingerprints: &[crate::models::conflict::TransactionFingerprint],
        proof_opt: Option<crate::models::conflict::ProofOfDoubleSpend>,
        relayed_via_sender: Option<&str>,
        local_identity: Option<&UserIdentity>,
        quarantined_events: &mut Vec<(String, String, crate::models::wallet_event::EventBffData)>,
    ) {
        let is_foreign_witness = relayed_via_sender.is_some();

        // Hard firewall (Law 1): purely foreign gossip collisions NEVER mutate local vouchers
        // and NEVER enter the sealed `proof_store`. Verified Live DID proofs go strictly into
        // the separated `witness_proof_store` (`StorageTier::DeviceState`, cap 100, 1/offender)
        // and the proven Live pair enters `gossip_cache.proven_live_pairs`.
        if is_foreign_witness {
            let own_user_id = self.profile.user_id.trim();
            if let Some(proof) = proof_opt {
                let mut pair_fps: Vec<crate::models::conflict::TransactionFingerprint> =
                    fingerprints.to_vec();
                for pfp in &proof.fingerprints {
                    if !pair_fps
                        .iter()
                        .any(|f| conflict_manager::same_spend_evidence(f, pfp))
                    {
                        pair_fps.push(pfp.clone());
                    }
                }
                if proof.offender_id.trim() != own_user_id {
                    let _ = self.witness_proof_store.insert_live_witness(proof);
                }
                if pair_fps.len() >= 2 {
                    self.gossip_cache
                        .push_proven_live_pair([pair_fps[0].clone(), pair_fps[1].clone()]);
                }
            } else if fingerprints.len() >= 2 {
                self.gossip_cache
                    .push_proven_live_pair([fingerprints[0].clone(), fingerprints[1].clone()]);
            }
            return;
        }

        let gossip_pair = if let Some(proof) = proof_opt {
            let mut resolution_fps: Vec<crate::models::conflict::TransactionFingerprint> =
                fingerprints.to_vec();
            for pfp in &proof.fingerprints {
                if !resolution_fps
                    .iter()
                    .any(|f| conflict_manager::same_spend_evidence(f, pfp))
                {
                    resolution_fps.push(pfp.clone());
                }
            }
            let pair = if resolution_fps.len() >= 2 {
                Some([resolution_fps[0].clone(), resolution_fps[1].clone()])
            } else {
                None
            };
            let qc_protected_lids = self.qc_protected_lids_for_fps(&resolution_fps);
            let equivocated_slots = Self::apply_offline_resolution_and_collect(
                &mut self.voucher_store,
                &resolution_fps,
                &qc_protected_lids,
                quarantined_events,
            );
            self.revoke_l2_finalized_hops(equivocated_slots);

            let own_user_id = self.profile.user_id.trim();
            let is_own_id = |candidate: &str| candidate.trim() == own_user_id;
            let is_own_spend = is_own_id(&proof.offender_id)
                || proof
                    .conflicting_transactions
                    .iter()
                    .any(|tx| tx.sender_id.as_deref().is_some_and(is_own_id));

            if !is_own_spend {
                let conflict_role = self.compute_local_conflict_role(&proof);

                let entry = crate::models::conflict::ProofStoreEntry {
                    proof,
                    local_override: false,
                    local_note: None,
                    conflict_role,
                    origin: crate::models::conflict::ProofOrigin::Local,
                };

                if let Err(err) = self.insert_or_merge_local_proof(entry, local_identity) {
                    log::warn!(
                        "Failed to store or merge local double-spend proof during conflict handling: {err}"
                    );
                }
            }
            pair
        } else {
            let pair = if fingerprints.len() >= 2 {
                Some([fingerprints[0].clone(), fingerprints[1].clone()])
            } else {
                None
            };
            let qc_protected_lids = self.qc_protected_lids_for_fps(fingerprints);
            let equivocated_slots = Self::apply_offline_resolution_and_collect(
                &mut self.voucher_store,
                fingerprints,
                &qc_protected_lids,
                quarantined_events,
            );
            self.revoke_l2_finalized_hops(equivocated_slots);
            pair
        };

        if let Some(pair) = gossip_pair {
            self.gossip_cache.push_proven_live_pair(pair);
        }
    }

    fn compute_local_conflict_role(
        &self,
        proof: &crate::models::conflict::ProofOfDoubleSpend,
    ) -> crate::models::conflict::ConflictRole {
        let has_quarantined = self.voucher_store.vouchers.values().any(|instance| {
            matches!(instance.status, VoucherStatus::Quarantined { .. })
                && proof.conflicting_transactions.iter().any(|tx| {
                    instance.voucher.transactions.iter().any(|l| {
                        l.t_id == tx.t_id
                            && conflict_manager::tx_matches_proof_fork(
                                l,
                                instance.voucher.non_redeemable_test_voucher,
                                proof,
                            )
                    })
                })
        });
        if has_quarantined {
            crate::models::conflict::ConflictRole::Victim
        } else {
            crate::models::conflict::ConflictRole::Witness
        }
    }

    /// Canonical L2 upstream double-spend handler: records the competing fingerprint in the
    /// disposable gossip cache, quarantines any matching local voucher instances deterministically
    /// (preserving earliest `conflict_tx_id` and emitting `VoucherQuarantined`), stores the
    /// `ProofOfDoubleSpend` with dynamic `Victim`/`Witness` role + >=5y retention (`#14d`),
    /// and queues the Live proven pair.
    pub(crate) fn apply_l2_upstream_conflict_and_quarantine(
        &mut self,
        local_fp: crate::models::conflict::TransactionFingerprint,
        competing_fp: crate::models::conflict::TransactionFingerprint,
        hop_tx: &crate::models::voucher::Transaction,
        voucher: &Voucher,
        skip_local_id: Option<&str>,
        identity: &UserIdentity,
    ) {
        let ds_tag_str = competing_fp.ds_tag.clone();
        if !competing_fp.non_redeemable_test_voucher {
            let _ = self.admit_foreign_gossip_trace(competing_fp.clone());
        }

        // Deterministically quarantine all local non-QC-confirmed losing voucher instances that
        // share the conflicting hop's exact ForkKey `(ds_tag, sender_ephemeral_pub, commitment_c, is_test)`,
        // excluding `competing_fp.t_id`, stamping each local voucher's OWN matched `tx.t_id` (#19).
        let is_test = voucher.non_redeemable_test_voucher;
        let affected_targets: Vec<(String, String)> = self
            .voucher_store
            .vouchers
            .iter()
            .filter_map(|(lid, inst)| {
                if skip_local_id.is_some_and(|skip| skip == lid.as_str())
                    || inst.voucher.non_redeemable_test_voucher != is_test
                {
                    return None;
                }
                let matched_tid =
                    inst.voucher
                        .transactions
                        .iter()
                        .enumerate()
                        .find_map(|(pos, tx)| {
                            if tx.t_id == competing_fp.t_id
                                || self.is_hop_locally_final(&inst.voucher, pos)
                            {
                                return None;
                            }
                            let matches = if hop_tx.t_type == "init" {
                                tx.t_id == hop_tx.t_id
                            } else {
                                tx.sender_ephemeral_pub.as_deref()
                                    == Some(competing_fp.sender_ephemeral_pub.as_str())
                                    && tx.trap_data.as_ref().is_some_and(|td| {
                                        td.ds_tag == ds_tag_str
                                            && conflict_manager::spend_commitment_matches(
                                                &td.commitment_c,
                                                &competing_fp.commitment_c,
                                            )
                                    })
                            };
                            matches.then(|| tx.t_id.clone())
                        })?;
                Some((lid.clone(), matched_tid))
            })
            .collect();
        for (lid, matched_tid) in affected_targets {
            self.quarantine_voucher(
                &lid,
                format!(
                    "Upstream double-spend detected via Sync Lock entry at transaction {}",
                    matched_tid
                ),
                Some(&matched_tid),
                QuarantineScope::ConflictStatusGuard,
            );
        }

        // Genesis (`init`) locks carry `"none"` placeholders and cannot form spend SST trap proofs.
        if hop_tx.t_type == "init" || conflict_manager::is_init_fingerprint(&local_fp) {
            return;
        }

        self.promote_colliding_fp_pair_to_proof_store(
            &local_fp,
            &competing_fp,
            hop_tx,
            voucher,
            identity,
        );

        // DESIGN INTENT (#11): Tier-1 (opaque/unreadable AEAD) and Hop-0 L2 conflicts intentionally
        // quarantine via L2 gateway / Online-Green outcomes without persisting a separate Tier-1
        // offline conflict table (KISS): SST V5 covers decryptable L1 fraud, while L2 blocks Tier-1 online.
        self.gossip_cache
            .push_proven_live_pair([local_fp, competing_fp]);
    }

    /// Promotes a verified colliding SST V5 fingerprint pair (`local_fp`, `competing_fp`) at
    /// `hop_tx` into the sealed `proof_store`, preserving the `P1-OP-01` self-accusation guard
    /// (own-slot/self-clone collisions quarantine locally without writing a self-accusing proof).
    fn promote_colliding_fp_pair_to_proof_store(
        &mut self,
        local_fp: &crate::models::conflict::TransactionFingerprint,
        competing_fp: &crate::models::conflict::TransactionFingerprint,
        hop_tx: &crate::models::voucher::Transaction,
        voucher: &Voucher,
        identity: &UserIdentity,
    ) {
        if hop_tx.t_type == "init" || conflict_manager::is_init_fingerprint(local_fp) {
            return;
        }
        let mut offender_id = format!("ephemeral:{}", local_fp.sender_ephemeral_pub);
        if let Ok(pt) =
            crate::services::trap_manager::extract_sst_v5_identity(local_fp, competing_fp)
            && let Ok(pk) = ed25519_dalek::VerifyingKey::from_bytes(&pt.compress().to_bytes())
            && let Ok(did) = crate::services::crypto::create_user_id(&pk)
        {
            offender_id = did;
        }

        let own_user_id = identity.user_id.trim();
        let is_own_id = |candidate: &str| candidate.trim() == own_user_id;
        let is_own_spend =
            is_own_id(&offender_id) || hop_tx.sender_id.as_deref().is_some_and(is_own_id);
        if is_own_spend {
            return;
        }

        let competing_tx = crate::models::voucher::Transaction {
            t_id: competing_fp.t_id.clone(),
            prev_hash: hop_tx.prev_hash.clone(),
            t_type: "gossip_soft_placeholder".to_string(),
            amount: "0.00 (L2 Conflict)".to_string(),
            t_time: competing_fp.encrypted_timestamp.to_string(),
            sender_ephemeral_pub: Some(competing_fp.sender_ephemeral_pub.clone()),
            layer2_signature: Some(competing_fp.layer2_signature.clone()),
            trap_data: Some(crate::models::voucher::TrapData {
                ds_tag: competing_fp.ds_tag.clone(),
                commitment_c: competing_fp.commitment_c.clone(),
                trap_p: competing_fp.trap_p.clone(),
                sigma_c: competing_fp.sigma_c.clone(),
                sigma_z_x: competing_fp.sigma_z_x.clone(),
                sigma_z_h: competing_fp.sigma_z_h.clone(),
            }),
            ..Default::default()
        };
        let deletable_at = compute_local_proof_deletable_at(
            self.monotonic_guard_now(),
            &offender_id,
            &voucher.valid_until,
        );
        if let Ok(mut proof) = conflict_manager::create_proof_of_double_spend(
            offender_id,
            hop_tx.prev_hash.clone(),
            competing_fp.ds_tag.clone(),
            vec![hop_tx.clone(), competing_tx],
            deletable_at,
            identity,
            voucher.non_redeemable_test_voucher,
        ) {
            proof.fingerprints = vec![local_fp.clone(), competing_fp.clone()];
            proof.affected_voucher_name = Some(voucher.voucher_standard.name.clone());
            proof.voucher_standard_uuid = Some(voucher.voucher_standard.uuid.clone());
            let conflict_role = self.compute_local_conflict_role(&proof);
            if conflict_manager::resign_proof_of_double_spend(&mut proof, identity).is_ok()
                && let Err(err) = self.insert_or_merge_local_proof(
                    crate::models::conflict::ProofStoreEntry {
                        proof,
                        conflict_role,
                        local_override: false,
                        local_note: None,
                        origin: crate::models::conflict::ProofOrigin::Local,
                    },
                    Some(identity),
                )
            {
                log::warn!(
                    "Failed to store local resolution proof during conflict handling: {err}"
                );
            }
        }
    }

    /// Unified upstream conflict check + quarantine + Law-1 Victim proof promotion (W8-#5a).
    ///
    /// If `local_id`'s voucher hits any non-overridden upstream conflict (from `proof_store`,
    /// `witness_proof_store`, or `gossip_cache.proven_live_pairs`), quarantines `local_id` at the
    /// earliest conflicting hop and promotes the triggering witness/gossip evidence into the
    /// sealed `proof_store` as `ConflictRole::Victim` (strictly respecting `local_override` and
    /// the `P1-OP-01` self-accusation guard). Returns `Some(reason)` if quarantined.
    pub(crate) fn quarantine_on_upstream_conflict(
        &mut self,
        local_id: &str,
        reason_prefix: &str,
        identity: &UserIdentity,
    ) -> Option<String> {
        let voucher = self.voucher_store.vouchers.get(local_id)?.voucher.clone();
        let earliest_tid = self.find_earliest_upstream_conflict_tx_id(&voucher)?;
        let reason = format!(
            "{reason_prefix}: {}",
            crate::error::VoucherCoreError::VoucherInQuarantine
        );

        let own_user_id = identity.user_id.trim();
        let is_own_offender = |proof: &crate::models::conflict::ProofOfDoubleSpend| -> bool {
            if proof.offender_id.trim() == own_user_id {
                return true;
            }
            conflict_manager::extract_sst_v5_did_from_proof_traps(proof)
                .is_some_and(|(_, pk)| pk == identity.public_key)
        };

        let overridden_keys: HashSet<crate::models::conflict::ForkKey> = self
            .proof_store
            .proofs
            .values()
            .filter(|e| e.local_override)
            .flat_map(|e| e.proof.extract_fork_keys())
            .collect();

        // Collect triggering witness proofs & existing proof_store Witness entries BEFORE
        // mutating `voucher_store` so `is_local_surviving_winner` evaluates the exact pre-state.
        let mut witness_to_promote: Vec<crate::models::conflict::ProofOfDoubleSpend> = Vec::new();
        for w in self.non_overridden_witness_proofs() {
            if is_own_offender(w) {
                continue;
            }
            let matches_voucher = voucher.transactions.iter().any(|tx| {
                conflict_manager::tx_matches_proof_fork(tx, voucher.non_redeemable_test_voucher, w)
            });
            if matches_voucher
                && !self.is_local_surviving_winner_with_context(&voucher, w, None, None)
            {
                witness_to_promote.push(w.clone());
            }
        }
        let mut proof_ids_to_upgrade: Vec<String> = Vec::new();
        for (pid, entry) in &self.proof_store.proofs {
            if entry.local_override
                || entry.conflict_role == crate::models::conflict::ConflictRole::Victim
                || is_own_offender(&entry.proof)
            {
                continue;
            }
            let matches_voucher = voucher.transactions.iter().any(|tx| {
                conflict_manager::tx_matches_proof_fork(
                    tx,
                    voucher.non_redeemable_test_voucher,
                    &entry.proof,
                )
            });
            if matches_voucher
                && !self.is_local_surviving_winner_with_context(&voucher, &entry.proof, None, None)
            {
                proof_ids_to_upgrade.push(pid.clone());
            }
        }

        let mut pairs_to_promote: Vec<(
            crate::models::conflict::TransactionFingerprint,
            crate::models::conflict::TransactionFingerprint,
            crate::models::voucher::Transaction,
        )> = Vec::new();
        for pair in &self.gossip_cache.proven_live_pairs {
            let [fp_a, fp_b] = pair;
            let pair_fk = crate::models::conflict::ForkKey::from_fingerprint(fp_a);
            if !pair_fk.is_valid_spend_key()
                || pair_fk != crate::models::conflict::ForkKey::from_fingerprint(fp_b)
                || fp_a.t_id == fp_b.t_id
                || overridden_keys.contains(&pair_fk)
                || !conflict_manager::verify_fingerprint_signature(fp_a)
                || !conflict_manager::verify_fingerprint_signature(fp_b)
            {
                continue;
            }
            let Some(hop_tx) = voucher.transactions.iter().find(|tx| {
                conflict_manager::tx_matches_fork_key(
                    tx,
                    voucher.non_redeemable_test_voucher,
                    &pair_fk,
                )
            }) else {
                continue;
            };
            if !self.is_local_surviving_winner_for_fork_with_context(
                &voucher,
                &pair_fk,
                &[],
                pair,
                None,
                None,
            ) {
                let (local_fp, competing_fp) = if fp_a.t_id == hop_tx.t_id {
                    (fp_a.clone(), fp_b.clone())
                } else if fp_b.t_id == hop_tx.t_id {
                    (fp_b.clone(), fp_a.clone())
                } else {
                    (fp_a.clone(), fp_b.clone())
                };
                pairs_to_promote.push((local_fp, competing_fp, hop_tx.clone()));
            }
        }

        self.quarantine_voucher(
            local_id,
            reason.clone(),
            Some(&earliest_tid),
            QuarantineScope::ConflictStatusGuard,
        );

        for pid in proof_ids_to_upgrade {
            if let Some(entry) = self.proof_store.proofs.get_mut(&pid) {
                entry.conflict_role = crate::models::conflict::ConflictRole::Victim;
            }
        }
        for proof in witness_to_promote {
            let _ = self.insert_or_merge_local_proof(
                crate::models::conflict::ProofStoreEntry {
                    proof,
                    conflict_role: crate::models::conflict::ConflictRole::Victim,
                    local_override: false,
                    local_note: None,
                    origin: crate::models::conflict::ProofOrigin::Imported,
                },
                Some(identity),
            );
        }
        for (local_fp, competing_fp, hop_tx) in pairs_to_promote {
            self.promote_colliding_fp_pair_to_proof_store(
                &local_fp,
                &competing_fp,
                &hop_tx,
                &voucher,
                identity,
            );
        }

        Some(reason)
    }

    /// Verifies a Sync Lock `LockEntry` against every anchored voucher hop in `bundle` using
    /// Tier-1 causal conflict verification first (`#2b` — never drops conflicts on poisoned AEAD),
    /// then runs Tier-2 SST V5 extraction best-effort and quarantines affected local instances.
    pub(crate) fn verify_and_apply_competing_l2_entry_on_bundle(
        &mut self,
        identity: &UserIdentity,
        bundle: &crate::models::profile::TransactionBundle,
        conflicting_entry: &crate::models::layer2_api::LockEntry,
        pow_base_bits: u32,
    ) -> Result<bool, crate::Error> {
        for voucher in &bundle.vouchers {
            let Some(anchor_id) = voucher.layer2_anchor else {
                continue;
            };
            let anchor_hex = hex::encode(anchor_id);
            let creator_mig_pub = bundle
                .anchor_manifest_for(&anchor_id)
                .map(|m| m.creator_root_pub)
                .or_else(|| {
                    self.profile
                        .l2_anchor_manifests
                        .get(&anchor_hex)
                        .filter(|m| m.verify_anchor_id(&anchor_id).is_ok())
                        .map(|m| m.creator_root_pub)
                });
            let init_mig_sig = voucher.transactions.first().and_then(|init| {
                bundle.root_mig_sig_for(&init.t_id).or_else(|| {
                    self.profile
                        .l2_root_mig_sigs
                        .get(&init.t_id)
                        .and_then(|h| humoco_proto::types::decode_hex_fixed::<64>(h).ok())
                })
            });
            let mut merged_causal = self.profile.l2_causal_outputs.clone();
            merged_causal.extend(
                bundle
                    .causal_outputs
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone())),
            );
            for (hop_idx, hop_tx) in voucher.transactions.iter().enumerate() {
                let Ok(ds_tag) = crate::services::l2_gateway::derive_challenge_tag_bytes(hop_tx)
                else {
                    continue;
                };
                if humoco_proto::derive_slot(&anchor_id, &ds_tag) != conflicting_entry.slot {
                    continue;
                }
                let expected_local_eh = crate::services::l2_gateway::compute_expected_hop_lock(
                    voucher,
                    hop_idx,
                    &merged_causal,
                    if hop_idx == 0 { init_mig_sig } else { None },
                )
                .ok()
                .map(|h| h.expected_entry_hash);
                if crate::services::l2_gateway::verify_competing_causal_conflict(
                    &anchor_id,
                    &ds_tag,
                    conflicting_entry,
                    voucher,
                    expected_local_eh.as_ref(),
                    creator_mig_pub.as_ref(),
                    pow_base_bits,
                )
                .is_err()
                {
                    continue;
                }

                self.apply_verified_competing_l2_entry(
                    &anchor_id,
                    &ds_tag,
                    conflicting_entry,
                    hop_tx,
                    voucher,
                    creator_mig_pub.as_ref(),
                    pow_base_bits,
                    &format!(
                        "Upstream L2 causal conflict detected on hop {} (Tier-1 competing entry)",
                        hop_tx.t_id
                    ),
                    None,
                    identity,
                );
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Unified L2 competing-entry processor (`#5`, `#11`, `#14d`):
    /// 1. Unconditionally quarantines every unfinalized local fork sibling matching `hop_tx`
    ///    whose hop entry does NOT match `competing_entry` in both `child_lock` and `entry_hash`.
    /// 2. Best-effort extracts SST V5 offender proof & stores it with `Victim`/`Witness` role and >=5y retention.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn apply_verified_competing_l2_entry(
        &mut self,
        anchor_id: &[u8; 32],
        ds_tag: &[u8; 32],
        competing_entry: &crate::models::layer2_api::LockEntry,
        hop_tx: &crate::models::voucher::Transaction,
        voucher: &Voucher,
        creator_mig_pub: Option<&[u8; 32]>,
        pow_base_bits: u32,
        reason_prefix: &str,
        skip_local_id: Option<&str>,
        identity: &UserIdentity,
    ) {
        self.quarantine_unfinalized_fork_siblings_for_l2_entry(
            hop_tx,
            voucher.non_redeemable_test_voucher,
            competing_entry,
            reason_prefix,
            skip_local_id,
        );
        if let Ok(competing_fp) =
            crate::services::l2_gateway::verify_competing_entry_and_build_fingerprint(
                anchor_id,
                ds_tag,
                competing_entry,
                voucher,
                creator_mig_pub,
                pow_base_bits,
            )
            && let Ok(local_fp) =
                conflict_manager::create_fingerprint_for_transaction(hop_tx, voucher)
        {
            self.apply_l2_upstream_conflict_and_quarantine(
                local_fp,
                competing_fp,
                hop_tx,
                voucher,
                skip_local_id,
                identity,
            );
        }
    }

    /// Quarantines every unfinalized local voucher branch matching `hop_tx` (by `t_id` or `ForkKey`)
    /// whose hop entry does NOT match `competing_entry` in both `child_lock` and `entry_hash` (#14a).
    pub(crate) fn quarantine_unfinalized_fork_siblings_for_l2_entry(
        &mut self,
        hop_tx: &crate::models::voucher::Transaction,
        is_test_voucher: bool,
        competing_entry: &humoco_proto::LockEntry,
        reason_prefix: &str,
        skip_local_id: Option<&str>,
    ) {
        let target_fk = conflict_manager::fork_key_for_transaction(hop_tx, is_test_voucher);
        let mut target_lids: Vec<(String, String)> = self
            .voucher_store
            .vouchers
            .iter()
            .filter_map(|(lid, inst)| {
                if skip_local_id.is_some_and(|skip| skip == lid.as_str())
                    || inst.voucher.non_redeemable_test_voucher != is_test_voucher
                {
                    return None;
                }
                inst.voucher
                    .transactions
                    .iter()
                    .enumerate()
                    .find(|(pos, tx)| {
                        let same_fork = tx.t_id == hop_tx.t_id
                            || (target_fk.is_some()
                                && conflict_manager::fork_key_for_transaction(
                                    tx,
                                    inst.voucher.non_redeemable_test_voucher,
                                ) == target_fk);
                        if !same_fork || self.is_hop_locally_final(&inst.voucher, *pos) {
                            return false;
                        }
                        let inst_rms = inst
                            .voucher
                            .transactions
                            .first()
                            .and_then(|init| self.profile.l2_root_mig_sigs.get(&init.t_id))
                            .and_then(|h| humoco_proto::types::decode_hex_fixed::<64>(h).ok());
                        !crate::services::l2_gateway::local_hop_matches_l2_entry(
                            &inst.voucher,
                            *pos,
                            &self.profile.l2_causal_outputs,
                            inst_rms,
                            competing_entry,
                        )
                    })
                    .map(|(_, tx)| (lid.clone(), tx.t_id.clone()))
            })
            .collect();
        target_lids.sort_by(|a, b| a.0.cmp(&b.0));
        for (lid, conflict_tid) in target_lids {
            self.quarantine_voucher(
                &lid,
                reason_prefix.to_string(),
                Some(&conflict_tid),
                QuarantineScope::IncludeArchivedIfHopPresent,
            );
        }
    }

    /// Records Pool-2 locally Green-checkout-finalized `(slot, child_lock, entry_hash)` entries
    /// under `self.profile.l2_finalized_hops[init_t_id]` and removes newly finalized tips from
    /// `gossip_cache.local_tips` ("Online turns gossip silent").
    ///
    /// Fails closed (and revokes the tainted slot entry) if two conflicting `(child_lock, entry_hash)`
    /// tuples are observed for the same slot (server equivocation).
    pub(crate) fn record_l2_finalized_hop_entries(
        &mut self,
        init_t_id: &str,
        hops: &std::collections::BTreeMap<String, FinalizedHopEntry>,
    ) -> Result<bool, VoucherCoreError> {
        if hops.is_empty() {
            return Ok(false);
        }
        let mut changed = false;
        let entry = self
            .profile
            .l2_finalized_hops
            .entry(init_t_id.to_string())
            .or_default();
        for (slot_hex, incoming) in hops {
            match entry.get(slot_hex) {
                Some(existing) if existing != incoming => {
                    entry.remove(slot_hex);
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::SecurityViolation(
                            "conflicting locally finalized L2 hop on slot (server equivocation)"
                                .into(),
                        ),
                    ));
                }
                Some(_) => {}
                None => {
                    entry.insert(slot_hex.clone(), incoming.clone());
                    changed = true;
                }
            }
        }
        // Online turns gossip silent: drop any local offline tip whose hop is now Online-Green.
        let mut keys_to_prune = Vec::new();
        for inst in self.voucher_store.vouchers.values() {
            if inst
                .voucher
                .transactions
                .first()
                .is_none_or(|t| t.t_id != init_t_id)
            {
                continue;
            }
            let Some(anchor_id) = inst.voucher.layer2_anchor else {
                continue;
            };
            for tx in &inst.voucher.transactions {
                if let Ok(ds_tag) = crate::services::l2_gateway::derive_challenge_tag_bytes(tx) {
                    let slot_hex = hex::encode(humoco_proto::derive_slot(&anchor_id, &ds_tag));
                    if hops.contains_key(&slot_hex)
                        && let Some(fk) = conflict_manager::fork_key_for_transaction(
                            tx,
                            inst.voucher.non_redeemable_test_voucher,
                        )
                    {
                        keys_to_prune.push(fk);
                    }
                }
            }
        }
        for fk in keys_to_prune {
            self.gossip_cache.remove_local_tip(&fk);
        }
        Ok(changed)
    }

    fn hop_slot_and_child_hex(
        voucher: &Voucher,
        hop_pos: usize,
    ) -> Option<(String, String, String)> {
        let anchor_id = voucher.layer2_anchor?;
        let init = voucher.transactions.first()?;
        let tx = voucher.transactions.get(hop_pos)?;
        let ds_tag = crate::services::l2_gateway::derive_challenge_tag_bytes(tx).ok()?;
        let child_bytes =
            crate::services::crypto::decode_bs58_fixed::<32>(&tx.t_id, "tx.t_id").ok()?;
        let slot_hex = hex::encode(humoco_proto::derive_slot(&anchor_id, &ds_tag));
        let child_hex = hex::encode(child_bytes);
        Some((init.t_id.clone(), slot_hex, child_hex))
    }

    /// Returns `true` when `hop_pos` itself holds Pool-2 local Green-checkout finality in
    /// `profile.l2_finalized_hops` (never from transported Pool-1 `l2_quorum_certificates`
    /// and never inferred from a younger descendant hop `k > hop_pos`).
    pub(crate) fn is_hop_locally_final(&self, voucher: &Voucher, hop_pos: usize) -> bool {
        self.is_hop_locally_final_with(voucher, hop_pos, None)
    }

    /// Returns the expected `entry_hash` (hex-encoded) for `hop_pos` from staged ingress
    /// sidecars or stored profile causal context (#8), or `None` when L2 context is absent.
    fn expected_hop_entry_hash_hex(
        &self,
        voucher: &Voucher,
        hop_pos: usize,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> Option<String> {
        let hop_tx = voucher.transactions.get(hop_pos)?;
        let root_mig_sig = if hop_pos == 0 {
            let init_t_id = &voucher.transactions.first()?.t_id;
            staged_sidecars
                .and_then(|(_, rms)| rms.get(init_t_id))
                .or_else(|| self.profile.l2_root_mig_sigs.get(init_t_id))
                .and_then(|h| humoco_proto::types::decode_hex_fixed::<64>(h).ok())
        } else {
            None
        };
        let lock = if let Some((staged_causal, _)) = staged_sidecars
            && let Some(p) = staged_causal.get(&hop_tx.t_id)
        {
            let single = std::collections::BTreeMap::from([(hop_tx.t_id.clone(), p.clone())]);
            crate::services::l2_gateway::compute_expected_hop_lock(
                voucher,
                hop_pos,
                &single,
                root_mig_sig,
            )
        } else {
            crate::services::l2_gateway::compute_expected_hop_lock(
                voucher,
                hop_pos,
                &self.profile.l2_causal_outputs,
                root_mig_sig,
            )
        };
        lock.ok().map(|l| hex::encode(l.expected_entry_hash))
    }

    pub(crate) fn is_hop_locally_final_with(
        &self,
        voucher: &Voucher,
        hop_pos: usize,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
    ) -> bool {
        self.is_hop_locally_final_with_context(voucher, hop_pos, extra_finalized, None)
    }

    pub(crate) fn is_hop_locally_final_with_context(
        &self,
        voucher: &Voucher,
        hop_pos: usize,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> bool {
        let Some((init_t_id, slot_hex, child_hex)) = Self::hop_slot_and_child_hex(voucher, hop_pos)
        else {
            return false;
        };
        let Some(expected_eh_hex) =
            self.expected_hop_entry_hash_hex(voucher, hop_pos, staged_sidecars)
        else {
            return false;
        };
        let stored = self
            .profile
            .l2_finalized_hops
            .get(&init_t_id)
            .and_then(|m| m.get(&slot_hex));
        let staged = extra_finalized
            .and_then(|m| m.get(&init_t_id))
            .and_then(|m| m.get(&slot_hex));
        if stored.is_some_and(|e| e.child_lock != child_hex || e.entry_hash != expected_eh_hex)
            || staged.is_some_and(|e| e.child_lock != child_hex || e.entry_hash != expected_eh_hex)
        {
            return false;
        }
        if let (Some(s), Some(st)) = (stored, staged)
            && s.entry_hash != st.entry_hash
        {
            return false;
        }
        stored.is_some_and(|e| e.child_lock == child_hex && e.entry_hash == expected_eh_hex)
            || staged.is_some_and(|e| e.child_lock == child_hex && e.entry_hash == expected_eh_hex)
    }

    /// Returns `true` when Pool-2 already holds local Green finality for a DIFFERENT
    /// competing `child_lock` or `entry_hash` (#8) on `hop_pos`'s slot.
    pub(crate) fn has_competing_locally_final_hop_with_context(
        &self,
        voucher: &Voucher,
        hop_pos: usize,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> bool {
        let Some((init_t_id, slot_hex, child_hex)) = Self::hop_slot_and_child_hex(voucher, hop_pos)
        else {
            return false;
        };
        let expected_eh_hex = self.expected_hop_entry_hash_hex(voucher, hop_pos, staged_sidecars);
        let stored = self
            .profile
            .l2_finalized_hops
            .get(&init_t_id)
            .and_then(|m| m.get(&slot_hex));
        let staged = extra_finalized
            .and_then(|m| m.get(&init_t_id))
            .and_then(|m| m.get(&slot_hex));
        let mismatches = |e: &FinalizedHopEntry| {
            e.child_lock != child_hex
                || expected_eh_hex
                    .as_deref()
                    .is_some_and(|exp| e.entry_hash != exp)
        };
        stored.is_some_and(mismatches) || staged.is_some_and(mismatches)
    }

    pub(in crate::wallet) fn qc_protected_lids_for_fps(
        &self,
        fingerprints: &[crate::models::conflict::TransactionFingerprint],
    ) -> HashSet<String> {
        self.voucher_store
            .vouchers
            .iter()
            .filter_map(|(lid, inst)| {
                let protected = fingerprints.iter().any(|fp| {
                    inst.voucher.non_redeemable_test_voucher == fp.non_redeemable_test_voucher
                        && inst
                            .voucher
                            .transactions
                            .iter()
                            .enumerate()
                            .any(|(pos, tx)| {
                                tx.sender_ephemeral_pub.as_deref()
                                    == Some(fp.sender_ephemeral_pub.as_str())
                                    && tx.trap_data.as_ref().is_some_and(|td| {
                                        td.ds_tag == fp.ds_tag
                                            && conflict_manager::spend_commitment_matches(
                                                &td.commitment_c,
                                                &fp.commitment_c,
                                            )
                                    })
                                    && self.is_hop_locally_final(&inst.voucher, pos)
                            })
                });
                protected.then(|| lid.clone())
            })
            .collect()
    }

    /// Returns `true` when `voucher` represents the wallet's own non-quarantined (`Active` or
    /// `Expired`) winning branch of `proof` — either confirmed by local Pool-2 Green finality
    /// or verified as the deterministic offline Earliest-Wins winner (for both offline `N=0` and
    /// offline-received L2-anchored vouchers lacking Pool-2 finality).
    fn is_local_surviving_winner_with_context(
        &self,
        voucher: &Voucher,
        proof: &crate::models::conflict::ProofOfDoubleSpend,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> bool {
        let Some((proof_ds_tag, proof_eph, proof_c)) = conflict_manager::proof_fork_key(proof)
        else {
            return false;
        };
        let fork_key = crate::models::conflict::ForkKey::new(
            proof_ds_tag.to_string(),
            proof_eph.to_string(),
            proof_c.to_string(),
            proof.non_redeemable_test_voucher,
        );
        self.is_local_surviving_winner_for_fork_with_context(
            voucher,
            &fork_key,
            &proof.conflicting_transactions,
            &proof.fingerprints,
            extra_finalized,
            staged_sidecars,
        )
    }

    /// Returns `true` when `voucher` represents the wallet's own non-quarantined (`Active` or
    /// `Expired`) winning branch of `fork_key` — either confirmed by local Pool-2 Green finality
    /// or verified as the deterministic offline Earliest-Wins winner against `competing_txs` /
    /// `competing_fps` (for both `ProofOfDoubleSpend` and `gossip_cache.proven_live_pairs`).
    fn is_local_surviving_winner_for_fork_with_context(
        &self,
        voucher: &Voucher,
        fork_key: &crate::models::conflict::ForkKey,
        competing_txs: &[crate::models::voucher::Transaction],
        competing_fps: &[crate::models::conflict::TransactionFingerprint],
        extra_finalized: Option<&ExtraL2FinalizedMap>,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> bool {
        let matching_hops: Vec<(usize, &crate::models::voucher::Transaction)> = voucher
            .transactions
            .iter()
            .enumerate()
            .filter(|(_, tx)| {
                conflict_manager::tx_matches_fork_key(
                    tx,
                    voucher.non_redeemable_test_voucher,
                    fork_key,
                )
            })
            .collect();
        if matching_hops.is_empty() {
            return false;
        }

        let now_nanos = crate::services::utils::now_utc()
            .timestamp_nanos_opt()
            .and_then(|n| u128::try_from(n).ok())
            .unwrap_or_default();

        for (hop_pos, hop_tx) in matching_hops {
            // Authoritative Online-Green finality (#13) is checked BEFORE local offline
            // quarantine scans so stale offline quarantine on a split sibling never overrides
            // a verified Online-Green hop (while server equivocation still fails closed).
            if self.has_competing_locally_final_hop_with_context(
                voucher,
                hop_pos,
                extra_finalized,
                staged_sidecars,
            ) {
                return false;
            }
            if self.is_hop_locally_final_with_context(
                voucher,
                hop_pos,
                extra_finalized,
                staged_sidecars,
            ) {
                continue;
            }

            let mut has_local_non_quarantined_owner = false;
            for inst in self.voucher_store.vouchers.values() {
                let Some(inst_hop_pos) = inst.voucher.transactions.iter().position(|tx| {
                    tx.t_id == hop_tx.t_id
                        && conflict_manager::tx_matches_fork_key(
                            tx,
                            inst.voucher.non_redeemable_test_voucher,
                            fork_key,
                        )
                }) else {
                    continue;
                };
                if let VoucherStatus::Quarantined { conflict_tx_id, .. } = &inst.status {
                    let strictly_descendant_quarantine =
                        conflict_tx_id.as_deref().is_some_and(|q_tid| {
                            if let Some(q_pos) = inst
                                .voucher
                                .transactions
                                .iter()
                                .position(|t| t.t_id == q_tid)
                            {
                                q_pos > inst_hop_pos
                            } else {
                                // W8-#11a: A quarantined tip-spend (`k+1`) stamped from verified
                                // own-spend evidence (`fp.t_id`) is strictly downstream of every
                                // in-chain hop `0..=k` (sparing clean split siblings).
                                inst.voucher.transactions.last().is_some_and(|last_tx| {
                                    self.own_fingerprints.history.values().flatten().any(|fp| {
                                        fp.t_id == q_tid
                                            && !conflict_manager::is_init_fingerprint(fp)
                                            && fp.non_redeemable_test_voucher
                                                == inst.voucher.non_redeemable_test_voucher
                                            && crate::services::crypto::get_ds_tag(
                                                &last_tx.t_id,
                                                &fp.sender_ephemeral_pub,
                                            )
                                            .ok()
                                            .as_deref()
                                                == Some(fp.ds_tag.as_str())
                                    })
                                })
                            }
                        });
                    if !strictly_descendant_quarantine {
                        return false;
                    }
                    continue;
                }
                if inst.voucher.voucher_id == voucher.voucher_id
                    && matches!(
                        inst.status,
                        VoucherStatus::Active
                            | VoucherStatus::Expired
                            | VoucherStatus::PendingReconciliation { .. }
                    )
                {
                    has_local_non_quarantined_owner = true;
                }
            }

            // #12: Local non-quarantined earliest winner (e.g. honest 1st recipient holding Tx1
            // after importing a 2-branch proof `[Tx2, Tx3]` that omits Tx1) competes directly
            // against all branches in the proof/pair without requiring `hop_tx.t_id` in the proof.
            if hop_tx.t_id.is_empty() || !has_local_non_quarantined_owner {
                return false;
            }

            // Offline / unfinalized hop: deterministically verify hop_tx is Earliest-Wins against
            // every plausible competing branch recorded in `competing_txs` / `competing_fps`.
            let Some(hop_nanos) = parse_rfc3339_nanos(&hop_tx.t_time) else {
                return false;
            };
            let mut floor_nanos: Option<(u128, bool)> = None;
            if let Some(c_nanos) = parse_rfc3339_nanos(&voucher.creation_date) {
                floor_nanos = strict_max_floor(floor_nanos, c_nanos, false);
            }
            if hop_pos > 0
                && let Some(p_nanos) =
                    parse_rfc3339_nanos(&voucher.transactions[hop_pos - 1].t_time)
            {
                floor_nanos = strict_max_floor(floor_nanos, p_nanos, true);
            }
            let dynamic_baseline_nanos = hop_nanos.min(now_nanos);

            let mut saw_competing_branch = false;
            for tx in competing_txs {
                if tx.t_id == hop_tx.t_id || conflict_manager::is_gossip_placeholder_tx(tx) {
                    continue;
                }
                let Some(cand_nanos) = parse_rfc3339_nanos(&tx.t_time) else {
                    return false;
                };
                saw_competing_branch = true;
                if !conflict_manager::is_plausible_conflict_timestamp(
                    cand_nanos,
                    floor_nanos,
                    dynamic_baseline_nanos,
                    now_nanos,
                ) {
                    continue;
                }
                if cand_nanos < hop_nanos || (cand_nanos == hop_nanos && tx.t_id < hop_tx.t_id) {
                    return false;
                }
            }

            for fp in competing_fps {
                if fp.t_id == hop_tx.t_id
                    || conflict_manager::is_init_fingerprint(fp)
                    || !conflict_manager::verify_fingerprint_signature(fp)
                    || fp.ds_tag != fork_key.ds_tag
                {
                    continue;
                }
                let synthetic = crate::models::voucher::Transaction {
                    t_id: fp.t_id.clone(),
                    prev_hash: hop_tx.prev_hash.clone(),
                    ..Default::default()
                };
                if let Ok(cand_nanos) = conflict_manager::decrypt_transaction_timestamp(
                    &synthetic,
                    fp.encrypted_timestamp,
                ) {
                    saw_competing_branch = true;
                    if !conflict_manager::is_plausible_conflict_timestamp(
                        cand_nanos,
                        floor_nanos,
                        dynamic_baseline_nanos,
                        now_nanos,
                    ) {
                        continue;
                    }
                    if cand_nanos < hop_nanos || (cand_nanos == hop_nanos && fp.t_id < hop_tx.t_id)
                    {
                        return false;
                    }
                }
            }
            if !saw_competing_branch {
                return false;
            }
        }

        true
    }

    /// Defense-in-depth spend & ingress gate blocking vouchers when any hop in `voucher`
    /// is referenced by an unresolved, non-overridden double-spend proof or proven Live pair (#10).
    ///
    /// Per `S01-F12`, `local_override == true` is the sole truth overriding a block;
    /// third-party `ResolutionEndorsement`s are advisory only and never disable this gate.
    pub fn assert_no_upstream_conflict(&self, voucher: &Voucher) -> Result<(), VoucherCoreError> {
        self.assert_no_upstream_conflict_with(voucher, None)
    }

    pub(crate) fn assert_no_upstream_conflict_with(
        &self,
        voucher: &Voucher,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
    ) -> Result<(), VoucherCoreError> {
        self.assert_no_upstream_conflict_with_context(voucher, extra_finalized, None)
    }

    /// Returns the earliest conflicting transaction `t_id` on `voucher` referenced by an
    /// unresolved, non-overridden double-spend proof or proven Live pair (`#8`).
    pub(crate) fn find_earliest_upstream_conflict_tx_id(
        &self,
        voucher: &Voucher,
    ) -> Option<String> {
        self.find_earliest_upstream_conflict_tx_id_with_context(voucher, None, None)
    }

    pub(crate) fn find_earliest_upstream_conflict_tx_id_with_context(
        &self,
        voucher: &Voucher,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> Option<String> {
        let all_proofs = self.all_conflict_proofs();
        let overridden_keys: HashSet<crate::models::conflict::ForkKey> = all_proofs
            .iter()
            .filter(|(overridden, _)| *overridden)
            .flat_map(|(_, proof)| proof.extract_fork_keys())
            .collect();

        let mut earliest: Option<(usize, String)> = None;
        let mut record_hop = |pos: usize, t_id: &str| {
            if earliest
                .as_ref()
                .is_none_or(|(best_pos, _)| pos < *best_pos)
            {
                earliest = Some((pos, t_id.to_string()));
            }
        };

        for (local_override, proof) in all_proofs {
            if local_override {
                continue;
            }
            let Some((pos, tx)) = voucher.transactions.iter().enumerate().find(|(_, tx)| {
                conflict_manager::tx_matches_proof_fork(
                    tx,
                    voucher.non_redeemable_test_voucher,
                    proof,
                )
            }) else {
                continue;
            };
            if !self.is_local_surviving_winner_with_context(
                voucher,
                proof,
                extra_finalized,
                staged_sidecars,
            ) {
                record_hop(pos, &tx.t_id);
            }
        }

        for pair in &self.gossip_cache.proven_live_pairs {
            let [fp_a, fp_b] = pair;
            let pair_fk = crate::models::conflict::ForkKey::from_fingerprint(fp_a);
            if !pair_fk.is_valid_spend_key()
                || pair_fk != crate::models::conflict::ForkKey::from_fingerprint(fp_b)
                || fp_a.t_id == fp_b.t_id
                || overridden_keys.contains(&pair_fk)
                || !conflict_manager::verify_fingerprint_signature(fp_a)
                || !conflict_manager::verify_fingerprint_signature(fp_b)
            {
                continue;
            }
            let Some((pos, tx)) = voucher.transactions.iter().enumerate().find(|(_, tx)| {
                conflict_manager::tx_matches_fork_key(
                    tx,
                    voucher.non_redeemable_test_voucher,
                    &pair_fk,
                )
            }) else {
                continue;
            };
            if !self.is_local_surviving_winner_for_fork_with_context(
                voucher,
                &pair_fk,
                &[],
                pair,
                extra_finalized,
                staged_sidecars,
            ) {
                record_hop(pos, &tx.t_id);
            }
        }

        earliest.map(|(_, tid)| tid)
    }

    pub(crate) fn assert_no_upstream_conflict_with_context(
        &self,
        voucher: &Voucher,
        extra_finalized: Option<&ExtraL2FinalizedMap>,
        staged_sidecars: Option<StagedL2CausalContext<'_>>,
    ) -> Result<(), VoucherCoreError> {
        if self
            .find_earliest_upstream_conflict_tx_id_with_context(
                voucher,
                extra_finalized,
                staged_sidecars,
            )
            .is_some()
        {
            return Err(VoucherCoreError::VoucherInQuarantine);
        }
        Ok(())
    }

    /// Offline resolution helper that captures pre-statuses, runs the
    /// `Earliest Wins` heuristic (respecting Pool-2 finalized instances and equivocation),
    /// collects newly quarantined events, and returns any equivocated `(init_t_id, slot_hex)`
    /// slots whose local L2 finality must be revoked (#19).
    pub(in crate::wallet) fn apply_offline_resolution_and_collect(
        voucher_store: &mut crate::models::profile::VoucherStore,
        fingerprints: &[crate::models::conflict::TransactionFingerprint],
        qc_protected_lids: &HashSet<String>,
        quarantined_events: &mut Vec<(String, String, crate::models::wallet_event::EventBffData)>,
    ) -> Vec<(String, String)> {
        Self::apply_offline_resolution_and_collect_with_mode(
            voucher_store,
            fingerprints,
            qc_protected_lids,
            quarantined_events,
            false,
        )
    }

    pub(in crate::wallet) fn apply_offline_resolution_and_collect_with_mode(
        voucher_store: &mut crate::models::profile::VoucherStore,
        fingerprints: &[crate::models::conflict::TransactionFingerprint],
        qc_protected_lids: &HashSet<String>,
        quarantined_events: &mut Vec<(String, String, crate::models::wallet_event::EventBffData)>,
        skip_unless_equivocated: bool,
    ) -> Vec<(String, String)> {
        let pre_statuses: HashMap<String, VoucherStatus> = voucher_store
            .vouchers
            .iter()
            .filter(|(_, inst)| {
                fingerprints.iter().any(|fp| {
                    inst.voucher.non_redeemable_test_voucher == fp.non_redeemable_test_voucher
                        && inst.voucher.transactions.iter().any(|tx| {
                            tx.sender_ephemeral_pub.as_deref()
                                == Some(fp.sender_ephemeral_pub.as_str())
                                && tx.trap_data.as_ref().is_some_and(|td| {
                                    td.ds_tag == fp.ds_tag
                                        && conflict_manager::spend_commitment_matches(
                                            &td.commitment_c,
                                            &fp.commitment_c,
                                        )
                                })
                        })
                })
            })
            .map(|(lid, inst)| (lid.clone(), inst.status.clone()))
            .collect();

        let equivocated_slots =
            crate::wallet::conflicts::resolve_conflict_offline_with_protected_mode(
                voucher_store,
                fingerprints,
                qc_protected_lids,
                skip_unless_equivocated,
            );

        for (lid, prev_status) in pre_statuses {
            if let Some(inst) = voucher_store.vouchers.get(&lid)
                && !matches!(prev_status, VoucherStatus::Quarantined { .. })
                && matches!(inst.status, VoucherStatus::Quarantined { .. })
            {
                let bff_data = crate::models::wallet_event::EventBffData {
                    display_currency: crate::wallet::format_bff_name(
                        inst.voucher
                            .nominal_value
                            .abbreviation
                            .as_deref()
                            .unwrap_or(&inst.voucher.nominal_value.unit),
                        inst.voucher.non_redeemable_test_voucher,
                    ),
                    amount: inst.voucher.nominal_value.amount.clone(),
                    is_test_voucher: inst.voucher.non_redeemable_test_voucher,
                    counterparty_id: None,
                    counterparty_name: None,
                };
                quarantined_events.push((
                    inst.local_instance_id.clone(),
                    inst.voucher.voucher_id.clone(),
                    bff_data,
                ));
            }
        }
        equivocated_slots
    }
}

#[cfg(test)]
mod review_pass_unit_tests {
    use crate::models::conflict::MAX_PROVEN_PAIR_CACHE;
    use crate::test_utils::{
        self, ACTORS, make_conflicting_fingerprint_pair, sign_fingerprint_in_place,
    };

    #[test]
    fn r2_3_test_conflict_pairs_never_enter_or_evict_live_proven_pair_cache() {
        let mut w = test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);

        let live_pair = make_conflicting_fingerprint_pair(&ACTORS.bob.signing_key, 1, 1, 2);
        let d_live = live_pair[0].ds_tag.clone();
        w.gossip_cache.push_proven_live_pair(live_pair);
        for i in 2..=64u64 {
            let mut test_pair = make_conflicting_fingerprint_pair(&ACTORS.bob.signing_key, i, 1, 2);
            for fp in &mut test_pair {
                fp.non_redeemable_test_voucher = true;
                sign_fingerprint_in_place(fp);
            }
            w.gossip_cache.push_proven_live_pair(test_pair);
        }
        assert_eq!(
            w.gossip_cache.proven_live_pairs.len(),
            1,
            "Test conflict pairs must NEVER enter OfflineGossipCache.proven_live_pairs"
        );
        assert!(
            w.gossip_cache
                .proven_live_pairs
                .iter()
                .all(|p| !p[0].non_redeemable_test_voucher && p[0].ds_tag == d_live),
            "Live proven pair must remain untouched by Test flood"
        );

        // Live pairs obey FIFO cap MAX_PROVEN_PAIR_CACHE
        for i in 2..=(MAX_PROVEN_PAIR_CACHE as u64 + 10) {
            let pair = make_conflicting_fingerprint_pair(&ACTORS.bob.signing_key, 100 + i, 1, 2);
            w.gossip_cache.push_proven_live_pair(pair);
        }
        assert_eq!(
            w.gossip_cache.proven_live_pairs.len(),
            MAX_PROVEN_PAIR_CACHE
        );
    }

    #[test]
    fn w6_05_apply_verified_competing_l2_entry_quarantines_b1_sibling_when_final() {
        let mut w = test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);
        let std_def = &test_utils::REGULAR_TEST_STANDARD.0;
        let std_hash = &test_utils::REGULAR_TEST_STANDARD.1;
        let anchor_sk = ed25519_dalek::SigningKey::from_bytes(&[91; 32]);
        let lp = anchor_sk.verifying_key().to_bytes();
        let entry_s = test_utils::signed_server_entry(
            "https://s.example/sync.php",
            "https://s.example/locks",
            &anchor_sk,
            lp,
        );
        let rq = humoco_proto::encode_quarter(2035, 2).unwrap();
        let manifest = humoco_proto::AnchorManifest {
            creator_root_pub: anchor_sk.verifying_key().to_bytes(),
            threshold: 1,
            servers: vec![entry_s],
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: rq,
        };
        let aid = manifest.anchor_id().unwrap();
        let mut v_data =
            test_utils::create_minuto_voucher_data(crate::models::profile::PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            });
        v_data.layer2_anchor = Some(aid);
        v_data.validity_duration = Some("P1Y".into());
        let mut base = test_utils::create_voucher_for_manipulation(
            v_data,
            std_def,
            std_hash,
            &ACTORS.alice.identity.signing_key,
        );
        base.voucher_standard.uuid = std_def.immutable.identity.uuid.clone();
        w.add_voucher_instance(
            "src-lid".into(),
            base.clone(),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let defs = std::collections::HashMap::from([(
            std_def.immutable.identity.uuid.clone(),
            std_def.clone(),
        )]);
        let res_bundle = w
            .execute_multi_transfer_and_bundle(
                &ACTORS.alice.identity,
                &defs,
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: ACTORS.bob.identity.user_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: "src-lid".into(),
                        amount_to_send: "10.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                None,
            )
            .unwrap();
        let v_sibling = crate::services::bundle_processor::open_and_verify_bundle(
            &ACTORS.bob.identity,
            &res_bundle.bundle_bytes,
        )
        .unwrap()
        .vouchers
        .pop()
        .unwrap();
        let bob_tx = v_sibling.transactions[1].clone();
        let slot1 = humoco_proto::derive_slot(
            &aid,
            &crate::services::crypto::decode_bs58_fixed::<32>(
                &base.transactions[0].t_id,
                "init_t_id",
            )
            .unwrap(),
        );
        let mut entry = crate::services::l2_gateway::build_hop_lock_entry(
            &v_sibling,
            1,
            &w.profile.l2_causal_outputs,
            None,
            0,
        )
        .unwrap();
        entry.encrypted_payload[0] ^= 0xFF;

        w.add_voucher_instance(
            "sib-lid".into(),
            v_sibling.clone(),
            crate::wallet::instance::VoucherStatus::Active,
        );
        w.record_l2_finalized_hop_entries(
            &base.transactions[0].t_id,
            &std::collections::BTreeMap::from([(
                hex::encode(slot1),
                crate::models::profile::FinalizedHopEntry {
                    child_lock: hex::encode(entry.child_lock),
                    entry_hash: hex::encode([0x11; 32]),
                },
            )]),
        )
        .unwrap();

        let ds_str = crate::services::crypto::get_ds_tag(
            &bob_tx.prev_hash,
            bob_tx.sender_ephemeral_pub.as_deref().unwrap(),
        )
        .unwrap();
        let ds_tag = crate::services::crypto::decode_bs58_fixed::<32>(&ds_str, "ds_tag").unwrap();
        w.apply_verified_competing_l2_entry(
            &aid,
            &ds_tag,
            &entry,
            &bob_tx,
            &v_sibling,
            None,
            0,
            "w6-05",
            None,
            &ACTORS.alice.identity,
        );
        assert!(
            matches!(
                w.voucher_store.vouchers.get("sib-lid").unwrap().status,
                crate::wallet::instance::VoucherStatus::Quarantined { .. }
            ),
            "#5: B1 sibling entry_hash mismatch must still quarantine when hop is locally final"
        );
    }
}
