use crate::error::VoucherCoreError;
use crate::models::profile::UserIdentity;
use crate::models::voucher::Voucher;
use crate::services::conflict_manager::{self, parse_rfc3339_nanos, strict_max_floor};
use crate::wallet::Wallet;
use crate::wallet::conflicts::resolve_conflict_offline_with_protected;
use crate::wallet::instance::VoucherStatus;
use std::collections::{HashMap, HashSet};

pub(in crate::wallet) fn quarantine_pair_key(
    p0: &crate::models::conflict::TransactionFingerprint,
    p1: &crate::models::conflict::TransactionFingerprint,
) -> String {
    let key_a = (
        p0.ds_tag.as_str(),
        p0.sender_ephemeral_pub.as_str(),
        p0.t_id.as_str(),
    );
    let key_b = (
        p1.ds_tag.as_str(),
        p1.sender_ephemeral_pub.as_str(),
        p1.t_id.as_str(),
    );
    let (first, second) = if key_a <= key_b {
        (key_a, key_b)
    } else {
        (key_b, key_a)
    };
    let len0 = (first.0.len() as u64).to_le_bytes();
    let len1 = (first.1.len() as u64).to_le_bytes();
    let len2 = (first.2.len() as u64).to_le_bytes();
    let len3 = (second.0.len() as u64).to_le_bytes();
    let len4 = (second.1.len() as u64).to_le_bytes();
    let len5 = (second.2.len() as u64).to_le_bytes();
    crate::services::crypto::get_hash_from_slices(&[
        b"HMC_QPAIR_V1",
        &len0,
        first.0.as_bytes(),
        &len1,
        first.1.as_bytes(),
        &len2,
        first.2.as_bytes(),
        &len3,
        second.0.as_bytes(),
        &len4,
        second.1.as_bytes(),
        &len5,
        second.2.as_bytes(),
    ])
}

pub(crate) type ExtraL2QcsMap =
    std::collections::BTreeMap<String, ([u8; 32], Vec<humoco_proto::QuorumCertificate>)>;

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
        let mut is_relayed_witness = false;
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
                Some((resolution_fps[0].clone(), resolution_fps[1].clone()))
            } else {
                None
            };
            let qc_protected_lids = self.qc_protected_lids_for_fps(&resolution_fps);
            Self::apply_offline_resolution_and_collect(
                &mut self.voucher_store,
                &resolution_fps,
                &qc_protected_lids,
                quarantined_events,
            );

            let own_user_id = self.profile.user_id.trim();
            let is_own_id = |candidate: &str| candidate.trim() == own_user_id;
            let is_own_spend = is_own_id(&proof.offender_id)
                || proof
                    .conflicting_transactions
                    .iter()
                    .any(|tx| tx.sender_id.as_deref().is_some_and(is_own_id));

            if !is_own_spend {
                // --- Role determination (victim vs. witness) ---
                // Any locally quarantined branch means this wallet suffered a double-spend hit (Victim),
                // even if the Earliest-Wins branch also remains Active locally.
                let has_quarantined = self.voucher_store.vouchers.values().any(|instance| {
                    matches!(instance.status, VoucherStatus::Quarantined { .. })
                        && proof.conflicting_transactions.iter().any(|tx| {
                            instance.voucher.transactions.iter().any(|l| {
                                l.t_id == tx.t_id
                                    && conflict_manager::tx_matches_proof_fork(l, &proof)
                            })
                        })
                });

                let (conflict_role, origin) = if has_quarantined {
                    (
                        crate::models::conflict::ConflictRole::Victim,
                        crate::models::conflict::ProofOrigin::Local,
                    )
                } else if let Some(sender) = relayed_via_sender {
                    is_relayed_witness = true;
                    (
                        crate::models::conflict::ConflictRole::Witness,
                        crate::models::conflict::ProofOrigin::GossipWitness {
                            via_sender: Some(sender.to_string()),
                        },
                    )
                } else {
                    (
                        crate::models::conflict::ConflictRole::Witness,
                        crate::models::conflict::ProofOrigin::Local,
                    )
                };

                // IMPORTANT: Persistently store the created proof in the wrapper while preserving
                // any existing local_override/local_note/resolutions and enforcing MAX_PROOFS.
                let entry = crate::models::conflict::ProofStoreEntry {
                    proof: proof.clone(),
                    local_override: false,
                    local_note: None,
                    conflict_role,
                    origin,
                };

                self.insert_or_merge_local_proof(entry, local_identity);
            }
            pair
        } else {
            let pair = if fingerprints.len() >= 2 {
                Some((fingerprints[0].clone(), fingerprints[1].clone()))
            } else {
                None
            };
            if relayed_via_sender.is_some() {
                is_relayed_witness = true;
            }
            // Fallback: If no strict cryptographic proof can be created
            // (e.g. because data is missing), local cleanup MUST still be performed.
            let qc_protected_lids = self.qc_protected_lids_for_fps(fingerprints);
            Self::apply_offline_resolution_and_collect(
                &mut self.voucher_store,
                fingerprints,
                &qc_protected_lids,
                quarantined_events,
            );
            pair
        };

        // Route local/victim/cross-bundle conflicts via 3x direct queue, while pre-colliding
        // foreign relayed witness conflicts remain subcritical in the 0.7x relay pool (#3a).
        if let Some((p0, p1)) = gossip_pair {
            if is_relayed_witness {
                self.enqueue_quarantine_relay_pair(p0, p1);
            } else {
                self.enqueue_quarantine_direct_pair(p0, p1);
            }
        }
    }

    /// Enqueues a relayed conflict pair into `quarantine_relay_pool` (0.7x lottery) without duplicates (#3a).
    pub(crate) fn enqueue_quarantine_relay_pair(
        &mut self,
        mut p0: crate::models::conflict::TransactionFingerprint,
        mut p1: crate::models::conflict::TransactionFingerprint,
    ) {
        conflict_manager::assign_local_retention_to_wire_entry(&mut p0);
        conflict_manager::assign_local_retention_to_wire_entry(&mut p1);
        let pair_key = quarantine_pair_key(&p0, &p1);
        let already_in_relay = self
            .active_gossip
            .quarantine_relay_pool
            .iter()
            .any(|e| quarantine_pair_key(&e[0], &e[1]) == pair_key);
        let already_in_direct = self
            .active_gossip
            .quarantine_direct_queue
            .iter()
            .any(|q| quarantine_pair_key(&q.pair[0], &q.pair[1]) == pair_key);
        if !already_in_relay && !already_in_direct {
            const MAX_QUARANTINE_RELAY_POOL: usize = 500;
            while self.active_gossip.quarantine_relay_pool.len() >= MAX_QUARANTINE_RELAY_POOL {
                self.active_gossip.quarantine_relay_pool.pop_front();
            }
            self.active_gossip.quarantine_relay_pool.push_back([p0, p1]);
        }
    }

    /// Enqueues a verified conflict pair into `quarantine_direct_queue` without duplicates.
    pub(crate) fn enqueue_quarantine_direct_pair(
        &mut self,
        p0: crate::models::conflict::TransactionFingerprint,
        p1: crate::models::conflict::TransactionFingerprint,
    ) {
        let pair_key = quarantine_pair_key(&p0, &p1);
        let already_dispatched = self
            .active_gossip
            .dispatched_quarantine_pairs
            .iter()
            .any(|k| k == &pair_key);
        let already_enqueued = self.active_gossip.quarantine_direct_queue.iter().any(|q| {
            (conflict_manager::same_spend_evidence(&q.pair[0], &p0)
                && conflict_manager::same_spend_evidence(&q.pair[1], &p1))
                || (conflict_manager::same_spend_evidence(&q.pair[0], &p1)
                    && conflict_manager::same_spend_evidence(&q.pair[1], &p0))
        });
        if !already_dispatched && !already_enqueued {
            const MAX_QUARANTINE_DIRECT_QUEUE: usize = 500;
            const MAX_DISPATCHED_QUARANTINE_PAIRS: usize = 1000;
            if self.active_gossip.quarantine_direct_queue.len() >= MAX_QUARANTINE_DIRECT_QUEUE {
                self.active_gossip.quarantine_direct_queue.remove(0);
            }
            self.active_gossip.quarantine_direct_queue.push(
                crate::models::conflict::QuarantineEntry {
                    pair: [p0, p1],
                    sent_to: Vec::new(),
                },
            );
            while self.active_gossip.dispatched_quarantine_pairs.len()
                >= MAX_DISPATCHED_QUARANTINE_PAIRS
            {
                self.active_gossip.dispatched_quarantine_pairs.pop_front();
            }
            self.active_gossip
                .dispatched_quarantine_pairs
                .push_back(pair_key);
        }
    }

    /// Canonical L2 upstream double-spend handler: records the competing fingerprint, quarantines
    /// any matching local voucher instances deterministically (bypassing timestamp heuristics because
    /// the Sync Lock committee already proved an upstream competing spend), stores the
    /// `ProofOfDoubleSpend` with `ConflictRole::Victim`, and enqueues gossip propagation.
    pub(crate) fn apply_l2_upstream_conflict_and_quarantine(
        &mut self,
        local_fp: crate::models::conflict::TransactionFingerprint,
        competing_fp: crate::models::conflict::TransactionFingerprint,
        hop_tx: &crate::models::voucher::Transaction,
        voucher: &Voucher,
        identity: &UserIdentity,
    ) {
        let ds_tag_str = competing_fp.ds_tag.clone();
        let _ = self.admit_foreign_fingerprint(competing_fp.clone());

        // Deterministically quarantine all local non-QC-confirmed losing voucher instances that
        // share the conflicting hop's `(sender_ephemeral_pub, ds_tag)`, excluding `competing_fp.t_id`.
        let affected_local_ids: Vec<String> = self
            .voucher_store
            .vouchers
            .iter()
            .filter(|(_, inst)| {
                !matches!(inst.status, VoucherStatus::Quarantined { .. })
                    && inst
                        .voucher
                        .transactions
                        .iter()
                        .enumerate()
                        .any(|(pos, tx)| {
                            if tx.t_id == competing_fp.t_id
                                || self.is_hop_l2_qc_confirmed(&inst.voucher, pos)
                            {
                                return false;
                            }
                            if hop_tx.t_type == "init" {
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
                            }
                        })
            })
            .map(|(lid, _)| lid.clone())
            .collect();
        for lid in affected_local_ids {
            self.update_voucher_status(
                &lid,
                VoucherStatus::Quarantined {
                    reason: format!(
                        "Upstream double-spend detected via Sync Lock entry at transaction {}",
                        hop_tx.t_id
                    ),
                },
            );
        }

        // Genesis (`init`) locks carry `"none"` placeholders and cannot form spend SST trap proofs.
        if hop_tx.t_type == "init" || conflict_manager::is_init_fingerprint(&local_fp) {
            return;
        }

        // Autonomously extract permanent did:key offender from the two colliding SST V5 proofs.
        let mut offender_id = format!("ephemeral:{}", local_fp.sender_ephemeral_pub);
        if let Ok(pt) =
            crate::services::trap_manager::extract_sst_v5_identity(&local_fp, &competing_fp)
            && let Ok(pk) = ed25519_dalek::VerifyingKey::from_bytes(&pt.compress().to_bytes())
            && let Ok(did) = crate::services::crypto::create_user_id(&pk)
        {
            offender_id = did;
        }

        let fps = vec![local_fp.clone(), competing_fp.clone()];

        // P1-OP-01 (#3a): Own-slot / self-clone collisions must quarantine affected local vouchers,
        // retain competing fingerprint evidence, and propagate gossip, WITHOUT writing a
        // self-accusing ProofStoreEntry. Rely on cryptographic SST extraction + explicit sender_id
        // rather than `own_fingerprints.history` (which also contains received stealth spends).
        let own_user_id = identity.user_id.trim();
        let is_own_id = |candidate: &str| candidate.trim() == own_user_id;
        let is_own_spend =
            is_own_id(&offender_id) || hop_tx.sender_id.as_deref().is_some_and(is_own_id);

        if !is_own_spend {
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
            if let Ok(mut proof) = conflict_manager::create_proof_of_double_spend(
                offender_id,
                hop_tx.prev_hash.clone(),
                ds_tag_str.clone(),
                vec![hop_tx.clone(), competing_tx],
                voucher.valid_until.clone(),
                identity,
                voucher.non_redeemable_test_voucher,
            ) {
                proof.fingerprints = fps;
                proof.affected_voucher_name = Some(voucher.voucher_standard.name.clone());
                proof.voucher_standard_uuid = Some(voucher.voucher_standard.uuid.clone());
                if conflict_manager::resign_proof_of_double_spend(&mut proof, identity).is_ok() {
                    self.insert_or_merge_local_proof(
                        crate::models::conflict::ProofStoreEntry {
                            proof,
                            conflict_role: crate::models::conflict::ConflictRole::Victim,
                            local_override: false,
                            local_note: None,
                            origin: crate::models::conflict::ProofOrigin::Local,
                        },
                        Some(identity),
                    );
                }
            }
        }

        self.enqueue_quarantine_direct_pair(local_fp, competing_fp);
    }

    /// Verifies a Sync Lock `LockEntry` against every anchored voucher hop in `bundle` and
    /// applies the canonical upstream conflict + deterministic quarantine path on match.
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
                .map(|m| m.authority.creator_mig_pub)
                .or_else(|| {
                    self.profile
                        .l2_anchor_manifests
                        .get(&anchor_hex)
                        .filter(|m| m.verify_anchor_id(&anchor_id).is_ok())
                        .map(|m| m.authority.creator_mig_pub)
                });
            for hop_tx in &voucher.transactions {
                let Ok(ds_tag) = crate::services::l2_gateway::derive_challenge_tag_bytes(hop_tx)
                else {
                    continue;
                };
                if humoco_proto::derive_slot(&anchor_id, &ds_tag) != conflicting_entry.slot {
                    continue;
                }
                let Ok(local_t_id) =
                    crate::services::crypto::decode_bs58_fixed::<32>(&hop_tx.t_id, "hop.t_id")
                else {
                    continue;
                };
                if conflicting_entry.child_lock == local_t_id {
                    continue;
                }
                let Ok(competing_fp) =
                    crate::services::l2_gateway::verify_competing_entry_and_build_fingerprint(
                        &anchor_id,
                        &ds_tag,
                        conflicting_entry,
                        voucher,
                        creator_mig_pub.as_ref(),
                        pow_base_bits,
                    )
                else {
                    continue;
                };

                let local_fp =
                    conflict_manager::create_fingerprint_for_transaction(hop_tx, voucher)?;
                self.apply_l2_upstream_conflict_and_quarantine(
                    local_fp,
                    competing_fp,
                    hop_tx,
                    voucher,
                    identity,
                );
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Returns `true` when `hop_pos` is already covered by a stored Sync-Lock QuorumCertificate
    /// frontier for this L2-anchored voucher.
    pub(crate) fn is_hop_l2_qc_confirmed(&self, voucher: &Voucher, hop_pos: usize) -> bool {
        self.is_hop_l2_qc_confirmed_with(voucher, hop_pos, None, None)
    }

    pub(crate) fn is_hop_l2_qc_confirmed_with(
        &self,
        voucher: &Voucher,
        hop_pos: usize,
        extra_manifests: Option<
            &std::collections::BTreeMap<String, crate::models::layer2_api::AnchorManifest>,
        >,
        extra_qcs: Option<&ExtraL2QcsMap>,
    ) -> bool {
        let Some(anchor_id) = voucher.layer2_anchor else {
            return false;
        };
        let anchor_hex = hex::encode(anchor_id);
        let manifest_opt = extra_manifests
            .and_then(|m| m.get(&anchor_hex))
            .or_else(|| self.profile.l2_anchor_manifests.get(&anchor_hex));
        let Some(manifest) = manifest_opt else {
            return false;
        };
        let Some(root) = voucher.transactions.first() else {
            return false;
        };
        let mut combined_qcs: Vec<humoco_proto::QuorumCertificate> = self
            .profile
            .l2_quorum_certificates
            .get(&root.t_id)
            .cloned()
            .unwrap_or_default();
        if let Some((_, staged)) = extra_qcs.and_then(|m| m.get(&root.t_id)) {
            combined_qcs.extend(staged.iter().cloned());
        }
        crate::services::l2_gateway::first_unconfirmed_hop_index(voucher, manifest, &combined_qcs)
            .is_ok_and(|first_unconfirmed| hop_pos < first_unconfirmed)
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
                    inst.voucher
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
                                && self.is_hop_l2_qc_confirmed(&inst.voucher, pos)
                        })
                });
                protected.then(|| lid.clone())
            })
            .collect()
    }

    /// Returns `true` when `voucher` represents the wallet's own non-quarantined (`Active` or
    /// `Expired`) winning branch of `proof` — either confirmed by a local L2 QC (`layer2_anchor`
    /// set) or verified as the deterministic offline Earliest-Wins winner (`layer2_anchor == None`).
    fn is_local_surviving_winner_with(
        &self,
        voucher: &Voucher,
        proof: &crate::models::conflict::ProofOfDoubleSpend,
        extra_manifests: Option<
            &std::collections::BTreeMap<String, crate::models::layer2_api::AnchorManifest>,
        >,
        extra_qcs: Option<&ExtraL2QcsMap>,
    ) -> bool {
        let matching_hops: Vec<(usize, &crate::models::voucher::Transaction)> = voucher
            .transactions
            .iter()
            .enumerate()
            .filter(|(_, tx)| conflict_manager::tx_matches_proof_fork(tx, proof))
            .collect();
        if matching_hops.is_empty() {
            return false;
        }

        let now_nanos = chrono::Utc::now()
            .timestamp_nanos_opt()
            .and_then(|n| u128::try_from(n).ok())
            .unwrap_or_default();

        for (hop_pos, hop_tx) in matching_hops {
            let known_branch = (!hop_tx.t_id.is_empty())
                && (proof
                    .conflicting_transactions
                    .iter()
                    .any(|tx| tx.t_id == hop_tx.t_id)
                    || proof.fingerprints.iter().any(|fp| fp.t_id == hop_tx.t_id));
            if !known_branch {
                return false;
            }

            let mut has_local_non_quarantined_owner = false;
            for inst in self.voucher_store.vouchers.values() {
                let carries_branch = inst.voucher.transactions.iter().any(|tx| {
                    tx.t_id == hop_tx.t_id && conflict_manager::tx_matches_proof_fork(tx, proof)
                });
                if !carries_branch {
                    continue;
                }
                if matches!(inst.status, VoucherStatus::Quarantined { .. }) {
                    return false;
                }
                if inst.voucher.voucher_id == voucher.voucher_id
                    && matches!(inst.status, VoucherStatus::Active | VoucherStatus::Expired)
                {
                    has_local_non_quarantined_owner = true;
                }
            }

            if voucher.layer2_anchor.is_some() {
                // #14c: For L2-anchored vouchers, an active QuorumCertificate on `hop_pos`
                // settles finality even on first-time incoming bundles (and when unrelated loser
                // gossip/proofs exist), unless that exact branch was quarantined locally.
                if !self.is_hop_l2_qc_confirmed_with(voucher, hop_pos, extra_manifests, extra_qcs) {
                    return false;
                }
                continue;
            }
            if !has_local_non_quarantined_owner {
                return false;
            }

            // Offline N=0 voucher: deterministically verify hop_tx is Earliest-Wins against
            // every plausible competing branch recorded in `proof`.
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
            for tx in &proof.conflicting_transactions {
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

            for fp in &proof.fingerprints {
                if fp.t_id == hop_tx.t_id
                    || conflict_manager::is_init_fingerprint(fp)
                    || !conflict_manager::verify_fingerprint_signature(fp)
                    || fp.ds_tag != proof.ds_tag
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
    /// is referenced by an unresolved, non-overridden double-spend proof (regardless of `ConflictRole`).
    ///
    /// Per `S01-F12`, `local_override == true` is the sole truth overriding a block;
    /// third-party `ResolutionEndorsement`s are advisory only and never disable this gate.
    pub fn assert_no_upstream_conflict(&self, voucher: &Voucher) -> Result<(), VoucherCoreError> {
        self.assert_no_upstream_conflict_with(voucher, None, None)
    }

    pub(crate) fn assert_no_upstream_conflict_with(
        &self,
        voucher: &Voucher,
        extra_manifests: Option<
            &std::collections::BTreeMap<String, crate::models::layer2_api::AnchorManifest>,
        >,
        extra_qcs: Option<&ExtraL2QcsMap>,
    ) -> Result<(), VoucherCoreError> {
        let has_blocking_proof = self.proof_store.proofs.values().any(|entry| {
            let matches_voucher = !entry.local_override
                && voucher
                    .transactions
                    .iter()
                    .any(|tx| conflict_manager::tx_matches_proof_fork(tx, &entry.proof));
            matches_voucher
                && !self.is_local_surviving_winner_with(
                    voucher,
                    &entry.proof,
                    extra_manifests,
                    extra_qcs,
                )
        });
        if has_blocking_proof {
            return Err(VoucherCoreError::VoucherInQuarantine);
        }
        Ok(())
    }

    /// Offline resolution helper that captures pre-statuses, runs the
    /// `Earliest Wins` heuristic (respecting L2 QC-protected instances), and collects
    /// newly quarantined events.
    pub(in crate::wallet) fn apply_offline_resolution_and_collect(
        voucher_store: &mut crate::models::profile::VoucherStore,
        fingerprints: &[crate::models::conflict::TransactionFingerprint],
        qc_protected_lids: &HashSet<String>,
        quarantined_events: &mut Vec<(String, String, crate::models::wallet_event::EventBffData)>,
    ) {
        let pre_statuses: HashMap<String, VoucherStatus> = voucher_store
            .vouchers
            .iter()
            .filter(|(lid, inst)| {
                !qc_protected_lids.contains(*lid)
                    && fingerprints.iter().any(|fp| {
                        inst.voucher.transactions.iter().any(|tx| {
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

        resolve_conflict_offline_with_protected(voucher_store, fingerprints, qc_protected_lids);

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
    }
}
