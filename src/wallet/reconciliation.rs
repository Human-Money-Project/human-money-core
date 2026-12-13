//! # src/wallet/reconciliation.rs
//!
//! Two-Tier Ingress Safety and Voucher Reconciliation logic for Sync Locks (`CORE-020`).
//!
//! - **Tier 1 (Local Rollback Guard via `WalletSeal`):** Prevents local/stale restore rollback.
//! - **Tier 2 (Static 701-byte Sync Lock Reads):** Queries `<read_url>/<YYYY-QN>/<bucket>/<file_S>.lock`
//!   for the voucher's next outgoing spend slot (`derive_slot(anchor_id, outgoing_ds_tag)`) or
//!   historical hop slots.
//!   - `ConfirmedEmpty` (quorum-covering HTTP 404 responses): No successor lock exists; safe to use.
//!   - `Entry(entry)` (HTTP 200, 701 bytes): Verifies `LockEntry` proof & AEAD payload against
//!     `(anchor_id, expected_outgoing_ds_tag, expected_holder_pub)` before transitioning to
//!     [`VoucherStatus::Archived`].

use crate::error::VoucherCoreError;
use crate::models::layer2_api::{AnchorManifest, ObservedSlotState, VoucherReconciliationResult};
use crate::models::profile::UserIdentity;
use crate::services::l2_gateway;
use crate::wallet::Wallet;
use crate::wallet::instance::VoucherStatus;
use humoco_proto::{
    crypto::{derive_bucket, derive_slot, derive_slot_file_id},
    retention::format_quarter,
};

/// Static Sync Lock read target computed offline for one voucher slot across its committee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VoucherLockReadTarget {
    pub anchor_id: [u8; 32],
    pub ds_tag: [u8; 32],
    pub slot: [u8; 32],
    pub threshold: u16,
    /// Per-server static read paths relative to `read_url`: `<YYYY-QN>/<bucket_hex>/<file_S_hex>.lock`.
    pub server_paths: Vec<(humoco_proto::ServerEntry, String)>,
}

impl Wallet {
    fn find_voucher_instance_deterministic(
        &self,
        voucher_id_or_local_id: &str,
    ) -> Result<(&str, &crate::wallet::instance::VoucherInstance), VoucherCoreError> {
        if let Some((k, v)) = self
            .voucher_store
            .vouchers
            .get_key_value(voucher_id_or_local_id)
        {
            return Ok((k.as_str(), v));
        }
        let status_prio = |s: &VoucherStatus| -> u8 {
            match s {
                VoucherStatus::Active => 0,
                VoucherStatus::PendingReconciliation { .. } => 1,
                VoucherStatus::Incomplete { .. } => 2,
                VoucherStatus::Endorsed { .. } => 3,
                _ => 4,
            }
        };
        self.voucher_store
            .vouchers
            .iter()
            .filter(|(_, v)| {
                v.local_instance_id == voucher_id_or_local_id
                    || v.voucher.voucher_id == voucher_id_or_local_id
            })
            .min_by(|(ka, va), (kb, vb)| {
                status_prio(&va.status)
                    .cmp(&status_prio(&vb.status))
                    .then_with(|| ka.as_str().cmp(kb.as_str()))
            })
            .map(|(k, v)| (k.as_str(), v))
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(voucher_id_or_local_id.to_string()))
    }

    fn build_read_target_for_ds_tag(
        manifest_ref: &AnchorManifest,
        anchor_id: [u8; 32],
        ds_tag: [u8; 32],
    ) -> Result<VoucherLockReadTarget, VoucherCoreError> {
        let slot = derive_slot(&anchor_id, &ds_tag);
        let quarter_dir = format_quarter(manifest_ref.retain_until_quarter).map_err(|e| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(e.into()))
        })?;

        let server_paths = manifest_ref
            .servers
            .iter()
            .map(|srv| {
                let bucket = derive_bucket(&anchor_id, &srv.lock_pub);
                let file_id = derive_slot_file_id(&slot, &srv.lock_pub);
                let rel_path = format!(
                    "{quarter_dir}/{}/{}.lock",
                    hex::encode(bucket),
                    hex::encode(file_id)
                );
                (srv.clone(), rel_path)
            })
            .collect();

        Ok(VoucherLockReadTarget {
            anchor_id,
            ds_tag,
            slot,
            threshold: u16::from(manifest_ref.threshold),
            server_paths,
        })
    }

    /// Computes deterministic static `<YYYY-QN>/<bucket>/<file_S>.lock` targets for the voucher's
    /// next outgoing spend slot across every server in `manifest`.
    pub fn build_voucher_read_targets(
        &self,
        identity: &UserIdentity,
        voucher_id_or_local_id: &str,
        manifest: Option<&AnchorManifest>,
    ) -> Result<VoucherLockReadTarget, VoucherCoreError> {
        let (_, instance) = self.find_voucher_instance_deterministic(voucher_id_or_local_id)?;
        self.build_voucher_read_targets_for_voucher(identity, &instance.voucher, manifest)
    }

    /// Derives the outgoing Sync Lock slot `k+1` read target for a standalone `Voucher`.
    pub fn build_voucher_read_targets_for_voucher(
        &self,
        identity: &UserIdentity,
        voucher: &crate::models::voucher::Voucher,
        manifest: Option<&AnchorManifest>,
    ) -> Result<VoucherLockReadTarget, VoucherCoreError> {
        let anchor_id = voucher.layer2_anchor.ok_or_else(|| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "offline voucher (N=0) has no Sync Lock committee".into(),
            ))
        })?;
        let manifest_ref = self
            .resolve_and_verify_voucher_manifest(voucher, manifest, false)?
            .ok_or_else(|| {
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    "AnchorManifest missing for voucher".into(),
                ))
            })?;

        let last_tx = voucher.transactions.last().ok_or(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ))?;
        let prev_hash = last_tx.t_id.clone();
        let holder_ephem = self.rederive_secret_seed(voucher, identity)?;
        let holder_pub_bs58 = bs58::encode(holder_ephem.verifying_key().to_bytes()).into_string();
        let ds_tag_str = crate::services::crypto::get_ds_tag(&prev_hash, &holder_pub_bs58)?;
        let ds_tag = crate::services::crypto::decode_bs58_fixed::<32>(&ds_tag_str, "ds_tag")?;
        Self::build_read_target_for_ds_tag(&manifest_ref, anchor_id, ds_tag)
    }

    /// If `voucher_id_or_local_id` is a `PendingReconciliation` L2-anchored voucher whose own
    /// trailing split-change hop (`len - 1`) is not yet finalized in `l2_finalized_hops`,
    /// returns `Some(len - 1)` so reconciliation verifies that hop across `N/N` servers first (#7).
    pub fn unfinalized_own_split_change_hop_index(
        &self,
        identity: &UserIdentity,
        voucher_id_or_local_id: &str,
    ) -> Option<usize> {
        let (_, instance) = self
            .find_voucher_instance_deterministic(voucher_id_or_local_id)
            .ok()?;
        if !matches!(instance.status, VoucherStatus::PendingReconciliation { .. })
            || instance.voucher.layer2_anchor.is_none()
        {
            return None;
        }
        let len = instance.voucher.transactions.len();
        if len < 2 {
            return None;
        }
        let last_tx = instance.voucher.transactions.last()?;
        if last_tx.t_type != "split" || last_tx.sender_remaining_amount.is_none() {
            return None;
        }
        let change_hash = last_tx.change_ephemeral_pub_hash.as_deref()?;
        let ephem = self
            .rederive_secret_seed(&instance.voucher, identity)
            .ok()?;
        let ephem_hash = crate::services::crypto::get_hash(ephem.verifying_key().to_bytes());
        if ephem_hash != change_hash || self.is_hop_locally_final(&instance.voucher, len - 1) {
            return None;
        }
        Some(len - 1)
    }

    pub(crate) fn verify_confirmed_empty_slot(
        &self,
        voucher: &crate::models::voucher::Voucher,
        coverage: (usize, usize, u16),
        anchor_manifest: Option<&AnchorManifest>,
        allow_historical_committee: bool,
        require_full_committee: bool,
    ) -> Result<(), String> {
        if self.is_clock_drift_detected() {
            return Err(
                "System clock drift detected; ConfirmedEmpty 404 cannot be verified against L2 retention deadline"
                    .to_string(),
            );
        }
        self.verify_confirmed_empty_slot_at(
            voucher,
            coverage,
            anchor_manifest,
            allow_historical_committee,
            require_full_committee,
            self.monotonic_guard_now_ms(),
        )
    }

    pub(crate) fn verify_confirmed_empty_slot_at(
        &self,
        voucher: &crate::models::voucher::Voucher,
        coverage: (usize, usize, u16),
        anchor_manifest: Option<&AnchorManifest>,
        allow_historical_committee: bool,
        require_full_committee: bool,
        now_ms: u64,
    ) -> Result<(), String> {
        let (responded_404, total_servers, threshold) = coverage;
        if require_full_committee {
            ObservedSlotState::verify_full_committee_404_coverage(
                responded_404,
                total_servers,
                threshold,
            )?;
        } else {
            ObservedSlotState::verify_quorum_404_coverage(responded_404, total_servers, threshold)?;
        }

        if voucher.layer2_anchor.is_none() {
            return Err("offline N=0 voucher cannot verify L2 empty slot".to_string());
        }
        let manifest = self
            .resolve_and_verify_voucher_manifest(voucher, anchor_manifest, false)
            .map_err(|err| err.to_string())?
            .ok_or_else(|| {
                "missing AnchorManifest for anchored voucher ConfirmedEmpty verification"
                    .to_string()
            })?;

        // #2c / #11: Fail closed once bucket retention (retain_until_quarter + 30d) has elapsed or is
        // unparseable: servers GC buckets after this cutoff and return 404 even on spent slots.
        let last_tx_ms = voucher
            .transactions
            .last()
            .and_then(|tx| crate::services::utils::parse_timestamp_ms(&tx.t_time).ok())
            .unwrap_or(0);
        let effective_now_ms = now_ms.max(manifest.issued_at_ms).max(last_tx_ms);
        let purge_after_secs = humoco_proto::bucket_purge_after_secs(manifest.retain_until_quarter)
            .map_err(|err| format!("invalid manifest retain_until_quarter: {err}"))?;
        let purge_after_ms = purge_after_secs.saturating_mul(1000);
        if effective_now_ms >= purge_after_ms {
            return Err(format!(
                "L2 retention deadline exceeded (effective_now_ms={effective_now_ms} >= purge_after_ms={purge_after_ms}); ConfirmedEmpty 404 is inconclusive"
            ));
        }

        let _ = allow_historical_committee;
        if total_servers != manifest.servers.len() || threshold != u16::from(manifest.threshold) {
            return Err(format!(
                "ConfirmedEmpty geometry ({total_servers}, threshold {threshold}) does not match AnchorManifest ({}, threshold {})",
                manifest.servers.len(),
                manifest.threshold
            ));
        }

        Ok(())
    }

    /// Reconciles an individual voucher's status against an observed Sync Lock slot state
    /// read from the voucher's next outgoing spend slot.
    pub fn reconcile_voucher_state(
        &mut self,
        identity: &UserIdentity,
        voucher_id_or_local_id: &str,
        observed_slot: ObservedSlotState<'_>,
        anchor_manifest: Option<&AnchorManifest>,
        pow_base_bits: u32,
    ) -> Result<VoucherReconciliationResult, VoucherCoreError> {
        let (local_id, instance) = {
            let (k, v) = self.find_voucher_instance_deterministic(voucher_id_or_local_id)?;
            (k.to_string(), v.clone())
        };

        match observed_slot {
            ObservedSlotState::ConfirmedEmpty {
                responded_404,
                total_servers,
                threshold,
            } => {
                if let Some((_, fp)) =
                    self.find_verified_own_spend_fingerprint(&instance.voucher, identity)?
                {
                    let successor_t_id = fp.t_id.clone();
                    self.record_promoted_own_spend(fp, Some(&instance.voucher.valid_until));
                    if !matches!(instance.status, VoucherStatus::Quarantined { .. }) {
                        self.update_voucher_status(&local_id, VoucherStatus::Archived);
                    }
                    return Ok(VoucherReconciliationResult::AlreadySpent { successor_t_id });
                }
                if matches!(instance.status, VoucherStatus::Quarantined { .. }) {
                    let require_full_committee = true;
                    return match self.verify_confirmed_empty_slot(
                        &instance.voucher,
                        (responded_404, total_servers, threshold),
                        anchor_manifest,
                        false,
                        require_full_committee,
                    ) {
                        Ok(())
                            if self.can_heal_offline_quarantined_voucher(identity, &instance) =>
                        {
                            let next_status = if instance.voucher.is_expired(None) {
                                VoucherStatus::Expired
                            } else {
                                VoucherStatus::Active
                            };
                            self.update_voucher_status(&local_id, next_status);
                            Ok(VoucherReconciliationResult::UnspentSafe)
                        }
                        Ok(()) => Ok(VoucherReconciliationResult::Inconclusive {
                            reason: "Quarantined voucher does not satisfy all authoritative L2 healing invariants"
                                .to_string(),
                        }),
                        Err(reason) => Ok(VoucherReconciliationResult::Inconclusive { reason }),
                    };
                }
                let pending_restore = match &instance.status {
                    VoucherStatus::PendingReconciliation { restore_status, .. } => {
                        Some(restore_status.clone())
                    }
                    _ => None,
                };
                if self
                    .unfinalized_own_split_change_hop_index(identity, &local_id)
                    .is_some()
                {
                    return Ok(VoucherReconciliationResult::Inconclusive {
                        reason: "Unfinalized own split-change hop must be verified on L2 before unlocking restored change voucher".to_string(),
                    });
                }
                let require_full_committee = pending_restore.is_some();
                match self.verify_confirmed_empty_slot(
                    &instance.voucher,
                    (responded_404, total_servers, threshold),
                    anchor_manifest,
                    false,
                    require_full_committee,
                ) {
                    Ok(()) => {
                        if let Some(restore_status) = pending_restore {
                            if let Some(reason) = self.quarantine_on_upstream_conflict(
                                &local_id,
                                "Upstream double-spend conflict blocks unlocking restored voucher",
                                identity,
                            ) {
                                return Ok(VoucherReconciliationResult::Inconclusive { reason });
                            }
                            let next_status = restore_status.resolve_for_voucher(&instance.voucher);
                            self.update_voucher_status(&local_id, next_status);
                        }
                        Ok(VoucherReconciliationResult::UnspentSafe)
                    }
                    Err(reason) => Ok(VoucherReconciliationResult::Inconclusive { reason }),
                }
            }
            ObservedSlotState::Entry(entry) | ObservedSlotState::ConfirmedEntry { entry, .. } => {
                let (lock_t_id_str, fp) = self.verify_outgoing_slot_entry_with_fingerprint(
                    identity,
                    &instance.voucher,
                    entry,
                    anchor_manifest,
                    pow_base_bits,
                )?;
                let valid_until = instance.voucher.valid_until.clone();
                self.record_promoted_own_spend(fp, Some(&valid_until));
                if !matches!(instance.status, VoucherStatus::Quarantined { .. }) {
                    self.update_voucher_status(&local_id, VoucherStatus::Archived);
                }
                Ok(VoucherReconciliationResult::AlreadySpent {
                    successor_t_id: lock_t_id_str,
                })
            }
        }
    }

    /// Verifies a Sync Lock `Entry` against a voucher's outgoing slot `k+1` (both Public and Stealth)
    /// and returns the encoded `child_lock` transaction identifier on success.
    pub(crate) fn verify_outgoing_slot_entry(
        &self,
        identity: &UserIdentity,
        voucher: &crate::models::voucher::Voucher,
        entry: &humoco_proto::LockEntry,
        anchor_manifest: Option<&AnchorManifest>,
        pow_base_bits: u32,
    ) -> Result<String, VoucherCoreError> {
        let (lock_t_id_str, _) = self.verify_outgoing_slot_entry_with_fingerprint(
            identity,
            voucher,
            entry,
            anchor_manifest,
            pow_base_bits,
        )?;
        Ok(lock_t_id_str)
    }

    /// Verifies a Sync Lock `Entry` against a voucher's outgoing slot `k+1` (both Public and Stealth)
    /// and returns `(child_lock_b58, TransactionFingerprint)` for immediate own-spend promotion (`#5`).
    pub(crate) fn verify_outgoing_slot_entry_with_fingerprint(
        &self,
        identity: &UserIdentity,
        voucher: &crate::models::voucher::Voucher,
        entry: &humoco_proto::LockEntry,
        anchor_manifest: Option<&AnchorManifest>,
        pow_base_bits: u32,
    ) -> Result<(String, crate::models::conflict::TransactionFingerprint), VoucherCoreError> {
        let anchor_id = voucher.layer2_anchor.ok_or_else(|| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "offline N=0 voucher cannot reconcile Sync Lock entry".into(),
            ))
        })?;
        // Spend/conflict proof verification intentionally passes `voucher = None` so short retention
        // never suppresses double-spend detection.
        let effective_manifest =
            self.admit_external_manifest(&anchor_id, anchor_manifest, None, false)?;
        let creator_root_pub = effective_manifest.as_ref().map(|m| m.creator_root_pub);

        let last_tx = voucher.transactions.last().ok_or(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ))?;
        let lock_t_id_str = bs58::encode(entry.child_lock).into_string();
        if lock_t_id_str == last_tx.t_id {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(
                    "successor lock cannot match current transaction id".into(),
                ),
            ));
        }

        let expected_l2_voucher_id = l2_gateway::extract_layer2_voucher_id(voucher)?;
        let prev_hash = last_tx.t_id.clone();
        let holder_ephem = self.rederive_secret_seed(voucher, identity)?;
        let holder_pub_bytes = holder_ephem.verifying_key().to_bytes();
        let expected_holder_pub = bs58::encode(holder_pub_bytes).into_string();
        let expected_outgoing_ds_tag =
            crate::services::crypto::get_ds_tag(&prev_hash, &expected_holder_pub)?;
        let expected_ds_tag_bytes = crate::services::crypto::decode_bs58_fixed::<32>(
            &expected_outgoing_ds_tag,
            "outgoing_ds_tag",
        )?;

        let expected_depth = u32::try_from(voucher.transactions.len()).map_err(|_| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "voucher transaction chain depth overflows u32".into(),
            ))
        })?;
        if entry.depth != expected_depth {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(format!(
                    "reconciliation LockEntry depth {} mismatches expected spend depth {}",
                    entry.depth, expected_depth
                )),
            ));
        }
        let (expected_branch, expected_commitment_hash) =
            l2_gateway::resolve_parent_output_branch_and_commitment(last_tx, &holder_pub_bytes)?;
        if entry.output_branch != expected_branch {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(format!(
                    "reconciliation LockEntry output_branch {} mismatches expected {}",
                    entry.output_branch, expected_branch
                )),
            ));
        }
        let voucher_secret = l2_gateway::extract_hop_aead_secret(voucher)?;
        let pt = l2_gateway::verify_lock_entry_proof(
            entry,
            &anchor_id,
            &voucher_secret,
            &expected_ds_tag_bytes,
            &expected_l2_voucher_id,
            creator_root_pub.as_ref(),
            Some(&holder_pub_bytes),
            pow_base_bits,
            None,
            expected_commitment_hash,
            voucher.non_redeemable_test_voucher,
        )?;
        let genesis_del = voucher
            .transactions
            .first()
            .and_then(|t| t.deletable_at.as_deref());
        let fp = l2_gateway::build_fingerprint_from_verified_hop_payload(
            &expected_ds_tag_bytes,
            entry,
            pt,
            &expected_l2_voucher_id,
            genesis_del,
            &voucher.valid_until,
        );
        Ok((lock_t_id_str, fp))
    }

    /// Reconciles a historical hop (`hop_index < voucher.transactions.len()`) against an observed
    /// Sync Lock slot state from its committee. If a valid competing `child_lock` is found on
    /// that slot, quarantines affected local vouchers, records upstream double-spend proof + gossip
    /// (unless it is an own-slot collision), and returns `ConflictDetected`.
    pub fn reconcile_voucher_hop_entry(
        &mut self,
        identity: &UserIdentity,
        voucher_id_or_local_id: &str,
        hop_index: usize,
        observed_slot: ObservedSlotState<'_>,
        anchor_manifest: Option<&AnchorManifest>,
        pow_base_bits: u32,
    ) -> Result<VoucherReconciliationResult, VoucherCoreError> {
        let (_local_id, instance) = {
            let (k, v) = self.find_voucher_instance_deterministic(voucher_id_or_local_id)?;
            (k.to_string(), v.clone())
        };

        let (entry, confirmed_coverage) = match observed_slot {
            ObservedSlotState::ConfirmedEmpty {
                responded_404,
                total_servers,
                threshold,
            } => {
                return match self.verify_confirmed_empty_slot(
                    &instance.voucher,
                    (responded_404, total_servers, threshold),
                    anchor_manifest,
                    false,
                    false,
                ) {
                    Ok(()) => Ok(VoucherReconciliationResult::UnspentSafe),
                    Err(reason) => Ok(VoucherReconciliationResult::Inconclusive { reason }),
                };
            }
            ObservedSlotState::Entry(e) => (e, None),
            ObservedSlotState::ConfirmedEntry {
                entry,
                responded_matching,
                total_servers,
                threshold,
            } => (entry, Some((responded_matching, total_servers, threshold))),
        };
        let anchor_id = instance.voucher.layer2_anchor.ok_or_else(|| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "offline N=0 voucher cannot reconcile Sync Lock entry".into(),
            ))
        })?;
        let hop_tx = instance
            .voucher
            .transactions
            .get(hop_index)
            .ok_or_else(|| {
                VoucherCoreError::Validation(crate::error::ValidationError::InvalidTransaction(
                    format!("hop_index {hop_index} out of bounds"),
                ))
            })?
            .clone();
        // Spend/conflict proof verification passes `voucher = None` so short retention never
        // suppresses double-spend detection on an already-held voucher.
        let effective_manifest =
            self.admit_external_manifest(&anchor_id, anchor_manifest, None, false)?;
        let creator_root_pub = effective_manifest.as_ref().map(|m| m.creator_root_pub);

        let expected_l2_voucher_id = l2_gateway::extract_layer2_voucher_id(&instance.voucher)?;
        let ds_tag_bytes = l2_gateway::derive_challenge_tag_bytes(&hop_tx)?;
        let expected_sender = hop_tx
            .sender_ephemeral_pub
            .as_deref()
            .map(|s| crate::services::crypto::decode_bs58_fixed::<32>(s, "sender_pubkey"))
            .transpose()?;
        let genesis_del = instance
            .voucher
            .transactions
            .first()
            .and_then(|t| t.deletable_at.as_deref());

        let expected_depth = u32::try_from(hop_index).map_err(|_| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "hop_index overflows u32".into(),
            ))
        })?;
        if entry.depth != expected_depth {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(format!(
                    "reconciled hop LockEntry depth {} mismatches hop_index {}",
                    entry.depth, expected_depth
                )),
            ));
        }

        let expected_commitment_hash = if hop_index == 0 {
            None
        } else {
            let parent = instance
                .voucher
                .transactions
                .get(hop_index - 1)
                .ok_or_else(|| {
                    VoucherCoreError::Validation(crate::error::ValidationError::InvalidTransaction(
                        format!("missing parent transaction at hop_index {}", hop_index - 1),
                    ))
                })?;
            let sender_bytes = expected_sender.ok_or_else(|| {
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    "spend hop missing sender_ephemeral_pub".into(),
                ))
            })?;
            let (expected_branch, commit_opt) =
                l2_gateway::resolve_parent_output_branch_and_commitment(parent, &sender_bytes)?;
            if entry.output_branch != expected_branch {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::SecurityViolation(format!(
                        "reconciled hop LockEntry output_branch {} mismatches expected {}",
                        entry.output_branch, expected_branch
                    )),
                ));
            }
            commit_opt
        };

        let _local_hop_t_id =
            crate::services::crypto::decode_bs58_fixed::<32>(&hop_tx.t_id, "hop_tx.t_id")?;
        let init_mig_sig = if hop_index == 0 {
            instance
                .voucher
                .transactions
                .first()
                .and_then(|init| self.profile.l2_root_mig_sigs.get(&init.t_id))
                .and_then(|h| humoco_proto::types::decode_hex_fixed::<64>(h).ok())
        } else {
            None
        };
        let expected_local_eh = l2_gateway::compute_expected_hop_lock(
            &instance.voucher,
            hop_index,
            &self.profile.l2_causal_outputs,
            init_mig_sig,
        )
        .ok()
        .map(|h| h.expected_entry_hash);
        let is_competing = !l2_gateway::local_hop_matches_l2_entry(
            &instance.voucher,
            hop_index,
            &self.profile.l2_causal_outputs,
            init_mig_sig,
            entry,
        );

        if is_competing {
            // #2b: Tier-1 causal verification MUST run before AEAD decryption so a competing
            // LockEntry with a poisoned/unreadable AEAD payload still quarantines immediately.
            l2_gateway::verify_competing_causal_conflict(
                &anchor_id,
                &ds_tag_bytes,
                entry,
                &instance.voucher,
                expected_local_eh.as_ref(),
                creator_root_pub.as_ref(),
                pow_base_bits,
            )?;
            self.apply_verified_competing_l2_entry(
                &anchor_id,
                &ds_tag_bytes,
                entry,
                &hop_tx,
                &instance.voucher,
                creator_root_pub.as_ref(),
                pow_base_bits,
                &format!("Upstream double-spend detected via Sync Lock entry at hop {hop_index}"),
                None,
                identity,
            );
            Ok(VoucherReconciliationResult::ConflictDetected {
                conflicting_entry: entry.clone(),
            })
        } else {
            let voucher_secret = l2_gateway::extract_hop_aead_secret(&instance.voucher)?;
            l2_gateway::verify_lock_entry_proof(
                entry,
                &anchor_id,
                &voucher_secret,
                &ds_tag_bytes,
                &expected_l2_voucher_id,
                creator_root_pub.as_ref(),
                expected_sender.as_ref(),
                pow_base_bits,
                genesis_del,
                expected_commitment_hash,
                instance.voucher.non_redeemable_test_voucher,
            )?;
            // #12: Heal missing L2 sidecar causality/root-sig caches on honest verified hop entries
            // without overwriting existing finalized entries.
            self.profile
                .l2_causal_outputs
                .entry(hop_tx.t_id.clone())
                .or_insert_with(|| entry.causal_proof(anchor_id));
            if hop_index == 0
                && let Some(rms) = entry.root_mig_sig
                && let Some(init_t_id) = instance
                    .voucher
                    .transactions
                    .first()
                    .map(|t| t.t_id.clone())
            {
                self.profile
                    .l2_root_mig_sigs
                    .entry(init_t_id)
                    .or_insert_with(|| hex::encode(rms));
            }
            if let Some((responded_matching, total_servers, threshold)) = confirmed_coverage
                && let Err(reason) = self.verify_confirmed_empty_slot(
                    &instance.voucher,
                    (responded_matching, total_servers, threshold),
                    anchor_manifest,
                    false,
                    true,
                )
            {
                return Ok(VoucherReconciliationResult::Inconclusive { reason });
            }
            Ok(VoucherReconciliationResult::UnspentSafe)
        }
    }

    fn can_heal_offline_quarantined_voucher(
        &self,
        identity: &UserIdentity,
        inst: &crate::wallet::instance::VoucherInstance,
    ) -> bool {
        if inst.voucher.layer2_anchor.is_none() {
            return false;
        }
        if !matches!(
            inst.status,
            VoucherStatus::Quarantined {
                conflict_tx_id: Some(_),
                ..
            }
        ) {
            return false;
        }
        if inst.voucher.transactions.len() < 2
            || inst
                .voucher
                .transactions
                .iter()
                .any(|tx| matches!(tx.t_type.as_str(), "redeem" | "claim"))
        {
            return false;
        }
        if !(0..inst.voucher.transactions.len())
            .all(|pos| self.is_hop_locally_final(&inst.voucher, pos))
        {
            return false;
        }
        if self.assert_no_upstream_conflict(&inst.voucher).is_err()
            || self
                .find_verified_own_spend_fingerprint(&inst.voucher, identity)
                .ok()
                .flatten()
                .is_some()
        {
            return false;
        }
        self.rederive_secret_seed(&inst.voucher, identity).is_ok()
    }

    /// Cryptographically verifies signed L2 `LockReceipt`s (`0..=k`) for an offline-quarantined
    /// or unfinalized `PendingReconciliation` own-split-change voucher under `CheckoutTrustPolicy`
    /// and records Pool-2 `l2_finalized_hops` ONLY when `evaluate_voucher_chain_checkout` returns
    /// `L2ProcessingOutcome::Confirmed` (#7 / #9).
    #[allow(clippy::too_many_arguments)]
    pub fn confirm_voucher_chain_l2(
        &mut self,
        identity: &UserIdentity,
        voucher_id_or_local_id: &str,
        manifest: &AnchorManifest,
        expected_recipient_nonce: &[u8; 32],
        receipts: &[humoco_proto::LockReceipt],
        competing_entries: &[humoco_proto::LockEntry],
        trust_policy: l2_gateway::CheckoutTrustPolicy<'_>,
        extra_excluded_pubs: &[humoco_proto::LockPubKey],
    ) -> Result<crate::models::layer2_api::L2ProcessingOutcome, VoucherCoreError> {
        let (local_id, instance) = {
            let (k, v) = self.find_voucher_instance_deterministic(voucher_id_or_local_id)?;
            (k.to_string(), v.clone())
        };
        let anchor_id = instance.voucher.layer2_anchor.ok_or_else(|| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "offline N=0 voucher cannot confirm L2 chain".into(),
            ))
        })?;
        let is_quarantined = matches!(
            instance.status,
            VoucherStatus::Quarantined {
                conflict_tx_id: Some(_),
                ..
            }
        );
        let is_pending_reconciliation = matches!(
            instance.status,
            VoucherStatus::PendingReconciliation {
                has_l2_anchor: true,
                ..
            }
        );
        let is_unfinalized_active = matches!(
            instance.status,
            VoucherStatus::Active | VoucherStatus::Expired
        );
        if !is_quarantined && !is_pending_reconciliation && !is_unfinalized_active {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::InvalidTransaction(
                    "voucher is neither an offline-quarantined, L2-pending, nor active/expired instance"
                        .into(),
                ),
            ));
        }
        let init_t_id = instance
            .voucher
            .transactions
            .first()
            .map(|t| t.t_id.as_str())
            .ok_or(crate::Error::Wallet(
                crate::error::WalletError::MissingTransactions,
            ))?;
        let init_mig_sig = self
            .profile
            .l2_root_mig_sigs
            .get(init_t_id)
            .map(|h| humoco_proto::types::decode_hex_fixed::<64>(h))
            .transpose()
            .map_err(|e| {
                VoucherCoreError::Validation(crate::error::ValidationError::InvalidTransaction(
                    format!("invalid root_mig_sig hex: {e}"),
                ))
            })?;
        let resolved_manifest = self
            .resolve_and_verify_voucher_manifest(&instance.voucher, Some(manifest), true)?
            .ok_or_else(|| {
                VoucherCoreError::Validation(crate::error::ValidationError::InvalidTransaction(
                    "missing AnchorManifest for voucher chain confirmation".into(),
                ))
            })?;
        let expected_hops = l2_gateway::compute_voucher_expected_hop_locks(
            &instance.voucher,
            &self.profile.l2_causal_outputs,
            init_mig_sig,
        )?;
        let mut eval_receipts = receipts.to_vec();
        if let Some(qcs) = self.profile.l2_quorum_certificates.get(init_t_id) {
            for qc in qcs {
                eval_receipts.extend(qc.receipts.clone());
            }
        }
        let excluded_set: std::collections::HashSet<humoco_proto::LockPubKey> =
            extra_excluded_pubs.iter().copied().collect();
        let (outcome, conflict_hop_idx) = l2_gateway::evaluate_voucher_chain_checkout_with_nonce(
            &instance.voucher,
            &resolved_manifest,
            &expected_hops,
            self.profile.l2_finalized_hops.get(init_t_id),
            Some(expected_recipient_nonce),
            &eval_receipts,
            competing_entries,
            trust_policy,
            (!excluded_set.is_empty()).then_some(&excluded_set),
        );
        match &outcome {
            crate::models::layer2_api::L2ProcessingOutcome::Confirmed {
                quorum_certificates,
            } => {
                self.propagate_l2_anchor_manifest(anchor_id, resolved_manifest.clone())?;
                let confirmed_receipts: Vec<humoco_proto::LockReceipt> = quorum_certificates
                    .iter()
                    .flat_map(|qc| qc.receipts.iter().cloned())
                    .collect();
                let slots: std::collections::HashSet<[u8; 32]> =
                    expected_hops.iter().map(|h| h.slot).collect();
                self.merge_and_prune_l2_receipts(
                    init_t_id,
                    &confirmed_receipts,
                    &resolved_manifest,
                    &anchor_id,
                    Some(&slots),
                )?;
                let hop_map = l2_gateway::expected_hops_to_finalized_map(&expected_hops);
                self.record_l2_finalized_hop_entries(init_t_id, &hop_map)?;
            }
            crate::models::layer2_api::L2ProcessingOutcome::Quarantined { reason } => {
                // Revoke any tainted Pool-2 finality on the proven-conflicted hop FIRST so
                // split-sibling propagation and future reconciliation cannot treat it as final
                // or falsely heal the quarantined voucher back to `Active` (`F15`).
                let conflict_hop_tid = conflict_hop_idx
                    .and_then(|idx| instance.voucher.transactions.get(idx))
                    .map(|tx| tx.t_id.clone());
                if let Some(idx) = conflict_hop_idx
                    && let Some(hop_tx) = instance.voucher.transactions.get(idx)
                    && let Ok(ds_tag) = l2_gateway::derive_challenge_tag_bytes(hop_tx)
                {
                    let conflict_slot_hex =
                        hex::encode(humoco_proto::derive_slot(&anchor_id, &ds_tag));
                    self.revoke_l2_finalized_hop(init_t_id, &conflict_slot_hex);
                }

                let creator_mig_pub = Some(&resolved_manifest.creator_root_pub);
                for (hop_idx, hop) in expected_hops.iter().enumerate() {
                    let Some(hop_tx) = instance.voucher.transactions.get(hop_idx) else {
                        continue;
                    };
                    let Ok(ds_tag) = l2_gateway::derive_challenge_tag_bytes(hop_tx) else {
                        continue;
                    };
                    for entry in competing_entries {
                        if entry.slot != hop.slot {
                            continue;
                        }
                        if l2_gateway::verify_competing_causal_conflict(
                            &anchor_id,
                            &ds_tag,
                            entry,
                            &instance.voucher,
                            Some(&hop.expected_entry_hash),
                            creator_mig_pub,
                            0,
                        )
                        .is_err()
                        {
                            continue;
                        }
                        self.apply_verified_competing_l2_entry(
                            &anchor_id,
                            &ds_tag,
                            entry,
                            hop_tx,
                            &instance.voucher,
                            creator_mig_pub,
                            0,
                            reason,
                            None,
                            identity,
                        );
                    }
                }
                if self.voucher_store.vouchers.get(&local_id).is_some_and(|v| {
                    matches!(
                        v.status,
                        VoucherStatus::PendingReconciliation { .. }
                            | VoucherStatus::Active
                            | VoucherStatus::Expired
                            | VoucherStatus::Quarantined { .. }
                    )
                }) {
                    // W8-#11b: Prefer the exact conflicting hop reported by the L2 evaluator
                    // before falling back to the earliest non-finalized hop (or init), never
                    // unconditionally to `transactions.last()`.
                    let exact_or_fallback_tid = conflict_hop_tid.clone().or_else(|| {
                        instance
                            .voucher
                            .transactions
                            .iter()
                            .enumerate()
                            .find(|(pos, _)| !self.is_hop_locally_final(&instance.voucher, *pos))
                            .or_else(|| {
                                instance
                                    .voucher
                                    .transactions
                                    .first()
                                    .map(|init| (0usize, init))
                            })
                            .map(|(_, tx)| tx.t_id.clone())
                    });
                    self.quarantine_voucher(
                        &local_id,
                        reason.clone(),
                        exact_or_fallback_tid.as_deref(),
                        crate::wallet::transactions::conflicts::QuarantineScope::ConflictStatusGuard,
                    );
                }
                if let Some(hop_tid) = conflict_hop_tid {
                    self.quarantine_non_archived_hop_siblings(&hop_tid, reason, Some(&local_id));
                }
            }
            _ => {}
        }
        Ok(outcome)
    }
}

#[cfg(test)]
mod block_3e_tests {
    use crate::models::layer2_api::{ObservedSlotState, VoucherReconciliationResult};
    use crate::models::profile::PublicProfile;
    use crate::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
    use crate::services::l2_gateway::derive_challenge_tag_bytes;
    use crate::test_utils::{
        ACTORS, REGULAR_TEST_STANDARD, create_custom_standard, derive_holder_key,
        setup_in_memory_wallet, signed_server_entry,
    };
    use crate::wallet::instance::VoucherStatus;
    use ed25519_dalek::{Signer, SigningKey};
    use humoco_proto::{
        AnchorManifest, LockEntry, LockReceipt, LockReceiptKind, QuorumCertificate, derive_slot,
        encode_quarter,
    };

    #[test]
    fn test_2c_past_retention_confirmed_empty_returns_inconclusive_fail_closed() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(bob);
        let creator_sk = SigningKey::from_bytes(&[0x81; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x82; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x83; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x84; 32]);
        // Retention expired in 2020 Q1 (+30d << now).
        let old_q = encode_quarter(2020, 1).unwrap();
        let manifest = AnchorManifest {
            threshold: 2,
            servers: vec![
                signed_server_entry(
                    "https://s1.e/s",
                    "https://s1.e/l",
                    &s1_sk,
                    s1_sk.verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://s2.e/s",
                    "https://s2.e/l",
                    &s2_sk,
                    s2_sk.verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://s3.e/s",
                    "https://s3.e/l",
                    &s3_sk,
                    s3_sk.verifying_key().to_bytes(),
                ),
            ],
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_577_836_800_000,
            retain_until_quarter: old_q,
        };
        let aid = manifest.anchor_id().unwrap();
        let (std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |_| {});
        let v0 = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let hk = derive_holder_key(&v0, &alice.signing_key);
        let (v1, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &bob.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();

        let lid = crate::Wallet::calculate_local_instance_id(&v1, &bob.user_id).unwrap();
        wallet.add_voucher_instance(lid.clone(), v1, VoucherStatus::Active);
        wallet
            .profile
            .l2_anchor_manifests
            .insert(hex::encode(aid), manifest.clone());

        let res = wallet
            .reconcile_voucher_state(
                bob,
                &lid,
                ObservedSlotState::ConfirmedEmpty {
                    responded_404: 3,
                    total_servers: 3,
                    threshold: 2,
                },
                Some(&manifest),
                0,
            )
            .unwrap();
        assert!(
            matches!(res, VoucherReconciliationResult::Inconclusive { .. }),
            "#2c: Past-retention ConfirmedEmpty MUST return Inconclusive fail-closed, got: {res:?}"
        );
    }

    #[test]
    fn test_14a_reconcile_hop_entry_skips_quarantine_when_hop_is_l2_qc_confirmed() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(bob);
        let creator_sk = SigningKey::from_bytes(&[0x91; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x92; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x93; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x94; 32]);
        let future_q = encode_quarter(2035, 4).unwrap();
        let manifest = AnchorManifest {
            threshold: 2,
            servers: vec![
                signed_server_entry(
                    "https://s1.e/s",
                    "https://s1.e/l",
                    &s1_sk,
                    s1_sk.verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://s2.e/s",
                    "https://s2.e/l",
                    &s2_sk,
                    s2_sk.verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://s3.e/s",
                    "https://s3.e/l",
                    &s3_sk,
                    s3_sk.verifying_key().to_bytes(),
                ),
            ],
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: future_q,
        };
        let aid = manifest.anchor_id().unwrap();
        let (std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |_| {});
        let v0 = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let hk = derive_holder_key(&v0, &alice.signing_key);
        let (v_loser, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &charlie.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let (v_win, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &bob.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();

        let lid = crate::Wallet::calculate_local_instance_id(&v_win, &bob.user_id).unwrap();
        let init_tid = v_win.transactions[0].t_id.clone();
        wallet.add_voucher_instance(lid.clone(), v_win.clone(), VoucherStatus::Active);
        wallet
            .profile
            .l2_anchor_manifests
            .insert(hex::encode(aid), manifest.clone());

        // Store active QC confirming hop 1 of v_win!
        let ds1 = derive_challenge_tag_bytes(&v_win.transactions[1]).unwrap();
        let slot1 = derive_slot(&aid, &ds1);
        let child1 =
            crate::services::crypto::decode_bs58_fixed::<32>(&v_win.transactions[1].t_id, "t_id")
                .unwrap();
        let bucket_1 = humoco_proto::derive_bucket(&aid, s1_sk.verifying_key().as_bytes());
        let bucket_2 = humoco_proto::derive_bucket(&aid, s2_sk.verifying_key().as_bytes());
        let mk_r = |sk: &SigningKey, b: [u8; 32]| {
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub: sk.verifying_key().to_bytes(),
                bucket: b,
                slot: slot1,
                child_lock: child1,
                entry_hash: [0x22; 32],
                retain_until_quarter: future_q,
                write_seq: 1,
                bucket_head: [0x33; 32],
                recipient_nonce: [0x44; 32],
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            r
        };
        wallet.profile.l2_quorum_certificates.insert(
            init_tid.clone(),
            vec![QuorumCertificate {
                slot: slot1,
                child_lock: child1,
                receipts: vec![mk_r(&s1_sk, bucket_1), mk_r(&s2_sk, bucket_2)],
            }],
        );
        let win_proof = crate::services::l2_causality::create_output_proof(&v_win, &hk).unwrap();
        wallet
            .profile
            .l2_causal_outputs
            .insert(v_win.transactions[1].t_id.clone(), win_proof);
        let win_eh = crate::services::l2_gateway::compute_expected_hop_lock(
            &v_win,
            1,
            &wallet.profile.l2_causal_outputs,
            None,
        )
        .unwrap()
        .expected_entry_hash;
        wallet
            .record_l2_finalized_hop_entries(
                &init_tid,
                &std::collections::BTreeMap::from([(
                    hex::encode(slot1),
                    crate::models::profile::FinalizedHopEntry {
                        child_lock: hex::encode(child1),
                        entry_hash: hex::encode(win_eh),
                    },
                )]),
            )
            .unwrap();

        // Reconcile hop 1 against the competing loser LockEntry (created with valid causal output proof).
        let loser_proof =
            crate::services::l2_causality::create_output_proof(&v_loser, &hk).unwrap();
        let mut outs = std::collections::BTreeMap::new();
        outs.insert(
            v_loser.transactions.last().unwrap().t_id.clone(),
            loser_proof,
        );
        let comp_entry: LockEntry =
            crate::services::l2_gateway::build_hop_lock_entry(&v_loser, 1, &outs, None, 0).unwrap();

        let rec_res = wallet
            .reconcile_voucher_hop_entry(
                bob,
                &lid,
                1,
                ObservedSlotState::Entry(&comp_entry),
                Some(&manifest),
                0,
            )
            .unwrap();
        assert!(
            matches!(
                rec_res,
                VoucherReconciliationResult::ConflictDetected { .. }
            ),
            "expected ConflictDetected, got: {rec_res:?}"
        );
        assert!(
            matches!(
                wallet.voucher_store.vouchers.get(&lid).unwrap().status,
                VoucherStatus::Active
            ),
            "#14a: L2 QC-confirmed winner voucher MUST remain Active (not quarantined) on reconcile_voucher_hop_entry!"
        );
    }

    #[test]
    fn h1_read_targets_prefer_newer_relocated_local_manifest_over_stale_arg() {
        use crate::models::profile::PublicProfile;
        use crate::models::voucher::{NewVoucherData, ValueDefinition};
        use crate::test_utils::{
            ACTORS, REGULAR_TEST_STANDARD, create_custom_standard, setup_in_memory_wallet,
            signed_server_entry,
        };
        use ed25519_dalek::{Signer, SigningKey};
        use humoco_proto::{AnchorManifest, encode_quarter, format_lock_delegate_message};

        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(bob);
        let c_sk = SigningKey::from_bytes(&[0x31; 32]);
        let s_keys = [
            SigningKey::from_bytes(&[0x41; 32]),
            SigningKey::from_bytes(&[0x42; 32]),
            SigningKey::from_bytes(&[0x43; 32]),
        ];
        let q = encode_quarter(2032, 1).unwrap();
        let mk_srvs = |pfx: &str, issued_at: u64| {
            s_keys
                .iter()
                .enumerate()
                .map(|(i, sk)| {
                    let mut entry = signed_server_entry(
                        format!("https://{pfx}-s{i}.example/sync.php"),
                        format!("https://{pfx}-s{i}.example/data"),
                        sk,
                        sk.verifying_key().to_bytes(),
                    );
                    entry.locator_issued_at = issued_at;
                    let msg = format_lock_delegate_message(
                        &entry.admin_pub,
                        &entry.lock_pub,
                        &entry.write_url,
                        &entry.read_url,
                        entry.locator_issued_at,
                    );
                    entry.locator_sig = sk.sign(msg.as_bytes()).to_bytes();
                    entry
                })
                .collect()
        };
        let old_manifest = AnchorManifest {
            threshold: 2,
            servers: mk_srvs("old", 1_794_916_800),
            creator_root_pub: c_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: q,
        };
        let relocated_manifest = AnchorManifest {
            threshold: 2,
            servers: mk_srvs("new", 1_794_916_900),
            creator_root_pub: c_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: q,
        };
        let aid = old_manifest.anchor_id().unwrap();
        assert_eq!(aid, relocated_manifest.anchor_id().unwrap());

        let (std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |_| {});
        let v = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let hk = crate::test_utils::derive_holder_key(&v, &alice.signing_key);
        let (v_bob, _) = Voucher::create_transaction(
            &v,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &bob.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        wallet.add_voucher_instance(
            crate::Wallet::calculate_local_instance_id(&v_bob, &bob.user_id).unwrap(),
            v_bob.clone(),
            VoucherStatus::Active,
        );
        wallet
            .profile
            .l2_anchor_manifests
            .insert(hex::encode(aid), relocated_manifest.clone());

        let targets = wallet
            .build_voucher_read_targets_for_voucher(bob, &v_bob, Some(&old_manifest))
            .unwrap();
        assert!(
            targets
                .server_paths
                .iter()
                .all(|(srv, _)| srv.read_url.starts_with("https://new-"))
        );

        let mut forged = relocated_manifest;
        forged.issued_at_ms += 1;
        let err = wallet
            .build_voucher_read_targets_for_voucher(bob, &v_bob, Some(&forged))
            .unwrap_err();
        assert!(matches!(
            err,
            crate::Error::Validation(crate::error::ValidationError::SecurityViolation(_))
        ));
    }

    #[test]
    fn issue8a_reconcile_loser_spares_l2_winning_offline_sibling() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(bob);
        let q = humoco_proto::encode_quarter(2035, 4).unwrap();
        let s_keys = [
            SigningKey::from_bytes(&[71; 32]),
            SigningKey::from_bytes(&[72; 32]),
            SigningKey::from_bytes(&[73; 32]),
        ];
        let rev1 = AnchorManifest {
            threshold: 2,
            servers: vec![
                signed_server_entry(
                    "https://r1-s0.example",
                    "https://r1-s0.example",
                    &s_keys[0],
                    s_keys[0].verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://r1-s1.example",
                    "https://r1-s1.example",
                    &s_keys[1],
                    s_keys[1].verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://r1-s2.example",
                    "https://r1-s2.example",
                    &s_keys[2],
                    s_keys[2].verifying_key().to_bytes(),
                ),
            ],
            creator_root_pub: alice.signing_key.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: q,
        };
        let aid = rev1.anchor_id().unwrap();
        let (std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |_| {});
        let v0 = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "100.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let hk = crate::test_utils::derive_holder_key(&v0, &alice.signing_key);
        let (v_win, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &bob.user_id,
            "40.00",
            Some(false),
        )
        .unwrap();
        let (v_lose, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &charlie.user_id,
            "30.00",
            Some(false),
        )
        .unwrap();
        let nonce_bytes = bs58::decode(&v0.voucher_nonce).into_vec().unwrap();
        let (genesis_secret, _) = crate::services::crypto::derive_ephemeral_key_pair(
            &alice.signing_key,
            &nonce_bytes,
            "genesis",
        )
        .unwrap();
        wallet.profile.l2_causal_outputs.insert(
            v0.transactions[0].t_id.clone(),
            crate::services::l2_causality::create_output_proof(&v0, &genesis_secret).unwrap(),
        );
        wallet.profile.l2_causal_outputs.insert(
            v_win.transactions[1].t_id.clone(),
            crate::services::l2_causality::create_output_proof(&v_win, &hk).unwrap(),
        );
        wallet.profile.l2_causal_outputs.insert(
            v_lose.transactions[1].t_id.clone(),
            crate::services::l2_causality::create_output_proof(&v_lose, &hk).unwrap(),
        );
        let win_entry = crate::services::l2_gateway::build_hop_lock_entry(
            &v_win,
            1,
            &wallet.profile.l2_causal_outputs,
            None,
            0,
        )
        .unwrap();
        wallet.add_voucher_instance("lid-win".into(), v_win, VoucherStatus::Active);
        wallet.add_voucher_instance("lid-lose".into(), v_lose, VoucherStatus::Active);

        wallet
            .reconcile_voucher_hop_entry(
                bob,
                "lid-lose",
                1,
                crate::models::layer2_api::ObservedSlotState::Entry(&win_entry),
                Some(&rev1),
                0,
            )
            .unwrap();
        assert!(
            matches!(
                wallet.voucher_store.vouchers["lid-lose"].status,
                VoucherStatus::Quarantined { .. }
            ),
            "#8a: losing sibling must be Quarantined"
        );
        assert!(
            matches!(
                wallet.voucher_store.vouchers["lid-win"].status,
                VoucherStatus::Active
            ),
            "#8a: L2 winning offline sibling must remain Active"
        );
    }

    fn build_f15_chain_fixture(
        wallet: &mut crate::wallet::Wallet,
        alice: &crate::models::profile::UserIdentity,
        bob: &crate::models::profile::UserIdentity,
        charlie: &crate::models::profile::UserIdentity,
        creator_sk: &SigningKey,
        manifest: &humoco_proto::AnchorManifest,
    ) -> (
        Voucher,
        Voucher,
        [u8; 32],
        Vec<crate::services::l2_gateway::ExpectedHopLock>,
    ) {
        let aid = manifest.anchor_id().unwrap();
        let (std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |_| {});
        let v0 = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let (gen_sk, _) = crate::services::crypto::derive_ephemeral_key_pair(
            &alice.signing_key,
            &bs58::decode(&v0.voucher_nonce).into_vec().unwrap(),
            "genesis",
        )
        .unwrap();
        wallet.profile.l2_causal_outputs.insert(
            v0.transactions[0].t_id.clone(),
            crate::services::l2_causality::create_output_proof(&v0, &gen_sk).unwrap(),
        );
        let root_sig = crate::services::l2_gateway::sign_root_mig_auth(
            creator_sk,
            &aid,
            &humoco_proto::derive_slot(
                &aid,
                &derive_challenge_tag_bytes(&v0.transactions[0]).unwrap(),
            ),
            &crate::services::crypto::decode_bs58_fixed::<32>(
                v0.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
                "gen_pub",
            )
            .unwrap(),
        );
        wallet
            .profile
            .l2_root_mig_sigs
            .insert(v0.transactions[0].t_id.clone(), hex::encode(root_sig));

        let hk0 = derive_holder_key(&v0, &alice.signing_key);
        let (v_split_bob, secrets1) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk0,
            &bob.user_id,
            "20.00",
            Some(false),
        )
        .unwrap();
        let seed1 =
            crate::services::crypto::decode_bs58_fixed::<32>(&secrets1.recipient_seed, "seed1")
                .unwrap();
        let bob_hk1 =
            crate::services::crypto::derive_owned_ephemeral_key(&bob.signing_key, &seed1).unwrap();
        let (v_bob_to_charlie, _) = Voucher::create_transaction(
            &v_split_bob,
            &std_def,
            &bob.user_id,
            &bob.signing_key,
            &bob_hk1,
            &charlie.user_id,
            "20.00",
            Some(false),
        )
        .unwrap();

        wallet.profile.l2_causal_outputs.insert(
            v_split_bob.transactions[1].t_id.clone(),
            crate::services::l2_causality::create_output_proof(&v_split_bob, &hk0).unwrap(),
        );
        wallet.profile.l2_causal_outputs.insert(
            v_bob_to_charlie.transactions[2].t_id.clone(),
            crate::services::l2_causality::create_output_proof(&v_bob_to_charlie, &bob_hk1)
                .unwrap(),
        );
        wallet
            .profile
            .l2_anchor_manifests
            .insert(hex::encode(aid), manifest.clone());
        let expected_hops = crate::services::l2_gateway::compute_voucher_expected_hop_locks(
            &v_bob_to_charlie,
            &wallet.profile.l2_causal_outputs,
            Some(root_sig),
        )
        .unwrap();
        let fin_map = crate::services::l2_gateway::expected_hops_to_finalized_map(&expected_hops);
        wallet
            .record_l2_finalized_hop_entries(&v0.transactions[0].t_id, &fin_map)
            .unwrap();
        (v_bob_to_charlie, v_split_bob, aid, expected_hops)
    }

    #[test]
    fn f15_confirm_voucher_chain_l2_revokes_finality_quarantines_sibling_and_blocks_false_healing()
    {
        use crate::test_utils::signed_server_entry;
        use ed25519_dalek::{Signer, SigningKey};
        use humoco_proto::{
            AnchorManifest, LockReceipt, LockReceiptKind, derive_bucket, encode_quarter,
        };

        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(bob);
        let creator_sk = SigningKey::from_bytes(&[0x71; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x72; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x73; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x74; 32]);
        let future_q = encode_quarter(2035, 4).unwrap();
        let manifest = AnchorManifest {
            threshold: 2,
            servers: vec![
                signed_server_entry(
                    "https://s1.e/s",
                    "https://s1.e/l",
                    &s1_sk,
                    s1_sk.verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://s2.e/s",
                    "https://s2.e/l",
                    &s2_sk,
                    s2_sk.verifying_key().to_bytes(),
                ),
                signed_server_entry(
                    "https://s3.e/s",
                    "https://s3.e/l",
                    &s3_sk,
                    s3_sk.verifying_key().to_bytes(),
                ),
            ],
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: future_q,
        };
        let (v_bob_to_charlie, v_sib, aid, expected_hops) =
            build_f15_chain_fixture(&mut wallet, alice, bob, charlie, &creator_sk, &manifest);

        wallet.add_voucher_instance(
            "lid-main".into(),
            v_bob_to_charlie.clone(),
            VoucherStatus::Active,
        );
        wallet.add_voucher_instance("lid-sib".into(), v_sib.clone(), VoucherStatus::Active);
        assert!(wallet.is_hop_locally_final(&v_bob_to_charlie, 1));
        assert!(wallet.is_hop_locally_final(&v_sib, 1));

        let slot1 = expected_hops[1].slot;
        let nonce = [0x55; 32];
        let mk_r = |sk: &SigningKey| {
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub: sk.verifying_key().to_bytes(),
                bucket: derive_bucket(&aid, sk.verifying_key().as_bytes()),
                slot: slot1,
                child_lock: [0xEE; 32],
                entry_hash: [0xDD; 32],
                retain_until_quarter: future_q,
                write_seq: 2,
                bucket_head: [0x66; 32],
                recipient_nonce: nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            r
        };
        let conflict_receipts = vec![mk_r(&s1_sk), mk_r(&s2_sk)];
        let policy = crate::services::l2_gateway::CheckoutTrustPolicy {
            merchant_id: &bob.user_id,
            base_trusted_keys: &[
                s1_sk.verifying_key().to_bytes(),
                s2_sk.verifying_key().to_bytes(),
                s3_sk.verifying_key().to_bytes(),
            ],
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &[],
        };

        let outcome = wallet
            .confirm_voucher_chain_l2(
                bob,
                "lid-main",
                &manifest,
                &nonce,
                &conflict_receipts,
                &[],
                policy,
                &[],
            )
            .unwrap();
        assert!(matches!(
            outcome,
            crate::models::layer2_api::L2ProcessingOutcome::Quarantined { .. }
        ));
        assert!(!wallet.is_hop_locally_final(&v_bob_to_charlie, 1));
        assert!(matches!(
            wallet.voucher_store.vouchers["lid-main"].status,
            VoucherStatus::Quarantined { .. }
        ));
        assert!(matches!(
            wallet.voucher_store.vouchers["lid-sib"].status,
            VoucherStatus::Quarantined { .. }
        ));

        let q_events: Vec<&str> = wallet
            .pending_events
            .iter()
            .filter(|e| {
                matches!(
                    e.event_type,
                    crate::models::wallet_event::WalletEventType::VoucherQuarantined
                )
            })
            .map(|e| e.local_instance_id.as_str())
            .collect();
        assert!(q_events.contains(&"lid-main") && q_events.contains(&"lid-sib"));

        let rec = wallet
            .reconcile_voucher_state(
                charlie,
                "lid-main",
                ObservedSlotState::ConfirmedEmpty {
                    responded_404: 3,
                    total_servers: 3,
                    threshold: 2,
                },
                Some(&manifest),
                0,
            )
            .unwrap();
        assert!(matches!(
            rec,
            VoucherReconciliationResult::Inconclusive { .. }
        ));
        assert!(matches!(
            wallet.voucher_store.vouchers["lid-main"].status,
            VoucherStatus::Quarantined { .. }
        ));
    }
}
