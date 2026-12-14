//! # src/app_service/conflicts.rs
//!
//! Contains all `AppService` functions related to double-spend conflicts,
//! proof management, resolution endorsements, VIP-gossip and the L2 facade.
//! Consolidates the former `conflict_handler.rs` and `l2_facade.rs`.

use super::{AccessMode, AppService, AppState, TransactionOutcome};
use crate::Error;
use crate::app_service::orchestrator::{ReloadPolicy, TransactionOrchestrator};
use crate::models::conflict::{ProofOfDoubleSpend, ResolutionEndorsement};
use crate::models::layer2_api::{
    AnchorManifest, CheckoutReleaseVerdict, L2ProcessingOutcome, LockPubKey, LockReceipt,
    ObservedSlotState, VoucherReconciliationResult,
};
use crate::services::l2_gateway;
use crate::wallet::{CleanupReport, ProofImportOutcome, ProofOfDoubleSpendSummary};
use std::collections::HashMap;

impl AppService {
    // --- Conflict Management (from conflict_handler) ---

    /// Returns a list of summaries of all known double-spend conflicts.
    ///
    /// # Errors
    /// Fails if the wallet is locked (`Locked`).
    pub fn list_conflicts(&self) -> Result<Vec<ProofOfDoubleSpendSummary>, Error> {
        self.with_unlocked_ref(|wallet, _, _| Ok(wallet.list_conflicts()))
    }

    /// Retrieves a complete `ProofOfDoubleSpend` by its ID.
    ///
    /// Ideal for displaying the details of a conflict or exporting it for
    /// manual exchange.
    ///
    /// # Errors
    /// Fails if the wallet is locked or no proof with this ID exists.
    pub fn get_proof_of_double_spend(&self, proof_id: &str) -> Result<ProofOfDoubleSpend, Error> {
        self.with_unlocked_ref(|wallet, _, _| wallet.get_proof_of_double_spend(proof_id))
    }

    /// Checks the reputation / trust status of a user identity based on the local proof store.
    ///
    /// # Errors
    /// Fails if the wallet is locked (`Locked`).
    pub fn check_reputation(
        &self,
        offender_id: &str,
    ) -> Result<crate::models::conflict::TrustStatus, Error> {
        self.with_unlocked_ref(|wallet, _, _| Ok(wallet.check_reputation(offender_id)))
    }

    /// Creates a signed resolution endorsement (`ResolutionEndorsement`) for a conflict.
    ///
    /// This operation does not change the wallet state. It generates a
    /// signed object that can be sent to other parties to signal that
    /// the conflict has been resolved from the perspective of the wallet owner.
    ///
    /// # Errors
    /// Fails if the wallet is locked, the session lacks `AccessMode::Full`, or the referenced
    /// proof does not exist.
    pub fn create_resolution_endorsement(
        &self,
        proof_id: &str,
        notes: Option<String>,
        password: Option<&str>,
    ) -> Result<ResolutionEndorsement, Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        self.with_unlocked_ref(|wallet, identity, _| {
            wallet.create_resolution_endorsement(identity, proof_id, notes)
        })
    }

    /// Creates a signed resolution endorsement, attaches it locally to the proof, and
    /// optionally sets `local_override = true` in a single atomic transaction.
    ///
    /// # Errors
    /// Fails if the wallet is locked, lacks `AccessMode::Full`, the proof is missing,
    /// the wallet owner is the offender, or persistence fails.
    pub fn endorse_conflict_resolution(
        &mut self,
        proof_id: &str,
        notes: Option<String>,
        also_set_local_override: bool,
        password: Option<&str>,
    ) -> Result<ResolutionEndorsement, Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        self.with_transactional_mut(password, |temp_wallet, identity, _, _| {
            let endorsement = match temp_wallet.create_resolution_endorsement(
                identity,
                proof_id,
                notes.clone(),
            ) {
                Ok(e) => e,
                Err(e) => return TransactionOutcome::Rollback(e),
            };
            if let Err(e) =
                temp_wallet.add_resolution_endorsement_with_priority(endorsement.clone(), |_| false)
            {
                return TransactionOutcome::Rollback(e);
            }
            if also_set_local_override
                && let Err(e) = temp_wallet.set_conflict_local_override(proof_id, true, notes)
            {
                return TransactionOutcome::Rollback(e);
            }
            TransactionOutcome::Commit(endorsement)
        })
    }

    /// Sets the local override for a specific conflict.
    ///
    /// # Errors
    /// Fails if the wallet is locked, the session lacks `AccessMode::Full`, or the proof does not
    /// exist.
    pub fn set_conflict_local_override(
        &mut self,
        proof_id: &str,
        value: bool,
        note: Option<String>,
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        self.with_transactional_mut(password, |temp_wallet, _, _, _| {
            match temp_wallet.set_conflict_local_override(proof_id, value, note) {
                Ok(()) => TransactionOutcome::Commit(()),
                Err(e) => TransactionOutcome::Rollback(e),
            }
        })
    }

    /// Imports a proof directly as an object (or merges new endorsements into an existing proof).
    pub fn import_proof(
        &mut self,
        proof: ProofOfDoubleSpend,
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.import_proof_with_trust_check(proof, |_| false, password)
            .map(|_| ())
    }

    /// Imports a proof (or merges new endorsements) using `is_trusted` for WoT-prioritized
    /// endorsement retention when capacity is reached.
    pub fn import_proof_with_trust_check<F>(
        &mut self,
        proof: ProofOfDoubleSpend,
        is_trusted: F,
        password: Option<&str>,
    ) -> Result<ProofImportOutcome, Error>
    where
        F: Fn(&str) -> bool,
    {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        self.with_transactional_mut(password, |temp_wallet, identity, _, _| {
            match temp_wallet.import_proof_with_priority(proof, &is_trusted, identity) {
                Ok(outcome) => TransactionOutcome::Commit(outcome),
                Err(e) => TransactionOutcome::Rollback(e),
            }
        })
    }

    /// Imports a proof from a bs58-encoded JSON string (plain text export).
    pub fn import_proof_from_json(
        &mut self,
        json_bs58: &str,
        password: Option<&str>,
    ) -> Result<(), Error> {
        const MAX_PROOF_JSON_BS58_LEN: usize = 2 * 1024 * 1024;
        if json_bs58.len() > MAX_PROOF_JSON_BS58_LEN {
            return Err(Error::InvalidPayload(
                "Proof JSON payload exceeds maximum allowed size".into(),
            ));
        }
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let json_bytes = bs58::decode(json_bs58)
            .into_vec()
            .map_err(|e| Error::Bs58Decode(e.to_string()))?;
        let proof: ProofOfDoubleSpend = serde_json::from_slice(&json_bytes).map_err(Error::from)?;

        self.import_proof(proof, password)
    }

    /// Imports a proof from a `SecureContainer` (secure exchange).
    pub fn import_proof_from_container(
        &mut self,
        container_bytes: &[u8],
        password: Option<&str>,
    ) -> Result<(), Error> {
        if container_bytes.len() > crate::services::bundle_processor::MAX_CONTAINER_BYTES {
            return Err(Error::InvalidPayload(
                "Proof container exceeds maximum allowed size".into(),
            ));
        }
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let proof = {
            if let AppState::Unlocked { identity, .. } = &self.state {
                let container = crate::models::secure_container::SecureContainer::from_json_bytes(
                    container_bytes,
                )?;

                if container.c != crate::models::secure_container::PayloadType::ProofOfDoubleSpend {
                    return Err(Error::App(
                        crate::error::AppError::ContainerDoesNotContainDoubleSpendProof,
                    ));
                }

                // Verify container integrity (header signature and payload binding)
                container.verify_integrity()?;

                // Wallet identity is required to open the container
                let decrypted_payload = container.open(Some(identity), None)?;
                if decrypted_payload.len()
                    > crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
                {
                    return Err(Error::Validation(
                        crate::error::ValidationError::InvalidTransaction(format!(
                            "Decrypted proof container exceeds maximum allowed size ({} > {} bytes)",
                            decrypted_payload.len(),
                            crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
                        )),
                    ));
                }

                let parsed_proof: ProofOfDoubleSpend =
                    serde_json::from_slice(&decrypted_payload).map_err(Error::from)?;

                parsed_proof
            } else {
                return Err(Error::WalletLocked);
            }
        };

        self.import_proof(proof, password)
    }

    /// Performs storage cleanup for fingerprints and their metadata.
    ///
    /// This method implements the logic defined in the architecture specification:
    /// 1. Delete all expired fingerprints (past `deletable_at`).
    /// 2. If the storage limit (`MAX_FINGERPRINTS`) is still exceeded,
    ///    fingerprints with the oldest `deletable_at` retention deadline
    ///    are deleted until the limit is no longer exceeded.
    ///
    /// # Returns
    /// A `Result` with a `CleanupReport` containing details about the cleanup,
    /// or an error if the process fails.
    pub fn run_storage_cleanup(&mut self, password: Option<&str>) -> Result<CleanupReport, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let mut drift_observed = false;
        let result = crate::app_service::orchestrator::TransactionOrchestrator::execute_with_policy_and_budget(
            self,
            password,
            ReloadPolicy::IfGenerationMismatch,
            crate::storage::wallet_transaction::BudgetMode::Shrinking,
            |wallet, _, _, _| {
                let res =
                    wallet.run_storage_cleanup(None, super::DEFAULT_ARCHIVE_GRACE_PERIOD_YEARS);
                if wallet.clock_drift_detected {
                    drift_observed = true;
                }
                match res {
                    Ok(report) => {
                        if report.has_sealed_changes() {
                            TransactionOutcome::CommitWithSealPolicy {
                                value: report,
                                policy: crate::storage::seal_service::SealTimestampPolicy::AlwaysPreserve,
                            }
                        } else if report.has_non_sealed_changes() {
                            TransactionOutcome::CommitNonSealedOnly(report)
                        } else {
                            TransactionOutcome::Abort(report)
                        }
                    }
                    Err(e) => TransactionOutcome::Rollback(e),
                }
            },
        );
        if drift_observed && let super::AppState::Unlocked { wallet, .. } = &mut self.state {
            wallet.clock_drift_detected = true;
        }
        result
    }

    /// Finds the associated double-spend conflict proof ID for a voucher using cascading match strategies.
    ///
    /// # Errors
    /// Returns an error if the wallet is locked.
    pub fn get_proof_id_for_voucher(&self, local_id: &str) -> Result<Option<String>, Error> {
        self.with_unlocked_ref(|wallet, _, _| Ok(wallet.get_proof_id_for_voucher(local_id)))
    }

    // --- Sync Lock Facade (CORE-020) ---

    /// Generates serialized `SyncLockBatchRequest` payloads (`Vec<(ServerEntry, SyncLockBatchRequest)>`)
    /// for all committee members of an anchored voucher.
    pub fn generate_l2_batch_requests(
        &self,
        local_instance_id: &str,
        recipient_nonce: &[u8; 32],
        pow_base_bits: u32,
        known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
    ) -> Result<Vec<u8>, Error> {
        let waves = self.generate_l2_batch_request_chunks(
            local_instance_id,
            recipient_nonce,
            pow_base_bits,
            known_head_receipts,
        )?;
        if waves.len() > 1 {
            return Err(Error::Validation(
                crate::error::ValidationError::SecurityViolation(
                    "lock batch exceeds MAX_SYNC_LOCK_ENTRIES_PER_REQUEST (64); chunk via generate_l2_batch_request_chunks"
                        .into(),
                ),
            ));
        }
        let reqs = waves.into_iter().next().unwrap_or_default();
        serde_json::to_vec(&reqs).map_err(Error::from)
    }

    /// Generates chunked (`<= 64`-entry) serialized `Vec<Vec<(ServerEntry, SyncLockBatchRequest)>>`
    /// waves covering all unconfirmed hops for arbitrarily deep chains.
    pub fn generate_l2_batch_request_chunks(
        &self,
        local_instance_id: &str,
        recipient_nonce: &[u8; 32],
        pow_base_bits: u32,
        known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
    ) -> Result<
        Vec<
            Vec<(
                humoco_proto::ServerEntry,
                crate::models::layer2_api::SyncLockBatchRequest,
            )>,
        >,
        Error,
    > {
        let (wallet, _identity) = match &self.state {
            AppState::Unlocked {
                wallet, identity, ..
            } => (wallet, identity),
            _ => return Err(Error::WalletLocked),
        };
        let instance = wallet
            .get_voucher_instance(local_instance_id)
            .ok_or_else(|| Error::VoucherNotFound(local_instance_id.to_string()))?;
        let anchor_id = instance.voucher.layer2_anchor.ok_or_else(|| {
            Error::Validation(crate::error::ValidationError::SecurityViolation(
                "offline voucher (N=0) has no Sync Lock committee".into(),
            ))
        })?;
        let anchor_hex = hex::encode(anchor_id);
        let manifest = wallet
            .profile
            .l2_anchor_manifests
            .get(&anchor_hex)
            .ok_or_else(|| {
                Error::Validation(crate::error::ValidationError::SecurityViolation(
                    "missing AnchorManifest for voucher".into(),
                ))
            })?;
        let stored_tickets = wallet
            .profile
            .l2_genesis_tickets
            .get(&anchor_hex)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        let tickets = l2_gateway::filter_valid_genesis_tickets_for_voucher(
            stored_tickets,
            &instance.voucher,
            &anchor_id,
            manifest,
        );
        let root = instance
            .voucher
            .transactions
            .first()
            .ok_or_else(|| Error::App(crate::error::AppError::NoTransactionsFoundInVoucher))?;
        let qcs = wallet
            .profile
            .l2_quorum_certificates
            .get(&root.t_id)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        let root_mig_sig = wallet
            .profile
            .l2_root_mig_sigs
            .get(&root.t_id)
            .map(|h| humoco_proto::types::decode_hex_fixed::<64>(h))
            .transpose()
            .map_err(|e| Error::Crypto(e.into()))?;
        let entries = l2_gateway::build_voucher_lock_batch(
            &instance.voucher,
            0,
            &wallet.profile.l2_causal_outputs,
            root_mig_sig,
            pow_base_bits,
        )?;
        l2_gateway::build_per_server_chunked_batch_requests(
            &anchor_id,
            manifest,
            &tickets,
            &entries,
            recipient_nonce,
            known_head_receipts,
            qcs,
            &[],
            false,
            0,
        )
    }

    /// Computes relative static read URLs (`<read_url>/<YYYY-QN>/<bucket>/<file_S>.lock`)
    /// for the next outgoing spend slot of an anchored voucher.
    pub fn generate_l2_read_urls(&self, local_instance_id: &str) -> Result<Vec<String>, Error> {
        let (wallet, identity) = match &self.state {
            AppState::Unlocked {
                wallet, identity, ..
            } => (wallet, identity),
            _ => return Err(Error::WalletLocked),
        };
        let target = wallet.build_voucher_read_targets(identity, local_instance_id, None)?;
        Ok(target
            .server_paths
            .into_iter()
            .map(|(srv, rel)| format!("{}/{}", srv.read_url.trim_end_matches('/'), rel))
            .collect())
    }

    /// Reconciles an individual voucher's status against an observed Sync Lock slot state
    /// read from its outgoing spend slot.
    pub fn reconcile_voucher_state(
        &mut self,
        local_instance_id: &str,
        observed_slot: ObservedSlotState<'_>,
        anchor_manifest: Option<&AnchorManifest>,
        pow_base_bits: u32,
        password: Option<&str>,
    ) -> Result<VoucherReconciliationResult, Error> {
        // DESIGN INTENT (not a vulnerability): ReceiveOnly PIN sessions intentionally run background L2 reconciliation
        // on login; ObservedSlotState is built exclusively by the trusted host process, never untrusted remote/UI input.
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let local_id = local_instance_id.to_string();
        TransactionOrchestrator::execute_with_policy(
            self,
            password,
            ReloadPolicy::VoucherReconcile,
            move |temp_wallet, identity, _storage, _auth| match temp_wallet.reconcile_voucher_state(
                identity,
                &local_id,
                observed_slot,
                anchor_manifest,
                pow_base_bits,
            ) {
                Ok(result) => TransactionOutcome::Commit(result),
                Err(e) => TransactionOutcome::Rollback(e),
            },
        )
    }

    /// Reconciles a historical hop against an observed Sync Lock slot state.
    pub fn reconcile_voucher_hop_entry(
        &mut self,
        local_instance_id: &str,
        hop_index: usize,
        observed_slot: ObservedSlotState<'_>,
        anchor_manifest: Option<&AnchorManifest>,
        pow_base_bits: u32,
        password: Option<&str>,
    ) -> Result<VoucherReconciliationResult, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let local_id = local_instance_id.to_string();
        TransactionOrchestrator::execute_with_policy(
            self,
            password,
            ReloadPolicy::VoucherReconcile,
            move |temp_wallet, identity, _storage, _auth| match temp_wallet
                .reconcile_voucher_hop_entry(
                    identity,
                    &local_id,
                    hop_index,
                    observed_slot,
                    anchor_manifest,
                    pow_base_bits,
                ) {
                Ok(result) => TransactionOutcome::Commit(result),
                Err(e) => TransactionOutcome::Rollback(e),
            },
        )
    }

    /// Verifies signed L2 `LockReceipt`s (`0..=k`) for an offline-quarantined or unfinalized
    /// `PendingReconciliation` own-split-change voucher under `CheckoutTrustPolicy` and records
    /// Pool-2 `l2_finalized_hops` ONLY when `Confirmed` (#7 / #9).
    #[allow(clippy::too_many_arguments)]
    pub fn confirm_voucher_chain_l2(
        &mut self,
        local_instance_id: &str,
        manifest: &AnchorManifest,
        expected_recipient_nonce: &[u8; 32],
        receipts: &[humoco_proto::LockReceipt],
        competing_entries: &[humoco_proto::LockEntry],
        base_trusted_keys: &[humoco_proto::LockPubKey],
        independently_pinned_creator_keys: &[humoco_proto::LockPubKey],
        trusted_guarantor_ids: &[String],
        extra_excluded_pubs: &[humoco_proto::LockPubKey],
        password: Option<&str>,
    ) -> Result<crate::models::layer2_api::L2ProcessingOutcome, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let local_id = local_instance_id.to_string();
        let policy_base = base_trusted_keys.to_vec();
        let policy_pinned = independently_pinned_creator_keys.to_vec();
        let policy_guarantors = trusted_guarantor_ids.to_vec();
        let extra_excluded = extra_excluded_pubs.to_vec();
        TransactionOrchestrator::execute_with_policy(
            self,
            password,
            ReloadPolicy::VoucherReconcile,
            move |temp_wallet, identity, _storage, _auth| {
                let policy = crate::services::l2_gateway::CheckoutTrustPolicy {
                    merchant_id: &identity.user_id,
                    base_trusted_keys: &policy_base,
                    independently_pinned_creator_keys: &policy_pinned,
                    trusted_guarantor_ids: &policy_guarantors,
                };
                match temp_wallet.confirm_voucher_chain_l2(
                    identity,
                    &local_id,
                    manifest,
                    expected_recipient_nonce,
                    receipts,
                    competing_entries,
                    policy,
                    &extra_excluded,
                ) {
                    Ok(outcome) => TransactionOutcome::Commit(outcome),
                    Err(e) => TransactionOutcome::Rollback(e),
                }
            },
        )
    }

    /// Evaluates goods release for a verified Sync Lock outcome under the Z01 fail-closed contract.
    pub fn evaluate_checkout_release(
        &self,
        outcome: L2ProcessingOutcome,
        explicit_merchant_approval: bool,
    ) -> CheckoutReleaseVerdict {
        CheckoutReleaseVerdict::new(outcome, explicit_merchant_approval)
    }

    /// Verifies a cryptographic `EquivocationProof` and revokes any affected Pool-2
    /// `l2_finalized_hops` (server-wide across anchors referencing the offending `lock_pub` or
    /// optional `extra_admin_pub`, fail-closed whenever no valid stored QC meets threshold).
    ///
    /// Commits only when at least one slot was revoked (`0` disk writes / seal bumps on no-op).
    pub fn revoke_l2_finality_for_equivocation(
        &mut self,
        proof: &humoco_proto::EquivocationProof,
        extra_admin_pub: Option<[u8; 32]>,
        password: Option<&str>,
    ) -> Result<usize, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        proof.verify().map_err(|e| {
            Error::Validation(crate::error::ValidationError::SecurityViolation(e.into()))
        })?;
        let lock_pubs = [proof.receipt_a.lock_pub];
        let admin_pubs: Vec<[u8; 32]> = extra_admin_pub.into_iter().collect();
        self.with_transactional_mut(password, move |temp_wallet, _, _, _| {
            let revoked =
                temp_wallet.revoke_l2_finality_for_offending_servers(&lock_pubs, &admin_pubs);
            if revoked > 0 {
                TransactionOutcome::Commit(revoked)
            } else {
                TransactionOutcome::Abort(0)
            }
        })
    }

    /// Idempotently revokes Pool-2 `l2_finalized_hops` for a list of proven offending server
    /// `lock_pub`s and `admin_pub`s (e.g. from `STORE_SERVER_OFFENDERS` on session start).
    ///
    /// Commits only when at least one slot was revoked (`0` disk writes / seal bumps on no-op).
    pub fn revoke_l2_finality_for_offending_servers(
        &mut self,
        revoked_lock_pubs: &[[u8; 32]],
        revoked_admin_pubs: &[[u8; 32]],
        password: Option<&str>,
    ) -> Result<usize, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        if revoked_lock_pubs.is_empty() && revoked_admin_pubs.is_empty() {
            return Ok(0);
        }
        let locks = revoked_lock_pubs.to_vec();
        let admins = revoked_admin_pubs.to_vec();
        self.with_transactional_mut(password, move |temp_wallet, _, _, _| {
            let revoked = temp_wallet.revoke_l2_finality_for_offending_servers(&locks, &admins);
            if revoked > 0 {
                TransactionOutcome::Commit(revoked)
            } else {
                TransactionOutcome::Abort(0)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::layer2_api::DurablePurchaseBinding;

    #[test]
    fn z01_confirmed_observation_requires_durable_binding_for_auto_release() {
        let obs = CheckoutReleaseVerdict::new(
            L2ProcessingOutcome::Confirmed {
                quorum_certificates: Vec::new(),
            },
            true,
        );
        assert!(!obs.can_release_goods_automatically);
        assert!(obs.requires_merchant_approval);
        assert!(!obs.is_goods_release_authorized);

        let bound = obs.with_durable_purchase_binding(DurablePurchaseBinding::backend_verified());
        assert!(bound.can_release_goods_automatically);
        assert!(bound.is_goods_release_authorized);
        assert!(!bound.requires_merchant_approval);
    }

    #[test]
    fn yellow_and_offline_require_explicit_merchant_approval() {
        let yellow_no = CheckoutReleaseVerdict::new(
            L2ProcessingOutcome::Yellow {
                reason: "quorum incomplete".into(),
            },
            false,
        );
        assert!(!yellow_no.is_goods_release_authorized);
        assert!(yellow_no.requires_merchant_approval);

        let yellow_yes = CheckoutReleaseVerdict::new(
            L2ProcessingOutcome::Yellow {
                reason: "quorum incomplete".into(),
            },
            true,
        );
        assert!(yellow_yes.is_goods_release_authorized);
        assert!(!yellow_yes.can_release_goods_automatically);

        let offline_yes = CheckoutReleaseVerdict::new(L2ProcessingOutcome::OfflineOnly, true);
        assert!(!offline_yes.can_release_goods_automatically);
        assert!(offline_yes.requires_merchant_approval);
        assert!(offline_yes.is_goods_release_authorized);
        assert_eq!(
            offline_yes.merchant_warning.as_deref(),
            Some(
                "Offline-only voucher (N = 0). Goods release requires explicit personal trust approval."
            )
        );

        let confirmed = CheckoutReleaseVerdict::new(
            L2ProcessingOutcome::Confirmed {
                quorum_certificates: vec![],
            },
            true,
        );
        assert!(!confirmed.can_release_goods_automatically);
        assert!(confirmed.requires_merchant_approval);
        assert!(!confirmed.is_goods_release_authorized);
        assert!(
            confirmed
                .merchant_warning
                .as_deref()
                .is_some_and(|w| w.contains("durable purchase binding"))
        );

        let bound_confirmed = confirmed.with_durable_purchase_binding(
            crate::models::layer2_api::DurablePurchaseBinding::backend_verified(),
        );
        assert!(bound_confirmed.can_release_goods_automatically);
        assert!(!bound_confirmed.requires_merchant_approval);
        assert!(bound_confirmed.is_goods_release_authorized);
        assert_eq!(bound_confirmed.merchant_warning, None);

        let bound_offline = CheckoutReleaseVerdict::new(L2ProcessingOutcome::OfflineOnly, false)
            .with_durable_purchase_binding(
                crate::models::layer2_api::DurablePurchaseBinding::backend_verified(),
            );
        assert!(!bound_offline.can_release_goods_automatically);
        assert!(bound_offline.requires_merchant_approval);
        assert!(!bound_offline.is_goods_release_authorized);

        let bound_quarantined = CheckoutReleaseVerdict::new(
            L2ProcessingOutcome::Quarantined {
                reason: "double-spend".to_string(),
            },
            true,
        )
        .with_durable_purchase_binding(
            crate::models::layer2_api::DurablePurchaseBinding::backend_verified(),
        );
        assert!(!bound_quarantined.can_release_goods_automatically);
        assert!(!bound_quarantined.requires_merchant_approval);
        assert!(!bound_quarantined.is_goods_release_authorized);
    }

    #[test]
    fn quarantined_never_authorizes_release_even_with_merchant_approval() {
        let quarantined = CheckoutReleaseVerdict::new(
            L2ProcessingOutcome::Quarantined {
                reason: "ConflictSeen".into(),
            },
            true,
        )
        .with_durable_purchase_binding(DurablePurchaseBinding::backend_verified());
        assert!(!quarantined.can_release_goods_automatically);
        assert!(!quarantined.is_goods_release_authorized);
        assert!(!quarantined.requires_merchant_approval);
    }

    #[test]
    fn import_proof_from_container_rejects_bad_schema_version_and_oversized_plaintext() {
        use crate::{ContainerConfig, PayloadType, SecureContainer};
        let dir_a = tempfile::tempdir().unwrap();
        let dir_b = tempfile::tempdir().unwrap();
        let (alice, _) = crate::test_utils::setup_service_with_profile(
            dir_a.path(),
            &crate::test_utils::ACTORS.alice,
            "Alice",
            "pw",
        );
        let (mut bob, _) = crate::test_utils::setup_service_with_profile(
            dir_b.path(),
            &crate::test_utils::ACTORS.bob,
            "Bob",
            "pw",
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let alice_identity = alice.get_identity().unwrap();

        let valid_container = SecureContainer::seal(
            alice_identity,
            &ContainerConfig::TargetDid(bob_id.clone(), crate::PrivacyMode::TrialDecryption),
            b"{}",
            PayloadType::ProofOfDoubleSpend,
        )
        .unwrap();
        let mut val_zero = serde_json::to_value(&valid_container).unwrap();
        val_zero["schema_version"] = serde_json::json!(0);
        let err_zero = bob
            .import_proof_from_container(&serde_json::to_vec(&val_zero).unwrap(), Some("pw"))
            .unwrap_err();
        assert!(
            matches!(err_zero, Error::InvalidPayload(ref m) if m.contains("schema_version 0")),
            "import_proof_from_container must reject schema_version 0 via InvalidPayload, got: {err_zero:?}"
        );

        let mut val_future = serde_json::to_value(&valid_container).unwrap();
        val_future["schema_version"] = serde_json::json!(2);
        let err_future = bob
            .import_proof_from_container(&serde_json::to_vec(&val_future).unwrap(), Some("pw"))
            .unwrap_err();
        assert!(
            matches!(err_future, Error::UnsupportedFutureFormat { .. }),
            "import_proof_from_container must reject schema_version 2 via UnsupportedFutureFormat, got: {err_future:?}"
        );

        let oversized_plain =
            vec![b' '; crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES + 64];
        let oversized_container = SecureContainer::seal(
            alice_identity,
            &ContainerConfig::TargetDid(bob_id, crate::PrivacyMode::TrialDecryption),
            &oversized_plain,
            PayloadType::ProofOfDoubleSpend,
        )
        .unwrap();
        let oversized_bytes = serde_json::to_vec(&oversized_container).unwrap();
        assert!(oversized_bytes.len() <= crate::services::bundle_processor::MAX_CONTAINER_BYTES);
        let size_err = bob
            .import_proof_from_container(&oversized_bytes, Some("pw"))
            .unwrap_err();
        assert!(
            matches!(
                size_err,
                Error::Validation(crate::error::ValidationError::InvalidTransaction(_))
            ),
            "oversized decrypted proof payload must fail InvalidTransaction before JSON parse, got: {size_err:?}"
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn mk_test_receipt(
        sk: &ed25519_dalek::SigningKey,
        aid: &[u8; 32],
        slot: [u8; 32],
        child_lock: [u8; 32],
        entry_hash: [u8; 32],
        q: u16,
        ws: u64,
        nonce: [u8; 32],
    ) -> humoco_proto::LockReceipt {
        use ed25519_dalek::Signer;
        let mut r = humoco_proto::LockReceipt {
            kind: humoco_proto::LockReceiptKind::FirstWrite,
            lock_pub: sk.verifying_key().to_bytes(),
            bucket: humoco_proto::derive_bucket(aid, sk.verifying_key().as_bytes()),
            slot,
            child_lock,
            entry_hash,
            retain_until_quarter: q,
            write_seq: ws,
            bucket_head: [0x99; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        r
    }

    fn mk_test_manifest(
        creator_sk: &ed25519_dalek::SigningKey,
        servers: &[(&ed25519_dalek::SigningKey, u8)],
        threshold: u8,
        issued_at_ms: u64,
        q: u16,
    ) -> humoco_proto::AnchorManifest {
        humoco_proto::AnchorManifest {
            threshold,
            servers: servers
                .iter()
                .map(|(sk, id)| {
                    crate::test_utils::signed_server_entry(
                        format!("https://s{id}.example/s"),
                        format!("https://s{id}.example/l"),
                        sk,
                        sk.verifying_key().to_bytes(),
                    )
                })
                .collect(),
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms,
            retain_until_quarter: q,
        }
    }

    #[test]
    fn f16_revoke_l2_finality_for_equivocation_revokes_server_wide_and_idempotent() {
        use ed25519_dalek::SigningKey;
        use humoco_proto::{EquivocationProof, QuorumCertificate, encode_quarter};

        let dir = tempfile::tempdir().unwrap();
        let (mut bob, _) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.bob,
            "Bob",
            "pw",
        );
        let creator_sk = SigningKey::from_bytes(&[0x41; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x42; 32]);
        let s1_alt_sk = SigningKey::from_bytes(&[0x45; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x43; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x44; 32]);
        let q = encode_quarter(2035, 4).unwrap();
        let m_a = mk_test_manifest(&creator_sk, &[(&s1_sk, 1)], 1, 1_760_000_000_000, q);
        let m_b = mk_test_manifest(&creator_sk, &[(&s1_sk, 1)], 1, 1_760_000_001_000, q);
        let m_admin = humoco_proto::AnchorManifest {
            threshold: 1,
            servers: vec![crate::test_utils::signed_server_entry(
                "https://s1alt.example/s",
                "https://s1alt.example/l",
                &s1_sk,
                s1_alt_sk.verifying_key().to_bytes(),
            )],
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_001_500,
            retain_until_quarter: q,
        };
        let m_c = mk_test_manifest(
            &creator_sk,
            &[(&s1_sk, 1), (&s2_sk, 2), (&s3_sk, 3)],
            2,
            1_760_000_002_000,
            q,
        );
        let m_clean = mk_test_manifest(&creator_sk, &[(&s3_sk, 3)], 1, 1_760_000_003_000, q);
        let (aid_a, aid_b, aid_adm, aid_c, aid_clean) = (
            m_a.anchor_id().unwrap(),
            m_b.anchor_id().unwrap(),
            m_admin.anchor_id().unwrap(),
            m_c.anchor_id().unwrap(),
            m_clean.anchor_id().unwrap(),
        );
        let (slot_a, slot_b, slot_adm, slot_c1, slot_c2, slot_c3, slot_clean) = (
            [0x10; 32], [0x20; 32], [0x25; 32], [0x31; 32], [0x32; 32], [0x33; 32], [0x40; 32],
        );
        let (child, eh, nonce) = ([0xAA; 32], [0xBB; 32], [0x77; 32]);

        {
            let w = bob.get_wallet_mut().unwrap();
            for (aid, m) in [
                (aid_a, &m_a),
                (aid_b, &m_b),
                (aid_adm, &m_admin),
                (aid_c, &m_c),
                (aid_clean, &m_clean),
            ] {
                w.profile
                    .l2_anchor_manifests
                    .insert(hex::encode(aid), m.clone());
            }
            let fin = crate::models::profile::FinalizedHopEntry {
                child_lock: hex::encode(child),
                entry_hash: hex::encode(eh),
            };
            for (init_id, aid, slot, sk) in [
                ("init_a", aid_a, slot_a, &s1_sk),
                ("init_b", aid_b, slot_b, &s1_sk),
                ("init_adm", aid_adm, slot_adm, &s1_alt_sk),
                ("init_clean", aid_clean, slot_clean, &s3_sk),
            ] {
                w.profile.l2_quorum_certificates.insert(
                    init_id.into(),
                    vec![QuorumCertificate {
                        slot,
                        child_lock: child,
                        receipts: vec![mk_test_receipt(sk, &aid, slot, child, eh, q, 1, nonce)],
                    }],
                );
                w.profile.l2_finalized_hops.insert(
                    init_id.into(),
                    std::collections::BTreeMap::from([(hex::encode(slot), fin.clone())]),
                );
            }
            w.profile.l2_quorum_certificates.insert(
                "init_c".into(),
                vec![
                    QuorumCertificate {
                        slot: slot_c1,
                        child_lock: child,
                        receipts: vec![
                            mk_test_receipt(&s1_sk, &aid_c, slot_c1, child, eh, q, 1, nonce),
                            mk_test_receipt(&s2_sk, &aid_c, slot_c1, child, eh, q, 1, nonce),
                            mk_test_receipt(&s3_sk, &aid_c, slot_c1, child, eh, q, 1, nonce),
                        ],
                    },
                    QuorumCertificate {
                        slot: slot_c2,
                        child_lock: child,
                        receipts: vec![
                            mk_test_receipt(&s1_sk, &aid_c, slot_c2, child, eh, q, 2, nonce),
                            mk_test_receipt(&s2_sk, &aid_c, slot_c2, child, eh, q, 2, nonce),
                        ],
                    },
                ],
            );
            w.profile.l2_finalized_hops.insert(
                "init_c".into(),
                std::collections::BTreeMap::from([
                    (hex::encode(slot_c1), fin.clone()),
                    (hex::encode(slot_c2), fin.clone()),
                    (hex::encode(slot_c3), fin),
                ]),
            );
        }
        bob.flush_wallet_and_seal_for_test(Some("pw")).unwrap();

        let proof = EquivocationProof {
            receipt_a: mk_test_receipt(&s1_sk, &aid_a, slot_a, child, eh, q, 1, nonce),
            receipt_b: mk_test_receipt(&s1_sk, &aid_a, slot_a, [0xCC; 32], [0xDD; 32], q, 1, nonce),
        };
        bob.enable_secondary_auth(
            "pw",
            "pin-secret",
            crate::storage::SecondaryScope::ReceiveOnly,
        )
        .unwrap();
        let prof_folder = bob.active_profile_folder_name().unwrap();
        bob.logout();
        bob.login_with_secondary(&prof_folder, "pin-secret", false, "test-id".into())
            .unwrap();
        bob.unlock_secondary_session("pin-secret", 60).unwrap();

        let admin_pub = s1_sk.verifying_key().to_bytes();
        assert_eq!(
            bob.revoke_l2_finality_for_equivocation(&proof, Some(admin_pub), None)
                .unwrap(),
            5
        );
        bob.with_wallet(|w| {
            assert!(!w.profile.l2_finalized_hops.contains_key("init_a"));
            assert!(!w.profile.l2_finalized_hops.contains_key("init_b"));
            assert!(
                !w.profile.l2_finalized_hops.contains_key("init_adm"),
                "shared admin_pub lock must revoke"
            );
            assert!(
                w.profile.l2_finalized_hops.contains_key("init_clean"),
                "unrelated anchor stays final"
            );
            let c_map = &w.profile.l2_finalized_hops["init_c"];
            assert!(
                c_map.contains_key(&hex::encode(slot_c1)),
                "2/3 honest QC survives"
            );
            assert!(
                !c_map.contains_key(&hex::encode(slot_c2)),
                "1/2 remaining QC revokes"
            );
            assert!(
                !c_map.contains_key(&hex::encode(slot_c3)),
                "missing/pruned QC revokes"
            );
        })
        .unwrap();

        let seal_before = bob.get_current_seal().unwrap();
        assert_eq!(
            bob.revoke_l2_finality_for_equivocation(&proof, Some(admin_pub), None)
                .unwrap(),
            0
        );
        assert_eq!(
            bob.get_current_seal().unwrap(),
            seal_before,
            "idempotent call must not touch disk"
        );
    }

    #[test]
    fn f17_quarantine_rollback_emits_zero_phantom_events_and_self_heal_emits_event() {
        let dir = tempfile::tempdir().unwrap();
        let (mut alice, _) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Alice",
            "pw",
        );
        let (std_def, std_hash) = crate::test_utils::create_custom_standard(
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            |_| {},
        );
        let v = crate::Voucher::create_with_key(
            crate::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(crate::test_utils::ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &crate::test_utils::ACTORS.alice.signing_key,
        )
        .unwrap();
        let lid = crate::Wallet::calculate_local_instance_id(
            &v,
            &crate::test_utils::ACTORS.alice.identity.user_id,
        )
        .unwrap();
        alice.get_wallet_mut().unwrap().add_voucher_instance(
            lid.clone(),
            v.clone(),
            crate::wallet::instance::VoucherStatus::Active,
        );
        alice.flush_wallet_and_seal_for_test(Some("pw")).unwrap();

        let lid_rb = lid.clone();
        let rb_err = alice
            .with_transactional_mut(Some("pw"), move |temp_wallet, _, _, _| {
                assert!(temp_wallet.quarantine_voucher(
                    &lid_rb,
                    "simulated failure".into(),
                    Some(&v.transactions[0].t_id),
                    crate::wallet::transactions::conflicts::QuarantineScope::ConflictStatusGuard,
                ));
                TransactionOutcome::<(), Error>::Rollback(Error::InvalidPayload("abort".into()))
            })
            .unwrap_err();
        assert!(matches!(rb_err, Error::InvalidPayload(_)));
        assert!(
            !alice
                .get_event_history(0, 50, Some("pw"))
                .unwrap()
                .iter()
                .any(|e| {
                    matches!(
                        e.event_type,
                        crate::models::wallet_event::WalletEventType::VoucherQuarantined
                    )
                })
        );

        alice
            .with_transactional_mut(Some("pw"), move |temp_wallet, identity, _, _| {
                crate::app_service::transactions::quarantine_self_healing_instance(
                    temp_wallet,
                    identity,
                    &lid,
                    "self-heal test",
                );
                TransactionOutcome::Commit(())
            })
            .unwrap();
        assert_eq!(
            alice
                .get_event_history(0, 50, Some("pw"))
                .unwrap()
                .iter()
                .filter(|e| matches!(
                    e.event_type,
                    crate::models::wallet_event::WalletEventType::VoucherQuarantined
                ))
                .count(),
            1
        );
    }

    fn create_two_voucher_anchored_bundle(
        manifests: [&humoco_proto::AnchorManifest; 2],
        creator_sk: &ed25519_dalek::SigningKey,
        bob_id: &str,
        stds: &HashMap<String, String>,
        std_def: &crate::models::voucher_standard_definition::VoucherStandardDefinition,
        std_hash: &str,
    ) -> (tempfile::TempDir, AppService, Vec<u8>) {
        let dir = tempfile::tempdir().unwrap();
        let (mut alice, _) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Alice",
            "pw",
        );
        let mut lids = Vec::new();
        for manifest in manifests {
            let aid = manifest.anchor_id().unwrap();
            let v = crate::Voucher::create_with_key(
                crate::NewVoucherData {
                    creator_profile: crate::models::profile::PublicProfile {
                        id: Some(crate::test_utils::ACTORS.alice.identity.user_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: crate::models::voucher::ValueDefinition {
                        unit: std_def.immutable.blueprint.unit.clone(),
                        amount: "10.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    non_redeemable_test_voucher: true,
                    layer2_anchor: Some(aid),
                    ..Default::default()
                },
                std_def,
                std_hash,
                &crate::test_utils::ACTORS.alice.signing_key,
            )
            .unwrap();
            let init_tid = v.transactions[0].t_id.clone();
            let (gen_sk, _) = crate::services::crypto::derive_ephemeral_key_pair(
                &crate::test_utils::ACTORS.alice.identity.signing_key,
                &bs58::decode(&v.voucher_nonce).into_vec().unwrap(),
                "genesis",
            )
            .unwrap();
            let gen_proof =
                crate::services::l2_causality::create_output_proof(&v, &gen_sk).unwrap();
            let ds0 = crate::services::l2_gateway::derive_challenge_tag_bytes(&v.transactions[0])
                .unwrap();
            let root_sig = crate::services::l2_gateway::sign_root_mig_auth(
                creator_sk,
                &aid,
                &humoco_proto::derive_slot(&aid, &ds0),
                &crate::services::crypto::decode_bs58_fixed::<32>(
                    v.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
                    "gen",
                )
                .unwrap(),
            );
            let lid = crate::Wallet::calculate_local_instance_id(
                &v,
                &crate::test_utils::ACTORS.alice.identity.user_id,
            )
            .unwrap();
            let w = alice.get_wallet_mut().unwrap();
            w.profile
                .l2_anchor_manifests
                .insert(hex::encode(aid), manifest.clone());
            w.profile
                .l2_causal_outputs
                .insert(init_tid.clone(), gen_proof);
            w.profile
                .l2_root_mig_sigs
                .insert(init_tid, hex::encode(root_sig));
            w.add_voucher_instance(
                lid.clone(),
                v,
                crate::wallet::instance::VoucherStatus::Active,
            );
            lids.push(lid);
        }
        alice.flush_wallet_and_seal_for_test(Some("pw")).unwrap();
        let bundle = alice
            .create_transfer_bundle(
                crate::wallet::MultiTransferRequest::new(
                    bob_id.to_string(),
                    lids.into_iter()
                        .map(|lid| crate::wallet::SourceTransfer {
                            local_instance_id: lid,
                            amount_to_send: "10.00".into(),
                        })
                        .collect(),
                ),
                stds,
                None,
                Some("pw"),
            )
            .unwrap()
            .bundle_bytes;
        (dir, alice, bundle)
    }

    #[test]
    fn f10a_receive_bundle_unions_extra_excluded_pubs_across_vouchers() {
        use ed25519_dalek::SigningKey;
        use humoco_proto::encode_quarter;

        let dir_b = tempfile::tempdir().unwrap();
        let (mut bob, _bob_id) = crate::test_utils::setup_service_with_profile(
            dir_b.path(),
            &crate::test_utils::ACTORS.bob,
            "Bob",
            "pw",
        );
        let creator_sk = SigningKey::from_bytes(&[0x51; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x52; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x53; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x54; 32]);
        let q = encode_quarter(2035, 4).unwrap();
        let manifest = mk_test_manifest(
            &creator_sk,
            &[(&s1_sk, 1), (&s2_sk, 2), (&s3_sk, 3)],
            2,
            1_760_000_000_000,
            q,
        );
        let aid = manifest.anchor_id().unwrap();
        let (std_def, std_hash) = crate::test_utils::create_custom_standard(
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            |_| {},
        );
        let stds = HashMap::from([(
            std_def.immutable.identity.uuid.clone(),
            toml::to_string(&std_def).unwrap(),
        )]);
        let (bob_uid, bob_identity) = bob
            .with_wallet_and_identity(|w, id| (w.profile.user_id.clone(), id.clone()))
            .unwrap();
        let (_dir_a, _alice, bundle) = create_two_voucher_anchored_bundle(
            [&manifest, &manifest],
            &creator_sk,
            &bob_uid,
            &stds,
            &std_def,
            &std_hash,
        );
        let opened =
            crate::services::bundle_processor::open_and_verify_bundle(&bob_identity, &bundle)
                .unwrap();

        let nonce = [0x61; 32];
        let mk_receipts_for_v = |v: &crate::Voucher, signers: &[&SigningKey]| {
            let init_sig = opened.root_mig_sig_for(&v.transactions[0].t_id);
            let hops = crate::services::l2_gateway::compute_voucher_expected_hop_locks(
                v,
                &opened.causal_outputs,
                init_sig,
            )
            .unwrap();
            hops.into_iter()
                .flat_map(|h| {
                    signers.iter().map(move |sk| {
                        mk_test_receipt(
                            sk,
                            &aid,
                            h.slot,
                            h.child_lock,
                            h.expected_entry_hash,
                            q,
                            1,
                            nonce,
                        )
                    })
                })
                .collect::<Vec<_>>()
        };

        let (v1, v2) = (&opened.vouchers[0], &opened.vouchers[1]);
        let (v1_rs, v2_rs) = (
            mk_receipts_for_v(v1, &[&s1_sk, &s2_sk]),
            mk_receipts_for_v(v2, &[&s2_sk, &s3_sk]),
        );
        let base_trusted = vec![
            s1_sk.verifying_key().to_bytes(),
            s2_sk.verifying_key().to_bytes(),
            s3_sk.verifying_key().to_bytes(),
        ];
        let excl_s1 = vec![s1_sk.verifying_key().to_bytes()];
        let green = vec![
            crate::ReceiveGreenCheckout {
                voucher_init_t_id: &v1.transactions[0].t_id,
                voucher_tip_t_id: &v1.transactions.last().unwrap().t_id,
                manifest: &manifest,
                expected_recipient_nonce: &nonce,
                receipts: &v1_rs,
                base_trusted_servers: &base_trusted,
                independently_pinned_creator_keys: &base_trusted,
                trusted_guarantor_ids: &[],
                extra_excluded_pubs: &[],
            },
            crate::ReceiveGreenCheckout {
                voucher_init_t_id: &v2.transactions[0].t_id,
                voucher_tip_t_id: &v2.transactions.last().unwrap().t_id,
                manifest: &manifest,
                expected_recipient_nonce: &nonce,
                receipts: &v2_rs,
                base_trusted_servers: &base_trusted,
                independently_pinned_creator_keys: &base_trusted,
                trusted_guarantor_ids: &[],
                extra_excluded_pubs: &excl_s1,
            },
        ];

        bob.receive_bundle_with_companions(
            &bundle,
            &stds,
            None,
            Some("pw"),
            false,
            Some(&crate::ReceiveL2Evidence {
                quorum_certificates: &[],
                competing_entries: &[],
                green_checkouts: &green,
                outgoing_slot_states: &[],
            }),
            |_, _| Ok(Vec::new()),
        )
        .unwrap();

        bob.with_wallet(|w| {
            assert!(
                !w.profile
                    .l2_finalized_hops
                    .contains_key(&v1.transactions[0].t_id)
            );
            assert!(
                w.profile
                    .l2_finalized_hops
                    .contains_key(&v2.transactions[0].t_id)
            );
        })
        .unwrap();
    }

    struct F2Fixture {
        _dir_a: tempfile::TempDir,
        manifest_a: humoco_proto::AnchorManifest,
        manifest_b: humoco_proto::AnchorManifest,
        stds: HashMap<String, String>,
        bundle: Vec<u8>,
        v1_init_tid: String,
        v1_tip_tid: String,
        v2_init_tid: String,
        v2_tip_tid: String,
        v1_rs_clean: Vec<humoco_proto::LockReceipt>,
        v1_rs_equiv: Vec<humoco_proto::LockReceipt>,
        v2_rs: Vec<humoco_proto::LockReceipt>,
        s1_pk: [u8; 32],
        nonce: [u8; 32],
    }

    fn build_f2_two_anchor_fixture() -> F2Fixture {
        use ed25519_dalek::SigningKey;
        use humoco_proto::encode_quarter;

        let creator_sk = SigningKey::from_bytes(&[0x71; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x72; 32]);
        let s1_pk = s1_sk.verifying_key().to_bytes();
        let q = encode_quarter(2035, 4).unwrap();
        let manifest_a = mk_test_manifest(&creator_sk, &[(&s1_sk, 1)], 1, 1_760_000_000_000, q);
        let manifest_b = mk_test_manifest(&creator_sk, &[(&s1_sk, 1)], 1, 1_760_000_001_000, q);
        let aid_a = manifest_a.anchor_id().unwrap();
        let aid_b = manifest_b.anchor_id().unwrap();
        assert_ne!(aid_a, aid_b);

        let (std_def, std_hash) = crate::test_utils::create_custom_standard(
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            |_| {},
        );
        let stds = HashMap::from([(
            std_def.immutable.identity.uuid.clone(),
            toml::to_string(&std_def).unwrap(),
        )]);
        let dir_bob_id = tempfile::tempdir().unwrap();
        let (bob_id_svc, _) = crate::test_utils::setup_service_with_profile(
            dir_bob_id.path(),
            &crate::test_utils::ACTORS.bob,
            "BobF2",
            "pw",
        );
        let (bob_uid, bob_identity) = bob_id_svc
            .with_wallet_and_identity(|w, id| (w.profile.user_id.clone(), id.clone()))
            .unwrap();
        drop(bob_id_svc);
        drop(dir_bob_id);
        let (dir_a, _alice, bundle) = create_two_voucher_anchored_bundle(
            [&manifest_a, &manifest_b],
            &creator_sk,
            &bob_uid,
            &stds,
            &std_def,
            &std_hash,
        );
        let opened =
            crate::services::bundle_processor::open_and_verify_bundle(&bob_identity, &bundle)
                .unwrap();

        let nonce = [0x81; 32];
        let mk_v_receipts = |v: &crate::Voucher, aid: &[u8; 32]| {
            let init_sig = opened.root_mig_sig_for(&v.transactions[0].t_id);
            crate::services::l2_gateway::compute_voucher_expected_hop_locks(
                v,
                &opened.causal_outputs,
                init_sig,
            )
            .unwrap()
            .into_iter()
            .enumerate()
            .map(|(i, h)| {
                mk_test_receipt(
                    &s1_sk,
                    aid,
                    h.slot,
                    h.child_lock,
                    h.expected_entry_hash,
                    q,
                    (i + 1) as u64,
                    nonce,
                )
            })
            .collect::<Vec<_>>()
        };

        let (v1, v2) = (&opened.vouchers[0], &opened.vouchers[1]);
        let v1_rs_clean = mk_v_receipts(v1, &aid_a);
        let mut v1_rs_equiv = v1_rs_clean.clone();
        // Conflicting receipts signed by S1 on another slot in anchor_A's bucket.
        v1_rs_equiv.push(mk_test_receipt(
            &s1_sk, &aid_a, [0xDD; 32], [0xE1; 32], [0xE1; 32], q, 90, nonce,
        ));
        v1_rs_equiv.push(mk_test_receipt(
            &s1_sk, &aid_a, [0xDD; 32], [0xE2; 32], [0xE2; 32], q, 91, nonce,
        ));
        let v2_rs = mk_v_receipts(v2, &aid_b);
        F2Fixture {
            _dir_a: dir_a,
            manifest_a,
            manifest_b,
            stds,
            bundle,
            v1_init_tid: v1.transactions[0].t_id.clone(),
            v1_tip_tid: v1.transactions.last().unwrap().t_id.clone(),
            v2_init_tid: v2.transactions[0].t_id.clone(),
            v2_tip_tid: v2.transactions.last().unwrap().t_id.clone(),
            v1_rs_clean,
            v1_rs_equiv,
            v2_rs,
            s1_pk,
            nonce,
        }
    }

    fn receive_f2_fixture(fx: &F2Fixture, v1_receipts: &[humoco_proto::LockReceipt]) -> bool {
        let dir_b = tempfile::tempdir().unwrap();
        let (mut bob, _) = crate::test_utils::setup_service_with_profile(
            dir_b.path(),
            &crate::test_utils::ACTORS.bob,
            "BobF2",
            "pw",
        );
        let base_trusted = vec![fx.s1_pk];
        let green = vec![
            crate::ReceiveGreenCheckout {
                voucher_init_t_id: &fx.v1_init_tid,
                voucher_tip_t_id: &fx.v1_tip_tid,
                manifest: &fx.manifest_a,
                expected_recipient_nonce: &fx.nonce,
                receipts: v1_receipts,
                base_trusted_servers: &base_trusted,
                independently_pinned_creator_keys: &base_trusted,
                trusted_guarantor_ids: &[],
                extra_excluded_pubs: &[],
            },
            crate::ReceiveGreenCheckout {
                voucher_init_t_id: &fx.v2_init_tid,
                voucher_tip_t_id: &fx.v2_tip_tid,
                manifest: &fx.manifest_b,
                expected_recipient_nonce: &fx.nonce,
                receipts: &fx.v2_rs,
                base_trusted_servers: &base_trusted,
                independently_pinned_creator_keys: &base_trusted,
                trusted_guarantor_ids: &[],
                extra_excluded_pubs: &[],
            },
        ];
        bob.receive_bundle_with_companions(
            &fx.bundle,
            &fx.stds,
            None,
            Some("pw"),
            false,
            Some(&crate::ReceiveL2Evidence {
                quorum_certificates: &[],
                competing_entries: &[],
                green_checkouts: &green,
                outgoing_slot_states: &[],
            }),
            |_, _| Ok(Vec::new()),
        )
        .unwrap();
        bob.with_wallet(|w| w.profile.l2_finalized_hops.contains_key(&fx.v2_init_tid))
            .unwrap()
    }

    #[test]
    fn review_f2_in_bundle_equivocation_on_anchor_a_blocks_green_promotion_on_anchor_b() {
        let fx = build_f2_two_anchor_fixture();
        assert!(
            receive_f2_fixture(&fx, &fx.v1_rs_clean),
            "positive control: clean S1 must promote Pool-2 finality on anchor_B"
        );
        assert!(
            !receive_f2_fixture(&fx, &fx.v1_rs_equiv),
            "Finding 2: in-bundle equivocation on anchor_A must block S1 Pool-2 promotion on anchor_B"
        );
    }
}
