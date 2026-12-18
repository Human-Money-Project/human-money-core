use super::sanitize_display_name;
use crate::archive::FileVoucherArchive;
use crate::error::{ValidationError, VoucherCoreError};
use crate::models::profile::{TransactionBundle, TransactionDirection, UserIdentity};
use crate::models::secure_container::{PayloadType, SecureContainer};
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::voucher_validation::{StandardRegistry, ValidationPipeline};
use crate::services::{bundle_processor, conflict_manager};
use crate::wallet::Wallet;
use crate::wallet::instance::VoucherStatus;
use crate::wallet::types::ProcessBundleResult;
use std::collections::HashMap;

struct StagedBundleL2Sidecars {
    causal_outputs: std::collections::BTreeMap<String, humoco_proto::CausalOutputProof>,
    manifests: std::collections::BTreeMap<String, crate::models::layer2_api::AnchorManifest>,
    tickets: std::collections::BTreeMap<String, Vec<humoco_proto::GenesisTicket>>,
    rms: std::collections::BTreeMap<String, String>,
    qcs: std::collections::BTreeMap<String, ([u8; 32], Vec<humoco_proto::QuorumCertificate>)>,
    tainted_finalized_slots: Vec<(String, String)>,
}

impl Wallet {
    /// Processes a serialized `SecureContainer` containing a `TransactionBundle`.
    ///
    /// SECURITY (HMSEC-SA04-04): Receiving a bundle must be an all-or-nothing
    /// operation. The ingestion loop below commits voucher instances
    /// incrementally; if a LATER member of the bundle fails validation
    /// (unknown standard UUID, standard violation, undecryptable privacy
    /// guard), the already-committed members would otherwise persist as
    /// phantom vouchers while the Layer-1 replay gate (`bundle_meta_store`)
    /// and the event log never learn about them. Mirroring the send path's
    /// temporary-wallet transactional pattern, we snapshot the wallet before
    /// any mutation and roll back completely when processing returns `Err`.
    pub fn process_encrypted_transaction_bundle(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        archive: Option<&FileVoucherArchive>,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
    ) -> Result<ProcessBundleResult, VoucherCoreError> {
        // Transactional approach (see HMSEC-SA04-04): operate on a snapshot so
        // every error path below restores the exact pre-processing state.
        let rollback_snapshot = self.clone();
        match self.process_encrypted_transaction_bundle_inner(
            identity,
            container_bytes,
            archive,
            standard_definitions,
        ) {
            Ok(result) => Ok(result),
            Err(err) => {
                *self = rollback_snapshot;
                Err(err)
            }
        }
    }

    /// Inner implementation of [`Wallet::process_encrypted_transaction_bundle`]
    /// running on `&mut self`; wrapped for atomic rollback by the public method.
    /// Uses [`StandardRegistry`] + [`ValidationPipeline`] for the linear 4-step
    /// audited validation, reusing the single `open_and_verify_bundle` result.
    fn process_encrypted_transaction_bundle_inner(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        archive: Option<&FileVoucherArchive>,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
    ) -> Result<ProcessBundleResult, VoucherCoreError> {
        // Build registry from definitions, verifying UUIDs, invariants & signatures once per standard.
        let registry = StandardRegistry::from_definitions(standard_definitions)?;
        self.process_bundle_with_registry_inner(
            identity,
            container_bytes,
            archive,
            &registry,
            None,
            0,
            false,
        )
    }

    pub(crate) fn classify_detached_signature_status(
        previous_status: &VoucherStatus,
        validation_result: Result<(), VoucherCoreError>,
    ) -> Result<VoucherStatus, VoucherCoreError> {
        let new_status = match validation_result {
            Ok(_) => VoucherStatus::Active,
            Err(err) if matches!(previous_status, VoucherStatus::Active) => return Err(err),
            Err(
                err @ VoucherCoreError::Validation(ValidationError::StandardUuidMismatch { .. }),
            )
            | Err(err @ VoucherCoreError::Standard(_)) => return Err(err),
            Err(VoucherCoreError::Validation(
                ref validation_err @ ValidationError::CountOutOfBounds { found, min, .. },
            )) if found < (min as usize) => {
                let reasons = vec![crate::ValidationFailureReason::RequiredSignatureMissing {
                    role_description: validation_err.to_string(),
                }];
                VoucherStatus::Incomplete { reasons }
            }
            Err(VoucherCoreError::Validation(ValidationError::BusinessRuleViolated(message))) => {
                let reasons = vec![crate::ValidationFailureReason::BusinessRule { message }];
                VoucherStatus::Incomplete { reasons }
            }
            Err(fatal_error) => return Err(fatal_error),
        };

        // SECURITY (AUDIT-W4-WC-003): only Active or Incomplete vouchers owned/completed by
        // this wallet may transition status upon detached-signature attachment.
        Ok(
            if matches!(
                previous_status,
                VoucherStatus::Active | VoucherStatus::Incomplete { .. }
            ) {
                new_status
            } else {
                previous_status.clone()
            },
        )
    }

    fn handle_detached_signature_ingress(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        registry: &StandardRegistry,
    ) -> Result<ProcessBundleResult, VoucherCoreError> {
        let updated_instance_id =
            self.process_and_attach_signature(identity, container_bytes, None)?;
        let instance = self
            .voucher_store
            .vouchers
            .get(&updated_instance_id)
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(updated_instance_id.clone()))?;
        let previous_status = instance.status.clone();
        let standard_uuid = instance.voucher.voucher_standard.uuid.clone();
        let standard_def = registry.get(&standard_uuid).ok_or_else(|| {
            crate::Error::Wallet(crate::error::WalletError::StandardNotFound {
                uuid: standard_uuid,
            })
        })?;

        let validation_result =
            crate::services::voucher_validation::validate_voucher_against_standard(
                &instance.voucher,
                standard_def,
            );
        let final_status =
            Self::classify_detached_signature_status(&previous_status, validation_result)?;

        self.update_voucher_status(&updated_instance_id, final_status.clone());
        if matches!(final_status, VoucherStatus::Active) {
            self.scan_and_rebuild_fingerprints()?;
        }

        Ok(ProcessBundleResult::default())
    }

    fn stage_validated_l2_sidecars(
        &self,
        bundle: &TransactionBundle,
        extra_l2_qcs: &[humoco_proto::QuorumCertificate],
    ) -> Result<StagedBundleL2Sidecars, VoucherCoreError> {
        // Sidecars are optional for legacy offline deeds. Supplied sidecars
        // must match the actual immutable L1 transaction, not just an owner claim.
        let tx_count: usize = bundle.vouchers.iter().map(|v| v.transactions.len()).sum();
        if bundle.causal_outputs.len() > tx_count {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation("excess output sidecars".into()),
            ));
        }
        if !bundle.causal_outputs.is_empty() {
            let mut tx_lookup: HashMap<&str, usize> = HashMap::with_capacity(tx_count);
            for (v_idx, v) in bundle.vouchers.iter().enumerate() {
                for tx in &v.transactions {
                    tx_lookup.entry(tx.t_id.as_str()).or_insert(v_idx);
                }
            }
            let mut causal_indices: Vec<
                Option<crate::services::l2_causality::VoucherCausalIndex<'_>>,
            > = (0..bundle.vouchers.len()).map(|_| None).collect();
            for (id, proof) in &bundle.causal_outputs {
                let Some(&v_idx) = tx_lookup.get(id.as_str()) else {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::SecurityViolation(
                            "unknown output sidecar".into(),
                        ),
                    ));
                };
                if causal_indices[v_idx].is_none() {
                    causal_indices[v_idx] =
                        Some(crate::services::l2_causality::VoucherCausalIndex::new(
                            &bundle.vouchers[v_idx],
                        )?);
                }
                let index = causal_indices[v_idx].as_ref().unwrap();
                if !index.validate_output_proof_by_id(id, proof)? {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::SecurityViolation(
                            "unknown output sidecar".into(),
                        ),
                    ));
                }
            }
        }
        if bundle.vouchers.is_empty()
            && (!bundle.anchor_manifests.is_empty()
                || !bundle.genesis_tickets.is_empty()
                || !bundle.root_mig_sigs.is_empty()
                || !bundle.quorum_certificates.is_empty())
        {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(
                    "empty voucher bundle must not carry L2 voucher sidecars".into(),
                ),
            ));
        }
        // Validate L2 sidecars in local staging BEFORE any mutation of `self.profile`.
        let causal_outputs = bundle.causal_outputs.clone();
        let mut manifests = std::collections::BTreeMap::new();
        let mut tickets: std::collections::BTreeMap<String, Vec<humoco_proto::GenesisTicket>> =
            std::collections::BTreeMap::new();
        let mut rms = std::collections::BTreeMap::new();
        let mut qcs: std::collections::BTreeMap<
            String,
            ([u8; 32], Vec<humoco_proto::QuorumCertificate>),
        > = std::collections::BTreeMap::new();
        let mut tainted_finalized_slots: Vec<(String, String)> = Vec::new();

        let mut effective_manifests: std::collections::BTreeMap<
            [u8; 32],
            std::borrow::Cow<'_, humoco_proto::AnchorManifest>,
        > = std::collections::BTreeMap::new();

        for (anchor_key, manifest) in &bundle.anchor_manifests {
            let expected_anchor = manifest.effective_anchor_id().map_err(|e| {
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    format!("invalid AnchorManifest in bundle: {e}"),
                ))
            })?;
            manifest.verify_anchor_id(&expected_anchor).map_err(|e| {
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    format!("invalid AnchorManifest migration chain in bundle: {e}"),
                ))
            })?;
            let anchor_hex = hex::encode(expected_anchor);
            if anchor_key != &anchor_hex {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::SecurityViolation(
                        "bundle AnchorManifest map key mismatches effective_anchor_id".into(),
                    ),
                ));
            }
            let matches_voucher = bundle
                .vouchers
                .iter()
                .any(|v| v.layer2_anchor == Some(expected_anchor));
            if !matches_voucher {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::SecurityViolation(
                        "bundle AnchorManifest effective_anchor_id mismatches voucher.layer2_anchor"
                            .into(),
                    ),
                ));
            }
            let effective_manifest = match humoco_proto::AnchorManifest::merge_verified_pair(
                &expected_anchor,
                self.profile.l2_anchor_manifests.get(&anchor_hex),
                Some(manifest),
            ) {
                Ok(Some(merged)) => {
                    if self.profile.l2_anchor_manifests.get(&anchor_hex) == Some(&merged) {
                        std::borrow::Cow::Owned(merged)
                    } else {
                        manifests.insert(anchor_hex.clone(), merged.clone());
                        std::borrow::Cow::Owned(merged)
                    }
                }
                Ok(None) => unreachable!("manifest argument is Some"),
                Err(reason) => {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::SecurityViolation(format!(
                            "conflicting AnchorManifest for anchor {}: {reason}",
                            anchor_hex
                        )),
                    ));
                }
            };
            effective_manifests.insert(expected_anchor, effective_manifest);
        }

        // Resolve cached manifests from local profile for anchored vouchers whose bundles omitted
        // `bundle.anchor_manifests` (e.g. second-time recipient or split-change transfer).
        for v in &bundle.vouchers {
            if let Some(expected_anchor) = v.layer2_anchor
                && !effective_manifests.contains_key(&expected_anchor)
            {
                let anchor_hex = hex::encode(expected_anchor);
                if let Some(existing) = self.profile.l2_anchor_manifests.get(&anchor_hex) {
                    existing.verify_anchor_id(&expected_anchor).map_err(|e| {
                        VoucherCoreError::Validation(
                            crate::error::ValidationError::SecurityViolation(format!(
                                "invalid cached AnchorManifest migration chain in wallet: {e}"
                            )),
                        )
                    })?;
                    effective_manifests
                        .insert(expected_anchor, std::borrow::Cow::Borrowed(existing));
                }
            }
        }

        // Reject L2 sidecars carried by purely offline (N=0) bundles, while gracefully skipping
        // L2 sidecar staging (without persisting unverified records) when an anchored voucher's
        // manifest is absent from both bundle and wallet cache (preserves offline L1 receive).
        if !bundle.vouchers.is_empty()
            && bundle.vouchers.iter().all(|v| v.layer2_anchor.is_none())
            && (!bundle.genesis_tickets.is_empty()
                || !bundle.root_mig_sigs.is_empty()
                || !bundle.quorum_certificates.is_empty())
        {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(
                    "offline (N=0) voucher bundle must not carry L2 voucher sidecars".into(),
                ),
            ));
        }

        for (expected_anchor, effective_manifest) in &effective_manifests {
            let anchor_hex = hex::encode(expected_anchor);
            let allowed_root_slots: Vec<[u8; 32]> = bundle
                .vouchers
                .iter()
                .filter(|v| v.layer2_anchor == Some(*expected_anchor))
                .filter_map(|v| crate::services::l2_gateway::voucher_root_slot(v, expected_anchor))
                .collect();
            let valid_tickets: Vec<humoco_proto::GenesisTicket> = bundle
                .genesis_tickets
                .iter()
                .filter(|t| {
                    crate::services::l2_gateway::is_valid_genesis_ticket_for_manifest_and_slots(
                        t,
                        expected_anchor,
                        effective_manifest,
                        &allowed_root_slots,
                    )
                })
                .cloned()
                .collect();
            if !valid_tickets.is_empty() {
                tickets.insert(anchor_hex, valid_tickets);
            }

            for anchored_v in bundle
                .vouchers
                .iter()
                .filter(|v| v.layer2_anchor == Some(*expected_anchor))
            {
                if let Some(init) = anchored_v.transactions.first()
                    && let Some(rms_sig) = bundle.root_mig_sig_for(&init.t_id)
                    && let (Ok(slot_ds), Ok(sender_pub)) = (
                        crate::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id"),
                        init.sender_ephemeral_pub
                            .as_deref()
                            .ok_or(crate::Error::Wallet(
                                crate::error::WalletError::MissingSenderEphemeralPub,
                            ))
                            .and_then(|s| {
                                crate::services::crypto::decode_bs58_fixed::<32>(
                                    s,
                                    "init.sender_ephemeral_pub",
                                )
                            }),
                    )
                {
                    let root_slot = humoco_proto::derive_slot(expected_anchor, &slot_ds);
                    if humoco_proto::verify_root_mig_auth(
                        expected_anchor,
                        &root_slot,
                        &sender_pub,
                        &effective_manifest.authority.creator_mig_pub,
                        &rms_sig,
                    ) {
                        rms.insert(init.t_id.clone(), hex::encode(rms_sig));
                    }
                }
            }

            if !bundle.quorum_certificates.is_empty() || !extra_l2_qcs.is_empty() {
                let mut per_voucher_slots: Vec<(&str, std::collections::HashSet<[u8; 32]>)> =
                    Vec::new();
                let mut anchor_slots: std::collections::HashSet<[u8; 32]> =
                    std::collections::HashSet::new();
                for v in &bundle.vouchers {
                    if v.layer2_anchor == Some(*expected_anchor)
                        && let Some(init) = v.transactions.first()
                    {
                        let voucher_slots: std::collections::HashSet<[u8; 32]> = v
                            .transactions
                            .iter()
                            .filter_map(|tx| {
                                crate::services::l2_gateway::derive_challenge_tag_bytes(tx)
                                    .ok()
                                    .map(|ds| humoco_proto::derive_slot(expected_anchor, &ds))
                            })
                            .collect();
                        anchor_slots.extend(voucher_slots.iter().copied());
                        per_voucher_slots.push((init.t_id.as_str(), voucher_slots));
                    }
                }
                if !anchor_slots.is_empty() {
                    let verified_qcs: Vec<humoco_proto::QuorumCertificate> = bundle
                        .quorum_certificates
                        .iter()
                        .chain(extra_l2_qcs.iter())
                        .filter(|qc| {
                            anchor_slots.contains(&qc.slot)
                                && qc
                                    .verify_for_historical_revision(
                                        effective_manifest,
                                        expected_anchor,
                                    )
                                    .is_ok()
                        })
                        .cloned()
                        .collect();
                    if !verified_qcs.is_empty() {
                        for (init_t_id, voucher_slots) in per_voucher_slots {
                            let existing_stored = self
                                .profile
                                .l2_quorum_certificates
                                .get(init_t_id)
                                .cloned()
                                .unwrap_or_default();
                            let entry = qcs
                                .entry(init_t_id.to_string())
                                .or_insert_with(|| (*expected_anchor, existing_stored));
                            if let Err(err) =
                                crate::services::l2_gateway::merge_preverified_quorum_certificates(
                                    &mut entry.1,
                                    &verified_qcs,
                                    effective_manifest,
                                    expected_anchor,
                                    Some(&voucher_slots),
                                    usize::MAX,
                                )
                            {
                                log::warn!(
                                    "stage_validated_l2_sidecars: rejecting equivocating QC for init_t_id={}: {:?}",
                                    init_t_id,
                                    err
                                );
                                qcs.remove(init_t_id);
                                for qc in &verified_qcs {
                                    if voucher_slots.contains(&qc.slot) {
                                        tainted_finalized_slots
                                            .push((init_t_id.to_string(), hex::encode(qc.slot)));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        Ok(StagedBundleL2Sidecars {
            causal_outputs,
            manifests,
            tickets,
            rms,
            qcs,
            tainted_finalized_slots,
        })
    }

    fn verify_bundle_ingress_gates(
        &self,
        bundle: &TransactionBundle,
        identity: &UserIdentity,
        registry: &StandardRegistry,
        epoch_start_time: Option<&str>,
        epoch: u32,
        force_accept: bool,
    ) -> Result<(), VoucherCoreError> {
        // --- LAYER 0: BUNDLE-RECIPIENT CHECK ---
        // Prevents a wallet from accepting a bundle explicitly addressed to another
        // recipient identity.
        if bundle.recipient_id != identity.user_id
            && bundle.recipient_id != crate::models::voucher::ANONYMOUS_ID
        {
            return Err(VoucherCoreError::BundleRecipientMismatch {
                expected: identity.user_id.clone(),
                found: bundle.recipient_id.clone(),
            });
        }

        // --- LAYER 1: BUNDLE-ID REPLAY PROTECTION ---
        // Immediately rejects an identical bundle that has already been processed.
        if self
            .bundle_meta_store
            .history
            .contains_key(&bundle.bundle_id)
        {
            return Err(VoucherCoreError::BundleAlreadyProcessed {
                bundle_id: bundle.bundle_id.clone(),
            });
        }

        // --- WEB OF TRUST: KNOWN OFFENDER BLOCKING (Paket 6 / #20b-(i)) ---
        // Reject bundles where the sender or any voucher creator is classified as a
        // KnownOffender in the local proof store. Only an explicit `local_override` on
        // the stored proof lifts this block (`force_accept` handles epoch recovery only).
        {
            use crate::models::conflict::TrustStatus;
            if let TrustStatus::KnownOffender(proof_id) = self.check_reputation(&bundle.sender_id) {
                return Err(VoucherCoreError::KnownOffenderTransactionBlocked {
                    id: bundle.sender_id.clone(),
                    proof_id,
                });
            }

            // DESIGN INTENT (not a vulnerability): Secondary guarantors' WoT status is evaluated in
            // the UI/trust layer rather than hard-blocking here: offline acceptance uses "Trust people,
            // verify math" — hard blocks apply only to crypto failures, upstream equivocations, or
            // KnownOffender direct sender/creator.
            for voucher in &bundle.vouchers {
                if !voucher.is_incoming_guarantor_claim_for(&identity.user_id, &bundle.sender_id)
                    && let Some(creator_id) = &voucher.creator_profile.id
                    && let TrustStatus::KnownOffender(proof_id) = self.check_reputation(creator_id)
                {
                    return Err(VoucherCoreError::KnownOffenderTransactionBlocked {
                        id: creator_id.clone(),
                        proof_id,
                    });
                }
            }
        }

        // --- LINEAR VALIDATION PIPELINE (Phase 1) ---
        // Centralized 4-step audited validation reusing the single decrypted bundle
        // and the cached registry (no repeated TOML parsing, no repeated standard
        // signature verification per uuid, no second bundle decryption).
        ValidationPipeline::validate_incoming_bundle(
            bundle,
            identity,
            registry,
            epoch_start_time,
            epoch,
            force_accept,
        )?;

        // --- LAYER 2: FINGERPRINT REPLAY PROTECTION ---
        // Rejects a NEW bundle containing vouchers whose latest transaction
        // (fingerprint) is already known. Prevents modified replay attacks.
        self.check_bundle_fingerprints_against_history(&bundle.vouchers)?;

        Ok(())
    }

    fn commit_staged_l2_sidecars(
        &mut self,
        staged: StagedBundleL2Sidecars,
    ) -> Result<std::collections::HashSet<(String, String)>, VoucherCoreError> {
        let mut tainted_slots = std::collections::HashSet::new();
        self.profile.l2_causal_outputs.extend(staged.causal_outputs);
        for (anchor_hex, manifest) in staged.manifests {
            if let Ok(anchor_bytes) = hex::decode(&anchor_hex)
                && let Ok(anchor_id) = <[u8; 32]>::try_from(anchor_bytes.as_slice())
            {
                self.propagate_l2_anchor_manifest(anchor_id, manifest)?;
            } else {
                self.profile
                    .l2_anchor_manifests
                    .insert(anchor_hex, manifest);
            }
        }
        for (anchor_hex, tickets) in staged.tickets {
            let entry = self
                .profile
                .l2_genesis_tickets
                .entry(anchor_hex)
                .or_default();
            for ticket in tickets {
                if let Some(existing) = entry.iter_mut().find(|e| {
                    e.anchor_id == ticket.anchor_id
                        && e.lock_pub == ticket.lock_pub
                        && e.bound_root_slot == ticket.bound_root_slot
                }) {
                    if ticket.issued_at >= existing.issued_at {
                        *existing = ticket;
                    }
                } else {
                    entry.push(ticket);
                }
            }
        }
        for (init_t_id, sig_hex) in staged.rms {
            self.profile.l2_root_mig_sigs.insert(init_t_id, sig_hex);
        }
        for (init_t_id, slot_hex) in staged.tainted_finalized_slots {
            if let Some(map) = self.profile.l2_finalized_hops.get_mut(&init_t_id) {
                map.remove(&slot_hex);
            }
            tainted_slots.insert((init_t_id, slot_hex));
        }
        for (init_t_id, (aid, qcs)) in staged.qcs {
            let anchor_hex = hex::encode(aid);
            if let Some(manifest) = self.profile.l2_anchor_manifests.get(&anchor_hex).cloned()
                && let Err(err) = self.merge_and_prune_l2_qcs(&init_t_id, &qcs, &manifest, &aid)
            {
                log::warn!(
                    "commit_staged_l2_sidecars: equivocation or error merging QCs for init_t_id={}: {:?}",
                    init_t_id,
                    err
                );
                for qc in &qcs {
                    let slot_hex = hex::encode(qc.slot);
                    if let Some(map) = self.profile.l2_finalized_hops.get_mut(&init_t_id) {
                        map.remove(&slot_hex);
                    }
                    tainted_slots.insert((init_t_id.clone(), slot_hex));
                }
            }
        }
        Ok(tainted_slots)
    }

    fn ingest_bundle_vouchers_and_emit_received(
        &mut self,
        vouchers: Vec<crate::models::voucher::Voucher>,
        bundle_sender_id: &str,
        bundle_sender_profile_name: &Option<String>,
        identity: &UserIdentity,
        registry: &StandardRegistry,
    ) -> Result<
        (
            super::types::TransferSummary,
            Vec<String>,
            Vec<super::types::InvolvedVoucherInfo>,
        ),
        VoucherCoreError,
    > {
        let mut summary_builder = super::types::TransferSummaryBuilder::default();
        let mut involved_vouchers = Vec::new();
        let mut involved_vouchers_details = Vec::new();

        // --- INGESTION PASS (Phase 2) ---
        // Consumes the bundle's vouchers exactly once via `into_iter()`, adding them
        // to the store and building the transfer summary. Uses cached standards.
        for voucher in vouchers.into_iter() {
            // CORRECTION: The `retain` logic was removed. It was the cause of
            // failed double-spend detection, as it incorrectly removed one of the two
            // conflicting voucher instances.
            let local_id = Self::calculate_local_instance_id(&voucher, &identity.user_id)?;

            // Guard against same-t_id equivocations overwriting an existing instance
            // and never double-credit transfer_summary / TransferReceived on duplicate `local_id`.
            if self.voucher_store.vouchers.contains_key(&local_id) {
                involved_vouchers.push(local_id);
                continue;
            }
            self.add_voucher_instance(local_id.clone(), voucher.clone(), VoucherStatus::Active);

            // --- TransferSummary logic ---
            involved_vouchers.push(local_id.clone());

            let standard_uuid = &voucher.voucher_standard.uuid;
            let standard = registry.get(standard_uuid).expect(
                "Standard must have been validated and cached in registry; missing entry is a logic error",
            );

            let last_tx = voucher.transactions.last().ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::MissingTransactions)
            })?;

            let display_currency = super::format_bff_name(
                voucher
                    .nominal_value
                    .abbreviation
                    .as_deref()
                    .unwrap_or(&voucher.nominal_value.unit),
                voucher.non_redeemable_test_voucher,
            );

            // Fungible currency units are summed; non-fungible items are counted as distinct certificates.
            summary_builder.add_voucher_entry(
                standard_uuid,
                voucher.non_redeemable_test_voucher,
                display_currency,
                &last_tx.amount,
                standard.immutable.features.balances_are_summable,
            )?;

            involved_vouchers_details.push(super::types::InvolvedVoucherInfo {
                local_instance_id: local_id.clone(),
                voucher_id: voucher.voucher_id.clone(),
                standard_uuid: standard_uuid.clone(),
                standard_name: standard.immutable.identity.name.clone(),
                unit: voucher.nominal_value.unit.clone(),
                amount: last_tx.amount.clone(),
                allow_partial_transfers: standard.immutable.features.allow_partial_transfers,
                is_test_voucher: voucher.non_redeemable_test_voucher,
                display_currency: super::format_bff_name(
                    voucher
                        .nominal_value
                        .abbreviation
                        .as_deref()
                        .unwrap_or(&voucher.nominal_value.unit),
                    voucher.non_redeemable_test_voucher,
                ),
                display_standard_name: super::format_bff_name(
                    &voucher.voucher_standard.name,
                    voucher.non_redeemable_test_voucher,
                ),
                counterparty_id: Self::extract_sender_from_transaction(last_tx, identity)
                    .or_else(|| Some(bundle_sender_id.to_string())),
                counterparty_name: bundle_sender_profile_name.clone(),
            });
        }

        // [INTENTIONAL DESIGN REQUIREMENT: HOP-BY-HOP OFFLINE FORENSICS IN STEALTH MODE]
        // In Stealth Mode, the public voucher transaction chain (`voucher.transactions`) is anonymized
        // to protect user privacy against third parties and subsequent chain hops.
        // However, in decentralized offline cash, the recipient MUST record the immediate 1-hop sender
        // (`counterparty_id`) in their private, encrypted local event ledger (`TransferReceived`).
        // This hop-by-hop traceability (A -> B -> C) is the ONLY mechanism to resolve offline double-spends
        // and hold fraudsters accountable. Since this ledger is encrypted at rest (PBKDF2 + ChaCha20-Poly1305)
        // and protected by `WalletSeal`, it never leaks across the network.
        // Generate TransferReceived events for each successfully received voucher.
        for info in &involved_vouchers_details {
            let bff_data = crate::models::wallet_event::EventBffData {
                display_currency: info.display_currency.clone(),
                amount: info.amount.clone(),
                is_test_voucher: info.is_test_voucher,
                counterparty_id: info
                    .counterparty_id
                    .clone()
                    .or_else(|| Some(bundle_sender_id.to_string())),
                counterparty_name: info.counterparty_name.clone(),
            };
            self.emit_event(
                crate::models::wallet_event::WalletEventType::TransferReceived,
                &info.local_instance_id,
                &info.voucher_id,
                bff_data,
            );
        }

        Ok((
            summary_builder.build(),
            involved_vouchers,
            involved_vouchers_details,
        ))
    }

    fn run_ingress_conflict_detection_and_quarantine(
        &mut self,
        identity: &UserIdentity,
        archive: Option<&FileVoucherArchive>,
        involved_vouchers: &[String],
        delta: &crate::wallet::conflicts::ReceivedFingerprintDelta,
    ) -> Result<crate::wallet::DoubleSpendCheckResult, VoucherCoreError> {
        let check_result = conflict_manager::check_for_double_spend(
            &self.own_fingerprints,
            &self.known_fingerprints,
            &self.proof_store,
        );

        // Collect all conflicts (both verifiable and warnings) for processing.
        let mut all_conflicts = check_result.verifiable_conflicts.clone();
        for (hash, fps) in &check_result.unverifiable_warnings {
            all_conflicts.insert(hash.clone(), fps.clone());
        }

        // Collect quarantine events during conflict resolution via unified helper.
        let mut quarantined_events: Vec<(
            String,
            String,
            crate::models::wallet_event::EventBffData,
        )> = Vec::new();

        for (ds_tag, fingerprints) in all_conflicts {
            let mut subgroups: std::collections::BTreeMap<
                (String, String, bool),
                Vec<crate::models::conflict::TransactionFingerprint>,
            > = std::collections::BTreeMap::new();
            for fp in fingerprints {
                subgroups
                    .entry((
                        fp.sender_ephemeral_pub.clone(),
                        fp.commitment_c.clone(),
                        fp.non_redeemable_test_voucher,
                    ))
                    .or_default()
                    .push(fp);
            }
            for ((_, _, is_test), sub_fps) in subgroups {
                let realm_key = (ds_tag.clone(), is_test);
                // #14a + #3a: Only evaluate conflicts whose `(ds_tag, is_test)` was newly introduced
                // or carried by a voucher in THIS bundle. Evicted historical Sybil proofs sitting
                // in `foreign_fingerprints` must never be resurrected on unrelated later bundles.
                if !delta.newly_added_keys.contains(&realm_key)
                    && !delta.voucher_keys.contains(&realm_key)
                {
                    continue;
                }
                if !delta.newly_added_keys.contains(&realm_key)
                    && self.proof_store.proofs.values().any(|e| {
                        e.proof.ds_tag == ds_tag && e.proof.non_redeemable_test_voucher == is_test
                    })
                {
                    continue;
                }
                if !sub_fps.iter().any(|a| {
                    sub_fps
                        .iter()
                        .any(|b| crate::services::trap_manager::fingerprints_conflict(a, b))
                }) {
                    continue;
                }
                let relayed_via_sender = (!self.has_local_conflict_touch(&ds_tag, is_test))
                    .then_some(delta.sender_id.as_str());
                let verified_proof = match self.verify_and_create_proof(identity, &sub_fps, archive)
                {
                    Ok(proof) => proof,
                    Err(e) => {
                        log::warn!(
                            "Conflict proof verification failed during transaction ingress for ds_tag={}: {:?}",
                            sub_fps.first().map(|f| f.ds_tag.as_str()).unwrap_or(""),
                            e
                        );
                        None
                    }
                };

                self.handle_conflicts_and_quarantine_with_origin(
                    &sub_fps,
                    verified_proof,
                    relayed_via_sender,
                    Some(identity),
                    &mut quarantined_events,
                );
            }
        }

        // Transition clean terminal `redeem`/`claim` vouchers to `Archived` strictly AFTER
        // conflict detection & quarantine have run, so double-spent `redeem`/`claim` items
        // stay `Quarantined` while valid re-spendable creator returns (`t_type == "transfer"`)
        // remain `Active`.
        for local_id in involved_vouchers {
            if let Some(inst) = self.voucher_store.vouchers.get(local_id)
                && matches!(inst.status, VoucherStatus::Active)
                && inst
                    .voucher
                    .transactions
                    .iter()
                    .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim")
            {
                self.update_voucher_status(local_id, VoucherStatus::Archived);
            }
        }

        // Record emitted VoucherQuarantined events into pending_events.
        for (local_id, voucher_id, bff_data) in quarantined_events {
            self.emit_event(
                crate::models::wallet_event::WalletEventType::VoucherQuarantined,
                &local_id,
                &voucher_id,
                bff_data,
            );
        }

        Ok(check_result)
    }

    // DESIGN INTENT (not a vulnerability): Crate-internal helper; every production caller wraps execution
    // in a cloned Wallet rollback snapshot (process_encrypted_transaction_bundle or TransactionOrchestrator).
    /// Registry-aware inner that performs a single `open_and_verify_bundle`
    /// and delegates to [`ValidationPipeline::validate_incoming_bundle`] for the
    /// 4-step linearized validation (reusing the decrypted bundle).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn process_bundle_with_registry_inner(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        archive: Option<&FileVoucherArchive>,
        registry: &StandardRegistry,
        epoch_start_time: Option<&str>,
        epoch: u32,
        force_accept: bool,
    ) -> Result<ProcessBundleResult, VoucherCoreError> {
        self.process_bundle_with_registry_inner_with_l2(
            identity,
            container_bytes,
            archive,
            registry,
            epoch_start_time,
            epoch,
            force_accept,
            &[],
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn process_bundle_with_registry_inner_with_l2(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        archive: Option<&FileVoucherArchive>,
        registry: &StandardRegistry,
        epoch_start_time: Option<&str>,
        epoch: u32,
        force_accept: bool,
        extra_l2_qcs: &[humoco_proto::QuorumCertificate],
        extra_finalized: Option<&super::conflicts::ExtraL2FinalizedMap>,
    ) -> Result<ProcessBundleResult, VoucherCoreError> {
        if container_bytes.len() > bundle_processor::MAX_CONTAINER_BYTES {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Container exceeds maximum allowed size ({} > {} bytes)",
                    container_bytes.len(),
                    bundle_processor::MAX_CONTAINER_BYTES
                )),
            ));
        }

        // If a signature container is received, handle it as a detached signature
        if let Ok(deserialized_container) = SecureContainer::from_json_bytes(container_bytes)
            && matches!(deserialized_container.c, PayloadType::DetachedSignature)
        {
            return self.handle_detached_signature_ingress(identity, container_bytes, registry);
        }

        let mut bundle = bundle_processor::open_and_verify_bundle(identity, container_bytes)?;

        // HMSEC-SA06-10 / HMSEC-AUDIT-W4-PRIV-701: Sanitize attacker-controlled
        // display metadata once at ingestion after bundle signature verification.
        bundle.sender_profile_name = sanitize_display_name(bundle.sender_profile_name);
        bundle.notes = sanitize_display_name(bundle.notes);

        // #18d: Run fast O(1) recipient / replay / KnownOffender / L1 gates BEFORE
        // expensive per-sidecar causal / manifest / QC verification.
        self.verify_bundle_ingress_gates(
            &bundle,
            identity,
            registry,
            epoch_start_time,
            epoch,
            force_accept,
        )?;
        let staged_sidecars = self.stage_validated_l2_sidecars(&bundle, extra_l2_qcs)?;
        if let Some(extra) = extra_finalized
            && staged_sidecars
                .tainted_finalized_slots
                .iter()
                .any(|(init_t_id, slot_hex)| {
                    extra
                        .get(init_t_id)
                        .is_some_and(|slots| slots.contains_key(slot_hex))
                })
        {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(
                    "equivocating L2 sidecar taints finalized hop".into(),
                ),
            ));
        }

        // --- LAYER 2b: PROOF-STORE UPSTREAM CONFLICT CHECK (#14c / PLAN-05) ---
        // Evaluates unresolved conflicts against both stored and newly staged Pool-2 local
        // finality so Green-verified winners are accepted while untrusted/unconfirmed hops fail.
        for voucher in &bundle.vouchers {
            self.assert_no_upstream_conflict_with(voucher, extra_finalized)?;
        }

        // Take ownership of gossip data and capture metadata before consuming `bundle.vouchers`.
        let forwarded_fingerprints = std::mem::take(&mut bundle.forwarded_fingerprints);
        let quarantine_pairs = std::mem::take(&mut bundle.quarantine_pairs);
        let received_vouchers = bundle.vouchers.clone();
        let bundle_sender_id = bundle.sender_id.clone();
        let bundle_sender_profile_name = bundle.sender_profile_name.clone();
        let header = bundle.to_header(TransactionDirection::Received);

        let (transfer_summary, involved_vouchers, involved_vouchers_details) = self
            .ingest_bundle_vouchers_and_emit_received(
                bundle.vouchers,
                &bundle_sender_id,
                &bundle_sender_profile_name,
                identity,
                registry,
            )?;

        // Commit validated L2 sidecars and Pool-2 finality after voucher ingestion so incoming
        // vouchers' frontier slots are protected and Pool-2 finality precedes conflict resolution.
        let tainted_slots = self.commit_staged_l2_sidecars(staged_sidecars)?;
        if let Some(fin_map) = extra_finalized {
            for (init_t_id, slot_map) in fin_map {
                let filtered: std::collections::BTreeMap<String, String> = slot_map
                    .iter()
                    .filter(|(slot_hex, _)| {
                        !tainted_slots.contains(&(init_t_id.clone(), (*slot_hex).clone()))
                    })
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                self.record_l2_finalized_hop_hexes(init_t_id, &filtered)?;
            }
        }

        self.bundle_meta_store.insert(header.clone());

        // NEW: Process all received fingerprints (active and implicit)
        let delta = self.process_received_fingerprints_with_delta(
            &header,
            &received_vouchers,
            &forwarded_fingerprints,
            &quarantine_pairs,
        )?;

        // Fingerprint stores are rebuilt from the VoucherStore on every change.
        // IMPORTANT: Use the Wallet method that preserves history.
        self.scan_and_rebuild_fingerprints()?;

        let check_result = self.run_ingress_conflict_detection_and_quarantine(
            identity,
            archive,
            &involved_vouchers,
            &delta,
        )?;

        Ok(ProcessBundleResult {
            header,
            check_result,
            transfer_summary,
            involved_vouchers,
            involved_vouchers_details,
            wot_sync_json: bundle.wot_sync_json,
            contact_card_json: bundle.contact_card_json,
        })
    }
}

#[cfg(test)]
mod block_3c2_tests {
    use crate::models::profile::TransactionBundleHeader;
    use crate::models::voucher::Voucher;
    use crate::test_utils::{ACTORS, make_conflicting_fingerprint_pair, setup_in_memory_wallet};
    use ed25519_dalek::SigningKey;

    fn make_minimal_unrelated_voucher(seed: u64) -> Voucher {
        let mut v = Voucher::default();
        v.voucher_id = format!("unrelated-{seed}");
        v
    }

    #[test]
    fn test_3a_foreign_relayed_pairs_route_to_relay_pool_not_direct_queue_and_3a_3b_dedup() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        let unrelated = make_minimal_unrelated_voucher(1);
        let pair_via_q = make_conflicting_fingerprint_pair(&bob.signing_key, 101, 1, 2);
        let h_bob = TransactionBundleHeader {
            sender_id: bob.user_id.clone(),
            ..Default::default()
        };
        let delta_a = wallet
            .process_received_fingerprints_with_delta(
                &h_bob,
                std::slice::from_ref(&unrelated),
                &[],
                std::slice::from_ref(&pair_via_q),
            )
            .unwrap();
        wallet
            .run_ingress_conflict_detection_and_quarantine(alice, None, &[], &delta_a)
            .unwrap();
        assert!(
            wallet.active_gossip.quarantine_direct_queue.is_empty(),
            "Relayed foreign quarantine_pairs must stay in 0.7x quarantine_relay_pool and NOT enter 3x quarantine_direct_queue"
        );
        assert_eq!(wallet.active_gossip.quarantine_relay_pool.len(), 1);

        // Case B: attacker slips two conflicting foreign fps via forwarded_fingerprints instead of quarantine_pairs.
        let pair_via_fwd = make_conflicting_fingerprint_pair(&charlie.signing_key, 102, 1, 2);
        let h_carol = TransactionBundleHeader {
            sender_id: charlie.user_id.clone(),
            ..Default::default()
        };
        let delta_b = wallet
            .process_received_fingerprints_with_delta(
                &h_carol,
                std::slice::from_ref(&unrelated),
                &pair_via_fwd,
                &[],
            )
            .unwrap();
        wallet
            .run_ingress_conflict_detection_and_quarantine(alice, None, &[], &delta_b)
            .unwrap();
        assert!(
            wallet.active_gossip.quarantine_direct_queue.is_empty(),
            "Same-bundle conflicting forwarded_fingerprints for foreign voucher must route to 0.7x relay pool, NOT 3x direct queue"
        );

        // Case C: Step 3a vs 3b dedup in gossip.rs.
        wallet.enqueue_quarantine_direct_pair(pair_via_q[0].clone(), pair_via_q[1].clone());
        let mut emitted = 0usize;
        for _ in 0..10 {
            wallet.active_gossip.quarantine_relay_pool.clear();
            wallet
                .active_gossip
                .quarantine_relay_pool
                .push_back(pair_via_q.clone());
            // Keep direct entry eligible for peer_x
            let mut w_clone = wallet.clone();
            let (_fps, selected_q) = w_clone
                .select_fingerprints_for_bundle("did:key:peer_x", std::slice::from_ref(&unrelated))
                .unwrap();
            let matching_in_bundle = selected_q
                .iter()
                .filter(|p| {
                    p[0].ds_tag == pair_via_q[0].ds_tag && p[1].ds_tag == pair_via_q[1].ds_tag
                })
                .count();
            emitted = emitted.max(matching_in_bundle);
        }
        assert_eq!(
            emitted, 1,
            "Step 3a and Step 3b must never emit duplicate quarantine pairs in the same bundle"
        );
    }

    #[test]
    fn test_3a_1000_sybil_dids_per_sender_and_witness_pool_caps() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        // 1. Seed 5 Local Witness proofs (Tier 3) & 5 Victim proofs (Tier 4).
        let mut preserved_ids = Vec::new();
        for i in 0..10u64 {
            let pair = make_conflicting_fingerprint_pair(&bob.signing_key, 1000 + i, 1, 2);
            let mut proof = wallet
                .verify_and_create_proof(alice, &pair, None)
                .unwrap()
                .unwrap();
            proof.report_timestamp = "2025-01-01T00:00:00Z".into();
            preserved_ids.push(proof.proof_id.clone());
            let role = if i < 5 {
                crate::models::conflict::ConflictRole::Victim
            } else {
                crate::models::conflict::ConflictRole::Witness
            };
            wallet
                .insert_or_merge_local_proof(
                    crate::models::conflict::ProofStoreEntry {
                        proof,
                        local_override: false,
                        local_note: None,
                        conflict_role: role,
                        origin: crate::models::conflict::ProofOrigin::Local,
                    },
                    Some(alice),
                )
                .unwrap();
        }

        // 2. Single sender floods 40 distinct Sybil offender DIDs.
        let mut sybil_offender_ids = std::collections::HashSet::new();
        let sybil_header = TransactionBundleHeader {
            sender_id: "did:key:sybil_flood_sender".into(),
            ..Default::default()
        };
        let unrelated = make_minimal_unrelated_voucher(1);
        for s in 1..=40u64 {
            let mut sk_bytes = [0u8; 32];
            sk_bytes[..8].copy_from_slice(&s.to_le_bytes());
            sk_bytes[31] = 0x11;
            let sybil_sk = SigningKey::from_bytes(&sk_bytes);
            let sybil_did =
                crate::services::crypto::create_user_id(&sybil_sk.verifying_key()).unwrap();
            sybil_offender_ids.insert(sybil_did);
            let pair = make_conflicting_fingerprint_pair(&sybil_sk, 5000 + s, 1, 2);
            let delta = wallet
                .process_received_fingerprints_with_delta(
                    &sybil_header,
                    std::slice::from_ref(&unrelated),
                    &[],
                    std::slice::from_ref(&pair),
                )
                .unwrap();
            wallet
                .run_ingress_conflict_detection_and_quarantine(alice, None, &[], &delta)
                .unwrap();
        }
        let from_single_sender = wallet
            .proof_store
            .proofs
            .values()
            .filter(|e| sybil_offender_ids.contains(&e.proof.offender_id))
            .count();
        assert!(
            from_single_sender <= 16,
            "Single sender must be capped at MAX_GOSSIP_WITNESS_PER_SENDER (16), got {from_single_sender}"
        );

        // 3. 600 distinct senders flood 1 Sybil DID each -> GossipWitness capped at 500, Tier 3/4 100% intact.
        for s in 1..=600u64 {
            let mut sk_bytes = [0u8; 32];
            sk_bytes[..8].copy_from_slice(&s.to_le_bytes());
            sk_bytes[31] = 0x22;
            let sybil_sk = SigningKey::from_bytes(&sk_bytes);
            let header = TransactionBundleHeader {
                sender_id: format!("did:key:peer_{s}"),
                ..Default::default()
            };
            let pair = make_conflicting_fingerprint_pair(&sybil_sk, 20_000 + s, 1, 2);
            let delta = wallet
                .process_received_fingerprints_with_delta(
                    &header,
                    std::slice::from_ref(&unrelated),
                    &[],
                    std::slice::from_ref(&pair),
                )
                .unwrap();
            wallet
                .run_ingress_conflict_detection_and_quarantine(alice, None, &[], &delta)
                .unwrap();
        }

        for id in &preserved_ids {
            assert!(
                wallet.proof_store.proofs.contains_key(id),
                "Tier 3/4 Local/Victim proof {id} must NEVER be evicted by GossipWitness flood"
            );
        }
        let total_witnesses = wallet.proof_store.proofs.len() - preserved_ids.len();
        assert!(
            total_witnesses <= 500,
            "GossipWitness pool must be capped at 500, got {total_witnesses}"
        );
    }
}
