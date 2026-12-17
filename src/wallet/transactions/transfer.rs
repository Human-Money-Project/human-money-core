use super::{L2TransferMode, derive_deterministic_change_key};
use crate::archive::FileVoucherArchive;
use crate::error::VoucherCoreError;
use crate::models::profile::UserIdentity;
use crate::models::voucher::Voucher;
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::conflict_manager;
use crate::wallet::Wallet;
use crate::wallet::instance::VoucherStatus;
use crate::wallet::types::{CreateBundleResult, MultiTransferRequest};
use std::collections::HashMap;

impl Wallet {
    /// Performs the state transition for ONE voucher in the wallet.
    ///
    /// This function is the core logic of the transfer. It does NOT perform
    /// bundling and does NOT write to the forensic archive: archive side
    /// effects are performed by the orchestrating caller strictly after its
    /// atomic commit point (HMC-SEC-04-03).
    #[allow(clippy::too_many_arguments)]
    pub fn _execute_single_transfer(
        &mut self,
        identity: &UserIdentity,
        standard_definition: &VoucherStandardDefinition,
        local_instance_id: &str,
        recipient_id: &str,
        amount_to_send: &str,
        use_privacy_mode: Option<bool>,
        counterparty_id: Option<String>,
        counterparty_name: Option<String>,
    ) -> Result<Voucher, VoucherCoreError> {
        self._execute_single_transfer_internal(
            identity,
            standard_definition,
            local_instance_id,
            recipient_id,
            amount_to_send,
            use_privacy_mode,
            counterparty_id,
            counterparty_name,
        )
        .map(|(voucher, _)| voucher)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn _execute_single_transfer_internal(
        &mut self,
        identity: &UserIdentity,
        standard_definition: &VoucherStandardDefinition,
        local_instance_id: &str,
        recipient_id: &str,
        amount_to_send: &str,
        use_privacy_mode: Option<bool>,
        counterparty_id: Option<String>,
        counterparty_name: Option<String>,
    ) -> Result<(Voucher, Option<String>), VoucherCoreError> {
        let instance = self
            .voucher_store
            .vouchers
            .get(local_instance_id)
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(local_instance_id.to_string()))?;
        if !matches!(
            instance.status,
            VoucherStatus::Active | VoucherStatus::Expired
        ) {
            return Err(VoucherCoreError::VoucherNotActive(instance.status.clone()));
        }
        self.assert_no_blocking_l2_intent(local_instance_id)?;
        self.assert_no_upstream_conflict(&instance.voucher)?;

        // --- Expiration Gate (with Post-Expiry Courtesy `redeem` exception) ---
        // After `valid_until`, transfers/splits to third parties remain strictly blocked
        // (`VoucherNotActive(Expired)`), while an explicit full-balance terminal `redeem`
        // directly to the creator remains permitted as courtesy redemption.
        let is_expired =
            matches!(instance.status, VoucherStatus::Expired) || instance.voucher.is_expired(None);

        // --- Lock for vouchers in the (near) future ---
        Self::check_voucher_not_locked_until(&instance.voucher)?;

        let validated_recipient =
            match crate::services::crypto::ValidatedUserId::parse(recipient_id) {
                Ok(v) => v,
                Err(e) => {
                    if is_expired {
                        return Err(VoucherCoreError::VoucherNotActive(VoucherStatus::Expired));
                    }
                    return Err(e.into());
                }
            };

        if is_expired
            && (!instance.voucher.is_to_creator(validated_recipient.as_str())
                || instance.voucher.is_past_courtesy_redeem_grace(None))
        {
            return Err(VoucherCoreError::VoucherNotActive(VoucherStatus::Expired));
        }

        // Reject self-transfers to own `user_id`.
        if validated_recipient.as_str() == identity.user_id {
            return Err(crate::Error::Wallet(
                crate::error::WalletError::SelfTransferNotAllowed,
            ));
        }

        let voucher_to_spend = instance.voucher.clone();

        let last_tx = voucher_to_spend
            .transactions
            .last()
            .ok_or_else(|| crate::Error::Wallet(crate::error::WalletError::MissingTransactions))?;
        let prev_hash = last_tx.t_id.clone();

        // CHECK AGAINST ALL KNOWN FINGERPRINTS:
        // Reuses `find_verified_own_spend_evidence` covering own_fingerprints, local_history,
        // and verified `gossip_cache.foreign_traces` signed under our derived ephemeral key.
        if self
            .find_verified_own_spend_evidence(&voucher_to_spend, identity)?
            .is_some()
        {
            // SELF-HEALING: Return the ID of the voucher that caused the inconsistency.
            // The calling AppService can then move this voucher to quarantine.
            return Err(VoucherCoreError::DoubleSpendAttemptBlocked {
                local_instance_id: local_instance_id.to_string(),
            });
        }
        let sender_ephemeral_key = self.rederive_secret_seed(&voucher_to_spend, identity)?;

        let revealed_pub_hash =
            crate::services::crypto::get_hash(sender_ephemeral_key.verifying_key().to_bytes());
        let spendable_balance = voucher_to_spend.spendable_balance_for_user(
            &identity.user_id,
            standard_definition,
            Some(&revealed_pub_hash),
        )?;
        let amount_dec = crate::services::voucher_validation::parse_and_validate_standard_amount(
            amount_to_send,
            standard_definition.immutable.features.amount_decimal_places as u32,
        )
        .map_err(|err| match err {
            VoucherCoreError::AmountConversion(reason) => {
                crate::Error::Wallet(crate::error::WalletError::InvalidAmount { reason })
            }
            other => other,
        })?;
        let min_duration_str = &standard_definition
            .immutable
            .issuance
            .issuance_minimum_validity_duration;
        let effective_now_str = {
            let now_str = crate::services::utils::get_current_timestamp();
            let now_dt = chrono::DateTime::parse_from_rfc3339(&now_str)
                .map(|dt| dt.with_timezone(&chrono::Utc));
            let prev_dt = crate::services::voucher_validation::parse_rfc3339_instant(
                &last_tx.t_time,
                "Transaction",
                &last_tx.t_id,
            )
            .map(|dt| dt.with_timezone(&chrono::Utc));
            match (now_dt, prev_dt) {
                (Ok(n), Ok(p)) if n <= p => (p + chrono::Duration::milliseconds(1))
                    .format("%Y-%m-%dT%H:%M:%S%.6fZ")
                    .to_string(),
                _ => now_str,
            }
        };
        let in_time_firewall = !min_duration_str.is_empty()
            && crate::services::voucher_validation::check_min_issuance_validity(
                &effective_now_str,
                &prev_hash,
                &voucher_to_spend.valid_until,
                &voucher_to_spend.creation_date,
                min_duration_str,
            )?
            .is_some();
        let enters_consolidation_on_next_tx = voucher_to_spend.transactions.len() + 1
            >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD;
        let needs_two_hop_self_split_redeem = !is_expired
            && voucher_to_spend.is_to_creator(validated_recipient.as_str())
            && voucher_to_spend.transactions.len()
                < crate::models::voucher::SPLIT_CONSOLIDATION_DEPTH_THRESHOLD
            && amount_dec > rust_decimal::Decimal::ZERO
            && amount_dec < spendable_balance
            && (in_time_firewall || enters_consolidation_on_next_tx);

        let bff_data = |voucher: &Voucher| crate::models::wallet_event::EventBffData {
            display_currency: crate::wallet::format_bff_name(
                voucher
                    .nominal_value
                    .abbreviation
                    .as_deref()
                    .unwrap_or(&voucher.nominal_value.unit),
                voucher.non_redeemable_test_voucher,
            ),
            amount: amount_to_send.to_string(),
            is_test_voucher: voucher.non_redeemable_test_voucher,
            counterparty_id,
            counterparty_name,
        };

        if needs_two_hop_self_split_redeem {
            // #15a Opt B2: Partial return to creator inside Time-Firewall splits change back
            // to self first, then appends an explicit `redeem` for the creator's slice so L1
            // stays acyclic/non-ghost-balanced while the sender keeps Active change.
            let (split_voucher, split_secrets) = voucher_to_spend.create_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &sender_ephemeral_key,
                &identity.user_id,
                amount_to_send,
                use_privacy_mode,
            )?;
            let split_proof = crate::services::l2_causality::create_output_proof(
                &split_voucher,
                &sender_ephemeral_key,
            )?;
            let split_tx = split_voucher.transactions.last().ok_or_else(|| {
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    "self-split output transaction missing".into(),
                ))
            })?;
            let split_output_id = split_tx.t_id.clone();
            let split_fp =
                conflict_manager::create_fingerprint_for_transaction(split_tx, &split_voucher)?;
            let change_local_id =
                Self::calculate_local_instance_id(&split_voucher, &identity.user_id)?;

            let seed_arr =
                zeroize::Zeroizing::new(crate::services::crypto::decode_bs58_fixed::<32>(
                    &split_secrets.recipient_seed,
                    "split_secrets.recipient_seed",
                )?);
            let redeem_ephem_key = crate::services::crypto::derive_owned_ephemeral_key(
                &identity.signing_key,
                &seed_arr,
            )?;

            let (redeemed, _) = split_voucher.create_redeem_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &redeem_ephem_key,
                validated_recipient.as_str(),
                amount_to_send,
                use_privacy_mode,
            )?;
            let redeem_proof =
                crate::services::l2_causality::create_output_proof(&redeemed, &redeem_ephem_key)?;
            let redeem_tx = redeemed.transactions.last().ok_or_else(|| {
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    "redeem output transaction missing".into(),
                ))
            })?;
            let redeem_output_id = redeem_tx.t_id.clone();
            let redeem_fp =
                conflict_manager::create_fingerprint_for_transaction(redeem_tx, &redeemed)?;
            let redeemed_local_id =
                Self::calculate_local_instance_id(&redeemed, &identity.user_id)?;
            let event_bff = bff_data(&redeemed);

            // --- ATOMIC RAM COMMIT SECTION (infallible) ---
            self.profile
                .l2_causal_outputs
                .insert(split_output_id, split_proof);
            self.profile
                .l2_causal_outputs
                .insert(redeem_output_id, redeem_proof);
            self.voucher_store.vouchers.remove(local_instance_id);
            self.add_voucher_instance(
                change_local_id.clone(),
                split_voucher,
                VoucherStatus::Active,
            );
            self.add_voucher_instance(
                redeemed_local_id.clone(),
                redeemed.clone(),
                VoucherStatus::Archived,
            );
            let is_pure_offline = redeemed.layer2_anchor.is_none();
            for fp in [split_fp, redeem_fp] {
                self.record_own_spend_fingerprint(fp, is_pure_offline);
            }
            self.emit_event(
                crate::models::wallet_event::WalletEventType::TransferSent,
                &redeemed_local_id,
                &redeemed.voucher_id,
                event_bff,
            );
            return Ok((redeemed, Some(change_local_id)));
        }

        let (new_voucher_state, _secrets) = if is_expired {
            voucher_to_spend.create_redeem_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &sender_ephemeral_key,
                validated_recipient.as_str(),
                amount_to_send,
                use_privacy_mode,
            )?
        } else {
            voucher_to_spend.create_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &sender_ephemeral_key,
                validated_recipient.as_str(),
                amount_to_send,
                use_privacy_mode,
            )?
        };

        let output_proof = crate::services::l2_causality::create_output_proof(
            &new_voucher_state,
            &sender_ephemeral_key,
        )?;
        let created_tx = new_voucher_state.transactions.last().ok_or_else(|| {
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                "output transaction missing".into(),
            ))
        })?;
        let output_id = created_tx.t_id.clone();

        // Compute new local ID, status, fingerprint, and event payload BEFORE mutating `self`
        // so any fallible step fails without leaving partial RAM mutations.
        let is_sender = created_tx.sender_id.as_ref() == Some(&identity.user_id)
            || (created_tx.sender_id.is_none()
                && created_tx.recipient_id == crate::models::voucher::ANONYMOUS_ID);
        let at_consolidation_ceiling = new_voucher_state.transactions.len()
            >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD;
        let is_retired_creator_split = at_consolidation_ceiling
            && created_tx.t_type == "split"
            && new_voucher_state.is_to_creator(&identity.user_id);
        let new_status = if is_sender
            && created_tx.sender_remaining_amount.is_some()
            && !is_retired_creator_split
        {
            VoucherStatus::Active
        } else {
            VoucherStatus::Archived
        };
        let new_local_id =
            Self::calculate_local_instance_id(&new_voucher_state, &identity.user_id)?;
        let fingerprint =
            conflict_manager::create_fingerprint_for_transaction(created_tx, &new_voucher_state)?;
        let event_bff = bff_data(&new_voucher_state);

        // --- ATOMIC RAM COMMIT SECTION (infallible) ---
        self.profile
            .l2_causal_outputs
            .insert(output_id, output_proof);
        self.voucher_store.vouchers.remove(local_instance_id);
        self.add_voucher_instance(new_local_id.clone(), new_voucher_state.clone(), new_status);

        // NOTE (HMC-SEC-04-03): No archive writes here. This method may run on
        // a temporary wallet clone inside a simulated transaction; archiving is
        // a side effect that cannot be rolled back and therefore happens in
        // `execute_multi_transfer_and_bundle` only AFTER the commit succeeded.
        self.record_own_spend_fingerprint(fingerprint, new_voucher_state.layer2_anchor.is_none());

        // Generate TransferSent event for UI history.
        // ARCHITECTURAL DESIGN REQUIREMENT (Offline Forensics & Hop-by-Hop Traceability):
        // In Stealth/Privacy Mode, the direct sender's local, encrypted wallet event log
        // MUST retain the intended recipient DID (`counterparty_id`), even if the voucher's
        // on-chain transaction is anonymous. If an offline double-spend is investigated later,
        // the local wallet owner must be able to prove and trace to whom they sent the voucher.
        // This is strictly local to the user's sealed storage and is an intentional forensic feature,
        // NOT a security leak.
        self.emit_event(
            crate::models::wallet_event::WalletEventType::TransferSent,
            &new_local_id,
            &new_voucher_state.voucher_id,
            event_bff,
        );

        // IMPORTANT: NO BUNDLE, ONLY THE MUTATED VOUCHER IS RETURNED
        Ok((new_voucher_state, None))
    }

    fn record_own_spend_fingerprint(
        &mut self,
        fingerprint: crate::models::conflict::TransactionFingerprint,
        is_pure_offline: bool,
    ) {
        if is_pure_offline
            && !fingerprint.non_redeemable_test_voucher
            && !conflict_manager::is_init_fingerprint(&fingerprint)
        {
            self.gossip_cache.push_local_tip(fingerprint.clone());
        }

        let known_entry = self
            .known_fingerprints
            .local_history
            .entry(fingerprint.ds_tag.clone())
            .or_default();
        if !known_entry
            .iter()
            .any(|e| conflict_manager::same_spend_evidence(e, &fingerprint))
        {
            known_entry.push(fingerprint.clone());
        }
        conflict_manager::sort_and_dedup_fingerprints(known_entry);

        let history_entry = self
            .own_fingerprints
            .history
            .entry(fingerprint.ds_tag.clone())
            .or_default();
        if !history_entry
            .iter()
            .any(|e| conflict_manager::same_spend_evidence(e, &fingerprint))
        {
            history_entry.push(fingerprint);
        }
        conflict_manager::sort_and_dedup_fingerprints(history_entry);
    }

    /// Performs a 1-to-N transaction (multi-transfer) and creates a single bundle.
    pub fn execute_multi_transfer_and_bundle(
        &mut self,
        identity: &UserIdentity,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
        request: MultiTransferRequest,
        archive: Option<&FileVoucherArchive>,
    ) -> Result<CreateBundleResult, VoucherCoreError> {
        self.execute_multi_transfer_and_bundle_inner(
            identity,
            standard_definitions,
            request,
            archive,
            L2TransferMode::Offline,
        )
        .map(|(res, _)| res)
    }

    pub(crate) fn archive_transferred_states(
        archive: Option<&FileVoucherArchive>,
        transferred_states: &[Voucher],
        user_id: &str,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
    ) -> Vec<String> {
        let mut forensic_archive_incomplete = Vec::new();
        if let Some(archive_backend) = archive {
            for voucher in transferred_states {
                let standard_uuid = voucher.voucher_standard.uuid.clone();
                let standard_definition = match standard_definitions.get(&standard_uuid) {
                    Some(def) => def,
                    None => {
                        eprintln!(
                            "Forensic archiving skipped: standard '{}' not found in provided definitions.",
                            standard_uuid
                        );
                        forensic_archive_incomplete.push(voucher.voucher_id.clone());
                        continue;
                    }
                };
                if let Err(e) =
                    archive_backend.archive_voucher(voucher, user_id, standard_definition)
                {
                    eprintln!(
                        "Forensic archiving failed for a committed voucher state (best effort): {}",
                        e
                    );
                    forensic_archive_incomplete.push(voucher.voucher_id.clone());
                }
            }
        }
        forensic_archive_incomplete
    }

    pub(crate) fn execute_multi_transfer_and_bundle_deferring_archive(
        &mut self,
        identity: &UserIdentity,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
        request: MultiTransferRequest,
        mode: L2TransferMode,
    ) -> Result<
        (
            CreateBundleResult,
            Vec<crate::models::l2_intent::L2SendIntent>,
            Vec<Voucher>,
        ),
        VoucherCoreError,
    > {
        self.execute_multi_transfer_and_bundle_core(identity, standard_definitions, request, mode)
    }

    fn execute_multi_transfer_and_bundle_inner(
        &mut self,
        identity: &UserIdentity,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
        request: MultiTransferRequest,
        archive: Option<&FileVoucherArchive>,
        mode: L2TransferMode,
    ) -> Result<
        (
            CreateBundleResult,
            Vec<crate::models::l2_intent::L2SendIntent>,
        ),
        VoucherCoreError,
    > {
        let (mut res, intents, transferred_states) = self.execute_multi_transfer_and_bundle_core(
            identity,
            standard_definitions,
            request,
            mode,
        )?;
        res.forensic_archive_incomplete = Self::archive_transferred_states(
            archive,
            &transferred_states,
            &identity.user_id,
            standard_definitions,
        );
        Ok((res, intents))
    }

    fn execute_multi_transfer_and_bundle_core(
        &mut self,
        identity: &UserIdentity,
        standard_definitions: &HashMap<String, VoucherStandardDefinition>,
        request: MultiTransferRequest,
        mode: L2TransferMode,
    ) -> Result<
        (
            CreateBundleResult,
            Vec<crate::models::l2_intent::L2SendIntent>,
            Vec<Voucher>,
        ),
        VoucherCoreError,
    > {
        // TRANSACTIONAL APPROACH:
        // 1. Create a temporary copy of the wallet. All changes are
        //    initially performed on this copy.
        let mut temp_wallet = self.clone();
        let canonical_recipient = if request.sources.is_empty() {
            let parsed = crate::services::crypto::ValidatedUserId::parse(&request.recipient_id)?;
            if parsed.as_str() == identity.user_id {
                return Err(crate::Error::Wallet(
                    crate::error::WalletError::SelfTransferNotAllowed,
                ));
            }
            parsed.as_str().to_string()
        } else if let Ok(v) = crate::services::crypto::ValidatedUserId::parse(&request.recipient_id)
        {
            if v.as_str() == identity.user_id {
                return Err(crate::Error::Wallet(
                    crate::error::WalletError::SelfTransferNotAllowed,
                ));
            }
            v.as_str().to_string()
        } else {
            // Non-empty sources validate voucher status/expiry inside `_execute_single_transfer`
            // BEFORE parsing `recipient_id` (`AUDIT-00-WILDCARD-35` precedence).
            request.recipient_id.clone()
        };
        if request.sources.is_empty() && !request.allow_known_offender_recipient {
            temp_wallet.assert_not_known_offender(&canonical_recipient)?;
        }
        let mut vouchers_for_bundle: Vec<Voucher> = Vec::new();
        let mut ephemeral_intents: Vec<crate::models::l2_intent::L2SendIntent> = Vec::new();
        let mut skipped_l2_past_retention = false;
        let mut involved_sources_details: Vec<super::types::InvolvedVoucherInfo> = Vec::new();

        // 2. **Orchestration:** Execute `_execute_single_transfer` for each source on the copy.
        for source in request.sources {
            temp_wallet.assert_no_blocking_l2_intent(&source.local_instance_id)?;
            let instance = temp_wallet
                .voucher_store
                .vouchers
                .get(&source.local_instance_id)
                .ok_or_else(|| {
                    VoucherCoreError::VoucherNotFound(source.local_instance_id.clone())
                })?;

            if !request.allow_known_offender_recipient
                && !instance.voucher.is_to_creator(&canonical_recipient)
            {
                temp_wallet.assert_not_known_offender(&canonical_recipient)?;
            }

            let standard_uuid = instance.voucher.voucher_standard.uuid.clone();
            let standard_definition =
                standard_definitions.get(&standard_uuid).ok_or_else(|| {
                    crate::Error::Wallet(crate::error::WalletError::StandardNotFound {
                        uuid: standard_uuid.clone(),
                    })
                })?;

            // NEW: Create InvolvedVoucherInfo for the source (BEFORE the transfer)
            // ARCHITECTURAL DESIGN REQUIREMENT (Offline Forensics):
            // We retain the counterparty_id here so the user has an accurate record of
            // the intended destination for each individual voucher in the bundle.
            involved_sources_details.push(super::types::InvolvedVoucherInfo {
                local_instance_id: source.local_instance_id.clone(),
                voucher_id: instance.voucher.voucher_id.clone(),
                standard_uuid: standard_uuid.clone(),
                standard_name: standard_definition.immutable.identity.name.clone(),
                unit: instance.voucher.nominal_value.unit.clone(),
                amount: source.amount_to_send.clone(),
                allow_partial_transfers: standard_definition
                    .immutable
                    .features
                    .allow_partial_transfers,
                is_test_voucher: instance.voucher.non_redeemable_test_voucher,
                display_currency: super::format_bff_name(
                    instance
                        .voucher
                        .nominal_value
                        .abbreviation
                        .as_deref()
                        .unwrap_or(&instance.voucher.nominal_value.unit),
                    instance.voucher.non_redeemable_test_voucher,
                ),
                display_standard_name: super::format_bff_name(
                    &instance.voucher.voucher_standard.name,
                    instance.voucher.non_redeemable_test_voucher,
                ),
                counterparty_id: Some(canonical_recipient.to_string()),
                counterparty_name: None,
            });

            // Execute the core operation on the temporary wallet instance.
            let (new_voucher, explicit_change_local_id) = temp_wallet
                ._execute_single_transfer_internal(
                    identity,
                    standard_definition,
                    &source.local_instance_id,
                    &canonical_recipient,
                    &source.amount_to_send,
                    request.use_privacy_mode,
                    Some(canonical_recipient.to_string()),
                    None,
                )?;

            match mode {
                L2TransferMode::Offline => {}
                L2TransferMode::DurableIntent(pow_base_bits) => {
                    if let Some(anchor_id) = new_voucher.layer2_anchor {
                        // #14b: Courtesy `redeem` past bucket retention skips staging an L2 intent
                        // because Sync Lock servers legitimately return `410 retention_expired`.
                        let is_past_retention_redeem = if explicit_change_local_id.is_none()
                            && let Some(last_tx) = new_voucher.transactions.last()
                            && last_tx.t_type == "redeem"
                            && let Some(manifest) = temp_wallet
                                .profile
                                .l2_anchor_manifests
                                .get(&hex::encode(anchor_id))
                            && let Ok(purge_secs) =
                                humoco_proto::bucket_purge_after_secs(manifest.retain_until_quarter)
                        {
                            let tx_secs =
                                crate::services::utils::parse_timestamp_ms(&last_tx.t_time)?
                                    / 1_000;
                            tx_secs >= purge_secs
                        } else {
                            false
                        };
                        if is_past_retention_redeem {
                            skipped_l2_past_retention = true;
                        } else {
                            // The input local ID is the durable transport handle. It stays
                            // bound to the exact spent branch, independently of split change.
                            let resolved_change_id = explicit_change_local_id.or_else(|| {
                                new_voucher
                                    .transactions
                                    .last()
                                    .filter(|last_tx| last_tx.sender_remaining_amount.is_some())
                                    .and_then(|_| {
                                        Self::calculate_local_instance_id(
                                            &new_voucher,
                                            &identity.user_id,
                                        )
                                        .ok()
                                    })
                            });
                            let staged = temp_wallet.stage_l2_send_intent_with_change(
                                &source.local_instance_id,
                                &new_voucher,
                                pow_base_bits,
                                resolved_change_id,
                            )?;
                            ephemeral_intents.push(staged);
                        }
                    }
                }
            }
            vouchers_for_bundle.push(new_voucher);
        }

        // 3. **Bundling:** Create a single SecureContainer bundle.
        let validated_recipient =
            crate::services::crypto::ValidatedUserId::parse(&canonical_recipient)?;
        let canonical_recipient = validated_recipient.as_str();
        let all_to_creator = !vouchers_for_bundle.is_empty()
            && vouchers_for_bundle
                .iter()
                .all(|v| v.is_to_creator(canonical_recipient));
        if !request.allow_known_offender_recipient && !all_to_creator {
            temp_wallet.assert_not_known_offender(canonical_recipient)?;
        }
        let (fingerprints_to_send, quarantine_pairs_to_send) = temp_wallet
            .select_fingerprints_for_bundle(canonical_recipient, &vouchers_for_bundle)?;

        // Snapshot of the transferred voucher states for the post-commit
        // archiving pass (the bundle creation below consumes the originals).
        let transferred_states = vouchers_for_bundle.clone();

        let (container_bytes, header) = temp_wallet
            .create_and_encrypt_transaction_bundle_with_wot(
                identity,
                vouchers_for_bundle,
                canonical_recipient,
                request.notes,
                fingerprints_to_send,
                quarantine_pairs_to_send,
                request.sender_profile_name,
                request.wot_sync_json,
                request.contact_card_json,
            )?;

        // #6: Reject mixing distinct voucher standards in a single multi-transfer bundle
        // (checked after privacy-mode & live/test realm guards in bundle creation so those
        // security invariants keep their established error precedence).
        if let Some(first_uuid) = transferred_states
            .first()
            .map(|v| v.voucher_standard.uuid.as_str())
            && transferred_states
                .iter()
                .any(|v| v.voucher_standard.uuid.as_str() != first_uuid)
        {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::MixedStandardsInBundleForbidden,
            ));
        }

        // 4. **Commit:** If all operations were successful, replace the
        //    original wallet state with that of the temporary instance.
        *self = temp_wallet;

        // 5. **Post-commit archiving (HMC-SEC-04-03):** Archive writes are
        //    side effects that cannot be rolled back with the wallet state,
        //    so they are performed strictly AFTER the atomic commit point.
        //    An aborted operation therefore never leaves ghost entries in the
        //    forensic archive.
        //
        //    AUDIT-00-WILDCARD-02: failures INSIDE this phase must not be
        //    reported as operation failures. The transfer is already
        //    committed and the bundle bytes are irrevocably produced;
        //    propagating an Err from here would (a) let callers believe the
        //    send did not happen (retry -> double send) while the AppService
        //    rollback leaves ghost entries for states the authoritative
        //    wallet says never existed, and (b) violate the Err => no commit
        //    contract. Archiving is therefore BEST-EFFORT in this phase:
        //    individual failures are logged and skipped (forensic gap), the
        //    operation itself remains successful.
        //
        //    SECURITY (AUDIT-W4-INT-503): a forensic gap is never SILENT.
        //    Every voucher state that could not be archived is reported to
        //    the caller via `CreateBundleResult::forensic_archive_incomplete`
        //    so hosts can warn/journal the incomplete custody chain.
        Ok((
            CreateBundleResult {
                bundle_bytes: container_bytes,
                bundle_id: header.bundle_id,
                involved_sources_details,
                forensic_archive_incomplete: Vec::new(),
                skipped_l2_past_retention,
            },
            ephemeral_intents,
            transferred_states,
        ))
    }

    /// Helper function for stateless seed recovery.
    /// Attempts to restore the required ephemeral key for the LAST transaction.
    /// - Case A (Split): Identity-bound key using a deterministic HKDF blinding seed.
    /// - Case B (Received): Decrypting the Privacy Guard via Identity and identity-bound derivation.
    pub fn rederive_secret_seed(
        &self,
        voucher: &Voucher,
        identity: &UserIdentity,
    ) -> Result<crate::services::crypto::EphemeralKey, VoucherCoreError> {
        let last_tx = voucher
            .transactions
            .last()
            .ok_or_else(|| crate::Error::Wallet(crate::error::WalletError::MissingTransactions))?;

        // 1. Check if we are the SENDER (change) via crypto matching (E and C anchors)
        let prev_hash = &last_tx.prev_hash;
        let input_eph = last_tx.sender_ephemeral_pub.as_deref().unwrap_or("");
        if let Ok(candidate_key) = derive_deterministic_change_key(identity, prev_hash, input_eph) {
            let candidate_hash =
                crate::services::crypto::get_hash(candidate_key.verifying_key().to_bytes());
            let commit_match = last_tx
                .change_commitment_hash
                .as_deref()
                .is_some_and(|exp| {
                    candidate_key
                        .commitment_bytes()
                        .map(|c| crate::services::crypto::get_hash(c) == exp)
                        .unwrap_or(false)
                });
            if Some(&candidate_hash) == last_tx.change_ephemeral_pub_hash.as_ref() && commit_match {
                return Ok(candidate_key);
            }
        }

        // 2. Check if we are the RECIPIENT (received) via Privacy Guard
        if let Some(guard_base64) = &last_tx.privacy_guard
            && let Ok(decrypted_payload_bytes) = crate::services::crypto::decrypt_recipient_payload(
                guard_base64,
                &identity.signing_key,
            )
            && let Ok(payload) = serde_json::from_slice::<crate::models::voucher::RecipientPayload>(
                &decrypted_payload_bytes,
            )
            && let Ok(seed_arr) = crate::services::crypto::decode_bs58_fixed::<32>(
                &payload.next_key_seed,
                "next_key_seed",
            )
            .map(zeroize::Zeroizing::new)
            && let Ok(candidate_key) = crate::services::crypto::derive_owned_ephemeral_key(
                &identity.signing_key,
                &seed_arr,
            )
        {
            let candidate_hash =
                crate::services::crypto::get_hash(candidate_key.verifying_key().to_bytes());
            let commit_match = last_tx
                .receiver_commitment_hash
                .as_deref()
                .is_some_and(|exp| {
                    candidate_key
                        .commitment_bytes()
                        .map(|c| crate::services::crypto::get_hash(c) == exp)
                        .unwrap_or(false)
                });
            if Some(&candidate_hash) == last_tx.receiver_ephemeral_pub_hash.as_ref() && commit_match
            {
                return Ok(candidate_key);
            }
        }

        // Case C: Init (creator) — canonical user_id match
        let is_init_creator = if last_tx.t_type == "init" {
            if let Some(ref sender_id) = last_tx.sender_id {
                match (
                    crate::services::crypto::ValidatedUserId::parse(sender_id),
                    crate::services::crypto::ValidatedUserId::parse(&identity.user_id),
                ) {
                    (Ok(vs), Ok(vi)) => vs.as_str() == vi.as_str(),
                    _ => false,
                }
            } else {
                false
            }
        } else {
            false
        };

        if is_init_creator {
            let nonce_bytes = bs58::decode(&voucher.voucher_nonce)
                .into_vec()
                .map_err(|_| {
                    crate::Error::Wallet(crate::error::WalletError::InvalidNonce {
                        reason: "Invalid nonce".to_string(),
                    })
                })?;

            let holder_secret = crate::services::crypto::derive_holder_ephemeral_key(
                &identity.signing_key,
                &nonce_bytes,
            )?;
            return Ok(holder_secret);
        }

        Err(crate::Error::Wallet(crate::error::WalletError::SeedDerivationFailed { reason: "Could not rederive secret seed: No valid ownership strategy found (neither Change nor Receiver hash matches).".to_string() }))
    }

    /// Extracts the sender identity (DID) from a transaction.
    /// Considers both public mode (sender_id in plaintext)
    /// and stealth mode (decryption of the Privacy Guard).
    pub(super) fn extract_sender_from_transaction(
        tx: &crate::models::voucher::Transaction,
        identity: &UserIdentity,
    ) -> Option<String> {
        // Case 1: Public Mode - sender ID is directly present in plaintext
        if let Some(sender_id) = &tx.sender_id
            && sender_id != crate::models::voucher::ANONYMOUS_ID
        {
            return Some(sender_id.clone());
        }

        // Case 2: Stealth Mode - DID is encrypted in the Privacy Guard
        if let Some(guard_base64) = &tx.privacy_guard
            && let Ok(decrypted_payload_bytes) = crate::services::crypto::decrypt_recipient_payload(
                guard_base64,
                &identity.signing_key,
            )
            && let Ok(payload) = serde_json::from_slice::<crate::models::voucher::RecipientPayload>(
                &decrypted_payload_bytes,
            )
        {
            return Some(payload.sender_permanent_did.clone());
        }

        None
    }
}
