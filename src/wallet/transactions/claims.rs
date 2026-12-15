use super::L2TransferMode;
use crate::error::{ValidationError, VoucherCoreError};
use crate::models::profile::UserIdentity;
use crate::models::voucher::Voucher;
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::conflict_manager;
use crate::services::crypto::get_hash;
use crate::wallet::Wallet;
use crate::wallet::instance::VoucherStatus;
use crate::wallet::types::CreateBundleResult;
use rust_decimal::Decimal;

impl Wallet {
    /// Creates a guarantor claim (`t_type = "claim"`) bundle for `amount_to_claim` addressed to
    /// `guarantor_id`, automatically performing an L1 split when `amount_to_claim < spendable_balance`,
    /// and archives all transferred/split states strictly after the wallet state commits (`#13c`).
    #[allow(clippy::too_many_arguments)]
    pub fn execute_guarantor_claim(
        &mut self,
        identity: &UserIdentity,
        standard_definition: &VoucherStandardDefinition,
        local_instance_id: &str,
        guarantor_id: &str,
        amount_to_claim: &str,
        use_privacy_mode: Option<bool>,
        notes: Option<String>,
        mode: L2TransferMode,
        archive: Option<&crate::FileVoucherArchive>,
    ) -> Result<
        (
            CreateBundleResult,
            Option<crate::models::l2_intent::L2SendIntent>,
        ),
        VoucherCoreError,
    > {
        let (mut res, staged_intent, states_to_archive) = self
            .execute_guarantor_claim_deferring_archive(
                identity,
                standard_definition,
                local_instance_id,
                guarantor_id,
                amount_to_claim,
                use_privacy_mode,
                notes,
                mode,
            )?;
        if archive.is_some() {
            let mut defs = std::collections::HashMap::new();
            defs.insert(
                standard_definition.immutable.identity.uuid.clone(),
                standard_definition.clone(),
            );
            res.forensic_archive_incomplete = Self::archive_transferred_states(
                archive,
                &states_to_archive,
                &identity.user_id,
                &defs,
            );
        }
        Ok((res, staged_intent))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn execute_guarantor_claim_deferring_archive(
        &mut self,
        identity: &UserIdentity,
        standard_definition: &VoucherStandardDefinition,
        local_instance_id: &str,
        guarantor_id: &str,
        amount_to_claim: &str,
        use_privacy_mode: Option<bool>,
        notes: Option<String>,
        mode: L2TransferMode,
    ) -> Result<
        (
            CreateBundleResult,
            Option<crate::models::l2_intent::L2SendIntent>,
            Vec<Voucher>,
        ),
        VoucherCoreError,
    > {
        let mut temp_wallet = self.clone();
        let instance = temp_wallet
            .voucher_store
            .vouchers
            .get(local_instance_id)
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(local_instance_id.to_string()))?;
        if !matches!(instance.status, VoucherStatus::Active) {
            return Err(VoucherCoreError::VoucherNotActive(instance.status.clone()));
        }
        temp_wallet.assert_no_upstream_conflict(&instance.voucher)?;
        // DESIGN INTENT (not a vulnerability): Guarantor liability expires at `voucher.valid_until`;
        // invoking a fallback guarantor claim past expiry is intentionally blocked.
        if instance.voucher.is_expired(None) {
            return Err(VoucherCoreError::VoucherNotActive(VoucherStatus::Expired));
        }
        Self::check_voucher_not_locked_until(&instance.voucher)?;

        let validated_guarantor = crate::services::crypto::ValidatedUserId::parse(guarantor_id)?;
        let guarantor_id = validated_guarantor.as_str();
        if instance.voucher.is_to_creator(&identity.user_id) {
            return Err(ValidationError::CreatorClaimForbidden.into());
        }
        if identity.user_id == guarantor_id {
            return Err(ValidationError::InvalidClaimRecipient {
                recipient: guarantor_id.to_string(),
            }
            .into());
        }
        temp_wallet.assert_not_known_offender(guarantor_id)?;

        let voucher_to_spend = instance.voucher.clone();
        if !voucher_to_spend.is_guarantor_user_id(guarantor_id) {
            return Err(ValidationError::InvalidClaimRecipient {
                recipient: guarantor_id.to_string(),
            }
            .into());
        }
        temp_wallet.assert_no_blocking_l2_intent(local_instance_id)?;

        let sender_ephemeral_key = temp_wallet.rederive_secret_seed(&voucher_to_spend, identity)?;
        let revealed_pub_hash = get_hash(sender_ephemeral_key.verifying_key().to_bytes());
        let spendable = voucher_to_spend.spendable_balance_for_user(
            &identity.user_id,
            standard_definition,
            Some(&revealed_pub_hash),
        )?;
        let claim_dec = crate::services::voucher_validation::parse_and_validate_standard_amount(
            amount_to_claim,
            standard_definition.immutable.features.amount_decimal_places as u32,
        )
        .map_err(|e| {
            crate::Error::Wallet(crate::error::WalletError::InvalidAmount {
                reason: e.to_string(),
            })
        })?;
        if claim_dec <= Decimal::ZERO {
            return Err(crate::Error::Wallet(
                crate::error::WalletError::InvariantViolation {
                    message: "Claim amount must be positive.".to_string(),
                },
            ));
        }
        if claim_dec > spendable {
            return Err(VoucherCoreError::InsufficientFunds {
                available: spendable,
                needed: claim_dec,
            });
        }

        let _last_tx = voucher_to_spend
            .transactions
            .last()
            .ok_or_else(|| crate::Error::Wallet(crate::error::WalletError::MissingTransactions))?;
        if temp_wallet
            .find_verified_own_spend_evidence(&voucher_to_spend, identity)?
            .is_some()
        {
            return Err(VoucherCoreError::DoubleSpendAttemptBlocked {
                local_instance_id: local_instance_id.to_string(),
            });
        }

        temp_wallet.voucher_store.vouchers.remove(local_instance_id);

        let record_tx = |w: &mut Wallet,
                         v: &Voucher,
                         ephem: &crate::services::crypto::EphemeralKey|
         -> Result<(), VoucherCoreError> {
            let output_proof = crate::services::l2_causality::create_output_proof(v, ephem)?;
            let tx = v.transactions.last().ok_or_else(|| {
                VoucherCoreError::Validation(ValidationError::SecurityViolation(
                    "claim transaction missing".into(),
                ))
            })?;
            w.profile
                .l2_causal_outputs
                .insert(tx.t_id.clone(), output_proof);
            let fp = conflict_manager::create_fingerprint_for_transaction(tx, v)?;
            if v.layer2_anchor.is_none()
                && !fp.non_redeemable_test_voucher
                && !conflict_manager::is_init_fingerprint(&fp)
            {
                w.gossip_cache.push_local_tip(fp.clone());
            }
            let known_entry = w
                .known_fingerprints
                .local_history
                .entry(fp.ds_tag.clone())
                .or_default();
            if !known_entry
                .iter()
                .any(|e| conflict_manager::same_spend_evidence(e, &fp))
            {
                known_entry.push(fp.clone());
            }
            conflict_manager::sort_and_dedup_fingerprints(known_entry);

            let entry = w
                .own_fingerprints
                .history
                .entry(fp.ds_tag.clone())
                .or_default();
            if !entry
                .iter()
                .any(|e| conflict_manager::same_spend_evidence(e, &fp))
            {
                entry.push(fp);
            }
            conflict_manager::sort_and_dedup_fingerprints(entry);
            Ok(())
        };

        let (claim_voucher, claim_local_id, change_local_id_opt, states_to_archive) = if claim_dec
            == spendable
        {
            let (claimed, _) = voucher_to_spend.create_claim_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &sender_ephemeral_key,
                guarantor_id,
                amount_to_claim,
                use_privacy_mode,
            )?;
            record_tx(&mut temp_wallet, &claimed, &sender_ephemeral_key)?;
            let claim_local_id = Self::calculate_local_instance_id(&claimed, &identity.user_id)?;
            temp_wallet.add_voucher_instance(
                claim_local_id.clone(),
                claimed.clone(),
                VoucherStatus::Archived,
            );
            let states = vec![claimed.clone()];
            (claimed, claim_local_id, None, states)
        } else {
            let (split_voucher, split_secrets) = voucher_to_spend.create_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &sender_ephemeral_key,
                &identity.user_id,
                amount_to_claim,
                use_privacy_mode,
            )?;
            record_tx(&mut temp_wallet, &split_voucher, &sender_ephemeral_key)?;
            let change_local_id =
                Self::calculate_local_instance_id(&split_voucher, &identity.user_id)?;
            temp_wallet.add_voucher_instance(
                change_local_id.clone(),
                split_voucher.clone(),
                VoucherStatus::Active,
            );

            let seed_arr =
                zeroize::Zeroizing::new(crate::services::crypto::decode_bs58_fixed::<32>(
                    &split_secrets.recipient_seed,
                    "split_secrets.recipient_seed",
                )?);
            let claim_ephem_key = crate::services::crypto::derive_owned_ephemeral_key(
                &identity.signing_key,
                &seed_arr,
            )?;

            let (claimed, _) = split_voucher.create_claim_transaction_monotonic(
                standard_definition,
                &identity.user_id,
                &identity.signing_key,
                &claim_ephem_key,
                guarantor_id,
                amount_to_claim,
                use_privacy_mode,
            )?;
            record_tx(&mut temp_wallet, &claimed, &claim_ephem_key)?;
            let claim_local_id = Self::calculate_local_instance_id(&claimed, &identity.user_id)?;
            temp_wallet.add_voucher_instance(
                claim_local_id.clone(),
                claimed.clone(),
                VoucherStatus::Archived,
            );
            let states = vec![split_voucher, claimed.clone()];
            (claimed, claim_local_id, Some(change_local_id), states)
        };

        let staged_intent = match mode {
            L2TransferMode::Offline => None,
            L2TransferMode::DurableIntent(pow_base_bits) => {
                if claim_voucher.layer2_anchor.is_some() {
                    Some(temp_wallet.stage_l2_send_intent_with_change(
                        local_instance_id,
                        &claim_voucher,
                        pow_base_bits,
                        change_local_id_opt,
                    )?)
                } else {
                    None
                }
            }
        };

        let unit = claim_voucher.nominal_value.unit.clone();
        let display_currency = crate::wallet::format_bff_name(
            claim_voucher
                .nominal_value
                .abbreviation
                .as_deref()
                .unwrap_or(&unit),
            claim_voucher.non_redeemable_test_voucher,
        );
        let bff_data = crate::models::wallet_event::EventBffData {
            display_currency: display_currency.clone(),
            amount: amount_to_claim.to_string(),
            is_test_voucher: claim_voucher.non_redeemable_test_voucher,
            counterparty_id: Some(guarantor_id.to_string()),
            counterparty_name: None,
        };
        temp_wallet.emit_event(
            crate::models::wallet_event::WalletEventType::TransferSent,
            &claim_local_id,
            &claim_voucher.voucher_id,
            bff_data,
        );

        let involved = vec![super::types::InvolvedVoucherInfo {
            local_instance_id: local_instance_id.to_string(),
            voucher_id: claim_voucher.voucher_id.clone(),
            standard_uuid: claim_voucher.voucher_standard.uuid.clone(),
            standard_name: claim_voucher.voucher_standard.name.clone(),
            unit,
            amount: amount_to_claim.to_string(),
            allow_partial_transfers: standard_definition
                .immutable
                .features
                .allow_partial_transfers,
            is_test_voucher: claim_voucher.non_redeemable_test_voucher,
            display_currency,
            display_standard_name: super::format_bff_name(
                &claim_voucher.voucher_standard.name,
                claim_voucher.non_redeemable_test_voucher,
            ),
            counterparty_id: Some(guarantor_id.to_string()),
            counterparty_name: None,
        }];

        let (forwarded_fps, quarantine_pairs) = temp_wallet
            .select_fingerprints_for_bundle(guarantor_id, std::slice::from_ref(&claim_voucher))?;

        let (bundle_bytes, header) = temp_wallet.create_and_encrypt_transaction_bundle(
            identity,
            vec![claim_voucher],
            guarantor_id,
            notes,
            forwarded_fps,
            quarantine_pairs,
            None,
        )?;

        *self = temp_wallet;
        Ok((
            CreateBundleResult {
                bundle_bytes,
                bundle_id: header.bundle_id,
                involved_sources_details: involved,
                forensic_archive_incomplete: Vec::new(),
                skipped_l2_past_retention: false,
            },
            staged_intent,
            states_to_archive,
        ))
    }
}

#[cfg(test)]
mod block_3d1_tests {
    use crate::VoucherCoreError;
    use crate::error::ValidationError;
    use crate::models::profile::PublicProfile;
    use crate::models::voucher::{ValueDefinition, Voucher, VoucherSignature};
    use crate::models::voucher_standard_definition::{PrivacyMode, VoucherStandardDefinition};
    use crate::services::bundle_processor::create_and_encrypt_bundle;
    use crate::services::crypto::{self, derive_owned_ephemeral_key};
    use crate::services::voucher_validation::{
        StandardRegistry, validate_voucher_against_standard, validate_voucher_structure,
    };
    use crate::test_utils::{
        ACTORS, REGULAR_TEST_STANDARD, create_custom_standard, create_voucher_for_manipulation,
        make_conflicting_fingerprint_pair, setup_in_memory_wallet,
    };
    use crate::wallet::transactions::L2TransferMode;
    use crate::wallet::{MultiTransferRequest, SourceTransfer};
    use crate::{NewVoucherData, VoucherInstance, VoucherStatus};
    use std::collections::HashMap;

    fn initial_holder_key(
        creator: &crate::models::profile::UserIdentity,
        voucher: &Voucher,
    ) -> crypto::EphemeralKey {
        let nonce_bytes = bs58::decode(&voucher.voucher_nonce).into_vec().unwrap();
        crypto::derive_holder_ephemeral_key(&creator.signing_key, &nonce_bytes).unwrap()
    }

    fn build_chain_to_depth(
        creator: &crate::models::profile::UserIdentity,
        holder: &crate::models::profile::UserIdentity,
        other: &crate::models::profile::UserIdentity,
        std_def: &VoucherStandardDefinition,
        std_hash: &str,
        target_depth: usize,
    ) -> (Voucher, crypto::EphemeralKey) {
        let mut v = create_voucher_for_manipulation(
            NewVoucherData {
                validity_duration: Some("P5Y".into()),
                creator_profile: PublicProfile {
                    id: Some(creator.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
                    unit: std_def.immutable.blueprint.unit.clone(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    ..Default::default()
                },
                ..Default::default()
            },
            std_def,
            std_hash,
            &creator.signing_key,
        );
        let mut cur_eph = initial_holder_key(creator, &v);
        let mut cur_id = creator;

        for hop in 1..=target_depth {
            let next_id = if hop == target_depth || hop % 2 == 1 {
                holder
            } else {
                other
            };
            let (next_v, secrets) = v
                .create_transaction_monotonic(
                    std_def,
                    &cur_id.user_id,
                    &cur_id.signing_key,
                    &cur_eph,
                    &next_id.user_id,
                    "100.00",
                    None,
                )
                .unwrap();
            v = next_v;
            let rec_seed =
                crypto::decode_bs58_fixed::<32>(secrets.recipient_seed.as_str(), "seed").unwrap();
            cur_eph = derive_owned_ephemeral_key(&next_id.signing_key, &rec_seed).unwrap();
            cur_id = next_id;
        }
        (v, cur_eph)
    }

    #[test]
    fn test_6_hop_256_allows_redeem_and_claim_blocks_transfer() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);

        let (v_255, eph_bob) = build_chain_to_depth(alice, bob, charlie, std_def, std_hash, 255);
        assert_eq!(v_255.hop_depth(), 255);

        // Transferring at hop 256 to a non-creator would create dead money and MUST be rejected.
        let err = v_255
            .create_transaction_monotonic(
                std_def,
                &bob.user_id,
                &bob.signing_key,
                &eph_bob,
                &charlie.user_id,
                "100.00",
                None,
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(ValidationError::HopLimitExceeded { .. })
            ),
            "Transfer at hop 256 must fail with HopLimitExceeded, got: {err:?}"
        );

        // Redeeming at hop 256 back to creator MUST succeed.
        let (redeemed_256, _) = v_255
            .create_transaction_monotonic(
                std_def,
                &bob.user_id,
                &bob.signing_key,
                &eph_bob,
                &alice.user_id,
                "100.00",
                None,
            )
            .expect("Redeem at hop 256 must be permitted");
        assert_eq!(redeemed_256.hop_depth(), 256);
        assert_eq!(redeemed_256.transactions.last().unwrap().t_type, "redeem");
        validate_voucher_against_standard(&redeemed_256, std_def)
            .expect("validate_voucher_against_standard must accept redeem at hop 256");

        // Even if manually altered to t_type="transfer" with a pseudonymous recipient_id,
        // validate_voucher_against_standard MUST reject hop 256 transfer with HopLimitExceeded.
        let mut forged_256 = redeemed_256.clone();
        let last_tx = forged_256.transactions.last_mut().unwrap();
        last_tx.t_type = "transfer".into();
        last_tx.recipient_id = v_255.transactions.last().unwrap().recipient_id.clone();
        let forged_res = validate_voucher_against_standard(&forged_256, std_def);
        assert!(
            matches!(
                forged_res,
                Err(VoucherCoreError::Validation(
                    ValidationError::HopLimitExceeded {
                        depth: 256,
                        max: 256
                    }
                ))
            ),
            "Forged hop 256 transfer must fail with HopLimitExceeded, got: {forged_res:?}"
        );
    }

    #[test]
    fn test_s3_6b_depth_127_creator_return_forces_redeem_and_partial_two_hop() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);

        // Build chain with transactions.len() == 127 (hop_depth == 126).
        let (v_127, eph_bob) = build_chain_to_depth(alice, bob, charlie, std_def, std_hash, 126);
        assert_eq!(v_127.transactions.len(), 127);

        // Explicit transfer to creator entering depth 128 MUST fail with RedeemRequiredInConsolidationZone.
        let err = v_127
            .create_transfer_transaction(
                std_def,
                &bob.user_id,
                &bob.signing_key,
                &eph_bob,
                &alice.user_id,
                "100.00",
                None,
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(
                    ValidationError::RedeemRequiredInConsolidationZone { .. }
                )
            ),
            "Return to creator at transactions.len()==127 must require redeem, got: {err:?}"
        );

        // Default full send to creator at len==127 must produce "redeem".
        let (auto_redeem, _) = v_127
            .create_transaction_monotonic(
                std_def,
                &bob.user_id,
                &bob.signing_key,
                &eph_bob,
                &alice.user_id,
                "100.00",
                None,
            )
            .unwrap();
        assert_eq!(auto_redeem.transactions.last().unwrap().t_type, "redeem");

        // Partial return (40 of 100) from Bob to creator Alice via wallet transfer must execute 2-hop
        // (self-split at len 127 -> creator redeem at len 128) and validate cleanly.
        let mut bob_wallet = setup_in_memory_wallet(bob);
        let lid = crate::Wallet::calculate_local_instance_id(&v_127, &bob.user_id).unwrap();
        bob_wallet.voucher_store.vouchers.insert(
            lid.clone(),
            VoucherInstance {
                voucher: v_127,
                status: VoucherStatus::Active,
                local_instance_id: lid.clone(),
            },
        );
        let mut standards = HashMap::new();
        standards.insert(std_def.immutable.identity.uuid.clone(), std_def.clone());
        let req = MultiTransferRequest::new(
            alice.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid,
                amount_to_send: "40.00".into(),
            }],
        );
        let (bundle_res, _, _) = bob_wallet
            .execute_multi_transfer_and_bundle_deferring_archive(
                bob,
                &standards,
                req,
                L2TransferMode::Offline,
            )
            .expect("Partial creator return at depth 127 must succeed via 2-hop self-split+redeem");
        let opened = crate::services::bundle_processor::open_and_verify_bundle(
            alice,
            &bundle_res.bundle_bytes,
        )
        .unwrap();
        let sent_last = opened.vouchers[0].transactions.last().unwrap();
        assert_eq!(sent_last.t_type, "redeem");
        validate_voucher_against_standard(&opened.vouchers[0], std_def).unwrap();
    }

    #[test]
    fn test_9_stealth_first_issuance_i_eq_1_enforces_issuance_firewall() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let (std_def, _std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
            s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P10Y".into()];
            s.immutable.issuance.issuance_minimum_validity_duration = "P3Y".into();
        });
        let (unrestricted_std, unrestricted_hash) =
            create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
                s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P10Y".into()];
                s.immutable.issuance.issuance_minimum_validity_duration = "".into();
                s.immutable.features.privacy_mode = PrivacyMode::Stealth;
            });

        let (t1_v, _) = {
            let created_dt = chrono::Utc::now() - chrono::Duration::days(365 * 4);
            let valid_until_dt = created_dt + chrono::Duration::days(365 * 5);
            let created_str = created_dt.to_rfc3339_opts(chrono::SecondsFormat::Micros, true);
            let valid_until_str =
                valid_until_dt.to_rfc3339_opts(chrono::SecondsFormat::Micros, true);
            let mut v = create_voucher_for_manipulation(
                NewVoucherData {
                    validity_duration: Some("P5Y".into()),
                    creator_profile: PublicProfile {
                        id: Some(alice.user_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "100.00".into(),
                        unit: std_def.immutable.blueprint.unit.clone(),
                        abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                        ..Default::default()
                    },
                    ..Default::default()
                },
                &unrestricted_std,
                &unrestricted_hash,
                &alice.signing_key,
            );
            v.creation_date = created_str.clone();
            v.valid_until = valid_until_str.clone();
            v.voucher_id.clear();
            let mut init_tx = v.transactions.remove(0);
            let mut sig0 = v.signatures.remove(0);
            v.voucher_id = crypto::get_hash(crate::services::utils::to_canonical_json(&v).unwrap());
            let v_id_bytes = bs58::decode(&v.voucher_id).into_vec().unwrap();
            let nonce_bytes = bs58::decode(&v.voucher_nonce).into_vec().unwrap();
            let (gen_sk, gen_pk) =
                crypto::derive_ephemeral_key_pair(&alice.signing_key, &nonce_bytes, "genesis")
                    .unwrap();
            init_tx.t_id.clear();
            init_tx.prev_hash = crypto::get_hash_from_slices(&[&v_id_bytes, &nonce_bytes]);
            init_tx.t_time = created_str.clone();
            init_tx.deletable_at = Some(valid_until_str);
            init_tx.sender_ephemeral_pub = Some(bs58::encode(gen_pk.to_bytes()).into_string());
            init_tx.layer2_signature = None;
            init_tx.t_id =
                crypto::get_hash(crate::services::utils::to_canonical_json(&init_tx).unwrap());
            let l2_vid =
                crate::services::l2_gateway::calculate_layer2_voucher_id(&init_tx).unwrap();
            let signed_init = crate::test_utils::resign_transaction_ext(
                init_tx,
                &alice.signing_key,
                &l2_vid,
                Some(&gen_sk),
            );
            let init_tx_hash =
                crypto::get_hash(crate::services::utils::to_canonical_json(&signed_init).unwrap());
            sig0.voucher_id = v.voucher_id.clone();
            sig0.signature_time = created_str;
            sig0.signature_id = sig0.calculate_signature_id(&init_tx_hash).unwrap();
            sig0.signature = bs58::encode(
                crypto::sign_ed25519_domain(
                    &alice.signing_key,
                    crypto::SIG_DOMAIN_VOUCHER_SIG,
                    sig0.signature_id.as_bytes(),
                )
                .to_bytes(),
            )
            .into_string();
            v.transactions.push(signed_init);
            v.signatures.push(sig0);

            let eph_alice = initial_holder_key(alice, &v);
            v.create_transaction_monotonic(
                &unrestricted_std,
                &alice.user_id,
                &alice.signing_key,
                &eph_alice,
                &bob.user_id,
                "100.00",
                None,
            )
            .unwrap()
        };
        assert!(t1_v.transactions[1].sender_id.is_none());
        let err = validate_voucher_structure(&t1_v, &std_def).unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(
                    ValidationError::IssuanceMinimumValidityViolated { .. }
                )
            ),
            "Stealth hop i==1 (sender_id=None) must still enforce issuance_minimum_validity_duration, got: {err:?}"
        );
    }

    fn make_guarantor_backed_voucher(
        creator: &crate::models::profile::UserIdentity,
        guarantor: &crate::models::profile::UserIdentity,
        std_def: &VoucherStandardDefinition,
        std_hash: &str,
    ) -> (Voucher, crypto::EphemeralKey) {
        let mut v_base = create_voucher_for_manipulation(
            NewVoucherData {
                validity_duration: Some("P5Y".into()),
                creator_profile: PublicProfile {
                    id: Some(creator.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    unit: std_def.immutable.blueprint.unit.clone(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    ..Default::default()
                },
                ..Default::default()
            },
            std_def,
            std_hash,
            &creator.signing_key,
        );
        let mut creator_wallet = setup_in_memory_wallet(creator);
        let init_lid =
            crate::Wallet::calculate_local_instance_id(&v_base, &creator.user_id).unwrap();
        creator_wallet.voucher_store.vouchers.insert(
            init_lid.clone(),
            VoucherInstance {
                voucher: v_base.clone(),
                status: VoucherStatus::Incomplete { reasons: vec![] },
                local_instance_id: init_lid.clone(),
            },
        );
        let guarantor_wallet = setup_in_memory_wallet(guarantor);
        let mut sig = VoucherSignature {
            voucher_id: v_base.voucher_id.clone(),
            signature_id: String::new(),
            signer_id: guarantor.user_id.clone(),
            signature: String::new(),
            signature_time: crate::services::utils::get_current_timestamp(),
            role: "guarantor".into(),
            details: None,
            statement: None,
        };
        let fields = (
            &v_base.transactions[0].t_id,
            &sig.signer_id,
            &sig.role,
            &sig.signature_time,
            &sig.details,
        );
        sig.signature_id =
            crypto::get_hash(crate::services::utils::to_canonical_json(&fields).unwrap());
        let cfg = crate::models::secure_container::ContainerConfig::TargetDid(
            creator.user_id.clone(),
            crate::models::secure_container::PrivacyMode::TrialDecryption,
        );
        let container_bytes = guarantor_wallet
            .create_detached_signature_response(
                guarantor,
                &v_base,
                std_def,
                crate::models::signature::DetachedSignature::new(sig),
                None,
                cfg,
            )
            .unwrap();
        creator_wallet
            .process_and_attach_signature(creator, &container_bytes, None)
            .unwrap();
        v_base = creator_wallet
            .voucher_store
            .vouchers
            .get(&init_lid)
            .unwrap()
            .voucher
            .clone();

        let eph_creator = initial_holder_key(creator, &v_base);
        (v_base, eph_creator)
    }

    #[test]
    fn test_11a_claim_exempts_creator_offender_and_blocks_mixed_bundle() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity; // guarantor
        let charlie = &ACTORS.charlie.identity; // holder claiming against Bob
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
        let (v_base, eph_alice) = make_guarantor_backed_voucher(alice, bob, std_def, std_hash);

        let (v_at_charlie, _) = v_base
            .create_transaction_monotonic(
                std_def,
                &alice.user_id,
                &alice.signing_key,
                &eph_alice,
                &charlie.user_id,
                "50.00",
                None,
            )
            .unwrap();

        let mut bob_wallet = setup_in_memory_wallet(bob);
        let alice_ds_pair = make_conflicting_fingerprint_pair(&alice.signing_key, 801, 1, 2);
        let alice_proof = bob_wallet
            .verify_and_create_proof(bob, &alice_ds_pair, None)
            .unwrap()
            .unwrap();
        bob_wallet
            .insert_or_merge_local_proof(
                crate::models::conflict::ProofStoreEntry {
                    proof: alice_proof,
                    local_override: false,
                    local_note: None,
                    conflict_role: crate::models::conflict::ConflictRole::Witness,
                    origin: crate::models::conflict::ProofOrigin::Local,
                },
                Some(bob),
            )
            .unwrap();

        let mut charlie_wallet = setup_in_memory_wallet(charlie);
        let c_lid =
            crate::Wallet::calculate_local_instance_id(&v_at_charlie, &charlie.user_id).unwrap();
        charlie_wallet.voucher_store.vouchers.insert(
            c_lid.clone(),
            VoucherInstance {
                voucher: v_at_charlie,
                status: VoucherStatus::Active,
                local_instance_id: c_lid.clone(),
            },
        );
        let (claim_res, _) = charlie_wallet
            .execute_guarantor_claim(
                charlie,
                std_def,
                &c_lid,
                &bob.user_id,
                "50.00",
                None,
                None,
                L2TransferMode::Offline,
                None,
            )
            .unwrap();
        let mut reg = StandardRegistry::new();
        reg.insert(std_def.immutable.identity.uuid.clone(), std_def.clone())
            .unwrap();
        bob_wallet
            .clone()
            .process_bundle_with_registry_inner(
                bob,
                &claim_res.bundle_bytes,
                None,
                &reg,
                None,
                0,
                false,
            )
            .expect("#11a: Valid guarantor claim from Charlie must succeed even when creator Alice is KnownOffender");

        // Mixed bundle: valid claim + regular voucher created by KnownOffender Alice -> MUST fail!
        let v_other_init = create_voucher_for_manipulation(
            NewVoucherData {
                validity_duration: Some("P5Y".into()),
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    unit: std_def.immutable.blueprint.unit.clone(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    ..Default::default()
                },
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        );
        let eph_other = initial_holder_key(alice, &v_other_init);
        let (v_other, _) = v_other_init
            .create_transaction_monotonic(
                std_def,
                &alice.user_id,
                &alice.signing_key,
                &eph_other,
                &charlie.user_id,
                "10.00",
                None,
            )
            .unwrap();
        let claim_v =
            crate::services::bundle_processor::open_and_verify_bundle(bob, &claim_res.bundle_bytes)
                .unwrap()
                .vouchers
                .pop()
                .unwrap();
        let (mixed_bytes, _) = create_and_encrypt_bundle(
            charlie,
            vec![claim_v, v_other],
            &bob.user_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
        let mixed_err = bob_wallet
            .process_bundle_with_registry_inner(bob, &mixed_bytes, None, &reg, None, 0, false)
            .unwrap_err();
        assert!(
            matches!(
                mixed_err,
                VoucherCoreError::KnownOffenderTransactionBlocked { .. }
            ),
            "Mixed bundle containing non-claim voucher from KnownOffender creator must fail, got: {mixed_err:?}"
        );
    }

    #[test]
    fn test_11c_creator_claim_forbidden() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
        let (v_base, _) = make_guarantor_backed_voucher(alice, bob, std_def, std_hash);

        let mut alice_wallet = setup_in_memory_wallet(alice);
        let a_lid = crate::Wallet::calculate_local_instance_id(&v_base, &alice.user_id).unwrap();
        alice_wallet.voucher_store.vouchers.insert(
            a_lid.clone(),
            VoucherInstance {
                voucher: v_base,
                status: VoucherStatus::Active,
                local_instance_id: a_lid.clone(),
            },
        );
        let creator_err = alice_wallet
            .execute_guarantor_claim(
                alice,
                std_def,
                &a_lid,
                &bob.user_id,
                "50.00",
                None,
                None,
                L2TransferMode::Offline,
                None,
            )
            .unwrap_err();
        assert!(
            matches!(
                creator_err,
                VoucherCoreError::Validation(ValidationError::CreatorClaimForbidden)
            ),
            "Creator claiming guarantor liability on own voucher must fail CreatorClaimForbidden, got: {creator_err:?}"
        );
    }

    #[test]
    fn test_11c_guarantor_self_claim_forbidden() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
        let (v_base, eph_alice) = make_guarantor_backed_voucher(alice, bob, std_def, std_hash);

        let (v_at_bob, _) = v_base
            .create_transaction_monotonic(
                std_def,
                &alice.user_id,
                &alice.signing_key,
                &eph_alice,
                &bob.user_id,
                "50.00",
                None,
            )
            .unwrap();
        let mut bob_wallet = setup_in_memory_wallet(bob);
        let b_lid = crate::Wallet::calculate_local_instance_id(&v_at_bob, &bob.user_id).unwrap();
        bob_wallet.voucher_store.vouchers.insert(
            b_lid.clone(),
            VoucherInstance {
                voucher: v_at_bob,
                status: VoucherStatus::Active,
                local_instance_id: b_lid.clone(),
            },
        );
        let self_err = bob_wallet
            .execute_guarantor_claim(
                bob,
                std_def,
                &b_lid,
                &bob.user_id,
                "50.00",
                None,
                None,
                L2TransferMode::Offline,
                None,
            )
            .unwrap_err();
        assert!(
            matches!(
                self_err,
                VoucherCoreError::Validation(ValidationError::InvalidClaimRecipient { .. })
            ),
            "Guarantor self-claim must fail InvalidClaimRecipient, got: {self_err:?}"
        );
    }

    #[test]
    fn test_partial_creator_return_at_depth_40_two_hop_and_rejects_when_6_splits_exhausted() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);

        // Positive baseline: depth 39 (transactions.len() == 40, between 32 and 128) allows partial return via 2-hop self-split+redeem.
        let (v_40, _) = build_chain_to_depth(alice, bob, charlie, std_def, std_hash, 39);
        assert_eq!(v_40.transactions.len(), 40);
        let mut bob_wallet = setup_in_memory_wallet(bob);
        let lid_40 = crate::Wallet::calculate_local_instance_id(&v_40, &bob.user_id).unwrap();
        bob_wallet.voucher_store.vouchers.insert(
            lid_40.clone(),
            VoucherInstance {
                voucher: v_40,
                status: VoucherStatus::Active,
                local_instance_id: lid_40.clone(),
            },
        );
        let standards = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_def.clone())]);
        let req_40 = MultiTransferRequest::new(
            alice.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid_40.clone(),
                amount_to_send: "30.00".into(),
            }],
        );
        let (bundle_res, _, _) = bob_wallet
            .execute_multi_transfer_and_bundle_deferring_archive(
                bob,
                &standards,
                req_40,
                L2TransferMode::Offline,
            )
            .expect(
                "Partial creator return at len=40 (< 128) must succeed via 2-hop self-split+redeem",
            );
        let opened = crate::services::bundle_processor::open_and_verify_bundle(
            alice,
            &bundle_res.bundle_bytes,
        )
        .unwrap();
        assert_eq!(
            opened.vouchers[0].transactions.last().unwrap().t_type,
            "redeem"
        );
        validate_voucher_against_standard(&opened.vouchers[0], std_def).unwrap();

        // Negative boundary: build a chain with 6 splits and len == 40; partial return must fail with SplitLimitExceeded(7, 6) without mutating wallet.
        let mut v_exhausted = create_voucher_for_manipulation(
            NewVoucherData {
                validity_duration: Some("P5Y".into()),
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
                    unit: std_def.immutable.blueprint.unit.clone(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    ..Default::default()
                },
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        );
        let mut cur_eph = initial_holder_key(alice, &v_exhausted);
        let mut cur_id = alice;
        let mut cur_balance = rust_decimal::Decimal::from(100);
        for hop in 1..=39 {
            let next_id = if hop == 39 || hop % 2 == 1 {
                bob
            } else {
                charlie
            };
            let send_amt = if hop <= crate::models::voucher::MAX_SPLITS_PER_PATH {
                cur_balance -= rust_decimal::Decimal::from(5);
                format!("{}.00", cur_balance)
            } else {
                format!("{}.00", cur_balance)
            };
            let (next_v, secrets) = v_exhausted
                .create_transaction_monotonic(
                    std_def,
                    &cur_id.user_id,
                    &cur_id.signing_key,
                    &cur_eph,
                    &next_id.user_id,
                    &send_amt,
                    None,
                )
                .unwrap();
            let rec_seed =
                crypto::decode_bs58_fixed::<32>(secrets.recipient_seed.as_str(), "seed").unwrap();
            cur_eph = derive_owned_ephemeral_key(&next_id.signing_key, &rec_seed).unwrap();
            cur_id = next_id;
            v_exhausted = next_v;
        }
        assert_eq!(v_exhausted.transactions.len(), 40);
        assert_eq!(
            v_exhausted.split_count(),
            crate::models::voucher::MAX_SPLITS_PER_PATH
        );

        let mut bob_wallet_ex = setup_in_memory_wallet(bob);
        let lid_ex =
            crate::Wallet::calculate_local_instance_id(&v_exhausted, &bob.user_id).unwrap();
        bob_wallet_ex.voucher_store.vouchers.insert(
            lid_ex.clone(),
            VoucherInstance {
                voucher: v_exhausted,
                status: VoucherStatus::Active,
                local_instance_id: lid_ex.clone(),
            },
        );
        let req_ex = MultiTransferRequest::new(
            alice.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid_ex.clone(),
                amount_to_send: "20.00".into(),
            }],
        );
        let err_ex = bob_wallet_ex
            .execute_multi_transfer_and_bundle_deferring_archive(
                bob,
                &standards,
                req_ex,
                L2TransferMode::Offline,
            )
            .unwrap_err();
        assert!(
            matches!(
                err_ex,
                VoucherCoreError::Validation(ValidationError::SplitLimitExceeded {
                    splits: 7,
                    max: 6
                })
            ),
            "Partial creator return on 6-split voucher must fail with SplitLimitExceeded(7, 6), got: {err_ex:?}"
        );
        assert!(
            bob_wallet_ex.voucher_store.vouchers.contains_key(&lid_ex),
            "Failed 2-hop split must leave wallet voucher store unmodified"
        );
    }

    #[test]
    fn test_partial_non_creator_transfer_at_40_splits_directly_and_creator_partial_at_128_requires_redeem()
     {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
        let standards = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_def.clone())]);

        // 1. Non-creator partial transfer at len == 40 (>= 32, < 128) must perform a normal 1-hop split to Charlie (not 2-hop self-split+redeem).
        let (v_40, _) = build_chain_to_depth(alice, bob, charlie, std_def, std_hash, 39);
        assert_eq!(v_40.transactions.len(), 40);
        let mut bob_wallet_40 = setup_in_memory_wallet(bob);
        let lid_40 = crate::Wallet::calculate_local_instance_id(&v_40, &bob.user_id).unwrap();
        bob_wallet_40.voucher_store.vouchers.insert(
            lid_40.clone(),
            VoucherInstance {
                voucher: v_40,
                status: VoucherStatus::Active,
                local_instance_id: lid_40.clone(),
            },
        );
        let req_charlie = MultiTransferRequest::new(
            charlie.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid_40,
                amount_to_send: "30.00".into(),
            }],
        );
        let (bundle_res, _, _) = bob_wallet_40
            .execute_multi_transfer_and_bundle_deferring_archive(
                bob,
                &standards,
                req_charlie,
                L2TransferMode::Offline,
            )
            .expect("Partial transfer to non-creator at len=40 must succeed as normal 1-hop split");
        let opened = crate::services::bundle_processor::open_and_verify_bundle(
            charlie,
            &bundle_res.bundle_bytes,
        )
        .unwrap();
        assert_eq!(
            opened.vouchers[0].transactions.last().unwrap().t_type,
            "split"
        );
        assert_eq!(opened.vouchers[0].transactions.len(), 41);
        validate_voucher_against_standard(&opened.vouchers[0], std_def).unwrap();

        // 2. Partial return to creator at len == 128 (exact SPLIT_CONSOLIDATION_DEPTH_THRESHOLD) must NOT enter 2-hop self-split,
        //    failing with RedeemRequiredInConsolidationZone (not SplitForbiddenInConsolidationZone).
        let (v_128, _) = build_chain_to_depth(alice, bob, charlie, std_def, std_hash, 127);
        assert_eq!(v_128.transactions.len(), 128);
        let mut bob_wallet_128 = setup_in_memory_wallet(bob);
        let lid_128 = crate::Wallet::calculate_local_instance_id(&v_128, &bob.user_id).unwrap();
        bob_wallet_128.voucher_store.vouchers.insert(
            lid_128.clone(),
            VoucherInstance {
                voucher: v_128,
                status: VoucherStatus::Active,
                local_instance_id: lid_128.clone(),
            },
        );
        let req_alice_128 = MultiTransferRequest::new(
            alice.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid_128,
                amount_to_send: "30.00".into(),
            }],
        );
        let err_128 = bob_wallet_128
            .execute_multi_transfer_and_bundle_deferring_archive(
                bob,
                &standards,
                req_alice_128,
                L2TransferMode::Offline,
            )
            .unwrap_err();
        assert!(
            matches!(
                err_128,
                VoucherCoreError::Validation(ValidationError::RedeemRequiredInConsolidationZone {
                    depth: 128,
                    threshold: 32
                })
            ),
            "Partial creator return at len=128 must bypass 2-hop self-split and fail with RedeemRequiredInConsolidationZone(128, 32), got: {err_128:?}"
        );
    }
}
