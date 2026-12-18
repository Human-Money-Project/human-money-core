use std::collections::HashMap;

use human_money_core::MnemonicLanguage;
use human_money_core::app_service::AppService;
use human_money_core::error::{AppError, ValidationError, VoucherCoreError};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::services::crypto::{
    self, decode_bs58_fixed, derive_stealth_secret_and_commitment,
};
use human_money_core::services::voucher_validation::StandardRegistry;
use human_money_core::storage::StorageError;
use human_money_core::test_utils::{
    self, ACTORS, MINUTO_STANDARD, REGULAR_TEST_STANDARD, create_guarantor_signature_data,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::{MultiTransferRequest, SourceTransfer};
use human_money_core::{UserIdentity, set_signature_bypass};
use rust_decimal::Decimal;
use tempfile::{TempDir, tempdir};

fn build_anchored_voucher_with_two_guarantors(
    layer2_anchor: [u8; 32],
) -> (Voucher, crypto::EphemeralKey) {
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let creator = &ACTORS.alice.identity;
    let data2 = NewVoucherData {
        creator_profile: PublicProfile {
            id: Some(creator.user_id.clone()),
            first_name: Some("Alice".into()),
            ..Default::default()
        },
        nominal_value: ValueDefinition {
            unit: std_def.immutable.blueprint.unit.clone(),
            amount: "100.00".to_string(),
            abbreviation: Some(std_def.display_abbreviation().to_string()),
            description: None,
        },
        validity_duration: Some("P2Y".to_string()),
        non_redeemable_test_voucher: false,
        collateral: None,
        layer2_anchor: Some(layer2_anchor),
        required_signatures: std::collections::BTreeMap::new(),
    };
    let mut voucher = Voucher::create_with_key(data2, std_def, std_hash, &creator.signing_key)
        .expect("create anchored FreeTaler voucher");

    let init_t_id = voucher.transactions[0].t_id.clone();
    for (g_user, gender) in [
        (&ACTORS.guarantor1.identity, "1"),
        (&ACTORS.guarantor2.identity, "2"),
    ] {
        let sig_data = create_guarantor_signature_data(g_user, gender, &voucher.voucher_id);
        let details = sig_data.signature.details.clone();
        let signed_g = sig_data
            .complete_and_sign(g_user, details, &voucher.voucher_id, &init_t_id)
            .unwrap();
        voucher.signatures.push(signed_g.into_inner());
    }

    let nonce_bytes = decode_bs58_fixed::<16>(&voucher.voucher_nonce, "voucher_nonce").unwrap();
    let init_sender_ephem =
        crypto::derive_holder_ephemeral_key(&creator.signing_key, &nonce_bytes).unwrap();
    (voucher, init_sender_ephem)
}

fn setup_bob_app_with_anchored_voucher(
    anchor_id: [u8; 32],
    std_map: &HashMap<String, String>,
) -> (TempDir, AppService, String) {
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let creator = &ACTORS.alice.identity;
    let tmp_bob = TempDir::new().unwrap();
    let mut app_bob = AppService::new(tmp_bob.path()).unwrap();
    app_bob
        .create_profile(
            "bob",
            test_utils::mnemonics::BOB,
            None,
            "pw",
            MnemonicLanguage::English,
            "dev".into(),
            true,
            human_money_core::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
    let app_bob_uid = app_bob
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let (v_init_app, init_app_sk) = build_anchored_voucher_with_two_guarantors(anchor_id);
    let (v_for_app_bob, _) = v_init_app
        .create_transfer_transaction(
            std_def,
            &creator.user_id,
            &creator.signing_key,
            init_app_sk,
            &app_bob_uid,
            "100.00",
            Some(true),
        )
        .unwrap();
    let mut wallet_alice = test_utils::setup_in_memory_wallet(creator);
    let (bundle_to_bob, _) = wallet_alice
        .create_and_encrypt_transaction_bundle(
            creator,
            vec![v_for_app_bob],
            &app_bob_uid,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    let bob_recv = app_bob
        .receive_bundle(&bundle_to_bob, std_map, None, Some("pw"), false)
        .unwrap();
    (tmp_bob, app_bob, bob_recv.involved_vouchers[0].clone())
}

fn assert_guarantor_claim_received(
    guarantor: &UserIdentity,
    bundle_bytes: &[u8],
    std_defs: &HashMap<String, VoucherStandardDefinition>,
    expected_amount: &str,
) {
    let mut wallet_g = test_utils::setup_in_memory_wallet(guarantor);
    let res = wallet_g
        .process_encrypted_transaction_bundle(guarantor, bundle_bytes, None, std_defs)
        .expect("guarantor receives claim bundle");
    let inst = &wallet_g.voucher_store.vouchers[&res.involved_vouchers[0]].voucher;
    assert_eq!(inst.transactions.last().unwrap().t_type, "claim");
    assert_eq!(inst.transactions.last().unwrap().amount, expected_amount);
    assert_eq!(
        inst.spendable_balance(Some(&guarantor.user_id), None),
        Decimal::ZERO
    );
}

#[test]
fn test_core021_tx_claim_partial_split_and_validator_guards() {
    set_signature_bypass(false);

    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let ft_toml = human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML.clone();
    let std_map: HashMap<String, String> =
        [(std_def.immutable.identity.uuid.clone(), ft_toml.clone())]
            .into_iter()
            .collect();

    let (creator, g1, g2, bob, charlie) = (
        &ACTORS.alice.identity,
        &ACTORS.guarantor1.identity,
        &ACTORS.guarantor2.identity,
        &ACTORS.bob.identity,
        &ACTORS.charlie.identity,
    );
    let anchor_id = [0x55; 32];
    let (v_init, init_ephem_sk) = build_anchored_voucher_with_two_guarantors(anchor_id);
    assert!(v_init.is_guarantor_user_id(&g1.user_id));
    assert!(v_init.is_guarantor_user_id(&g2.user_id));
    assert!(!v_init.is_guarantor_user_id(&charlie.user_id));
    assert!(!v_init.is_guarantor_user_id(&creator.user_id));

    let (v_at_bob, bob_secrets) = v_init
        .create_transfer_transaction(
            std_def,
            &creator.user_id,
            &creator.signing_key,
            init_ephem_sk,
            &bob.user_id,
            "100.00",
            Some(true),
        )
        .unwrap();
    let (_tmp_bob, mut app_bob, bob_local_id) =
        setup_bob_app_with_anchored_voucher(anchor_id, &std_map);

    // 1. Negative: direct create_claim_transaction / AppService claim to non-guarantor Charlie MUST fail.
    let bob_seed_arr = decode_bs58_fixed::<32>(&bob_secrets.recipient_seed, "seed").unwrap();
    let (bx, bh, bp, bc, _bvk) =
        derive_stealth_secret_and_commitment(&bob.signing_key, &bob_seed_arr).unwrap();
    let bob_ephem =
        crypto::EphemeralKey::from_stealth_components(*bx, *bh, bp, bc, bob_seed_arr).unwrap();
    assert!(matches!(
        v_at_bob.create_claim_transaction(
            std_def,
            &bob.user_id,
            &bob.signing_key,
            &bob_ephem,
            &charlie.user_id,
            "100.00",
            Some(true),
        ),
        Err(VoucherCoreError::Validation(
            ValidationError::InvalidClaimRecipient { .. }
        ))
    ));
    let claim_non_guarantor = app_bob.create_guarantor_claim_bundle(
        &bob_local_id,
        &charlie.user_id,
        "100.00",
        &ft_toml,
        Some(true),
        None,
        human_money_core::L2TransferMode::Offline,
        None,
        Some("pw"),
    );
    assert!(
        matches!(
            claim_non_guarantor,
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidClaimRecipient { .. }
            ))
        ),
        "Expected InvalidClaimRecipient from create_guarantor_claim_bundle, got: {:?}",
        claim_non_guarantor
    );

    let mut tmp_v = v_at_bob
        .create_claim_transaction(
            std_def,
            &bob.user_id,
            &bob.signing_key,
            &bob_ephem,
            &g1.user_id,
            "100.00",
            Some(true),
        )
        .unwrap()
        .0;
    tmp_v.transactions.last_mut().unwrap().recipient_id = charlie.user_id.clone();
    assert!(matches!(
        human_money_core::services::voucher_validation::verify_transactions(&tmp_v, std_def),
        Err(VoucherCoreError::Validation(
            ValidationError::InvalidClaimRecipient { .. }
        ))
    ));

    // 2. Partial split claims across TWO guarantors (60.00 -> G1, remaining 40.00 -> G2).
    let (claim1, _) = app_bob
        .create_guarantor_claim_bundle(
            &bob_local_id,
            &g1.user_id,
            "60.00",
            &ft_toml,
            Some(true),
            Some("Partial claim #1".into()),
            human_money_core::L2TransferMode::Offline,
            None,
            Some("pw"),
        )
        .expect("partial claim to guarantor 1 must succeed");
    let bal1 = app_bob
        .with_wallet_and_identity(|w, id| w.get_total_balance_by_currency(id))
        .unwrap();
    assert_eq!(bal1.len(), 1);
    assert_eq!(bal1[0].total_amount, "40.00");

    let change_id = app_bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, inst)| matches!(inst.status, VoucherStatus::Active))
                .map(|(k, _)| k.clone())
                .unwrap()
        })
        .unwrap();
    let (claim2, _) = app_bob
        .create_guarantor_claim_bundle(
            &change_id,
            &g2.user_id,
            "40.00",
            &ft_toml,
            Some(true),
            Some("Partial claim #2".into()),
            human_money_core::L2TransferMode::Offline,
            None,
            Some("pw"),
        )
        .expect("partial claim to guarantor 2 must succeed");
    assert!(
        app_bob
            .with_wallet_and_identity(|w, id| w.get_total_balance_by_currency(id))
            .unwrap()
            .is_empty()
    );

    let registry = StandardRegistry::from_toml_map(&std_map).unwrap();
    let std_defs: HashMap<String, VoucherStandardDefinition> = [(
        std_def.immutable.identity.uuid.clone(),
        registry
            .get(&std_def.immutable.identity.uuid)
            .unwrap()
            .clone(),
    )]
    .into_iter()
    .collect();
    assert_guarantor_claim_received(g1, &claim1.bundle_bytes, &std_defs, "60.00");
    assert_guarantor_claim_received(g2, &claim2.bundle_bytes, &std_defs, "40.00");
    assert!(
        MINUTO_STANDARD
            .0
            .immutable
            .features
            .allowed_t_types
            .contains(&"claim".to_string())
    );
}

#[test]
fn require_access_mode_supports_timeout_zero_pin_and_master_override() {
    use human_money_core::{AccessMode, SecondaryScope};

    let tmp = tempdir().unwrap();
    let mut svc = AppService::new(tmp.path()).unwrap();
    let phrase = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    svc.create_profile(
        "PinTest",
        &phrase,
        None,
        "master-secret-123",
        MnemonicLanguage::English,
        "dev-1".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    svc.enable_secondary_auth("master-secret-123", "123456", SecondaryScope::DailyPay)
        .unwrap();
    let folder = svc.list_profiles().unwrap()[0].folder_name.clone();
    svc.logout();

    // Log in with DailyPay PIN without creating a session cache (simulates timeout = 0)
    let granted = svc
        .login_with_secondary(&folder, "123456", false, "dev-1".to_string())
        .unwrap();
    assert_eq!(granted, AccessMode::DailyPay);

    // DailyPay PIN satisfies DailyPay without session cache
    assert!(
        svc.require_access_mode(AccessMode::DailyPay, Some("123456"))
            .is_ok()
    );
    // DailyPay PIN does NOT satisfy Full -> InsufficientAccessMode
    let res_pin_full = svc.require_access_mode(AccessMode::Full, Some("123456"));
    assert!(
        matches!(
            res_pin_full,
            Err(VoucherCoreError::App(AppError::InsufficientAccessMode { ref required, ref current }))
                if required == "full" && current == "dailyPay"
        ),
        "Expected InsufficientAccessMode(full vs dailyPay), got: {:?}",
        res_pin_full
    );
    // Master password satisfies Full even from DailyPay session with timeout = 0
    assert!(
        svc.require_access_mode(AccessMode::Full, Some("master-secret-123"))
            .is_ok()
    );
    // Wrong master password cannot step up to Full
    let res_wrong_full = svc.require_access_mode(AccessMode::Full, Some("wrong-pin"));
    assert!(
        matches!(
            res_wrong_full,
            Err(VoucherCoreError::App(AppError::InsufficientAccessMode { ref required, ref current }))
                if required == "full" && current == "dailyPay"
        ),
        "Expected InsufficientAccessMode(full vs dailyPay) for wrong secret, got: {:?}",
        res_wrong_full
    );
    // Wrong PIN still fails storage authentication when no session cache exists (timeout = 0)
    let res_save_wrong = svc.save_blob(
        human_money_core::StorageTier::Sealed,
        "test_k",
        b"val",
        Some("wrong-pin"),
    );
    assert!(
        matches!(
            res_save_wrong,
            Err(VoucherCoreError::Storage(
                StorageError::AuthenticationFailed
            ))
        ),
        "Expected AuthenticationFailed, got: {:?}",
        res_save_wrong
    );
}

fn make_real_double_spend_proof(
    offender_identity: &human_money_core::UserIdentity,
    offender_mnemonic: &str,
) -> human_money_core::models::conflict::ProofOfDoubleSpend {
    let (_std_def, _) = &*REGULAR_TEST_STANDARD;
    let ft_toml = human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML.clone();
    let mut stds = HashMap::new();
    stds.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        ft_toml.clone(),
    );

    let dir_a = tempdir().unwrap();
    let dir_b = tempdir().unwrap();
    let dir_recv = tempdir().unwrap();

    let mut off_a = AppService::new(dir_a.path()).unwrap();
    off_a
        .create_profile(
            "offA",
            offender_mnemonic,
            None,
            "pw",
            MnemonicLanguage::English,
            "d1".into(),
            true,
            human_money_core::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
    let mut off_b = AppService::new(dir_b.path()).unwrap();
    off_b
        .create_profile(
            "offB",
            offender_mnemonic,
            None,
            "pw",
            MnemonicLanguage::English,
            "d2".into(),
            true,
            human_money_core::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
    let (mut recv, _) =
        test_utils::setup_service_with_profile(dir_recv.path(), &ACTORS.guarantor1, "G1", "pw");
    let off_uid_a = off_a.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let off_uid_b = off_b.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let recv_uid = recv.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let _ = offender_identity;

    // Issue identical voucher on off_a, clone state by transferring from Alice into off_a and off_b
    let (alice_v, alice_sk) = build_anchored_voucher_with_two_guarantors([0x11; 32]);
    let mut w_alice = test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);
    let (v_for_off, _) = alice_v
        .create_transfer_transaction(
            &REGULAR_TEST_STANDARD.0,
            &ACTORS.alice.identity.user_id,
            &ACTORS.alice.identity.signing_key,
            alice_sk,
            &off_uid_a,
            "50.00",
            Some(true),
        )
        .unwrap();
    let (to_off_a, _) = w_alice
        .create_and_encrypt_transaction_bundle(
            &ACTORS.alice.identity,
            vec![v_for_off.clone()],
            &off_uid_a,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    assert_eq!(off_uid_a, off_uid_b);
    let r_a = off_a
        .receive_bundle(&to_off_a, &stds, None, Some("pw"), false)
        .unwrap();
    let r_b = off_b
        .receive_bundle(&to_off_a, &stds, None, Some("pw"), false)
        .unwrap();

    let b1 = off_a
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: recv_uid.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: r_a.involved_vouchers[0].clone(),
                    amount_to_send: "20.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
                allow_known_offender_recipient: false,
            },
            &stds,
            None,
            Some("pw"),
        )
        .unwrap();
    let b2 = off_b
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: recv_uid,
                sources: vec![SourceTransfer {
                    local_instance_id: r_b.involved_vouchers[0].clone(),
                    amount_to_send: "30.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
                allow_known_offender_recipient: false,
            },
            &stds,
            None,
            Some("pw"),
        )
        .unwrap();

    recv.receive_bundle(&b1.bundle_bytes, &stds, None, Some("pw"), false)
        .unwrap();
    recv.receive_bundle(&b2.bundle_bytes, &stds, None, Some("pw"), false)
        .unwrap();
    recv.with_wallet(|w| w.proof_store.proofs.values().next().unwrap().proof.clone())
        .unwrap()
}

#[test]
fn detached_signature_requires_full_access_and_rejects_known_offender_creator() {
    use human_money_core::models::secure_container::{ContainerConfig, PrivacyMode};
    use human_money_core::{AccessMode, SecondaryScope};

    set_signature_bypass(false);

    let dir_creator = tempdir().unwrap();
    let dir_signer = tempdir().unwrap();
    let (mut app_creator, _) = test_utils::setup_service_with_profile(
        dir_creator.path(),
        &ACTORS.charlie,
        "Charlie",
        "pw",
    );
    let (mut app_signer, _) =
        test_utils::setup_service_with_profile(dir_signer.path(), &ACTORS.guarantor1, "G1", "pw");

    app_signer
        .enable_secondary_auth("pw", "123456", SecondaryScope::DailyPay)
        .unwrap();
    let signer_folder = app_signer.list_profiles().unwrap()[0].folder_name.clone();

    let (minuto_std, _) = &*MINUTO_STANDARD;
    let minuto_toml =
        test_utils::generate_signed_standard_toml("voucher_standards/minuto_v1/standard.toml");
    let creator_uid = app_creator
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    let mut voucher = app_creator
        .create_new_voucher(
            &minuto_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(creator_uid.clone()),
                    first_name: Some("Charlie".into()),
                    last_name: Some("Tester".into()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: minuto_std.immutable.blueprint.unit.clone(),
                    amount: "60".into(),
                    abbreviation: Some(minuto_std.display_abbreviation().to_string()),
                    description: Some("60 Minuten".into()),
                },
                validity_duration: Some("P3Y".into()),
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    // Adjust profile on creator and clear non-ASCII test issues by using ACTORS.charlie
    voucher.creator_profile.id = Some(creator_uid.clone());

    // 1. Secondary DailyPay session MUST reject create_detached_signature_response_bundle
    app_signer.logout();
    let granted = app_signer
        .login_with_secondary(&signer_folder, "123456", false, "test-id".into())
        .unwrap();
    assert_eq!(granted, AccessMode::DailyPay);
    let signer_details = app_signer
        .with_wallet(|w| w.profile.to_public_profile_with_id(false))
        .unwrap();
    let err_daily = app_signer
        .create_detached_signature_response_bundle(
            &voucher,
            "guarantor",
            &minuto_toml,
            None,
            Some(signer_details.clone()),
            ContainerConfig::TargetDid(creator_uid.clone(), PrivacyMode::TrialDecryption),
            Some("123456"),
        )
        .unwrap_err();
    assert!(
        matches!(
            err_daily,
            VoucherCoreError::App(AppError::InsufficientAccessMode { ref required, ref current })
                if required == "full" && current == "dailyPay"
        ),
        "expected Full access mode error, got: {err_daily:?}"
    );

    // 2. Full access succeeds while creator is clean
    app_signer.logout();
    app_signer
        .login(&signer_folder, "pw", true, "test-id".into())
        .unwrap();
    assert!(
        app_signer
            .create_detached_signature_response_bundle(
                &voucher,
                "guarantor",
                &minuto_toml,
                None,
                Some(signer_details.clone()),
                ContainerConfig::TargetDid(creator_uid.clone(), PrivacyMode::TrialDecryption),
                Some("pw"),
            )
            .is_ok()
    );

    // 3. When voucher creator is flagged KnownOffender, signing MUST be blocked
    let ds_proof =
        make_real_double_spend_proof(&ACTORS.charlie.identity, test_utils::mnemonics::CHARLIE);
    app_signer.import_proof(ds_proof, Some("pw")).unwrap();
    let err_off = app_signer
        .create_detached_signature_response_bundle(
            &voucher,
            "guarantor",
            &minuto_toml,
            None,
            Some(signer_details),
            ContainerConfig::TargetDid(creator_uid, PrivacyMode::TrialDecryption),
            Some("pw"),
        )
        .unwrap_err();
    assert!(matches!(
        err_off,
        human_money_core::Error::KnownOffenderTransactionBlocked { .. }
    ));
}
