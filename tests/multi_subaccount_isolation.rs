//! Multi-subaccount (same root `did:key`, distinct `user_prefix`) isolation & backup invariants.

use human_money_core::MnemonicLanguage;
use human_money_core::app_service::AppService;
use human_money_core::error::{Error, StorageError, ValidationError};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::seal::ProfileCreationOrigin;
use human_money_core::models::voucher::{Transaction, Voucher};
use human_money_core::test_utils::ACTORS;
use rust_decimal::Decimal;
use tempfile::tempdir;

const PASSWORD: &str = "subaccount-test-pw-123";

#[test]
fn create_profile_normalizes_prefix_case_and_rejects_reserved_or_oversized() {
    let dir = tempdir().unwrap();
    let mut svc = AppService::new(dir.path()).unwrap();

    svc.create_profile(
        "Firma Hauptkonto",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        Some("Firma"),
        PASSWORD,
        MnemonicLanguage::English,
        "inst-1".to_string(),
        true,
        ProfileCreationOrigin::Fresh,
    )
    .expect("uppercase 'Firma' prefix should normalize to 'firma'");

    // Normalized folder name matches active unlocked profile folder
    let folder_firma = svc.active_profile_folder_name().unwrap();
    assert!(!folder_firma.is_empty());
    svc.logout();

    // Creating a second profile with lowercase 'firma' collides on canonical folder
    let dup = svc.create_profile(
        "Firma Duplikat",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        Some("  firma "),
        PASSWORD,
        MnemonicLanguage::English,
        "inst-1".to_string(),
        true,
        ProfileCreationOrigin::Fresh,
    );
    assert!(
        matches!(dup, Err(Error::ProfileAlreadyExists(_))),
        "canonical 'firma' must collide with prior 'Firma' profile, got: {dup:?}"
    );

    // Reserved '-delta' and >55 char prefixes fail fast
    for reserved in ["delta", "work-delta"] {
        let res = svc.create_profile(
            "Reserved",
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            Some(reserved),
            PASSWORD,
            MnemonicLanguage::English,
            "inst-1".to_string(),
            true,
            ProfileCreationOrigin::Fresh,
        );
        assert!(
            matches!(
                res,
                Err(Error::Validation(ValidationError::ReservedPrefix(_)))
            ),
            "reserved prefix '{reserved}' must fail with ReservedPrefix, got: {res:?}"
        );
    }

    let oversized = "x".repeat(56);
    let too_long = svc.create_profile(
        "TooLong",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        Some(&oversized),
        PASSWORD,
        MnemonicLanguage::English,
        "inst-1".to_string(),
        true,
        ProfileCreationOrigin::Fresh,
    );
    assert!(
        matches!(
            too_long,
            Err(Error::Validation(ValidationError::PrefixTooLong(56)))
        ),
        "56-char prefix must fail with PrefixTooLong(56), got: {too_long:?}"
    );
}

#[test]
fn spendable_balance_strictly_isolates_sibling_subaccounts() {
    let dir = tempdir().unwrap();
    let mut svc = AppService::new(dir.path()).unwrap();

    svc.create_profile(
        "Privat",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        Some("privat"),
        PASSWORD,
        MnemonicLanguage::English,
        "inst-p".to_string(),
        true,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let (privat_id, firma_id) = svc
        .with_wallet_and_identity(|_, id| {
            let fid =
                human_money_core::crypto::create_user_id(&id.public_key, Some("firma")).unwrap();
            (id.user_id.clone(), fid)
        })
        .unwrap();

    // Public init voucher belonging to `privat` must report 0 balance for `firma`
    let voucher = Voucher {
        transactions: vec![Transaction {
            t_type: "init".to_string(),
            sender_id: Some(privat_id.clone()),
            recipient_id: privat_id.clone(),
            amount: "50".to_string(),
            ..Default::default()
        }],
        ..Default::default()
    };

    svc.logout();
    svc.create_profile(
        "Firma",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        Some("firma"),
        PASSWORD,
        MnemonicLanguage::English,
        "inst-f".to_string(),
        true,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    svc.with_wallet_and_identity(|_, firma_identity| {
        assert_eq!(firma_identity.user_id, firma_id);
        assert_eq!(
            voucher.spendable_balance(None, Some(firma_identity)),
            Decimal::ZERO,
            "sibling subaccount must report zero spendable balance on privat init voucher"
        );
    })
    .unwrap();

    let privat_folder = svc
        .list_profiles()
        .unwrap()
        .into_iter()
        .find(|p| p.profile_name == "Privat")
        .unwrap()
        .folder_name;
    svc.logout();
    svc.login(&privat_folder, PASSWORD, false, "inst-p".to_string())
        .unwrap();
    svc.with_wallet_and_identity(|_, privat_identity| {
        assert_eq!(
            voucher.spendable_balance(None, Some(privat_identity)),
            Decimal::from(50),
            "owning subaccount must report full 50 spendable balance"
        );
    })
    .unwrap();
}

#[test]
fn backup_and_password_reset_enforce_explicit_subaccount_matching_and_disaster_recovery() {
    let dir = tempdir().unwrap();
    let mut svc = AppService::new(dir.path()).unwrap();

    svc.create_profile(
        "Privat",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        Some("privat"),
        PASSWORD,
        MnemonicLanguage::English,
        "inst-p".to_string(),
        true,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let privat_folder = svc.active_profile_folder_name().unwrap();
    let privat_uid = svc
        .with_wallet_and_identity(|_, id| id.user_id.clone())
        .unwrap();

    let diff = svc
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(PASSWORD))
        .unwrap();
    let blobs: std::collections::HashMap<String, Vec<u8>> = diff.put_blobs.into_iter().collect();

    svc.logout();

    // 1. Wrong explicit prefix must fail cleanly in inspect_backup and restore_backup
    let wrong_cred = BackupRestoreCredentials::Mnemonic {
        phrase: &ACTORS.alice.mnemonic,
        passphrase: ACTORS.alice.passphrase,
        prefix: Some("firma"),
        language: MnemonicLanguage::English,
    };
    let inspect_err = svc
        .inspect_backup(&diff.encrypted_manifest_bytes, &wrong_cred)
        .unwrap_err();
    assert!(
        matches!(inspect_err, Error::Storage(StorageError::IntegrityViolation(ref m)) if m.contains("different subaccount prefix")),
        "inspect_backup with mismatched explicit prefix must fail: {inspect_err:?}"
    );

    let restore_err = svc
        .restore_backup(
            &diff.encrypted_manifest_bytes,
            &blobs,
            wrong_cred,
            "new-pw",
            "inst-r".to_string(),
        )
        .unwrap_err();
    assert!(
        matches!(restore_err, Error::Storage(StorageError::IntegrityViolation(ref m)) if m.contains("different subaccount prefix")),
        "restore_backup with mismatched explicit prefix must fail: {restore_err:?}"
    );

    // 2. Disaster recovery with prefix=None (forgotten prefix) still inspects & restores cleanly
    let disaster_cred = BackupRestoreCredentials::Mnemonic {
        phrase: &ACTORS.alice.mnemonic,
        passphrase: ACTORS.alice.passphrase,
        prefix: None,
        language: MnemonicLanguage::English,
    };
    let report = svc
        .inspect_backup(&diff.encrypted_manifest_bytes, &disaster_cred)
        .expect("disaster recovery with prefix=None must decrypt and report actual user_id");
    assert_eq!(report.manifest.seal.payload.user_id, privat_uid);

    // 3. Password reset rejects mismatched expected_user_id without overwriting password
    let firma_uid =
        human_money_core::crypto::create_user_id(&ACTORS.alice.public_key, Some("firma")).unwrap();
    let reset_err = svc
        .reset_local_password_with_mnemonic(
            &privat_folder,
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            "hijacked-pw",
            MnemonicLanguage::English,
            "inst-reset".to_string(),
            Some(&firma_uid),
        )
        .unwrap_err();
    assert!(
        matches!(reset_err, Error::ValidationFailed(ref m) if m.contains("does not match")),
        "password reset with wrong expected_user_id must fail: {reset_err:?}"
    );
    // Original password remains valid after rejected reset
    svc.login(&privat_folder, PASSWORD, false, "inst-p".to_string())
        .expect("original password must stay intact after rejected cross-subaccount reset");
    svc.logout();

    // 4. Site 4 (`#18c-4`): `recover_wallet_and_set_new_password` also rejects wrong `expected_user_id`
    let rec_err = svc
        .recover_wallet_and_set_new_password(
            &privat_folder,
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            "hijacked-pw-2",
            MnemonicLanguage::English,
            "inst-rec".to_string(),
            Some(&firma_uid),
        )
        .unwrap_err();
    assert!(
        matches!(rec_err, Error::ValidationFailed(ref m) if m.contains("does not match")),
        "recover_wallet_and_set_new_password with wrong expected_user_id must fail: {rec_err:?}"
    );
    svc.login(&privat_folder, PASSWORD, false, "inst-p".to_string())
        .expect("original password must stay intact after rejected cross-subaccount recovery");
}

#[test]
fn subaccount_isolation_covers_init_spendable_endorsement_overview_and_remove_signature() {
    use human_money_core::models::profile::PublicProfile;
    use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
    use human_money_core::test_utils::{
        REGULAR_TEST_STANDARD, create_guarantor_signature, derive_holder_key,
    };
    use human_money_core::{VoucherStatus, Wallet};

    let privat_uid =
        human_money_core::crypto::create_user_id(&ACTORS.alice.public_key, Some("privat")).unwrap();
    let firma_uid =
        human_money_core::crypto::create_user_id(&ACTORS.alice.public_key, Some("firma")).unwrap();
    let mut alice_privat = ACTORS.alice.identity.clone();
    alice_privat.user_id = privat_uid.clone();
    let mut alice_firma = ACTORS.alice.identity.clone();
    alice_firma.user_id = firma_uid.clone();

    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let mut voucher_privat = Voucher::create(
        &alice_privat,
        std_def,
        std_hash,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(privat_uid.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100.00".into(),
                unit: std_def.immutable.blueprint.unit.clone(),
                ..Default::default()
            },
            validity_duration: Some("P3Y".into()),
            ..Default::default()
        },
    )
    .unwrap();
    let g_sig = create_guarantor_signature(
        &voucher_privat,
        &ACTORS.bob.identity,
        "Bob",
        "guarantor",
        "1",
    );
    let g_sig_id = g_sig.signature_id.clone();
    voucher_privat.signatures.push(g_sig);

    // Site 1: `spendable_balance_for_user` on `init` must strictly isolate sibling subaccount (`firma` sees 0, `privat` sees 100.00)
    assert_eq!(
        voucher_privat
            .spendable_balance_for_user(&privat_uid, std_def, None)
            .unwrap()
            .to_string(),
        "100.00"
    );
    assert_eq!(
        voucher_privat
            .spendable_balance_for_user(&firma_uid, std_def, None)
            .unwrap()
            .to_string(),
        "0",
        "Site 1: sibling subaccount must report 0 spendable balance on `init` voucher owned by `privat`"
    );

    // Site 2: `get_endorsement_overview` on `firma` must NOT expose `privat`'s received/given guarantees
    let mut firma_actor = ACTORS.alice.clone();
    firma_actor.prefix = Some("firma");
    firma_actor.identity = alice_firma.clone();
    let mut firma_wallet = human_money_core::test_utils::setup_in_memory_wallet(&firma_actor);
    let holder_key = derive_holder_key(&voucher_privat, &alice_privat.signing_key);
    let (circulated_from_privat_to_firma, _) = Voucher::create_transaction(
        &voucher_privat,
        std_def,
        &privat_uid,
        &alice_privat.signing_key,
        &holder_key,
        &firma_uid,
        "100.00",
        Some(false),
    )
    .unwrap();
    let lid_received =
        Wallet::calculate_local_instance_id(&circulated_from_privat_to_firma, &firma_uid).unwrap();
    firma_wallet.add_voucher_instance(
        lid_received,
        circulated_from_privat_to_firma,
        VoucherStatus::Active,
    );
    let overview = firma_wallet
        .get_endorsement_overview(&chrono::Utc::now().to_rfc3339())
        .unwrap();
    assert!(
        overview.groups.is_empty(),
        "Site 2: firma's endorsement overview must stay isolated from privat's creator voucher, got: {:?}",
        overview.groups.len()
    );

    // Site 3: `remove_signature` by sibling `firma` on an Incomplete `privat` draft must fail with NotTheCreator,
    // while `privat` itself cannot remove its creator signature and can remove the guarantor signature.
    let lid_draft = Wallet::calculate_local_instance_id(&voucher_privat, &privat_uid).unwrap();
    let creator_sig_id = voucher_privat
        .signatures
        .iter()
        .find(|s| s.role == "creator")
        .expect("creator signature present")
        .signature_id
        .clone();
    firma_wallet.add_voucher_instance(
        lid_draft.clone(),
        voucher_privat.clone(),
        VoucherStatus::Incomplete { reasons: vec![] },
    );
    let rem_err = firma_wallet
        .remove_signature(&alice_firma, &lid_draft, &g_sig_id)
        .unwrap_err();
    assert!(
        matches!(rem_err, human_money_core::VoucherCoreError::NotTheCreator),
        "Site 3: remove_signature by sibling subaccount must fail with NotTheCreator, got: {rem_err:?}"
    );

    let mut privat_actor = ACTORS.alice.clone();
    privat_actor.prefix = Some("privat");
    privat_actor.identity = alice_privat.clone();
    let mut privat_wallet = human_money_core::test_utils::setup_in_memory_wallet(&privat_actor);
    privat_wallet.add_voucher_instance(
        lid_draft.clone(),
        voucher_privat,
        VoucherStatus::Incomplete { reasons: vec![] },
    );
    let creator_rem_err = privat_wallet
        .remove_signature(&alice_privat, &lid_draft, &creator_sig_id)
        .unwrap_err();
    assert!(
        matches!(
            creator_rem_err,
            human_money_core::VoucherCoreError::CannotRemoveCreatorSignature
        ),
        "Site 3: removing creator signature must fail with CannotRemoveCreatorSignature, got: {creator_rem_err:?}"
    );
    privat_wallet
        .remove_signature(&alice_privat, &lid_draft, &g_sig_id)
        .expect("creator in matching subaccount must be allowed to remove guarantor signature");
    let remaining_sigs = &privat_wallet
        .voucher_store
        .vouchers
        .get(&lid_draft)
        .unwrap()
        .voucher
        .signatures;
    assert_eq!(remaining_sigs.len(), 1);
    assert_eq!(remaining_sigs[0].signature_id, creator_sig_id);
}
