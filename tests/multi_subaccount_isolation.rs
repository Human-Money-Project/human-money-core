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
}
