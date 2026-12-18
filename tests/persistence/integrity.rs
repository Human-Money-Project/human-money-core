use human_money_core::app_service::AppService;
use human_money_core::models::storage_integrity::IntegrityReport;
use human_money_core::services::mnemonic::MnemonicLanguage;
use std::fs;
use tempfile::tempdir;

#[test]
fn test_wallet_integrity_missing_item() {
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    // Create profile - this should also write initial digest
    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // 1. Initial check - should be Valid
    let report = app
        .check_integrity(Some(password))
        .expect("Integrity check failed");
    assert_eq!(report, IntegrityReport::Valid);

    // 2. Fetch info to locate path
    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 3. Delete an important file (e.g. vouchers.enc)
    let vouchers_file = wallet_path.join("vouchers.enc");
    assert!(vouchers_file.exists(), "vouchers.enc should exist");
    fs::remove_file(vouchers_file).unwrap();

    // 4. Check again - should report MissingItems
    let report = app.check_integrity(Some(password)).unwrap();
    match report {
        IntegrityReport::MissingItems(items) => {
            println!("Detected missing items: {:?}", items);
            assert!(items.contains(&"vouchers.enc".to_string()));
        }
        other => panic!("Expected MissingItems, got {:?}", other),
    }
}

#[test]
fn test_wallet_integrity_manipulated_item() {
    // Invariant: Modifying the bytes of a tracked encrypted store (vouchers.enc) must cause
    // check_integrity to report IntegrityReport::ManipulatedItems containing that file.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // Positive baseline: initially valid
    assert_eq!(
        app.check_integrity(Some(password)).unwrap(),
        IntegrityReport::Valid
    );

    // 1. Fetch info to locate path
    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 2. Manipulate a file
    let vouchers_file = wallet_path.join("vouchers.enc");
    assert!(vouchers_file.exists(), "vouchers.enc must exist");
    fs::write(vouchers_file, b"corrupted data").unwrap();

    // 3. Check - should report ManipulatedItems
    let report = app.check_integrity(Some(password)).unwrap();
    match report {
        IntegrityReport::ManipulatedItems(items) => {
            assert!(items.contains(&"vouchers.enc".to_string()));
        }
        other => panic!("Expected ManipulatedItems, got {:?}", other),
    }
}

#[test]
fn test_wallet_integrity_unknown_item() {
    // Invariant: Adding an untracked file to the wallet directory must cause check_integrity
    // to report IntegrityReport::UnknownItems containing that filename.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // Positive baseline: initially valid
    assert_eq!(
        app.check_integrity(Some(password)).unwrap(),
        IntegrityReport::Valid
    );

    // 1. Fetch info to locate path
    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 2. Create an unknown `.enc` file (W8-#13d allowlist tracks encrypted wallet files)
    let unknown_file = wallet_path.join("unknown_attacker_file.enc");
    fs::write(unknown_file, b"evil").unwrap();

    // 3. Check - should report UnknownItems
    let report = app.check_integrity(Some(password)).unwrap();
    match report {
        IntegrityReport::UnknownItems(items) => {
            assert!(items.contains(&"unknown_attacker_file.enc".to_string()));
        }
        other => panic!("Expected UnknownItems, got {:?}", other),
    }
}

#[test]
fn test_wallet_integrity_missing_digest() {
    // Invariant: Deleting storage_integrity.json while seal.enc exists must cause check_integrity
    // to report IntegrityReport::MissingIntegrityRecord.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // Positive baseline: initially valid
    assert_eq!(
        app.check_integrity(Some(password)).unwrap(),
        IntegrityReport::Valid
    );

    // 1. Fetch info to locate path
    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 2. Delete Integrity Record
    let integrity_file = wallet_path.join("storage_integrity.json");
    assert!(integrity_file.exists(), "storage_integrity.json must exist");
    fs::remove_file(integrity_file).unwrap();

    // 3. Check - should report MissingIntegrityRecord
    let report = app.check_integrity(Some(password)).unwrap();
    assert_eq!(report, IntegrityReport::MissingIntegrityRecord);
}

#[test]
fn test_wallet_integrity_invalid_signature() {
    // Invariant: Tampering with the signed payload of storage_integrity.json must cause
    // check_integrity to report IntegrityReport::InvalidSignature.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // Positive baseline: initially valid
    assert_eq!(
        app.check_integrity(Some(password)).unwrap(),
        IntegrityReport::Valid
    );

    // 1. Fetch info to locate path
    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 2. Manipulate Integrity Record v1 payload so that the signature breaks (keeping version == 1).
    let integrity_file = wallet_path.join("storage_integrity.json");
    let content = fs::read_to_string(&integrity_file).unwrap();

    let mut parsed: serde_json::Value = serde_json::from_str(&content).unwrap();
    parsed["payload"]["seal_hash"] = serde_json::json!("tampered-seal-hash-v1");
    let manipulated = serde_json::to_string_pretty(&parsed).unwrap();

    assert_ne!(content, manipulated, "Integrity Record manipulation failed");
    fs::write(&integrity_file, manipulated).unwrap();

    // 3. Check - should report InvalidSignature
    let report = app.check_integrity(Some(password)).unwrap();
    assert_eq!(report, IntegrityReport::InvalidSignature);

    // 4. Future format version (> 1) must surface UnsupportedFutureFormat instead of InvalidSignature.
    parsed["payload"]["version"] = serde_json::json!(2);
    fs::write(
        &integrity_file,
        serde_json::to_string_pretty(&parsed).unwrap(),
    )
    .unwrap();
    let future_err = app.check_integrity(Some(password)).unwrap_err();
    assert!(matches!(
        future_err,
        human_money_core::Error::UnsupportedFutureFormat {
            ref component,
            found: 2,
            max_supported: 1,
        } if component == "storage_integrity"
    ));
}

#[test]
fn test_check_integrity_missing_both_integrity_and_seal_fails_closed() {
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();
    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    app.create_profile(
        "MissingBoth",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-device".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    let folder = app.active_profile_folder_name().unwrap();
    let wallet_path = base_path.join(&folder);
    fs::remove_file(wallet_path.join("storage_integrity.json")).unwrap();
    fs::remove_file(wallet_path.join("seal.enc")).unwrap();

    let err = app.check_integrity(Some(password)).unwrap_err();
    assert!(
        matches!(
            err,
            human_money_core::Error::Storage(human_money_core::StorageError::IntegrityViolation(_))
        ),
        "missing both storage_integrity.json and seal.enc must fail closed with IntegrityViolation, got: {err:?}"
    );
}

#[test]
fn test_wallet_integrity_repair() {
    // Invariant: Explicit repair_integrity re-signs valid, unlocked, seal-matching disk state
    // (transitioning UnknownItems -> Valid) while failing closed if sealed state is corrupt.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    app.create_profile(
        "Repair Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // Positive baseline: initially valid
    assert_eq!(
        app.check_integrity(Some(password)).unwrap(),
        IntegrityReport::Valid
    );

    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 1. Corrupting vouchers.enc must NOT be whitewashed by repair_integrity (#6A).
    let vouchers_file = wallet_path.join("vouchers.enc");
    let orig_vouchers = fs::read(&vouchers_file).unwrap();
    fs::write(&vouchers_file, b"tampered-ciphertext").unwrap();
    assert!(
        matches!(
            app.check_integrity(Some(password)).unwrap(),
            IntegrityReport::ManipulatedItems(ref items) if items.contains(&"vouchers.enc".to_string())
        ),
        "tampered vouchers.enc must surface ManipulatedItems"
    );
    let repair_err = app.repair_integrity(Some(password)).unwrap_err();
    assert!(
        matches!(
            repair_err,
            human_money_core::Error::Storage(
                human_money_core::StorageError::InvalidFormat(_)
                    | human_money_core::StorageError::EncryptionFailed { .. }
                    | human_money_core::StorageError::StateConflict(_)
            )
        ),
        "repair_integrity must fail closed with storage parse/decryption/generation error on corrupt vouchers.enc, got: {repair_err:?}"
    );
    fs::write(&vouchers_file, orig_vouchers).unwrap();

    // 2. Adding an unsealed extra `.enc` file transitions check_integrity to UnknownItems; repair restores Valid.
    let extra_file = wallet_path.join("manual_extra_file.enc");
    fs::write(&extra_file, b"legitimate unsealed artifact").unwrap();
    let report = app.check_integrity(Some(password)).unwrap();
    assert!(
        matches!(
            report,
            IntegrityReport::UnknownItems(ref items) if items.contains(&"manual_extra_file.enc".to_string())
        ),
        "Expected UnknownItems, got {report:?}"
    );

    app.repair_integrity(Some(password))
        .expect("Repair on valid seal-matching state failed");

    let report = app.check_integrity(Some(password)).unwrap();
    assert_eq!(report, IntegrityReport::Valid);
}

#[test]
fn test_wallet_integrity_missing_bundles_meta_after_restart() {
    // Invariant: Deleting bundles.meta.enc must persist as MissingItems(["bundles.meta.enc"])
    // across logout/login restarts until explicit repair_integrity is invoked.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    // Create profile
    app.create_profile(
        "Bundles Test",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // 1. Initial check - should be Valid
    let report = app
        .check_integrity(Some(password))
        .expect("Integrity check failed");
    assert_eq!(report, IntegrityReport::Valid);

    // 2. Fetch info to locate path
    let profiles = app.list_profiles().unwrap();
    let folder_name = &profiles[0].folder_name;
    let wallet_path = base_path.join(folder_name);

    // 3. Delete bundles.meta.enc (must exist unconditionally)
    let bundles_meta_file = wallet_path.join("bundles.meta.enc");
    assert!(
        bundles_meta_file.exists(),
        "Pre-condition: bundles.meta.enc must exist after profile creation"
    );
    fs::remove_file(&bundles_meta_file).expect("Failed to remove bundles.meta.enc");

    // 4. Check - should report MissingItems containing bundles.meta.enc
    let report = app.check_integrity(Some(password)).unwrap();
    match report {
        IntegrityReport::MissingItems(items) => {
            assert!(
                items.contains(&"bundles.meta.enc".to_string()),
                "bundles.meta.enc should be in missing items"
            );
        }
        other => panic!("Expected MissingItems, got {:?}", other),
    }

    // 5. Simulate wallet logout and login (restart)
    app.logout();

    let mut app2 = AppService::new(base_path).unwrap();
    let profiles2 = app2.list_profiles().unwrap();
    let folder_name2 = &profiles2[0].folder_name;
    app2.login(folder_name2, password, false, "test-id".to_string())
        .expect("Login failed");

    // 6. After restart, the file should still be missing (not automatically recreated)
    let bundles_meta_file_after = wallet_path.join("bundles.meta.enc");
    assert!(
        !bundles_meta_file_after.exists(),
        "bundles.meta.enc should still be missing after restart"
    );

    // 7. Check again - should still report MissingItems, because login() NO LONGER blindly reseals the state
    let report = app2.check_integrity(Some(password)).unwrap();
    match report {
        IntegrityReport::MissingItems(items) => {
            assert!(
                items.contains(&"bundles.meta.enc".to_string()),
                "bundles.meta.enc should still be detected as missing after login"
            );
        }
        other => panic!("Expected MissingItems after login, got {:?}", other),
    }

    // 8. Execute repair - only now should it be Valid
    app2.repair_integrity(Some(password))
        .expect("Repair failed");
    let report = app2.check_integrity(Some(password)).unwrap();
    assert_eq!(
        report,
        IntegrityReport::Valid,
        "Integrity should be Valid ONLY after explicit repair"
    );
}

#[test]
fn test_storage_integrity_after_save_sealed_blob() {
    // Invariant: save_blob(StorageTier::Sealed, "settings", ...) must seal generic_settings.enc into
    // storage_integrity.json so check_integrity stays Valid when untouched and flags
    // ManipulatedItems(["generic_settings.enc"]) if modified on disk.
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    // 1. Create Profile (this should be valid and sealed)
    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    let report = app
        .check_integrity(Some(password))
        .expect("Initial integrity check failed");
    assert_eq!(
        report,
        IntegrityReport::Valid,
        "Initially, integrity should be valid"
    );

    // 2. Save sealed blob (e.g., settings -> generic_settings.enc)
    app.save_blob(
        human_money_core::StorageTier::Sealed,
        "settings",
        b"{\"theme\": \"dark\"}",
        Some(password),
    )
    .unwrap();

    // 3. Check integrity again (positive baseline)
    let report = app
        .check_integrity(Some(password))
        .expect("Integrity check after save failed");
    assert_eq!(
        report,
        IntegrityReport::Valid,
        "Integrity should remain valid after save_blob(Sealed)"
    );

    // 4. Tamper with generic_settings.enc to prove it is actively covered by the signed digest
    let profiles = app.list_profiles().unwrap();
    let settings_file = base_path
        .join(&profiles[0].folder_name)
        .join("generic_settings.enc");
    assert!(
        settings_file.exists(),
        "generic_settings.enc must exist after save_blob(Sealed)"
    );
    fs::write(&settings_file, b"tampered-settings").unwrap();
    let report = app.check_integrity(Some(password)).unwrap();
    match report {
        IntegrityReport::ManipulatedItems(items) => {
            assert!(
                items.contains(&"generic_settings.enc".to_string()),
                "Expected generic_settings.enc in ManipulatedItems, got: {:?}",
                items
            );
        }
        other => panic!(
            "Expected ManipulatedItems([\"generic_settings.enc\"]), got {:?}",
            other
        ),
    }
}

#[test]
fn test_storage_integrity_after_login_anchor_write() {
    let dir = tempdir().unwrap();
    let base_path = dir.path();
    let mut app = AppService::new(base_path).unwrap();

    let mnemonic = AppService::generate_mnemonic(12, MnemonicLanguage::English).unwrap();
    let password = "test-password";

    // 1. Create Profile
    app.create_profile(
        "Test Profil",
        &mnemonic,
        None,
        password,
        MnemonicLanguage::English,
        "test-id".to_string(),
        true,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();

    // 2. Logout
    let profiles = app.list_profiles().unwrap();
    let folder_name = profiles[0].folder_name.clone();
    app.logout();

    // 3. Login
    let mut app2 = AppService::new(base_path).unwrap();
    app2.login(&folder_name, password, false, "test-id".to_string())
        .unwrap();

    // 4. Check integrity
    let report = app2
        .check_integrity(Some(password))
        .expect("Integrity check after login failed");
    assert_eq!(
        report,
        IntegrityReport::Valid,
        "Integrity should remain valid after login (session anchor write)"
    );
}
