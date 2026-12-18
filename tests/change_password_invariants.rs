#![cfg(not(target_arch = "wasm32"))]

use human_money_core::app_service::AppService;
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::SealLockReason;
use human_money_core::models::storage_integrity::IntegrityReport;
use human_money_core::services::mnemonic::MnemonicLanguage;
use human_money_core::storage::file_storage::{FileStorage, inject_write_fault_once};
use human_money_core::{
    AccessMode, AuthMethod, Error, ProfileCreationOrigin, SecondaryScope, StorageError, StorageTier,
};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn setup_profile(
    dir: &Path,
    pw: &str,
    device_id: &str,
    retain_mnemonic: bool,
) -> (AppService, String, String) {
    let mut app = AppService::new(dir).expect("AppService::new");
    let mnemonic =
        AppService::generate_mnemonic(12, MnemonicLanguage::English).expect("generate_mnemonic");
    app.create_profile(
        "Alice Test",
        &mnemonic,
        None,
        pw,
        MnemonicLanguage::English,
        device_id.into(),
        retain_mnemonic,
        ProfileCreationOrigin::Fresh,
    )
    .expect("create_profile");
    let folder = app.list_profiles().expect("list_profiles")[0]
        .folder_name
        .clone();
    (app, mnemonic, folder)
}

#[test]
fn test_change_password_happy_path_unicode_rekeys_both_keys_and_wipes_secondary() {
    let dir = tempdir().unwrap();
    let old_pw = "  altes Passwort üß!  ";
    let new_pw = "  neues Passwort 🎉!  ";
    let trimmed_old = old_pw.trim();
    let trimmed_new = new_pw.trim();
    let pin = "123456-pepper-secret";

    let (mut app, mnemonic, folder) = setup_profile(dir.path(), old_pw, "dev-alice", true);
    app.save_blob(
        StorageTier::Sealed,
        "secret_note",
        b"hello-world",
        Some(old_pw),
    )
    .expect("seed sealed blob");
    app.enable_secondary_auth(old_pw, pin, SecondaryScope::DailyPay)
        .expect("enable secondary auth");
    assert!(app.has_secondary_auth(&folder).unwrap());

    let fs_view = FileStorage::new(dir.path().join(&folder));
    let gen_before = fs_view.read_generation().expect("generation before");

    app.change_password(old_pw, new_pw)
        .expect("change_password must succeed");

    // 1. Secondary auth slot wiped atomically on commit
    assert!(
        !app.has_secondary_auth(&folder).unwrap(),
        "secondary auth slot must be wiped after password change"
    );

    // 2. Storage generation advanced cleanly (and in-memory wallet generation stays synced for subsequent writes)
    let gen_after = fs_view.read_generation().expect("generation after");
    assert!(gen_after > gen_before);
    app.save_blob(
        StorageTier::Sealed,
        "post_pw_change",
        b"synced",
        Some(new_pw),
    )
    .expect("subsequent save_blob after password change must use synchronized generation");

    // 3. Passwords are NEVER trimmed: exact new_pw works, trimmed fails, old_pw fails
    let exported = app
        .export_mnemonic(new_pw)
        .expect("export_mnemonic with exact new password");
    assert_eq!(exported, Some((mnemonic, MnemonicLanguage::English, false)));
    assert!(matches!(
        app.export_mnemonic(trimmed_new),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));
    assert!(matches!(
        app.export_mnemonic(old_pw),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));
    assert!(matches!(
        app.export_mnemonic(trimmed_old),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));

    // 4. Existing sealed blob decrypts with new_pw (file_key re-wrapped without touching ciphertext)
    assert_eq!(
        app.load_blob(StorageTier::Sealed, "secret_note", Some(new_pw))
            .expect("load_blob with new password"),
        b"hello-world"
    );
    assert_eq!(
        app.check_integrity(Some(new_pw)).expect("check_integrity"),
        IntegrityReport::Valid
    );

    // 5. Logout + re-login verifies persisted profile.enc & removed secondary slot
    app.logout();
    let old_login_err = app.login(&folder, old_pw, false, "dev-alice".into());
    assert!(
        matches!(
            old_login_err,
            Err(Error::Storage(
                human_money_core::StorageError::AuthenticationFailed
            ))
        ),
        "old password login must fail after change_password, got: {old_login_err:?}"
    );
    let sec_login_err = app.login_with_secondary(&folder, pin, false, "dev-alice".into());
    assert!(
        matches!(
            sec_login_err,
            Err(Error::Storage(
                human_money_core::StorageError::AuthenticationFailed
            ))
        ),
        "secondary login must fail after wipe on password change, got: {sec_login_err:?}"
    );
    app.login(&folder, new_pw, false, "dev-alice".into())
        .expect("login with new password");
    assert_eq!(app.get_access_mode().unwrap(), AccessMode::Full);
}

#[test]
fn test_change_password_preserves_absent_mnemonic_vault() {
    let dir = tempdir().unwrap();
    let old_pw = "Master-NoVault-1!";
    let new_pw = "Master-NoVault-2!";
    let (mut app, _, folder) = setup_profile(dir.path(), old_pw, "dev-novault", false);

    app.change_password(old_pw, new_pw)
        .expect("change_password without retained mnemonic must succeed");

    assert_eq!(
        app.export_mnemonic(new_pw).expect("export_mnemonic"),
        None,
        "absent mnemonic must stay None after vault-key re-wrapping"
    );
    app.logout();
    app.login(&folder, new_pw, false, "dev-novault".into())
        .expect("re-login with new password");
    assert_eq!(
        app.check_integrity(Some(new_pw)).expect("check_integrity"),
        IntegrityReport::Valid
    );
}

#[test]
fn test_change_password_rejects_locked_empty_same_wrong_and_daily_pay_pin_forgeries() {
    let dir = tempdir().unwrap();
    let old_pw = "Master-AuthGate-1!";
    let new_pw = "Master-AuthGate-2!";
    let pin = "pin-only-secret-01";
    let (mut app, _, folder) = setup_profile(dir.path(), old_pw, "dev-gates", true);
    app.enable_secondary_auth(old_pw, pin, SecondaryScope::DailyPay)
        .unwrap();

    // Locked wallet rejects
    app.logout();
    assert!(matches!(
        app.change_password(old_pw, new_pw),
        Err(Error::WalletLocked)
    ));

    // DailyPay session rejects PIN masquerading as old_password
    app.login_with_secondary(&folder, pin, false, "dev-gates".into())
        .unwrap();
    app.unlock_secondary_session(pin, 300).unwrap();
    assert!(matches!(
        app.change_password(pin, new_pw),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));
    assert!(
        app.has_secondary_auth(&folder).unwrap(),
        "rejected PIN forgery must keep secondary slot intact"
    );

    // Input validation checks
    assert!(matches!(
        app.change_password("", new_pw),
        Err(Error::Storage(StorageError::EmptyPassword))
    ));
    assert!(matches!(
        app.change_password(old_pw, ""),
        Err(Error::Storage(StorageError::EmptyPassword))
    ));
    assert!(matches!(
        app.change_password("Wrong-Password-!", ""),
        Err(Error::Storage(StorageError::EmptyPassword))
    ));
    assert!(matches!(
        app.change_password(old_pw, old_pw),
        Err(Error::ValidationFailed(_))
    ));
    assert!(matches!(
        app.change_password("Wrong-Password-!", new_pw),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));

    // Valid old_password works even while in DailyPay session and elevates permanently to Full
    app.change_password(old_pw, new_pw)
        .expect("valid master old_password succeeds from DailyPay session");
    assert_eq!(app.get_access_mode().unwrap(), AccessMode::Full);
    assert_eq!(app.get_base_access_mode().unwrap(), AccessMode::Full);
    assert!(!app.has_secondary_auth(&folder).unwrap());
}

#[test]
fn test_change_password_session_rotation_and_timeout_zero_invariants() {
    let dir = tempdir().unwrap();
    let pw1 = "Session-Pw-1!";
    let pw2 = "Session-Pw-2!";
    let pw3 = "Session-Pw-3!";
    let pin = "pin-session-rotate";

    let (mut app, _, folder) = setup_profile(dir.path(), pw1, "dev-sess", true);
    app.enable_secondary_auth(pw1, pin, SecondaryScope::DailyPay)
        .unwrap();

    // 1. Active DailyPay session promotes to Full and rotates cached file_key to new_pw key
    app.logout();
    app.login_with_secondary(&folder, pin, false, "dev-sess".into())
        .unwrap();
    app.unlock_secondary_session(pin, 300).unwrap();
    assert!(app.is_session_active());

    app.change_password(pw1, pw2).unwrap();
    assert!(app.is_session_active());
    assert_eq!(app.get_access_mode().unwrap(), AccessMode::Full);
    assert_eq!(app.get_base_access_mode().unwrap(), AccessMode::Full);

    // Rotated session key must actually write/read Sealed blobs without supplying password
    app.save_blob(StorageTier::Sealed, "sess_blob", b"rotated-ok", None)
        .expect("save_blob using rotated session_key");
    assert_eq!(
        app.load_blob(StorageTier::Sealed, "sess_blob", None)
            .expect("load_blob using rotated session_key"),
        b"rotated-ok"
    );

    // 2. timeout == 0 (no active session) must keep is_session_active() == false
    app.unlock_session(pw2, 0).unwrap();
    assert!(!app.is_session_active());
    app.change_password(pw2, pw3).unwrap();
    assert!(
        !app.is_session_active(),
        "change_password must not silently create a cached session when timeout was 0"
    );

    // 3. Expired session cache must stay inactive after password change (never resurrect expired session)
    let pw4 = "Session-Pw-4!";
    app.unlock_session(pw3, 60).unwrap();
    assert!(app.is_session_active());
    app.expire_session_cache_for_test();
    assert!(!app.is_session_active());
    app.change_password(pw3, pw4).unwrap();
    assert!(
        !app.is_session_active(),
        "change_password must not resurrect an already expired session"
    );
    let no_session_err = app
        .load_blob(StorageTier::Sealed, "sess_blob", None)
        .unwrap_err();
    assert!(
        matches!(no_session_err, Error::SessionNotActive(_)),
        "expired session must remain cleared after password change, got: {no_session_err:?}"
    );
}

#[test]
fn test_change_password_fails_closed_on_fork_detected_and_integrity_violation() {
    // Subcase A: ForkDetected seal lock fails closed
    let dir_a = tempdir().unwrap();
    let pw = "Lock-Check-Pw-1!";
    let new_pw = "Lock-Check-Pw-2!";
    let (mut app_a, _, folder_a) = setup_profile(dir_a.path(), pw, "dev-fork", true);
    app_a
        .persist_seal_lock_reason(SealLockReason::ForkDetected, Some(pw))
        .unwrap();

    let fork_err = app_a.change_password(pw, new_pw);
    assert!(
        matches!(fork_err, Err(Error::WalletLockedDueToFork)),
        "Expected WalletLockedDueToFork, got {fork_err:?}"
    );
    app_a.logout();
    let new_pw_login_err = app_a.login(&folder_a, new_pw, false, "dev-fork".into());
    assert!(
        matches!(
            new_pw_login_err,
            Err(Error::Storage(
                human_money_core::StorageError::AuthenticationFailed
            ))
        ),
        "ForkDetected failed change_password must not accept new password, got: {new_pw_login_err:?}"
    );
    let old_pw_fork_err = app_a.login(&folder_a, pw, false, "dev-fork".into());
    assert!(
        matches!(old_pw_fork_err, Err(Error::WalletLockedDueToFork)),
        "old password must still decrypt profile under ForkDetected lock, got: {old_pw_fork_err:?}"
    );

    // Subcase B: Tampered sealed blob fails closed with exact IntegrityViolation
    let dir_b = tempdir().unwrap();
    let (mut app_b, _, _) = setup_profile(dir_b.path(), pw, "dev-tamper", true);
    app_b
        .save_blob(StorageTier::Sealed, "item1", b"clean", Some(pw))
        .unwrap();
    let profile_dir = dir_b
        .path()
        .join(app_b.list_profiles().unwrap()[0].folder_name.clone());
    let sealed_blob_path = profile_dir.join("generic_item1.enc");
    let mut blob_bytes = fs::read(&sealed_blob_path).expect("sealed blob must exist");
    blob_bytes.push(0xAA);
    fs::write(&sealed_blob_path, &blob_bytes).unwrap();

    let integrity_err = app_b.change_password(pw, new_pw);
    assert!(
        matches!(
            integrity_err,
            Err(Error::Storage(StorageError::IntegrityViolation(_)))
        ),
        "Expected exact IntegrityViolation on tampered sealed blob, got {integrity_err:?}"
    );
    // Old password still decrypts mnemonic vault untouched
    assert!(app_b.export_mnemonic(pw).is_ok());
}

#[test]
fn test_change_password_rolls_back_atomically_on_storage_integrity_write_fault() {
    let dir = tempdir().unwrap();
    let old_pw = "Rollback-Pw-1!";
    let new_pw = "Rollback-Pw-2!";
    let pin = "rollback-pin-01";
    let (mut app, mnemonic, folder) = setup_profile(dir.path(), old_pw, "dev-rollback", true);
    app.enable_secondary_auth(old_pw, pin, SecondaryScope::DailyPay)
        .unwrap();
    app.unlock_session(old_pw, 300).unwrap();

    inject_write_fault_once("storage_integrity.json");
    let err = app
        .change_password(old_pw, new_pw)
        .expect_err("injected storage_integrity.json fault must fail change_password");
    assert!(
        matches!(err, Error::Storage(StorageError::Io(_))),
        "Expected StorageError::Io, got {err:?}"
    );

    // Profile password, mnemonic, session cache, and secondary auth must be fully intact under old_pw
    assert_eq!(
        app.export_mnemonic(old_pw).unwrap(),
        Some((mnemonic, MnemonicLanguage::English, false))
    );
    assert!(matches!(
        app.export_mnemonic(new_pw),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));
    assert!(app.has_secondary_auth(&folder).unwrap());
    assert!(app.is_session_active());
    assert_eq!(
        app.check_integrity(Some(old_pw)).unwrap(),
        IntegrityReport::Valid
    );

    // Fresh login with old_pw and PIN must both work
    app.logout();
    app.login(&folder, old_pw, false, "dev-rollback".into())
        .expect("old_pw login after rollback");
    app.logout();
    app.login_with_secondary(&folder, pin, false, "dev-rollback".into())
        .expect("PIN login after rollback");
}

#[test]
fn test_app_service_change_password_wipes_secondary_slot_and_rekeys_disk_container() {
    let dir = tempdir().unwrap();
    let old_pw = "Direct-FS-Pw-1!";
    let new_pw = "Direct-FS-Pw-2!";
    let pin = "direct-fs-pin";
    let (mut app, _, folder) = setup_profile(dir.path(), old_pw, "dev-direct", true);
    app.enable_secondary_auth(old_pw, pin, SecondaryScope::DailyPay)
        .unwrap();

    assert!(matches!(
        app.change_password("", new_pw),
        Err(Error::Storage(StorageError::EmptyPassword))
    ));
    assert!(matches!(
        app.change_password(old_pw, ""),
        Err(Error::Storage(StorageError::EmptyPassword))
    ));
    assert!(matches!(
        app.change_password("wrong", new_pw),
        Err(Error::Storage(StorageError::AuthenticationFailed))
    ));
    app.change_password(old_pw, new_pw)
        .expect("AppService::change_password succeeds");
    app.logout();

    let storage = FileStorage::new(dir.path().join(&folder));
    storage
        .verify_password(new_pw)
        .expect("new password verifies");
    assert!(matches!(
        storage.verify_password(old_pw),
        Err(StorageError::AuthenticationFailed)
    ));
    assert!(
        !storage.has_secondary_slot(),
        "AppService::change_password must remove secondary auth slot"
    );
    assert!(matches!(
        storage.load_seal(&AuthMethod::Password(new_pw)),
        Ok(Some(_))
    ));
    assert!(matches!(
        storage.load_seal(&AuthMethod::Password(old_pw)),
        Err(StorageError::AuthenticationFailed)
    ));
}

fn copy_dir_without_locks(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if name_str.ends_with(".lock") {
            continue;
        }
        let target = dst.join(&name);
        if entry.file_type().unwrap().is_dir() {
            copy_dir_without_locks(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

#[test]
fn test_change_password_reloads_when_disk_generation_advances() {
    let dir = tempdir().unwrap();
    let mirror = tempdir().unwrap();
    let old_pw = "Reload-Pw-1!";
    let new_pw = "Reload-Pw-2!";
    let (mut app, _, folder) = setup_profile(dir.path(), old_pw, "dev-reload", true);

    // Advance on-disk wallet state and generation via a mirror clone (simulating external generation advance)
    let src_profile = dir.path().join(&folder);
    let mirror_profile = mirror.path().join(&folder);
    copy_dir_without_locks(&src_profile, &mirror_profile);

    let mut mirror_app = AppService::new(mirror.path()).unwrap();
    mirror_app
        .login(&folder, old_pw, false, "dev-reload".into())
        .unwrap();
    mirror_app
        .update_public_profile(
            PublicProfile {
                first_name: Some("Alice Updated".into()),
                ..Default::default()
            },
            Some(old_pw),
        )
        .unwrap();
    mirror_app.logout();

    // Sync updated files back while `app` still holds its stale loaded_generation in RAM
    copy_dir_without_locks(&mirror_profile, &src_profile);

    app.change_password(old_pw, new_pw)
        .expect("change_password must reload fresh wallet state when disk generation advanced");

    assert_eq!(
        app.with_wallet(|w| w.profile.first_name.clone()).unwrap(),
        Some("Alice Updated".to_string())
    );
    assert_eq!(
        app.check_integrity(Some(new_pw)).unwrap(),
        IntegrityReport::Valid
    );
    app.logout();
    app.login(&folder, new_pw, false, "dev-reload".into())
        .expect("re-login after generation-advancing password change");
}
