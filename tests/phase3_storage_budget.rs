#![cfg(not(target_arch = "wasm32"))]

use chrono::{Duration, SecondsFormat, Utc};
use human_money_core::app_service::AppService;
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::conflict::TransactionFingerprint;
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::storage_integrity::IntegrityReport;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD_TOML, setup_service_with_profile,
};
use human_money_core::{Error, MnemonicLanguage, StorageError, StorageTier};
use std::collections::HashMap;
use std::fs;
use tempfile::tempdir;

const PW: &str = "Phase3BudgetPass123!";
const TEST_MAX_FILE_BYTES: usize = 16 * 1024 * 1024;

#[test]
fn p3_17c1_companion_and_l1_writes_succeed_with_18mib_unrelated_sealed_blobs() {
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice20M", PW);
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // Seed 5 x 4 MiB = 20 MiB unrelated Sealed blobs (> 16 MiB legacy whole-wallet cap).
    let blob_4m = vec![0x4Au8; 4 * 1024 * 1024];
    for idx in 0..5 {
        let name = format!("own_media_{idx}");
        app.save_blob(StorageTier::Sealed, &name, &blob_4m, Some(PW))
            .expect(
                "individual <=16 MiB Sealed blob write must succeed regardless of sibling blobs",
            );
    }

    // (a) FullWallet L1 voucher creation succeeds despite 20 MiB unrelated Sealed blobs.
    app.create_new_voucher(
        &REGULAR_TEST_STANDARD_TOML,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        Some(PW),
    )
    .expect("FullWallet write must succeed with 20 MiB unrelated own_media_* blobs");

    // (b) CompanionOnly write succeeds.
    app.save_blob(
        StorageTier::Sealed,
        "ui_preferences",
        b"{\"theme\":\"dark\"}",
        Some(PW),
    )
    .expect("CompanionOnly write must succeed");

    // (c) CompanionOnly delete succeeds.
    app.delete_blob(StorageTier::Sealed, "own_media_0", Some(PW))
        .expect("CompanionOnly delete must succeed");

    // (d) Storage cleanup succeeds.
    app.run_storage_cleanup(Some(PW))
        .expect("run_storage_cleanup must succeed");

    // (e) Handover succeeds.
    let (mnemonic, _, _) = app.export_mnemonic(PW).unwrap().expect("mnemonic present");
    app.logout();
    app.handover_to_this_device(&prof.folder_name, PW, "device-20m-handover".into())
        .expect("handover_to_this_device must succeed with large unrelated Sealed blobs");

    // (f) Password reset with mnemonic succeeds on the same device and integrity remains Valid.
    app.reset_local_password_with_mnemonic(
        &prof.folder_name,
        &mnemonic,
        None,
        "NewPass20M!",
        MnemonicLanguage::English,
        "device-20m-handover".into(),
        None,
    )
    .expect("reset_local_password_with_mnemonic must succeed with large unrelated Sealed blobs");
    app.login(
        &prof.folder_name,
        "NewPass20M!",
        false,
        "device-20m-handover".into(),
    )
    .unwrap();
    assert_eq!(
        app.check_integrity(Some("NewPass20M!")).unwrap(),
        IntegrityReport::Valid
    );
}

#[test]
fn p3_17c1_shrinking_and_cleanup_escape_hatch_recovers_from_oversized_l1() {
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceL1Rec", PW);
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // Seed ~10 MiB expired foreign_fingerprints + ~8 MiB expired Archived vouchers
    // (each individual file <= 16 MiB, combined L1 scope ~18 MiB > 16 MiB normal cap).
    let expired_at = (Utc::now() - Duration::days(30)).to_rfc3339_opts(SecondsFormat::Micros, true);
    let old_vu = (Utc::now()
        - Duration::days(
            365 * human_money_core::app_service::DEFAULT_ARCHIVE_GRACE_PERIOD_YEARS + 60,
        ))
    .to_rfc3339_opts(SecondsFormat::Micros, true);
    let padding_str = "X".repeat(2048);
    {
        let (w, _) = app.get_unlocked_mut_for_test();
        let entries = w
            .known_fingerprints
            .foreign_fingerprints
            .entry("oversized_expired_bucket".into())
            .or_default();
        for i in 0..4_500 {
            entries.push(TransactionFingerprint {
                ds_tag: "oversized_expired_bucket".into(),
                t_id: format!("expired_tid_{i}_{padding_str}"),
                commitment_c: "c".into(),
                trap_p: "p".into(),
                sigma_c: "sc".into(),
                sigma_z_x: "zx".into(),
                sigma_z_h: "zh".into(),
                layer2_signature: "sig".into(),
                sender_ephemeral_pub: "eph".into(),
                deletable_at: expired_at.clone(),
                encrypted_timestamp: 1,
                created_at_ms: 1,
                layer2_voucher_id: "vid".into(),
                privacy_guard_hash: String::new(),
                non_redeemable_test_voucher: false,
            });
        }
        let mut base_arch = human_money_core::test_utils::create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "5.00".into(),
                    description: Some(padding_str),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
            &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
            &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
            &ACTORS.alice.signing_key,
        );
        base_arch.valid_until = old_vu;
        for i in 0..2_500 {
            let mut v = base_arch.clone();
            v.voucher_id = format!("arch_oversized_{i}");
            w.add_voucher_instance(
                format!("arch_lid_{i}"),
                v,
                human_money_core::VoucherStatus::Archived,
            );
        }
    }
    app.flush_wallet_and_seal_for_test(Some(PW)).unwrap();
    let kf_len = fs::metadata(
        dir.path()
            .join(&prof.folder_name)
            .join("known_fingerprints.enc"),
    )
    .unwrap()
    .len();
    let vs_len = fs::metadata(dir.path().join(&prof.folder_name).join("vouchers.enc"))
        .unwrap()
        .len();
    let l1_total = kf_len + vs_len;
    assert!(
        kf_len <= TEST_MAX_FILE_BYTES as u64
            && vs_len <= TEST_MAX_FILE_BYTES as u64
            && l1_total > TEST_MAX_FILE_BYTES as u64
            && l1_total < 32 * 1024 * 1024,
        "test setup expects each L1 file <= 16 MiB and combined L1 between 16 and 32 MiB, got kf={kf_len}, vs={vs_len}"
    );

    // Normal growing write MUST still fail closed with storage budget error.
    let grow_err = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap_err();
    assert!(
        matches!(
            &grow_err,
            Error::Storage(StorageError::StateConflict(msg))
                if msg.contains("exceeds undo snapshot limit")
        ),
        "growing L1 write above 16 MiB must fail closed with scoped budget error, got {grow_err:?}"
    );

    // Shrinking recovery: `run_storage_cleanup` MUST succeed and bring L1 back under 16 MiB!
    let report = app
        .run_storage_cleanup(Some(PW))
        .expect("run_storage_cleanup escape hatch must recover oversized L1");
    assert_eq!(report.expired_fingerprints_removed, 4_500);
    assert_eq!(report.archived_items_removed, 2_500);
    let kf_after = fs::metadata(
        dir.path()
            .join(&prof.folder_name)
            .join("known_fingerprints.enc"),
    )
    .unwrap()
    .len();
    let vs_after = fs::metadata(dir.path().join(&prof.folder_name).join("vouchers.enc"))
        .unwrap()
        .len();
    assert!(
        kf_after + vs_after < 2 * 1024 * 1024,
        "L1 must shrink below 16 MiB after cleanup, got {}",
        kf_after + vs_after
    );

    // Normal writes work again after cleanup recovery.
    app.create_new_voucher(
        &REGULAR_TEST_STANDARD_TOML,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        Some(PW),
    )
    .expect("normal FullWallet writes must work again once L1 is back under 16 MiB");
}

#[test]
fn p3_17c1_scoped_undo_crash_atomicity_preserves_untouched_blobs_and_cleans_created() {
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceAtom", PW);
    let profile_dir = dir.path().join(&prof.folder_name);
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let keep_bytes = vec![0x77u8; 5 * 1024 * 1024];
    let old_bytes = vec![0x11u8; 1024 * 1024];
    let del_bytes = vec![0x22u8; 1024 * 1024];
    app.save_blobs(
        StorageTier::Sealed,
        &[
            ("own_media_keep", &keep_bytes),
            ("own_media_old", &old_bytes),
            ("own_media_del", &del_bytes),
        ],
        Some(PW),
    )
    .unwrap();
    let keep_raw_before = fs::read(profile_dir.join("generic_own_media_keep.enc")).unwrap();

    // Fault CompanionOnly mutation: untouched keep blob must stay byte-identical on disk,
    // overwritten & deleted blobs restore, newly created blob vanishes.
    human_money_core::storage::file_storage::inject_write_fault_once("seal.enc");
    let err1 = app
        .commit_sealed_changes(
            &[
                ("own_media_old", b"new-content"),
                ("own_media_created", b"temp"),
            ],
            &["own_media_del"],
            Some(PW),
        )
        .unwrap_err();
    assert!(matches!(err1, Error::Storage(StorageError::Io(_))));
    assert_eq!(
        fs::read(profile_dir.join("generic_own_media_keep.enc")).unwrap(),
        keep_raw_before,
        "untouched sealed blob ciphertext must remain untouched and byte-identical on rollback"
    );
    assert!(!profile_dir.join("generic_own_media_created.enc").exists());
    assert_eq!(
        app.load_blob(StorageTier::Sealed, "own_media_old", Some(PW))
            .unwrap(),
        old_bytes
    );
    assert_eq!(
        app.load_blob(StorageTier::Sealed, "own_media_del", Some(PW))
            .unwrap(),
        del_bytes
    );

    // Fault FullWallet mutation: untouched keep blob remains byte-identical, L1 rolls back cleanly.
    human_money_core::storage::file_storage::inject_write_fault_once("seal.enc");
    let err2 = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "25.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap_err();
    assert!(matches!(err2, Error::Storage(StorageError::Io(_))));
    assert_eq!(
        fs::read(profile_dir.join("generic_own_media_keep.enc")).unwrap(),
        keep_raw_before
    );
    assert_eq!(
        app.check_integrity(Some(PW)).unwrap(),
        IntegrityReport::Valid
    );
}

#[test]
fn p3_17c1_restore_backup_enforces_per_file_and_l1_scope_budget() {
    let dir = tempdir().unwrap();
    let (mut src_app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceBak", PW);
    let mut blob_store: HashMap<String, Vec<u8>> = HashMap::new();

    // Seed 5 x 4 MiB = 20 MiB Sealed blobs (each <= 16 MiB, combined > 16 MiB).
    let chunk_4m = vec![0x5Au8; 4 * 1024 * 1024];
    for idx in 0..5 {
        src_app
            .save_blob(
                StorageTier::Sealed,
                &format!("media_{idx}"),
                &chunk_4m,
                Some(PW),
            )
            .unwrap();
    }
    let diff = src_app
        .create_differential_backup(
            None,
            BackupProtection::CustomBackupPassword("BakPw123!"),
            Some(PW),
        )
        .unwrap();
    blob_store.extend(diff.put_blobs.clone());

    let restore_dir = tempdir().unwrap();
    let mut dst_app = AppService::new(restore_dir.path()).unwrap();
    let outcome = dst_app
        .restore_backup(
            &diff.encrypted_manifest_bytes,
            &blob_store,
            BackupRestoreCredentials::BackupPassword("BakPw123!"),
            "NewLocalPw123!",
            "restored-dev-1".into(),
        )
        .expect("restore of valid 20 MiB backup (each blob <= 16 MiB) must succeed");
    assert!(!outcome.folder_name.is_empty());

    // Tampered/oversized single blob (> MAX_STORAGE_FILE_BYTES) must be rejected before activation.
    let mut bad_blobs = blob_store;
    let (_k, v) = bad_blobs
        .iter_mut()
        .find(|(_k, v)| v.len() > 1024 * 1024)
        .expect("backup must contain at least one >1 MiB media blob");
    *v = vec![0x99u8; TEST_MAX_FILE_BYTES + 1];
    let before_profiles = dst_app.list_profiles().unwrap().len();
    let err = dst_app
        .restore_backup(
            &diff.encrypted_manifest_bytes,
            &bad_blobs,
            BackupRestoreCredentials::BackupPassword("BakPw123!"),
            "NewLocalPw123!",
            "restored-dev-2".into(),
        )
        .unwrap_err();
    assert!(
        matches!(
            &err,
            Error::Storage(StorageError::IntegrityViolation(msg))
                if msg.contains("exceeds maximum file size limit")
        ),
        "oversized backup blob must be rejected by MAX_STORAGE_FILE_BYTES before activation, got {err:?}"
    );
    assert_eq!(dst_app.list_profiles().unwrap().len(), before_profiles);
}

fn seed_oversized_l1_wallet_18mib(
    base_dir: &std::path::Path,
    app: &mut AppService,
    alice_id: &str,
    with_newly_expired_active_voucher: bool,
) {
    let old_vu = (Utc::now()
        - Duration::days(
            365 * human_money_core::app_service::DEFAULT_ARCHIVE_GRACE_PERIOD_YEARS + 60,
        ))
    .to_rfc3339_opts(SecondsFormat::Micros, true);
    let past_vu = (Utc::now() - Duration::days(5)).to_rfc3339_opts(SecondsFormat::Micros, true);
    let padding_str = "X".repeat(2048);
    {
        let (w, _) = app.get_unlocked_mut_for_test();
        for i in 0..4_000 {
            w.bundle_meta_store.history.insert(
                format!("l1_bndl_{i}"),
                human_money_core::models::profile::TransactionBundleHeader {
                    bundle_id: format!("l1_bndl_{i}"),
                    notes: Some(padding_str.clone()),
                    ..Default::default()
                },
            );
        }
        let mut base_arch = human_money_core::test_utils::create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.to_string()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "5.00".into(),
                    description: Some(padding_str),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
            &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
            &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
            &ACTORS.alice.signing_key,
        );
        base_arch.valid_until = old_vu;
        for i in 0..2_500 {
            let mut v = base_arch.clone();
            v.voucher_id = format!("arch_oversized_rec_{i}");
            w.add_voucher_instance(
                format!("arch_rec_lid_{i}"),
                v,
                human_money_core::VoucherStatus::Archived,
            );
        }
        if with_newly_expired_active_voucher {
            let mut stale_active = base_arch;
            stale_active.voucher_id = "stale_active_on_login".into();
            stale_active.valid_until = past_vu;
            w.add_voucher_instance(
                "stale_active_lid".into(),
                stale_active,
                human_money_core::VoucherStatus::Active,
            );
        }
    }
    app.flush_wallet_and_seal_for_test(Some(PW)).unwrap();
    let prof_dir = app
        .list_profiles()
        .unwrap()
        .into_iter()
        .next()
        .unwrap()
        .folder_name;
    let base = base_dir.join(&prof_dir);
    let vs_len = fs::metadata(base.join("vouchers.enc")).unwrap().len();
    let bm_len = fs::metadata(base.join("bundles.meta.enc")).unwrap().len();
    assert!(
        vs_len <= TEST_MAX_FILE_BYTES as u64
            && bm_len <= TEST_MAX_FILE_BYTES as u64
            && vs_len + bm_len > TEST_MAX_FILE_BYTES as u64,
        "oversized L1 fixture must stay <=16 MiB per file and >16 MiB combined, got vs={vs_len}, bm={bm_len}"
    );
}

#[test]
fn p3_17c1_restore_backup_allows_recovery_18mib_and_rejects_above_32mib() {
    let dir = tempdir().unwrap();
    let (mut src_app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceBakL1", PW);
    let alice_id = src_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    seed_oversized_l1_wallet_18mib(dir.path(), &mut src_app, &alice_id, false);
    let diff = src_app
        .create_differential_backup(
            None,
            BackupProtection::CustomBackupPassword("BakPw123!"),
            Some(PW),
        )
        .unwrap();

    // Part 1: (16..=32] MiB L1 backup restores cleanly under BudgetMode::Recovery (no 16-32 MiB dead zone).
    let restore_dir = tempdir().unwrap();
    let mut dst_app = AppService::new(restore_dir.path()).unwrap();
    let outcome = dst_app
        .restore_backup(
            &diff.encrypted_manifest_bytes,
            &diff.put_blobs,
            BackupRestoreCredentials::BackupPassword("BakPw123!"),
            "NewLocalPw123!",
            "restored-dev-l1".into(),
        )
        .expect("(16..=32] MiB L1 backup must restore cleanly under BudgetMode::Recovery");
    assert!(dst_app.is_wallet_unlocked());
    assert!(!outcome.folder_name.is_empty());

    // Part 2: >32 MiB L1 backup is still rejected fail-closed with `exceeds scoped undo snapshot limit`.
    {
        let (w, _) = dst_app.get_unlocked_mut_for_test();
        let big_sig = "z".repeat(4_000);
        for i in 0..2_700 {
            w.own_fingerprints
                .history
                .entry(format!("ds-over32-{i}"))
                .or_default()
                .push(human_money_core::models::conflict::TransactionFingerprint {
                    ds_tag: format!("ds-over32-{i}"),
                    t_id: format!("t-over32-{i}"),
                    layer2_signature: big_sig.clone(),
                    deletable_at: "2099-01-01T00:00:00Z".into(),
                    ..Default::default()
                });
        }
        for i in 0..1_500 {
            w.known_fingerprints
                .local_history
                .entry(format!("ds-loc32-{i}"))
                .or_default()
                .push(human_money_core::models::conflict::TransactionFingerprint {
                    ds_tag: format!("ds-loc32-{i}"),
                    t_id: format!("t-loc32-{i}"),
                    layer2_signature: big_sig.clone(),
                    deletable_at: "2099-01-01T00:00:00Z".into(),
                    ..Default::default()
                });
        }
    }
    dst_app
        .flush_wallet_and_seal_for_test(Some("NewLocalPw123!"))
        .unwrap();
    let diff_over32 = dst_app
        .create_differential_backup(
            None,
            BackupProtection::CustomBackupPassword("BakPw123!"),
            Some("NewLocalPw123!"),
        )
        .unwrap();

    let restore_over32_dir = tempdir().unwrap();
    let mut dst_over32 = AppService::new(restore_over32_dir.path()).unwrap();
    let before_profiles = dst_over32.list_profiles().unwrap().len();
    let err = dst_over32
        .restore_backup(
            &diff_over32.encrypted_manifest_bytes,
            &diff_over32.put_blobs,
            BackupRestoreCredentials::BackupPassword("BakPw123!"),
            "NewLocalPw123!",
            "restored-dev-l1-over32".into(),
        )
        .unwrap_err();
    assert!(
        matches!(
            &err,
            Error::Storage(StorageError::InvalidFormat(msg))
                if msg.contains("exceeds scoped undo snapshot limit")
        ),
        "restore_backup must reject >32 MiB L1 scope fail-closed, got {err:?}"
    );
    assert_eq!(dst_over32.list_profiles().unwrap().len(), before_profiles);
}

#[test]
fn p3_17c1_recovery_mode_allows_login_and_reconciliation_on_oversized_l1() {
    let dir = tempdir().unwrap();
    let (mut app, prof) =
        setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceL1NonShrinkingRec", PW);
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    seed_oversized_l1_wallet_18mib(dir.path(), &mut app, &alice_id, true);
    app.logout();

    // 1. Login with cleanup_on_login=false sweeps stale_active -> Expired + emits event (non-shrinking commit).
    let mut reopened = AppService::new(dir.path()).unwrap();
    reopened
        .login(&prof.folder_name, PW, false, "test-id".into())
        .expect("BudgetMode::Recovery must allow login lifecycle/event persist on (16 MiB, 32 MiB] L1 wallet");
    assert_eq!(
        reopened
            .with_wallet(|w| w.voucher_store.vouchers["stale_active_lid"].status.clone())
            .unwrap(),
        human_money_core::VoucherStatus::Expired
    );

    // 2. Rollback reconciliation (non-shrinking seal/state update) must also succeed on oversized L1.
    reopened
        .reconcile_rollback_with_diagnostics(&[], Some(1), Some(PW))
        .expect(
            "BudgetMode::Recovery must allow rollback reconciliation on (16 MiB, 32 MiB] L1 wallet",
        );

    // 3. Normal growing writes must STILL fail closed above 16 MiB.
    let grow_err = reopened
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap_err();
    assert!(
        matches!(
            &grow_err,
            Error::Storage(StorageError::StateConflict(msg))
                if msg.contains("exceeds undo snapshot limit")
        ),
        "BudgetMode::Normal must still fail closed on >16 MiB L1, got {grow_err:?}"
    );
}
