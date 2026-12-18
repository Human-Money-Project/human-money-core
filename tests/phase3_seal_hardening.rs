#![cfg(not(target_arch = "wasm32"))]

use chrono::{Datelike, Duration, Months, SecondsFormat, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::models::layer2_api::ObservedSlotState;
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::SealLockReason;
use human_money_core::models::storage_integrity::IntegrityReport;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::services::conflict_manager;
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::build_hop_lock_entry;
use human_money_core::storage::SecondaryScope;
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
    create_voucher_for_manipulation, setup_service_with_profile,
};
use human_money_core::{Error, StorageTier, VoucherStatus};
use humoco_proto::{AnchorAuthority, AnchorManifest, GenesisTicket, NominatedBy, encode_quarter};
use std::collections::BTreeMap;
use std::fs;
use tempfile::tempdir;

const PW: &str = "Phase3SealPass123!";

fn make_l2_fixture() -> (AnchorManifest, [u8; 32], Vec<GenesisTicket>) {
    let keys = [
        SigningKey::from_bytes(&[81; 32]),
        SigningKey::from_bytes(&[82; 32]),
        SigningKey::from_bytes(&[83; 32]),
    ];
    let creator_mig = SigningKey::from_bytes(&[84; 32]);
    let g_mig = SigningKey::from_bytes(&[85; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![
            test_utils::signed_server_entry(
                "https://s1.example/sync.php",
                "https://s1.example/locks",
                &keys[0],
                keys[0].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
            test_utils::signed_server_entry(
                "https://s2.example/sync.php",
                "https://s2.example/locks",
                &keys[1],
                keys[1].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
            test_utils::signed_server_entry(
                "https://s3.example/sync.php",
                "https://s3.example/locks",
                &keys[2],
                keys[2].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
        ],
        successors: vec![],
        authority: AnchorAuthority {
            creator_mig_pub: creator_mig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![g_mig.verifying_key().to_bytes()],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    let tickets = keys
        .iter()
        .map(|sk| {
            let mut t = GenesisTicket {
                anchor_id,
                retain_until_quarter: retain_q,
                issued_at: 1_760_000_000,
                lock_pub: sk.verifying_key().to_bytes(),
                bound_root_slot: None,
                sig: [0; 64],
            };
            t.sig = sk.sign(&t.digest()).to_bytes();
            t
        })
        .collect();
    (manifest, anchor_id, tickets)
}

#[test]
fn p3_9b_archive_cleanup_within_31d_and_p3m_window_then_companion_commit_and_relogin() {
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice9b", PW);
    let local_device_id = app.with_wallet(|w| w.local_instance_id.clone()).unwrap();

    // Pick a `valid_until` in the middle of the previous month minus `grace_years`
    // so `end_of_month(valid_until) + grace` is in the past (archived voucher evicted),
    // while `init.deletable_at = end_of_month(valid_until) + P3M` keeps the init
    // fingerprint alive across cleanup. Without persisted `own_fingerprints`, next
    // `Wallet::load` wipes the init fingerprint in RAM and `CommitCompanionOnly`
    // permanently locks out the wallet with `StateRollbackDetected`.
    let grace_years = human_money_core::app_service::DEFAULT_ARCHIVE_GRACE_PERIOD_YEARS;
    let now = Utc::now();
    let first_of_curr_month = now
        .date_naive()
        .with_day(1)
        .unwrap()
        .and_hms_opt(0, 0, 0)
        .unwrap();
    let prev_month_mid =
        chrono::DateTime::<Utc>::from_naive_utc_and_offset(first_of_curr_month, Utc)
            - Duration::days(15);
    let vu_dt = prev_month_mid
        .checked_sub_months(Months::new((grace_years as u32) * 12))
        .unwrap();
    let vu_str = vu_dt.to_rfc3339_opts(SecondsFormat::Micros, true);

    let mut arch_v = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        &REGULAR_TEST_STANDARD.0,
        &REGULAR_TEST_STANDARD.1,
        &ACTORS.alice.signing_key,
    );
    arch_v.valid_until = vu_str;
    let init_fp =
        conflict_manager::create_fingerprint_for_transaction(&arch_v.transactions[0], &arch_v)
            .unwrap();
    let init_tag = init_fp.ds_tag.clone();

    {
        let (w, _) = app.get_unlocked_mut_for_test();
        w.add_voucher_instance("arch-win-1".into(), arch_v, VoucherStatus::Archived);
        w.own_fingerprints
            .history
            .entry(init_tag.clone())
            .or_default()
            .push(init_fp.clone());
        w.known_fingerprints
            .local_history
            .entry(init_tag.clone())
            .or_default()
            .push(init_fp);
    }
    app.flush_wallet_and_seal_for_test(Some(PW)).unwrap();

    let report = app.run_storage_cleanup(Some(PW)).unwrap();
    assert_eq!(report.archived_items_removed, 1);
    assert!(
        app.with_wallet(|w| w.own_fingerprints.history.contains_key(&init_tag))
            .unwrap(),
        "init fingerprint within P3M grace window must stay in own_fingerprints after cleanup"
    );

    app.logout();
    app.login(&prof.folder_name, PW, false, local_device_id.clone())
        .expect("first login after cleanup must succeed");

    // Trigger CommitCompanionOnly: must seal persisted state identically without wiping own_fingerprints.
    app.save_blob(StorageTier::Sealed, "ui_note", b"v1", Some(PW))
        .expect("CommitCompanionOnly must not drift state vs disk");
    app.logout();

    app.login(&prof.folder_name, PW, false, local_device_id)
        .expect("second login after CommitCompanionOnly must not trigger StateRollbackDetected");
    assert_eq!(
        app.check_integrity(Some(PW)).unwrap(),
        IntegrityReport::Valid
    );
}

#[test]
fn p3_17a1_reconcile_voucher_state_and_hop_reject_tampered_local_state() {
    human_money_core::set_signature_bypass(false);
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice17a1", PW);
    let (manifest, anchor_id, tickets) = make_l2_fixture();
    app.register_l2_anchor_template(manifest.clone(), tickets, Some(PW))
        .unwrap();

    let profile_dir = dir.path().join(&prof.folder_name);
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v1 = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "40.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap();
    let local_id = app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|v| v.voucher.voucher_id == v1.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();

    // Snapshot valid 1-voucher seal before adding a 2nd voucher so store generation matches disk.
    let old_seal = fs::read(profile_dir.join("seal.enc")).unwrap();
    let _v2 = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "20.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap();
    let spent = app
        .with_wallet_and_identity(|w, id| {
            let mut copy = w.clone();
            copy._execute_single_transfer(
                id,
                &REGULAR_TEST_STANDARD.0,
                &local_id,
                &ACTORS.bob.identity.user_id,
                "40.00",
                None,
                None,
                None,
            )
            .unwrap()
        })
        .unwrap();
    let holder_key = test_utils::derive_holder_key(&v1, &ACTORS.alice.identity.signing_key);
    let proof = create_output_proof(&spent, &holder_key).unwrap();
    let mut outputs = BTreeMap::new();
    outputs.insert(spent.transactions.last().unwrap().t_id.clone(), proof);
    let successor_entry = build_hop_lock_entry(&spent, 1, &outputs, None, 0).unwrap();

    // Positive control under ForkDetected on intact wallet must succeed.
    assert!(
        app.persist_seal_lock_reason(SealLockReason::ForkDetected, Some(PW))
            .unwrap()
    );
    let _ = app
        .reconcile_voucher_hop_entry(
            &local_id,
            0,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(PW),
        )
        .expect("intact wallet under ForkDetected must reconcile cleanly");

    // Attack: swap back old `seal.enc` (store generations match, only seal state hash lags).
    fs::write(profile_dir.join("seal.enc"), &old_seal).unwrap();

    let err_state = app
        .reconcile_voucher_state(
            &local_id,
            ObservedSlotState::Entry(&successor_entry),
            Some(&manifest),
            0,
            Some(PW),
        )
        .unwrap_err();
    assert!(
        matches!(err_state, Error::StateRollbackDetected),
        "reconcile_voucher_state must fail closed with StateRollbackDetected on stale seal.enc, got {err_state:?}"
    );

    let err_hop = app
        .reconcile_voucher_hop_entry(
            &local_id,
            0,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(PW),
        )
        .unwrap_err();
    assert!(
        matches!(err_hop, Error::StateRollbackDetected),
        "reconcile_voucher_hop_entry must fail closed with StateRollbackDetected on stale seal.enc, got {err_hop:?}"
    );
}

#[test]
fn p3_17a1_prepare_rejects_tampered_seal_without_generation_bump() {
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AlicePrep", PW);
    let profile_dir = dir.path().join(&prof.folder_name);
    let old_seal = fs::read(profile_dir.join("seal.enc")).unwrap();

    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    app.create_new_voucher(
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
    .unwrap();

    // Replace seal.enc with older valid seal WITHOUT touching `.wallet.generation` (`should_reload == false`).
    fs::write(profile_dir.join("seal.enc"), &old_seal).unwrap();

    let err_full = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "5.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap_err();
    assert!(
        matches!(err_full, Error::StateRollbackDetected),
        "FullWallet prepare must reject stale seal without gen bump, got {err_full:?}"
    );

    let err_companion = app
        .save_blob(StorageTier::Sealed, "prefs", b"val", Some(PW))
        .unwrap_err();
    assert!(
        matches!(err_companion, Error::StateRollbackDetected),
        "CommitCompanionOnly prepare must reject stale seal without gen bump, got {err_companion:?}"
    );
}

#[test]
fn p3_17a1_login_secondary_and_handover_verify_loaded_wallet_matches_seal() {
    let dir = tempdir().unwrap();
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceLogin", PW);
    let local_device_id = app.with_wallet(|w| w.local_instance_id.clone()).unwrap();
    let profile_dir = dir.path().join(&prof.folder_name);
    app.enable_secondary_auth(PW, "sec-pin", SecondaryScope::DailyPay)
        .unwrap();

    let old_own_fps = fs::read(profile_dir.join("own_fingerprints.enc")).unwrap();
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    app.create_new_voucher(
        &REGULAR_TEST_STANDARD_TOML,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "30.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        Some(PW),
    )
    .unwrap();
    app.logout();

    // Baseline secondary login succeeds on intact wallet.
    app.login_with_secondary(&prof.folder_name, "sec-pin", false, local_device_id.clone())
        .expect("baseline secondary login must succeed");
    app.logout();

    // Tamper own_fingerprints.enc back to old snapshot.
    fs::write(profile_dir.join("own_fingerprints.enc"), &old_own_fps).unwrap();

    let err_primary = app
        .login(&prof.folder_name, PW, false, local_device_id.clone())
        .unwrap_err();
    assert!(
        matches!(err_primary, Error::StateRollbackDetected),
        "login must reject tampered own_fingerprints.enc, got {err_primary:?}"
    );

    let err_sec = app
        .login_with_secondary(&prof.folder_name, "sec-pin", false, local_device_id)
        .unwrap_err();
    assert!(
        matches!(err_sec, Error::StateRollbackDetected),
        "login_with_secondary must reject tampered own_fingerprints.enc, got {err_sec:?}"
    );

    let err_handover = app
        .handover_to_this_device(&prof.folder_name, PW, "handover-device-2".into())
        .unwrap_err();
    assert!(
        matches!(err_handover, Error::StateRollbackDetected),
        "handover_to_this_device must reject tampered own_fingerprints.enc, got {err_handover:?}"
    );
}
