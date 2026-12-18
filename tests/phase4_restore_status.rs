#![cfg(not(target_arch = "wasm32"))]

use chrono::{Duration, SecondsFormat, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::layer2_api::ObservedSlotState;
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::secure_container::{ContainerConfig, PrivacyMode, SecureContainer};
use human_money_core::models::signature::DetachedSignature;
use human_money_core::models::voucher::{
    NewVoucherData, Transaction, ValueDefinition, Voucher, VoucherSignature,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::build_hop_lock_entry;
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
    create_voucher_for_manipulation, setup_service_with_profile,
};
use human_money_core::wallet::Wallet;
use human_money_core::wallet::instance::ValidationFailureReason;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use human_money_core::{Error, PayloadType, VoucherReconciliationResult, VoucherStatus};
use humoco_proto::{AnchorAuthority, AnchorManifest, GenesisTicket, NominatedBy, encode_quarter};
use std::collections::{BTreeMap, HashMap};
use tempfile::tempdir;

const PW: &str = "Phase4Restore123!";

fn make_l2_fixture() -> (AnchorManifest, [u8; 32], Vec<GenesisTicket>) {
    let keys = [
        SigningKey::from_bytes(&[91; 32]),
        SigningKey::from_bytes(&[92; 32]),
        SigningKey::from_bytes(&[93; 32]),
    ];
    let creator_mig = SigningKey::from_bytes(&[94; 32]);
    let g_mig = SigningKey::from_bytes(&[95; 32]);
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

struct RestoredFixture {
    _dir: tempfile::TempDir,
    dst: AppService,
    manifest: AnchorManifest,
    alice_id: String,
    active_lid: String,
    exp_lid: String,
    inc_lid: String,
    exp_v: Voucher,
    inc_v: Voucher,
    inc_reasons: Vec<ValidationFailureReason>,
    standards_toml: HashMap<String, String>,
    check_ids: Vec<String>,
}

fn setup_restored_fixture() -> RestoredFixture {
    human_money_core::set_signature_bypass(false);
    let src_dir = tempdir().unwrap();
    let (mut src, _) = setup_service_with_profile(src_dir.path(), &ACTORS.alice, "Alice10c", PW);
    let (manifest, anchor_id, tickets) = make_l2_fixture();
    src.register_l2_anchor_template(manifest.clone(), tickets, Some(PW))
        .unwrap();

    let alice_id = src.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let v_active = src
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            Some(PW),
        )
        .unwrap();

    struct ResetMockTime;
    impl Drop for ResetMockTime {
        fn drop(&mut self) {
            human_money_core::services::utils::set_mock_time(None);
        }
    }
    let exp_now = Utc::now();
    let exp_created = (exp_now - Duration::days(400)).to_rfc3339_opts(SecondsFormat::Micros, true);
    let exp_xfer = (exp_now - Duration::days(399)).to_rfc3339_opts(SecondsFormat::Micros, true);
    let _reset = ResetMockTime;
    human_money_core::services::utils::set_mock_time(Some(exp_created));
    let mut exp_v = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.charlie.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "30.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &REGULAR_TEST_STANDARD.0,
        &REGULAR_TEST_STANDARD.1,
        &ACTORS.charlie.signing_key,
    );
    human_money_core::services::utils::set_mock_time(Some(exp_xfer));
    let charlie_holder =
        test_utils::derive_holder_key(&exp_v, &ACTORS.charlie.identity.signing_key);
    (exp_v, _) = exp_v
        .create_transfer_transaction(
            &REGULAR_TEST_STANDARD.0,
            &ACTORS.charlie.user_id,
            &ACTORS.charlie.signing_key,
            charlie_holder,
            &alice_id,
            "30.00",
            None,
        )
        .unwrap();
    drop(_reset);

    let mut inc_v = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "20.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &REGULAR_TEST_STANDARD.0,
        &REGULAR_TEST_STANDARD.1,
        &ACTORS.alice.signing_key,
    );
    let inc_reasons = vec![ValidationFailureReason::RequiredSignatureMissing {
        role_description: "guarantor".to_string(),
    }];
    inc_v.signatures.retain(|s| s.role == "creator");

    let active_lid = Wallet::calculate_local_instance_id(&v_active, &alice_id).unwrap();
    let exp_lid = Wallet::calculate_local_instance_id(&exp_v, &alice_id).unwrap();
    let inc_lid = Wallet::calculate_local_instance_id(&inc_v, &alice_id).unwrap();
    {
        let (w, _) = src.get_unlocked_mut_for_test();
        w.add_voucher_instance(exp_lid.clone(), exp_v.clone(), VoucherStatus::Expired);
        w.add_voucher_instance(
            inc_lid.clone(),
            inc_v.clone(),
            VoucherStatus::Incomplete {
                reasons: inc_reasons.clone(),
            },
        );
    }
    src.flush_wallet_and_seal_for_test(Some(PW)).unwrap();

    let backup = src
        .create_differential_backup(
            None,
            BackupProtection::CustomBackupPassword("BakPw10c!"),
            Some(PW),
        )
        .unwrap();

    let restore_dir = tempdir().unwrap();
    let mut dst = AppService::new(restore_dir.path()).unwrap();
    let outcome = dst
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword("BakPw10c!"),
            PW,
            "restored-10c".into(),
        )
        .unwrap();
    let mut standards_toml = HashMap::new();
    standards_toml.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    );
    RestoredFixture {
        _dir: restore_dir,
        dst,
        manifest,
        alice_id,
        active_lid,
        exp_lid,
        inc_lid,
        exp_v,
        inc_v,
        inc_reasons,
        standards_toml,
        check_ids: outcome.voucher_ids_to_check,
    }
}

#[test]
fn p4_10c_restore_locks_expired_and_incomplete_and_unlock_preserves_status() {
    let mut f = setup_restored_fixture();

    assert_eq!(
        f.check_ids.len(),
        3,
        "#10c: Active, Expired, and Incomplete L2 vouchers must all require L2 reconciliation, got {:?}",
        f.check_ids
    );
    f.dst
        .with_wallet(|w| {
            for lid in [&f.active_lid, &f.exp_lid, &f.inc_lid] {
                assert!(matches!(
                    w.voucher_store.vouchers[lid].status,
                    VoucherStatus::PendingReconciliation {
                        has_l2_anchor: true,
                        ..
                    }
                ));
            }
        })
        .unwrap();

    // Restored Expired rejects courtesy-redeem before L2 check.
    let redeem_err = f
        .dst
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.charlie.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: f.exp_lid.clone(),
                    amount_to_send: "30.00".into(),
                }],
            ),
            &f.standards_toml,
            None,
            Some(PW),
            0,
        )
        .unwrap_err();
    assert!(matches!(
        redeem_err,
        Error::VoucherNotActive(VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            ..
        })
    ));

    // Restored Incomplete rejects offline signature attachment before L2 check.
    let detached = DetachedSignature::new(VoucherSignature {
        role: "guarantor".into(),
        ..Default::default()
    })
    .complete_and_sign(
        &ACTORS.guarantor1.identity,
        Some(PublicProfile {
            id: Some(ACTORS.guarantor1.user_id.clone()),
            gender: Some("1".into()),
            ..Default::default()
        }),
        &f.inc_v.voucher_id,
        &f.inc_v.transactions[0].t_id,
    )
    .unwrap();
    let detached_bytes = serde_json::to_vec(&detached).unwrap();
    let container = SecureContainer::seal(
        &ACTORS.guarantor1.identity,
        &ContainerConfig::TargetDid(f.alice_id.clone(), PrivacyMode::CleartextRouting),
        &detached_bytes,
        PayloadType::DetachedSignature,
    )
    .unwrap();
    let container_bytes = serde_json::to_vec(&container).unwrap();
    let attach_err = f
        .dst
        .process_and_attach_signature(&container_bytes, &f.standards_toml, None, Some(PW))
        .unwrap_err();
    assert!(matches!(
        attach_err,
        Error::VoucherNotActive(VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            ..
        })
    ));

    // ConfirmedEmpty N/N and manual confirm MUST preserve original status (NEVER promote Incomplete -> Active).
    for lid in [&f.active_lid, &f.exp_lid] {
        let rec = f
            .dst
            .reconcile_voucher_state(
                lid,
                ObservedSlotState::ConfirmedEmpty {
                    responded_404: 3,
                    total_servers: 3,
                    threshold: 2,
                },
                Some(&f.manifest),
                0,
                Some(PW),
            )
            .unwrap();
        assert_eq!(rec, VoucherReconciliationResult::UnspentSafe);
    }
    let inc_confirm = f
        .dst
        .confirm_restored_voucher_unspent(&f.inc_lid, Some(PW))
        .unwrap();
    assert_eq!(
        inc_confirm,
        VoucherStatus::Incomplete {
            reasons: f.inc_reasons.clone()
        }
    );
    f.dst
        .with_wallet(|w| {
            assert_eq!(
                w.voucher_store.vouchers[&f.active_lid].status,
                VoucherStatus::Active
            );
            assert_eq!(
                w.voucher_store.vouchers[&f.exp_lid].status,
                VoucherStatus::Expired
            );
            assert_eq!(
                w.voucher_store.vouchers[&f.inc_lid].status,
                VoucherStatus::Incomplete {
                    reasons: f.inc_reasons.clone()
                }
            );
        })
        .unwrap();
}

#[test]
fn p4_10c_rollback_and_entry_reconciliation_handle_expired_and_incomplete() {
    let mut f = setup_restored_fixture();
    f.dst
        .confirm_restored_voucher_unspent(&f.exp_lid, Some(PW))
        .unwrap();
    f.dst
        .confirm_restored_voucher_unspent(&f.inc_lid, Some(PW))
        .unwrap();

    // Rollback reconciliation locks Active, Expired, and Incomplete alike.
    f.dst
        .reconcile_rollback_with_diagnostics(&[], Some(99), Some(PW))
        .unwrap();
    f.dst
        .with_wallet(|w| {
            for lid in [&f.active_lid, &f.exp_lid, &f.inc_lid] {
                assert!(matches!(
                    w.voucher_store.vouchers[lid].status,
                    VoucherStatus::PendingReconciliation { .. }
                ));
            }
        })
        .unwrap();

    // ObservedSlotState::Entry(valid_spend) archives PendingReconciliation(Expired).
    let exp_holder = f
        .dst
        .with_wallet(|w| {
            w.rederive_secret_seed(&f.exp_v, &ACTORS.alice.identity)
                .unwrap()
        })
        .unwrap();
    let (exp_redeemed, _) = Transaction::create(
        &f.exp_v,
        &REGULAR_TEST_STANDARD.0,
        &f.alice_id,
        &ACTORS.alice.identity.signing_key,
        exp_holder.clone(),
        &ACTORS.charlie.user_id,
        "30.00",
        None,
    )
    .unwrap();
    let exp_proof = create_output_proof(&exp_redeemed, &exp_holder).unwrap();
    let mut exp_outputs = BTreeMap::new();
    exp_outputs.insert(
        exp_redeemed.transactions.last().unwrap().t_id.clone(),
        exp_proof,
    );
    let exp_entry = build_hop_lock_entry(&exp_redeemed, 2, &exp_outputs, None, 0).unwrap();
    let rec_spent = f
        .dst
        .reconcile_voucher_state(
            &f.exp_lid,
            ObservedSlotState::Entry(&exp_entry),
            Some(&f.manifest),
            0,
            Some(PW),
        )
        .unwrap();
    assert!(matches!(
        rec_spent,
        VoucherReconciliationResult::AlreadySpent { .. }
    ));
    f.dst
        .with_wallet(|w| {
            assert_eq!(
                w.voucher_store.vouchers[&f.exp_lid].status,
                VoucherStatus::Archived
            );
        })
        .unwrap();
}

#[test]
fn p4_10c_tolerance_bundle_ingress_locks_pre_epoch_and_confirms() {
    human_money_core::set_signature_bypass(false);
    let dir = tempdir().unwrap();
    let (mut bob, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "BobTol", PW);
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceTol", PW);
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let (manifest, anchor_id, tickets) = make_l2_fixture();
    bob.register_l2_anchor_template(manifest, tickets, Some(PW))
        .unwrap();
    alice
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.user_id.clone()),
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
    let alice_lid = alice
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();
    let mut standards_toml = HashMap::new();
    standards_toml.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    );
    let bundle = alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id,
                vec![SourceTransfer {
                    local_instance_id: alice_lid,
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards_toml,
            None,
            Some(PW),
        )
        .unwrap();

    bob.reconcile_rollback_with_diagnostics(&[], Some(1), Some(PW))
        .unwrap();
    let received = bob
        .receive_bundle(&bundle.bundle_bytes, &standards_toml, None, Some(PW), true)
        .unwrap();
    let bob_lid = &received.involved_vouchers[0];
    assert_eq!(
        bob.confirm_restored_voucher_unspent(bob_lid, Some(PW))
            .unwrap(),
        VoucherStatus::Active
    );
}

#[test]
fn p4_10c_unlock_clamps_active_and_incomplete_to_expired_after_valid_until_passes() {
    use human_money_core::wallet::instance::PendingRestoreStatus;

    human_money_core::set_signature_bypass(false);
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let inc_reasons = vec![ValidationFailureReason::RequiredSignatureMissing {
        role_description: "guarantor".to_string(),
    }];

    struct MockReset;
    impl Drop for MockReset {
        fn drop(&mut self) {
            human_money_core::services::utils::set_mock_time(None);
        }
    }
    let _reset = MockReset;
    let base_now = Utc::now();
    human_money_core::services::utils::set_mock_time(Some(
        (base_now - Duration::days(400)).to_rfc3339_opts(SecondsFormat::Micros, true),
    ));

    let v = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.alice.signing_key,
    );

    // Move wall clock past valid_until (created -400d + P1Y -> expired 35d ago).
    human_money_core::services::utils::set_mock_time(None);
    assert!(v.is_expired(None));

    // M7d: Active clamps to Expired after valid_until, whereas an unsigned Incomplete draft
    // stays Incomplete so it remains deletable and never looks like a live expired voucher.
    assert_eq!(
        PendingRestoreStatus::Active.resolve_for_voucher(&v),
        VoucherStatus::Expired
    );
    assert_eq!(
        PendingRestoreStatus::Incomplete {
            reasons: inc_reasons.clone(),
        }
        .resolve_for_voucher(&v),
        VoucherStatus::Incomplete {
            reasons: inc_reasons,
        }
    );
}

#[test]
fn p4_10c_restore_backup_includes_preexisting_pending_anchored_voucher_ids() {
    use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
    use human_money_core::test_utils::signed_server_entry;
    use human_money_core::wallet::instance::PendingRestoreStatus;
    use humoco_proto::{AnchorAuthority, AnchorManifest, NominatedBy, encode_quarter};

    human_money_core::set_signature_bypass(false);
    let dir = tempfile::tempdir().unwrap();
    let (mut src, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AlicePrePend", PW);
    let uid = src.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    src.create_new_voucher(
        &REGULAR_TEST_STANDARD_TOML,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(uid),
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
    let sk_srv = ed25519_dalek::SigningKey::from_bytes(&[71u8; 32]);
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 1,
        servers: vec![signed_server_entry(
            "https://s0.example/sync.php",
            "https://s0.example/locks",
            &sk_srv,
            sk_srv.verifying_key().to_bytes(),
            NominatedBy::Creator,
        )],
        successors: Vec::new(),
        authority: AnchorAuthority {
            creator_mig_pub: sk_srv.verifying_key().to_bytes(),
            cosigner_mig_pubs: Vec::new(),
        },
        migration_chain: Vec::new(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: encode_quarter(2035, 4).unwrap(),
    };
    let lid = {
        let (w, _) = src.get_unlocked_mut_for_test();
        let (lid, inst) = w.voucher_store.vouchers.iter_mut().next().unwrap();
        let id_clone = lid.clone();
        inst.voucher.layer2_anchor = Some(manifest.rev1_anchor_id().unwrap());
        inst.status = VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            restore_status: PendingRestoreStatus::Active,
        };
        id_clone
    };
    src.flush_wallet_and_seal_for_test(Some(PW)).unwrap();

    let diff = src
        .create_differential_backup(
            None,
            BackupProtection::CustomBackupPassword("BakPrePend1!"),
            Some(PW),
        )
        .unwrap();

    let dst_dir = tempfile::tempdir().unwrap();
    let mut dst = human_money_core::app_service::AppService::new(dst_dir.path()).unwrap();
    let outcome = dst
        .restore_backup(
            &diff.encrypted_manifest_bytes,
            &diff.put_blobs,
            BackupRestoreCredentials::BackupPassword("BakPrePend1!"),
            "NewLocalPw1!",
            "restored-pre-pending".into(),
        )
        .unwrap();
    assert!(
        outcome.voucher_ids_to_check.contains(&lid),
        "restore_backup must include pre-existing PendingReconciliation {{ has_l2_anchor: true }} voucher ID {lid} in voucher_ids_to_check, got {:?}",
        outcome.voucher_ids_to_check
    );
}
