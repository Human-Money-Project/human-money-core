//! Etappe B Wave 2b Core-Stabilisierung Invariant Tests.
//!
//! 1 focused test per security & domain invariant (#4, #5, #6, #7, #13, #16, #17, #18).

use std::collections::{BTreeMap, HashMap};
use std::sync::{Mutex, MutexGuard};

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::VoucherStatus;
use human_money_core::app_service::AppService;
use human_money_core::error::{AppError, Error, ValidationError};
use human_money_core::humoco_proto::{
    AnchorManifest, GenesisTicket, LockReceipt, LockReceiptKind, ServerEntry, derive_bucket,
    derive_slot, encode_quarter, format_lock_delegate_message,
};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::layer2_api::{ObservedSlotState, VoucherReconciliationResult};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::ProfileCreationOrigin;
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::services::l2_gateway::sign_root_mig_auth;
use human_money_core::services::utils::{current_unix_timestamp_ms, set_mock_time};
use human_money_core::services::voucher_validation::validate_voucher_structure;
use human_money_core::storage::file_storage::inject_write_fault_once;
use human_money_core::storage::{
    AuthMethod, FileStorage, SecondaryScope, StorageError, StorageTier,
};
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, create_custom_standard,
    create_guarantor_signature_with_time, create_voucher_for_manipulation, derive_holder_key,
    setup_in_memory_wallet, setup_service_with_profile,
};
use human_money_core::wallet::coin_selection::{
    StandardSelectionRules, prepare_transfer_with_rules,
};
use human_money_core::wallet::instance::PendingRestoreStatus;
use human_money_core::wallet::{MultiTransferRequest, SourceTransfer, Wallet};
use rust_decimal_macros::dec;
use tempfile::TempDir;

static MOCK_TIME_MUTEX: Mutex<()> = Mutex::new(());

struct MockTimeGuard {
    _guard: MutexGuard<'static, ()>,
}

impl MockTimeGuard {
    fn set(ts: chrono::DateTime<Utc>) -> Self {
        let guard = MOCK_TIME_MUTEX
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        set_mock_time(Some(ts.to_rfc3339()));
        Self { _guard: guard }
    }
}

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn freetaler_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn make_signed_server(sk: &SigningKey, idx: usize) -> ServerEntry {
    let lp = sk.verifying_key().to_bytes();
    let write_url = format!("https://w2b-{idx}.example/sync.php");
    let read_url = format!("https://w2b-{idx}.example/locks");
    let issued_at = 1_760_000_000u64;
    let msg = format_lock_delegate_message(&lp, &lp, &write_url, &read_url, issued_at);
    let sig = sk.sign(msg.as_bytes()).to_bytes();
    ServerEntry {
        write_url,
        read_url,
        admin_pub: lp,
        lock_pub: lp,
        locator_issued_at: issued_at,
        locator_sig: sig,
    }
}

type AnchoredAppFixture = (
    AppService,
    String,
    [SigningKey; 3],
    SigningKey,
    AnchorManifest,
    [u8; 32],
    HashMap<String, String>,
);

fn setup_anchored_app(root: &std::path::Path, seed: u8) -> AnchoredAppFixture {
    let stds = freetaler_map();
    let (mut app, profile_info) = setup_service_with_profile(root, &ACTORS.alice, "AliceW2b", "pw");
    let keys = [
        SigningKey::from_bytes(&[seed; 32]),
        SigningKey::from_bytes(&[seed + 1; 32]),
        SigningKey::from_bytes(&[seed + 2; 32]),
    ];
    let cmig = SigningKey::from_bytes(&[seed + 30; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = AnchorManifest {
        threshold: 2,
        servers: vec![
            make_signed_server(&keys[0], 0),
            make_signed_server(&keys[1], 1),
            make_signed_server(&keys[2], 2),
        ],
        creator_root_pub: cmig.verifying_key().to_bytes(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.anchor_id().unwrap();
    let tickets: Vec<GenesisTicket> = keys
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
    app.register_l2_anchor_template(manifest.clone(), tickets, Some("pw"))
        .unwrap();
    (
        app,
        profile_info.folder_name,
        keys,
        cmig,
        manifest,
        anchor_id,
        stds,
    )
}

#[test]
fn b_04_clock_jump_seal_preserves_timestamp_and_blocks_intent_cleanup() {
    let base_t = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let clock_guard = MockTimeGuard::set(base_t);

    let dir = TempDir::new().unwrap();
    let (mut app, folder, _keys, cmig, _manifest, anchor_id, stds) =
        setup_anchored_app(dir.path(), 10);
    let alice_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let toml_str = stds.values().next().unwrap().clone();
    let v0 = app
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_did.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    let init = &v0.transactions[0];
    let root_slot = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
    );
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    let rms = sign_root_mig_auth(&cmig, &anchor_id, &root_slot, &gen_pub);
    app.register_l2_root_mig_sig(&init.t_id, rms, Some("pw"))
        .unwrap();
    let lid = Wallet::calculate_local_instance_id(&v0, &alice_did).unwrap();

    // Stage an L2 send intent and another voucher to trigger a mid-session routine commit later.
    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            ACTORS.bob.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid.clone(),
                amount_to_send: "20.00".into(),
            }],
        ),
        &stds,
        None,
        Some("pw"),
        0,
    )
    .unwrap();

    let storage = FileStorage::new(dir.path().join(&folder));
    let seal_before = storage
        .load_seal(&AuthMethod::Password("pw"))
        .unwrap()
        .unwrap();
    let before_ts = chrono::DateTime::parse_from_rfc3339(&seal_before.seal.payload.timestamp)
        .unwrap()
        .with_timezone(&Utc);

    // Jump system clock +10 years mid-session and trigger a routine commit (create another voucher).
    let jumped_t = base_t + Duration::days(3650);
    set_mock_time(Some(jumped_t.to_rfc3339()));
    assert!(
        app.is_clock_drift_detected(),
        "#4: mid-session +10y forward jump must trigger is_clock_drift_detected()"
    );
    app.create_new_voucher(
        &toml_str,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_did),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            non_redeemable_test_voucher: true,
            ..Default::default()
        },
        Some("pw"),
    )
    .unwrap();

    let seal_after = storage
        .load_seal(&AuthMethod::Password("pw"))
        .unwrap()
        .unwrap();
    let after_ts = chrono::DateTime::parse_from_rfc3339(&seal_after.seal.payload.timestamp)
        .unwrap()
        .with_timezone(&Utc);
    assert!(
        after_ts <= before_ts + Duration::days(1),
        "#4: routine commit under +10y clock jump MUST NOT stamp disk seal with jumped date ({after_ts} vs {before_ts})"
    );
    assert!(
        app.is_clock_drift_detected(),
        "#4: clock_drift_detected must stay true after routine commit under drift"
    );

    // Intent expiration & cleanup MUST fail closed under clock drift even if jumped `now_ms` is passed.
    let jumped_ms = u64::try_from(jumped_t.timestamp_millis()).unwrap();
    let exp_res = app
        .expire_intent_if_overdue(&lid, jumped_ms, Some("pw"))
        .unwrap();
    assert!(
        exp_res.is_none(),
        "#4: expire_intent_if_overdue must refuse to expire intent under clock drift, got {exp_res:?}"
    );
    let cleaned = app
        .cleanup_terminal_intents(0, jumped_ms, Some("pw"))
        .unwrap();
    assert_eq!(
        cleaned, 0,
        "#4: cleanup_terminal_intents must clean 0 under clock drift"
    );
    drop(clock_guard);
}

#[test]
fn b_05_recovery_blocks_unlock_of_unfinalized_own_split_change_until_parent_hop_verified() {
    let dir = TempDir::new().unwrap();
    let (mut app, _folder, _keys, cmig, _manifest, anchor_id, stds) =
        setup_anchored_app(dir.path(), 20);
    let alice_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let toml_str = stds.values().next().unwrap().clone();

    let v0 = app
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_did.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    let init = &v0.transactions[0];
    let root_slot = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
    );
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    let rms = sign_root_mig_auth(&cmig, &anchor_id, &root_slot, &gen_pub);
    app.register_l2_root_mig_sig(&init.t_id, rms, Some("pw"))
        .unwrap();
    let parent_lid = Wallet::calculate_local_instance_id(&v0, &alice_did).unwrap();

    // Alice splits 100.00 -> 40.00 (Bob) + 60.00 (own change), WITHOUT finalizing the split hop!
    let create_res = app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.bob.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: parent_lid.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &stds,
            None,
            Some("pw"),
            0,
        )
        .unwrap();
    let change_lid = app
        .pending_l2_send_intent(&parent_lid)
        .unwrap()
        .created_change_local_id
        .unwrap();

    // Positive control: Bob receives his 40.00 voucher in PendingReconciliation; ConfirmedEmpty unlocks it.
    let mut bob_w = setup_in_memory_wallet(&ACTORS.bob.identity);
    let bob_recv = bob_w
        .process_encrypted_transaction_bundle(
            &ACTORS.bob.identity,
            &create_res.bundle_bytes,
            None,
            &HashMap::from([(
                REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
                REGULAR_TEST_STANDARD.0.clone(),
            )]),
        )
        .unwrap();
    let bob_lid = bob_recv.involved_vouchers[0].clone();
    bob_w.update_voucher_status(
        &bob_lid,
        VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            restore_status: PendingRestoreStatus::Active,
        },
    );
    let bob_pos = bob_w
        .reconcile_voucher_state(
            &ACTORS.bob.identity,
            &bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            None,
            0,
        )
        .unwrap();
    assert_eq!(bob_pos, VoucherReconciliationResult::UnspentSafe);

    // Simulate backup-restore recovery on Alice's wallet (clears pending intents & sets PendingReconciliation).
    let mut alice_w = app.get_wallet_for_test().unwrap().clone();
    alice_w.profile.l2_send_intents.clear();
    alice_w.update_voucher_status(
        &change_lid,
        VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            restore_status: PendingRestoreStatus::Active,
        },
    );

    // Outgoing slot k+1 after the unfinalized 60.00 split change is empty (404), while hop k itself
    // (Alice's split tx) was NEVER finalized on L2! Must stay PendingReconciliation (Inconclusive).
    let change_res = alice_w
        .reconcile_voucher_state(
            &ACTORS.alice.identity,
            &change_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            None,
            0,
        )
        .unwrap();
    assert!(
        matches!(change_res, VoucherReconciliationResult::Inconclusive { .. }),
        "#5: unfinalized own split-change must NOT unlock to UnspentSafe from empty slot k+1 alone, got {change_res:?}"
    );
    assert!(
        matches!(
            alice_w.voucher_store.vouchers[&change_lid].status,
            VoucherStatus::PendingReconciliation { .. }
        ),
        "#5: split change status must remain PendingReconciliation until parent split hop is verified"
    );
}

#[test]
fn b_06a_intent_confirms_at_threshold_quorum_despite_dead_minority_server() {
    let dir = TempDir::new().unwrap();
    let (mut app, _folder, keys, cmig, manifest, anchor_id, stds) =
        setup_anchored_app(dir.path(), 30);
    let alice_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let toml_str = stds.values().next().unwrap().clone();

    let v0 = app
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_did.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    let init = &v0.transactions[0];
    let root_slot = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
    );
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    app.register_l2_root_mig_sig(
        &init.t_id,
        sign_root_mig_auth(&cmig, &anchor_id, &root_slot, &gen_pub),
        Some("pw"),
    )
    .unwrap();
    let lid = Wallet::calculate_local_instance_id(&v0, &alice_did).unwrap();

    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            ACTORS.bob.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid.clone(),
                amount_to_send: "20.00".into(),
            }],
        ),
        &stds,
        None,
        Some("pw"),
        0,
    )
    .unwrap();
    let intent = app.pending_l2_send_intent(&lid).unwrap();
    let nonce = [0x61; 32];
    let mut receipts = Vec::new();
    for entry in &intent.entries {
        let eh = entry.entry_hash().unwrap();
        for sk in &keys[1..] {
            let lp = sk.verifying_key().to_bytes();
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub: lp,
                bucket: derive_bucket(&anchor_id, &lp),
                slot: entry.slot,
                child_lock: entry.child_lock,
                entry_hash: eh,
                retain_until_quarter: manifest.retain_until_quarter,
                write_seq: 1,
                bucket_head: [0x22; 32],
                recipient_nonce: nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            receipts.push(r);
        }
    }

    let (term, _) = app
        .record_intent_server_receipts(
            &lid,
            &nonce,
            &receipts,
            &[],
            current_unix_timestamp_ms(),
            Some("pw"),
        )
        .unwrap();
    assert!(
        matches!(term, Some(IntentTerminalResolution::Confirmed { .. })),
        "#6: 2-of-3 quorum must resolve intent Confirmed even with server[0] permanently dead, got {term:?}"
    );
}

#[test]
fn b_06b_abandon_dead_quorum_unblocks_change() {
    let dir = TempDir::new().unwrap();
    let (mut app, folder, _keys, cmig, _manifest, anchor_id, stds) =
        setup_anchored_app(dir.path(), 31);
    let alice_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let toml_str = stds.values().next().unwrap().clone();

    let v0 = app
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_did.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    let init = &v0.transactions[0];
    let root_slot = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
    );
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    app.register_l2_root_mig_sig(
        &init.t_id,
        sign_root_mig_auth(&cmig, &anchor_id, &root_slot, &gen_pub),
        Some("pw"),
    )
    .unwrap();
    let lid = Wallet::calculate_local_instance_id(&v0, &alice_did).unwrap();

    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            ACTORS.bob.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid.clone(),
                amount_to_send: "20.00".into(),
            }],
        ),
        &stds,
        None,
        Some("pw"),
        0,
    )
    .unwrap();
    let intent = app.pending_l2_send_intent(&lid).unwrap();
    let change_lid = intent
        .created_change_local_id
        .clone()
        .expect("split transfer must track change local_instance_id");

    // Baseline: before abandoning dead quorum, spending change_lid MUST be blocked.
    let blocked_err = app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.bob.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: change_lid.clone(),
                    amount_to_send: "10.00".into(),
                }],
            ),
            &stds,
            None,
            Some("pw"),
            0,
        )
        .expect_err("positive baseline: split change must be blocked before quorum or abandon");
    assert!(
        matches!(
            blocked_err,
            Error::Validation(ValidationError::SecurityViolation(_))
        ),
        "expected SecurityViolation before abandon, got {blocked_err:?}"
    );

    // ReceiveOnly unlock must NOT allow abandoning L2 send intent.
    app.enable_secondary_auth("pw", "sec-recv", SecondaryScope::ReceiveOnly)
        .unwrap();
    app.logout();
    app.login_with_secondary(&folder, "sec-recv", false, "test-id".to_string())
        .unwrap();
    let ro_err = app
        .abandon_dead_quorum_l2_intent(&lid, 999_000, Some("sec-recv"))
        .expect_err("ReceiveOnly mode must forbid abandon_dead_quorum_l2_intent");
    assert!(matches!(
        ro_err,
        Error::App(AppError::InsufficientAccessMode { .. })
    ));
    app.logout();
    app.login(&folder, "pw", false, "test-id".to_string())
        .unwrap();

    // Abandoning the unreachable dead-quorum intent marks it AbandonedByUser and unblocks change.
    let now_ms = current_unix_timestamp_ms();
    let res = app
        .abandon_dead_quorum_l2_intent(&lid, now_ms, Some("pw"))
        .expect("#6b: abandon_dead_quorum_l2_intent must resolve dead-quorum intent");
    assert_eq!(
        res,
        IntentTerminalResolution::AbandonedByUser {
            resolved_at_ms: now_ms
        }
    );
    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            ACTORS.bob.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: change_lid,
                amount_to_send: "10.00".into(),
            }],
        ),
        &stds,
        None,
        Some("pw"),
        0,
    )
    .expect("#6b: abandoned dead-quorum intent must unblock split-change transfer");

    // Negative control: Conflicted intents MUST refuse abandon_dead_quorum_l2_intent.
}

#[test]
fn b_06c_abandon_dead_quorum_refuses_conflicted_intent() {
    let dir = TempDir::new().unwrap();
    let (mut app2, _f2, keys, cmig, manifest, anchor_id, stds) = setup_anchored_app(dir.path(), 32);
    let toml_str = stds.values().next().unwrap().clone();
    let now_ms = current_unix_timestamp_ms();
    let alice2 = app2.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v_conf = app2
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice2.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    let i0 = &v_conf.transactions[0];
    let rs0 = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&i0.t_id, "id").unwrap(),
    );
    let gp0 = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        i0.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    app2.register_l2_root_mig_sig(
        &i0.t_id,
        sign_root_mig_auth(&cmig, &anchor_id, &rs0, &gp0),
        Some("pw"),
    )
    .unwrap();
    let lid2 = Wallet::calculate_local_instance_id(&v_conf, &alice2).unwrap();
    app2.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            ACTORS.bob.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid2.clone(),
                amount_to_send: "20.00".into(),
            }],
        ),
        &stds,
        None,
        Some("pw"),
        0,
    )
    .unwrap();
    let intent2 = app2.pending_l2_send_intent(&lid2).unwrap();
    let e2 = intent2.entries.last().unwrap();
    let hk_conf = derive_holder_key(&v_conf, &ACTORS.alice.identity.signing_key);
    let (v_comp, _) = Voucher::create_transaction(
        &v_conf,
        &REGULAR_TEST_STANDARD.0,
        &ACTORS.alice.user_id,
        &ACTORS.alice.identity.signing_key,
        &hk_conf,
        &ACTORS.charlie.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let mut causal_comp = BTreeMap::new();
    let out_proof =
        human_money_core::services::l2_causality::create_output_proof(&v_comp, &hk_conf).unwrap();
    causal_comp.insert(v_comp.transactions[1].t_id.clone(), out_proof);
    let comp_entry = human_money_core::services::l2_gateway::build_hop_lock_entry(
        &v_comp,
        1,
        &causal_comp,
        None,
        0,
    )
    .unwrap();
    let nonce2 = [0x62; 32];
    let mut r_conf = LockReceipt {
        kind: LockReceiptKind::ConflictSeen,
        lock_pub: keys[0].verifying_key().to_bytes(),
        bucket: derive_bucket(&anchor_id, &keys[0].verifying_key().to_bytes()),
        slot: e2.slot,
        child_lock: comp_entry.child_lock,
        entry_hash: comp_entry.entry_hash().unwrap(),
        retain_until_quarter: manifest.retain_until_quarter,
        write_seq: 1,
        bucket_head: [0x22; 32],
        recipient_nonce: nonce2,
        sig: [0; 64],
    };
    r_conf.sig = keys[0].sign(&r_conf.digest()).to_bytes();
    let (term_conf, _) = app2
        .record_intent_server_receipts(
            &lid2,
            &nonce2,
            &[r_conf],
            std::slice::from_ref(&comp_entry),
            now_ms,
            Some("pw"),
        )
        .unwrap();
    assert!(
        matches!(term_conf, Some(IntentTerminalResolution::Conflicted { .. })),
        "test setup must resolve intent as Conflicted, got {term_conf:?}"
    );
    let conf_err = app2
        .abandon_dead_quorum_l2_intent(&lid2, now_ms, Some("pw"))
        .expect_err("#6b: conflicted intent MUST refuse abandon_dead_quorum_l2_intent");
    assert!(matches!(
        conf_err,
        Error::Validation(ValidationError::SecurityViolation(_))
    ));
}

#[test]
fn b_07_handover_and_password_recovery_reject_superseded_same_identity_sibling() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w2b-07";
    let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

    let mut svc = AppService::new(dir.path()).unwrap();
    svc.create_profile(
        "AliceOld",
        mnemonic,
        None,
        pw,
        human_money_core::MnemonicLanguage::English,
        "dev-1".to_string(),
        false,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let old_folder = svc
        .list_profiles()
        .unwrap()
        .into_iter()
        .next()
        .unwrap()
        .folder_name;
    let old_dir = dir.path().join(&old_folder);
    let saved_seal = std::fs::read(old_dir.join("seal.enc")).unwrap();
    let saved_integrity = std::fs::read(old_dir.join("storage_integrity.json")).unwrap();

    // Backup & restore on the same storage root, then restore the pre-lock seal/integrity on `old_dir`
    // to simulate the crash window after `profiles.json` commit before locking the superseded sibling.
    let backup = svc
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    svc.logout();

    let restored = svc
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: mnemonic,
                passphrase: None,
                language: human_money_core::MnemonicLanguage::English,
            },
            pw,
            "dev-2".to_string(),
        )
        .unwrap();
    assert_ne!(restored.folder_name, old_folder);
    svc.logout();

    std::fs::write(old_dir.join("seal.enc"), &saved_seal).unwrap();
    std::fs::write(old_dir.join("storage_integrity.json"), &saved_integrity).unwrap();

    // Login already fails closed on `old_folder`, so handover & recovery MUST ALSO fail closed!
    let mut checker = AppService::new(dir.path()).unwrap();
    let login_err = checker
        .login(&old_folder, pw, false, "dev-1".to_string())
        .expect_err("baseline: login must reject superseded same-identity sibling");
    assert!(
        matches!(login_err, Error::WalletSupersededByHandover { .. }),
        "expected WalletSupersededByHandover from login, got {login_err:?}"
    );
    let handover_err = checker
        .handover_to_this_device(&old_folder, pw, "dev-1".to_string())
        .expect_err("#7: handover_to_this_device must reject superseded same-identity sibling");
    assert!(
        matches!(handover_err, Error::WalletSupersededByHandover { .. }),
        "expected WalletSupersededByHandover from handover, got {handover_err:?}"
    );

    let recover_err = checker
        .recover_wallet_and_set_new_password(
            &old_folder,
            mnemonic,
            None,
            "new-pw-123",
            human_money_core::MnemonicLanguage::English,
            "dev-1".to_string(),
            None,
        )
        .expect_err(
            "#7: recover_wallet_and_set_new_password must reject superseded same-identity sibling",
        );
    assert!(
        matches!(recover_err, Error::WalletSupersededByHandover { .. }),
        "expected WalletSupersededByHandover from password recovery, got {recover_err:?}"
    );
}

#[test]
fn b_13_deferred_non_sealed_writes_on_rollback_and_reserved_blob_names() {
    let dir = TempDir::new().unwrap();
    let (mut app, folder, _keys, _cmig, _manifest, _anchor_id, stds) =
        setup_anchored_app(dir.path(), 40);
    let profile_path = dir.path().join(&folder);
    let witness_path = profile_path.join("device/witness_proofs.enc");
    let gossip_path = profile_path.join("cache/offline_gossip_cache.enc");

    // Capture initial on-disk bytes for witness_proofs & gossip_cache.
    let initial_witness_bytes = std::fs::read(&witness_path).ok();
    let initial_gossip_bytes = std::fs::read(&gossip_path).ok();

    let alice_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let [fp1, _] = human_money_core::test_utils::make_conflicting_fingerprint_pair(
        &ACTORS.bob.identity.signing_key,
        777,
        1,
        2,
    );
    // Receive a bundle carrying a valid foreign gossip trace so `temp_wallet.gossip_cache` mutates,
    // while `seal.enc` write fault rolls back the transaction before commit!
    let carrier = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.bob.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "25.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        &REGULAR_TEST_STANDARD.0,
        &REGULAR_TEST_STANDARD.1,
        &ACTORS.bob.identity.signing_key,
    );
    let hk_b = derive_holder_key(&carrier, &ACTORS.bob.identity.signing_key);
    let (v_to_alice, _) = Voucher::create_transaction(
        &carrier,
        &REGULAR_TEST_STANDARD.0,
        &ACTORS.bob.user_id,
        &ACTORS.bob.identity.signing_key,
        &hk_b,
        &alice_did,
        "25.00",
        Some(false),
    )
    .unwrap();
    let (bundle_bytes, _) =
        human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks(
            &ACTORS.bob.identity,
            vec![v_to_alice],
            &alice_did,
            None,
            vec![fp1],
            vec![],
            None,
            BTreeMap::new(),
            BTreeMap::new(),
            vec![],
            BTreeMap::new(),
            vec![],
            None,
            None,
        )
        .unwrap();
    inject_write_fault_once("seal.enc");
    let _tx_err = app
        .receive_bundle(&bundle_bytes, &stds, None, Some("pw"), false)
        .expect_err("injected seal write fault must trigger rollback");
    assert_eq!(
        std::fs::read(&witness_path).ok(),
        initial_witness_bytes,
        "#13: rolled-back transaction must NOT write witness_proofs.enc to disk before commit"
    );
    assert_eq!(
        std::fs::read(&gossip_path).ok(),
        initial_gossip_bytes,
        "#13: rolled-back transaction must NOT write gossip_cache.enc to disk before commit"
    );

    // Reserved internal blob names MUST be rejected by FileStorage::save_blob / delete_blob.
    let mut raw_storage = FileStorage::new(&profile_path);
    let auth = AuthMethod::Password("pw");
    for (tier, reserved) in [
        (StorageTier::DeviceState, "witness_proofs"),
        (StorageTier::DeviceState, "WITNESS_PROOFS"),
        (StorageTier::Cache, "offline_gossip_cache"),
        (StorageTier::Cache, "OFFLINE_GOSSIP_CACHE"),
    ] {
        let save_err = raw_storage
            .save_blob(tier, &auth, reserved, b"corrupt")
            .expect_err("reserved internal blob name must be rejected on save_blob");
        assert!(
            matches!(save_err, StorageError::InvalidFormat(_)),
            "expected StorageError::InvalidFormat, got {save_err:?}"
        );
        let del_err = raw_storage
            .delete_blob(tier, reserved)
            .expect_err("reserved internal blob name must be rejected on delete_blob");
        assert!(
            matches!(del_err, StorageError::InvalidFormat(_)),
            "expected StorageError::InvalidFormat, got {del_err:?}"
        );
    }
}

#[test]
fn b_16_receive_firewall_72h_auto_and_force_accept_over_72h_and_hard_expired() {
    let t0 = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let clock_guard = MockTimeGuard::set(t0);

    let dir = TempDir::new().unwrap();
    let pw = "pw-b16";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let (mut bob_48h, _) =
        setup_service_with_profile(&dir.path().join("b48"), &ACTORS.bob, "B48", pw);
    let (mut bob_73h, _) =
        setup_service_with_profile(&dir.path().join("b73"), &ACTORS.bob, "B73", pw);
    let (mut bob_exp, _) =
        setup_service_with_profile(&dir.path().join("bex"), &ACTORS.bob, "Bex", pw);

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P5Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let stds = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_toml.clone())]);

    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_id = bob_48h
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    // Voucher created at t0 with P2Y validity; Alice transfers right at the 1Y firewall boundary
    // minus 1 hour (`t0 + 365d - 1h`) -> still valid for sender (`1Y + 1h >= P1Y`).
    let v = alice
        .create_new_voucher(
            &std_toml,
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
            Some(pw),
        )
        .unwrap();
    let lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();

    // Send at `t0 + 365d - 1h` (so 365d+1h remain until valid_until = t0 + 730d).
    let t_send = t0 + Duration::days(365) - Duration::hours(1);
    set_mock_time(Some(t_send.to_rfc3339()));
    let bundle = alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id,
                vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "50.00".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();

    // 1. 48 hours delayed (<= 72h transit tolerance): auto-accepted with `force_accept = false`.
    set_mock_time(Some((t_send + Duration::hours(48)).to_rfc3339()));
    bob_48h
        .receive_bundle(&bundle.bundle_bytes, &stds, None, Some(pw), false)
        .expect("#16: 48h offline delay (<= 72h) MUST auto-accept without force_accept");

    // 2. 74 hours delayed (> 72h transit tolerance, still ~1y before valid_until):
    //    `force_accept = false` returns IssuanceMinimumValidityViolated, `force_accept = true` accepts!
    set_mock_time(Some((t_send + Duration::hours(74)).to_rfc3339()));
    let err_73h = bob_73h
        .receive_bundle(&bundle.bundle_bytes, &stds, None, Some(pw), false)
        .expect_err("#16: 73h delay beyond P1Y boundary must prompt unless force_accept=true");
    assert!(
        matches!(
            err_73h,
            Error::Validation(ValidationError::IssuanceMinimumValidityViolated { .. })
        ),
        "expected IssuanceMinimumValidityViolated, got {err_73h:?}"
    );
    bob_73h
        .receive_bundle(&bundle.bundle_bytes, &stds, None, Some(pw), true)
        .expect("#16: force_accept=true must allow user decision while still valid");

    // 3. Past `valid_until`: ALWAYS hard-rejected with VoucherExpired even if `force_accept = true`.
    let valid_until_dt = chrono::DateTime::parse_from_rfc3339(&v.valid_until)
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some((valid_until_dt + Duration::seconds(10)).to_rfc3339()));
    let err_exp = bob_exp
        .receive_bundle(&bundle.bundle_bytes, &stds, None, Some(pw), true)
        .expect_err("#16: expired voucher must remain hard-blocked even with force_accept=true");
    assert!(
        matches!(
            err_exp,
            Error::Validation(ValidationError::VoucherExpired { .. })
        ),
        "expected VoucherExpired, got {err_exp:?}"
    );
    drop(clock_guard);
}

#[test]
fn b_17_canonical_amount_grammar_rejects_underscores_plus_and_over28_digits() {
    let alice = &ACTORS.alice.identity;
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;

    // Positive control: canonical amounts validate cleanly.
    for ok_amt in ["100", "0.01", "12345.67"] {
        let mut v_ok = create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: ok_amt.into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        );
        v_ok.signatures.push(create_guarantor_signature_with_time(
            &v_ok,
            &ACTORS.male_guarantor.identity,
            "Martin",
            "guarantor",
            "1",
            &v_ok.creation_date,
        ));
        validate_voucher_structure(&v_ok, std_def)
            .expect("positive control: canonical amount must pass validate_voucher_structure");
    }

    for bad_amt in [
        "1_000",
        "+100",
        " 10",
        ".5",
        "5.",
        "100.12345678901234567890123456789",
    ] {
        let mut v = create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        );
        v.nominal_value.amount = bad_amt.to_string();
        let err_nom = validate_voucher_structure(&v, std_def).expect_err(&format!(
            "#17: non-canonical amount '{bad_amt}' MUST be rejected by validate_voucher_structure"
        ));
        assert!(
            matches!(err_nom, Error::AmountConversion(_)),
            "#17: expected AmountConversion for '{bad_amt}', got {err_nom:?}"
        );

        let v_clean = create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        );
        let hk = derive_holder_key(&v_clean, &alice.signing_key);
        let (mut v_tx, _) = Voucher::create_transaction(
            &v_clean,
            std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &ACTORS.bob.identity.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        v_tx.transactions[1].amount = bad_amt.to_string();
        let err_chain = validate_voucher_structure(&v_tx, std_def).expect_err(&format!(
            "#17: non-canonical tx amount '{bad_amt}' MUST fail L1 validation"
        ));
        assert!(
            matches!(err_chain, Error::AmountConversion(_)),
            "#17: expected AmountConversion for tx amount '{bad_amt}', got {err_chain:?}"
        );
    }
}

#[test]
fn b_18_consolidation_zone_oversized_filtered_and_l1_sig_time_le_valid_until() {
    // Part A: Consolidation zone (>= 128 hops) non-splittable oversized voucher must be filtered
    // before ranking so a smaller spendable voucher succeeds cleanly.
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let mut w = setup_in_memory_wallet(alice);

    let mut v_big_128 = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    let dummy_tx = Transaction {
        t_type: "transfer".into(),
        t_id: "dummy_hop".into(),
        prev_hash: "prev".into(),
        amount: "100.00".into(),
        t_time: v_big_128.creation_date.clone(),
        recipient_id: bob.user_id.clone(),
        ..Default::default()
    };
    while v_big_128.transactions.len()
        < human_money_core::models::voucher::CONSOLIDATION_ZONE_THRESHOLD
    {
        v_big_128.transactions.push(dummy_tx.clone());
    }
    w.add_voucher_instance("big_128".into(), v_big_128, VoucherStatus::Active);

    let v_fit = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    w.add_voucher_instance("fit_50".into(), v_fit, VoucherStatus::Active);

    let plan = prepare_transfer_with_rules(
        &w,
        alice,
        dec!(50.00),
        Some(&std_def.immutable.identity.uuid),
        Some(false),
        &bob.user_id,
        None,
        Some(&HashMap::from([(
            std_def.immutable.identity.uuid.clone(),
            StandardSelectionRules::from_standard(std_def).unwrap(),
        )])),
        None,
    )
    .expect("#18: consolidation-zone oversized voucher must be excluded so 50.00 voucher succeeds");
    assert_eq!(plan.selected.len(), 1);
    assert_eq!(plan.selected[0].local_instance_id, "fit_50");

    // Part B: L1 signature validation & signing request integrity enforce `signature_time <= valid_until`.
    let mut v_sig = create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    let post_exp_time = (chrono::DateTime::parse_from_rfc3339(&v_sig.valid_until).unwrap()
        + Duration::days(5))
    .to_rfc3339();
    v_sig.signatures.push(create_guarantor_signature_with_time(
        &v_sig,
        &ACTORS.guarantor1.identity,
        "Greta",
        "guarantor",
        "2",
        &post_exp_time,
    ));
    let err_struct = validate_voucher_structure(&v_sig, std_def)
        .expect_err("#18: signature_time > valid_until must fail validate_voucher_structure");
    assert!(
        matches!(
            err_struct,
            human_money_core::error::VoucherCoreError::Validation(
                ValidationError::InvalidTimeOrder { .. }
            )
        ),
        "expected InvalidTimeOrder from validate_voucher_structure, got {err_struct:?}"
    );
    let g2_w = setup_in_memory_wallet(&ACTORS.guarantor2.identity);
    let sig_req_data = human_money_core::test_utils::create_guarantor_signature_data(
        &ACTORS.guarantor2.identity,
        "1",
        &v_sig.voucher_id,
    );
    let err_req = g2_w
        .create_detached_signature_response(
            &ACTORS.guarantor2.identity,
            &v_sig,
            std_def,
            sig_req_data,
            None,
            human_money_core::models::secure_container::ContainerConfig::TargetDid(
                alice.user_id.clone(),
                human_money_core::PrivacyMode::TrialDecryption,
            ),
        )
        .expect_err("#18: signature_time > valid_until must fail signing-request verification");
    assert!(
        matches!(
            err_req,
            human_money_core::error::VoucherCoreError::Validation(
                ValidationError::InvalidTimeOrder { .. }
            )
        ),
        "expected InvalidTimeOrder from signing-request check, got {err_req:?}"
    );
}

#[test]
fn c_02_create_profile_preserves_existing_profile_despite_stale_creating_sentinel() {
    let _time_guard = MockTimeGuard::set("2026-06-01T12:00:00Z".parse().unwrap());

    let dir = TempDir::new().unwrap();
    let pw = "pw-c02";
    let (mut app, profile_info) =
        setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    app.logout();

    let profile_dir = dir.path().join(&profile_info.folder_name);
    assert!(profile_dir.exists());
    // Simulate a leftover `.creating` sentinel from an interrupted previous commit.
    std::fs::write(profile_dir.join(".creating"), b"creating").unwrap();

    let err = app
        .create_profile(
            "Alice Dup",
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            pw,
            human_money_core::MnemonicLanguage::English,
            "inst-c02".to_string(),
            true,
            ProfileCreationOrigin::Fresh,
        )
        .expect_err("#2: create_profile with duplicate identity must fail");
    assert!(
        matches!(err, Error::ProfileAlreadyExists(_)),
        "expected ProfileAlreadyExists, got {err:?}"
    );
    assert!(
        profile_dir.exists(),
        "#2 INVARIANT: failed create_profile MUST NOT delete an existing committed profile even if .creating lingered"
    );

    app.login(&profile_info.folder_name, pw, false, "test-id".to_string())
        .expect("existing profile must still log in cleanly");
    assert!(
        !profile_dir.join(".creating").exists(),
        "#2: regular login must remove any stale .creating sentinel"
    );
}

#[test]
fn c_12_restore_backup_rename_and_index_commit_atomic_against_concurrent_create() {
    let _time_guard = MockTimeGuard::set("2026-06-01T12:00:00Z".parse().unwrap());

    let dir = TempDir::new().unwrap();
    let pw = "pw-c12";
    let (mut alice_src, _) =
        setup_service_with_profile(&dir.path().join("src_a"), &ACTORS.alice, "Alice", pw);
    let backup = alice_src
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    alice_src.logout();

    let root = dir.path().join("target_root");
    std::fs::create_dir_all(&root).unwrap();
    let root_a = root.clone();
    let root_b = root.clone();
    let manifest = backup.encrypted_manifest_bytes.clone();
    let blobs = backup.put_blobs.clone();

    let t_restore = std::thread::spawn(move || {
        let mut svc = AppService::new(&root_a).unwrap();
        svc.restore_backup(
            &manifest,
            &blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: &ACTORS.alice.mnemonic,
                passphrase: ACTORS.alice.passphrase,
                language: human_money_core::MnemonicLanguage::English,
            },
            "pw-restored",
            "inst-r".to_string(),
        )
    });
    let t_create = std::thread::spawn(move || {
        let mut svc = AppService::new(&root_b).unwrap();
        svc.create_profile(
            "Bob",
            &ACTORS.bob.mnemonic,
            ACTORS.bob.passphrase,
            "pw-bob",
            human_money_core::MnemonicLanguage::English,
            "inst-b".to_string(),
            true,
            ProfileCreationOrigin::Fresh,
        )
    });

    let restore_outcome = t_restore.join().unwrap().unwrap();
    t_create.join().unwrap().unwrap();

    assert!(
        root.join(&restore_outcome.folder_name).exists(),
        "#12 INVARIANT: restored profile folder must survive concurrent create_profile orphan scan"
    );
    let viewer = AppService::new(&root).unwrap();
    let profiles = viewer.list_profiles().unwrap();
    assert_eq!(
        profiles.len(),
        2,
        "both restored Alice and created Bob must be indexed"
    );
    let mut checker = AppService::new(&root).unwrap();
    checker
        .login(
            &restore_outcome.folder_name,
            "pw-restored",
            false,
            "inst-r".to_string(),
        )
        .expect("restored profile must log in cleanly after concurrent create");
}

#[test]
fn c_04_login_under_3y_forward_jump_preserves_seal_ts_and_heals_vouchers_when_clock_fixed() {
    let _time_guard = MockTimeGuard::set("2026-06-01T12:00:00Z".parse().unwrap());

    let dir = TempDir::new().unwrap();
    let pw = "pw-c04";
    let (mut app, profile_info) =
        setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let alice_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // Positive control: mint an active P2Y voucher valid through 2028-06-30.
    app.create_new_voucher(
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
            non_redeemable_test_voucher: true,
            ..Default::default()
        },
        Some(pw),
    )
    .unwrap();
    // Attach guarantor so status starts Active before any clock jump.
    let mut active_v = app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .voucher
                .clone()
        })
        .unwrap();
    let gsig = create_guarantor_signature_with_time(
        &active_v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &active_v.creation_date,
    );
    active_v.signatures.push(gsig);
    let std_map = freetaler_map();
    let gsig_bytes = {
        let std_def_ft = human_money_core::VoucherStandardDefinition::from_toml(
            &std_map[&active_v.voucher_standard.uuid],
        )
        .unwrap()
        .0;
        let gw = setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
        let detached = human_money_core::models::signature::DetachedSignature::new(
            active_v.signatures.last().unwrap().clone(),
        );
        gw.create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &active_v,
            &std_def_ft,
            detached,
            None,
            human_money_core::models::secure_container::ContainerConfig::Cleartext,
        )
        .unwrap()
    };
    app.process_and_attach_signature(&gsig_bytes, &std_map, None, Some(pw))
        .unwrap();
    let initial_seal_ts = FileStorage::new(dir.path().join(&profile_info.folder_name))
        .load_seal(&AuthMethod::Password(pw))
        .unwrap()
        .unwrap()
        .seal
        .payload
        .timestamp;
    app.logout();

    // Jump system clock +3 years (2029, inside 5y forward threshold) on pure login.
    set_mock_time(Some("2029-06-01T12:00:00Z".to_string()));
    app.login(&profile_info.folder_name, pw, false, "test-id".to_string())
        .unwrap();
    let mid_status = app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .status
                .clone()
        })
        .unwrap();
    assert!(matches!(mid_status, VoucherStatus::Expired));
    app.logout();

    // Restore real clock back to 2026-06-02 and log in again.
    set_mock_time(Some("2026-06-02T12:00:00Z".to_string()));
    app.login(&profile_info.folder_name, pw, false, "test-id".to_string())
        .unwrap();
    assert!(
        !app.is_clock_drift_detected(),
        "#4 INVARIANT: login under +3y forward jump must preserve original seal timestamp so fixing the clock does not lock the wallet"
    );
    let after_seal_ts = FileStorage::new(dir.path().join(&profile_info.folder_name))
        .load_seal(&AuthMethod::Password(pw))
        .unwrap()
        .unwrap()
        .seal
        .payload
        .timestamp;
    assert_eq!(
        after_seal_ts, initial_seal_ts,
        "#4: seal timestamp must remain anchored at initial seal time after login-only persistence"
    );
    let healed_status = app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .status
                .clone()
        })
        .unwrap();
    assert!(
        matches!(healed_status, VoucherStatus::Active),
        "#4 INVARIANT: valid voucher mistakenly swept Expired during +3y jump must self-heal to Active once clock returns (got {healed_status:?})"
    );
}

#[test]
fn c_05_corrupt_witness_corrupt_sibling_restore_and_corrupt_store_delete_profile() {
    let _time_guard = MockTimeGuard::set("2026-06-01T12:00:00Z".parse().unwrap());

    let dir = TempDir::new().unwrap();
    let pw = "pw-c05";
    let (mut app, profile_a) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let backup = app
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    app.logout();

    // 1. Corrupt witness_proofs.enc on disk: wrong password MUST fail, right password logs in & resets.
    let witness_path = dir
        .path()
        .join(&profile_a.folder_name)
        .join("device/witness_proofs.enc");
    std::fs::create_dir_all(witness_path.parent().unwrap()).unwrap();
    std::fs::write(&witness_path, b"corrupted-witness-ciphertext").unwrap();
    let wrong_pw_err = app
        .login(
            &profile_a.folder_name,
            "wrong-password",
            false,
            "test-id".to_string(),
        )
        .expect_err("#5 security: wrong password must still fail closed");
    assert!(matches!(
        wrong_pw_err,
        Error::Storage(human_money_core::StorageError::AuthenticationFailed)
    ));
    app.login(&profile_a.folder_name, pw, false, "test-id".to_string())
        .expect(
            "#5: corrupt witness_proofs.enc must reset on valid login instead of locking wallet",
        );
    app.logout();

    // 2. Corrupt seal.enc + voucher_store.enc on existing sibling before backup restore.
    let sib_dir = dir.path().join(&profile_a.folder_name);
    std::fs::write(sib_dir.join("seal.enc"), b"corrupt-seal").unwrap();
    std::fs::write(sib_dir.join("voucher_store.enc"), b"corrupt-store").unwrap();

    // Restore must tolerate corrupt sibling and succeed.
    let restored = app
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: &ACTORS.alice.mnemonic,
                passphrase: ACTORS.alice.passphrase,
                language: human_money_core::MnemonicLanguage::English,
            },
            "pw-restored-c05",
            "inst-c05-r".to_string(),
        )
        .expect("#5 INVARIANT: corrupt sibling profile must not block backup restore");
    assert!(dir.path().join(&restored.folder_name).exists());
    app.logout();

    // 3. delete_profile on corrupt sibling (voucher_store.enc corrupt): wrong password rejected, right password deletes!
    let wrong_del = app
        .delete_profile(&profile_a.folder_name, "wrong-password")
        .expect_err("#5 security: delete_profile must fail closed on wrong password");
    assert!(matches!(
        wrong_del,
        Error::Storage(human_money_core::StorageError::AuthenticationFailed)
    ));
    app.delete_profile(&profile_a.folder_name, pw)
        .expect("#5 INVARIANT: delete_profile with valid password must succeed even with corrupt voucher_store.enc and seal.enc");
    assert!(!sib_dir.exists());
}

#[test]
fn c_04b_companion_only_moderate_forward_jump_threshold_1h() {
    let _time_guard = MockTimeGuard::set("2026-06-01T12:00:00Z".parse().unwrap());
    let dir = TempDir::new().unwrap();
    let pw = "pw-c04b";
    let (mut app, profile_info) =
        setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let read_seal_ts = || {
        FileStorage::new(dir.path().join(&profile_info.folder_name))
            .load_seal(&AuthMethod::Password(pw))
            .unwrap()
            .unwrap()
            .seal
            .payload
            .timestamp
    };
    let t0_ts = read_seal_ts();

    // +30m (<= 1h threshold): CompanionOnly commit advances seal timestamp cleanly.
    set_mock_time(Some("2026-06-01T12:30:00Z".to_string()));
    app.save_blob(
        human_money_core::StorageTier::Sealed,
        "c04b_blob",
        b"v1",
        Some(pw),
    )
    .unwrap();
    let t1_ts = read_seal_ts();
    assert_ne!(
        t1_ts, t0_ts,
        "positive control: CompanionOnly within <=1h must update seal timestamp"
    );

    // +2h (> 1h threshold): CompanionOnly preserves prior seal timestamp (`PreserveOnModerateForwardJump`).
    set_mock_time(Some("2026-06-01T14:30:00Z".to_string()));
    app.save_blob(
        human_money_core::StorageTier::Sealed,
        "c04b_blob",
        b"v2",
        Some(pw),
    )
    .unwrap();
    let t2_ts = read_seal_ts();
    assert_eq!(
        t2_ts, t1_ts,
        "PreserveOnModerateForwardJump: >1h forward jump must preserve seal timestamp on CompanionOnly"
    );
    assert!(
        !app.is_clock_drift_detected(),
        "clock drift must remain false when preserving seal under moderate jump"
    );

    // -10m backward relative to t1_ts: must also preserve seal timestamp (kills `now < prev_utc` -> `==`).
    set_mock_time(Some("2026-06-01T12:20:00Z".to_string()));
    app.save_blob(
        human_money_core::StorageTier::Sealed,
        "c04b_blob",
        b"v3",
        Some(pw),
    )
    .unwrap();
    assert_eq!(
        read_seal_ts(),
        t1_ts,
        "PreserveOnModerateForwardJump: backward clock move must preserve seal timestamp"
    );
}
