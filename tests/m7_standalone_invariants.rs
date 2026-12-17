//! Fail-First invariant tests for M7a–M7f standalone fixes in `human-money-core`.

use std::collections::HashMap;
use std::str::FromStr;

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::VoucherStatus;
use human_money_core::app_service::AppService;
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::humoco_proto::{
    AnchorManifest, ServerEntry, encode_quarter, format_lock_delegate_message,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::secure_container::{ContainerConfig, PrivacyMode};
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::services::utils::{add_iso8601_duration, set_mock_time};
use human_money_core::services::voucher_validation::validate_voucher_structure;
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, create_custom_standard,
    setup_service_with_profile,
};
use human_money_core::wallet::coin_selection::rank_vouchers_with_context;
use human_money_core::wallet::{L2TransferMode, MultiTransferRequest, SourceTransfer};
use rust_decimal::Decimal;

struct MockTimeGuard;

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn signed_server(sk: &SigningKey, url: &str) -> ServerEntry {
    let pub_bytes = sk.verifying_key().to_bytes();
    let write_url = format!("{url}/sync.php");
    let read_url = format!("{url}/d");
    let issued_at = 1_760_000_000u64;
    let msg =
        format_lock_delegate_message(&pub_bytes, &pub_bytes, &write_url, &read_url, issued_at);
    let sig = sk.sign(msg.as_bytes()).to_bytes();
    ServerEntry {
        write_url,
        read_url,
        admin_pub: pub_bytes,
        lock_pub: pub_bytes,
        locator_issued_at: issued_at,
        locator_sig: sig,
    }
}

fn standards_map_regular() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn send_single(
    sender: &mut AppService,
    recipient: &mut AppService,
    local_id: &str,
    amount: &str,
    privacy: bool,
    stds: &HashMap<String, String>,
    pw: &str,
) -> String {
    let recipient_id = recipient
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let mut req = MultiTransferRequest::new(
        recipient_id,
        vec![SourceTransfer {
            local_instance_id: local_id.to_string(),
            amount_to_send: amount.to_string(),
        }],
    );
    req.use_privacy_mode = Some(privacy);
    let voucher_id = sender
        .with_wallet(|w| {
            w.voucher_store.vouchers[local_id]
                .voucher
                .voucher_id
                .clone()
        })
        .unwrap();
    let b = sender
        .create_transfer_bundle(req, stds, None, Some(pw))
        .unwrap();
    recipient
        .receive_bundle(&b.bundle_bytes, stds, None, Some(pw), false)
        .unwrap();
    recipient
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| {
                    i.voucher.voucher_id == voucher_id && matches!(i.status, VoucherStatus::Active)
                })
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap()
}

fn mint_regular_voucher(
    creator: &mut AppService,
    creator_id: &str,
    amount: &str,
    pw: &str,
) -> String {
    let v = creator
        .create_new_voucher(
            REGULAR_TEST_STANDARD_TOML.as_str(),
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(creator_id.to_string()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: amount.into(),
                    ..Default::default()
                },
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    creator
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap()
}

/// M7a (part 1): Private-mode transfers (`privacy_guard`, `sender_id = None`) must still get
/// boomerang closure priority when `identity` is provided (including after Bob performs a private split).
#[test]
fn m7a_private_boomerang_routing_and_private_split_change() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-m7a";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
    let (mut carol, _) =
        setup_service_with_profile(&dir.path().join("carol"), &ACTORS.charlie, "Carol", pw);
    let (mut dave, _) =
        setup_service_with_profile(&dir.path().join("dave"), &ACTORS.david, "Dave", pw);

    let stds = standards_map_regular();
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let dave_id = dave.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let lid_da = mint_regular_voucher(&mut dave, &dave_id, "50.00", pw);
    let lid_alice = send_single(&mut dave, &mut alice, &lid_da, "50.00", false, &stds, pw);
    let lid_bob_from_alice =
        send_single(&mut alice, &mut bob, &lid_alice, "50.00", true, &stds, pw);

    // 1. With identity: Bob paying Alice MUST recognize the private voucher as boomerang (s_closure == 8_000).
    let ranked_priv = bob
        .with_wallet_and_identity(|w, id| {
            rank_vouchers_with_context(w, id, Decimal::from(50), None, None, &alice_id, None)
        })
        .unwrap();
    assert_eq!(
        ranked_priv
            .iter()
            .find(|r| r.local_instance_id == lid_bob_from_alice)
            .unwrap()
            .breakdown
            .s_closure,
        8_000,
        "M7a: private-mode transfer from Alice must receive boomerang closure score when identity is provided"
    );

    // 2. Bob sends a private partial split (10.00) to Carol, keeping 40.00 change.
    let lid_carol = send_single(
        &mut bob,
        &mut carol,
        &lid_bob_from_alice,
        "10.00",
        true,
        &stds,
        pw,
    );
    assert_eq!(
        carol
            .with_wallet_and_identity(|w, id| w.get_voucher_source_sender(&lid_carol, id))
            .unwrap()
            .unwrap()
            .as_deref(),
        Some(bob_id.as_str()),
        "M7a: Carol must resolve Bob as direct sender of the private partial split"
    );
    let lid_bob_change = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| matches!(i.status, VoucherStatus::Active))
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();
    let source_after_split = bob
        .with_wallet_and_identity(|w, id| w.get_voucher_source_sender(&lid_bob_change, id))
        .unwrap()
        .unwrap();
    assert_eq!(
        source_after_split.as_deref(),
        Some(alice_id.as_str()),
        "M7a: get_voucher_source_sender must skip own private split change and resolve Alice"
    );
}

/// M7a (part 2): Mixed chain guard — Dave (creator) -> Alice (public) -> Bob (public) -> Carol (full private).
/// Carol's private hop from Bob must resolve Bob (s_closure == 8_000) and MUST NOT walk past it
/// to falsely match Alice's older public hop (`s_closure == 0`).
#[test]
fn m7a_mixed_chain_resolves_direct_private_sender_not_earlier_public_hop() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-m7a-mixed";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
    let (mut carol, _) =
        setup_service_with_profile(&dir.path().join("carol"), &ACTORS.charlie, "Carol", pw);
    let (mut dave, _) =
        setup_service_with_profile(&dir.path().join("dave"), &ACTORS.david, "Dave", pw);

    let stds = standards_map_regular();
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let dave_id = dave.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let lid_dm = mint_regular_voucher(&mut dave, &dave_id, "20.00", pw);
    let lid_am = send_single(&mut dave, &mut alice, &lid_dm, "20.00", false, &stds, pw);
    let lid_bm = send_single(&mut alice, &mut bob, &lid_am, "20.00", false, &stds, pw);
    let lid_cm = send_single(&mut bob, &mut carol, &lid_bm, "20.00", true, &stds, pw);

    let ranked_mixed_alice = carol
        .with_wallet_and_identity(|w, id| {
            rank_vouchers_with_context(w, id, Decimal::from(20), None, None, &alice_id, None)
        })
        .unwrap();
    let mixed_entry = ranked_mixed_alice
        .iter()
        .find(|r| r.local_instance_id == lid_cm)
        .expect("Carol's full private voucher must be selectable with her identity");
    assert_eq!(
        mixed_entry.breakdown.s_closure, 0,
        "M7a: private hop from Bob must not match Alice's older public hop"
    );

    let ranked_mixed_bob = carol
        .with_wallet_and_identity(|w, id| {
            rank_vouchers_with_context(w, id, Decimal::from(20), None, None, &bob_id, None)
        })
        .unwrap();
    let bob_entry = ranked_mixed_bob
        .iter()
        .find(|r| r.local_instance_id == lid_cm)
        .unwrap();
    assert_eq!(
        bob_entry.breakdown.s_closure, 8_000,
        "M7a: private hop from Bob must give boomerang priority to Bob"
    );
}

/// M7b: `resolve_last_tx_spendable_amount` must fail closed (`"0"`) when `identity` is provided
/// and `rederive_secret_seed` fails; `get_total_balance_by_currency` must exclude blocked/non-spendable
/// active vouchers (e.g., pending L2 send intent).
#[test]
fn m7b_fail_closed_spendable_amount_and_balance_excludes_intent_blocked_vouchers() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-m7b";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);

    let std_toml = REGULAR_TEST_STANDARD_TOML.as_str();
    let alice_id = ACTORS.alice.user_id.clone();

    // 1. Alice creates a voucher (50.00). Positive baseline: Alice resolves "50.00".
    let alice_voucher = alice
        .create_new_voucher(
            std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let alice_amt = alice
        .with_wallet_and_identity(|w, id| w.resolve_last_tx_spendable_amount(id, &alice_voucher))
        .unwrap();
    assert_eq!(alice_amt.as_deref(), Some("50.00"));

    // Negative guard: Bob does NOT own Alice's voucher -> rederive_secret_seed fails -> MUST return "0".
    let bob_amt = bob
        .with_wallet_and_identity(|w, id| w.resolve_last_tx_spendable_amount(id, &alice_voucher))
        .unwrap();
    assert_eq!(
        bob_amt.as_deref(),
        Some("0"),
        "M7b: resolve_last_tx_spendable_amount must fail closed to '0' when key derivation fails for identity"
    );

    // 2. Balance parity with spendability: create an anchored 30.00 voucher alongside the 50.00 voucher.
    // Spend 10.00 from the 30.00 voucher with DurableIntent -> leaves 20.00 Active split-change blocked by intent.
    let aid = register_single_server_anchor(&mut alice, &mut bob, 71, "https://m7b.example", pw);
    let v_anchored = alice
        .create_new_voucher(
            std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "30.00".into(),
                    ..Default::default()
                },
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid_anchored = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v_anchored.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();

    // Baseline before intent: 50 + 30 = 80.
    let bal_before = alice
        .with_wallet_and_identity(|w, id| w.get_total_balance_by_currency(id))
        .unwrap();
    assert_eq!(
        Decimal::from_str(&bal_before[0].total_amount).unwrap(),
        Decimal::from(80)
    );

    // Partial split (10.00) with DurableIntent leaves 20.00 change blocked by pending L2 intent.
    let stds = standards_map_regular();
    let mut split_req = MultiTransferRequest::new(
        ACTORS.bob.user_id.clone(),
        vec![SourceTransfer {
            local_instance_id: lid_anchored.clone(),
            amount_to_send: "10.00".into(),
        }],
    );
    split_req.use_privacy_mode = Some(true);
    let _ = alice
        .create_transfer_bundle_with_l2_intents(split_req, &stds, None, Some(pw), 0)
        .unwrap();

    // B4: Offline-pending split change stays spendable in dead zones (50 + 20 = 70).
    let bal_after = alice
        .with_wallet_and_identity(|w, id| w.get_total_balance_by_currency(id))
        .unwrap();
    assert_eq!(
        Decimal::from_str(&bal_after[0].total_amount).unwrap(),
        Decimal::from(70),
        "B4: offline-pending split change must remain spendable in total balance"
    );

    // Once the parent L2 intent is marked Conflicted, the 20.00 split change MUST be excluded (50).
    {
        let (w, _) = alice.get_unlocked_mut_for_test();
        let intent = w.profile.l2_send_intents.get_mut(&lid_anchored).unwrap();
        intent.terminal_resolution = Some(
            human_money_core::models::l2_intent::IntentTerminalResolution::Conflicted {
                observed_child: "conflicting-tx".into(),
                resolved_at_ms: 1_700_000_000_000,
            },
        );
    }
    let bal_conflicted = alice
        .with_wallet_and_identity(|w, id| w.get_total_balance_by_currency(id))
        .unwrap();
    assert_eq!(
        Decimal::from_str(&bal_conflicted[0].total_amount).unwrap(),
        Decimal::from(50),
        "M7b: get_total_balance_by_currency must exclude Active split change when parent intent is Conflicted"
    );
}

fn register_single_server_anchor(
    creator: &mut AppService,
    other: &mut AppService,
    seed: u8,
    url: &str,
    pw: &str,
) -> [u8; 32] {
    let srv_sk = SigningKey::from_bytes(&[seed; 32]);
    let anchor_nonce = [seed; 32];
    let creator_mig_pub = creator
        .with_wallet_and_identity(|_, id| {
            human_money_core::services::l2_gateway::derive_anchor_root_signing_key(
                id,
                &anchor_nonce,
            )
            .unwrap()
            .verifying_key()
            .to_bytes()
        })
        .unwrap();
    let manifest = AnchorManifest {
        server: signed_server(&srv_sk, url),
        creator_root_pub: creator_mig_pub,
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: encode_quarter(2035, 4).unwrap(),
    };
    let aid = manifest.anchor_id().unwrap();
    let mut ticket = human_money_core::humoco_proto::GenesisTicket {
        anchor_id: aid,
        retain_until_quarter: manifest.retain_until_quarter,
        issued_at: 1_760_000_000,
        lock_pub: srv_sk.verifying_key().to_bytes(),
        sig: [0u8; 64],
        bound_root_slot: None,
    };
    ticket.sig = srv_sk.sign(&ticket.digest()).to_bytes();
    creator
        .register_l2_anchor_template_with_nonce(
            manifest.clone(),
            vec![ticket.clone()],
            Some(&anchor_nonce),
            Some(pw),
        )
        .unwrap();
    other
        .register_l2_anchor_template(manifest, vec![ticket], Some(pw))
        .unwrap();
    aid
}

/// M7c: `create_guarantor_claim_bundle` with `DurableIntent` must key the staged L2 intent by
/// the input `local_instance_id` (matching `create_transfer_bundle`), NOT the archived `claim_local_id`.
#[test]
fn m7c_guarantor_claim_stages_l2_intent_under_input_local_instance_id() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-m7c";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
    let (mut g1, _) = setup_service_with_profile(&dir.path().join("g1"), &ACTORS.charlie, "G1", pw);

    let (g_std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.additional_signatures_range = vec![1, 1];
        s.immutable.issuance.allowed_signature_roles = vec!["guarantor".into()];
    });
    let g_toml = toml::to_string(&g_std_def).unwrap();
    let stds = HashMap::from([(g_std_def.immutable.identity.uuid.clone(), g_toml.clone())]);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let g1_id = g1.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let aid = register_single_server_anchor(&mut alice, &mut bob, 72, "https://m7c.example", pw);

    let v = alice
        .create_new_voucher(
            &g_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "60.00".into(),
                    ..Default::default()
                },
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid_a = alice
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

    // Sign by 1 guarantor (G1) to activate voucher.
    let cur_v = alice
        .with_wallet(|w| w.voucher_store.vouchers[&lid_a].voucher.clone())
        .unwrap();
    let det = g1
        .create_detached_signature_response_bundle(
            &cur_v,
            "guarantor",
            &stds[&cur_v.voucher_standard.uuid],
            None,
            Some(PublicProfile {
                first_name: Some("Guarantor".into()),
                last_name: Some("One".into()),
                ..Default::default()
            }),
            ContainerConfig::TargetDid(alice_id, PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .unwrap();
    let active_lid = alice
        .process_and_attach_signature(&det, &stds, None, Some(pw))
        .unwrap();

    // Transfer to Bob.
    let mut t_req = MultiTransferRequest::new(
        bob_id,
        vec![SourceTransfer {
            local_instance_id: active_lid,
            amount_to_send: "60.00".into(),
        }],
    );
    t_req.use_privacy_mode = Some(true);
    let b_ab = alice
        .create_transfer_bundle(t_req, &stds, None, Some(pw))
        .unwrap();
    bob.receive_bundle(&b_ab.bundle_bytes, &stds, None, Some(pw), false)
        .unwrap();
    let bob_input_lid = bob
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();

    // Bob issues a full guarantor claim against G1 with DurableIntent.
    let (claim_res, intent_opt) = bob
        .create_guarantor_claim_bundle(
            &bob_input_lid,
            &g1_id,
            "60.00",
            &g_toml,
            Some(true),
            None,
            L2TransferMode::DurableIntent(0),
            None,
            Some(pw),
        )
        .unwrap();
    let intent = intent_opt.expect("anchored claim must stage an L2SendIntent");
    assert_eq!(
        intent.local_instance_id, bob_input_lid,
        "M7c: claim L2 intent must be keyed by the input local_instance_id (matching involved_sources_details & transfers)"
    );
    assert_eq!(
        claim_res.involved_sources_details[0].local_instance_id,
        intent.local_instance_id
    );
    bob.with_wallet(|w| {
        assert!(
            w.profile.l2_send_intents.contains_key(&bob_input_lid),
            "M7c: wallet.profile.l2_send_intents must contain the input local_instance_id key"
        );
    })
    .unwrap();
}

/// M7d: An unsigned `Incomplete` draft whose `valid_until` passes must remain `Incomplete`
/// across reload (`Wallet::load`), never emit a bogus `VoucherExpired` event, and stay deletable
/// via `delete_incomplete_voucher`.
#[test]
fn m7d_expired_incomplete_draft_stays_incomplete_and_deletable() {
    let _time_guard = MockTimeGuard;
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-m7d";
    let (mut alice, folder) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let (draft_std, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.additional_signatures_range = vec![1, 1];
        s.immutable.issuance.allowed_signature_roles = vec!["guarantor".into()];
        s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P5Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let draft_toml = toml::to_string(&draft_std).unwrap();

    let v = alice
        .create_new_voucher(
            &draft_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "60.00".into(),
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

    // Positive baseline: newly created draft missing required guarantor is Incomplete.
    alice
        .with_wallet(|w| {
            assert!(matches!(
                w.voucher_store.vouchers[&lid].status,
                VoucherStatus::Incomplete { .. }
            ));
        })
        .unwrap();
    alice.logout();

    // Advance time 3 years past `valid_until` (within 5Y clock-drift window so expiration sweep runs!)
    let future = Utc::now() + Duration::days(365 * 3);
    set_mock_time(Some(future.to_rfc3339()));

    let mut reloaded = AppService::new(&dir.path().join("alice")).unwrap();
    reloaded
        .login(&folder.folder_name, pw, false, "test-id".into())
        .unwrap();
    reloaded.unlock_session(pw, 60).unwrap();

    reloaded
        .with_wallet(|w| {
            let inst = &w.voucher_store.vouchers[&lid];
            assert!(
                matches!(inst.status, VoucherStatus::Incomplete { .. }),
                "M7d: expired draft must stay Incomplete, got {:?}",
                inst.status
            );
            assert!(
                matches!(
                    inst.effective_status(None),
                    VoucherStatus::Incomplete { .. }
                ),
                "M7d: effective_status of expired draft must stay Incomplete, got {:?}",
                inst.effective_status(None)
            );
            assert!(
                !w.pending_events.iter().any(|e| matches!(
                    e.event_type,
                    human_money_core::models::wallet_event::WalletEventType::VoucherExpired
                )),
                "M7d: expired unsigned draft must not emit VoucherExpired event"
            );
        })
        .unwrap();

    // Draft MUST still be deletable!
    reloaded
        .delete_incomplete_voucher(&lid, Some(pw))
        .expect("M7d: expired unsigned draft must remain deletable via delete_incomplete_voucher");
    reloaded
        .with_wallet(|w| assert!(!w.voucher_store.vouchers.contains_key(&lid)))
        .unwrap();
}

/// M7f (Core): Zero validity duration (`P0D` / `P0M`) must be rejected on voucher creation AND
/// `valid_until == creation_date` must fail `validate_voucher_structure`, while `add_iso8601_duration`
/// still supports `P0M` for standard firewall/range bounds.
#[test]
fn m7f_zero_validity_p0d_rejected_on_create_and_structure_validation() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-m7f";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);

    // Positive baseline: add_iso8601_duration(..., "P0M") remains valid for range/firewall calculations.
    let now = Utc::now();
    assert_eq!(add_iso8601_duration(now, "P0M").unwrap(), now);

    // Build standard with empty issuance_minimum_validity_duration + P0D lower range + no round-up.
    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.validity_duration_range = vec!["P0D".into(), "P1Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = String::new();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let (verified_std, _) = VoucherStandardDefinition::from_toml(&std_toml).unwrap();
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // 1. Voucher creation with "P0D" MUST fail with InvalidValidityDuration even when
    // issuance_minimum_validity_duration is empty.
    let err_p0d = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P0D".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .expect_err("M7f: creating voucher with P0D validity must be rejected");
    assert!(
        matches!(err_p0d, VoucherCoreError::InvalidValidityDuration(_)),
        "expected InvalidValidityDuration for P0D, got: {err_p0d:?}"
    );

    // 2. Structure validation MUST reject `valid_until == creation_date` with InvalidDateLogic
    // (matching signatures.rs) even when voucher_id matches the recomputed hash.
    let mut valid_v = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    assert!(validate_voucher_structure(&valid_v, &verified_std).is_ok());
    valid_v.valid_until = valid_v.creation_date.clone();
    let mut to_hash = valid_v.clone();
    to_hash.voucher_id = String::new();
    to_hash.transactions.clear();
    to_hash.signatures.clear();
    valid_v.voucher_id =
        human_money_core::crypto::get_hash(human_money_core::to_canonical_json(&to_hash).unwrap());
    let err_eq = validate_voucher_structure(&valid_v, &verified_std)
        .expect_err("M7f: valid_until == creation_date must fail validate_voucher_structure");
    assert!(
        matches!(
            err_eq,
            VoucherCoreError::Validation(ValidationError::InvalidDateLogic { .. })
        ),
        "expected InvalidDateLogic for valid_until == creation_date, got: {err_eq:?}"
    );
}
