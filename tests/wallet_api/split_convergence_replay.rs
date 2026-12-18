// tests/wallet_api/split_convergence_replay.rs
// cargo test --test integration_tests split_convergence_replay -- --test-threads 8
//!
//! Fail-First TDD suite for split-branch convergence and passive gossip
//! pre-arrival replay checks (`A1-1`). Uses real `AppService` + real crypto
//! (zero `SignatureBypassGuard`, RAII `TempDir`).

use human_money_core::app_service::AppService;
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::services::{bundle_processor, conflict_manager, l2_gateway};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use human_money_core::{Error, VoucherStatus};
use std::collections::HashMap;
use tempfile::TempDir;

const PW: &str = "split-conv-pw";

fn standards_toml() -> HashMap<String, String> {
    let mut m = HashMap::new();
    m.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    );
    m
}

fn setup_actor(dir: &std::path::Path, user: &test_utils::TestUser, name: &str) -> AppService {
    test_utils::setup_service_with_profile(dir, user, name, PW).0
}

fn did_of(svc: &AppService) -> String {
    svc.with_wallet(|w| w.get_user_id().to_string()).unwrap()
}

fn issue_50(svc: &mut AppService) -> String {
    let creator_did = did_of(svc);
    let v = svc
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(creator_did),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".to_string(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".to_string()),
                ..Default::default()
            },
            Some(PW),
        )
        .expect("create_new_voucher");
    let did = did_of(svc);
    human_money_core::wallet::Wallet::calculate_local_instance_id(&v, &did).unwrap()
}

fn send_transfer(
    svc: &mut AppService,
    standards: &HashMap<String, String>,
    source_lid: &str,
    amount: &str,
    recipient_did: &str,
    privacy: bool,
) -> (Vec<u8>, String) {
    let res = svc
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: recipient_did.to_string(),
                sources: vec![SourceTransfer {
                    local_instance_id: source_lid.to_string(),
                    amount_to_send: amount.to_string(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(privacy),
                wot_sync_json: None,
                contact_card_json: None,
                allow_known_offender_recipient: false,
            },
            standards,
            None,
            Some(PW),
        )
        .expect("create_transfer_bundle");
    let change_lid = svc
        .with_wallet_and_identity(|w, id| {
            w.list_vouchers(id, None, None, None)
                .into_iter()
                .find(|s| s.status == VoucherStatus::Active)
                .map(|s| s.local_instance_id)
                .unwrap_or_default()
        })
        .unwrap();
    (res.bundle_bytes, change_lid)
}

fn first_active_lid(svc: &AppService) -> String {
    svc.with_wallet_and_identity(|w, id| {
        w.list_vouchers(id, None, None, None)
            .into_iter()
            .find(|s| s.status == VoucherStatus::Active)
            .map(|s| s.local_instance_id)
            .expect("expected active voucher")
    })
    .unwrap()
}

fn active_balance(svc: &AppService) -> f64 {
    svc.with_wallet_and_identity(|w, id| {
        w.list_vouchers(id, None, None, None)
            .into_iter()
            .filter(|s| s.status == VoucherStatus::Active)
            .filter_map(|s| s.current_amount.parse::<f64>().ok())
            .sum()
    })
    .unwrap()
}

fn reseal_bundle(
    opener: &AppService,
    sealer: &AppService,
    recipient_did: &str,
    bundle_bytes: &[u8],
    note: &str,
) -> Vec<u8> {
    let opened = opener
        .with_wallet_and_identity(|_, id| {
            bundle_processor::open_and_verify_bundle(id, bundle_bytes)
        })
        .unwrap()
        .unwrap();
    sealer
        .with_wallet_and_identity(|_, id| {
            bundle_processor::create_and_encrypt_bundle(
                id,
                opened.vouchers,
                recipient_did,
                Some(note.to_string()),
                Vec::new(),
                Vec::new(),
                None,
            )
        })
        .unwrap()
        .unwrap()
        .0
}

#[test]
fn split_convergence_public_change_before_receiver_accepts_and_spends_both() {
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();
    let mut bob = setup_actor(&dir.path().join("bob"), &ACTORS.bob, "Bob");
    let mut alice = setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice");
    let mut charlie = setup_actor(&dir.path().join("charlie"), &ACTORS.charlie, "Charlie");
    let alice_did = did_of(&alice);
    let charlie_did = did_of(&charlie);

    let root_lid = issue_50(&mut bob);
    let (b1_bytes, bob_change_lid) =
        send_transfer(&mut bob, &standards, &root_lid, "25", &alice_did, false);
    let (b2_bytes, _) = send_transfer(
        &mut bob,
        &standards,
        &bob_change_lid,
        "25",
        &alice_did,
        false,
    );

    // Reverse arrival: Alice opens change-descendant B2 BEFORE initial split bundle B1.
    alice
        .receive_bundle(&b2_bytes, &standards, None, Some(PW), true)
        .expect("B2 change branch receive must succeed");
    alice
        .receive_bundle(&b1_bytes, &standards, None, Some(PW), true)
        .expect("B1 receiver branch must NOT be rejected as replay when only change branch B2 was received");

    assert!((active_balance(&alice) - 50.0).abs() < 1e-6);

    // Positive control: Alice can spend B1 onward to Charlie cleanly.
    let b1_lid_at_alice = alice
        .with_wallet_and_identity(|w, id| {
            w.list_vouchers(id, None, None, None)
                .into_iter()
                .filter(|s| s.status == VoucherStatus::Active)
                .find(|s| {
                    w.voucher_store.vouchers[&s.local_instance_id]
                        .voucher
                        .transactions
                        .len()
                        == 2
                })
                .map(|s| s.local_instance_id)
                .expect("B1 instance at Alice")
        })
        .unwrap();
    let (b1_onward, _) = send_transfer(
        &mut alice,
        &standards,
        &b1_lid_at_alice,
        "25",
        &charlie_did,
        false,
    );
    charlie
        .receive_bundle(&b1_onward, &standards, None, Some(PW), true)
        .expect("Charlie receives Alice's forward of B1");
    assert!((active_balance(&charlie) - 25.0).abs() < 1e-6);
    assert!((active_balance(&alice) - 25.0).abs() < 1e-6);
}

#[test]
fn split_convergence_stealth_change_before_receiver_accepts_despite_own_history_entry() {
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();
    let mut bob = setup_actor(&dir.path().join("bob"), &ACTORS.bob, "Bob");
    let mut alice = setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice");
    let mut charlie = setup_actor(&dir.path().join("charlie"), &ACTORS.charlie, "Charlie");
    let alice_did = did_of(&alice);
    let charlie_did = did_of(&charlie);

    let root_lid = issue_50(&mut bob);
    let (b1_bytes, bob_change_lid) =
        send_transfer(&mut bob, &standards, &root_lid, "25", &alice_did, true);
    let (b2_bytes, _) = send_transfer(
        &mut bob,
        &standards,
        &bob_change_lid,
        "25",
        &alice_did,
        true,
    );

    alice
        .receive_bundle(&b2_bytes, &standards, None, Some(PW), true)
        .expect("Stealth B2 receive must succeed");

    // Verify Stealth-specific precondition: Tx_split landed in BOTH local_history AND own_fingerprints.history.
    let split_ds_tag = alice
        .with_wallet(|w| {
            let split_tx = w
                .voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .voucher
                .transactions
                .iter()
                .find(|t| t.t_type == "split")
                .unwrap();
            l2_gateway::derive_challenge_tag(split_tx).unwrap()
        })
        .unwrap();
    alice
        .with_wallet(|w| {
            assert!(
                !w.known_fingerprints
                    .local_history
                    .get(&split_ds_tag)
                    .is_none_or(Vec::is_empty),
                "precondition: Tx_split must be in local_history"
            );
            assert!(
                !w.own_fingerprints
                    .history
                    .get(&split_ds_tag)
                    .is_none_or(Vec::is_empty),
                "precondition: stealth mode also puts ancestor Tx_split in own_fingerprints.history"
            );
        })
        .unwrap();

    alice
        .receive_bundle(&b1_bytes, &standards, None, Some(PW), true)
        .expect("Stealth B1 receiver branch must succeed despite own_fingerprints.history + local_history entry");
    assert!((active_balance(&alice) - 50.0).abs() < 1e-6);

    let b1_lid = alice
        .with_wallet_and_identity(|w, id| {
            w.list_vouchers(id, None, None, None)
                .into_iter()
                .find(|s| {
                    s.status == VoucherStatus::Active
                        && w.voucher_store.vouchers[&s.local_instance_id]
                            .voucher
                            .transactions
                            .last()
                            .is_some_and(|t| t.t_type == "split")
                })
                .map(|s| s.local_instance_id)
                .unwrap()
        })
        .unwrap();
    let (b1_onward, _) = send_transfer(&mut alice, &standards, &b1_lid, "25", &charlie_did, true);
    charlie
        .receive_bundle(&b1_onward, &standards, None, Some(PW), true)
        .expect("Charlie receives stealth B1 forward");
    assert!((active_balance(&charlie) - 25.0).abs() < 1e-6);
}

#[test]
fn split_convergence_chained_multi_split_reverse_arrival_b3_b2_b1() {
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();
    let mut bob = setup_actor(&dir.path().join("bob"), &ACTORS.bob, "Bob");
    let mut alice = setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice");
    let alice_did = did_of(&alice);

    let root_lid = issue_50(&mut bob);
    let (b1_bytes, ch1_lid) =
        send_transfer(&mut bob, &standards, &root_lid, "25", &alice_did, false);
    let (b2_bytes, ch2_lid) =
        send_transfer(&mut bob, &standards, &ch1_lid, "10", &alice_did, false);
    let (b3_bytes, _) = send_transfer(&mut bob, &standards, &ch2_lid, "15", &alice_did, false);

    alice
        .receive_bundle(&b3_bytes, &standards, None, Some(PW), true)
        .expect("B3 receive");
    alice
        .receive_bundle(&b2_bytes, &standards, None, Some(PW), true)
        .expect("B2 reverse arrival receive");
    alice
        .receive_bundle(&b1_bytes, &standards, None, Some(PW), true)
        .expect("B1 reverse arrival receive");

    assert!((active_balance(&alice) - 50.0).abs() < 1e-6);
    alice
        .with_wallet(|w| {
            let active_cnt = w
                .voucher_store
                .vouchers
                .values()
                .filter(|v| v.status == VoucherStatus::Active)
                .count();
            assert_eq!(active_cnt, 3);
            assert!(w.proof_store.proofs.is_empty());
        })
        .unwrap();
}

#[test]
fn foreign_gossip_prearrival_does_not_block_legitimate_transfer_or_split() {
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();

    // Part (a): plain full transfer B1 where Bob's trace arrives in Alice's gossip_cache ahead of B1.
    let mut bob_a = setup_actor(&dir.path().join("bob_a"), &ACTORS.bob, "BobA");
    let mut alice_a = setup_actor(&dir.path().join("alice_a"), &ACTORS.alice, "AliceA");
    let alice_a_did = did_of(&alice_a);
    let root_a = issue_50(&mut bob_a);
    let (plain_b1, _) = send_transfer(&mut bob_a, &standards, &root_a, "50", &alice_a_did, false);
    let plain_fps: Vec<_> = bob_a
        .with_wallet(|w| {
            w.own_fingerprints
                .history
                .values()
                .flatten()
                .cloned()
                .collect()
        })
        .unwrap();
    let mut inserted_cnt = 0usize;
    {
        let w = alice_a.get_wallet_mut().unwrap();
        for fp in plain_fps {
            if matches!(
                conflict_manager::insert_foreign_gossip_trace(&mut w.gossip_cache, fp),
                conflict_manager::ForeignGossipOutcome::Inserted
            ) {
                inserted_cnt += 1;
            }
        }
    }
    assert!(
        inserted_cnt >= 1,
        "precondition: fingerprint in gossip_cache.foreign_traces"
    );
    alice_a
        .receive_bundle(&plain_b1, &standards, None, Some(PW), true)
        .expect("gossip_cache pre-arrival must NOT reject legitimate plain transfer");
    assert!((active_balance(&alice_a) - 50.0).abs() < 1e-6);

    // Part (b): split B1 where Charlie receives change branch B2, inserts Tx_split into Alice's gossip_cache before B1 arrives.
    let mut bob_b = setup_actor(&dir.path().join("bob_b"), &ACTORS.bob, "BobB");
    let mut alice_b = setup_actor(&dir.path().join("alice_b"), &ACTORS.alice, "AliceB");
    let mut charlie_b = setup_actor(&dir.path().join("charlie_b"), &ACTORS.charlie, "CharlieB");
    let alice_b_did = did_of(&alice_b);
    let charlie_b_did = did_of(&charlie_b);

    let root_b = issue_50(&mut bob_b);
    let (split_b1, ch_lid) =
        send_transfer(&mut bob_b, &standards, &root_b, "25", &alice_b_did, false);
    let (split_b2_to_charlie, _) =
        send_transfer(&mut bob_b, &standards, &ch_lid, "25", &charlie_b_did, false);
    charlie_b
        .receive_bundle(&split_b2_to_charlie, &standards, None, Some(PW), true)
        .unwrap();

    let split_fp = charlie_b
        .with_wallet(|w| {
            let v = w
                .voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .voucher
                .clone();
            let split_tx = v.transactions.iter().find(|t| t.t_type == "split").unwrap();
            conflict_manager::create_fingerprint_for_transaction(split_tx, &v).unwrap()
        })
        .unwrap();
    {
        let w = alice_b.get_wallet_mut().unwrap();
        w.gossip_cache.foreign_traces.push(split_fp.clone());
        assert!(w.known_fingerprints.local_history.is_empty());
    }

    alice_b
        .receive_bundle(&split_b1, &standards, None, Some(PW), true)
        .expect("gossip_cache pre-arrival must NOT reject legitimate split B1");
    assert!((active_balance(&alice_b) - 25.0).abs() < 1e-6);
}

#[test]
fn split_replay_rejected_when_held_at_tip_even_with_change_branch_present() {
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();
    let mut bob = setup_actor(&dir.path().join("bob"), &ACTORS.bob, "Bob");
    let mut alice = setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice");
    let alice_did = did_of(&alice);

    let root_lid = issue_50(&mut bob);
    let (b1_bytes, bob_change_lid) =
        send_transfer(&mut bob, &standards, &root_lid, "25", &alice_did, false);
    let (b2_bytes, _) = send_transfer(
        &mut bob,
        &standards,
        &bob_change_lid,
        "25",
        &alice_did,
        false,
    );

    alice
        .receive_bundle(&b2_bytes, &standards, None, Some(PW), true)
        .unwrap();
    alice
        .receive_bundle(&b1_bytes, &standards, None, Some(PW), true)
        .unwrap();

    let b1_resealed = reseal_bundle(&alice, &bob, &alice_did, &b1_bytes, "tip-replay");
    let err = alice
        .receive_bundle(&b1_resealed, &standards, None, Some(PW), true)
        .unwrap_err();
    assert!(
        matches!(err, Error::TransactionFingerprintAlreadyKnown { .. }),
        "re-sealed B1 held at tip must fail as replay, got {err:?}"
    );
    assert!((active_balance(&alice) - 50.0).abs() < 1e-6);
}

#[test]
fn split_replay_rejected_after_receiver_branch_spent_and_archived_even_with_change_branch_present()
{
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();
    let mut bob = setup_actor(&dir.path().join("bob"), &ACTORS.bob, "Bob");
    let mut alice = setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice");
    let mut charlie = setup_actor(&dir.path().join("charlie"), &ACTORS.charlie, "Charlie");
    let alice_did = did_of(&alice);
    let charlie_did = did_of(&charlie);

    let root_lid = issue_50(&mut bob);
    let (b1_bytes, bob_change_lid) =
        send_transfer(&mut bob, &standards, &root_lid, "25", &alice_did, false);
    let (b2_bytes, _) = send_transfer(
        &mut bob,
        &standards,
        &bob_change_lid,
        "25",
        &alice_did,
        false,
    );

    alice
        .receive_bundle(&b2_bytes, &standards, None, Some(PW), true)
        .unwrap();
    alice
        .receive_bundle(&b1_bytes, &standards, None, Some(PW), true)
        .unwrap();

    let b1_resealed = reseal_bundle(&alice, &bob, &alice_did, &b1_bytes, "archived-replay");
    let b1_lid = alice
        .with_wallet_and_identity(|w, id| {
            w.list_vouchers(id, None, None, None)
                .into_iter()
                .find(|s| {
                    s.status == VoucherStatus::Active
                        && w.voucher_store.vouchers[&s.local_instance_id]
                            .voucher
                            .transactions
                            .len()
                            == 2
                })
                .map(|s| s.local_instance_id)
                .unwrap()
        })
        .unwrap();
    let (b1_spent, _) = send_transfer(&mut alice, &standards, &b1_lid, "25", &charlie_did, false);
    charlie
        .receive_bundle(&b1_spent, &standards, None, Some(PW), true)
        .unwrap();

    let err = alice
        .receive_bundle(&b1_resealed, &standards, None, Some(PW), true)
        .unwrap_err();
    assert!(
        matches!(err, Error::TransactionFingerprintAlreadyKnown { .. }),
        "re-sealed B1 after receiver branch spent & archived must fail as replay, got {err:?}"
    );
    assert!((active_balance(&alice) - 25.0).abs() < 1e-6);
}

#[test]
fn split_convergence_still_detects_and_quarantines_double_spend_on_split_input() {
    let dir = TempDir::new().unwrap();
    let standards = standards_toml();

    let mut issuer = setup_actor(&dir.path().join("issuer"), &ACTORS.issuer, "Issuer");
    let mut alice = setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice");
    let mut bob_branch_a = setup_actor(&dir.path().join("bob_a"), &ACTORS.bob, "BobA");
    let mut bob_branch_b = setup_actor(&dir.path().join("bob_b"), &ACTORS.bob, "BobB");
    let alice_did = did_of(&alice);
    let bob_did = did_of(&bob_branch_a);

    let root_lid = issue_50(&mut issuer);
    let (to_bob_bytes, _) =
        send_transfer(&mut issuer, &standards, &root_lid, "50", &bob_did, false);

    bob_branch_a
        .receive_bundle(&to_bob_bytes, &standards, None, Some(PW), true)
        .unwrap();
    bob_branch_b
        .receive_bundle(&to_bob_bytes, &standards, None, Some(PW), true)
        .unwrap();

    let bob_a_lid = first_active_lid(&bob_branch_a);
    let (_b1_legit, ch_a_lid) = send_transfer(
        &mut bob_branch_a,
        &standards,
        &bob_a_lid,
        "25",
        &alice_did,
        false,
    );
    let (b2_descendant, _) = send_transfer(
        &mut bob_branch_a,
        &standards,
        &ch_a_lid,
        "25",
        &alice_did,
        false,
    );

    let bob_b_lid = first_active_lid(&bob_branch_b);
    let (b_evil_conflict, _) = send_transfer(
        &mut bob_branch_b,
        &standards,
        &bob_b_lid,
        "25",
        &alice_did,
        false,
    );

    alice
        .receive_bundle(&b2_descendant, &standards, None, Some(PW), true)
        .unwrap();
    let ds_res = alice
        .receive_bundle(&b_evil_conflict, &standards, None, Some(PW), true)
        .expect("conflicting tx with distinct t_id must pass replay check into conflict detection");

    assert!(
        !ds_res.check_result.verifiable_conflicts.is_empty(),
        "double-spend against split input must be detected after B2 arrived first"
    );
    let bob_pk = human_money_core::services::crypto::get_pubkey_from_user_id(&bob_did).unwrap();
    alice
        .with_wallet(|w| {
            assert!(
                w.proof_store.proofs.values().any(|p| {
                    human_money_core::services::crypto::get_pubkey_from_user_id(
                        &p.proof.offender_id,
                    )
                    .ok()
                        == Some(bob_pk)
                }),
                "double-spend proof must identify offender Bob"
            );
        })
        .unwrap();
}
