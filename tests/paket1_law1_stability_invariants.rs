//! Law 1 / Paket 1 Core-Stabilisierung Invariant Tests (`CORE_STABILITY_SPEC.md`).
//!
//! 1 focused test per security & stability invariant (#3, #5, #6, #12, #13,
//! Ein-Topf-Offline-Gossip novelty mix & caps, Cache/DeviceState/Sealed firewall).

use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::models::conflict::{
    ConflictRole, ForkKey, ProofOrigin, ProofStoreEntry, TransactionFingerprint, TrustStatus,
};
use human_money_core::models::profile::{
    FinalizedHopEntry, PublicProfile, TransactionBundleHeader,
};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::services::conflict_manager::{
    self, ForeignGossipOutcome, check_for_double_spend, create_fingerprint_for_transaction,
    create_proof_of_double_spend, fork_key_for_fingerprint, insert_foreign_gossip_trace,
};
use human_money_core::services::crypto::decode_bs58_fixed;
use human_money_core::services::l2_gateway;
use human_money_core::storage::{AuthMethod, FileStorage};
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, create_voucher_for_manipulation, derive_holder_key,
    make_conflicting_fingerprint_pair, make_signed_fingerprint, setup_in_memory_wallet,
};
use human_money_core::wallet::Wallet;
use human_money_core::wallet::instance::{VoucherInstance, VoucherStatus};
use tempfile::tempdir;

struct MockTimeGuard;
impl MockTimeGuard {
    fn set(ts: &str) -> Self {
        human_money_core::utils::set_mock_time(Some(ts.to_string()));
        Self
    }
    fn update(&self, ts: &str) {
        human_money_core::utils::set_mock_time(Some(ts.to_string()));
    }
}
impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        human_money_core::utils::set_mock_time(None);
    }
}

fn make_live_voucher_with_spend(
    sender: &human_money_core::models::profile::UserIdentity,
    recipient: &human_money_core::models::profile::UserIdentity,
    amount: &str,
) -> Voucher {
    let std_def = &REGULAR_TEST_STANDARD.0;
    let std_hash = &REGULAR_TEST_STANDARD.1;
    let v0 = create_voucher_for_manipulation(
        NewVoucherData {
            nominal_value: ValueDefinition {
                amount: amount.to_string(),
                ..Default::default()
            },
            creator_profile: PublicProfile {
                id: Some(sender.user_id.clone()),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &sender.signing_key,
    );
    let holder_key = derive_holder_key(&v0, &sender.signing_key);
    let (v1, _) = v0
        .create_transaction(
            std_def,
            &sender.user_id,
            &sender.signing_key,
            holder_key,
            &recipient.user_id,
            amount,
            None,
        )
        .expect("create spend transaction");
    v1
}

#[test]
fn law1_finding3_decoy_ec_isolated_and_endorsed_excluded_from_local_conflict_routing() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let hacker = &ACTORS.hacker.identity;
    let mut wallet = setup_in_memory_wallet(alice);

    // Endorsed voucher only -> rebuild must NEVER enter local_history / own_fingerprints.
    let endorsed_v = make_live_voucher_with_spend(alice, bob, "50.00");
    let spend_fp =
        create_fingerprint_for_transaction(endorsed_v.transactions.last().unwrap(), &endorsed_v)
            .unwrap();
    wallet.voucher_store.vouchers.insert(
        "endorsed_lid".into(),
        VoucherInstance {
            voucher: endorsed_v,
            status: VoucherStatus::Endorsed {
                role: "guarantor".into(),
            },
            local_instance_id: "endorsed_lid".into(),
        },
    );
    wallet.scan_and_rebuild_fingerprints().unwrap();
    assert!(
        wallet.own_fingerprints.history.is_empty()
            && wallet.known_fingerprints.local_history.is_empty(),
        "#3: Endorsed vouchers must never populate local conflict histories"
    );

    // Decoy trace sharing ds_tag & is_test but distinct (E, C) must have a distinct ForkKey
    // and never collide with or suppress detection of the genuine ForkKey.
    let [gen_a, gen_b] = make_conflicting_fingerprint_pair(&hacker.signing_key, 301, 1, 2);
    let decoy = make_signed_fingerprint(&gen_a.ds_tag, "tx_decoy", 42);
    assert_eq!(decoy.ds_tag, gen_a.ds_tag);
    assert_ne!(
        ForkKey::from_fingerprint(&decoy),
        ForkKey::from_fingerprint(&gen_a),
        "Decoy with distinct (E, C) must have a distinct ForkKey"
    );

    assert_eq!(
        insert_foreign_gossip_trace(&mut wallet.gossip_cache, decoy),
        ForeignGossipOutcome::Inserted
    );
    assert_eq!(
        insert_foreign_gossip_trace(&mut wallet.gossip_cache, gen_a.clone()),
        ForeignGossipOutcome::Inserted,
        "Decoy under same ds_tag must not collide with or block genuine ForkKey"
    );
    assert!(matches!(
        insert_foreign_gossip_trace(&mut wallet.gossip_cache, gen_b),
        ForeignGossipOutcome::Collision { existing, .. } if existing.t_id == gen_a.t_id
    ));
    assert_ne!(spend_fp.ds_tag, "");
}

#[test]
fn law1_finding5_local_override_top_tier_and_witness_subordinate() {
    let victim = &ACTORS.alice.identity;
    let offender = &ACTORS.hacker.identity;
    let mut wallet = setup_in_memory_wallet(victim);

    let mut override_proof_id = String::new();
    for idx in 0..1000usize {
        let fork = human_money_core::services::crypto::get_hash(format!("fork_override_{idx}"));
        let off = if idx == 0 {
            offender.user_id.clone()
        } else {
            ACTORS.bob.user_id.clone()
        };
        let mut proof = create_proof_of_double_spend(
            off,
            fork.clone(),
            fork,
            vec![Transaction::default(), Transaction::default()],
            "2099-01-01T00:00:00Z".into(),
            victim,
            false,
        )
        .unwrap();
        proof.report_timestamp = format!("2026-01-01T{:02}:{:02}:00Z", idx / 60, idx % 60);
        if idx == 0 {
            override_proof_id = proof.proof_id.clone();
        }
        wallet.proof_store.proofs.insert(
            proof.proof_id.clone(),
            ProofStoreEntry {
                proof,
                local_override: idx == 0,
                local_note: None,
                conflict_role: ConflictRole::Victim,
                origin: ProofOrigin::Local,
            },
        );
    }

    // Insert a DeviceState witness copy of the SAME overridden proof -> must stay subordinate to sealed local_override!
    let overridden_proof = wallet.proof_store.proofs[&override_proof_id].proof.clone();
    assert!(
        wallet
            .witness_proof_store
            .insert_live_witness(overridden_proof)
    );

    assert!(
        matches!(
            wallet.check_reputation(&offender.user_id),
            TrustStatus::Resolved { ref proof_id, .. } if proof_id == &override_proof_id
        ),
        "#5: DeviceState witness proof must be subordinate to sealed local_override"
    );

    wallet
        .proof_store
        .proofs
        .get_mut(&override_proof_id)
        .unwrap()
        .local_override = false;
    assert!(
        matches!(
            wallet.check_reputation(&offender.user_id),
            TrustStatus::KnownOffender(ref pid) if pid == &override_proof_id
        ),
        "Positive control: removing local_override must surface KnownOffender"
    );
}

#[test]
fn law1_finding6_unproven_gossip_and_test_conflict_never_pollute_live_fork_check() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let hacker = &ACTORS.hacker.identity;
    let mut wallet = setup_in_memory_wallet(alice);

    let v_live = make_live_voucher_with_spend(alice, bob, "25.00");
    let live_fp = create_fingerprint_for_transaction(v_live.transactions.last().unwrap(), &v_live)
        .expect("live spend fp");
    let live_fk = fork_key_for_fingerprint(&live_fp).expect("live ForkKey");
    wallet
        .own_fingerprints
        .history
        .entry(live_fp.ds_tag.clone())
        .or_default()
        .push(live_fp.clone());

    let decoy = make_signed_fingerprint(&live_fp.ds_tag, "decoy_tid", 99);
    assert_eq!(
        insert_foreign_gossip_trace(&mut wallet.gossip_cache, decoy),
        ForeignGossipOutcome::Inserted
    );

    let [mut test_a, mut test_b] =
        make_conflicting_fingerprint_pair(&hacker.signing_key, 601, 10, 20);
    test_a.non_redeemable_test_voucher = true;
    test_b.non_redeemable_test_voucher = true;
    wallet
        .known_fingerprints
        .local_history
        .entry(test_a.ds_tag.clone())
        .or_default()
        .extend([test_a, test_b]);

    let res = check_for_double_spend(
        &wallet.own_fingerprints,
        &wallet.known_fingerprints,
        &wallet.proof_store,
        &wallet.gossip_cache,
    );
    assert!(
        !res.verifiable_conflicts.contains_key(&live_fk),
        "#6: Unproven decoy gossip and Test conflicts must never trigger a Live ForkKey conflict"
    );

    let [live_c1, live_c2] = make_conflicting_fingerprint_pair(&hacker.signing_key, 602, 30, 40);
    let c_fk = fork_key_for_fingerprint(&live_c1).unwrap();
    wallet
        .known_fingerprints
        .local_history
        .entry(live_c1.ds_tag.clone())
        .or_default()
        .extend([live_c1, live_c2]);
    let res2 = check_for_double_spend(
        &wallet.own_fingerprints,
        &wallet.known_fingerprints,
        &wallet.proof_store,
        &wallet.gossip_cache,
    );
    assert!(
        res2.verifiable_conflicts.contains_key(&c_fk),
        "Positive control: genuine Live double-spend must be reported under its exact ForkKey"
    );
}

#[test]
fn law1_finding12_three_way_fork_honest_winner_remains_spendable() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let david = &ACTORS.david.identity;
    let std_def = &REGULAR_TEST_STANDARD.0;
    let std_hash = &REGULAR_TEST_STANDARD.1;

    let clock = MockTimeGuard::set("2026-08-01T09:55:00Z");
    let v0 = create_voucher_for_manipulation(
        NewVoucherData {
            nominal_value: ValueDefinition {
                amount: "100.00".into(),
                ..Default::default()
            },
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    let hk = derive_holder_key(&v0, &alice.signing_key);

    clock.update("2026-08-01T10:00:00Z");
    let (v_tx1, _) = v0
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            hk.clone(),
            &bob.user_id,
            "100.00",
            None,
        )
        .unwrap();
    clock.update("2026-08-01T10:05:00Z");
    let (v_tx2, _) = v0
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            hk.clone(),
            &charlie.user_id,
            "100.00",
            None,
        )
        .unwrap();
    clock.update("2026-08-01T10:10:00Z");
    let (v_tx3, _) = v0
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            hk,
            &david.user_id,
            "100.00",
            None,
        )
        .unwrap();
    drop(clock);

    let fp1 =
        create_fingerprint_for_transaction(v_tx1.transactions.last().unwrap(), &v_tx1).unwrap();
    let fp2 =
        create_fingerprint_for_transaction(v_tx2.transactions.last().unwrap(), &v_tx2).unwrap();
    let fp3 =
        create_fingerprint_for_transaction(v_tx3.transactions.last().unwrap(), &v_tx3).unwrap();

    let mut proof_23 = create_proof_of_double_spend(
        alice.user_id.clone(),
        v_tx2.transactions[0].t_id.clone(),
        fp2.ds_tag.clone(),
        vec![
            v_tx2.transactions.last().unwrap().clone(),
            v_tx3.transactions.last().unwrap().clone(),
        ],
        "2099-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    proof_23.fingerprints = vec![fp2, fp3];

    let mut bob_wallet = setup_in_memory_wallet(bob);
    bob_wallet.add_voucher_instance("bob_v1".into(), v_tx1.clone(), VoucherStatus::Active);
    bob_wallet
        .known_fingerprints
        .local_history
        .entry(fp1.ds_tag.clone())
        .or_default()
        .push(fp1);
    bob_wallet.proof_store.proofs.insert(
        proof_23.proof_id.clone(),
        ProofStoreEntry {
            proof: proof_23.clone(),
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Victim,
            origin: ProofOrigin::Imported,
        },
    );

    assert!(
        bob_wallet.assert_no_upstream_conflict(&v_tx1).is_ok(),
        "#12: Honest earliest winner (tx1) must remain spendable even when imported proof omits tx1"
    );

    let mut david_wallet = setup_in_memory_wallet(david);
    david_wallet.add_voucher_instance("david_v3".into(), v_tx3.clone(), VoucherStatus::Active);
    david_wallet.proof_store.proofs.insert(
        proof_23.proof_id.clone(),
        ProofStoreEntry {
            proof: proof_23,
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Victim,
            origin: ProofOrigin::Imported,
        },
    );
    assert!(
        matches!(
            david_wallet.assert_no_upstream_conflict(&v_tx3),
            Err(VoucherCoreError::VoucherInQuarantine)
        ),
        "Positive control: later loser branch (tx3) must fail closed with VoucherInQuarantine"
    );
}

#[test]
fn law1_finding13_online_green_overrides_offline_quarantined_split_sibling() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let mut v = make_live_voucher_with_spend(alice, bob, "50.00");
    let anchor = [0x42u8; 32];
    v.layer2_anchor = Some(anchor);

    let init_tid = v.transactions[0].t_id.clone();
    let spend_tx = &v.transactions[1];
    let spend_fp = create_fingerprint_for_transaction(spend_tx, &v).unwrap();
    let ds_tag = l2_gateway::derive_challenge_tag_bytes(spend_tx).unwrap();
    let slot = humoco_proto::derive_slot(&anchor, &ds_tag);
    let child_lock = decode_bs58_fixed::<32>(&spend_tx.t_id, "t_id").unwrap();
    let hk = derive_holder_key(&v, &alice.signing_key);
    let spend_causal =
        human_money_core::services::l2_causality::create_output_proof(&v, &hk).unwrap();

    let mut wallet = setup_in_memory_wallet(bob);
    wallet
        .profile
        .l2_causal_outputs
        .insert(spend_tx.t_id.clone(), spend_causal);
    let entry_hash =
        l2_gateway::compute_expected_hop_lock(&v, 1, &wallet.profile.l2_causal_outputs, None)
            .unwrap()
            .expected_entry_hash;
    wallet.add_voucher_instance(
        "stale_quarantined_sibling".into(),
        v.clone(),
        VoucherStatus::Quarantined {
            reason: "stale offline split heuristic".into(),
            conflict_tx_id: Some(spend_tx.t_id.clone()),
        },
    );
    let mut proof = create_proof_of_double_spend(
        alice.user_id.clone(),
        init_tid.clone(),
        spend_fp.ds_tag.clone(),
        vec![spend_tx.clone(), spend_tx.clone()],
        "2099-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![spend_fp];
    wallet.proof_store.proofs.insert(
        proof.proof_id.clone(),
        ProofStoreEntry {
            proof,
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Victim,
            origin: ProofOrigin::Local,
        },
    );
    assert!(
        matches!(
            wallet.assert_no_upstream_conflict(&v),
            Err(VoucherCoreError::VoucherInQuarantine)
        ),
        "Positive control: without Online-Green finality, quarantined sibling must block"
    );

    wallet
        .profile
        .l2_finalized_hops
        .entry(init_tid)
        .or_default()
        .insert(
            hex::encode(slot),
            FinalizedHopEntry {
                child_lock: hex::encode(child_lock),
                entry_hash: hex::encode(entry_hash),
            },
        );
    assert!(
        wallet.assert_no_upstream_conflict(&v).is_ok(),
        "#13: Online-Green finality in l2_finalized_hops must override stale offline quarantined sibling"
    );
}

#[test]
fn law1_cache_seal_firewall_and_witness_survives_clear_cache() {
    let dir = tempdir().unwrap();
    let pw = "pw-firewall-law1";
    let (mut app, prof) = human_money_core::test_utils::setup_service_with_profile(
        dir.path(),
        &ACTORS.alice,
        "FirewallLaw1",
        pw,
    );
    let mut storage = FileStorage::new(dir.path().join(&prof.folder_name));
    let auth = AuthMethod::Password(pw);
    let alice = &ACTORS.alice.identity;
    let hacker = &ACTORS.hacker.identity;
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let sealed_keys_before: std::collections::BTreeSet<String> =
        storage.get_all_item_hashes().unwrap().into_keys().collect();

    // Mutate Cache (gossip_cache) + DeviceState (witness_proof_store) and persist via atomic commit
    // WITHOUT touching WalletSeal -> SealService::verify_state_matches_seal must remain Ok(())!
    {
        let (wallet, id) = app.get_unlocked_mut_for_test();
        let tip = make_signed_fingerprint("tip_ds", "tip_tx", 10);
        let foreign = make_signed_fingerprint("foreign_ds", "foreign_tx", 20);
        let pair = make_conflicting_fingerprint_pair(&hacker.signing_key, 701, 1, 2);
        wallet.gossip_cache.push_local_tip(tip);
        assert_eq!(
            insert_foreign_gossip_trace(&mut wallet.gossip_cache, foreign),
            ForeignGossipOutcome::Inserted
        );
        wallet.gossip_cache.push_proven_live_pair(pair);
        let w_fork = human_money_core::services::crypto::get_hash("witness_fork_fw");
        let w_proof = create_proof_of_double_spend(
            hacker.user_id.clone(),
            w_fork.clone(),
            w_fork,
            vec![Transaction::default(), Transaction::default()],
            "2099-01-01T00:00:00Z".into(),
            alice,
            false,
        )
        .unwrap();
        assert!(wallet.witness_proof_store.insert_live_witness(w_proof));
        storage.commit_wallet_atomic(wallet, id, &auth).unwrap();
        storage.persist_non_sealed_tiers(&auth, wallet).unwrap();
        human_money_core::storage::seal_service::SealService::verify_state_matches_seal(
            &storage, &auth, wallet,
        )
        .expect("Law 1 Firewall: mutating Cache/DeviceState must not invalidate WalletSeal");
    }

    let sealed_keys_after: std::collections::BTreeSet<String> =
        storage.get_all_item_hashes().unwrap().into_keys().collect();
    assert_eq!(
        sealed_keys_before, sealed_keys_after,
        "Law 1 Firewall: sealed item hashes must never include offline_gossip_cache or witness_proofs"
    );
    assert!(
        !sealed_keys_after
            .iter()
            .any(|k| k.contains("gossip") || k.contains("witness")),
        "Cache/DeviceState files must never enter sealed storage hashes: {sealed_keys_after:?}"
    );

    let (reloaded, _) = Wallet::load(&storage, &auth, "dev-fw".into()).unwrap();
    assert_eq!(reloaded.gossip_cache.local_tips.len(), 1);
    assert_eq!(reloaded.gossip_cache.foreign_traces.len(), 1);
    assert_eq!(reloaded.gossip_cache.proven_live_pairs.len(), 1);
    assert_eq!(reloaded.witness_proof_store.entries.len(), 1);

    app.clear_cache(Some(pw)).unwrap();
    let (after_clear, _) = Wallet::load(&storage, &auth, "dev-fw".into()).unwrap();
    assert!(
        after_clear.gossip_cache.is_empty(),
        "clear_cache must wipe disposable OfflineGossipCache"
    );
    assert_eq!(
        after_clear.witness_proof_store.entries.len(),
        1,
        "DeviceState WitnessProofStore must survive clear_cache"
    );
}

#[test]
fn law1_ein_topf_silent_when_empty_and_enforces_8_plus_1_caps() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let hacker = &ACTORS.hacker.identity;
    let mut wallet = setup_in_memory_wallet(alice);
    let carrier = make_live_voucher_with_spend(alice, bob, "10.00");

    let (sel0, pairs0) = wallet
        .select_fingerprints_for_bundle(&bob.user_id, std::slice::from_ref(&carrier))
        .unwrap();
    assert!(sel0.is_empty() && pairs0.is_empty());

    for i in 0..10 {
        wallet.gossip_cache.push_local_tip(make_signed_fingerprint(
            &format!("lt_{i}"),
            &format!("ltx_{i}"),
            i,
        ));
    }
    for i in 0..80 {
        assert_eq!(
            insert_foreign_gossip_trace(
                &mut wallet.gossip_cache,
                make_signed_fingerprint(&format!("ft_{i}"), &format!("ftx_{i}"), i),
            ),
            ForeignGossipOutcome::Inserted
        );
    }
    for i in 0..3u64 {
        let pair = make_conflicting_fingerprint_pair(&hacker.signing_key, 800 + i, 1, 2);
        wallet.gossip_cache.push_proven_live_pair(pair);
    }

    let (sel, pairs) = wallet
        .select_fingerprints_for_bundle(&bob.user_id, std::slice::from_ref(&carrier))
        .unwrap();
    assert_eq!(
        sel.len(),
        8,
        "Ein-Topf novelty mix must emit strictly 8 traces"
    );
    assert_eq!(
        pairs.len(),
        1,
        "Ein-Topf must emit strictly 1 proven Live pair"
    );
    assert!(
        sel.iter()
            .all(|fp| fp.deletable_at == conflict_manager::NEUTRAL_WIRE_DEADLINE),
        "Outbound gossip traces must neutralize deletable_at"
    );

    let nine_fps: Vec<TransactionFingerprint> = (0..9)
        .map(|i| make_signed_fingerprint(&format!("in_{i}"), &format!("itx_{i}"), i))
        .collect();
    let err_fps = wallet.process_received_fingerprints(
        &TransactionBundleHeader::default(),
        std::slice::from_ref(&carrier),
        &nine_fps,
        &[],
    );
    assert!(matches!(
        err_fps,
        Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(_)
        ))
    ));

    let pair_a = make_conflicting_fingerprint_pair(&hacker.signing_key, 901, 1, 2);
    let pair_b = make_conflicting_fingerprint_pair(&hacker.signing_key, 902, 1, 2);
    let err_pairs = wallet.process_received_fingerprints(
        &TransactionBundleHeader::default(),
        std::slice::from_ref(&carrier),
        &[],
        &[pair_a, pair_b],
    );
    assert!(matches!(
        err_pairs,
        Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(_)
        ))
    ));
}
