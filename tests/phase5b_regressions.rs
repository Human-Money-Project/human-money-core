//! Fail-First Regression Tests for Block C3 (`#14a`, `#14b`-core, `#14c`, `#18d`).

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::models::conflict::{ConflictRole, ProofStoreEntry, TransactionFingerprint};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{
    MAX_PATH_DEPTH, NewVoucherData, Transaction, ValueDefinition, Voucher,
};
use human_money_core::services::bundle_processor::{
    self, create_and_encrypt_bundle, create_and_encrypt_bundle_with_causal_outputs,
};
use human_money_core::services::conflict_manager::{
    create_proof_of_double_spend, verify_proof_structure,
};
use human_money_core::services::l2_gateway::merge_existing_quorum_certificates;
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, derive_holder_key, make_signed_fingerprint,
    setup_in_memory_wallet, setup_service_with_profile, signed_server_entry,
};
use humoco_proto::{
    AnchorAuthority, AnchorManifest, LockReceipt, LockReceiptKind, NominatedBy, ServerEntry,
    derive_bucket, derive_slot, encode_quarter,
};
use std::collections::{BTreeMap, HashMap, HashSet};
use tempfile::TempDir;

fn make_signed_test_manifest(keys: &[SigningKey; 3]) -> (AnchorManifest, [u8; 32]) {
    let cmig = SigningKey::from_bytes(&[91; 32]);
    let gmig = SigningKey::from_bytes(&[92; 32]);
    let servers: Vec<ServerEntry> = keys
        .iter()
        .enumerate()
        .map(|(idx, sk)| {
            let role = if idx == 0 {
                NominatedBy::Creator
            } else {
                NominatedBy::Cosigner(0)
            };
            signed_server_entry(
                format!("https://s{idx}.example/sync.php"),
                format!("https://s{idx}.example/locks"),
                sk,
                sk.verifying_key().to_bytes(),
                role,
            )
        })
        .collect();
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers,
        successors: Vec::new(),
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![gmig.verifying_key().to_bytes()],
        },
        migration_chain: Vec::new(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: encode_quarter(2035, 4).unwrap(),
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    (manifest, anchor_id)
}

fn fp_with_ts(ds_tag: &str, t_id: &str, _eph: &str, ts: &str) -> TransactionFingerprint {
    let mut fp = make_signed_fingerprint(ds_tag, t_id, 123);
    fp.deletable_at = ts.to_string();
    fp
}

// =========================================================================
// #14a: Endless 3x Re-queuing of Historical Conflicts
// =========================================================================

fn mint_and_transfer_bundle(
    sender_identity: &human_money_core::models::profile::UserIdentity,
    recipient_id: &str,
    amount: &str,
    forwarded_fps: Vec<TransactionFingerprint>,
) -> Vec<u8> {
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let base = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(sender_identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: amount.into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &sender_identity.signing_key,
    )
    .unwrap();
    let holder = derive_holder_key(&base, &sender_identity.signing_key);
    let spent = Transaction::create(
        &base,
        std_def,
        &sender_identity.user_id,
        &sender_identity.signing_key,
        holder,
        recipient_id,
        amount,
        Some(false),
    )
    .unwrap()
    .0;
    create_and_encrypt_bundle(
        sender_identity,
        vec![spent],
        recipient_id,
        None,
        forwarded_fps,
        Vec::new(),
        None,
    )
    .unwrap()
    .0
}

#[test]
fn phase5b_14a_historical_conflict_not_requeued_after_3x_delivery() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-14a";
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
    let std_toml = human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML.clone();
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let standards = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_toml)]);

    // Mint conflict pair from Hacker on same input key
    let base = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.hacker.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.hacker.identity.signing_key,
    )
    .unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let holder = derive_holder_key(&base, &ACTORS.hacker.identity.signing_key);
    let v_bob_1 = Transaction::create(
        &base,
        std_def,
        &ACTORS.hacker.user_id,
        &ACTORS.hacker.identity.signing_key,
        holder.clone(),
        &bob_id,
        "50",
        Some(false),
    )
    .unwrap()
    .0;
    let v_charlie = Transaction::create(
        &base,
        std_def,
        &ACTORS.hacker.user_id,
        &ACTORS.hacker.identity.signing_key,
        holder,
        &ACTORS.charlie.user_id,
        "50",
        Some(false),
    )
    .unwrap()
    .0;

    let b1 = create_and_encrypt_bundle(
        &ACTORS.hacker.identity,
        vec![v_bob_1],
        &bob_id,
        None,
        Vec::new(),
        Vec::new(),
        None,
    )
    .unwrap()
    .0;
    bob.receive_bundle(&b1, &standards, None, Some(pw), false)
        .unwrap();

    // Inject conflicting spend fingerprint from Charlie via incoming bundle #1
    let fp_c = human_money_core::services::conflict_manager::create_fingerprint_for_transaction(
        v_charlie.transactions.last().unwrap(),
        &v_charlie,
    )
    .unwrap();
    let b2 = mint_and_transfer_bundle(&ACTORS.alice.identity, &bob_id, "10", vec![fp_c]);
    bob.receive_bundle(&b2, &standards, None, Some(pw), false)
        .unwrap();

    let dummy_bundle_v = vec![Voucher::default()];
    let w = bob.get_wallet_mut().unwrap();
    assert_eq!(w.active_gossip.quarantine_direct_queue.len(), 1);
    for r in ["did:key:r1", "did:key:r2", "did:key:r3"] {
        let (_fps, q_pairs) = w
            .select_fingerprints_for_bundle(r, &dummy_bundle_v)
            .unwrap();
        assert_eq!(q_pairs.len(), 1);
    }
    assert!(w.active_gossip.quarantine_direct_queue.is_empty());

    // Unrelated honest bundle -> historical conflict must NOT re-enqueue!
    let b3 = mint_and_transfer_bundle(&ACTORS.alice.identity, &bob_id, "15", Vec::new());
    bob.receive_bundle(&b3, &standards, None, Some(pw), false)
        .unwrap();

    bob.with_wallet(|w| {
        assert!(
            w.active_gossip.quarantine_direct_queue.is_empty(),
            "#14a: historical conflict in proof_store must NOT be re-queued after 3x delivery"
        );
    })
    .unwrap();
}

// =========================================================================
// #14b (Core Bugfix): Reject non-RFC3339 deletable_at & purge fallback
// =========================================================================

#[test]
fn phase5b_14b_rejects_non_rfc3339_deletable_at_on_create_and_import() {
    let ds_tag = bs58::encode([11u8; 32]).into_string();
    let eph = bs58::encode([12u8; 32]).into_string();
    let fp1 = fp_with_ts(
        &ds_tag,
        &bs58::encode([1u8; 32]).into_string(),
        &eph,
        "2099-01-01T00:00:00Z",
    );
    let fp2 = fp_with_ts(
        &ds_tag,
        &bs58::encode([2u8; 32]).into_string(),
        &eph,
        "2099-01-01T00:00:00Z",
    );

    let tx1 = Transaction {
        t_id: fp1.t_id,
        prev_hash: ds_tag.clone(),
        t_type: "gossip_soft_placeholder".into(),
        sender_ephemeral_pub: Some(eph.clone()),
        ..Default::default()
    };
    let tx2 = Transaction {
        t_id: fp2.t_id,
        prev_hash: ds_tag.clone(),
        t_type: "gossip_soft_placeholder".into(),
        sender_ephemeral_pub: Some(eph),
        ..Default::default()
    };

    let err_create = create_proof_of_double_spend(
        ACTORS.hacker.user_id.clone(),
        ds_tag.clone(),
        ds_tag.clone(),
        vec![tx1, tx2],
        "unknown".into(),
        &ACTORS.bob.identity,
        false,
    )
    .unwrap_err();
    assert!(
        matches!(err_create, VoucherCoreError::ProofImport(_)),
        "#14b: must reject 'unknown' deletable_at, got {err_create:?}"
    );

    let valid_ts = (Utc::now() + Duration::days(30)).to_rfc3339();
    let mut proof = create_proof_of_double_spend(
        ACTORS.hacker.user_id.clone(),
        ds_tag.clone(),
        ds_tag,
        Vec::new(),
        valid_ts,
        &ACTORS.bob.identity,
        false,
    )
    .unwrap();
    proof.deletable_at = "".into();
    let err_verify = verify_proof_structure(&proof).unwrap_err();
    assert!(
        matches!(err_verify, VoucherCoreError::ProofImport(_)),
        "#14b: verify_proof_structure must reject empty deletable_at, got {err_verify:?}"
    );
}

#[test]
fn phase5b_14b_gossip_witness_proof_purges_after_expiry_and_grace() {
    let mut wallet = setup_in_memory_wallet(&ACTORS.bob);
    let ds_tag = bs58::encode([21u8; 32]).into_string();
    let mut p_expired = create_proof_of_double_spend(
        ACTORS.hacker.user_id.clone(),
        ds_tag.clone(),
        ds_tag,
        Vec::new(),
        "2020-01-01T00:00:00Z".into(),
        &ACTORS.bob.identity,
        false,
    )
    .unwrap();
    p_expired.deletable_at = "unknown".into();
    p_expired.report_timestamp = "2020-01-01T00:00:00Z".into();

    wallet.proof_store.proofs.insert(
        "old-unk".into(),
        ProofStoreEntry {
            proof: p_expired,
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: Default::default(),
        },
    );
    let report = wallet.run_storage_cleanup(None, 0).unwrap();
    assert_eq!(report.archived_items_removed, 1);
    assert!(
        wallet.proof_store.proofs.is_empty(),
        "#14b: corrupted 'unknown' entry with old report_timestamp must purge rather than live forever"
    );
}

// =========================================================================
// #14c: Phase 2 Evicts All foreign_fingerprints Before local_history
// =========================================================================

#[test]
fn phase5b_14c_phase2_evicts_newer_foreign_before_older_local_history() {
    let mut wallet = setup_in_memory_wallet(&ACTORS.bob);
    for i in 0..6u32 {
        let tid = format!("loc-{i}");
        let ts = format!("203{i}-01-01T00:00:00Z");
        wallet
            .known_fingerprints
            .local_history
            .entry("tag-loc".into())
            .or_default()
            .push(fp_with_ts("tag-loc", &tid, "eph-l", &ts));
    }
    for i in 0..6u32 {
        let tid = format!("for-{i}");
        let ts = format!("209{i}-01-01T00:00:00Z");
        wallet
            .known_fingerprints
            .foreign_fingerprints
            .entry("tag-for".into())
            .or_default()
            .push(fp_with_ts("tag-for", &tid, "eph-f", &ts));
    }

    let report = wallet.run_storage_cleanup(Some(4), 2).unwrap();
    assert_eq!(report.limit_based_fingerprints_removed, 2);
    assert_eq!(
        wallet.known_fingerprints.local_history["tag-loc"].len(),
        6,
        "#14c: local_history must not be evicted before foreign"
    );
    let rem_ts: Vec<&str> = wallet.known_fingerprints.foreign_fingerprints["tag-for"]
        .iter()
        .map(|f| f.deletable_at.as_str())
        .collect();
    assert_eq!(
        rem_ts,
        vec![
            "2092-01-01T00:00:00Z",
            "2093-01-01T00:00:00Z",
            "2094-01-01T00:00:00Z",
            "2095-01-01T00:00:00Z",
        ]
    );
}

#[test]
fn phase5b_14c_phase2_never_evicts_local_history_even_above_cap() {
    let seed = || {
        let mut wallet = setup_in_memory_wallet(&ACTORS.bob);
        for i in 0..10u32 {
            let tid = format!("loc-{i}");
            let ts = format!("203{i}-01-01T00:00:00Z");
            wallet
                .known_fingerprints
                .local_history
                .entry("tag-loc".into())
                .or_default()
                .push(fp_with_ts("tag-loc", &tid, "eph-l", &ts));
        }
        for i in 0..3u32 {
            let tid = format!("for-{i}");
            let ts = format!("209{i}-01-01T00:00:00Z");
            wallet
                .known_fingerprints
                .foreign_fingerprints
                .entry("tag-for".into())
                .or_default()
                .push(fp_with_ts("tag-for", &tid, "eph-f", &ts));
        }
        wallet
    };

    // M5: local_history=10 does not starve foreign cap=8 (only 3 foreign exist -> 0 removed).
    let mut w_under = seed();
    let report_under = w_under.run_storage_cleanup(Some(8), 2).unwrap();
    assert_eq!(report_under.limit_based_fingerprints_removed, 0);
    assert_eq!(
        w_under.known_fingerprints.local_history["tag-loc"].len(),
        10
    );

    // When foreign count (3) exceeds decoupled foreign cap (2), 1 oldest foreign is evicted while all 10 local_history survive.
    let mut w_over = seed();
    let report = w_over.run_storage_cleanup(Some(2), 2).unwrap();
    assert_eq!(report.limit_based_fingerprints_removed, 1);
    assert_eq!(
        w_over.known_fingerprints.foreign_fingerprints["tag-for"].len(),
        2
    );
    assert_eq!(w_over.known_fingerprints.local_history["tag-loc"].len(), 10);
}

// =========================================================================
// #18d: Hop Depth Cap, Gate Order, Linear Causality, Single-Pass QC
// =========================================================================

#[test]
fn phase5b_18d_open_and_verify_bundle_rejects_hop_depth_over_256() {
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let mut v = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    let template_tx = Transaction {
        t_type: "transfer".into(),
        ..Default::default()
    };
    // Push MAX_PATH_DEPTH + 1 spend txs (total txs = 258 => hop_depth() == 257 > 256)
    for i in 0..=MAX_PATH_DEPTH {
        let mut tx = template_tx.clone();
        tx.t_id = format!("tx-{i}");
        v.transactions.push(tx);
    }
    assert_eq!(v.hop_depth(), MAX_PATH_DEPTH + 1);
    let bytes = create_and_encrypt_bundle(
        &ACTORS.alice.identity,
        vec![v],
        &ACTORS.bob.user_id,
        None,
        Vec::new(),
        Vec::new(),
        None,
    )
    .unwrap()
    .0;
    let err = bundle_processor::open_and_verify_bundle(&ACTORS.bob.identity, &bytes).unwrap_err();
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(ValidationError::HopLimitExceeded { depth, max })
                if depth == MAX_PATH_DEPTH + 1 && max == MAX_PATH_DEPTH
        ),
        "#18d: expected HopLimitExceeded, got {err:?}"
    );
}

#[test]
fn phase5b_18d_ingress_rejects_offender_before_sidecars() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-18d";
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
    let std_toml = human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML.clone();
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let standards = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_toml)]);

    let v_honest = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "20".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let poisoned_causal = humoco_proto::causal::CausalOutputProof {
        anchor_id: [0; 32],
        slot: [0; 32],
        parent_slot: [0; 32],
        output_branch: 0,
        depth: 0,
        child_lock: [0; 32],
        sender_pubkey: [0; 32],
        receiver_pubkey_hash: [0; 32],
        change_pubkey_hash: None,
        causal_sig: [0; 64],
    };
    let poisoned_map = BTreeMap::from([("nonexistent-tx-id".to_string(), poisoned_causal)]);

    // KnownOffender sender WITH poisoned sidecars must return KnownOffenderTransactionBlocked (NOT sidecar error)
    let ds_tag = bs58::encode([33u8; 32]).into_string();
    let hacker_proof = create_proof_of_double_spend(
        ACTORS.hacker.user_id.clone(),
        ds_tag.clone(),
        ds_tag,
        Vec::new(),
        "2099-01-01T00:00:00Z".into(),
        &ACTORS.bob.identity,
        false,
    )
    .unwrap();
    bob.get_wallet_mut().unwrap().proof_store.proofs.insert(
        hacker_proof.proof_id.clone(),
        ProofStoreEntry {
            proof: hacker_proof,
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: Default::default(),
        },
    );
    let bundle_hacker = create_and_encrypt_bundle_with_causal_outputs(
        &ACTORS.hacker.identity,
        vec![v_honest],
        &bob_id,
        None,
        Vec::new(),
        Vec::new(),
        None,
        poisoned_map,
    )
    .unwrap()
    .0;
    let err_offender = bob
        .receive_bundle(&bundle_hacker, &standards, None, Some(pw), false)
        .unwrap_err();
    assert!(
        matches!(
            err_offender,
            human_money_core::Error::KnownOffenderTransactionBlocked { .. }
        ),
        "#18d: KnownOffender gate must run before sidecar validation, got: {err_offender:?}"
    );
}

#[test]
fn phase5b_18d_checkout_blocks_known_offender_before_sidecars_and_reservations() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-chk";
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
    let keys = [
        SigningKey::from_bytes(&[81; 32]),
        SigningKey::from_bytes(&[82; 32]),
        SigningKey::from_bytes(&[83; 32]),
    ];
    let (_manifest, anchor_id) = make_signed_test_manifest(&keys);
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);

    let v_hack = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.hacker.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "20".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.hacker.identity.signing_key,
    )
    .unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let ds_tag = bs58::encode([44u8; 32]).into_string();
    let proof = create_proof_of_double_spend(
        ACTORS.hacker.user_id.clone(),
        ds_tag.clone(),
        ds_tag,
        Vec::new(),
        "2099-01-01T00:00:00Z".into(),
        &ACTORS.bob.identity,
        false,
    )
    .unwrap();
    bob.get_wallet_mut().unwrap().proof_store.proofs.insert(
        proof.proof_id.clone(),
        ProofStoreEntry {
            proof,
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: Default::default(),
        },
    );
    // Bundle missing AnchorManifest (would error "bundle missing AnchorManifest sidecar" if KnownOffender check doesn't run first)
    let bundle_bytes = create_and_encrypt_bundle(
        &ACTORS.hacker.identity,
        vec![v_hack],
        &bob_id,
        None,
        Vec::new(),
        Vec::new(),
        None,
    )
    .unwrap()
    .0;
    let err = bob
        .begin_checkout_purchase("chk-off", &bundle_bytes, 1_760_000_000_000, Some(pw))
        .unwrap_err();
    assert!(
        matches!(
            err,
            human_money_core::Error::KnownOffenderTransactionBlocked { .. }
        ),
        "#18d: begin_checkout_purchase must block KnownOffender before manifest/sidecar errors, got: {err:?}"
    );
    bob.with_wallet(|w| assert!(w.profile.l2_checkout_purchases.is_empty()))
        .unwrap();
}

#[test]
fn phase5b_18d_qc_merge_rejects_tampered_sig_and_merges_valid_once() {
    let keys = [
        SigningKey::from_bytes(&[61; 32]),
        SigningKey::from_bytes(&[62; 32]),
        SigningKey::from_bytes(&[63; 32]),
    ];
    let (manifest, anchor_id) = make_signed_test_manifest(&keys);
    let slot = derive_slot(&anchor_id, &[5u8; 32]);
    let child_lock = [6u8; 32];
    let eh = [7u8; 32];
    let nonce = [8u8; 32];

    let mk = |sk: &SigningKey, bad_sig: bool| {
        let lp = sk.verifying_key().to_bytes();
        let mut r = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: lp,
            bucket: derive_bucket(&anchor_id, &lp),
            slot,
            child_lock,
            entry_hash: eh,
            retain_until_quarter: manifest.retain_until_quarter,
            manifest_revision: 1,
            write_seq: 1,
            bucket_head: [9u8; 32],
            recipient_nonce: nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        if bad_sig {
            r.sig[0] ^= 0xFF;
        }
        r
    };
    let mut target = Vec::new();
    let bad_qc = humoco_proto::QuorumCertificate {
        slot,
        child_lock,
        receipts: vec![mk(&keys[0], true), mk(&keys[1], false)],
    };
    let changed_bad = merge_existing_quorum_certificates(
        &mut target,
        &[bad_qc],
        &manifest,
        &anchor_id,
        Some(&HashSet::from([slot])),
        8,
    )
    .unwrap();
    assert!(
        !changed_bad && target.is_empty(),
        "tampered sig QC must be rejected"
    );

    let good_qc = humoco_proto::QuorumCertificate {
        slot,
        child_lock,
        receipts: vec![mk(&keys[0], false), mk(&keys[1], false)],
    };
    let changed_good = merge_existing_quorum_certificates(
        &mut target,
        &[good_qc],
        &manifest,
        &anchor_id,
        Some(&HashSet::from([slot])),
        8,
    )
    .unwrap();
    assert!(changed_good && target.len() == 1);
}

#[test]
fn phase5b_18c1_resolve_last_tx_spendable_amount_public_stealth_split() {
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;

    let base = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    let holder = derive_holder_key(&base, &alice.signing_key);
    let (split_v, secrets) = Transaction::create(
        &base,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        holder,
        &bob.user_id,
        "40",
        Some(true),
    )
    .unwrap();
    let _ = secrets;

    let mut w_alice = setup_in_memory_wallet(alice);
    let mut w_bob = setup_in_memory_wallet(bob);
    w_alice.add_voucher_instance(
        "alice-exp-change".into(),
        split_v.clone(),
        human_money_core::wallet::instance::VoucherStatus::Expired,
    );
    w_bob.add_voucher_instance(
        "bob-exp-recv".into(),
        split_v.clone(),
        human_money_core::wallet::instance::VoucherStatus::Expired,
    );

    assert_eq!(
        w_alice.list_vouchers(None, None, None, None)[0].current_amount,
        "0"
    );
    assert_eq!(
        w_bob.list_vouchers(None, None, None, None)[0].current_amount,
        "0"
    );

    assert_eq!(
        w_alice
            .resolve_last_tx_spendable_amount(Some(alice), &split_v)
            .as_deref(),
        Some("60.00"),
        "#18c-1: public resolve_last_tx_spendable_amount must resolve stealth change 60.00"
    );
    assert_eq!(
        w_bob
            .resolve_last_tx_spendable_amount(Some(bob), &split_v)
            .as_deref(),
        Some("40.00"),
        "#18c-1: public resolve_last_tx_spendable_amount must resolve stealth receiver 40.00"
    );
}

#[test]
fn phase5b_14b_default_archive_grace_period_is_one_year_and_import_clamps_deletable_at() {
    assert_eq!(
        human_money_core::app_service::DEFAULT_ARCHIVE_GRACE_PERIOD_YEARS,
        1,
        "#14b: default archive grace period must be 1 year"
    );

    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let hacker = &ACTORS.hacker.identity;
    let dir = TempDir::new().unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Grace1Y", "pw-1y");
    let now = Utc::now();
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);

    let build_extractable_proof = |bad_deletable_at: &str| {
        let base = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(hacker.user_id.clone()),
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
            &hacker.signing_key,
        )
        .unwrap();
        let holder = derive_holder_key(&base, &hacker.signing_key);
        let (v1, _) = base
            .create_transfer_transaction(
                std_def,
                &hacker.user_id,
                &hacker.signing_key,
                holder.clone(),
                &bob.user_id,
                "50.00",
                None,
            )
            .unwrap();
        let (v2, _) = base
            .create_transfer_transaction(
                std_def,
                &hacker.user_id,
                &hacker.signing_key,
                holder.clone(),
                &charlie.user_id,
                "50.00",
                None,
            )
            .unwrap();
        let tx1 = v1.transactions.last().unwrap().clone();
        let tx2 = v2.transactions.last().unwrap().clone();
        let fork = base.transactions[0].t_id.clone();
        let eph_b58 = bs58::encode(holder.verifying_key().to_bytes()).into_string();
        let ds_tag = human_money_core::services::crypto::get_ds_tag(&fork, &eph_b58).unwrap();
        let fp1 = human_money_core::services::conflict_manager::create_fingerprint_for_transaction(
            &tx1, &v1,
        )
        .unwrap();
        let fp2 = human_money_core::services::conflict_manager::create_fingerprint_for_transaction(
            &tx2, &v2,
        )
        .unwrap();
        let mut p = create_proof_of_double_spend(
            hacker.user_id.clone(),
            fork,
            ds_tag,
            vec![tx1, tx2],
            base.valid_until,
            bob,
            false,
        )
        .unwrap();
        p.fingerprints = vec![fp1, fp2];
        human_money_core::services::conflict_manager::resign_proof_of_double_spend(&mut p, bob)
            .unwrap();
        // Tamper unsigned deletable_at directly after creation
        p.deletable_at = bad_deletable_at.to_string();
        p
    };

    // 1. Offender self-erasure attempt via 1970-01-01 must clamp up to >= now + 180d.
    let past_proof = build_extractable_proof("1970-01-01T00:00:00Z");
    let past_id = past_proof.proof_id.clone();
    app.import_proof(past_proof, Some("pw-1y")).unwrap();
    let stored_past = app
        .with_wallet(|w| w.proof_store.proofs[&past_id].proof.deletable_at.clone())
        .unwrap();
    let past_dt = chrono::DateTime::parse_from_rfc3339(&stored_past)
        .unwrap()
        .with_timezone(&Utc);
    assert!(
        past_dt
            >= now
                + Duration::days(
                    human_money_core::services::conflict_manager::WITNESS_PROOF_RETENTION_DAYS - 1
                )
            && past_dt <= now + Duration::days(3651),
        "#14b: 1970 deletable_at must clamp to [now+5y, now+10y], got {stored_past}"
    );

    // 2. Immortal spam attempt via 9999-12-31 must clamp down to <= now + 10y.
    let future_proof = build_extractable_proof("9999-12-31T23:59:59Z");
    let future_id = future_proof.proof_id.clone();
    app.import_proof(future_proof, Some("pw-1y")).unwrap();
    let stored_future = app
        .with_wallet(|w| w.proof_store.proofs[&future_id].proof.deletable_at.clone())
        .unwrap();
    let future_dt = chrono::DateTime::parse_from_rfc3339(&stored_future)
        .unwrap()
        .with_timezone(&Utc);
    assert!(
        future_dt <= now + Duration::days(3651)
            && future_dt
                >= now
                    + Duration::days(
                        human_money_core::services::conflict_manager::WITNESS_PROOF_RETENTION_DAYS
                            - 1
                    ),
        "#14b: 9999 deletable_at must clamp to [now+5y, now+10y], got {stored_future}"
    );
}

#[test]
fn p5b_14b_foreign_proof_replay_does_not_extend_deletable_at_and_hits_fast_path() {
    struct MockTimeReset;
    impl Drop for MockTimeReset {
        fn drop(&mut self) {
            human_money_core::services::utils::set_mock_time(None);
        }
    }
    let _reset = MockTimeReset;
    human_money_core::set_signature_bypass(false);

    let dir = TempDir::new().unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceReplay", "pw-r");
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let hacker = &ACTORS.hacker.identity;
    let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);

    let t0 = Utc::now();
    human_money_core::services::utils::set_mock_time(Some(
        (t0 - Duration::seconds(2)).to_rfc3339_opts(chrono::SecondsFormat::Micros, true),
    ));

    let base = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(hacker.user_id.clone()),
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
        &hacker.signing_key,
    )
    .unwrap();
    human_money_core::services::utils::set_mock_time(Some(
        t0.to_rfc3339_opts(chrono::SecondsFormat::Micros, true),
    ));
    let holder = derive_holder_key(&base, &hacker.signing_key);
    let (v1, _) = base
        .create_transfer_transaction(
            std_def,
            &hacker.user_id,
            &hacker.signing_key,
            holder.clone(),
            &bob.user_id,
            "50.00",
            None,
        )
        .unwrap();
    let (v2, _) = base
        .create_transfer_transaction(
            std_def,
            &hacker.user_id,
            &hacker.signing_key,
            holder.clone(),
            &charlie.user_id,
            "50.00",
            None,
        )
        .unwrap();
    let tx1 = v1.transactions.last().unwrap().clone();
    let tx2 = v2.transactions.last().unwrap().clone();
    let fork = base.transactions[0].t_id.clone();
    let eph_b58 = bs58::encode(holder.verifying_key().to_bytes()).into_string();
    let ds_tag = human_money_core::services::crypto::get_ds_tag(&fork, &eph_b58).unwrap();
    let fp1 =
        human_money_core::services::conflict_manager::create_fingerprint_for_transaction(&tx1, &v1)
            .unwrap();
    let fp2 =
        human_money_core::services::conflict_manager::create_fingerprint_for_transaction(&tx2, &v2)
            .unwrap();
    let mut proof = create_proof_of_double_spend(
        hacker.user_id.clone(),
        fork,
        ds_tag,
        vec![tx1, tx2],
        base.valid_until,
        bob,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fp1, fp2];
    human_money_core::services::conflict_manager::resign_proof_of_double_spend(&mut proof, bob)
        .unwrap();
    proof.deletable_at = "1970-01-01T00:00:00Z".to_string();
    let proof_id = proof.proof_id.clone();

    let first = app
        .import_proof_with_trust_check(proof.clone(), |_| false, Some("pw-r"))
        .unwrap();
    assert!(!first.already_known);
    let del_initial = app
        .with_wallet(|w| w.proof_store.proofs[&proof_id].proof.deletable_at.clone())
        .unwrap();

    // Advance wall clock by +30d and replay exact same foreign proof:
    // deletable_at must stay pinned to del_initial and fast-path must trigger.
    let t1 = t0 + Duration::days(30);
    human_money_core::services::utils::set_mock_time(Some(
        t1.to_rfc3339_opts(chrono::SecondsFormat::Micros, true),
    ));
    let second = app
        .import_proof_with_trust_check(proof, |_| false, Some("pw-r"))
        .unwrap();
    assert!(
        second.already_known,
        "re-importing unchanged foreign proof must hit fast-path already_known=true"
    );
    let del_after = app
        .with_wallet(|w| w.proof_store.proofs[&proof_id].proof.deletable_at.clone())
        .unwrap();
    assert_eq!(
        del_after, del_initial,
        "re-importing foreign proof must not slide deletable_at forward"
    );
}
