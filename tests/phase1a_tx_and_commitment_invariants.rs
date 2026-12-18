//! Fail-First Regression Tests for Block C1 Phase 1A (`#1`, `#2`).
//!
//! 1. `#1` (Option 1A): `tx[i].prev_hash == tx[i - 1].t_id` for all `i >= 1` (`init_tx.prev_hash`
//!    and `creator_sig` unchanged), eliminating signature/guard malleability evasion on `ds_tag` and
//!    L2 slot derivation while preserving `FROZEN_VOUCHER_V1_JSON`.
//! 2. `#2` (Option 2A): Strict `commitment_c` binding across local ingress, proof verification,
//!    pure-gossip collision detection, spend guards, and dedup without changing `get_ds_tag`.

use chrono::{Duration, Utc};
use curve25519_dalek::constants::ED25519_BASEPOINT_POINT;
use ed25519_dalek::SigningKey;
use human_money_core::VoucherStatus;
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::models::conflict::{
    ConflictRole, ForkKey, KnownFingerprints, OfflineGossipCache, OwnFingerprints,
    ProofOfDoubleSpend, ProofStore, TransactionFingerprint,
};
use human_money_core::models::profile::{
    PublicProfile, TransactionBundleHeader, TransactionDirection,
};
use human_money_core::models::voucher::{
    NewVoucherData, Transaction, TrapData, ValueDefinition, Voucher,
};
use human_money_core::services::conflict_manager::{
    ForeignGossipOutcome, check_for_double_spend, create_fingerprint_for_transaction,
    derive_proof_id, insert_foreign_gossip_trace, verify_fingerprint_signature,
    verify_proof_structure,
};
use human_money_core::services::crypto::{
    EphemeralKey, decode_bs58_fixed, derive_owned_ephemeral_key, ed25519_pk_to_curve_point,
    get_hash, get_secret_scalar,
};
use human_money_core::services::l2_causality::{VoucherCausalIndex, create_output_proof};
use human_money_core::services::l2_gateway::{
    calculate_l2_payload_hash_raw, extract_layer2_voucher_id,
};
use human_money_core::services::trap_manager::{
    extract_sst_v5_identity, generate_sst_v5_proof_with_rng, pedersen_generator_b,
};
use human_money_core::services::utils::to_canonical_json;
use human_money_core::services::voucher_validation::validate_voucher_against_standard;
use human_money_core::test_utils::{
    ACTORS, create_transaction_with_auto_decrypt, derive_holder_key, resign_transaction_ext,
    setup_in_memory_wallet, setup_voucher_with_one_tx,
};
use humoco_proto::derive_slot;

fn derive_commit_signing_scalar(
    eph: &EphemeralKey,
    owner: &SigningKey,
) -> curve25519_dalek::scalar::Scalar {
    get_secret_scalar(owner) + *eph.blinding_scalar().unwrap()
}

#[allow(clippy::too_many_arguments)]
fn craft_resplit_fingerprint(
    base_tx: &Transaction,
    base_eph: &EphemeralKey,
    real_owner: &SigningKey,
    dummy_id_seed: u8,
    fake_t_id_seed: u8,
    override_t_id: Option<&str>,
    l2_vid: &str,
    encrypted_timestamp: u128,
) -> TransactionFingerprint {
    let dummy_sk = SigningKey::from_bytes(&[dummy_id_seed; 32]);
    let x_prime = get_secret_scalar(&dummy_sk);
    let e_scalar = derive_commit_signing_scalar(base_eph, real_owner);
    let h_prime = e_scalar - x_prime;
    let e_point = e_scalar * ED25519_BASEPOINT_POINT;
    let c_point = x_prime * ED25519_BASEPOINT_POINT + h_prime * pedersen_generator_b();

    let ds_tag = base_tx.trap_data.as_ref().unwrap().ds_tag.clone();
    let fake_t_id = override_t_id
        .map(ToOwned::to_owned)
        .unwrap_or_else(|| bs58::encode([fake_t_id_seed; 32]).into_string());
    let pg_hash = get_hash([fake_t_id_seed; 16]);
    let rng32 = [dummy_id_seed.wrapping_add(7); 32];
    let td = generate_sst_v5_proof_with_rng(
        &dummy_sk, &h_prime, &e_point, &c_point, &ds_tag, &fake_t_id, &pg_hash, &rng32,
    )
    .unwrap();

    let t_id_bytes = decode_bs58_fixed::<32>(&fake_t_id, "t_id").unwrap();
    let eph_pub_bytes = base_eph.verifying_key().to_bytes();
    let payload_hash = calculate_l2_payload_hash_raw(
        l2_vid,
        &ds_tag,
        &t_id_bytes,
        &eph_pub_bytes,
        &td.commitment_c,
        &td.trap_p,
        &td.sigma_c,
        &td.sigma_z_x,
        &td.sigma_z_h,
        encrypted_timestamp,
        None,
        &pg_hash,
        false,
    );
    let sig = base_eph.sign(&payload_hash);

    let fp = TransactionFingerprint {
        ds_tag,
        t_id: fake_t_id,
        encrypted_timestamp,
        layer2_signature: bs58::encode(sig.to_bytes()).into_string(),
        sender_ephemeral_pub: bs58::encode(eph_pub_bytes).into_string(),
        commitment_c: td.commitment_c,
        trap_p: td.trap_p,
        sigma_c: td.sigma_c,
        sigma_z_x: td.sigma_z_x,
        sigma_z_h: td.sigma_z_h,
        voucher_hop_binding: l2_vid.to_string(),
        deletable_at: (Utc::now() + Duration::days(180)).to_rfc3339(),
        privacy_guard_hash: pg_hash,
        non_redeemable_test_voucher: false,
    };
    assert!(verify_fingerprint_signature(&fp));
    fp
}

fn fp_to_placeholder(prev_hash: &str, fp: &TransactionFingerprint) -> Transaction {
    Transaction {
        t_id: fp.t_id.clone(),
        t_type: "gossip_soft_placeholder".into(),
        prev_hash: prev_hash.to_string(),
        amount: "0.00 (Gossip)".into(),
        sender_ephemeral_pub: Some(fp.sender_ephemeral_pub.clone()),
        layer2_signature: Some(fp.layer2_signature.clone()),
        trap_data: Some(TrapData {
            ds_tag: fp.ds_tag.clone(),
            commitment_c: fp.commitment_c.clone(),
            trap_p: fp.trap_p.clone(),
            sigma_c: fp.sigma_c.clone(),
            sigma_z_x: fp.sigma_z_x.clone(),
            sigma_z_h: fp.sigma_z_h.clone(),
        }),
        t_time: fp.encrypted_timestamp.to_string(),
        ..Default::default()
    }
}

fn build_signed_proof(
    offender_id: &str,
    fork_prev: &str,
    fps: Vec<TransactionFingerprint>,
    txs: Vec<Transaction>,
) -> ProofOfDoubleSpend {
    let reporter = &ACTORS.charlie;
    let ds_tag = fps[0].ds_tag.clone();
    let proof_id = derive_proof_id(
        offender_id,
        &ds_tag,
        &fps[0].sender_ephemeral_pub,
        &fps[0].commitment_c,
        false,
    )
    .unwrap();
    let mut proof = ProofOfDoubleSpend {
        schema_version: human_money_core::models::conflict::CURRENT_PROOF_SCHEMA_VERSION,
        fingerprints: fps,
        relay_evidence: None,
        proof_id,
        offender_id: offender_id.to_string(),
        fork_point_prev_hash: fork_prev.to_string(),
        ds_tag,
        conflicting_transactions: txs,
        deletable_at: (Utc::now() + Duration::days(90)).to_rfc3339(),
        reporter_id: reporter.user_id.clone(),
        report_timestamp: Utc::now().to_rfc3339(),
        reporter_signature: String::new(),
        affected_voucher_name: None,
        voucher_standard_uuid: None,
        resolutions: None,
        non_redeemable_test_voucher: false,
    };
    human_money_core::services::conflict_manager::resign_proof_of_double_spend(
        &mut proof,
        &reporter.identity,
    )
    .unwrap();
    proof
}

#[test]
fn malleated_tx_with_same_tid_produces_identical_child_prev_hash_and_colliding_ds_tag() {
    let (std_def, _, alice, bob, v1a, secrets1) = setup_voucher_with_one_tx();
    let r_seed1 = decode_bs58_fixed::<32>(&secrets1.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&bob.signing_key, &r_seed1).unwrap();
    let l2_vid = extract_layer2_voucher_id(&v1a).unwrap();

    // Clone v1a -> v1b and malleate excluded signature fields on tx[1] so t_id stays identical.
    let mut v1b = v1a.clone();
    let holder_eph = derive_holder_key(&v1a, &alice.signing_key);
    v1b.transactions[1] = resign_transaction_ext(
        v1b.transactions[1].clone(),
        &alice.signing_key,
        &l2_vid,
        Some(&holder_eph),
    );
    assert_eq!(v1a.transactions[1].t_id, v1b.transactions[1].t_id);
    validate_voucher_against_standard(&v1a, std_def).unwrap();
    validate_voucher_against_standard(&v1b, std_def).unwrap();

    let (v2a, _) = create_transaction_with_auto_decrypt(
        &v1a,
        std_def,
        &bob.user_id,
        &bob.signing_key,
        derive_owned_ephemeral_key(&bob.signing_key, &r_seed1).unwrap(),
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "20.00",
    )
    .unwrap();
    let (v2b, _) = create_transaction_with_auto_decrypt(
        &v1b,
        std_def,
        &bob.user_id,
        &bob.signing_key,
        bob_eph,
        &ACTORS.david.user_id,
        &ACTORS.david.signing_key,
        "20.00",
    )
    .unwrap();

    let tx2a = &v2a.transactions[2];
    let tx2b = &v2b.transactions[2];
    assert_eq!(
        tx2a.prev_hash, v1a.transactions[1].t_id,
        "#1 Option 1A: child prev_hash MUST equal parent t_id"
    );
    assert_eq!(tx2a.prev_hash, tx2b.prev_hash);
    assert_eq!(
        tx2a.trap_data.as_ref().unwrap().ds_tag,
        tx2b.trap_data.as_ref().unwrap().ds_tag
    );
    let ds_bytes = decode_bs58_fixed::<32>(&tx2a.trap_data.as_ref().unwrap().ds_tag, "ds").unwrap();
    let ds_bytes_b =
        decode_bs58_fixed::<32>(&tx2b.trap_data.as_ref().unwrap().ds_tag, "ds").unwrap();
    assert_eq!(
        derive_slot(&[7u8; 32], &ds_bytes),
        derive_slot(&[7u8; 32], &ds_bytes_b)
    );

    let fp_a = create_fingerprint_for_transaction(tx2a, &v2a).unwrap();
    let fp_b = create_fingerprint_for_transaction(tx2b, &v2b).unwrap();
    let fk = ForkKey::from_fingerprint(&fp_a);
    let mut known = KnownFingerprints::default();
    known
        .local_history
        .insert(fp_a.ds_tag.clone(), vec![fp_a.clone(), fp_b.clone()]);
    let chk = check_for_double_spend(
        &OwnFingerprints::default(),
        &known,
        &ProofStore::default(),
        &OfflineGossipCache::default(),
    );
    assert!(chk.verifiable_conflicts.contains_key(&fk));
    let expected_pt = ed25519_pk_to_curve_point(&bob.signing_key.verifying_key()).unwrap();
    assert_eq!(extract_sst_v5_identity(&fp_a, &fp_b).unwrap(), expected_pt);
}

#[test]
fn l2_causality_and_reconciliation_use_tid_as_prev_hash() {
    let (std_def, std_hash) = (
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
    );
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let v0_l2 = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P4Y".into()),
            layer2_anchor: Some([9u8; 32]),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    let init_eph = derive_holder_key(&v0_l2, &alice.signing_key);
    let (v1_l2, secrets1) = v0_l2
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            &init_eph,
            &bob.user_id,
            "40.00",
            None,
        )
        .unwrap();
    let r_seed1 = decode_bs58_fixed::<32>(&secrets1.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&bob.signing_key, &r_seed1).unwrap();

    let (v2, _) = create_transaction_with_auto_decrypt(
        &v1_l2,
        std_def,
        &bob.user_id,
        &bob.signing_key,
        bob_eph,
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "10.00",
    )
    .unwrap();
    assert_eq!(v2.transactions[2].prev_hash, v2.transactions[1].t_id);
    assert!(VoucherCausalIndex::new(&v2).is_ok());
    let bob_eph2 = derive_owned_ephemeral_key(&bob.signing_key, &r_seed1).unwrap();
    assert!(create_output_proof(&v2, &bob_eph2).is_ok());

    let mut v2_legacy = v2.clone();
    v2_legacy.transactions[2].prev_hash = get_hash(to_canonical_json(&v2.transactions[1]).unwrap());
    let bob_eph3 = derive_owned_ephemeral_key(&bob.signing_key, &r_seed1).unwrap();
    let l2_vid = extract_layer2_voucher_id(&v2_legacy).unwrap();
    v2_legacy.transactions[2] = resign_transaction_ext(
        v2_legacy.transactions[2].clone(),
        &bob.signing_key,
        &l2_vid,
        Some(&bob_eph3),
    );
    let val_err = validate_voucher_against_standard(&v2_legacy, std_def).unwrap_err();
    assert!(
        matches!(
            val_err,
            VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
        ),
        "expected InvalidTransaction for legacy prev_hash, got: {val_err:?}"
    );
    let caus_err = create_output_proof(&v2_legacy, &bob_eph3).err().unwrap();
    assert!(
        matches!(
            caus_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
        ),
        "expected SecurityViolation from VoucherCausalIndex, got: {caus_err:?}"
    );
}

#[test]
fn resplit_commitment_gossip_cannot_quarantine_or_evade_trap() {
    let (std_def, _, _a, b, v1, sec) = setup_voucher_with_one_tx();
    let bob_seed = decode_bs58_fixed::<32>(&sec.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap();
    let (v2, _) = create_transaction_with_auto_decrypt(
        &v1,
        std_def,
        &b.user_id,
        &b.signing_key,
        derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap(),
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "20.00",
    )
    .unwrap();
    let mut charlie_wallet = setup_in_memory_wallet(&ACTORS.charlie);
    charlie_wallet.add_voucher_instance("v2-charlie".into(), v2.clone(), VoucherStatus::Active);

    let fp_fake = craft_resplit_fingerprint(
        &v2.transactions[2],
        &bob_eph,
        &b.signing_key,
        99,
        88,
        None,
        &extract_layer2_voucher_id(&v2).unwrap(),
        1,
    );
    let real_fp = create_fingerprint_for_transaction(&v2.transactions[2], &v2).unwrap();
    assert_ne!(fp_fake.commitment_c, real_fp.commitment_c);

    let header = TransactionBundleHeader {
        bundle_id: "b-resplit".into(),
        sender_id: b.user_id.clone(),
        recipient_id: ACTORS.charlie.user_id.clone(),
        voucher_ids: vec![v2.voucher_id.clone()],
        timestamp: Utc::now().to_rfc3339(),
        notes: None,
        sender_signature: String::new(),
        direction: TransactionDirection::Received,
        sender_profile_name: None,
        max_valid_until: None,
    };
    charlie_wallet
        .process_received_fingerprints(&header, std::slice::from_ref(&v2), &[fp_fake], &[])
        .unwrap();
    assert!(
        charlie_wallet.gossip_cache.foreign_traces.is_empty(),
        "#2: mismatched C_dummy gossip MUST be rejected at ingress"
    );
    assert_eq!(
        charlie_wallet.voucher_store.vouchers["v2-charlie"].status,
        VoucherStatus::Active,
        "#2: backdated re-split gossip MUST NOT quarantine Charlie's honest voucher"
    );
}

#[test]
fn resplit_same_dummy_commitment_proof_rejected_locally_and_isolated_on_prearrival() {
    let (std_def, _, _a, b, v1, sec) = setup_voucher_with_one_tx();
    let bob_seed = decode_bs58_fixed::<32>(&sec.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap();
    let (v2, _) = create_transaction_with_auto_decrypt(
        &v1,
        std_def,
        &b.user_id,
        &b.signing_key,
        derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap(),
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "20.00",
    )
    .unwrap();
    let l2_vid = extract_layer2_voucher_id(&v2).unwrap();
    let fp1 = craft_resplit_fingerprint(
        &v2.transactions[2],
        &bob_eph,
        &b.signing_key,
        99,
        71,
        None,
        &l2_vid,
        1,
    );
    let fp2 = craft_resplit_fingerprint(
        &v2.transactions[2],
        &bob_eph,
        &b.signing_key,
        99,
        72,
        None,
        &l2_vid,
        2,
    );
    let dummy_sk = SigningKey::from_bytes(&[99u8; 32]);
    let dummy_did = format!(
        "did:key:z{}",
        bs58::encode([&[0xed, 0x01][..], dummy_sk.verifying_key().as_bytes()].concat())
            .into_string()
    );
    let ph = &v2.transactions[2].prev_hash;
    let proof = build_signed_proof(
        &dummy_did,
        ph,
        vec![fp1.clone(), fp2.clone()],
        vec![fp_to_placeholder(ph, &fp1), fp_to_placeholder(ph, &fp2)],
    );

    let mut holder_wallet = setup_in_memory_wallet(&ACTORS.charlie);
    holder_wallet.add_voucher_instance("v2-holder".into(), v2.clone(), VoucherStatus::Active);
    let err = holder_wallet
        .import_proof(proof.clone(), &ACTORS.charlie.identity)
        .unwrap_err();
    assert!(
        matches!(err, VoucherCoreError::ProofImport(_)),
        "#2: local holder must reject C_dummy proof with ProofImport error, got: {err:?}"
    );

    let mut david_wallet = setup_in_memory_wallet(&ACTORS.david);
    david_wallet
        .import_proof(proof.clone(), &ACTORS.david.identity)
        .unwrap();
    assert_eq!(
        david_wallet.proof_store.proofs[&proof.proof_id].conflict_role,
        ConflictRole::Witness
    );
    david_wallet.add_voucher_instance("v2-david".into(), v2.clone(), VoucherStatus::Active);
    assert!(
        david_wallet.assert_no_upstream_conflict(&v2).is_ok(),
        "#2: pre-arrival C_dummy proof MUST NOT block honest v2(C_real)"
    );
    assert_eq!(
        david_wallet.get_proof_id_for_voucher("v2-david"),
        None,
        "#2: pre-arrival C_dummy proof MUST NOT link to honest v2(C_real)"
    );
}

#[test]
fn pure_gossip_witness_rejects_mismatched_commitment_pair_and_extracts_matching_pair() {
    let (std_def, _, _a, b, v1, sec) = setup_voucher_with_one_tx();
    let bob_seed = decode_bs58_fixed::<32>(&sec.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap();
    let (v2a, _) = create_transaction_with_auto_decrypt(
        &v1,
        std_def,
        &b.user_id,
        &b.signing_key,
        derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap(),
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "20.00",
    )
    .unwrap();
    let (v2b, _) = create_transaction_with_auto_decrypt(
        &v1,
        std_def,
        &b.user_id,
        &b.signing_key,
        derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap(),
        &ACTORS.david.user_id,
        &ACTORS.david.signing_key,
        "20.00",
    )
    .unwrap();
    let l2_vid = extract_layer2_voucher_id(&v2a).unwrap();
    let fp_real_a = create_fingerprint_for_transaction(&v2a.transactions[2], &v2a).unwrap();
    let fp_real_b = create_fingerprint_for_transaction(&v2b.transactions[2], &v2b).unwrap();
    let fp_dummy = craft_resplit_fingerprint(
        &v2a.transactions[2],
        &bob_eph,
        &b.signing_key,
        99,
        77,
        None,
        &l2_vid,
        1,
    );
    assert_ne!(fp_real_a.commitment_c, fp_dummy.commitment_c);

    let mut gossip_mixed = OfflineGossipCache::default();
    gossip_mixed.foreign_traces.push(fp_real_a.clone());
    gossip_mixed.foreign_traces.push(fp_dummy.clone());
    let chk_mixed = check_for_double_spend(
        &OwnFingerprints::default(),
        &KnownFingerprints::default(),
        &ProofStore::default(),
        &gossip_mixed,
    );
    assert!(
        chk_mixed.verifiable_conflicts.is_empty(),
        "#2: mismatched commitment pair must NOT collide in check_for_double_spend"
    );

    let ph = &v2a.transactions[2].prev_hash;
    let mixed_proof = build_signed_proof(
        &format!("ephemeral:{}", fp_real_a.sender_ephemeral_pub),
        ph,
        vec![fp_real_a.clone(), fp_dummy.clone()],
        vec![
            fp_to_placeholder(ph, &fp_real_a),
            fp_to_placeholder(ph, &fp_dummy),
        ],
    );
    let err = verify_proof_structure(&mixed_proof).unwrap_err();
    assert!(matches!(err, VoucherCoreError::ProofImport(_)));

    let fk_real = ForkKey::from_fingerprint(&fp_real_a);
    let mut known_real = KnownFingerprints::default();
    known_real
        .local_history
        .insert(fp_real_a.ds_tag.clone(), vec![fp_real_a.clone()]);
    let mut gossip_real = OfflineGossipCache::default();
    gossip_real.foreign_traces.push(fp_real_b.clone());
    let chk_real = check_for_double_spend(
        &OwnFingerprints::default(),
        &known_real,
        &ProofStore::default(),
        &gossip_real,
    );
    assert!(chk_real.verifiable_conflicts.contains_key(&fk_real));
    let expected_pt = ed25519_pk_to_curve_point(&b.signing_key.verifying_key()).unwrap();
    assert_eq!(
        extract_sst_v5_identity(&fp_real_a, &fp_real_b).unwrap(),
        expected_pt
    );
}

#[test]
fn resplit_cannot_shadow_real_fingerprint_during_dedup() {
    let (std_def, _, _a, b, v1, sec) = setup_voucher_with_one_tx();
    let bob_seed = decode_bs58_fixed::<32>(&sec.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap();
    let (v2, _) = create_transaction_with_auto_decrypt(
        &v1,
        std_def,
        &b.user_id,
        &b.signing_key,
        derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap(),
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "20.00",
    )
    .unwrap();
    let l2_vid = extract_layer2_voucher_id(&v2).unwrap();
    let fp_real = create_fingerprint_for_transaction(&v2.transactions[2], &v2).unwrap();
    let fp_diff_c = craft_resplit_fingerprint(
        &v2.transactions[2],
        &bob_eph,
        &b.signing_key,
        99,
        55,
        Some(&fp_real.t_id),
        &l2_vid,
        1,
    );

    let mut gossip = OfflineGossipCache::default();
    assert_eq!(
        insert_foreign_gossip_trace(&mut gossip, fp_real),
        ForeignGossipOutcome::Inserted
    );
    assert_eq!(
        insert_foreign_gossip_trace(&mut gossip, fp_diff_c),
        ForeignGossipOutcome::Inserted,
        "#2: ForkKey must NOT drop distinct-commitment variant as duplicate"
    );
    assert_eq!(gossip.foreign_traces.len(), 2);
}

#[test]
fn merge_proof_of_double_spend_rejects_mismatched_commitment_c() {
    let (std_def, _, _a, b, v1, sec) = setup_voucher_with_one_tx();
    let bob_seed = decode_bs58_fixed::<32>(&sec.recipient_seed, "r_seed").unwrap();
    let bob_eph = derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap();
    let (v2a, _) = create_transaction_with_auto_decrypt(
        &v1,
        std_def,
        &b.user_id,
        &b.signing_key,
        derive_owned_ephemeral_key(&b.signing_key, &bob_seed).unwrap(),
        &ACTORS.charlie.user_id,
        &ACTORS.charlie.signing_key,
        "20.00",
    )
    .unwrap();
    let l2_vid = extract_layer2_voucher_id(&v2a).unwrap();
    let fp_a = create_fingerprint_for_transaction(&v2a.transactions[2], &v2a).unwrap();
    let fp_b = craft_resplit_fingerprint(
        &v2a.transactions[2],
        &bob_eph,
        &b.signing_key,
        42,
        10,
        None,
        &l2_vid,
        2,
    );
    let tx_a = fp_to_placeholder(&fp_a.ds_tag, &fp_a);
    let tx_b = fp_to_placeholder(&fp_b.ds_tag, &fp_b);

    let mut existing = human_money_core::services::conflict_manager::create_proof_of_double_spend(
        format!("ephemeral:{}", fp_a.sender_ephemeral_pub),
        fp_a.ds_tag.clone(),
        fp_a.ds_tag.clone(),
        vec![tx_a],
        v2a.valid_until.clone(),
        &ACTORS.charlie.identity,
        false,
    )
    .unwrap();
    existing.fingerprints = vec![fp_a.clone()];

    let mut incoming = human_money_core::services::conflict_manager::create_proof_of_double_spend(
        format!("ephemeral:{}", fp_b.sender_ephemeral_pub),
        fp_b.ds_tag.clone(),
        fp_b.ds_tag.clone(),
        vec![tx_b],
        v2a.valid_until.clone(),
        &ACTORS.charlie.identity,
        false,
    )
    .unwrap();
    incoming.fingerprints = vec![fp_b];

    assert_ne!(
        existing.proof_id, incoming.proof_id,
        "#4: distinct commitment_c on same ds_tag must produce distinct proof_ids"
    );
    let id_mismatch = human_money_core::services::conflict_manager::merge_proof_of_double_spend(
        &mut existing,
        incoming.clone(),
        &std::collections::HashSet::new(),
        None,
        None,
    )
    .unwrap_err();
    assert!(
        matches!(id_mismatch, VoucherCoreError::ProofImport(_)),
        "expected ProofImport on differing proof_id, got {id_mismatch:?}"
    );

    incoming.proof_id = existing.proof_id.clone();
    let err = human_money_core::services::conflict_manager::merge_proof_of_double_spend(
        &mut existing,
        incoming,
        &std::collections::HashSet::new(),
        None,
        None,
    )
    .unwrap_err();
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(ValidationError::CommitmentMismatchInConflict { .. })
        ),
        "#2: merge_proof_of_double_spend must reject differing commitment_c, got {err:?}"
    );
}
