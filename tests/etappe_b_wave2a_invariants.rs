//! Etappe B Wave 2a Core-Stabilisierung Invariant Tests.
//!
//! 1 focused test per security & domain invariant (#1, #2, #8, #9, #10a, #11, #12, #14, #15, #18).

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::PrivacyMode;
use human_money_core::error::{Error, ValidationError, VoucherCoreError};
use human_money_core::models::conflict::{ConflictRole, ProofOrigin, ProofStoreEntry, TrustStatus};
use human_money_core::models::layer2_api::{
    AnchorManifest, LockEntry, LockReceipt, LockReceiptKind, ObservedSlotState,
    ReceiveGreenCheckout, ReceiveL2Evidence, VoucherReconciliationResult,
};
use human_money_core::models::profile::{FinalizedHopEntry, PublicProfile, TransactionBundle};
use human_money_core::models::secure_container::{ContainerConfig, PayloadType, SecureContainer};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::services::bundle_processor::{
    create_and_encrypt_bundle_with_sync_locks, open_and_verify_bundle,
};
use human_money_core::services::conflict_manager::{
    create_fingerprint_for_transaction, create_proof_of_double_spend, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::{
    SIG_DOMAIN_BUNDLE, decode_bs58_fixed, derive_ephemeral_key_pair, derive_owned_ephemeral_key,
    get_hash, sign_ed25519_domain,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    self, build_hop_lock_entry, derive_challenge_tag_bytes, merge_verified_voucher_l2_sidecars,
    sign_root_mig_auth,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, build_creator_rotation_proposal, cosign_proposal_as_cosigner,
};
use human_money_core::services::utils::{current_unix_timestamp_ms, to_canonical_json};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
    create_voucher_for_manipulation, derive_holder_key, make_conflicting_fingerprint_pair,
    setup_in_memory_wallet, setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::instance::{VoucherInstance, VoucherStatus};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::causal::CausalOutputProof;
use humoco_proto::{
    AnchorAuthority, CommitteeSignature, ImportAck, MigrationCert, MigrationProposal, NominatedBy,
    ProposalInitiator, QuorumCertificate, derive_bucket, derive_slot, encode_quarter,
    rotation::compute_import_union_state_hash,
};
use std::collections::{BTreeMap, HashMap};
use tempfile::TempDir;

fn freetaler_standards() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn make_offline_spent_voucher(
    sender: &human_money_core::models::profile::UserIdentity,
    recipient: &human_money_core::models::profile::UserIdentity,
    amount: &str,
    layer2_anchor: Option<[u8; 32]>,
) -> (
    Voucher,
    human_money_core::models::voucher::TransactionSecrets,
) {
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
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
            layer2_anchor,
            ..Default::default()
        },
        std_def,
        std_hash,
        &sender.signing_key,
    );
    let holder_key = derive_holder_key(&v0, &sender.signing_key);
    Voucher::create_transaction(
        &v0,
        std_def,
        &sender.user_id,
        &sender.signing_key,
        &holder_key,
        &recipient.user_id,
        amount,
        Some(false),
    )
    .expect("create spend tx")
}

#[allow(dead_code)]
fn forward_voucher_with_secrets(
    v: &Voucher,
    secrets: &human_money_core::models::voucher::TransactionSecrets,
    sender: &human_money_core::models::profile::UserIdentity,
    recipient: &human_money_core::models::profile::UserIdentity,
    amount: &str,
) -> (
    Voucher,
    human_money_core::models::voucher::TransactionSecrets,
) {
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let seed: [u8; 32] = bs58::decode(&secrets.recipient_seed)
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let holder_key = derive_owned_ephemeral_key(&sender.signing_key, &seed).unwrap();
    Voucher::create_transaction(
        v,
        std_def,
        &sender.user_id,
        &sender.signing_key,
        &holder_key,
        &recipient.user_id,
        amount,
        Some(false),
    )
    .expect("forward tx")
}

fn make_3_server_manifest_with_cosigners(
    seed: u8,
    creator_mig_pub: [u8; 32],
    cosigner_pubs: Vec<[u8; 32]>,
    threshold: u8,
    retain_q: u16,
) -> (AnchorManifest, [SigningKey; 3], [u8; 32]) {
    let keys = [
        SigningKey::from_bytes(&[seed; 32]),
        SigningKey::from_bytes(&[seed + 1; 32]),
        SigningKey::from_bytes(&[seed + 2; 32]),
    ];
    let nobs = match cosigner_pubs.len() {
        0 => [
            NominatedBy::Creator,
            NominatedBy::Creator,
            NominatedBy::Creator,
        ],
        1 => [
            NominatedBy::Creator,
            NominatedBy::Cosigner(0),
            NominatedBy::Cosigner(0),
        ],
        _ => [
            NominatedBy::Creator,
            NominatedBy::Cosigner(0),
            NominatedBy::Cosigner(1),
        ],
    };
    let servers = keys
        .iter()
        .zip(nobs)
        .enumerate()
        .map(|(i, (sk, nom))| {
            signed_server_entry(
                format!("https://s{seed}-{i}.example/sync.php"),
                format!("https://s{seed}-{i}.example/locks"),
                sk,
                sk.verifying_key().to_bytes(),
                nom,
            )
        })
        .collect();
    let manifest = AnchorManifest {
        revision: 1,
        threshold,
        servers,
        authority: AnchorAuthority {
            creator_mig_pub,
            cosigner_mig_pubs: cosigner_pubs,
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000 + u64::from(seed),
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    (manifest, keys, anchor_id)
}

#[allow(clippy::too_many_arguments)]
fn sign_receipt(
    sk: &SigningKey,
    kind: LockReceiptKind,
    anchor_id: &[u8; 32],
    retain_q: u16,
    rev: u64,
    slot: [u8; 32],
    child_lock: [u8; 32],
    entry_hash: [u8; 32],
    nonce: [u8; 32],
) -> LockReceipt {
    let lp = sk.verifying_key().to_bytes();
    let mut r = LockReceipt {
        kind,
        lock_pub: lp,
        bucket: derive_bucket(anchor_id, &lp),
        slot,
        child_lock,
        entry_hash,
        retain_until_quarter: retain_q,
        manifest_revision: rev,
        write_seq: 1,
        bucket_head: [0x44; 32],
        recipient_nonce: nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

fn seal_handcrafted_bundle(
    sender: &human_money_core::models::profile::UserIdentity,
    recipient: &human_money_core::models::profile::UserIdentity,
    vouchers: Vec<Voucher>,
) -> Vec<u8> {
    let mut bundle = TransactionBundle {
        schema_version: 1,
        bundle_id: String::new(),
        sender_id: sender.user_id.clone(),
        recipient_id: recipient.user_id.clone(),
        vouchers,
        timestamp: human_money_core::services::utils::get_current_timestamp(),
        notes: None,
        sender_signature: String::new(),
        forwarded_fingerprints: vec![],
        quarantine_pairs: vec![],
        causal_outputs: BTreeMap::new(),
        anchor_manifests: BTreeMap::new(),
        genesis_tickets: vec![],
        root_mig_sigs: BTreeMap::new(),
        quorum_certificates: vec![],
        sender_profile_name: None,
        wot_sync_json: None,
        contact_card_json: None,
    };
    let bundle_json = to_canonical_json(&bundle).unwrap();
    let bid = get_hash(bundle_json);
    bundle.bundle_id = bid.clone();
    let sig = sign_ed25519_domain(&sender.signing_key, SIG_DOMAIN_BUNDLE, bid.as_bytes());
    bundle.sender_signature = bs58::encode(sig.to_bytes()).into_string();
    let json = serde_json::to_vec(&bundle).unwrap();
    let cfg = ContainerConfig::TargetDid(recipient.user_id.clone(), PrivacyMode::TrialDecryption);
    let cont = SecureContainer::seal(sender, &cfg, &json, PayloadType::TransactionBundle).unwrap();
    serde_json::to_vec(&cont).unwrap()
}

#[allow(clippy::type_complexity)]
fn setup_anchored_init_for_hop0(
    seed: u8,
) -> (
    Voucher,
    AnchorManifest,
    [SigningKey; 3],
    [u8; 32],
    BTreeMap<String, CausalOutputProof>,
    [u8; 64],
) {
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let cmig = SigningKey::from_bytes(&[seed.wrapping_add(30); 32]);
    let gmig = SigningKey::from_bytes(&[seed.wrapping_add(40); 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, keys, anchor_id) = make_3_server_manifest_with_cosigners(
        seed,
        cmig.verifying_key().to_bytes(),
        vec![gmig.verifying_key().to_bytes()],
        2,
        retain_q,
    );
    let mut v = Voucher::create_with_key(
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
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    v.signatures
        .push(test_utils::create_guarantor_signature_with_time(
            &v,
            &ACTORS.male_guarantor.identity,
            "Martin",
            "guarantor",
            "1",
            &v.creation_date,
        ));
    let nonce = decode_bs58_fixed::<16>(&v.voucher_nonce, "nonce").unwrap();
    let (gen_sk, _) = derive_ephemeral_key_pair(&alice.signing_key, &nonce, "genesis").unwrap();
    let p0 = create_output_proof(&v, &gen_sk).unwrap();
    let init_t_id = v.transactions[0].t_id.clone();
    let ds0 = decode_bs58_fixed::<32>(&init_t_id, "init.t_id").unwrap();
    let slot0 = derive_slot(&anchor_id, &ds0);
    let gen_pub = decode_bs58_fixed::<32>(
        v.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    let rms = sign_root_mig_auth(&cmig, &anchor_id, &slot0, &gen_pub);
    let _ = bob;
    (
        v,
        manifest,
        keys,
        anchor_id,
        BTreeMap::from([(init_t_id, p0)]),
        rms,
    )
}

#[test]
fn b_01_duplicate_voucher_rejected_on_create_and_open() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (v1, _) = make_offline_spent_voucher(alice, bob, "10.00", None);

    let create_err = create_and_encrypt_bundle_with_sync_locks(
        alice,
        vec![v1.clone(), v1.clone()],
        &bob.user_id,
        None,
        vec![],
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
    .expect_err("bundle creation MUST reject duplicate (voucher_id, last_tx.t_id)");
    assert!(
        matches!(
            create_err,
            VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
        ),
        "expected InvalidTransaction on duplicate create, got {create_err:?}"
    );

    let container_bytes = seal_handcrafted_bundle(alice, bob, vec![v1; 32]);
    let open_err = open_and_verify_bundle(bob, &container_bytes)
        .expect_err("bundle open MUST reject 32x duplicate voucher inflation");
    assert!(
        matches!(
            open_err,
            VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
        ),
        "expected InvalidTransaction on 32x duplicate open, got {open_err:?}"
    );
}

#[test]
fn b_01_positive_split_siblings_and_same_bundle_fork_allowed() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;

    // (a) 2 legitimate split siblings sharing voucher_id with distinct last_tx.t_id MUST pass open.
    let v0 = create_voucher_for_manipulation(
        NewVoucherData {
            nominal_value: ValueDefinition {
                amount: "50.00".into(),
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
    let hk0 = derive_holder_key(&v0, &alice.signing_key);
    let (to_bob_split, secrets) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk0,
        &bob.user_id,
        "20.00",
        Some(false),
    )
    .unwrap();
    let change_seed: [u8; 32] = bs58::decode(secrets.change_seed.as_deref().unwrap())
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let hk_change = derive_owned_ephemeral_key(&alice.signing_key, &change_seed).unwrap();
    let (change_to_bob, _) = Voucher::create_transaction(
        &to_bob_split,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk_change,
        &bob.user_id,
        "30.00",
        Some(false),
    )
    .unwrap();
    assert_eq!(to_bob_split.voucher_id, change_to_bob.voucher_id);
    assert_ne!(
        to_bob_split.transactions.last().unwrap().t_id,
        change_to_bob.transactions.last().unwrap().t_id
    );
    let split_bytes = seal_handcrafted_bundle(alice, bob, vec![to_bob_split, change_to_bob]);
    let opened_split = open_and_verify_bundle(bob, &split_bytes)
        .expect("legitimate split siblings in one bundle MUST succeed");
    assert_eq!(opened_split.vouchers.len(), 2);

    // (b) 2 competing double-spend forks sharing voucher_id with distinct last_tx.t_id MUST pass open
    // so downstream SST-V5 detection runs instead of suppressing fraud evidence.
    let (fork_a, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk0,
        &bob.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let (fork_b, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk0,
        &charlie.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let fork_bytes = seal_handcrafted_bundle(alice, bob, vec![fork_a, fork_b]);
    let opened_forks = open_and_verify_bundle(bob, &fork_bytes)
        .expect("competing forks in one bundle must pass open so SST-V5 extracts offender");
    assert_eq!(opened_forks.vouchers.len(), 2);
}

#[test]
fn b_02_witness_proof_blocks_intermediary_forwarded_burned_voucher() {
    let dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;
    let dave = &ACTORS.charlie.identity;
    let eve = &ACTORS.victim.identity;
    let bob = &ACTORS.bob.identity;
    let stds = freetaler_standards();
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;

    let (mut bob_app, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", "pw");
    let bob_app_did = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    let mut v0 = create_voucher_for_manipulation(
        NewVoucherData {
            nominal_value: ValueDefinition {
                amount: "30.00".into(),
                ..Default::default()
            },
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    v0.signatures
        .push(test_utils::create_guarantor_signature_with_time(
            &v0,
            &ACTORS.male_guarantor.identity,
            "Martin",
            "guarantor",
            "1",
            &v0.creation_date,
        ));
    let hk = derive_holder_key(&v0, &alice.signing_key);
    let (v_win, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk,
        &eve.user_id,
        "30.00",
        Some(false),
    )
    .unwrap();
    let (v_lose, sec_dave) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk,
        &dave.user_id,
        "30.00",
        Some(false),
    )
    .unwrap();

    // Honest Dave forwards the burned voucher to Bob's AppService user_id.
    let dave_seed: [u8; 32] = bs58::decode(&sec_dave.recipient_seed)
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let dave_hk = derive_owned_ephemeral_key(&dave.signing_key, &dave_seed).unwrap();
    let (v_dave_to_bob, _) = Voucher::create_transaction(
        &v_lose,
        std_def,
        &dave.user_id,
        &dave.signing_key,
        &dave_hk,
        &bob_app_did,
        "30.00",
        Some(false),
    )
    .unwrap();

    // Eve witnessed/suffered Alice's fork and creates a verified SST-V5 ProofOfDoubleSpend;
    // Bob receives it purely as a foreign witness in `witness_proof_store`.
    let fp_win = create_fingerprint_for_transaction(&v_win.transactions[1], &v_win).unwrap();
    let ds_tag = fp_win.ds_tag.clone();
    let witness_proof = create_proof_of_double_spend(
        alice.user_id.clone(),
        v_win.transactions[1].prev_hash.clone(),
        ds_tag,
        vec![
            v_win.transactions[1].clone(),
            v_lose.transactions[1].clone(),
        ],
        "2099-01-01T00:00:00Z".into(),
        eve,
        false,
    )
    .unwrap();

    bob_app
        .get_wallet_mut()
        .unwrap()
        .witness_proof_store
        .insert_live_witness(witness_proof.clone());
    assert!(
        bob_app
            .with_wallet(|w| !w.proof_store.proofs.contains_key(&witness_proof.proof_id))
            .unwrap()
    );

    // Bob's double-spend & ingress gates MUST detect the witness proof (even across Dave's hop).
    let ds_check = bob_app.with_wallet(|w| w.check_for_double_spend()).unwrap();
    assert!(
        !ds_check.verifiable_conflicts.is_empty(),
        "#2: check_for_double_spend must include verified witness_proof_store proofs"
    );

    let mut bob_recipient = bob.clone();
    bob_recipient.user_id = bob_app_did;
    let forwarded_bundle = seal_handcrafted_bundle(dave, &bob_recipient, vec![v_dave_to_bob]);
    let recv_res = bob_app.receive_bundle_with_companions(
        &forwarded_bundle,
        &stds,
        None,
        Some("pw"),
        false,
        None,
        |_, _| Ok(Vec::new()),
    );
    let accepted_active = bob_app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .any(|inst| matches!(inst.status, VoucherStatus::Active))
        })
        .unwrap();
    let blocked_or_quarantined =
        matches!(recv_res, Err(Error::VoucherInQuarantine)) || !accepted_active;
    assert!(
        blocked_or_quarantined,
        "#2: intermediary-forwarded burned voucher must NEVER be accepted as Active (res={recv_res:?})"
    );
}

#[test]
fn b_02_positive_online_green_winner_stays_protected_against_witness() {
    let alice = &ACTORS.alice.identity;
    let hacker = &ACTORS.hacker.identity;
    let charlie = &ACTORS.charlie.identity;
    let bob = &ACTORS.bob.identity;
    let eve = &ACTORS.victim.identity;
    let (v0, manifest, _keys, anchor_id, causal_map, rms) = setup_anchored_init_for_hop0(12);
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let hk0 = derive_holder_key(&v0, &alice.signing_key);
    let (v1, s1) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk0,
        &hacker.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let s1_seed: [u8; 32] = bs58::decode(&s1.recipient_seed)
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let hk1 = derive_owned_ephemeral_key(&hacker.signing_key, &s1_seed).unwrap();
    let (v_win, s2) = Voucher::create_transaction(
        &v1,
        std_def,
        &hacker.user_id,
        &hacker.signing_key,
        &hk1,
        &charlie.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let (v_lose, _) = Voucher::create_transaction(
        &v1,
        std_def,
        &hacker.user_id,
        &hacker.signing_key,
        &hk1,
        &eve.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let s2_seed: [u8; 32] = bs58::decode(&s2.recipient_seed)
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let hk2 = derive_owned_ephemeral_key(&charlie.signing_key, &s2_seed).unwrap();
    let (v_win_bob, _) = Voucher::create_transaction(
        &v_win,
        std_def,
        &charlie.user_id,
        &charlie.signing_key,
        &hk2,
        &bob.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();

    let mut wallet = setup_in_memory_wallet(bob);
    let mut full_causal = causal_map;
    full_causal.insert(
        v1.transactions[1].t_id.clone(),
        create_output_proof(&v1, &hk0).unwrap(),
    );
    full_causal.insert(
        v_win.transactions[2].t_id.clone(),
        create_output_proof(&v_win, &hk1).unwrap(),
    );
    full_causal.insert(
        v_win_bob.transactions[3].t_id.clone(),
        create_output_proof(&v_win_bob, &hk2).unwrap(),
    );
    wallet.profile.l2_causal_outputs = full_causal;
    wallet
        .profile
        .l2_root_mig_sigs
        .insert(v_win_bob.transactions[0].t_id.clone(), hex::encode(rms));
    let mut staged = BTreeMap::new();
    for (hop_idx, hop_tx) in v_win_bob.transactions.iter().enumerate() {
        let rms_opt = if hop_idx == 0 { Some(rms) } else { None };
        let hop_lock = l2_gateway::compute_expected_hop_lock(
            &v_win_bob,
            hop_idx,
            &wallet.profile.l2_causal_outputs,
            rms_opt,
        )
        .unwrap();
        let ds = derive_challenge_tag_bytes(hop_tx).unwrap();
        staged.insert(
            hex::encode(derive_slot(&anchor_id, &ds)),
            FinalizedHopEntry {
                child_lock: hex::encode(hop_lock.child_lock),
                entry_hash: hex::encode(hop_lock.expected_entry_hash),
            },
        );
    }

    let fp = create_fingerprint_for_transaction(&v_win_bob.transactions[2], &v_win_bob).unwrap();
    let witness = create_proof_of_double_spend(
        hacker.user_id.clone(),
        v_win_bob.transactions[2].prev_hash.clone(),
        fp.ds_tag,
        vec![
            v_win_bob.transactions[2].clone(),
            v_lose.transactions[2].clone(),
        ],
        "2099-01-01T00:00:00Z".into(),
        eve,
        false,
    )
    .unwrap();
    assert!(wallet.witness_proof_store.insert_live_witness(witness));

    let (bundle_bytes, _) = create_and_encrypt_bundle_with_sync_locks(
        charlie,
        vec![v_win_bob.clone()],
        &bob.user_id,
        None,
        vec![],
        vec![],
        None,
        wallet.profile.l2_causal_outputs.clone(),
        BTreeMap::from([(hex::encode(anchor_id), manifest)]),
        vec![],
        wallet.profile.l2_root_mig_sigs.clone(),
        vec![],
        None,
        None,
    )
    .unwrap();
    let mut wallet2 = setup_in_memory_wallet(bob);
    wallet2.profile.l2_causal_outputs = wallet.profile.l2_causal_outputs;
    wallet2.profile.l2_root_mig_sigs = wallet.profile.l2_root_mig_sigs;
    wallet2.witness_proof_store = wallet.witness_proof_store;
    wallet2
        .profile
        .l2_finalized_hops
        .insert(v_win_bob.transactions[0].t_id.clone(), staged);
    let stds_parsed = HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD.0.clone(),
    )]);
    wallet2
        .process_encrypted_transaction_bundle(bob, &bundle_bytes, None, &stds_parsed)
        .expect("Online-Green winner must still be accepted despite witness proof");
}

#[test]
fn b_08_local_finality_requires_matching_entry_hash() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (v0, manifest, _keys, anchor_id, mut causal_map, rms) = setup_anchored_init_for_hop0(22);
    let hk = derive_holder_key(&v0, &alice.signing_key);
    let (win_v, _) = Voucher::create_transaction(
        &v0,
        &REGULAR_TEST_STANDARD.0,
        &alice.user_id,
        &alice.signing_key,
        &hk,
        &bob.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let (lose_v, _) = Voucher::create_transaction(
        &v0,
        &REGULAR_TEST_STANDARD.0,
        &alice.user_id,
        &alice.signing_key,
        &hk,
        &ACTORS.charlie.identity.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let init_t_id = win_v.transactions[0].t_id.clone();
    causal_map.insert(
        win_v.transactions[1].t_id.clone(),
        create_output_proof(&win_v, &hk).unwrap(),
    );
    let ds1 = derive_challenge_tag_bytes(&win_v.transactions[1]).unwrap();
    let slot1 = derive_slot(&anchor_id, &ds1);
    let slot1_hex = hex::encode(slot1);
    let hop1_lock = l2_gateway::compute_expected_hop_lock(&win_v, 1, &causal_map, None).unwrap();

    let diff_eh = [0x99u8; 32];
    let win_entry = build_hop_lock_entry(&win_v, 1, &causal_map, None, 0).unwrap();
    assert_eq!(
        win_entry.entry_hash().unwrap(),
        hop1_lock.expected_entry_hash
    );

    // Competing fork at hop 1 (`lose_v`, valid depth-1 LockEntry with different child_lock!).
    let lose_causal = BTreeMap::from([(
        lose_v.transactions[1].t_id.clone(),
        create_output_proof(&lose_v, &hk).unwrap(),
    )]);
    let alt_entry = build_hop_lock_entry(&lose_v, 1, &lose_causal, None, 0).unwrap();

    // Wallet records Online-Green for (slot1 -> diff_eh, SAME child_lock as win_entry!).
    let mut w = setup_in_memory_wallet(bob);
    w.profile.l2_causal_outputs = causal_map;
    w.profile
        .l2_root_mig_sigs
        .insert(init_t_id.clone(), hex::encode(rms));
    w.profile
        .l2_anchor_manifests
        .insert(hex::encode(anchor_id), manifest.clone());
    w.profile.l2_finalized_hops.insert(
        init_t_id.clone(),
        BTreeMap::from([(
            slot1_hex.clone(),
            FinalizedHopEntry {
                child_lock: hex::encode(hop1_lock.child_lock),
                entry_hash: hex::encode(diff_eh),
            },
        )]),
    );
    w.voucher_store.vouchers.insert(
        "lid_win".into(),
        VoucherInstance {
            voucher: win_v.clone(),
            status: VoucherStatus::Active,
            local_instance_id: "lid_win".into(),
        },
    );

    let res = w
        .reconcile_voucher_hop_entry(
            bob,
            "lid_win",
            1,
            ObservedSlotState::Entry(&alt_entry),
            Some(&manifest),
            0,
        )
        .unwrap();
    assert!(matches!(
        res,
        VoucherReconciliationResult::ConflictDetected { .. }
    ));
    assert!(
        matches!(
            w.voucher_store.vouchers["lid_win"].status,
            VoucherStatus::Quarantined { .. }
        ),
        "#8: mismatch on entry_hash MUST NOT treat hop as locally final (status={:?})",
        w.voucher_store.vouchers["lid_win"].status
    );

    // Positive control: when l2_finalized_hops stores the matching entry_hash, exact match is UnspentSafe.
    w.voucher_store.vouchers.get_mut("lid_win").unwrap().status = VoucherStatus::Active;
    w.profile
        .l2_finalized_hops
        .get_mut(&init_t_id)
        .unwrap()
        .insert(
            slot1_hex,
            FinalizedHopEntry {
                child_lock: hex::encode(hop1_lock.child_lock),
                entry_hash: hex::encode(hop1_lock.expected_entry_hash),
            },
        );
    let ok_res = w
        .reconcile_voucher_hop_entry(
            bob,
            "lid_win",
            1,
            ObservedSlotState::Entry(&win_entry),
            Some(&manifest),
            0,
        )
        .unwrap();
    assert_eq!(ok_res, VoucherReconciliationResult::UnspentSafe);
}

#[test]
fn b_09_override_purges_witness_allows_repeat_offender_and_caps_sybils() {
    let bob = &ACTORS.bob.identity;
    let hacker = &ACTORS.hacker.identity;
    let mut wallet = setup_in_memory_wallet(bob);

    // Fraud #1 (stored in both proof_store and witness_proof_store)
    let [fp1a, fp1b] = make_conflicting_fingerprint_pair(&hacker.signing_key, 101, 1, 2);
    let mut proof1 = create_proof_of_double_spend(
        hacker.user_id.clone(),
        fp1a.ds_tag.clone(),
        fp1a.ds_tag.clone(),
        vec![Transaction::default(), Transaction::default()],
        "2099-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    proof1.fingerprints = vec![fp1a, fp1b];
    assert!(
        wallet
            .witness_proof_store
            .insert_live_witness(proof1.clone())
    );
    wallet.proof_store.proofs.insert(
        proof1.proof_id.clone(),
        ProofStoreEntry {
            proof: proof1.clone(),
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Victim,
            origin: ProofOrigin::Local,
        },
    );

    wallet
        .set_conflict_local_override(&proof1.proof_id, true, Some("settled".into()))
        .unwrap();
    assert!(
        wallet
            .witness_proof_store
            .find_by_proof_id(&proof1.proof_id)
            .is_none(),
        "#9: set_conflict_local_override must purge matching proof_id from witness_proof_store"
    );

    // Repeat offender Fraud #2 (same offender DID, different ds_tag/ForkKey!)
    let [fp2a, fp2b] = make_conflicting_fingerprint_pair(&hacker.signing_key, 202, 3, 4);
    let mut proof2 = create_proof_of_double_spend(
        hacker.user_id.clone(),
        fp2a.ds_tag.clone(),
        fp2a.ds_tag.clone(),
        vec![Transaction::default(), Transaction::default()],
        "2099-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    proof2.fingerprints = vec![fp2a, fp2b];
    assert!(
        wallet
            .witness_proof_store
            .insert_live_witness(proof2.clone()),
        "#9: repeat offender second ForkKey must be admitted into WitnessProofStore"
    );
    assert_eq!(
        wallet.check_reputation(&hacker.user_id),
        TrustStatus::KnownOffender(proof2.proof_id.clone()),
        "#9: repeat offender must become KnownOffender again after overriding only Fraud #1"
    );

    // Per-offender cap (5) & 2-tier 100-cap eviction preserving sole-offender proofs over duplicates:
    let mut store = human_money_core::models::conflict::WitnessProofStore::default();
    let alice = &ACTORS.alice.identity;
    let charlie = &ACTORS.charlie.identity;
    // Sole proof for Alice (inserted oldest!)
    let [fa1, fa2] = make_conflicting_fingerprint_pair(&alice.signing_key, 301, 1, 2);
    let mut alice_sole = create_proof_of_double_spend(
        alice.user_id.clone(),
        fa1.ds_tag.clone(),
        fa1.ds_tag.clone(),
        vec![Transaction::default(), Transaction::default()],
        "2099-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    alice_sole.fingerprints = vec![fa1, fa2];
    assert!(store.insert_live_witness(alice_sole.clone()));

    // Charlie inserts 7 proofs -> capped at 5 per offender!
    for i in 0..7u8 {
        let [fc1, fc2] = make_conflicting_fingerprint_pair(
            &charlie.signing_key,
            400 + u64::from(i),
            10 + u64::from(i) * 2,
            11 + u64::from(i) * 2,
        );
        let mut p = create_proof_of_double_spend(
            charlie.user_id.clone(),
            fc1.ds_tag.clone(),
            fc1.ds_tag.clone(),
            vec![Transaction::default(), Transaction::default()],
            "2099-01-01T00:00:00Z".into(),
            bob,
            false,
        )
        .unwrap();
        p.fingerprints = vec![fc1, fc2];
        let inserted = store.insert_live_witness(p);
        assert_eq!(
            inserted,
            i < 5,
            "per-offender cap should admit 5 and reject #{i}"
        );
    }
    assert_eq!(
        store
            .entries
            .iter()
            .filter(|e| e.offender_id == charlie.user_id)
            .count(),
        5
    );

    // Fill remaining 94 slots across fresh DID offenders (total = 100) then insert 101st new DID:
    for idx in 0..94u8 {
        let sk = SigningKey::from_bytes(&[
            150u8.wrapping_add(idx),
            idx,
            7,
            9,
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            10,
            11,
            12,
            13,
            14,
            15,
            16,
            17,
            18,
            19,
            20,
            21,
            22,
            23,
            24,
            25,
            26,
            27,
            28,
        ]);
        let did = format!(
            "did:key:z{}",
            bs58::encode([vec![0xed, 0x01], sk.verifying_key().to_bytes().to_vec()].concat())
                .into_string()
        );
        let [fx1, fx2] = make_conflicting_fingerprint_pair(&sk, 600 + u64::from(idx), 1, 2);
        let mut p = create_proof_of_double_spend(
            did,
            fx1.ds_tag.clone(),
            fx1.ds_tag.clone(),
            vec![Transaction::default(), Transaction::default()],
            "2099-01-01T00:00:00Z".into(),
            bob,
            false,
        )
        .unwrap();
        p.fingerprints = vec![fx1, fx2];
        assert!(store.insert_live_witness(p));
    }
    assert_eq!(store.entries.len(), 100);
    let extra_sk = SigningKey::from_bytes(&[251u8; 32]);
    let extra_did = format!(
        "did:key:z{}",
        bs58::encode(
            [
                vec![0xed, 0x01],
                extra_sk.verifying_key().to_bytes().to_vec()
            ]
            .concat()
        )
        .into_string()
    );
    let [fe1, fe2] = make_conflicting_fingerprint_pair(&extra_sk, 999, 1, 2);
    let mut extra_p = create_proof_of_double_spend(
        extra_did,
        fe1.ds_tag.clone(),
        fe1.ds_tag.clone(),
        vec![Transaction::default(), Transaction::default()],
        "2099-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    extra_p.fingerprints = vec![fe1, fe2];
    assert!(store.insert_live_witness(extra_p));
    assert!(
        store.find_by_proof_id(&alice_sole.proof_id).is_some(),
        "2-tier eviction MUST keep Alice's sole proof and evict one of Charlie's duplicate proofs"
    );
}

#[test]
fn b_10a_multi_cosigner_incremental_cosign_succeeds_before_unanimity() {
    let cmig = SigningKey::from_bytes(&[41u8; 32]);
    let g0 = SigningKey::from_bytes(&[42u8; 32]);
    let g1 = SigningKey::from_bytes(&[43u8; 32]);
    let new_g0_srv_sk = SigningKey::from_bytes(&[44u8; 32]);
    let new_g1_srv_sk = SigningKey::from_bytes(&[45u8; 32]);
    let q = encode_quarter(2035, 4).unwrap();
    let (rev1, keys, anchor_id) = make_3_server_manifest_with_cosigners(
        40,
        cmig.verifying_key().to_bytes(),
        vec![g0.verifying_key().to_bytes(), g1.verifying_key().to_bytes()],
        2,
        q,
    );
    let s1_keep = rev1.servers[0].clone();
    let s2_new = signed_server_entry(
        "https://s2-new.example/sync.php",
        "https://s2-new.example/locks",
        &new_g0_srv_sk,
        new_g0_srv_sk.verifying_key().to_bytes(),
        NominatedBy::Cosigner(0),
    );
    let s3_new = signed_server_entry(
        "https://s3-new.example/sync.php",
        "https://s3-new.example/locks",
        &new_g1_srv_sk,
        new_g1_srv_sk.verifying_key().to_bytes(),
        NominatedBy::Cosigner(1),
    );
    let mut draft = MigrationProposal {
        anchor_id,
        from_rev: 1,
        to_rev: 2,
        new_threshold: 2,
        new_servers: vec![s1_keep, s2_new, s3_new],
        retain_until_quarter: q,
        proposed_at: 1_760_000_500,
        initiator: ProposalInitiator::Creator,
        proposer_sig: [0; 64],
        cosigner_cosigs: vec![],
    };
    let dig = draft.core_digest().unwrap();
    draft.proposer_sig = cmig.sign(&dig).to_bytes();

    // Incremental co-sign #1 (only cosigner 0 signed so far; cosigner 1 has NOT signed yet).
    cosign_proposal_as_cosigner(&mut draft, &rev1, 0, &g0).expect(
        "#10a: incremental first co-sign on 2-cosigner draft MUST succeed before unanimity",
    );
    assert_eq!(draft.cosigner_cosigs.len(), 1);
    cosign_proposal_as_cosigner(&mut draft, &rev1, 1, &g1)
        .expect("#10a: second co-sign completes unanimity");
    assert_eq!(draft.cosigner_cosigs.len(), 2);
    assert!(draft.verify_against_manifest(&anchor_id, &rev1).is_ok());
    let _ = keys;
}

fn rotate_manifest_rev2(
    anchor_id: [u8; 32],
    rev1: &AnchorManifest,
    keys: &[SigningKey; 3],
    cmig: &SigningKey,
    gmig: &SigningKey,
    new_threshold: u8,
) -> AnchorManifest {
    let mut prop = build_creator_rotation_proposal(
        anchor_id,
        rev1,
        2,
        vec![
            rev1.servers[0].clone(),
            rev1.servers[1].clone(),
            rev1.servers[2].clone(),
        ],
        1_760_000_200,
        cmig,
    )
    .unwrap();
    if new_threshold != rev1.threshold {
        prop.new_threshold = new_threshold;
        let dig = prop.core_digest().unwrap();
        prop.proposer_sig = cmig.sign(&dig).to_bytes();
    }
    cosign_proposal_as_cosigner(&mut prop, rev1, 0, gmig).unwrap();
    let prop_hash = prop.core_digest().unwrap();
    let ish = compute_import_union_state_hash(&anchor_id, 2, None, &BTreeMap::new()).unwrap();
    let acks: Vec<ImportAck> = keys
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id,
                proposal_hash: prop_hash,
                to_rev: 2,
                imported_state_hash: ish,
                retain_until_quarter: rev1.retain_until_quarter,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: 1_760_000_201,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let commit_sigs: Vec<CommitteeSignature> = keys[..usize::from(rev1.threshold)]
        .iter()
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: 1_760_000_202,
            sig: sk
                .sign(&MigrationCert::commit_digest(
                    &anchor_id, &prop_hash, 2, &ish,
                ))
                .to_bytes(),
        })
        .collect();
    assemble_migrated_manifest(rev1, &anchor_id, prop, ish, acks, commit_sigs)
        .unwrap()
        .0
}

#[test]
fn b_11_receive_bundle_merges_bundle_manifest_before_green_receipt_eval() {
    let dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (mut bob_app, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", "pw");
    let bob_app_did = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let stds = freetaler_standards();
    let (v0, rev1, keys, anchor_id, mut causal_map, rms) = setup_anchored_init_for_hop0(60);
    let hk = derive_holder_key(&v0, &alice.signing_key);
    let (v1, _) = Voucher::create_transaction(
        &v0,
        &REGULAR_TEST_STANDARD.0,
        &alice.user_id,
        &alice.signing_key,
        &hk,
        &bob_app_did,
        "50.00",
        Some(false),
    )
    .unwrap();
    let p1 = create_output_proof(&v1, &hk).unwrap();
    causal_map.insert(v1.transactions[1].t_id.clone(), p1);
    let cmig = SigningKey::from_bytes(&[90u8; 32]);
    let gmig = SigningKey::from_bytes(&[100u8; 32]);
    let rev2 = rotate_manifest_rev2(anchor_id, &rev1, &keys, &cmig, &gmig, rev1.threshold);

    let manifests = BTreeMap::from([(hex::encode(anchor_id), rev2)]);
    let (bundle_bytes, _) = create_and_encrypt_bundle_with_sync_locks(
        alice,
        vec![v1.clone()],
        &bob_app_did,
        None,
        vec![],
        vec![],
        None,
        causal_map.clone(),
        manifests,
        vec![],
        BTreeMap::from([(v1.transactions[0].t_id.clone(), hex::encode(rms))]),
        vec![],
        None,
        None,
    )
    .unwrap();

    let nonce = [0x33; 32];
    let slot0 = derive_slot(
        &anchor_id,
        &derive_challenge_tag_bytes(&v1.transactions[0]).unwrap(),
    );
    let c0 = decode_bs58_fixed::<32>(&v1.transactions[0].t_id, "c0").unwrap();
    let eh0 = l2_gateway::compute_expected_hop_lock(&v1, 0, &causal_map, Some(rms)).unwrap();
    let r_stale_1 = sign_receipt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        rev1.retain_until_quarter,
        1,
        slot0,
        c0,
        eh0.expected_entry_hash,
        nonce,
    );
    let r_stale_2 = sign_receipt(
        &keys[2],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        rev1.retain_until_quarter,
        1,
        slot0,
        c0,
        eh0.expected_entry_hash,
        nonce,
    );
    let gc = ReceiveGreenCheckout {
        voucher_init_t_id: &v1.transactions[0].t_id,
        voucher_tip_t_id: &v1.transactions[1].t_id,
        manifest: &rev1,
        expected_recipient_nonce: &nonce,
        receipts: &[r_stale_1, r_stale_2],
        base_trusted_servers: &[],
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &[],
        extra_excluded_pubs: &[],
    };
    let ev = ReceiveL2Evidence {
        green_checkouts: &[gc],
        ..Default::default()
    };

    let err = bob_app
        .receive_bundle_with_companions(&bundle_bytes, &stds, None, Some("pw"), false, Some(&ev), |_, _| Ok(Vec::new()))
        .expect_err("#11: stale Rev-1 green checkout MUST fail once bundle's Rev-2 manifest is merged first");
    assert!(
        matches!(err, Error::Validation(ValidationError::InvalidL2Proof)),
        "expected InvalidL2Proof, got {err:?}"
    );
    assert!(
        bob_app
            .with_wallet(|w| w.profile.l2_finalized_hops.is_empty())
            .unwrap()
    );
    let _ = bob;
}

#[test]
fn b_12_receive_bundle_rejects_detached_signature_with_invalid_payload_type() {
    let dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;
    let stds = freetaler_standards();
    let (mut bob_app, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", "pw");
    let bob_app_did = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    let detached_bytes = SecureContainer::seal(
        alice,
        &ContainerConfig::TargetDid(
            bob_app_did,
            human_money_core::models::secure_container::PrivacyMode::TrialDecryption,
        ),
        b"{}",
        PayloadType::DetachedSignature,
    )
    .and_then(|c| Ok(serde_json::to_vec(&c)?))
    .unwrap();

    let err = bob_app
        .receive_bundle_with_companions(
            &detached_bytes,
            &stds,
            None,
            Some("pw"),
            false,
            None,
            |_, _| Ok(Vec::new()),
        )
        .expect_err(
            "#12: general bundle ingress must reject DetachedSignature with InvalidPayloadType",
        );
    assert!(
        matches!(err, Error::InvalidPayloadType),
        "expected InvalidPayloadType, got {err:?}"
    );
}

#[test]
fn b_14_unsigned_fake_receipt_no_false_equivocation() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (v0, manifest, keys, anchor_id, causal_map, rms) = setup_anchored_init_for_hop0(70);
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let hk = derive_holder_key(&v0, &alice.signing_key);
    let (v1, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk,
        &bob.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let slot0 = derive_slot(
        &anchor_id,
        &derive_challenge_tag_bytes(&v1.transactions[0]).unwrap(),
    );
    let eh0 = l2_gateway::compute_expected_hop_lock(&v1, 0, &causal_map, Some(rms)).unwrap();
    let c0 = decode_bs58_fixed::<32>(&v1.transactions[0].t_id, "c0").unwrap();
    let r_valid_1 = sign_receipt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        manifest.retain_until_quarter,
        1,
        slot0,
        c0,
        eh0.expected_entry_hash,
        [0x55; 32],
    );
    let r_valid_2 = sign_receipt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        manifest.retain_until_quarter,
        1,
        slot0,
        c0,
        eh0.expected_entry_hash,
        [0x55; 32],
    );
    let mut r_fake_1 = r_valid_1.clone();
    r_fake_1.child_lock = [0xAA; 32];
    r_fake_1.sig = [0; 64];
    let mut r_fake_2 = r_valid_2.clone();
    r_fake_2.child_lock = [0xAA; 32];
    r_fake_2.sig = [0; 64];

    let bundle = TransactionBundle {
        schema_version: 1,
        bundle_id: "b14".into(),
        sender_id: alice.user_id.clone(),
        recipient_id: bob.user_id.clone(),
        vouchers: vec![v1.clone()],
        timestamp: "2026-01-01T00:00:00Z".into(),
        notes: None,
        sender_signature: String::new(),
        forwarded_fingerprints: vec![],
        quarantine_pairs: vec![],
        causal_outputs: causal_map,
        anchor_manifests: BTreeMap::from([(hex::encode(anchor_id), manifest.clone())]),
        genesis_tickets: vec![],
        root_mig_sigs: BTreeMap::from([(v1.transactions[0].t_id.clone(), hex::encode(rms))]),
        quorum_certificates: vec![
            QuorumCertificate {
                slot: slot0,
                child_lock: c0,
                receipts: vec![r_valid_1, r_valid_2],
            },
            QuorumCertificate {
                slot: slot0,
                child_lock: [0xAA; 32],
                receipts: vec![r_fake_1, r_fake_2],
            },
        ],
        sender_profile_name: None,
        wot_sync_json: None,
        contact_card_json: None,
    };
    let sidecars = merge_verified_voucher_l2_sidecars(&v1, &anchor_id, &manifest, &bundle, None);
    assert!(
        !sidecars.dual_qc_conflict_detected,
        "#14: unsigned fake receipt in sidecars must NOT trigger false Dual-QC abort"
    );
}

#[test]
fn b_15a_single_byzantine_batch_receipt_does_not_rollback_honest_quorum() {
    let dir = TempDir::new().unwrap();
    let bob = &ACTORS.bob.identity;
    let stds = freetaler_standards();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", "pw");
    let alice_app_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let cmig = SigningKey::from_bytes(&[104u8; 32]);
    let gmig = SigningKey::from_bytes(&[114u8; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, keys, anchor_id) = make_3_server_manifest_with_cosigners(
        74,
        cmig.verifying_key().to_bytes(),
        vec![gmig.verifying_key().to_bytes()],
        2,
        retain_q,
    );
    let tickets: Vec<humoco_proto::GenesisTicket> = keys
        .iter()
        .map(|sk| {
            let mut t = humoco_proto::GenesisTicket {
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
    let toml_str = stds.values().next().unwrap().clone();
    let v0 = app
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_app_did.clone()),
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
        &decode_bs58_fixed::<32>(&init.t_id, "init_id").unwrap(),
    );
    let gen_pub =
        decode_bs58_fixed::<32>(init.sender_ephemeral_pub.as_deref().unwrap(), "gp").unwrap();
    let rms = sign_root_mig_auth(&cmig, &anchor_id, &root_slot, &gen_pub);
    app.register_l2_root_mig_sig(&init.t_id, rms, Some("pw"))
        .unwrap();
    let lid =
        human_money_core::wallet::Wallet::calculate_local_instance_id(&v0, &alice_app_did).unwrap();

    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            bob.user_id.clone(),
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
    let target = intent.entries.last().unwrap();
    let t_eh = target.entry_hash().unwrap();
    let send_nonce = [0x66; 32];
    let mut batch = Vec::new();
    let mut r_bad_sig = sign_receipt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        manifest.retain_until_quarter,
        1,
        target.slot,
        target.child_lock,
        t_eh,
        send_nonce,
    );
    r_bad_sig.sig[0] ^= 0xFF;
    batch.push(r_bad_sig);
    for entry in &intent.entries {
        let eh = entry.entry_hash().unwrap();
        batch.push(sign_receipt(
            &keys[1],
            LockReceiptKind::FirstWrite,
            &anchor_id,
            manifest.retain_until_quarter,
            1,
            entry.slot,
            entry.child_lock,
            eh,
            send_nonce,
        ));
        batch.push(sign_receipt(
            &keys[2],
            LockReceiptKind::FirstWrite,
            &anchor_id,
            manifest.retain_until_quarter,
            1,
            entry.slot,
            entry.child_lock,
            eh,
            send_nonce,
        ));
    }

    let neg_err = app
        .record_intent_server_receipts(
            &lid,
            &send_nonce,
            std::slice::from_ref(&batch[0]),
            &[],
            current_unix_timestamp_ms(),
            Some("pw"),
        )
        .expect_err(
            "#15a negative control: all-invalid batch must still return Rollback SecurityViolation",
        );
    assert!(matches!(
        neg_err,
        Error::Validation(ValidationError::SecurityViolation(_))
    ));

    app.record_intent_server_receipts(
        &lid,
        &send_nonce,
        &batch,
        &[],
        current_unix_timestamp_ms(),
        Some("pw"),
    )
    .expect("#15a: 1 forged receipt must not roll back valid honest receipts in the same batch");
    let updated_intent = app.pending_l2_send_intent(&lid).unwrap();
    assert_eq!(
        updated_intent.collected_receipts.len(),
        intent.entries.len() * 2,
        "#15a: honest receipts from keys[1] and keys[2] must be persisted while forged keys[0] is dropped"
    );
    let bad_pub = keys[0].verifying_key().to_bytes();
    assert!(
        updated_intent
            .collected_receipts
            .iter()
            .all(|r| r.lock_pub != bad_pub)
    );
}

#[test]
fn b_15b_reconciliation_merges_local_newer_manifest_before_empty_unlock() {
    let bob = &ACTORS.bob.identity;
    let (v0, rev1, keys, _, _, _) = setup_anchored_init_for_hop0(80);
    let cmig = SigningKey::from_bytes(&[110u8; 32]);
    let rev1_1srv = AnchorManifest {
        revision: 1,
        threshold: 1,
        servers: vec![rev1.servers[0].clone()],
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        migration_chain: vec![],
        issued_at_ms: rev1.issued_at_ms,
        retain_until_quarter: rev1.retain_until_quarter,
    };
    let aid_thr1 = rev1_1srv.rev1_anchor_id().unwrap();
    let ish = compute_import_union_state_hash(&aid_thr1, 2, None, &BTreeMap::new()).unwrap();
    let mut prop2 = build_creator_rotation_proposal(
        aid_thr1,
        &rev1_1srv,
        2,
        vec![
            rev1.servers[0].clone(),
            signed_server_entry(
                "https://s80-1b.example/sync.php",
                "https://s80-1b.example/locks",
                &keys[1],
                keys[1].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
            signed_server_entry(
                "https://s80-2b.example/sync.php",
                "https://s80-2b.example/locks",
                &keys[2],
                keys[2].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
        ],
        1_760_000_200,
        &cmig,
    )
    .unwrap();
    prop2.new_threshold = 2;
    prop2.proposer_sig = cmig.sign(&prop2.core_digest().unwrap()).to_bytes();
    let ph2 = prop2.core_digest().unwrap();
    let acks2: Vec<ImportAck> = keys
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id: aid_thr1,
                proposal_hash: ph2,
                to_rev: 2,
                imported_state_hash: ish,
                retain_until_quarter: rev1_1srv.retain_until_quarter,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: 1_760_000_201,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let c2 = CommitteeSignature {
        lock_pub: keys[0].verifying_key().to_bytes(),
        committed_at: 1_760_000_202,
        sig: keys[0]
            .sign(&MigrationCert::commit_digest(&aid_thr1, &ph2, 2, &ish))
            .to_bytes(),
    };
    let (rev2_thr2, _) =
        assemble_migrated_manifest(&rev1_1srv, &aid_thr1, prop2, ish, acks2, vec![c2]).unwrap();

    let mut w = setup_in_memory_wallet(bob);
    let mut v_thr = v0;
    v_thr.layer2_anchor = Some(aid_thr1);
    w.profile
        .l2_anchor_manifests
        .insert(hex::encode(aid_thr1), rev2_thr2);
    w.voucher_store.vouchers.insert(
        "lid_15b".into(),
        VoucherInstance {
            voucher: v_thr,
            status: VoucherStatus::Active,
            local_instance_id: "lid_15b".into(),
        },
    );
    let res_15b = w
        .reconcile_voucher_hop_entry(
            bob,
            "lid_15b",
            0,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 1,
                total_servers: 1,
                threshold: 1,
            },
            Some(&rev1_1srv),
            0,
        )
        .unwrap();
    assert!(
        matches!(res_15b, VoucherReconciliationResult::Inconclusive { .. }),
        "#15b: stale passed rev1 must not bypass local rev2 threshold=2, got {res_15b:?}"
    );
}

#[test]
fn b_15c_tier1_unreadable_conflict_quarantines_local_split_siblings() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (v0, rev1, _keys, anchor_id, mut causal_map, rms) = setup_anchored_init_for_hop0(84);
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let hk0 = derive_holder_key(&v0, &alice.signing_key);
    let (v_split_a, secrets) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk0,
        &bob.user_id,
        "20.00",
        Some(false),
    )
    .unwrap();
    let ch_seed: [u8; 32] = bs58::decode(secrets.change_seed.as_deref().unwrap())
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let hk_ch = derive_owned_ephemeral_key(&alice.signing_key, &ch_seed).unwrap();
    let (v_split_b, _) = Voucher::create_transaction(
        &v_split_a,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &hk_ch,
        &bob.user_id,
        "30.00",
        Some(false),
    )
    .unwrap();

    let p1 = create_output_proof(&v_split_a, &hk0).unwrap();
    causal_map.insert(v_split_a.transactions[1].t_id.clone(), p1);

    let slot0 = derive_slot(
        &anchor_id,
        &derive_challenge_tag_bytes(&v0.transactions[0]).unwrap(),
    );
    let slot1 = derive_slot(
        &anchor_id,
        &derive_challenge_tag_bytes(&v_split_a.transactions[1]).unwrap(),
    );
    let garbage_payload = [0xAAu8; 361];
    let mut poisoned_entry = LockEntry {
        slot: slot1,
        parent_slot: slot0,
        output_branch: 0,
        depth: 1,
        child_lock: [0x55; 32],
        sender_pubkey: hk0.verifying_key().to_bytes(),
        receiver_pubkey_hash: [0x11; 32],
        change_pubkey_hash: None,
        causal_sig: [0; 64],
        root_mig_sig: None,
        encrypted_payload: garbage_payload,
        pow_nonce: 0,
    };
    let dig15c = poisoned_entry.causal_proof(anchor_id).digest().unwrap();
    poisoned_entry.causal_sig = hk0.sign(&dig15c).to_bytes();

    let mut w = setup_in_memory_wallet(bob);
    w.profile.l2_causal_outputs = causal_map;
    w.profile
        .l2_root_mig_sigs
        .insert(v0.transactions[0].t_id.clone(), hex::encode(rms));
    w.profile
        .l2_anchor_manifests
        .insert(hex::encode(anchor_id), rev1.clone());
    w.voucher_store.vouchers.insert(
        "sib_a".into(),
        VoucherInstance {
            voucher: v_split_a,
            status: VoucherStatus::Active,
            local_instance_id: "sib_a".into(),
        },
    );
    w.voucher_store.vouchers.insert(
        "sib_b".into(),
        VoucherInstance {
            voucher: v_split_b,
            status: VoucherStatus::Active,
            local_instance_id: "sib_b".into(),
        },
    );

    let res_15c = w
        .reconcile_voucher_hop_entry(
            bob,
            "sib_a",
            1,
            ObservedSlotState::Entry(&poisoned_entry),
            Some(&rev1),
            0,
        )
        .unwrap();
    assert!(matches!(
        res_15c,
        VoucherReconciliationResult::ConflictDetected { .. }
    ));
    assert!(matches!(
        w.voucher_store.vouchers["sib_a"].status,
        VoucherStatus::Quarantined { .. }
    ));
    assert!(
        matches!(
            w.voucher_store.vouchers["sib_b"].status,
            VoucherStatus::Quarantined { .. }
        ),
        "#15c: split sibling sib_b must ALSO quarantine on Tier-1 conflict"
    );
}

#[test]
fn b_18a_foreign_endorsement_stays_in_witness_store() {
    let bob = &ACTORS.bob.identity;
    let alice = &ACTORS.alice.identity;
    let hacker = &ACTORS.hacker.identity;
    let mut w = setup_in_memory_wallet(bob);

    let [fp1, fp2] = make_conflicting_fingerprint_pair(&hacker.signing_key, 808, 1, 2);
    let mut w_proof = create_proof_of_double_spend(
        hacker.user_id.clone(),
        fp1.ds_tag.clone(),
        fp1.ds_tag.clone(),
        vec![Transaction::default(), Transaction::default()],
        "2099-01-01T00:00:00Z".into(),
        alice,
        false,
    )
    .unwrap();
    w_proof.fingerprints = vec![fp1, fp2];
    assert!(w.witness_proof_store.insert_live_witness(w_proof.clone()));

    let mut w_alice = setup_in_memory_wallet(alice);
    w_alice
        .witness_proof_store
        .insert_live_witness(w_proof.clone());
    let end = w_alice
        .create_resolution_endorsement(alice, &w_proof.proof_id, Some("ok now".into()))
        .unwrap();
    w.add_resolution_endorsement(end).unwrap();
    assert!(
        !w.proof_store.proofs.contains_key(&w_proof.proof_id),
        "#18: must NOT promote witness proof into Sealed proof_store"
    );
    assert_eq!(
        w.witness_proof_store
            .find_by_proof_id(&w_proof.proof_id)
            .and_then(|p| p.resolutions.as_ref())
            .map_or(0, Vec::len),
        1
    );
}

#[test]
fn b_18b_reimport_preserves_local_override_and_skips_quarantine() {
    let bob = &ACTORS.bob.identity;
    let alice = &ACTORS.alice.identity;
    let charlie = &ACTORS.charlie.identity;
    let hacker = &ACTORS.hacker.identity;
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let v0 = create_voucher_for_manipulation(
        NewVoucherData {
            nominal_value: ValueDefinition {
                amount: "40.00".into(),
                ..Default::default()
            },
            creator_profile: PublicProfile {
                id: Some(hacker.user_id.clone()),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &hacker.signing_key,
    );
    let hk = derive_holder_key(&v0, &hacker.signing_key);
    let (v_charlie, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &hacker.user_id,
        &hacker.signing_key,
        &hk,
        &charlie.user_id,
        "40.00",
        Some(false),
    )
    .unwrap();
    let (v_bob, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &hacker.user_id,
        &hacker.signing_key,
        &hk,
        &bob.user_id,
        "40.00",
        Some(false),
    )
    .unwrap();
    assert!(v_charlie.transactions[1].t_time <= v_bob.transactions[1].t_time);
    let fp_bob = create_fingerprint_for_transaction(&v_bob.transactions[1], &v_bob).unwrap();
    let fp_charlie =
        create_fingerprint_for_transaction(&v_charlie.transactions[1], &v_charlie).unwrap();
    let fork_prev = v_bob.transactions[1].prev_hash.clone();
    let mut soft_proof = create_proof_of_double_spend(
        hacker.user_id.clone(),
        fork_prev.clone(),
        fp_bob.ds_tag.clone(),
        vec![],
        "2028-01-01T00:00:00Z".into(),
        bob,
        false,
    )
    .unwrap();
    soft_proof.fingerprints = vec![fp_bob.clone()];
    // Under #4, proof_id binds (sender_ephemeral_pub, commitment_c) even for 1-fingerprint soft proofs.
    soft_proof.proof_id = human_money_core::services::conflict_manager::derive_proof_id(
        &hacker.user_id,
        &fp_bob.ds_tag,
        &fp_bob.sender_ephemeral_pub,
        &fp_bob.commitment_c,
        false,
    )
    .unwrap();
    let proof_id = soft_proof.proof_id.clone();

    let mut w = setup_in_memory_wallet(bob);
    w.proof_store.proofs.insert(
        proof_id.clone(),
        ProofStoreEntry {
            proof: soft_proof,
            local_override: true,
            local_note: Some("cleared".into()),
            conflict_role: ConflictRole::Victim,
            origin: ProofOrigin::Local,
        },
    );
    w.voucher_store.vouchers.insert(
        "lid_released".into(),
        VoucherInstance {
            voucher: v_bob.clone(),
            status: VoucherStatus::Active,
            local_instance_id: "lid_released".into(),
        },
    );
    let mut upgrade_proof = create_proof_of_double_spend(
        hacker.user_id.clone(),
        fork_prev,
        fp_bob.ds_tag.clone(),
        vec![
            v_bob.transactions[1].clone(),
            v_charlie.transactions[1].clone(),
        ],
        "2099-01-01T00:00:00Z".into(),
        alice,
        false,
    )
    .unwrap();
    upgrade_proof.fingerprints = vec![fp_bob, fp_charlie];
    resign_proof_of_double_spend(&mut upgrade_proof, alice).unwrap();
    let upgrade_proof_id = upgrade_proof.proof_id.clone();
    assert_eq!(upgrade_proof_id, proof_id);
    w.import_proof(upgrade_proof, bob).unwrap();
    assert!(
        w.proof_store.proofs[&proof_id].local_override,
        "#18: upgrade re-import must preserve local_override"
    );
    assert!(
        matches!(
            w.voucher_store.vouchers["lid_released"].status,
            VoucherStatus::Active
        ),
        "#18: must NOT re-quarantine released Active voucher"
    );
}

#[test]
fn b_18c_self_healing_quarantine_stamps_conflict_tx_id() {
    let dir = TempDir::new().unwrap();
    let storage_path = dir.path();
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let stds = freetaler_standards();
    let toml_str = stds.values().next().unwrap().clone();
    let (mut app, profile_info) =
        setup_service_with_profile(storage_path, &ACTORS.alice, "Alice", "pw");
    let alice_app_did = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let original_voucher = app
        .create_new_voucher(
            &toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_app_did),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "25.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("pw"),
        )
        .unwrap();
    let orig_last_tid = original_voucher.transactions.last().unwrap().t_id.clone();
    let orig_lid = human_money_core::wallet::Wallet::calculate_local_instance_id(
        &original_voucher,
        &app.with_wallet(|w| w.get_user_id().to_string()).unwrap(),
    )
    .unwrap();

    // Legitimate first spend archives the voucher and records own_fingerprints.
    app.create_transfer_bundle(
        MultiTransferRequest::new(
            bob.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: orig_lid.clone(),
                amount_to_send: "25.00".into(),
            }],
        ),
        &stds,
        None,
        Some("pw"),
    )
    .unwrap();
    app.logout();

    // Simulate stale restore of the already-spent initial state in storage.
    let profile_path = storage_path.join(&profile_info.folder_name);
    let mut storage = human_money_core::storage::file_storage::FileStorage::new(&profile_path);
    let auth = human_money_core::storage::AuthMethod::Password("pw");
    let (mut wallet, identity) =
        human_money_core::wallet::Wallet::load(&storage, &auth, "test-id".to_string()).unwrap();
    wallet.add_voucher_instance(orig_lid.clone(), original_voucher, VoucherStatus::Active);
    wallet.save(&mut storage, &identity, &auth).unwrap();
    human_money_core::storage::seal_service::SealService::persist_seal_for_wallet_state(
        &mut storage,
        &identity,
        &auth,
        &wallet,
    )
    .unwrap();

    let mut app = human_money_core::app_service::AppService::new(storage_path).unwrap();
    app.login(
        &profile_info.folder_name,
        "pw",
        false,
        "test-id".to_string(),
    )
    .unwrap();

    let heal_err = app
        .create_transfer_bundle(
            MultiTransferRequest::new(
                charlie.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: orig_lid.clone(),
                    amount_to_send: "25.00".into(),
                }],
            ),
            &stds,
            None,
            Some("pw"),
        )
        .expect_err("own prior spend must trigger DoubleSpendAttemptBlocked self-healing");
    assert!(matches!(heal_err, Error::DoubleSpendAttemptBlocked { .. }));
    let healed_status = app
        .with_wallet(|wal| wal.voucher_store.vouchers[&orig_lid].status.clone())
        .unwrap();
    let expected_own_spend_tid = app
        .with_wallet(|wal| {
            wal.own_fingerprints
                .history
                .values()
                .flatten()
                .find(|fp| fp.t_id != orig_last_tid)
                .map(|fp| fp.t_id.clone())
                .expect("promoted own prior spend fingerprint must exist")
        })
        .unwrap();
    assert!(
        matches!(healed_status, VoucherStatus::Quarantined { conflict_tx_id: Some(ref tid), .. } if tid == &expected_own_spend_tid),
        "W8-#11a: self-healing quarantine must stamp conflict_tx_id = Some(fp.t_id) (outgoing tip spend), got {healed_status:?}"
    );
}
