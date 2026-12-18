//! Paket 2B (Grundregeln 2 & 3) invariant tests — B1, B2, #1, #2a, #2b, #4, #14, #16, #18.

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::{AppService, VoucherCheckoutTrustPolicy};
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::layer2_api::{
    AnchorManifest, GenesisTicket, L2ProcessingOutcome, LockEntry, LockPubKey, LockReceipt,
    LockReceiptKind,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::signature::SigningRequestBundle;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::services::crypto::{decode_bs58_fixed, derive_ephemeral_key_pair};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, build_hop_lock_entry, build_per_server_chunked_batch_requests,
    build_voucher_lock_batch, compute_voucher_expected_hop_locks, derive_anchor_mig_signing_key,
    derive_challenge_tag_bytes, evaluate_voucher_chain_checkout,
    filter_valid_genesis_tickets_for_voucher, sign_root_mig_auth, verify_competing_causal_conflict,
    verify_lock_entry_proof,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, build_creator_rotation_proposal,
};
use human_money_core::services::utils::current_unix_timestamp_ms;
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, derive_holder_key,
    setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::causal::{CausalOutputProof, HOP_ENCRYPTED_PAYLOAD_LEN, hash_encrypted_payload};
use humoco_proto::{
    AnchorAuthority, CommitteeSignature, ImportAck, MigrationCert, NominatedBy, derive_bucket,
    derive_slot, encode_quarter, rotation::compute_import_union_state_hash,
};
use std::collections::{BTreeMap, HashMap};
use tempfile::TempDir;

fn freetaler_standards() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn make_3_server_manifest(
    seed: u8,
    creator_mig_pub: [u8; 32],
    cosigner_mig_pub: [u8; 32],
    retain_q: u16,
) -> (
    AnchorManifest,
    Vec<GenesisTicket>,
    [SigningKey; 3],
    [u8; 32],
) {
    let keys = [
        SigningKey::from_bytes(&[seed; 32]),
        SigningKey::from_bytes(&[seed + 1; 32]),
        SigningKey::from_bytes(&[seed + 2; 32]),
    ];
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![
            signed_server_entry(
                format!("https://s{seed}a.example/sync.php"),
                format!("https://s{seed}a.example/locks"),
                &keys[0],
                keys[0].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
            signed_server_entry(
                format!("https://s{seed}b.example/sync.php"),
                format!("https://s{seed}b.example/locks"),
                &keys[1],
                keys[1].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
            signed_server_entry(
                format!("https://s{seed}c.example/sync.php"),
                format!("https://s{seed}c.example/locks"),
                &keys[2],
                keys[2].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
        ],
        authority: AnchorAuthority {
            creator_mig_pub,
            cosigner_mig_pubs: vec![cosigner_mig_pub],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000 + u64::from(seed),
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
    (manifest, tickets, keys, anchor_id)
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

fn mint_guaranteed_voucher_on_app(
    app: &mut AppService,
    pw: &str,
    anchor_id: [u8; 32],
    amount: &str,
) -> (Voucher, String) {
    let stds = freetaler_standards();
    let toml = stds.values().next().unwrap();
    let creator_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = app
        .create_new_voucher(
            toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(creator_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: amount.into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let gsig = test_utils::create_guarantor_signature_with_time(
        &v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    let detached = human_money_core::models::signature::DetachedSignature::new(gsig);
    let gwallet = test_utils::setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
    let gsig_bytes = gwallet
        .create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &v,
            detached,
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    app.process_and_attach_signature(&gsig_bytes, &stds, None, Some(pw))
        .unwrap();
    app.with_wallet(|w| {
        w.voucher_store
            .vouchers
            .iter()
            .find(|(_, inst)| inst.voucher.voucher_id == v.voucher_id)
            .map(|(lid, inst)| (inst.voucher.clone(), lid.clone()))
            .unwrap()
    })
    .unwrap()
}

#[allow(clippy::type_complexity)]
fn make_2hop_anchored_voucher(
    seed: u8,
) -> (
    Voucher,
    AnchorManifest,
    [SigningKey; 3],
    [u8; 32],
    BTreeMap<String, CausalOutputProof>,
    [u8; 64],
    human_money_core::services::crypto::EphemeralKey,
) {
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let cmig = SigningKey::from_bytes(&[seed.wrapping_add(40); 32]);
    let gmig = SigningKey::from_bytes(&[seed.wrapping_add(50); 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, _, keys, anchor_id) = make_3_server_manifest(
        seed,
        cmig.verifying_key().to_bytes(),
        gmig.verifying_key().to_bytes(),
        retain_q,
    );
    let mut v0 = Voucher::create_with_key(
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
    v0.signatures
        .push(test_utils::create_guarantor_signature_with_time(
            &v0,
            &ACTORS.male_guarantor.identity,
            "Martin",
            "guarantor",
            "1",
            &v0.creation_date,
        ));
    let nonce = decode_bs58_fixed::<16>(&v0.voucher_nonce, "nonce").unwrap();
    let (gen_sk, _) = derive_ephemeral_key_pair(&alice.signing_key, &nonce, "genesis").unwrap();
    let p0 = create_output_proof(&v0, &gen_sk).unwrap();
    let init_t_id = v0.transactions[0].t_id.clone();
    let ds0 = decode_bs58_fixed::<32>(&init_t_id, "init.t_id").unwrap();
    let slot0 = derive_slot(&anchor_id, &ds0);
    let gen_pub = decode_bs58_fixed::<32>(
        v0.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    let rms = sign_root_mig_auth(&cmig, &anchor_id, &slot0, &gen_pub);

    let holder_key = derive_holder_key(&v0, &alice.signing_key);
    let (v1, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice.user_id,
        &alice.signing_key,
        &holder_key,
        &bob.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();
    let p1 = create_output_proof(&v1, &holder_key).unwrap();
    let mut causal = BTreeMap::new();
    causal.insert(init_t_id, p0);
    causal.insert(v1.transactions[1].t_id.clone(), p1);
    (v1, manifest, keys, anchor_id, causal, rms, holder_key)
}

#[test]
fn b1_third_party_encrypted_payload_tamper_rejected_before_aead() {
    human_money_core::set_signature_bypass(false);
    let (v1, manifest, _, anchor_id, causal, _, _) = make_2hop_anchored_voucher(10);
    let valid = build_hop_lock_entry(&v1, 1, &causal, None, 0).unwrap();
    let ds1 = derive_challenge_tag_bytes(&v1.transactions[1]).unwrap();
    let expected_eh = valid.entry_hash().unwrap();

    // Positive control: authentic entry passes verify_lock_entry_proof.
    let expected_l2_vid =
        human_money_core::services::l2_gateway::extract_layer2_voucher_id(&v1).unwrap();
    let v_secret = human_money_core::services::l2_gateway::extract_hop_aead_secret(&v1).unwrap();
    verify_lock_entry_proof(
        &valid,
        &anchor_id,
        &v_secret,
        &ds1,
        &expected_l2_vid,
        Some(&manifest.authority.creator_mig_pub),
        Some(&valid.sender_pubkey),
        0,
        v1.transactions[0].deletable_at.as_deref(),
        v1.transactions[0].receiver_commitment_hash.as_deref(),
        v1.non_redeemable_test_voucher,
    )
    .expect("authentic hop entry must verify");

    // Third party mutates 1 bit of encrypted_payload without sender key -> rejected as InvalidL2Proof.
    let mut tampered = valid.clone();
    tampered.encrypted_payload[7] ^= 0x80;
    assert_eq!(
        verify_competing_causal_conflict(
            &anchor_id,
            &ds1,
            &tampered,
            &v1,
            Some(&expected_eh),
            Some(&manifest.authority.creator_mig_pub),
            0,
        )
        .unwrap_err(),
        VoucherCoreError::Validation(ValidationError::InvalidL2Proof)
    );
}

#[test]
fn b1_sender_signed_same_child_lock_poisoned_payload_caught_by_tier1() {
    human_money_core::set_signature_bypass(false);
    let (v1, manifest, _, anchor_id, causal, _, holder_key) = make_2hop_anchored_voucher(20);
    let valid = build_hop_lock_entry(&v1, 1, &causal, None, 0).unwrap();
    let ds1 = derive_challenge_tag_bytes(&v1.transactions[1]).unwrap();
    let expected_eh = valid.entry_hash().unwrap();

    // Malicious sender signs a second entry with IDENTICAL child_lock but poisoned encrypted_payload!
    let mut poisoned_entry = valid.clone();
    poisoned_entry.encrypted_payload = [0xDE; HOP_ENCRYPTED_PAYLOAD_LEN];
    let poisoned_causal = CausalOutputProof {
        anchor_id,
        slot: poisoned_entry.slot,
        parent_slot: poisoned_entry.parent_slot,
        output_branch: poisoned_entry.output_branch,
        depth: poisoned_entry.depth,
        child_lock: poisoned_entry.child_lock,
        sender_pubkey: poisoned_entry.sender_pubkey,
        receiver_pubkey_hash: poisoned_entry.receiver_pubkey_hash,
        change_pubkey_hash: poisoned_entry.change_pubkey_hash,
        encrypted_payload_hash: hash_encrypted_payload(&poisoned_entry.encrypted_payload),
        causal_sig: [0u8; 64],
    };
    poisoned_entry.causal_sig = holder_key
        .sign(&poisoned_causal.digest().unwrap())
        .to_bytes();

    // Tier 1 MUST detect this as a valid competing causal conflict even with same child_lock and garbage AEAD!
    let conflict = verify_competing_causal_conflict(
        &anchor_id,
        &ds1,
        &poisoned_entry,
        &v1,
        Some(&expected_eh),
        Some(&manifest.authority.creator_mig_pub),
        0,
    )
    .expect("B1: sender-signed differing encrypted_payload with same child_lock must trigger Tier-1 conflict");
    assert_eq!(conflict.hop_index, 1);
    assert_ne!(conflict.entry_hash, expected_eh);
}

#[allow(clippy::type_complexity)]
fn build_n_hop_anchored_voucher(
    seed: u8,
    transfers: usize,
) -> (
    Voucher,
    AnchorManifest,
    Vec<GenesisTicket>,
    [SigningKey; 3],
    [u8; 32],
    BTreeMap<String, CausalOutputProof>,
    [u8; 64],
) {
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let cmig = SigningKey::from_bytes(&[seed; 32]);
    let gmig = SigningKey::from_bytes(&[seed + 1; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, tickets, keys, anchor_id) = make_3_server_manifest(
        seed,
        cmig.verifying_key().to_bytes(),
        gmig.verifying_key().to_bytes(),
        retain_q,
    );
    let mut voucher = Voucher::create_with_key(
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
    voucher
        .signatures
        .push(test_utils::create_guarantor_signature_with_time(
            &voucher,
            &ACTORS.male_guarantor.identity,
            "Martin",
            "guarantor",
            "1",
            &voucher.creation_date,
        ));
    let nonce = decode_bs58_fixed::<16>(&voucher.voucher_nonce, "nonce").unwrap();
    let (gen_sk, _) = derive_ephemeral_key_pair(&alice.signing_key, &nonce, "genesis").unwrap();
    let mut causal = BTreeMap::new();
    causal.insert(
        voucher.transactions[0].t_id.clone(),
        create_output_proof(&voucher, &gen_sk).unwrap(),
    );
    let ds0 = decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "t0").unwrap();
    let slot0 = derive_slot(&anchor_id, &ds0);
    let gen_pub = decode_bs58_fixed::<32>(
        voucher.transactions[0]
            .sender_ephemeral_pub
            .as_deref()
            .unwrap(),
        "gp",
    )
    .unwrap();
    let rms = sign_root_mig_auth(&cmig, &anchor_id, &slot0, &gen_pub);

    let mut cur_holder_id = alice;
    let mut cur_key = derive_holder_key(&voucher, &alice.signing_key);
    for step in 0..transfers {
        let next_holder = if step % 2 == 0 { bob } else { alice };
        let (next_v, _) = Voucher::create_transaction(
            &voucher,
            std_def,
            &cur_holder_id.user_id,
            &cur_holder_id.signing_key,
            &cur_key,
            &next_holder.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let proof = create_output_proof(&next_v, &cur_key).unwrap();
        causal.insert(next_v.transactions.last().unwrap().t_id.clone(), proof);
        let next_seed = next_v
            .transactions
            .last()
            .unwrap()
            .privacy_guard
            .as_deref()
            .map(|g| {
                let pt = human_money_core::services::crypto::decrypt_recipient_payload(
                    g,
                    &next_holder.signing_key,
                )
                .unwrap();
                let rp: human_money_core::models::voucher::RecipientPayload =
                    serde_json::from_slice(&pt).unwrap();
                decode_bs58_fixed::<32>(&rp.next_key_seed, "seed").unwrap()
            })
            .unwrap();
        cur_key = human_money_core::services::crypto::derive_owned_ephemeral_key(
            &next_holder.signing_key,
            &next_seed,
        )
        .unwrap();
        cur_holder_id = next_holder;
        voucher = next_v;
    }
    (voucher, manifest, tickets, keys, anchor_id, causal, rms)
}

#[test]
fn b2_deep_chain_exceeding_64_hops_chunks_cleanly_and_confirms_full_chain() {
    human_money_core::set_signature_bypass(false);
    let (voucher, manifest, tickets, keys, anchor_id, causal, rms) =
        build_n_hop_anchored_voucher(30, 69);
    let retain_q = manifest.retain_until_quarter;
    let entries = build_voucher_lock_batch(&voucher, 0, &causal, Some(rms), 0).unwrap();
    assert_eq!(entries.len(), 70);
    let req_nonce = [0x61; 32];
    let waves = build_per_server_chunked_batch_requests(
        &anchor_id,
        &manifest,
        &tickets,
        &entries,
        &req_nonce,
        &HashMap::new(),
        &[],
        &[],
        false,
        0,
    )
    .unwrap();
    assert_eq!(waves.len(), 2, "70 entries must split into 64 + 6 waves");
    assert_eq!(waves[0][0].1.entries.len(), 64);
    assert_eq!(waves[1][0].1.entries.len(), 6);

    let expected_hops = compute_voucher_expected_hop_locks(&voucher, &causal, Some(rms)).unwrap();
    let mut receipts = Vec::new();
    for hop in &expected_hops {
        for sk in &keys[1..3] {
            receipts.push(sign_receipt(
                sk,
                LockReceiptKind::FirstWrite,
                &anchor_id,
                retain_q,
                1,
                hop.slot,
                hop.child_lock,
                hop.expected_entry_hash,
                req_nonce,
            ));
        }
    }
    let trusted: Vec<LockPubKey> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
    let policy = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &gids,
    };
    let ok = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &req_nonce,
        &receipts,
        &[],
        policy,
    );
    assert!(matches!(ok, L2ProcessingOutcome::Confirmed { .. }));

    // Negative control: omitting hop 0 receipts MUST stay Yellow (no ancestor skip).
    let without_hop0: Vec<LockReceipt> = receipts
        .into_iter()
        .filter(|r| r.slot != expected_hops[0].slot)
        .collect();
    let missing = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &req_nonce,
        &without_hop0,
        &[],
        policy,
    );
    assert!(matches!(missing, L2ProcessingOutcome::Yellow { .. }));
}

#[test]
fn bug1_and_bug2a_untrusted_ancestor_and_poisoned_ancestor_entry_hash_rejected() {
    human_money_core::set_signature_bypass(false);
    let (v1, manifest, keys, anchor_id, causal, rms, _) = make_2hop_anchored_voucher(40);
    let expected_hops = compute_voucher_expected_hop_locks(&v1, &causal, Some(rms)).unwrap();
    let retain_q = manifest.retain_until_quarter;
    let nonce = [0x71; 32];
    let trusted: Vec<LockPubKey> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
    let policy = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &gids,
    };
    let h0 = &expected_hops[0];
    let h1 = &expected_hops[1];
    let h1_green = [
        sign_receipt(
            &keys[1],
            LockReceiptKind::FirstWrite,
            &anchor_id,
            retain_q,
            1,
            h1.slot,
            h1.child_lock,
            h1.expected_entry_hash,
            nonce,
        ),
        sign_receipt(
            &keys[2],
            LockReceiptKind::FirstWrite,
            &anchor_id,
            retain_q,
            1,
            h1.slot,
            h1.child_lock,
            h1.expected_entry_hash,
            nonce,
        ),
    ];

    // #1: Ancestor hop 0 only has s0 (unpinned Creator) + s1 (Cosigner) -> fails Green-Rule (Yellow!).
    let mut untrusted_anc = h1_green.to_vec();
    untrusted_anc.push(sign_receipt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        h0.slot,
        h0.child_lock,
        h0.expected_entry_hash,
        nonce,
    ));
    untrusted_anc.push(sign_receipt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        h0.slot,
        h0.child_lock,
        h0.expected_entry_hash,
        nonce,
    ));
    let out_bug1 = evaluate_voucher_chain_checkout(
        &v1,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &untrusted_anc,
        &[],
        policy,
    );
    assert!(
        matches!(out_bug1, L2ProcessingOutcome::Yellow { .. }),
        "got {out_bug1:?}"
    );

    // #2a: Ancestor hop 0 has matching child_lock on s1+s2, but poisoned entry_hash -> Quarantined!
    let mut wrong_eh_anc = h1_green.to_vec();
    wrong_eh_anc.push(sign_receipt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        h0.slot,
        h0.child_lock,
        [0xEE; 32],
        nonce,
    ));
    wrong_eh_anc.push(sign_receipt(
        &keys[2],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        h0.slot,
        h0.child_lock,
        [0xEE; 32],
        nonce,
    ));
    let out_bug2a = evaluate_voucher_chain_checkout(
        &v1,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &wrong_eh_anc,
        &[],
        policy,
    );
    assert!(
        matches!(out_bug2a, L2ProcessingOutcome::Quarantined { .. }),
        "got {out_bug2a:?}"
    );

    // Positive control: both hop 0 and hop 1 have exact expected_entry_hash on s1+s2 -> Confirmed!
    let mut full_green = h1_green.to_vec();
    full_green.push(sign_receipt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        h0.slot,
        h0.child_lock,
        h0.expected_entry_hash,
        nonce,
    ));
    full_green.push(sign_receipt(
        &keys[2],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        h0.slot,
        h0.child_lock,
        h0.expected_entry_hash,
        nonce,
    ));
    let out_ok = evaluate_voucher_chain_checkout(
        &v1,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &full_green,
        &[],
        policy,
    );
    assert!(
        matches!(out_ok, L2ProcessingOutcome::Confirmed { .. }),
        "got {out_ok:?}"
    );
}

#[test]
fn bug2b_poisoned_aead_competing_entry_quarantines_intent_and_split_change() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw-2b";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let (bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
    let bob_did = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let anchor_nonce = b"paket2-bug2b-anchor";
    let cmig_pub = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_signing_key(id, anchor_nonce).map(|sk| sk.verifying_key().to_bytes())
        })
        .unwrap()
        .unwrap();
    let gmig = SigningKey::from_bytes(&[65; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, tickets, keys, anchor_id) =
        make_3_server_manifest(60, cmig_pub, gmig.verifying_key().to_bytes(), retain_q);
    alice
        .register_l2_anchor_template_with_nonce(
            manifest.clone(),
            tickets,
            Some(anchor_nonce),
            Some(pw),
        )
        .unwrap();

    let (v0, lid0) = mint_guaranteed_voucher_on_app(&mut alice, pw, anchor_id, "100.00");
    let holder_key = alice
        .with_wallet_and_identity(|_, id| derive_holder_key(&v0, &id.signing_key))
        .unwrap();

    // Split transfer: 40 to Bob, 60 change stays with Alice under unresolved intent!
    alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_did,
                vec![SourceTransfer {
                    local_instance_id: lid0.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &freetaler_standards(),
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let intent = alice.pending_l2_send_intent(&lid0).unwrap();
    let change_lid = intent
        .created_change_local_id
        .clone()
        .expect("split change local_id");
    let honest_hop1 = intent.entries[1].clone();

    // Craft a Tier-1-valid competing LockEntry signed by holder_key with POISONED unreadable AEAD!
    let mut poisoned_comp = honest_hop1.clone();
    poisoned_comp.child_lock = [0xAB; 32];
    poisoned_comp.encrypted_payload = [0xFA; HOP_ENCRYPTED_PAYLOAD_LEN];
    let comp_causal = CausalOutputProof {
        anchor_id,
        slot: poisoned_comp.slot,
        parent_slot: poisoned_comp.parent_slot,
        output_branch: poisoned_comp.output_branch,
        depth: poisoned_comp.depth,
        child_lock: poisoned_comp.child_lock,
        sender_pubkey: poisoned_comp.sender_pubkey,
        receiver_pubkey_hash: poisoned_comp.receiver_pubkey_hash,
        change_pubkey_hash: poisoned_comp.change_pubkey_hash,
        encrypted_payload_hash: hash_encrypted_payload(&poisoned_comp.encrypted_payload),
        causal_sig: [0u8; 64],
    };
    poisoned_comp.causal_sig = holder_key.sign(&comp_causal.digest().unwrap()).to_bytes();
    let comp_eh = poisoned_comp.entry_hash().unwrap();

    let nonce = [0x82; 32];
    let conflict_r = sign_receipt(
        &keys[1],
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        retain_q,
        1,
        poisoned_comp.slot,
        poisoned_comp.child_lock,
        comp_eh,
        nonce,
    );
    let (res, _) = alice
        .record_intent_server_receipts(
            &lid0,
            &nonce,
            &[conflict_r],
            &[poisoned_comp],
            current_unix_timestamp_ms(),
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(res, Some(IntentTerminalResolution::Conflicted { .. })),
        "#2b: poisoned-AEAD competing entry must resolve intent as Conflicted, got {res:?}"
    );
    alice
        .with_wallet(|w| {
            assert!(
                matches!(
                    w.voucher_store.vouchers[&change_lid].status,
                    VoucherStatus::Quarantined { .. }
                ),
                "#2b: split change voucher must be Quarantined on Tier-1 conflict"
            );
        })
        .unwrap();
}

fn rotate_rev1_to_rev2_creator_swap(
    anchor_id: [u8; 32],
    rev1: &AnchorManifest,
    keys: &[SigningKey; 3],
    cmig: &SigningKey,
    retain_q: u16,
) -> AnchorManifest {
    let sk4 = SigningKey::from_bytes(&[79; 32]);
    let s4 = signed_server_entry(
        "https://s79.example/sync.php",
        "https://s79.example/locks",
        &sk4,
        sk4.verifying_key().to_bytes(),
        NominatedBy::Creator,
    );
    let prop = build_creator_rotation_proposal(
        anchor_id,
        rev1,
        2,
        vec![s4, rev1.servers[1].clone(), rev1.servers[2].clone()],
        1_760_300_000,
        cmig,
    )
    .unwrap();
    let ph = prop.core_digest().unwrap();
    let sh = compute_import_union_state_hash(&anchor_id, 2, None, &BTreeMap::new()).unwrap();
    let acks: Vec<_> = [&sk4, &keys[1], &keys[2]]
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id,
                proposal_hash: ph,
                to_rev: 2,
                imported_state_hash: sh,
                retain_until_quarter: retain_q,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: 1_760_300_010,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let cd = MigrationCert::commit_digest(&anchor_id, &ph, 2, &sh);
    let csigs: Vec<_> = [&keys[0], &keys[1]]
        .iter()
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: 1_760_300_010,
            sig: sk.sign(&cd).to_bytes(),
        })
        .collect();
    assemble_migrated_manifest(rev1, &anchor_id, prop, sh, acks, csigs)
        .unwrap()
        .0
}

#[test]
fn bug4_stale_manifest_rejected_when_wallet_already_knows_newer_revision() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw-bug4";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
    let bob_did = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let anchor_nonce = b"paket2-bug4-stale";
    let cmig = alice
        .with_wallet_and_identity(|_, id| derive_anchor_mig_signing_key(id, anchor_nonce))
        .unwrap()
        .unwrap();
    let gmig = SigningKey::from_bytes(&[75; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (rev1, tickets, keys, anchor_id) = make_3_server_manifest(
        70,
        cmig.verifying_key().to_bytes(),
        gmig.verifying_key().to_bytes(),
        retain_q,
    );
    alice
        .register_l2_anchor_template_with_nonce(rev1.clone(), tickets, Some(anchor_nonce), Some(pw))
        .unwrap();
    let (_, lid) = mint_guaranteed_voucher_on_app(&mut alice, pw, anchor_id, "50.00");
    let stds = freetaler_standards();
    let bundle = alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_did,
                vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "50.00".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap()
        .bundle_bytes;

    let now_ms = current_unix_timestamp_ms();
    let (ctx_rev1, reqs_rev1) = bob
        .prepare_checkout_requests("p-stale", &bundle, 0, now_ms, &HashMap::new(), Some(pw))
        .unwrap();
    assert_eq!(ctx_rev1.manifest.revision, 1);

    let rev2 = rotate_rev1_to_rev2_creator_swap(anchor_id, &rev1, &keys, &cmig, retain_q);
    bob.update_l2_anchor_manifest(rev2, Some(pw)).unwrap();

    // Attempting to complete p-stale with rev-1 receipts while wallet knows rev-2 MUST fail closed (#4)!
    let mut rev1_receipts = Vec::new();
    for h in &reqs_rev1[0].1.entries {
        let e = LockEntry::from_wire_hex(h).unwrap();
        let eh = e.entry_hash().unwrap();
        for sk in &keys[1..3] {
            rev1_receipts.push(sign_receipt(
                sk,
                LockReceiptKind::FirstWrite,
                &anchor_id,
                retain_q,
                1,
                e.slot,
                e.child_lock,
                eh,
                ctx_rev1.recipient_nonce,
            ));
        }
    }
    let trusted: Vec<LockPubKey> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
    // Path A (#4): receive_bundle_with_companions with caller-supplied stale rev1 manifest MUST reject!
    let (init_tid, tip_tid) = alice
        .with_wallet(|w| {
            let v = &w.voucher_store.vouchers.values().next().unwrap().voucher;
            (
                v.transactions.first().unwrap().t_id.clone(),
                v.transactions.last().unwrap().t_id.clone(),
            )
        })
        .unwrap();
    let stale_gc = human_money_core::ReceiveGreenCheckout {
        voucher_init_t_id: &init_tid,
        voucher_tip_t_id: &tip_tid,
        manifest: &rev1,
        expected_recipient_nonce: &ctx_rev1.recipient_nonce,
        receipts: &rev1_receipts,
        base_trusted_servers: &trusted,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &gids,
        extra_excluded_pubs: &[],
    };
    let stale_ev = human_money_core::ReceiveL2Evidence {
        green_checkouts: &[stale_gc],
        ..Default::default()
    };
    let err_recv = bob
        .receive_bundle_with_companions(
            &bundle,
            &stds,
            None,
            Some(pw),
            false,
            Some(&stale_ev),
            |_, _| Ok(vec![]),
        )
        .unwrap_err();
    assert!(
        matches!(
            err_recv,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("stale AnchorManifest revision 1 rejected")
        ),
        "#4: stale manifest in receive_bundle_with_companions must be rejected, got {err_recv:?}"
    );

    // Path B (#4): complete_checkout_purchase with rev1 receipts after wallet learned rev2 MUST fail!
    let err_checkout = bob
        .complete_checkout_purchase(
            "p-stale",
            &bundle,
            &rev1_receipts,
            &[],
            &trusted,
            &[],
            &gids,
            &stds,
            now_ms + 50,
            Some(pw),
        )
        .unwrap_err();
    assert!(
        matches!(
            err_checkout,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
        ),
        "#4: rev1 receipts after rev2 upgrade must fail checkout, got {err_checkout:?}"
    );
}

#[test]
fn bug14_shared_anchor_preserves_distinct_bound_root_slot_tickets() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw-bug14";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let anchor_nonce = b"paket2-bug14-tickets";
    let cmig_pub = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_signing_key(id, anchor_nonce).map(|sk| sk.verifying_key().to_bytes())
        })
        .unwrap()
        .unwrap();
    let gmig = SigningKey::from_bytes(&[85; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, _, keys, anchor_id) =
        make_3_server_manifest(80, cmig_pub, gmig.verifying_key().to_bytes(), retain_q);
    alice
        .register_l2_anchor_template_with_nonce(
            manifest.clone(),
            vec![],
            Some(anchor_nonce),
            Some(pw),
        )
        .unwrap();
    let (v_a, _) = mint_guaranteed_voucher_on_app(&mut alice, pw, anchor_id, "20.00");
    let (v_b, _) = mint_guaranteed_voucher_on_app(&mut alice, pw, anchor_id, "30.00");
    let slot_a = derive_slot(
        &anchor_id,
        &decode_bs58_fixed::<32>(&v_a.transactions[0].t_id, "a").unwrap(),
    );
    let slot_b = derive_slot(
        &anchor_id,
        &decode_bs58_fixed::<32>(&v_b.transactions[0].t_id, "b").unwrap(),
    );
    assert_ne!(slot_a, slot_b);

    let mk_bound = |sk: &SigningKey, bound: [u8; 32]| {
        let mut t = GenesisTicket {
            anchor_id,
            retain_until_quarter: retain_q,
            issued_at: 1_760_000_100,
            lock_pub: sk.verifying_key().to_bytes(),
            bound_root_slot: Some(bound),
            sig: [0; 64],
        };
        t.sig = sk.sign(&t.digest()).to_bytes();
        t
    };
    let t_a = mk_bound(&keys[1], slot_a);
    let t_b = mk_bound(&keys[1], slot_b);

    // Register voucher A ticket, then voucher B ticket on the SAME anchor_id & lock_pub via template API (#14).
    alice
        .register_l2_anchor_template_with_nonce(
            manifest.clone(),
            vec![t_a],
            Some(anchor_nonce),
            Some(pw),
        )
        .unwrap();
    alice
        .register_l2_anchor_template_with_nonce(
            manifest.clone(),
            vec![t_b],
            Some(anchor_nonce),
            Some(pw),
        )
        .unwrap();

    alice
        .with_wallet(|w| {
            let stored = &w.profile.l2_genesis_tickets[&hex::encode(anchor_id)];
            assert_eq!(
                stored.len(),
                2,
                "#14: both bound tickets must coexist without overwriting"
            );
            let for_a =
                filter_valid_genesis_tickets_for_voucher(stored, &v_a, &anchor_id, &manifest);
            let for_b =
                filter_valid_genesis_tickets_for_voucher(stored, &v_b, &anchor_id, &manifest);
            assert_eq!(for_a.len(), 1);
            assert_eq!(for_a[0].bound_root_slot, Some(slot_a));
            assert_eq!(for_b.len(), 1);
            assert_eq!(for_b[0].bound_root_slot, Some(slot_b));
        })
        .unwrap();
}

#[test]
fn bug16_multi_voucher_checkout_isolates_per_voucher_trust_policies() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw-bug16";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
    let bob_did = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let retain_q = encode_quarter(2035, 4).unwrap();
    let n1 = b"paket2-bug16-a1";
    let n2 = b"paket2-bug16-a2";
    let c1_pub = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_signing_key(id, n1).map(|sk| sk.verifying_key().to_bytes())
        })
        .unwrap()
        .unwrap();
    let c2_pub = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_signing_key(id, n2).map(|sk| sk.verifying_key().to_bytes())
        })
        .unwrap()
        .unwrap();
    let g1 = SigningKey::from_bytes(&[95; 32]).verifying_key().to_bytes();
    let g2 = SigningKey::from_bytes(&[96; 32]).verifying_key().to_bytes();
    let (m1, t1, k1, a1) = make_3_server_manifest(90, c1_pub, g1, retain_q);
    let (m2, t2, k2, a2) = make_3_server_manifest(100, c2_pub, g2, retain_q);
    alice
        .register_l2_anchor_template_with_nonce(m1, t1, Some(n1), Some(pw))
        .unwrap();
    alice
        .register_l2_anchor_template_with_nonce(m2, t2, Some(n2), Some(pw))
        .unwrap();

    let (_, lid1) = mint_guaranteed_voucher_on_app(&mut alice, pw, a1, "20.00");
    let (_, lid2) = mint_guaranteed_voucher_on_app(&mut alice, pw, a2, "30.00");
    let stds = freetaler_standards();
    let bundle = alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_did,
                vec![
                    SourceTransfer {
                        local_instance_id: lid1,
                        amount_to_send: "20.00".into(),
                    },
                    SourceTransfer {
                        local_instance_id: lid2,
                        amount_to_send: "30.00".into(),
                    },
                ],
            ),
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap()
        .bundle_bytes;

    let now_ms = current_unix_timestamp_ms();
    let prepared = bob
        .prepare_multi_checkout_request_chunks(
            "p-bug16",
            &bundle,
            0,
            now_ms,
            &HashMap::new(),
            Some(pw),
        )
        .unwrap();
    assert_eq!(prepared.len(), 2);

    // Sign both vouchers ONLY on [Creator s0, Cosigner s1] (requires Creator s0 pinned!).
    let mut receipts = Vec::new();
    for ((ctx, waves), ks) in prepared.iter().zip([&k1, &k2]) {
        for h in &waves[0][0].1.entries {
            let e = LockEntry::from_wire_hex(h).unwrap();
            let eh = e.entry_hash().unwrap();
            for sk in &ks[0..2] {
                receipts.push(sign_receipt(
                    sk,
                    LockReceiptKind::FirstWrite,
                    &ctx.anchor_id,
                    retain_q,
                    1,
                    e.slot,
                    e.child_lock,
                    eh,
                    ctx.recipient_nonce,
                ));
            }
        }
    }
    let trusted1: Vec<LockPubKey> = k1.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let trusted2: Vec<LockPubKey> = k2.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let pin1 = [k1[0].verifying_key().to_bytes()];
    let pin2 = [k2[0].verifying_key().to_bytes()];
    let gids = [ACTORS.male_guarantor.identity.user_id.clone()];

    // #16: Pinning Creator s0 ONLY on voucher 0 (NOT voucher 1) MUST roll back the bundle!
    let err = bob
        .complete_multi_checkout_purchase_with_companions(
            "p-bug16",
            &bundle,
            &receipts,
            &[],
            &[
                VoucherCheckoutTrustPolicy {
                    base_trusted_servers: &trusted1,
                    independently_pinned_creator_keys: &pin1,
                    trusted_guarantor_ids: &gids,
                },
                VoucherCheckoutTrustPolicy {
                    base_trusted_servers: &trusted2,
                    independently_pinned_creator_keys: &[],
                    trusted_guarantor_ids: &gids,
                },
            ],
            &stds,
            now_ms + 50,
            false,
            &[],
            Some(pw),
            |_, _| Ok(vec![]),
        )
        .unwrap_err();
    assert!(matches!(
        err,
        VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
            if msg.contains("trusted server")
    ));
    bob.with_wallet(|w| assert!(w.voucher_store.vouchers.is_empty()))
        .unwrap();

    // Positive control: pinning each voucher's own creator server confirms both atomically.
    let ok = bob
        .complete_multi_checkout_purchase_with_companions(
            "p-bug16",
            &bundle,
            &receipts,
            &[],
            &[
                VoucherCheckoutTrustPolicy {
                    base_trusted_servers: &trusted1,
                    independently_pinned_creator_keys: &pin1,
                    trusted_guarantor_ids: &gids,
                },
                VoucherCheckoutTrustPolicy {
                    base_trusted_servers: &trusted2,
                    independently_pinned_creator_keys: &pin2,
                    trusted_guarantor_ids: &gids,
                },
            ],
            &stds,
            now_ms + 60,
            false,
            &[],
            Some(pw),
            |_, _| Ok(vec![]),
        )
        .unwrap();
    assert!(ok.newly_committed);
    bob.with_wallet(|w| assert_eq!(w.voucher_store.vouchers.len(), 2))
        .unwrap();
}

#[test]
fn bug18_signing_request_bundle_rejects_short_manifest_retention() {
    human_money_core::set_signature_bypass(false);
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let alice = &ACTORS.alice.identity;
    let cmig = SigningKey::from_bytes(&[110; 32])
        .verifying_key()
        .to_bytes();
    let gmig = SigningKey::from_bytes(&[111; 32])
        .verifying_key()
        .to_bytes();
    let short_q = encode_quarter(2020, 1).unwrap();
    let (short_manifest, _, _, short_aid) = make_3_server_manifest(110, cmig, gmig, short_q);
    let v = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "25.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            layer2_anchor: Some(short_aid),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    let mut srb = SigningRequestBundle {
        voucher: v,
        anchor_manifest: Some(short_manifest),
        anchor_delegations_json: None,
    };
    let err = srb.validate_and_normalize().unwrap_err();
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("manifest retain_until_quarter does not cover voucher.valid_until")
        ),
        "#18: SigningRequestBundle must reject short retention coverage, got {err:?}"
    );
}

#[test]
fn issue8b_b1_payload_conflict_same_child_lock_quarantines_split_change() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw-8b";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let (bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
    let bob_did = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let anchor_nonce = b"paket2-issue8b-anchor";
    let cmig_pub = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_signing_key(id, anchor_nonce).map(|sk| sk.verifying_key().to_bytes())
        })
        .unwrap()
        .unwrap();
    let gmig = SigningKey::from_bytes(&[66; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (_, tickets, keys, anchor_id) =
        make_3_server_manifest(61, cmig_pub, gmig.verifying_key().to_bytes(), retain_q);
    let (manifest, _, _, _) =
        make_3_server_manifest(61, cmig_pub, gmig.verifying_key().to_bytes(), retain_q);
    alice
        .register_l2_anchor_template_with_nonce(manifest, tickets, Some(anchor_nonce), Some(pw))
        .unwrap();

    let (v0, lid0) = mint_guaranteed_voucher_on_app(&mut alice, pw, anchor_id, "100.00");
    let holder_key = alice
        .with_wallet_and_identity(|_, id| derive_holder_key(&v0, &id.signing_key))
        .unwrap();

    alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_did,
                vec![SourceTransfer {
                    local_instance_id: lid0.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &freetaler_standards(),
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let intent = alice.pending_l2_send_intent(&lid0).unwrap();
    let change_lid = intent.created_change_local_id.clone().unwrap();
    let honest_hop1 = intent.entries[1].clone();

    // #8b: SAME child_lock, DIFFERENT B1 encrypted_payload -> entry_hash differs!
    let mut b1_comp = honest_hop1.clone();
    b1_comp.encrypted_payload = [0xFA; HOP_ENCRYPTED_PAYLOAD_LEN];
    let comp_causal = CausalOutputProof {
        anchor_id,
        slot: b1_comp.slot,
        parent_slot: b1_comp.parent_slot,
        output_branch: b1_comp.output_branch,
        depth: b1_comp.depth,
        child_lock: b1_comp.child_lock,
        sender_pubkey: b1_comp.sender_pubkey,
        receiver_pubkey_hash: b1_comp.receiver_pubkey_hash,
        change_pubkey_hash: b1_comp.change_pubkey_hash,
        encrypted_payload_hash: hash_encrypted_payload(&b1_comp.encrypted_payload),
        causal_sig: [0u8; 64],
    };
    b1_comp.causal_sig = holder_key.sign(&comp_causal.digest().unwrap()).to_bytes();
    let comp_eh = b1_comp.entry_hash().unwrap();

    let nonce = [0x83; 32];
    let conflict_r = sign_receipt(
        &keys[1],
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        retain_q,
        1,
        b1_comp.slot,
        b1_comp.child_lock,
        comp_eh,
        nonce,
    );
    let (res, _) = alice
        .record_intent_server_receipts(
            &lid0,
            &nonce,
            &[conflict_r],
            &[b1_comp],
            current_unix_timestamp_ms(),
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        res,
        Some(IntentTerminalResolution::Conflicted { .. })
    ));
    alice
        .with_wallet(|w| {
            assert!(
                matches!(
                    w.voucher_store.vouchers[&change_lid].status,
                    VoucherStatus::Quarantined { .. }
                ),
                "#8b: split change sharing child_lock on B1 payload conflict must be Quarantined"
            );
        })
        .unwrap();
}

#[test]
fn issue1b_verified_causal_competing_entry_quarantines_target() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw-1b-pos";
    let (mut alice, _) = setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
    let (bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
    let bob_did = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let charlie_did = ACTORS.charlie.identity.user_id.clone();

    let anchor_nonce = b"paket2-issue1b-pos";
    let cmig_pub = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_signing_key(id, anchor_nonce).map(|sk| sk.verifying_key().to_bytes())
        })
        .unwrap()
        .unwrap();
    let gmig = SigningKey::from_bytes(&[67; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let (manifest, tickets, keys, anchor_id) =
        make_3_server_manifest(62, cmig_pub, gmig.verifying_key().to_bytes(), retain_q);
    alice
        .register_l2_anchor_template_with_nonce(
            manifest.clone(),
            tickets,
            Some(anchor_nonce),
            Some(pw),
        )
        .unwrap();

    let (v0, _) = mint_guaranteed_voucher_on_app(&mut alice, pw, anchor_id, "100.00");
    let holder_key = alice
        .with_wallet_and_identity(|_, id| derive_holder_key(&v0, &id.signing_key))
        .unwrap();
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let alice_id = &ACTORS.alice.identity;
    let (v_win, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice_id.user_id,
        &alice_id.signing_key,
        &holder_key,
        &bob_did,
        "40.00",
        Some(false),
    )
    .unwrap();
    let (v_lose, _) = Voucher::create_transaction(
        &v0,
        std_def,
        &alice_id.user_id,
        &alice_id.signing_key,
        &holder_key,
        &charlie_did,
        "30.00",
        Some(false),
    )
    .unwrap();

    let mut causal_map = alice
        .with_wallet(|w| w.profile.l2_causal_outputs.clone())
        .unwrap();
    causal_map.insert(
        v_win.transactions[1].t_id.clone(),
        human_money_core::services::l2_causality::create_output_proof(&v_win, &holder_key).unwrap(),
    );
    causal_map.insert(
        v_lose.transactions[1].t_id.clone(),
        human_money_core::services::l2_causality::create_output_proof(&v_lose, &holder_key)
            .unwrap(),
    );
    let root_sig = human_money_core::services::l2_gateway::sign_root_mig_auth(
        &alice_id.signing_key,
        &derive_slot(
            &anchor_id,
            &derive_challenge_tag_bytes(&v_win.transactions[0]).unwrap(),
        ),
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(
            v_win.transactions[0]
                .sender_ephemeral_pub
                .as_deref()
                .unwrap(),
            "ephem",
        )
        .unwrap(),
        &anchor_id,
    );
    let win_entry = build_hop_lock_entry(&v_win, 1, &causal_map, None, 0).unwrap();
    let lose_hops = human_money_core::services::l2_gateway::compute_voucher_expected_hop_locks(
        &v_lose,
        &causal_map,
        Some(root_sig),
    )
    .unwrap();

    let nonce = [0x84; 32];
    let trusted = [
        keys[1].verifying_key().to_bytes(),
        keys[2].verifying_key().to_bytes(),
    ];
    let c3 = sign_receipt(
        &keys[0],
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        retain_q,
        1,
        lose_hops[1].slot,
        win_entry.child_lock,
        win_entry.entry_hash().unwrap(),
        nonce,
    );
    let r1 = sign_receipt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        lose_hops[1].slot,
        lose_hops[1].child_lock,
        lose_hops[1].expected_entry_hash,
        nonce,
    );
    let r2 = sign_receipt(
        &keys[2],
        LockReceiptKind::FirstWrite,
        &anchor_id,
        retain_q,
        1,
        lose_hops[1].slot,
        lose_hops[1].child_lock,
        lose_hops[1].expected_entry_hash,
        nonce,
    );
    let q_out = evaluate_voucher_chain_checkout(
        &v_lose,
        &manifest,
        &lose_hops,
        None,
        &nonce,
        &[r1, r2, c3],
        &[win_entry],
        CheckoutTrustPolicy {
            merchant_id: &bob_did,
            base_trusted_keys: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: std::slice::from_ref(&ACTORS.male_guarantor.identity.user_id),
        },
    );
    assert!(
        matches!(q_out, L2ProcessingOutcome::Quarantined { .. }),
        "#1b: genuine verified causal competing_entry on target hop must Quarantine, got {q_out:?}"
    );
}
