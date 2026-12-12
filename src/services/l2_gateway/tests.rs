use super::*;
use crate::error::ValidationError;
use crate::models::profile::PublicProfile;
use crate::models::voucher::{NewVoucherData, ValueDefinition};
use crate::test_utils::ACTORS;
use humoco_proto::{encode_quarter, quarter_of_timestamp_ms};

fn attach_guarantor_sig(voucher: &mut Voucher) {
    voucher
        .signatures
        .push(crate::models::voucher::VoucherSignature {
            voucher_id: voucher.voucher_id.clone(),
            signature_id: "test-guarantor-sig-1".to_string(),
            signer_id: ACTORS.guarantor1.identity.user_id.clone(),
            signature: "test-guarantor-sig".to_string(),
            signature_time: voucher.creation_date.clone(),
            role: "guarantor".to_string(),
            details: None,
            statement: None,
        });
}

fn sample_manifest_with_keys(
    creator_sk: &SigningKey,
    _g_sk: &SigningKey,
    server_sks: &[SigningKey],
    threshold: u8,
    retain_q: u16,
) -> AnchorManifest {
    AnchorManifest {
        threshold,
        servers: server_sks
            .iter()
            .enumerate()
            .map(|(i, sk)| {
                crate::test_utils::signed_server_entry(
                    format!("https://s{i}.example/sync.php"),
                    format!("https://s{i}.example/locks"),
                    sk,
                    sk.verifying_key().to_bytes(),
                )
            })
            .collect(),
        creator_root_pub: creator_sk.verifying_key().to_bytes(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    }
}

fn sign_receipt(
    sk: &SigningKey,
    kind: LockReceiptKind,
    anchor_id: &[u8; 32],
    slot_lock_hash: ([u8; 32], [u8; 32], [u8; 32]),
    retain_q: u16,
    recipient_nonce: [u8; 32],
) -> LockReceipt {
    let (slot, child_lock, entry_hash) = slot_lock_hash;
    let lock_pub = sk.verifying_key().to_bytes();
    let mut r = LockReceipt {
        kind,
        lock_pub,
        bucket: derive_bucket(anchor_id, &lock_pub),
        slot,
        child_lock,
        entry_hash,
        retain_until_quarter: retain_q,
        write_seq: 1,
        bucket_head: [0x22; 32],
        recipient_nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

#[test]
fn test_hop_aead_roundtrip_and_tamper_rejected() {
    let anchor_id = [0x11; 32];
    let voucher_secret = [0x19; 32];
    let ds_tag = [0x22; 32];
    let slot = derive_slot(&anchor_id, &ds_tag);
    let child_lock = [0x33; 32];
    let sender_pub = [0x44; 32];

    let pt = HopPlaintextPayload {
        is_genesis: false,
        non_redeemable_test_voucher: false,
        l2_voucher_id: [0x55; 32],
        commitment_c: [0x66; 32],
        trap_p: [0x77; 32],
        sigma_c: [0x78; 32],
        sigma_z_x: [0x79; 32],
        sigma_z_h: [0x7A; 32],
        privacy_guard_hash: Some([0x88; 32]),
        encrypted_timestamp: 123_456_789,
        created_at_ms: 1_760_000_000_000,
        deletable_at_ms: None,
        layer2_signature: [0x99; 64],
    };

    let blob = encrypt_hop_payload(
        &anchor_id,
        &voucher_secret,
        &ds_tag,
        &slot,
        &child_lock,
        &sender_pub,
        &pt,
    )
    .expect("AEAD encrypt must succeed");
    let entry = LockEntry {
        slot,
        parent_slot: [0xAA; 32],
        output_branch: 0,
        depth: 1,
        child_lock,
        sender_pubkey: sender_pub,
        receiver_pubkey_hash: [0xBB; 32],
        change_pubkey_hash: None,
        causal_sig: [0xCC; 64],
        root_mig_sig: None,
        encrypted_payload: blob,
        pow_nonce: 0,
    };
    let dec = decrypt_hop_payload(&anchor_id, &voucher_secret, &ds_tag, &entry)
        .expect("AEAD decrypt must pass");
    assert_eq!(dec, pt);

    // Invariant: wrong L1 voucher_secret fails AEAD decryption even with identical L2 wire metadata.
    let mut wrong_secret = voucher_secret;
    wrong_secret[0] ^= 0x01;
    assert!(matches!(
        decrypt_hop_payload(&anchor_id, &wrong_secret, &ds_tag, &entry),
        Err(VoucherCoreError::Validation(
            crate::error::ValidationError::SecurityViolation(ref msg)
        )) if msg.contains("hop AEAD decryption or authentication failed")
    ));

    // Invariant: ciphertext bit-flips and AAD (`child_lock`) tampering must fail AEAD authentication.
    let mut tampered = entry.clone();
    tampered.encrypted_payload[30] ^= 0x01;
    assert!(matches!(
        decrypt_hop_payload(&anchor_id, &voucher_secret, &ds_tag, &tampered),
        Err(VoucherCoreError::Validation(
            crate::error::ValidationError::SecurityViolation(ref msg)
        )) if msg.contains("hop AEAD decryption or authentication failed")
    ));

    // Deterministic nonce check: mutating child_lock in AAD or using wrong slot fails.
    let mut wrong_child = entry.clone();
    wrong_child.child_lock[0] ^= 0xFF;
    assert!(matches!(
        decrypt_hop_payload(&anchor_id, &voucher_secret, &ds_tag, &wrong_child),
        Err(VoucherCoreError::Validation(
            crate::error::ValidationError::SecurityViolation(ref msg)
        )) if msg.contains("hop AEAD decryption or authentication failed")
    ));
}

#[test]
fn test_evaluate_bundle_checkout_retention_and_lucke03_creator_isolation() {
    let creator_mig_sk = SigningKey::from_bytes(&[10; 32]);
    let g_mig_sk = SigningKey::from_bytes(&[11; 32]);
    let s1 = SigningKey::from_bytes(&[1; 32]);
    let s2 = SigningKey::from_bytes(&[2; 32]);
    let s3 = SigningKey::from_bytes(&[3; 32]);

    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_mig_sk,
        &g_mig_sk,
        &[s1.clone(), s2.clone(), s3.clone()],
        2,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();

    let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
    let mut voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".to_string(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    attach_guarantor_sig(&mut voucher);

    let init = &voucher.transactions[0];
    let del_ms =
        crate::services::utils::parse_timestamp_ms(init.deletable_at.as_deref().unwrap())
            .unwrap();
    assert!(quarter_of_timestamp_ms(del_ms).unwrap() <= retain_q);

    let slot = derive_slot(
        &anchor_id,
        &crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
    );
    let child_lock = crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap();
    let nonce = [0x42; 32];
    let eh = [0x77; 32];

    // s1 (Creator-nominated) + s2 (Guarantor-nominated):
    // Under LÜCKE-03, foreign merchant (Bob) trusting s1+s2 via contact cards does NOT auto-trust s1!
    // With only s2 trusted (1 < needed_trusted = 2 for 2/3), checkout MUST yield Yellow!
    let r1 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let r2 = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let r3 = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );

    // LÜCKE-03: creator-only server s1 is excluded from foreign merchant `base_trusted_keys`
    // (unless independently pinned). Thus r1 + r2 only has 1 trusted receipt (s2) -> Yellow!
    let base_trusted = vec![s2.verifying_key().to_bytes(), s3.verifying_key().to_bytes()];
    let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
    let expected_hops = vec![ExpectedHopLock {
        slot,
        child_lock,
        expected_entry_hash: eh,
    }];
    let out_yellow = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &[r1.clone(), r2.clone()],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &base_trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        },
    );
    assert!(matches!(out_yellow, L2ProcessingOutcome::Yellow { .. }));

    // Independently pinning s1 OR receiving s2+s3 (both Guarantor) yields Green!
    let out_green = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &[r2, r3],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &base_trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        },
    );
    assert!(matches!(out_green, L2ProcessingOutcome::Confirmed { .. }));
}

#[test]
fn test_detect_equivocation_extracts_proof() {
    let sk = SigningKey::from_bytes(&[9; 32]);
    let anchor_id = [0x01; 32];
    let slot = [0x02; 32];
    let r_a = sign_receipt(
        &sk,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, [0xAA; 32], [0x10; 32]),
        8159,
        [0x31; 32],
    );
    let r_b = sign_receipt(
        &sk,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, [0xBB; 32], [0x20; 32]),
        8159,
        [0x32; 32],
    );
    let proof = detect_equivocation(&[r_a, r_b]).expect("must detect equivocation");
    assert_eq!(proof.verify().unwrap(), sk.verifying_key().to_bytes());
}

#[test]
fn test_hop_plaintext_payload_genesis_partial_proof_rejected() {
    let base_genesis = HopPlaintextPayload {
        is_genesis: true,
        non_redeemable_test_voucher: false,
        l2_voucher_id: [0x11; 32],
        commitment_c: [0u8; 32],
        trap_p: [0u8; 32],
        sigma_c: [0u8; 32],
        sigma_z_x: [0u8; 32],
        sigma_z_h: [0u8; 32],
        privacy_guard_hash: None,
        encrypted_timestamp: 42,
        created_at_ms: 1_700_000_000_000,
        deletable_at_ms: Some(1_800_000_000_000),
        layer2_signature: [0x55; 64],
    };
    let encoded_ok = base_genesis.to_bytes().expect("all-zero genesis passes");
    assert_eq!(
        HopPlaintextPayload::from_bytes(&encoded_ok)
            .expect("decode ok")
            .l2_voucher_id,
        [0x11; 32]
    );

    // Set exactly one field non-zero (and also test 1 zero + 4 non-zero) across all 5 proof slots.
    for idx in 0..5 {
        let mut single_nonzero = base_genesis.clone();
        match idx {
            0 => single_nonzero.commitment_c = [1u8; 32],
            1 => single_nonzero.trap_p = [1u8; 32],
            2 => single_nonzero.sigma_c = [1u8; 32],
            3 => single_nonzero.sigma_z_x = [1u8; 32],
            _ => single_nonzero.sigma_z_h = [1u8; 32],
        }
        assert!(matches!(
            single_nonzero.to_bytes(),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        let mut raw = encoded_ok;
        let offset = 33 + idx * 32;
        raw[offset..offset + 32].fill(1u8);
        assert!(matches!(
            HopPlaintextPayload::from_bytes(&raw),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }
}

#[test]
fn test_hop_plaintext_payload_spend_partial_zero_proof_rejected() {
    let base_spend = HopPlaintextPayload {
        is_genesis: false,
        non_redeemable_test_voucher: false,
        l2_voucher_id: [0x22; 32],
        commitment_c: [1u8; 32],
        trap_p: [2u8; 32],
        sigma_c: [3u8; 32],
        sigma_z_x: [4u8; 32],
        sigma_z_h: [5u8; 32],
        privacy_guard_hash: Some([9u8; 32]),
        encrypted_timestamp: 99,
        created_at_ms: 1_700_000_000_000,
        deletable_at_ms: None,
        layer2_signature: [0x66; 64],
    };
    let encoded_ok = base_spend.to_bytes().expect("all-nonzero spend passes");
    assert_eq!(
        HopPlaintextPayload::from_bytes(&encoded_ok)
            .expect("decode ok")
            .privacy_guard_hash,
        Some([9u8; 32])
    );

    for idx in 0..5 {
        let mut single_zero = base_spend.clone();
        match idx {
            0 => single_zero.commitment_c = [0u8; 32],
            1 => single_zero.trap_p = [0u8; 32],
            2 => single_zero.sigma_c = [0u8; 32],
            3 => single_zero.sigma_z_x = [0u8; 32],
            _ => single_zero.sigma_z_h = [0u8; 32],
        }
        assert!(matches!(
            single_zero.to_bytes(),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        let mut raw = encoded_ok;
        let offset = 33 + idx * 32;
        raw[offset..offset + 32].fill(0u8);
        assert!(matches!(
            HopPlaintextPayload::from_bytes(&raw),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }
}

#[test]
fn test_calculate_l2_payload_hash_raw_kat_and_field_sensitivity() {
    use sha3::{Digest, Sha3_256};

    let digest = calculate_l2_payload_hash_raw(
        "vid-01",
        "ds-02",
        &[0x11u8; 32],
        &[0x22u8; 32],
        "c-03",
        "p-04",
        "sc-05",
        "zx-06",
        "zh-07",
        123_456_789,
        1_700_000_000_000,
        Some("2099-01-01T00:00:00Z"),
        "pg-08",
        false,
    );

    let ts_bytes = 123_456_789u128.to_le_bytes();
    let ms_bytes = 1_700_000_000_000u64.to_le_bytes();
    let slices: &[&[u8]] = &[
        b"HMC_TX_AUTH_V5",
        b"vid-01",
        b"ds-02",
        &[0x11u8; 32],
        &[0x22u8; 32],
        b"c-03",
        b"p-04",
        b"sc-05",
        b"zx-06",
        b"zh-07",
        &ts_bytes,
        &ms_bytes,
        b"2099-01-01T00:00:00Z",
        b"pg-08",
    ];
    let mut ref_hasher = Sha3_256::new();
    for s in slices {
        ref_hasher.update((s.len() as u32).to_le_bytes());
        ref_hasher.update(s);
    }
    let expected: [u8; 32] = ref_hasher.finalize().into();
    assert_eq!(digest, expected);
    assert_ne!(digest, [0u8; 32]);
    assert_ne!(digest, [1u8; 32]);
}

#[test]
fn test_hop_plaintext_payload_rejects_spend_deletable_at_ms() {
    let mut payload = HopPlaintextPayload {
        is_genesis: false,
        non_redeemable_test_voucher: false,
        l2_voucher_id: [0x22; 32],
        commitment_c: [1u8; 32],
        trap_p: [2u8; 32],
        sigma_c: [3u8; 32],
        sigma_z_x: [4u8; 32],
        sigma_z_h: [5u8; 32],
        privacy_guard_hash: None,
        encrypted_timestamp: 99,
        created_at_ms: 1_700_000_000_000,
        deletable_at_ms: None,
        layer2_signature: [0x66; 64],
    };
    let ok_bytes = payload
        .to_bytes()
        .expect("spend with None deletable_at_ms passes");

    payload.deletable_at_ms = Some(1_800_000_000_000);
    assert!(matches!(
        payload.to_bytes(),
        Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(_)
        ))
    ));

    let mut raw = ok_bytes;
    raw[249..257].copy_from_slice(&1_800_000_000_000u64.to_le_bytes());
    assert!(matches!(
        HopPlaintextPayload::from_bytes(&raw),
        Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(_)
        ))
    ));
}

#[test]
fn test_is_past_l2_retention_ms_offline_n0_and_l2_cutoff() {
    let mut v = Voucher {
        layer2_anchor: None,
        transactions: vec![Transaction {
            t_type: "init".into(),
            deletable_at: Some("2026-06-01T00:00:00Z".into()),
            ..Transaction::default()
        }],
        ..Voucher::default()
    };
    let late_ms = 2_000_000_000_000u64; // year 2033, far past 2026 deletable_at
    assert!(
        !is_past_l2_retention_ms(&v, None, late_ms).unwrap(),
        "offline N=0 voucher must never report past L2 retention"
    );
    v.layer2_anchor = Some([0xAB; 32]);
    assert!(
        is_past_l2_retention_ms(&v, None, late_ms).unwrap(),
        "anchored voucher past deletable_at cutoff must report past retention"
    );
    assert!(
        !is_past_l2_retention_ms(&v, None, 1_767_225_600_000).unwrap(),
        "anchored voucher before deletable_at must report false"
    );
}

fn dummy_lock_entry(anchor_id: &[u8; 32], ds_seed: u8) -> LockEntry {
    LockEntry {
        slot: derive_slot(anchor_id, &[ds_seed; 32]),
        parent_slot: [0u8; 32],
        output_branch: 0,
        depth: 0,
        child_lock: [ds_seed; 32],
        sender_pubkey: [0x44; 32],
        receiver_pubkey_hash: [0x55; 32],
        change_pubkey_hash: None,
        causal_sig: [0x66; 64],
        root_mig_sig: Some([0x77; 64]),
        encrypted_payload: [0u8; 361],
        pow_nonce: 0,
    }
}

#[allow(clippy::too_many_arguments)]
fn sign_custom_receipt(
    sk: &SigningKey,
    kind: LockReceiptKind,
    lock_pub: LockPubKey,
    bucket: [u8; 32],
    slot_lock_hash: ([u8; 32], [u8; 32], [u8; 32]),
    retain_until_quarter: u16,
    write_seq: u64,
    recipient_nonce: [u8; 32],
) -> LockReceipt {
    let (slot, child_lock, entry_hash) = slot_lock_hash;
    let mut r = LockReceipt {
        kind,
        lock_pub,
        bucket,
        slot,
        child_lock,
        entry_hash,
        retain_until_quarter,
        write_seq,
        bucket_head: [0x22; 32],
        recipient_nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

#[test]
fn test_build_per_server_chunked_batch_requests_filters_cross_anchor_and_preserves_collected_head()
 {
    let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
    let g_sk = SigningKey::from_bytes(&[0x22; 32]);
    let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
    let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let m_a = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        &[s1_sk.clone(), s2_sk.clone()],
        2,
        retain_q,
    );
    let anchor_a = m_a.anchor_id().unwrap();
    let anchor_b = [0xEE; 32];
    let s1_pub = s1_sk.verifying_key().to_bytes();
    let s2_pub = s2_sk.verifying_key().to_bytes();

    let entry_0 = dummy_lock_entry(&anchor_a, 0x01);
    let entry_1 = dummy_lock_entry(&anchor_a, 0x02);
    let slot_tuple_0 = (
        entry_0.slot,
        entry_0.child_lock,
        entry_0.entry_hash().unwrap(),
    );
    let nonce = [0x99; 32];

    let r_cross_b_99 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        derive_bucket(&anchor_b, &s1_pub),
        slot_tuple_0,
        retain_q,
        99,
        nonce,
    );
    let r_s2_a_7 = sign_custom_receipt(
        &s2_sk,
        LockReceiptKind::FirstWrite,
        s2_pub,
        derive_bucket(&anchor_a, &s2_pub),
        slot_tuple_0,
        retain_q,
        7,
        nonce,
    );
    let r_s1_a_5 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        derive_bucket(&anchor_a, &s1_pub),
        slot_tuple_0,
        retain_q,
        5,
        nonce,
    );

    let mut known_heads = HashMap::new();
    known_heads.insert(s1_pub, r_cross_b_99);
    known_heads.insert(s2_pub, r_s2_a_7.clone());

    // 1. With no collected receipts, cross-anchor known_head for S1 must become None, while S2 stays.
    let waves = build_per_server_chunked_batch_requests(
        &anchor_a,
        &m_a,
        &[],
        &[entry_0.clone(), entry_1.clone()],
        &nonce,
        &known_heads,
        &[],
        &[],
        false,
        0,
    )
    .unwrap();
    let s1_req = waves[0]
        .iter()
        .find(|(s, _)| s.lock_pub == s1_pub)
        .unwrap()
        .1
        .clone();
    let s2_req = waves[0]
        .iter()
        .find(|(s, _)| s.lock_pub == s2_pub)
        .unwrap()
        .1
        .clone();
    assert_eq!(s1_req.known_head_receipt, None);
    assert_eq!(s2_req.known_head_receipt, Some(r_s2_a_7));

    // 2. Shadowing guard: higher-seq cross-anchor S1 head must NOT discard valid same-anchor collected head (seq 5).
    let waves2 = build_per_server_chunked_batch_requests(
        &anchor_a,
        &m_a,
        &[],
        &[entry_0.clone(), entry_1.clone()],
        &nonce,
        &known_heads,
        &[],
        std::slice::from_ref(&r_s1_a_5),
        false,
        0,
    )
    .unwrap();
    let s1_req2 = waves2[0]
        .iter()
        .find(|(s, _)| s.lock_pub == s1_pub)
        .unwrap()
        .1
        .clone();
    assert_eq!(s1_req2.known_head_receipt, Some(r_s1_a_5.clone()));

    // 3. Valid caller known_head vs collected head: picks whichever has higher write_seq.
    let r_s1_a_9 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        derive_bucket(&anchor_a, &s1_pub),
        slot_tuple_0,
        retain_q,
        9,
        nonce,
    );
    known_heads.insert(s1_pub, r_s1_a_9.clone());
    let waves3 = build_per_server_chunked_batch_requests(
        &anchor_a,
        &m_a,
        &[],
        &[entry_0.clone(), entry_1.clone()],
        &nonce,
        &known_heads,
        &[],
        std::slice::from_ref(&r_s1_a_5),
        false,
        0,
    )
    .unwrap();
    let s1_req3 = waves3[0]
        .iter()
        .find(|(s, _)| s.lock_pub == s1_pub)
        .unwrap()
        .1
        .clone();
    assert_eq!(s1_req3.known_head_receipt, Some(r_s1_a_9));

    let r_s1_a_3 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        derive_bucket(&anchor_a, &s1_pub),
        slot_tuple_0,
        retain_q,
        3,
        nonce,
    );
    known_heads.insert(s1_pub, r_s1_a_3);
    let waves4 = build_per_server_chunked_batch_requests(
        &anchor_a,
        &m_a,
        &[],
        &[entry_0, entry_1],
        &nonce,
        &known_heads,
        &[],
        std::slice::from_ref(&r_s1_a_5),
        false,
        0,
    )
    .unwrap();
    let s1_req4 = waves4[0]
        .iter()
        .find(|(s, _)| s.lock_pub == s1_pub)
        .unwrap()
        .1
        .clone();
    assert_eq!(s1_req4.known_head_receipt, Some(r_s1_a_5));
}

#[test]
fn test_known_head_receipt_field_validation_matrix_matches_sync_lock_servers() {
    let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
    let g_sk = SigningKey::from_bytes(&[0x22; 32]);
    let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
    let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        std::slice::from_ref(&s1_sk),
        1,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();
    let s1_pub = s1_sk.verifying_key().to_bytes();
    let s2_pub = s2_sk.verifying_key().to_bytes();
    let s1_bucket = derive_bucket(&anchor_id, &s1_pub);
    let entry = dummy_lock_entry(&anchor_id, 0x03);
    let slot_tuple = (entry.slot, entry.child_lock, entry.entry_hash().unwrap());
    let nonce = [0x77; 32];

    let run_with_head = |r: LockReceipt| {
        let mut m = HashMap::new();
        m.insert(s1_pub, r);
        let waves = build_per_server_chunked_batch_requests(
            &anchor_id,
            &manifest,
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            &m,
            &[],
            &[],
            false,
            0,
        )
        .unwrap();
        waves[0][0].1.known_head_receipt.clone()
    };

    // Accepted cases (including positive controls & S09-F2 / rotation parity)
    let ok_fw_1 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        1,
        nonce,
    );
    assert_eq!(run_with_head(ok_fw_1.clone()), Some(ok_fw_1));

    let ok_fw_rev2 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        4,
        nonce,
    );
    assert_eq!(run_with_head(ok_fw_rev2.clone()), Some(ok_fw_rev2));

    let ok_cs_0 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::ConflictSeen,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        0,
        nonce,
    );
    assert_eq!(run_with_head(ok_cs_0.clone()), Some(ok_cs_0));

    let ok_cs_5 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::ConflictSeen,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        5,
        nonce,
    );
    assert_eq!(run_with_head(ok_cs_5.clone()), Some(ok_cs_5));

    // Rejected cases (single-field isolated mutations)
    let bad_cases = [
        (
            "wrong_bucket",
            sign_custom_receipt(
                &s1_sk,
                LockReceiptKind::FirstWrite,
                s1_pub,
                [0xFA; 32],
                slot_tuple,
                retain_q,
                2,
                nonce,
            ),
        ),
        (
            "wrong_lock_pub_same_bucket",
            sign_custom_receipt(
                &s2_sk,
                LockReceiptKind::FirstWrite,
                s2_pub,
                s1_bucket,
                slot_tuple,
                retain_q,
                2,
                nonce,
            ),
        ),
        (
            "wrong_quarter",
            sign_custom_receipt(
                &s1_sk,
                LockReceiptKind::FirstWrite,
                s1_pub,
                s1_bucket,
                slot_tuple,
                retain_q + 1,
                2,
                nonce,
            ),
        ),
        (
            "zero_nonce",
            sign_custom_receipt(
                &s1_sk,
                LockReceiptKind::FirstWrite,
                s1_pub,
                s1_bucket,
                slot_tuple,
                retain_q,
                2,
                [0u8; 32],
            ),
        ),
        (
            "first_write_seq_zero",
            sign_custom_receipt(
                &s1_sk,
                LockReceiptKind::FirstWrite,
                s1_pub,
                s1_bucket,
                slot_tuple,
                retain_q,
                0,
                nonce,
            ),
        ),
        ("tampered_sig", {
            let mut r = sign_custom_receipt(
                &s1_sk,
                LockReceiptKind::FirstWrite,
                s1_pub,
                s1_bucket,
                slot_tuple,
                retain_q,
                2,
                nonce,
            );
            r.sig[0] ^= 0x01;
            r
        }),
    ];
    for (label, bad) in bad_cases {
        assert_eq!(
            run_with_head(bad),
            None,
            "expected None for invalid {label}"
        );
    }
}

#[test]
fn test_all_batch_builders_filter_invalid_known_head_receipt_symmetrically() {
    let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
    let g_sk = SigningKey::from_bytes(&[0x22; 32]);
    let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
    let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        &[s1_sk.clone(), s2_sk.clone()],
        2,
        retain_q,
    );
    let anchor_a = manifest.anchor_id().unwrap();
    let s1_pub = s1_sk.verifying_key().to_bytes();
    let s2_pub = s2_sk.verifying_key().to_bytes();
    let entry = dummy_lock_entry(&anchor_a, 0x04);
    let slot_tuple = (entry.slot, entry.child_lock, entry.entry_hash().unwrap());
    let nonce = [0x55; 32];

    let bad_s1 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        derive_bucket(&[0xBB; 32], &s1_pub),
        slot_tuple,
        retain_q,
        3,
        nonce,
    );
    let good_s2 = sign_custom_receipt(
        &s2_sk,
        LockReceiptKind::FirstWrite,
        s2_pub,
        derive_bucket(&anchor_a, &s2_pub),
        slot_tuple,
        retain_q,
        3,
        nonce,
    );

    let r1 = build_server_batch_request(
        &anchor_a,
        &manifest,
        &manifest.servers[0],
        &[],
        std::slice::from_ref(&entry),
        &nonce,
        Some(bad_s1.clone()),
    )
    .unwrap();
    assert_eq!(r1.known_head_receipt, None);

    let r2 = build_server_batch_request(
        &anchor_a,
        &manifest,
        &manifest.servers[1],
        &[],
        std::slice::from_ref(&entry),
        &nonce,
        Some(good_s2.clone()),
    )
    .unwrap();
    assert_eq!(r2.known_head_receipt, Some(good_s2.clone()));

    let mut map = HashMap::new();
    map.insert(s1_pub, bad_s1);
    map.insert(s2_pub, good_s2.clone());

    let comm = build_committee_batch_requests(
        &anchor_a,
        &manifest,
        &[],
        std::slice::from_ref(&entry),
        &nonce,
        &map,
    )
    .unwrap();
    assert_eq!(comm[0].1.known_head_receipt, None);
    assert_eq!(comm[1].1.known_head_receipt, Some(good_s2.clone()));

    let chunked = build_chunked_committee_batch_requests(
        &anchor_a,
        &manifest,
        &[],
        std::slice::from_ref(&entry),
        &nonce,
        &map,
    )
    .unwrap();
    assert_eq!(chunked[0][0].1.known_head_receipt, None);
    assert_eq!(chunked[0][1].1.known_head_receipt, Some(good_s2));
}

#[test]
fn test_build_per_server_chunked_batch_requests_ignores_invalid_collected_first_write_receipts()
{
    let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
    let g_sk = SigningKey::from_bytes(&[0x22; 32]);
    let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        std::slice::from_ref(&s1_sk),
        1,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();
    let s1_pub = s1_sk.verifying_key().to_bytes();
    let s1_bucket = derive_bucket(&anchor_id, &s1_pub);
    let entry = dummy_lock_entry(&anchor_id, 0x05);
    let slot_tuple = (entry.slot, entry.child_lock, entry.entry_hash().unwrap());
    let nonce = [0x66; 32];

    let bad_seq0 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        0,
        nonce,
    );
    let bad_nonce0 = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        2,
        [0u8; 32],
    );
    let bad_wrong_quarter = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q + 1,
        9,
        nonce,
    );
    let bad_conflict_same_slot = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::ConflictSeen,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        9,
        nonce,
    );
    let waves_bad = build_per_server_chunked_batch_requests(
        &anchor_id,
        &manifest,
        &[],
        std::slice::from_ref(&entry),
        &nonce,
        &HashMap::new(),
        &[],
        &[
            bad_seq0,
            bad_nonce0,
            bad_wrong_quarter,
            bad_conflict_same_slot,
        ],
        true,
        0,
    )
    .unwrap();
    assert_eq!(waves_bad.len(), 1);
    assert_eq!(waves_bad[0][0].1.known_head_receipt, None);

    // Positive control: valid FirstWrite on target slot skips server when only_missing_servers = true.
    let valid = sign_custom_receipt(
        &s1_sk,
        LockReceiptKind::FirstWrite,
        s1_pub,
        s1_bucket,
        slot_tuple,
        retain_q,
        1,
        nonce,
    );
    let waves_ok = build_per_server_chunked_batch_requests(
        &anchor_id,
        &manifest,
        &[],
        std::slice::from_ref(&entry),
        &nonce,
        &HashMap::new(),
        &[],
        &[valid],
        true,
        0,
    )
    .unwrap();
    assert!(waves_ok.is_empty());
}

#[test]
fn test_evaluate_bundle_checkout_quarantines_conflict_seen_with_write_seq_zero() {
    let creator_sk = SigningKey::from_bytes(&[10; 32]);
    let g_sk = SigningKey::from_bytes(&[11; 32]);
    let s1 = SigningKey::from_bytes(&[1; 32]);
    let s2 = SigningKey::from_bytes(&[2; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest =
        sample_manifest_with_keys(&creator_sk, &g_sk, &[s1.clone(), s2.clone()], 2, retain_q);
    let anchor_id = manifest.anchor_id().unwrap();
    let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
    let mut voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".to_string(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    attach_guarantor_sig(&mut voucher);
    let init = &voucher.transactions[0];
    let child_lock = crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap();
    let slot = derive_slot(&anchor_id, &child_lock);
    let eh = [0x77; 32];
    let nonce = [0x42; 32];
    let trusted = vec![s1.verifying_key().to_bytes(), s2.verifying_key().to_bytes()];

    let r1 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let r2 = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
    let expected_hops = vec![ExpectedHopLock {
        slot,
        child_lock,
        expected_entry_hash: eh,
    }];
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r1.clone(), r2],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &trusted_g,
            },
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));

    let c_seq0 = sign_custom_receipt(
        &s2,
        LockReceiptKind::ConflictSeen,
        s2.verifying_key().to_bytes(),
        derive_bucket(&anchor_id, s2.verifying_key().as_bytes()),
        (slot, [0x99; 32], eh),
        retain_q,
        0,
        nonce,
    );
    let out = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &[r1, c_seq0],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        },
    );
    assert!(
        matches!(out, L2ProcessingOutcome::Quarantined { .. }),
        "ConflictSeen with write_seq == 0 must quarantine, got: {out:?}"
    );
}

#[test]
fn test_evaluate_bundle_checkout_quarantines_any_wrong_entry_hash_including_untrusted() {
    let creator_sk = SigningKey::from_bytes(&[10; 32]);
    let g_sk = SigningKey::from_bytes(&[11; 32]);
    let s1 = SigningKey::from_bytes(&[1; 32]);
    let s2 = SigningKey::from_bytes(&[2; 32]);
    let s3 = SigningKey::from_bytes(&[3; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        &[s1.clone(), s2.clone(), s3.clone()],
        2,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();
    let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
    let mut voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".to_string(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    attach_guarantor_sig(&mut voucher);
    let child_lock =
        crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "id").unwrap();
    let slot = derive_slot(&anchor_id, &child_lock);
    let eh = [0x77; 32];
    let nonce = [0x42; 32];
    // Trust only s1 + s2; s3 is untrusted creator server!
    let trusted = vec![s1.verifying_key().to_bytes(), s2.verifying_key().to_bytes()];
    let r1 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let r2 = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
    let expected_hops = vec![ExpectedHopLock {
        slot,
        child_lock,
        expected_entry_hash: eh,
    }];
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r1.clone(), r2.clone()],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &trusted_g,
            },
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));

    let r3_wrong_eh = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, [0x99; 32]),
        retain_q,
        nonce,
    );
    let out_untrusted_bare = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &[r1.clone(), r2.clone(), r3_wrong_eh.clone()],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        },
    );
    assert!(
        matches!(out_untrusted_bare, L2ProcessingOutcome::Confirmed { .. }),
        "#1: untrusted server wrong entry_hash without competing_entry must yield Confirmed against 2/3 trusted quorum, got: {out_untrusted_bare:?}"
    );
    let trusted_all = vec![
        s1.verifying_key().to_bytes(),
        s2.verifying_key().to_bytes(),
        s3.verifying_key().to_bytes(),
    ];
    let out_trusted_wrong_eh = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &[r1, r2, r3_wrong_eh],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted_all,
            independently_pinned_creator_keys: &trusted_all,
            trusted_guarantor_ids: &trusted_g,
        },
    );
    assert!(
        matches!(
            out_trusted_wrong_eh,
            L2ProcessingOutcome::Quarantined { .. }
        ),
        "trusted server wrong entry_hash must quarantine, got: {out_trusted_wrong_eh:?}"
    );
}

fn build_two_hop_ancestor_checkout_fixture() -> (
    Voucher,
    AnchorManifest,
    [u8; 32],
    u16,
    Vec<ExpectedHopLock>,
    [SigningKey; 3],
) {
    let creator_sk = SigningKey::from_bytes(&[10; 32]);
    let g_sk = SigningKey::from_bytes(&[11; 32]);
    let s1 = SigningKey::from_bytes(&[1; 32]);
    let s2 = SigningKey::from_bytes(&[2; 32]);
    let s3 = SigningKey::from_bytes(&[3; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        &[s1.clone(), s2.clone(), s3.clone()],
        2,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();
    let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
    let mut voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".to_string(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    let holder_key =
        crate::test_utils::derive_holder_key(&voucher, &ACTORS.alice.identity.signing_key);
    voucher = Voucher::create_transaction(
        &voucher,
        &std_def,
        &ACTORS.alice.identity.user_id,
        &ACTORS.alice.identity.signing_key,
        &holder_key,
        &ACTORS.bob.identity.user_id,
        "50.00",
        None,
    )
    .unwrap()
    .0;
    attach_guarantor_sig(&mut voucher);
    let hop0_child =
        crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "id0").unwrap();
    let slot0 = derive_slot(&anchor_id, &hop0_child);
    let hop1_ds = derive_challenge_tag_bytes(&voucher.transactions[1]).unwrap();
    let slot1 = derive_slot(&anchor_id, &hop1_ds);
    let hop1_child =
        crypto::decode_bs58_fixed::<32>(&voucher.transactions[1].t_id, "id1").unwrap();
    let expected_hops = vec![
        ExpectedHopLock {
            slot: slot0,
            child_lock: hop0_child,
            expected_entry_hash: [0x31; 32],
        },
        ExpectedHopLock {
            slot: slot1,
            child_lock: hop1_child,
            expected_entry_hash: [0x32; 32],
        },
    ];
    (
        voucher,
        manifest,
        anchor_id,
        retain_q,
        expected_hops,
        [s1, s2, s3],
    )
}

#[test]
fn test_law2_ancestor_minority_conflict_heals_only_on_full_green_rule() {
    let (voucher, manifest, anchor_id, retain_q, expected_hops, [s1, s2, s3]) =
        build_two_hop_ancestor_checkout_fixture();
    let nonce_tgt = [0x42; 32];
    let nonce_anc = [0x51; 32];
    let trusted_all = vec![
        s1.verifying_key().to_bytes(),
        s2.verifying_key().to_bytes(),
        s3.verifying_key().to_bytes(),
    ];
    // LÜCKE-03: creator-only server s3 is excluded from foreign merchant `base_trusted_keys`
    // unless independently pinned.
    let trusted_non_creator =
        vec![s1.verifying_key().to_bytes(), s2.verifying_key().to_bytes()];
    let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
    let pol_all = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted_non_creator,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &trusted_g,
    };
    let (h0, h1) = (&expected_hops[0], &expected_hops[1]);
    let r1_t = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h1.slot, h1.child_lock, h1.expected_entry_hash),
        retain_q,
        nonce_tgt,
    );
    let r2_t = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h1.slot, h1.child_lock, h1.expected_entry_hash),
        retain_q,
        nonce_tgt,
    );
    let qc_a1 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce_anc,
    );
    let qc_a2 = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce_anc,
    );
    let c3_anc = sign_receipt(
        &s3,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h0.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );

    // Positive control: minority s3 ConflictSeen on hop 0 healed by full Green s1+s2 on hop 0 & hop 1 -> Confirmed
    let out_ok = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[
            r1_t.clone(),
            r2_t.clone(),
            c3_anc.clone(),
            qc_a1.clone(),
            qc_a2.clone(),
        ],
        &[],
        pol_all,
    );
    assert!(
        matches!(out_ok, L2ProcessingOutcome::Confirmed { .. }),
        "got: {out_ok:?}"
    );

    // Negative: unhealed ancestor conflict from trusted server -> Quarantined
    // (untrusted bare s3 without quorum yields Yellow; pinned s3 or guarantor s2 yields Quarantined)
    let pol_pinned = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted_all,
        independently_pinned_creator_keys: &trusted_all,
        trusted_guarantor_ids: &trusted_g,
    };
    let out_unhealed = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[r1_t.clone(), r2_t.clone(), c3_anc.clone()],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_unhealed, L2ProcessingOutcome::Quarantined { .. }),
        "got: {out_unhealed:?}"
    );

    // Negative: ancestor QC relies on unpinned creator server s3 (fails LÜCKE-03) -> Quarantined
    let qc_a3 = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce_anc,
    );
    let c2_anc = sign_receipt(
        &s2,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h0.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let out_lucke03 = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[r1_t, r2_t, c2_anc, qc_a1, qc_a3],
        &[],
        pol_all,
    );
    assert!(
        matches!(out_lucke03, L2ProcessingOutcome::Quarantined { .. }),
        "got: {out_lucke03:?}"
    );
}

#[test]
fn test_law2_target_conflict_self_contradiction_and_zero_nonce_quarantine() {
    let (voucher, manifest, anchor_id, retain_q, expected_hops, [s1, s2, s3]) =
        build_two_hop_ancestor_checkout_fixture();
    let nonce_tgt = [0x42; 32];
    let nonce_anc = [0x51; 32];
    let trusted_all = vec![
        s1.verifying_key().to_bytes(),
        s2.verifying_key().to_bytes(),
        s3.verifying_key().to_bytes(),
    ];
    // LÜCKE-03: creator-only server s3 is excluded from foreign merchant `base_trusted_keys`
    // unless independently pinned.
    let trusted_non_creator =
        vec![s1.verifying_key().to_bytes(), s2.verifying_key().to_bytes()];
    let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
    let pol_all = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted_non_creator,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &trusted_g,
    };
    let (h0, h1) = (&expected_hops[0], &expected_hops[1]);
    let r1_t = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h1.slot, h1.child_lock, h1.expected_entry_hash),
        retain_q,
        nonce_tgt,
    );
    let r2_t = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h1.slot, h1.child_lock, h1.expected_entry_hash),
        retain_q,
        nonce_tgt,
    );
    let r3_t = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h1.slot, h1.child_lock, h1.expected_entry_hash),
        retain_q,
        nonce_tgt,
    );
    let qc_a1 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce_anc,
    );
    let qc_a2 = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce_anc,
    );
    let qc_a3 = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce_anc,
    );

    // Honest s1 on hop 0 reporting FirstWrite(expected) + ConflictSeen(competing) removes s1 from matching_pubs:
    // without s3 -> Quarantined (s1 trusted conflict + h0 fails green); with honest quorum s2+s3 -> heals h0 to Confirmed!
    let c1_anc = sign_receipt(
        &s1,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h0.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let out_unhealed_conflict = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[
            r1_t.clone(),
            r2_t.clone(),
            c1_anc.clone(),
            qc_a1.clone(),
            qc_a2.clone(),
        ],
        &[],
        pol_all,
    );
    assert!(
        matches!(
            out_unhealed_conflict,
            L2ProcessingOutcome::Quarantined { .. }
        ),
        "got: {out_unhealed_conflict:?}"
    );
    let pol_pinned = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted_all,
        independently_pinned_creator_keys: &trusted_all,
        trusted_guarantor_ids: &trusted_g,
    };
    let out_ancestor_healed = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[
            r1_t.clone(),
            r2_t.clone(),
            r3_t.clone(),
            c1_anc,
            qc_a1.clone(),
            qc_a2.clone(),
            qc_a3.clone(),
        ],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_ancestor_healed, L2ProcessingOutcome::Confirmed { .. }),
        "got: {out_ancestor_healed:?}"
    );

    // C1: True FirstWrite equivocation on s1 (same slot, distinct branches) excludes ONLY s1 ->
    // Yellow when s2 alone confirms, Confirmed when s2+s3 confirm!
    let eq1_h0 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let out_equiv_yellow = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[
            r1_t.clone(),
            r2_t.clone(),
            eq1_h0.clone(),
            qc_a1.clone(),
            qc_a2.clone(),
        ],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_equiv_yellow, L2ProcessingOutcome::Yellow { .. }),
        "got: {out_equiv_yellow:?}"
    );
    let out_equiv_confirmed = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[
            r1_t.clone(),
            r2_t.clone(),
            r3_t.clone(),
            eq1_h0,
            qc_a1.clone(),
            qc_a2.clone(),
            qc_a3.clone(),
        ],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_equiv_confirmed, L2ProcessingOutcome::Confirmed { .. }),
        "got: {out_equiv_confirmed:?}"
    );

    // C1 CRITICAL REGRESSION: Honest trusted s1 returning FirstWrite(B) + ConflictSeen(B) on target
    // h1 MUST NOT be excluded as self-contradicting -> Quarantined (never Confirmed)!
    let fw1_b = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h1.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let cs1_b = sign_receipt(
        &s1,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h1.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let out_honest_fw_cs = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[
            r2_t.clone(),
            r3_t.clone(),
            fw1_b,
            cs1_b,
            qc_a1.clone(),
            qc_a2.clone(),
            qc_a3,
        ],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_honest_fw_cs, L2ProcessingOutcome::Quarantined { .. }),
        "C1 CRITICAL: honest trusted FirstWrite(B)+ConflictSeen(B) must Quarantine, got: {out_honest_fw_cs:?}"
    );

    // Target-slot ConflictSeen from trusted server is NEVER healed -> Quarantined
    let c3_tgt = sign_receipt(
        &s3,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h1.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let out_tgt = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[r1_t.clone(), r2_t.clone(), c3_tgt, qc_a1, qc_a2],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_tgt, L2ProcessingOutcome::Quarantined { .. }),
        "got: {out_tgt:?}"
    );

    // Ancestor FirstWrite with zero recipient_nonce cannot heal trusted conflict -> Quarantined
    let c3_anc = sign_receipt(
        &s3,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h0.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        nonce_tgt,
    );
    let qc_a1_zero = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        [0u8; 32],
    );
    let qc_a2_zero = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        [0u8; 32],
    );
    let out_zero = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce_tgt,
        &[r1_t, r2_t, c3_anc, qc_a1_zero, qc_a2_zero],
        &[],
        pol_pinned,
    );
    assert!(
        matches!(out_zero, L2ProcessingOutcome::Quarantined { .. }),
        "got: {out_zero:?}"
    );
}

#[test]
fn test_s3_10_zero_guarantor_cosigner_servers_isolated_like_creator_under_lucke_03() {
    let creator_sk = SigningKey::from_bytes(&[0x51; 32]);
    let g_sk = SigningKey::from_bytes(&[0x52; 32]);
    let s_cos_sk = SigningKey::from_bytes(&[0x53; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        std::slice::from_ref(&s_cos_sk),
        1,
        retain_q,
    );
    let aid = manifest.anchor_id().unwrap();
    let alice = &ACTORS.alice.identity;
    let (std_def, std_hash) = (
        &crate::test_utils::REGULAR_TEST_STANDARD.0,
        &crate::test_utils::REGULAR_TEST_STANDARD.1,
    );
    let mut voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            non_redeemable_test_voucher: true,
            layer2_anchor: Some(aid),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    // Zero guarantor signatures on the voucher: creator-only endorsement!
    voucher.signatures.retain(|s| s.role != "guarantor");

    let cos_pub = s_cos_sk.verifying_key().to_bytes();
    let trusted = effective_trusted_servers_for_voucher(
        &voucher,
        &manifest,
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &[cos_pub],
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &[],
        },
    );
    assert!(
        trusted.is_empty(),
        "S3-10: Cosigner-nominated servers on a 0-guarantor voucher MUST be isolated like Creator servers under LÜCKE-03, got: {trusted:?}"
    );
}

#[test]
fn test_2b_l2_anchored_init_deletable_at_before_valid_until_rejected() {
    let (std_def, std_hash) = (
        &crate::test_utils::REGULAR_TEST_STANDARD.0,
        &crate::test_utils::REGULAR_TEST_STANDARD.1,
    );
    let alice = &ACTORS.alice.identity;
    let anchor_id = [0x61; 32];
    let mut voucher = Voucher::create_with_key(
        crate::models::voucher::NewVoucherData {
            creator_profile: crate::models::profile::PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: crate::models::voucher::ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            non_redeemable_test_voucher: true,
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();

    // Shorten init.deletable_at before voucher.valid_until
    voucher.transactions[0].deletable_at = Some("2020-01-01T00:00:00Z".into());
    let err = crate::services::voucher_validation::verify_transaction_basics(
        &voucher.transactions[0],
        &voucher,
        true,
    )
    .unwrap_err();
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(
                crate::error::ValidationError::InvalidDateLogic { .. }
            )
        ),
        "#2b: L2-anchored voucher init.deletable_at < valid_until must fail with InvalidDateLogic, got: {err:?}"
    );
}

#[test]
fn verify_voucher_l2_retention_coverage_rejects_init_deletable_at_before_valid_until() {
    let (std_def, std_hash) = (
        &crate::test_utils::REGULAR_TEST_STANDARD.0,
        &crate::test_utils::REGULAR_TEST_STANDARD.1,
    );
    let alice = &ACTORS.alice.identity;
    let creator_sk = SigningKey::from_bytes(&[0x71; 32]);
    let g_sk = SigningKey::from_bytes(&[0x72; 32]);
    let s1_sk = SigningKey::from_bytes(&[0x73; 32]);
    let future_q = encode_quarter(2099, 4).unwrap();
    let manifest = sample_manifest_with_keys(&creator_sk, &g_sk, &[s1_sk], 1, future_q);
    let anchor_id = manifest.anchor_id().unwrap();
    let mut voucher = Voucher::create_with_key(
        crate::models::voucher::NewVoucherData {
            creator_profile: crate::models::profile::PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: crate::models::voucher::ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            non_redeemable_test_voucher: true,
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();

    voucher.valid_until = "2035-06-01T00:00:00Z".into();
    voucher.transactions[0].deletable_at = Some("2035-06-01T00:00:00Z".into());
    assert!(
        verify_voucher_l2_retention_coverage(&voucher, &manifest).is_ok(),
        "positive baseline: init.deletable_at == valid_until covered by 2099-Q4 must succeed"
    );

    voucher.transactions[0].deletable_at = Some("2030-01-01T00:00:00Z".into());
    let err = verify_voucher_l2_retention_coverage(&voucher, &manifest).unwrap_err();
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                ref msg
            )) if msg.contains("init.deletable_at must be >= voucher.valid_until")
        ),
        "#2b: init.deletable_at < valid_until must fail even when retain_until_quarter covers both, got: {err:?}"
    );
}

#[test]
fn e1_compute_l2_deadline_ms_caps_creator_redeem_at_180d_even_when_manifest_retention_longer() {
    let (std_def, std_hash) = (
        &crate::test_utils::REGULAR_TEST_STANDARD.0,
        &crate::test_utils::REGULAR_TEST_STANDARD.1,
    );
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let creator_sk = SigningKey::from_bytes(&[0x75; 32]);
    let g_sk = SigningKey::from_bytes(&[0x76; 32]);
    let s1_sk = SigningKey::from_bytes(&[0x77; 32]);
    let long_q = encode_quarter(2040, 4).unwrap();
    let manifest = sample_manifest_with_keys(&creator_sk, &g_sk, &[s1_sk], 1, long_q);
    let anchor_id = manifest.anchor_id().unwrap();
    let v0 = Voucher::create_with_key(
        crate::models::voucher::NewVoucherData {
            creator_profile: crate::models::profile::PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: crate::models::voucher::ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            non_redeemable_test_voucher: true,
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    let hk = crate::test_utils::derive_holder_key(&v0, &alice.signing_key);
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
    let bob_hk = crate::test_utils::setup_in_memory_wallet(bob)
        .rederive_secret_seed(&v1, bob)
        .unwrap();
    let (v2, _) = Voucher::create_redeem_transaction(
        &v1,
        std_def,
        &bob.user_id,
        &bob.signing_key,
        bob_hk,
        &alice.user_id,
        "50.00",
        Some(false),
    )
    .unwrap();

    let expected_grace_ms = crate::services::utils::parse_timestamp_ms(&v2.valid_until)
        .unwrap()
        + (crate::models::voucher::COURTESY_REDEEM_GRACE_DAYS as u64) * 86_400_000;
    let deadline_ms = compute_l2_deadline_ms(&v2, &alice.user_id, Some(&manifest)).unwrap();
    assert_eq!(
        deadline_ms, expected_grace_ms,
        "E1: creator courtesy redeem L2 deadline must be capped at valid_until + 180d even when manifest retention is 2040-Q4"
    );
}

#[allow(clippy::type_complexity)]
fn issue1_byzantine_fixture() -> (
    SigningKey,
    SigningKey,
    SigningKey,
    AnchorManifest,
    [u8; 32],
    Voucher,
    Vec<ExpectedHopLock>,
    u16,
    LockReceipt,
    LockReceipt,
    CheckoutTrustPolicy<'static>,
) {
    let creator_mig_sk = SigningKey::from_bytes(&[0x31; 32]);
    let g_mig_sk = SigningKey::from_bytes(&[0x32; 32]);
    let s1 = SigningKey::from_bytes(&[0x41; 32]);
    let s2 = SigningKey::from_bytes(&[0x42; 32]);
    let s3 = SigningKey::from_bytes(&[0x43; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_mig_sk,
        &g_mig_sk,
        &[s1.clone(), s2.clone(), s3.clone()],
        2,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();
    let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
    let mut voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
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
        &std_def,
        &std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    attach_guarantor_sig(&mut voucher);
    let child_lock =
        crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "id").unwrap();
    let slot = derive_slot(
        &anchor_id,
        &derive_challenge_tag_bytes(&voucher.transactions[0]).unwrap(),
    );
    let expected_hops = vec![ExpectedHopLock {
        slot,
        child_lock,
        expected_entry_hash: [0x77; 32],
    }];
    let h0 = &expected_hops[0];
    let nonce = [0x44; 32];
    let trusted: &'static [LockPubKey] = Box::leak(Box::new([
        s1.verifying_key().to_bytes(),
        s2.verifying_key().to_bytes(),
    ]));
    let trusted_g: &'static [String] =
        Box::leak(Box::new([ACTORS.guarantor1.identity.user_id.clone()]));
    let pol = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: trusted,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: trusted_g,
    };
    let r1 = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce,
    );
    let r2 = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        nonce,
    );
    (
        s1,
        s2,
        s3,
        manifest,
        anchor_id,
        voucher,
        expected_hops,
        retain_q,
        r1,
        r2,
        pol,
    )
}

#[test]
fn issue1a_wrong_quarter_untrusted_server_excluded_green() {
    let (_s1, _s2, s3, manifest, anchor_id, voucher, expected_hops, _q, r1, r2, pol) =
        issue1_byzantine_fixture();
    let h0 = &expected_hops[0];
    let r3_wrong_q = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        encode_quarter(2035, 3).unwrap(),
        [0x44; 32],
    );
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &[0x44; 32],
            &[r1, r2, r3_wrong_q],
            &[],
            pol
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));
}

#[test]
fn issue1b_untrusted_bare_or_forged_conflict_does_not_dos_trusted_green() {
    let (_s1, _s2, s3, manifest, anchor_id, voucher, expected_hops, retain_q, r1, r2, pol) =
        issue1_byzantine_fixture();
    let h0 = &expected_hops[0];
    let c3_bare = sign_receipt(
        &s3,
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        (h0.slot, [0x99; 32], [0x98; 32]),
        retain_q,
        [0x44; 32],
    );
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &[0x44; 32],
            &[r1.clone(), r2.clone(), c3_bare.clone()],
            &[],
            pol
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &[0x44; 32],
            &[r1.clone(), c3_bare.clone()],
            &[],
            pol
        ),
        L2ProcessingOutcome::Yellow { .. }
    ));
    let forged_comp = humoco_proto::LockEntry {
        slot: h0.slot,
        parent_slot: [0u8; 32],
        output_branch: 0,
        depth: 0,
        child_lock: [0x99; 32],
        sender_pubkey: [0x11; 32],
        receiver_pubkey_hash: [0x12; 32],
        change_pubkey_hash: None,
        causal_sig: [0x13; 64],
        root_mig_sig: None,
        encrypted_payload: [0xAA; 361],
        pow_nonce: 0,
    };
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &[0x44; 32],
            &[r1, r2, c3_bare],
            &[forged_comp],
            pol
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));
}

#[test]
fn issue1c_self_equivocator_excluded_green() {
    let (_s1, _s2, s3, manifest, anchor_id, voucher, expected_hops, retain_q, r1, r2, pol) =
        issue1_byzantine_fixture();
    let h0 = &expected_hops[0];
    let eq3_a = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, h0.child_lock, h0.expected_entry_hash),
        retain_q,
        [0x44; 32],
    );
    let eq3_b = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (h0.slot, [0x97; 32], [0x96; 32]),
        retain_q,
        [0x44; 32],
    );
    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &[0x44; 32],
            &[r1, r2, eq3_a, eq3_b],
            &[],
            pol
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));
}

#[test]
fn c2_local_hop_matches_l2_entry_rejects_tampered_receiver_hash_cached_and_uncached() {
    let (voucher, _manifest, anchor_id, _retain_q, _expected_hops, _servers) =
        build_two_hop_ancestor_checkout_fixture();
    // Hop 0 check (root_mig_sig positive & mismatch controls):
    let mut v0 = voucher.clone();
    v0.transactions.truncate(1);
    let nonce = bs58::decode(&v0.voucher_nonce).into_vec().unwrap();
    let (gen_key, _) = crypto::derive_ephemeral_key_pair(
        &ACTORS.alice.identity.signing_key,
        &nonce,
        "genesis",
    )
    .unwrap();
    let c0 = crate::services::l2_causality::create_output_proof(&v0, &gen_key).unwrap();
    let mut c0_map = BTreeMap::new();
    c0_map.insert(v0.transactions[0].t_id.clone(), c0);
    let init_tid = crypto::decode_bs58_fixed::<32>(&v0.transactions[0].t_id, "tid0").unwrap();
    let gen_pub = crypto::decode_bs58_fixed::<32>(
        v0.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
        "gp0",
    )
    .unwrap();
    let rms = sign_root_mig_auth(
        &SigningKey::from_bytes(&[72u8; 32]),
        &anchor_id,
        &derive_slot(&anchor_id, &init_tid),
        &gen_pub,
    );
    let valid_h0 = build_hop_lock_entry(&v0, 0, &c0_map, Some(rms), 0).unwrap();
    assert!(local_hop_matches_l2_entry(
        &v0,
        0,
        &BTreeMap::new(),
        Some(rms),
        &valid_h0
    ));
    assert!(!local_hop_matches_l2_entry(
        &v0,
        0,
        &BTreeMap::new(),
        Some([0x45; 64]),
        &valid_h0
    ));
    let mut h0_no_rms = valid_h0.clone();
    h0_no_rms.root_mig_sig = None;
    assert!(!local_hop_matches_l2_entry(
        &v0,
        0,
        &BTreeMap::new(),
        None,
        &h0_no_rms
    ));

    let holder_key =
        crate::test_utils::derive_holder_key(&voucher, &ACTORS.alice.identity.signing_key);
    let c1 = crate::services::l2_causality::create_output_proof(&voucher, holder_key).unwrap();
    let mut c_map = BTreeMap::new();
    c_map.insert(voucher.transactions[1].t_id.clone(), c1);
    let valid_entry = build_hop_lock_entry(&voucher, 1, &c_map, None, 0).unwrap();

    assert!(local_hop_matches_l2_entry(
        &voucher,
        1,
        &c_map,
        None,
        &valid_entry
    ));
    assert!(local_hop_matches_l2_entry(
        &voucher,
        1,
        &BTreeMap::new(),
        None,
        &valid_entry
    ));

    // Poisoned B1 entry: identical child_lock & encrypted_payload, tampered receiver_pubkey_hash.
    let mut tampered_receiver = valid_entry.clone();
    tampered_receiver.receiver_pubkey_hash = [0xAA; 32];
    assert!(
        !local_hop_matches_l2_entry(&voucher, 1, &c_map, None, &tampered_receiver),
        "C2 cached: altered receiver_pubkey_hash MUST return false"
    );
    assert!(
        !local_hop_matches_l2_entry(&voucher, 1, &BTreeMap::new(), None, &tampered_receiver),
        "C2 uncached: altered receiver_pubkey_hash MUST return false"
    );

    // Poisoned payload / slot / child_lock / spurious root_mig_sig on hop > 0.
    let mut tampered_payload = valid_entry.clone();
    tampered_payload.encrypted_payload[0] ^= 0xFF;
    assert!(!local_hop_matches_l2_entry(
        &voucher,
        1,
        &c_map,
        None,
        &tampered_payload
    ));
    assert!(!local_hop_matches_l2_entry(
        &voucher,
        1,
        &BTreeMap::new(),
        None,
        &tampered_payload
    ));

    let mut tampered_slot = valid_entry.clone();
    tampered_slot.slot = [0xEF; 32];
    assert!(!local_hop_matches_l2_entry(
        &voucher,
        1,
        &c_map,
        None,
        &tampered_slot
    ));

    let mut tampered_child = valid_entry.clone();
    tampered_child.child_lock = [0xEE; 32];
    assert!(!local_hop_matches_l2_entry(
        &voucher,
        1,
        &c_map,
        None,
        &tampered_child
    ));

    let mut spurious_rms = valid_entry;
    spurious_rms.root_mig_sig = Some([0xBB; 64]);
    assert!(!local_hop_matches_l2_entry(
        &voucher,
        1,
        &BTreeMap::new(),
        None,
        &spurious_rms
    ));
}

#[test]
fn c3_merge_quorum_certificates_strips_equivocator_from_existing_target_commutatively() {
    let (_voucher, manifest, anchor_id, retain_q, expected_hops, [s1, s2, s3]) =
        build_two_hop_ancestor_checkout_fixture();
    let slot = expected_hops[0].slot;
    let child_a = expected_hops[0].child_lock;
    let eh_a = expected_hops[0].expected_entry_hash;
    let child_b = [0x54; 32];
    let eh_b = [0x55; 32];
    let nonce = [0x56; 32];

    let r1_a = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_a, eh_a),
        retain_q,
        nonce,
    );
    let r2_a = sign_receipt(
        &s2,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_a, eh_a),
        retain_q,
        nonce,
    );
    let r3_a = sign_receipt(
        &s3,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_a, eh_a),
        retain_q,
        nonce,
    );
    let r1_b = sign_receipt(
        &s1,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_b, eh_b),
        retain_q,
        nonce,
    );

    // Subcase 1: Merge [r1_a, r2_a] first -> target holds 1 QC.
    let mut target: Vec<QuorumCertificate> = Vec::new();
    assert!(
        merge_quorum_certificates(
            &mut target,
            &[r1_a.clone(), r2_a.clone()],
            &manifest,
            &anchor_id,
            None,
            16
        )
        .unwrap()
    );
    assert_eq!(target.len(), 1);

    // Now merge s1's equivocating [r1_b]: must strip s1 from existing target QC and drop sub-quorum target!
    let changed = merge_quorum_certificates(
        &mut target,
        std::slice::from_ref(&r1_b),
        &manifest,
        &anchor_id,
        None,
        16,
    )
    .unwrap();
    assert!(
        changed,
        "C3: removing equivocating server from existing target QC must report changed = true"
    );
    assert!(
        target.is_empty(),
        "C3: target QC dropping below threshold after equivocator removal must be evicted"
    );

    // Subcase 2: 3-of-3 receipts -> stripping equivocator s1 retains [s2, s3] above threshold 2.
    let mut target3: Vec<QuorumCertificate> = Vec::new();
    assert!(
        merge_quorum_certificates(
            &mut target3,
            &[r1_a, r2_a, r3_a],
            &manifest,
            &anchor_id,
            None,
            16
        )
        .unwrap()
    );
    let changed3 =
        merge_quorum_certificates(&mut target3, &[r1_b], &manifest, &anchor_id, None, 16)
            .unwrap();
    assert!(changed3);
    assert_eq!(target3.len(), 1);
    let remaining_pubs: Vec<LockPubKey> =
        target3[0].receipts.iter().map(|r| r.lock_pub).collect();
    assert_eq!(
        remaining_pubs,
        vec![s2.verifying_key().to_bytes(), s3.verifying_key().to_bytes()],
        "C3: must strip exact equivocator s1 while keeping honest [s2, s3]"
    );
}
#[test]
fn test_n1_neutral_regional_server_checkout_green_and_untrusted_creator_yellow() {
    let creator_sk = SigningKey::from_bytes(&[0x51; 32]);
    let g_sk = SigningKey::from_bytes(&[0x52; 32]);
    let regional_sk = SigningKey::from_bytes(&[0x53; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = sample_manifest_with_keys(
        &creator_sk,
        &g_sk,
        std::slice::from_ref(&regional_sk),
        1,
        retain_q,
    );
    let anchor_id = manifest.anchor_id().unwrap();
    let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
    let voucher = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "20.00".to_string(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".to_string()),
            layer2_anchor: Some(anchor_id),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    let init = &voucher.transactions[0];
    let child_lock = crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap();
    let slot = derive_slot(&anchor_id, &child_lock);
    let nonce = [0x99; 32];
    let eh = [0x88; 32];
    let r = sign_receipt(
        &regional_sk,
        LockReceiptKind::FirstWrite,
        &anchor_id,
        (slot, child_lock, eh),
        retain_q,
        nonce,
    );
    let expected_hops = vec![ExpectedHopLock {
        slot,
        child_lock,
        expected_entry_hash: eh,
    }];
    let reg_pub = regional_sk.verifying_key().to_bytes();

    // 1. Foreign merchant independently pins the neutral N=1 regional server -> Green!
    let out_green = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        std::slice::from_ref(&r),
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &[reg_pub],
            independently_pinned_creator_keys: &[reg_pub],
            trusted_guarantor_ids: &[],
        },
    );
    assert!(matches!(out_green, L2ProcessingOutcome::Confirmed { .. }));

    // 2. Foreign merchant has NOT pinned creator's N=1 server and has no trusted guarantor -> Yellow!
    let out_yellow = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        std::slice::from_ref(&r),
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &[reg_pub],
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &[],
        },
    );
    assert!(matches!(out_yellow, L2ProcessingOutcome::Yellow { .. }));

    // 3. Creator self-redemption -> Green!
    let out_self = evaluate_voucher_chain_checkout(
        &voucher,
        &manifest,
        &expected_hops,
        None,
        &nonce,
        &[r],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.alice.identity.user_id,
            base_trusted_keys: &[reg_pub],
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &[],
        },
    );
    assert!(matches!(out_self, L2ProcessingOutcome::Confirmed { .. }));
}

#[test]
fn test_pubkey_domain_relocation_merges_newer_locator_and_rejects_forged_sig() {
    let creator_sk = SigningKey::from_bytes(&[0x61; 32]);
    let admin_sk = SigningKey::from_bytes(&[0x62; 32]);
    let lock_pub = SigningKey::from_bytes(&[0x63; 32])
        .verifying_key()
        .to_bytes();
    let retain_q = encode_quarter(2035, 4).unwrap();

    let mk_entry = |url: &str, issued_at: u64, signer: &SigningKey| {
        let mut e = crate::test_utils::signed_server_entry(
            format!("{url}/sync.php"),
            format!("{url}/data"),
            &admin_sk,
            lock_pub,
        );
        e.locator_issued_at = issued_at;
        let msg = humoco_proto::format_lock_delegate_message(
            &e.admin_pub,
            &e.lock_pub,
            &e.write_url,
            &e.read_url,
            e.locator_issued_at,
        );
        e.locator_sig = signer.sign(msg.as_bytes()).to_bytes();
        e
    };

    let m_v1 = AnchorManifest {
        threshold: 1,
        servers: vec![mk_entry("https://old.verein.org", 1_794_916_800, &admin_sk)],
        creator_root_pub: creator_sk.verifying_key().to_bytes(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let m_v2 = AnchorManifest {
        threshold: 1,
        servers: vec![mk_entry("https://new.verein.org", 1_794_917_000, &admin_sk)],
        creator_root_pub: creator_sk.verifying_key().to_bytes(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let aid = m_v1.anchor_id().unwrap();
    assert_eq!(aid, m_v2.anchor_id().unwrap());

    let merged = AnchorManifest::merge_verified_locators(&aid, Some(&m_v1), Some(&m_v2))
        .unwrap()
        .unwrap();
    assert_eq!(
        merged.servers[0].write_url,
        "https://new.verein.org/sync.php"
    );

    // Negative control: forged locator_sig signed by wrong key must fail verify_anchor_id.
    let wrong_sk = SigningKey::from_bytes(&[0x64; 32]);
    let m_forged = AnchorManifest {
        threshold: 1,
        servers: vec![mk_entry("https://evil.example", 1_794_918_000, &wrong_sk)],
        creator_root_pub: creator_sk.verifying_key().to_bytes(),
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    assert_eq!(
        AnchorManifest::merge_verified_locators(&aid, Some(&m_v1), Some(&m_forged)),
        Err("invalid server locator_sig delegation signature")
    );
}

#[test]
fn test_verify_incoming_manifest_not_future_exact_boundaries() {
    use ed25519_dalek::{Signer, SigningKey};

    struct MockClockReset;
    impl Drop for MockClockReset {
        fn drop(&mut self) {
            crate::services::utils::set_mock_time(None);
        }
    }
    crate::services::utils::set_mock_time(Some("2026-10-18T12:00:00Z".to_string()));
    let _reset = MockClockReset;

    let admin_sk = SigningKey::from_bytes(&[0x71; 32]);
    let lock_sk = SigningKey::from_bytes(&[0x72; 32]);
    let creator_sk = SigningKey::from_bytes(&[0x73; 32]);
    let retain_q = humoco_proto::encode_quarter(2035, 4).unwrap();
    let now_secs = crate::services::utils::now_utc().timestamp() as u64;
    let grace = crate::services::utils::MAX_FUTURE_GRACE_PERIOD_SECONDS as u64;
    let exact_limit_secs = now_secs + grace;

    let mk_manifest = |issued_at_ms: u64, locator_issued_at: u64| {
        let mut e = ServerEntry {
            write_url: "https://verein.example/sync.php".into(),
            read_url: "https://verein.example/d".into(),
            admin_pub: admin_sk.verifying_key().to_bytes(),
            lock_pub: lock_sk.verifying_key().to_bytes(),
            locator_issued_at,
            locator_sig: [0u8; 64],
        };
        let msg = humoco_proto::format_lock_delegate_message(
            &e.admin_pub,
            &e.lock_pub,
            &e.write_url,
            &e.read_url,
            e.locator_issued_at,
        );
        e.locator_sig = admin_sk.sign(msg.as_bytes()).to_bytes();
        AnchorManifest {
            threshold: 1,
            servers: vec![e],
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms,
            retain_until_quarter: retain_q,
        }
    };

    // Positive baseline: past/current timestamp and exact inclusive limit `now + grace` must pass.
    assert!(
        verify_incoming_manifest_not_future(&mk_manifest(now_secs * 1_000, now_secs,)).is_ok()
    );
    assert!(
        verify_incoming_manifest_not_future(&mk_manifest(
            exact_limit_secs * 1_000,
            exact_limit_secs,
        ))
        .is_ok()
    );

    // Past grace (+1ms) on `issued_at_ms` must fail with exact SecurityViolation message.
    let future_issued_err = verify_incoming_manifest_not_future(&mk_manifest(
        exact_limit_secs * 1_000 + 1,
        now_secs,
    ))
    .unwrap_err();
    assert!(
        matches!(
            future_issued_err,
            VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(ref m)
            ) if m == "incoming AnchorManifest issued_at_ms is too far in the future"
        ),
        "unexpected error for future issued_at_ms: {:?}",
        future_issued_err
    );

    // Past grace (+1s) on `server.locator_issued_at` must fail with exact SecurityViolation message.
    let future_loc_err = verify_incoming_manifest_not_future(&mk_manifest(
        now_secs * 1_000,
        exact_limit_secs + 1,
    ))
    .unwrap_err();
    assert!(
        matches!(
            future_loc_err,
            VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(ref m)
            ) if m == "incoming AnchorManifest server locator_issued_at is too far in the future"
        ),
        "unexpected error for future locator_issued_at: {:?}",
        future_loc_err
    );
}
