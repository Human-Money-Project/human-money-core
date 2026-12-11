//! Wave-5 Stabilization Invariant Tests (`#1`–`#12`) for `human-money-core`.

use std::collections::{BTreeMap, HashMap};

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::ContainerConfig;
use human_money_core::app_service::AppService;
use human_money_core::error::{Error, ValidationError};
use human_money_core::humoco_proto::{
    AnchorAuthority, AnchorManifest, CommitteeSignature, GenesisTicket, ImportAck, LockReceipt,
    LockReceiptKind, NominatedBy, ServerEntry, encode_quarter,
    rotation::compute_import_union_state_hash,
};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::l2_intent::{
    IntentCheckoutTrustPolicy, IntentTerminalResolution, L2SendIntent,
};
use human_money_core::models::layer2_api::{
    L2ProcessingOutcome, ObservedSlotState, VoucherReconciliationResult,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::signature::{DetachedSignature, SigningRequestBundle};
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::services::conflict_manager::{
    ForeignGossipOutcome, create_fingerprint_for_transaction, create_proof_of_double_spend,
    insert_foreign_gossip_trace, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::{decode_bs58_fixed, derive_ephemeral_key_pair};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, ExpectedHopLock, build_hop_lock_entry, compute_voucher_expected_hop_locks,
    derive_anchor_mig_signing_key, derive_challenge_tag_bytes, detect_all_equivocations,
    detect_equivocation, evaluate_voucher_chain_checkout, sign_root_mig_auth,
    verify_competing_causal_conflict,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, build_creator_rotation_proposal,
};
use human_money_core::services::utils::{now_utc, parse_timestamp_ms, set_mock_time};
use human_money_core::storage::{AuthMethod, FileStorage};
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, create_custom_standard,
    create_guarantor_signature_with_time, setup_in_memory_wallet, setup_service_with_profile,
    signed_server_entry,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use tempfile::TempDir;

struct MockTimeGuard;
impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn stds_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn mk_server(seed: u8, role: NominatedBy) -> (SigningKey, ServerEntry) {
    let sk = SigningKey::from_bytes(&[seed; 32]);
    let pk = sk.verifying_key().to_bytes();
    let entry = signed_server_entry(
        format!("https://s{seed}.example/sync.php"),
        format!("https://s{seed}.example/locks"),
        &sk,
        pk,
        role,
    );
    (sk, entry)
}

fn mk_manifest(
    seed: u8,
    cmig: &SigningKey,
    servers: Vec<ServerEntry>,
    threshold: u8,
    retain_q: u16,
) -> (AnchorManifest, [u8; 32]) {
    let base_secs = u64::try_from(now_utc().timestamp())
        .unwrap()
        .saturating_sub(3600);
    let m = AnchorManifest {
        revision: 1,
        threshold,
        servers,
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        migration_chain: vec![],
        issued_at_ms: (base_secs + u64::from(seed)) * 1_000,
        retain_until_quarter: retain_q,
    };
    let aid = m.rev1_anchor_id().unwrap();
    (m, aid)
}

fn rotate_with_commit_sigs(
    aid: [u8; 32],
    prev: &AnchorManifest,
    new_servers: Vec<ServerEntry>,
    new_keys: &[&SigningKey],
    commit_sks: &[&SigningKey],
    cmig: &SigningKey,
    threshold: u8,
) -> AnchorManifest {
    let proposed_at = prev.issued_at_ms / 1_000 + 60;
    let prop =
        build_creator_rotation_proposal(aid, prev, threshold, new_servers, proposed_at, cmig)
            .unwrap();
    let ph = prop.core_digest().unwrap();
    let sh = compute_import_union_state_hash(&aid, 2, None, &BTreeMap::new()).unwrap();
    let acks: Vec<ImportAck> = new_keys
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id: aid,
                proposal_hash: ph,
                to_rev: 2,
                imported_state_hash: sh,
                retain_until_quarter: prev.retain_until_quarter,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: proposed_at + 1,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let cd = human_money_core::humoco_proto::MigrationCert::commit_digest(&aid, &ph, 2, &sh);
    let commit_sigs: Vec<CommitteeSignature> = commit_sks
        .iter()
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: proposed_at + 2,
            sig: sk.sign(&cd).to_bytes(),
        })
        .collect();
    assemble_migrated_manifest(prev, &aid, prop, sh, acks, commit_sigs)
        .unwrap()
        .0
}

#[allow(clippy::too_many_arguments)]
fn sign_rcpt(
    sk: &SigningKey,
    kind: LockReceiptKind,
    aid: &[u8; 32],
    retain_q: u16,
    rev: u64,
    slot: [u8; 32],
    child: [u8; 32],
    eh: [u8; 32],
    nonce: [u8; 32],
) -> LockReceipt {
    let lp = sk.verifying_key().to_bytes();
    let mut r = LockReceipt {
        kind,
        lock_pub: lp,
        bucket: human_money_core::humoco_proto::derive_bucket(aid, &lp),
        slot,
        child_lock: child,
        entry_hash: eh,
        retain_until_quarter: retain_q,
        manifest_revision: rev,
        write_seq: if kind == LockReceiptKind::FirstWrite {
            1
        } else {
            0
        },
        bucket_head: [0x33; 32],
        recipient_nonce: nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

fn mk_tickets(aid: [u8; 32], retain_q: u16, sks: &[&SigningKey]) -> Vec<GenesisTicket> {
    let issued_at = u64::try_from(now_utc().timestamp())
        .unwrap()
        .saturating_sub(3600);
    sks.iter()
        .map(|sk| {
            let mut t = GenesisTicket {
                anchor_id: aid,
                retain_until_quarter: retain_q,
                issued_at,
                lock_pub: sk.verifying_key().to_bytes(),
                bound_root_slot: None,
                sig: [0; 64],
            };
            t.sig = sk.sign(&t.digest()).to_bytes();
            t
        })
        .collect()
}

fn setup_app_anchored(
    app: &mut AppService,
    pw: &str,
    nonce: &[u8],
    seed: u8,
    retain_q: u16,
) -> (AnchorManifest, [SigningKey; 3], [u8; 32], SigningKey) {
    let cmig = app
        .with_wallet_and_identity(|_, id| derive_anchor_mig_signing_key(id, nonce))
        .unwrap()
        .unwrap();
    let (sk0, s0) = mk_server(seed, NominatedBy::Creator);
    let (sk1, s1) = mk_server(seed.wrapping_add(1), NominatedBy::Creator);
    let (sk2, s2) = mk_server(seed.wrapping_add(2), NominatedBy::Creator);
    let (m, aid) = mk_manifest(seed, &cmig, vec![s0, s1, s2], 2, retain_q);
    let tix = mk_tickets(aid, retain_q, &[&sk0, &sk1, &sk2]);
    app.register_l2_anchor_template_with_nonce(m.clone(), tix, Some(nonce), Some(pw))
        .unwrap();
    (m, [sk0, sk1, sk2], aid, cmig)
}

fn mint_voucher_on_app_with(
    app: &mut AppService,
    pw: &str,
    aid: Option<[u8; 32]>,
    amount: &str,
    validity: &str,
    std_toml: &str,
    stds: &HashMap<String, String>,
) -> (Voucher, String) {
    let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = app
        .create_new_voucher(
            std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: amount.into(),
                    ..Default::default()
                },
                validity_duration: Some(validity.into()),
                layer2_anchor: aid,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let g = &ACTORS.male_guarantor;
    let gsig = create_guarantor_signature_with_time(
        &v,
        &g.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    let bytes = setup_in_memory_wallet(&g.identity)
        .create_detached_signature_response(
            &g.identity,
            &v,
            DetachedSignature::new(gsig),
            None,
            ContainerConfig::Cleartext,
        )
        .unwrap();
    let lid = app
        .process_and_attach_signature(&bytes, stds, None, Some(pw))
        .unwrap();
    let stored = app
        .with_wallet(|w| w.voucher_store.vouchers[&lid].voucher.clone())
        .unwrap();
    (stored, lid)
}

fn mint_voucher_on_app(
    app: &mut AppService,
    pw: &str,
    aid: [u8; 32],
    amount: &str,
) -> (Voucher, String) {
    mint_voucher_on_app_with(
        app,
        pw,
        Some(aid),
        amount,
        "P2Y",
        &REGULAR_TEST_STANDARD_TOML,
        &stds_map(),
    )
}

fn mk_init_voucher_and_hop0(aid: [u8; 32], cmig: &SigningKey) -> (Voucher, ExpectedHopLock) {
    let mut w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let v = w
        .create_new_voucher(
            &ACTORS.alice.identity,
            std_def,
            std_hash,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                layer2_anchor: Some(aid),
                ..Default::default()
            },
        )
        .unwrap();
    let init_tx = &v.transactions[0];
    let ds = derive_challenge_tag_bytes(init_tx).unwrap();
    let slot = human_money_core::humoco_proto::derive_slot(&aid, &ds);
    let gen_pub: [u8; 32] = bs58::decode(init_tx.sender_ephemeral_pub.as_deref().unwrap())
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let root_sig = sign_root_mig_auth(cmig, &aid, &slot, &gen_pub);
    let v_nonce = decode_bs58_fixed::<16>(&v.voucher_nonce, "voucher_nonce").unwrap();
    let (genesis_sk, _) =
        derive_ephemeral_key_pair(&ACTORS.alice.identity.signing_key, &v_nonce, "genesis").unwrap();
    let proof = create_output_proof(
        &v,
        human_money_core::services::crypto::EphemeralKey::from_signing_key(genesis_sk),
    )
    .unwrap();
    let causal = BTreeMap::from([(init_tx.t_id.clone(), proof)]);
    let hops = compute_voucher_expected_hop_locks(&v, &causal, Some(root_sig)).unwrap();
    (v, hops.into_iter().next().unwrap())
}

/// `#1`: Trusting only Rev 2 after rotating from an untrusted Rev 1 downgrades to `Yellow`,
/// while a verified ConflictSeen on the hop still takes priority (`Quarantined`).
#[test]
fn w5_01a_untrusted_rev1_to_trusted_rev2_rotation_downgrades_to_yellow() {
    let cmig = SigningKey::from_bytes(&[101u8; 32]);
    let (r1a, e1a) = mk_server(11, NominatedBy::Creator);
    let (r1b, e1b) = mk_server(12, NominatedBy::Creator);
    let (r1c, e1c) = mk_server(13, NominatedBy::Creator);
    let (r2a, e2a) = mk_server(14, NominatedBy::Creator);
    let (r2b, e2b) = mk_server(15, NominatedBy::Creator);
    let (r2c, e2c) = mk_server(16, NominatedBy::Creator);
    let rq = encode_quarter(2035, 1).unwrap();
    let (rev1, aid) = mk_manifest(1, &cmig, vec![e1a, e1b, e1c], 2, rq);
    let rev2 = rotate_with_commit_sigs(
        aid,
        &rev1,
        vec![e2a, e2b, e2c],
        &[&r2a, &r2b, &r2c],
        &[&r1a, &r1b, &r1c],
        &cmig,
        2,
    );
    let (v, hop0) = mk_init_voucher_and_hop0(aid, &cmig);
    let nonce = [0x11; 32];
    let r_ok = vec![
        sign_rcpt(
            &r2a,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            hop0.slot,
            hop0.child_lock,
            hop0.expected_entry_hash,
            nonce,
        ),
        sign_rcpt(
            &r2b,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            hop0.slot,
            hop0.child_lock,
            hop0.expected_entry_hash,
            nonce,
        ),
        sign_rcpt(
            &r2c,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            hop0.slot,
            hop0.child_lock,
            hop0.expected_entry_hash,
            nonce,
        ),
    ];
    let r2_keys = vec![
        r2a.verifying_key().to_bytes(),
        r2b.verifying_key().to_bytes(),
        r2c.verifying_key().to_bytes(),
    ];
    let mut full_keys = r2_keys.clone();
    full_keys.extend([
        r1a.verifying_key().to_bytes(),
        r1b.verifying_key().to_bytes(),
    ]);

    let ok = evaluate_voucher_chain_checkout(
        &v,
        &rev2,
        std::slice::from_ref(&hop0),
        None,
        &nonce,
        &r_ok,
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &full_keys,
            independently_pinned_creator_keys: &full_keys,
            trusted_guarantor_ids: &[],
        },
    );
    assert!(matches!(ok, L2ProcessingOutcome::Confirmed { .. }));

    let yellow = evaluate_voucher_chain_checkout(
        &v,
        &rev2,
        std::slice::from_ref(&hop0),
        None,
        &nonce,
        &r_ok,
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &r2_keys,
            independently_pinned_creator_keys: &r2_keys,
            trusted_guarantor_ids: &[],
        },
    );
    assert!(
        matches!(yellow, L2ProcessingOutcome::Yellow { ref reason } if reason.contains("commit signatures"))
    );

    let conflict_r = sign_rcpt(
        &r2a,
        LockReceiptKind::ConflictSeen,
        &aid,
        rq,
        2,
        hop0.slot,
        [0x99; 32],
        [0x88; 32],
        nonce,
    );
    let red = evaluate_voucher_chain_checkout(
        &v,
        &rev2,
        &[hop0],
        None,
        &nonce,
        &[conflict_r, r_ok[1].clone()],
        &[],
        CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &r2_keys,
            independently_pinned_creator_keys: &r2_keys,
            trusted_guarantor_ids: &[],
        },
    );
    assert!(matches!(red, L2ProcessingOutcome::Quarantined { .. }));
}

/// `#1`: A 2-of-3 split-quorum `commit_sigs` rotation where only 1 historical signer is trusted
/// stays `Yellow`; supplying all 3 `commit_sigs` upgrades to `Confirmed`.
#[test]
fn w5_01b_split_quorum_commit_sigs_2of3_downgrades_to_yellow() {
    let cmig = SigningKey::from_bytes(&[102u8; 32]);
    let (r1a, e1a) = mk_server(21, NominatedBy::Creator);
    let (r1b, e1b) = mk_server(22, NominatedBy::Creator);
    let (r1c, e1c) = mk_server(23, NominatedBy::Creator);
    let (r2a, e2a) = mk_server(24, NominatedBy::Creator);
    let (r2b, e2b) = mk_server(25, NominatedBy::Creator);
    let (r2c, e2c) = mk_server(26, NominatedBy::Creator);
    let rq = encode_quarter(2035, 1).unwrap();
    let (rev1, aid) = mk_manifest(2, &cmig, vec![e1a, e1b, e1c], 2, rq);
    let rev2_2of3 = rotate_with_commit_sigs(
        aid,
        &rev1,
        vec![e2a.clone(), e2b.clone(), e2c.clone()],
        &[&r2a, &r2b, &r2c],
        &[&r1a, &r1b],
        &cmig,
        2,
    );
    let rev2_3of3 = rotate_with_commit_sigs(
        aid,
        &rev1,
        vec![e2a, e2b, e2c],
        &[&r2a, &r2b, &r2c],
        &[&r1a, &r1b, &r1c],
        &cmig,
        2,
    );
    let (v, hop0) = mk_init_voucher_and_hop0(aid, &cmig);
    let nonce = [0x12; 32];
    let rcpts = vec![
        sign_rcpt(
            &r2a,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            hop0.slot,
            hop0.child_lock,
            hop0.expected_entry_hash,
            nonce,
        ),
        sign_rcpt(
            &r2b,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            hop0.slot,
            hop0.child_lock,
            hop0.expected_entry_hash,
            nonce,
        ),
        sign_rcpt(
            &r2c,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            hop0.slot,
            hop0.child_lock,
            hop0.expected_entry_hash,
            nonce,
        ),
    ];
    let trusted = vec![
        r1b.verifying_key().to_bytes(),
        r1c.verifying_key().to_bytes(),
        r2a.verifying_key().to_bytes(),
        r2b.verifying_key().to_bytes(),
    ];
    let policy = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted,
        independently_pinned_creator_keys: &trusted,
        trusted_guarantor_ids: &[],
    };
    let y = evaluate_voucher_chain_checkout(
        &v,
        &rev2_2of3,
        std::slice::from_ref(&hop0),
        None,
        &nonce,
        &rcpts,
        &[],
        policy,
    );
    assert!(matches!(y, L2ProcessingOutcome::Yellow { ref reason } if reason.contains("1/2")));
    let g =
        evaluate_voucher_chain_checkout(&v, &rev2_3of3, &[hop0], None, &nonce, &rcpts, &[], policy);
    assert!(matches!(g, L2ProcessingOutcome::Confirmed { .. }));
}

/// `#2`: Cross-bucket `FirstWrite` receipts from one server are not equivocations,
/// while same-bucket conflicting `FirstWrite` receipts are immediately detected.
#[test]
fn w5_02_cross_bucket_first_write_receipts_never_trigger_equivocation() {
    let sk = SigningKey::from_bytes(&[31u8; 32]);
    let lp = sk.verifying_key().to_bytes();
    let rq = encode_quarter(2035, 1).unwrap();
    let mut r_b1 = sign_rcpt(
        &sk,
        LockReceiptKind::FirstWrite,
        &[0xA1; 32],
        rq,
        1,
        [0x55; 32],
        [0x01; 32],
        [0x02; 32],
        [0x10; 32],
    );
    let mut r_b2 = sign_rcpt(
        &sk,
        LockReceiptKind::FirstWrite,
        &[0xA2; 32],
        rq,
        1,
        [0x55; 32],
        [0x03; 32],
        [0x04; 32],
        [0x20; 32],
    );
    r_b1.bucket = [0xB1; 32];
    r_b1.sig = sk.sign(&r_b1.digest()).to_bytes();
    r_b2.bucket = [0xB2; 32];
    r_b2.sig = sk.sign(&r_b2.digest()).to_bytes();
    assert!(detect_equivocation(&[r_b1.clone(), r_b2]).is_none());

    let mut r_same = sign_rcpt(
        &sk,
        LockReceiptKind::FirstWrite,
        &[0xA1; 32],
        rq,
        1,
        [0x55; 32],
        [0x09; 32],
        [0x08; 32],
        [0x30; 32],
    );
    r_same.bucket = [0xB1; 32];
    r_same.sig = sk.sign(&r_same.digest()).to_bytes();
    let pair = [r_b1, r_same];
    let proof = detect_equivocation(&pair)
        .expect("same-bucket FirstWrite conflict must produce EquivocationProof");
    assert_eq!(proof.receipt_a.bucket, [0xB1; 32]);
    assert!(detect_all_equivocations(&pair).contains(&lp));
}

/// `#3` + `#5`: Verified own-spend evidence learned from gossip/caches promotes into sealed
/// `own_fingerprints` (clamped `deletable_at >= valid_until`) and survives cache wipes.
#[test]
fn w5_03_05a_foreign_gossip_own_spend_promotes_and_survives_cache_wipe() {
    let (dir_a, dir_b, dir_r) = (
        TempDir::new().unwrap(),
        TempDir::new().unwrap(),
        TempDir::new().unwrap(),
    );
    let pw = "pw-w5-03";
    let rq = encode_quarter(2035, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir_a.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, aid, _) = setup_app_anchored(&mut alice, pw, b"w5-03", 41, rq);
    let (v0, v0_lid) = mint_voucher_on_app(&mut alice, pw, aid, "100.00");
    let backup = alice
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();

    // Device A offline-spends `v0` after the backup was taken.
    let (mut bob, _) = setup_service_with_profile(dir_b.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let req = MultiTransferRequest {
        recipient_id: bob_id,
        sources: vec![SourceTransfer {
            local_instance_id: v0_lid.clone(),
            amount_to_send: "100.00".into(),
        }],
        notes: None,
        sender_profile_name: None,
        use_privacy_mode: Some(true),
        wot_sync_json: None,
        contact_card_json: None,
    };
    let res = alice
        .create_transfer_bundle_with_l2_intents(req, &stds_map(), None, Some(pw), 0)
        .unwrap();
    bob.update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();
    bob.receive_bundle(&res.bundle_bytes, &stds_map(), None, Some(pw), true)
        .unwrap();
    let spent_tx = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .voucher
                .transactions[1]
                .clone()
        })
        .unwrap();
    let v_spent = bob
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
    let mut own_fp = create_fingerprint_for_transaction(&spent_tx, &v_spent).unwrap();
    own_fp.deletable_at = "2020-01-01T00:00:00Z".to_string();

    // Restore Device R from pre-spend backup, feed own-spend into gossip cache & receive a dummy bundle.
    let (mut restored, _) = setup_service_with_profile(dir_r.path(), &ACTORS.charlie, "Tmp", pw);
    restored
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword(pw),
            "pw-r",
            "dev-r".into(),
        )
        .unwrap();
    let (_v_other, other_lid) = mint_voucher_on_app_with(
        &mut bob,
        pw,
        None,
        "20.00",
        "P2Y",
        &REGULAR_TEST_STANDARD_TOML,
        &stds_map(),
    );
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let dummy_req = MultiTransferRequest {
        recipient_id: alice_id,
        sources: vec![SourceTransfer {
            local_instance_id: other_lid,
            amount_to_send: "20.00".into(),
        }],
        notes: None,
        sender_profile_name: None,
        use_privacy_mode: Some(true),
        wot_sync_json: None,
        contact_card_json: None,
    };
    let dummy_res = bob
        .create_transfer_bundle_with_l2_intents(dummy_req, &stds_map(), None, Some(pw), 0)
        .unwrap();
    let ds_tag = own_fp.ds_tag.clone();
    {
        let (w, _) = restored.get_unlocked_mut_for_test();
        assert!(matches!(
            insert_foreign_gossip_trace(&mut w.gossip_cache, own_fp),
            ForeignGossipOutcome::Inserted
        ));
    }
    restored
        .flush_wallet_and_seal_for_test(Some("pw-r"))
        .unwrap();
    restored
        .update_l2_anchor_manifest(manifest.clone(), Some("pw-r"))
        .unwrap();
    restored
        .receive_bundle(
            &dummy_res.bundle_bytes,
            &stds_map(),
            None,
            Some("pw-r"),
            true,
        )
        .unwrap();

    {
        let w = restored.get_wallet_mut().unwrap();
        assert_eq!(
            w.voucher_store.vouchers[&v0_lid].status,
            VoucherStatus::Archived
        );
        let promoted = &w.own_fingerprints.history[&ds_tag][0];
        assert!(
            parse_timestamp_ms(&promoted.deletable_at).unwrap()
                >= parse_timestamp_ms(&v0.valid_until).unwrap()
        );
        w.gossip_cache.foreign_traces.clear();
        w.gossip_cache.local_tips.clear();
        w.gossip_cache.proven_live_pairs.clear();
        w.witness_proof_store.entries.clear();
    }
    restored
        .flush_wallet_and_seal_for_test(Some("pw-r"))
        .unwrap();
    let rec = restored
        .reconcile_voucher_state(
            &v0_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some("pw-r"),
        )
        .unwrap();
    assert!(matches!(
        rec,
        VoucherReconciliationResult::AlreadySpent { .. }
    ));
}

/// `#3` + `#5`: `Wallet::import_proof` (`local_identity == None`) promotes SST-V5-verified own-spend
/// evidence into `own_fingerprints` while preserving `Quarantined` status on double-spent vouchers.
#[test]
fn w5_03_05b_self_offender_import_proof_without_identity_preserves_quarantined() {
    let mut alice_w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let v0 = alice_w
        .create_new_voucher(
            &ACTORS.alice.identity,
            std_def,
            std_hash,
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
                ..Default::default()
            },
        )
        .unwrap();
    let ephem = alice_w
        .rederive_secret_seed(&v0, &ACTORS.alice.identity)
        .unwrap();
    let (va, _) = v0
        .create_transaction(
            std_def,
            &ACTORS.alice.identity.user_id,
            &ACTORS.alice.identity.signing_key,
            ephem.clone(),
            &ACTORS.bob.identity.user_id,
            "50.00",
            None,
        )
        .unwrap();
    let (vb, _) = v0
        .create_transaction(
            std_def,
            &ACTORS.alice.identity.user_id,
            &ACTORS.alice.identity.signing_key,
            ephem,
            &ACTORS.charlie.identity.user_id,
            "50.00",
            None,
        )
        .unwrap();
    let txa = va.transactions[1].clone();
    let txb = vb.transactions[1].clone();
    let fpa = create_fingerprint_for_transaction(&txa, &va).unwrap();
    let fpb = create_fingerprint_for_transaction(&txb, &vb).unwrap();
    let ds = fpa.ds_tag.clone();
    let mut proof = create_proof_of_double_spend(
        ACTORS.alice.identity.user_id.clone(),
        v0.transactions[0].t_id.clone(),
        ds.clone(),
        vec![txa, txb],
        "2020-01-01T00:00:00Z".into(),
        &ACTORS.bob.identity,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fpa, fpb];
    for fp in &mut proof.fingerprints {
        fp.deletable_at = "2020-01-01T00:00:00Z".into();
    }
    resign_proof_of_double_spend(&mut proof, &ACTORS.bob.identity).unwrap();
    let lid_active = "v-active";
    let lid_q = "v-quarantined";
    alice_w.voucher_store.vouchers.insert(
        lid_active.into(),
        human_money_core::VoucherInstance {
            voucher: v0.clone(),
            status: VoucherStatus::Active,
            local_instance_id: lid_active.into(),
        },
    );
    alice_w.voucher_store.vouchers.insert(
        lid_q.into(),
        human_money_core::VoucherInstance {
            voucher: v0.clone(),
            status: VoucherStatus::Quarantined {
                reason: "dup".into(),
                conflict_tx_id: Some(va.transactions[1].t_id.clone()),
            },
            local_instance_id: lid_q.into(),
        },
    );

    alice_w.import_proof(proof, &ACTORS.alice.identity).unwrap();
    assert_eq!(
        alice_w.voucher_store.vouchers[lid_active].status,
        VoucherStatus::Archived
    );
    assert!(matches!(
        alice_w.voucher_store.vouchers[lid_q].status,
        VoucherStatus::Quarantined { .. }
    ));
    let promoted = &alice_w.own_fingerprints.history[&ds][0];
    assert!(
        parse_timestamp_ms(&promoted.deletable_at).unwrap()
            >= parse_timestamp_ms(&v0.valid_until).unwrap()
    );
}

/// `#4`: Uncached `verify_competing_causal_conflict` and `reconcile_voucher_hop_entry`
/// detect a same-`child_lock` entry carrying a hijacked `recipient_ephemeral_pub_hash`.
#[test]
fn w5_04_uncached_reconcile_and_causal_conflict_catch_b1_recipient_hijack() {
    let (dir_a, dir_b) = (TempDir::new().unwrap(), TempDir::new().unwrap());
    let pw = "pw-w5-04";
    let rq = encode_quarter(2035, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir_a.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, aid, cmig) = setup_app_anchored(&mut alice, pw, b"w5-04", 51, rq);
    let (v0_alice, v0_lid) = mint_voucher_on_app(&mut alice, pw, aid, "100.00");
    let (mut bob, _) = setup_service_with_profile(dir_b.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let req = MultiTransferRequest {
        recipient_id: bob_id,
        sources: vec![SourceTransfer {
            local_instance_id: v0_lid,
            amount_to_send: "40.00".into(),
        }],
        notes: None,
        sender_profile_name: None,
        use_privacy_mode: Some(true),
        wot_sync_json: None,
        contact_card_json: None,
    };
    let res = alice
        .create_transfer_bundle_with_l2_intents(req, &stds_map(), None, Some(pw), 0)
        .unwrap();
    bob.update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();
    bob.receive_bundle(&res.bundle_bytes, &stds_map(), None, Some(pw), true)
        .unwrap();
    let (bob_lid, bob_v) = bob
        .with_wallet(|w| {
            let (k, v) = w.voucher_store.vouchers.iter().next().unwrap();
            (k.clone(), v.voucher.clone())
        })
        .unwrap();
    // Clear Bob's local causal output cache for hop 1 to simulate uncached offline reception.
    bob.get_wallet_mut()
        .unwrap()
        .profile
        .l2_causal_outputs
        .clear();
    bob.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let alice_causal = alice
        .with_wallet(|w| w.profile.l2_causal_outputs.clone())
        .unwrap();
    let genuine = build_hop_lock_entry(&bob_v, 1, &alice_causal, None, 0).unwrap();
    let ds1 = derive_challenge_tag_bytes(&bob_v.transactions[1]).unwrap();
    let err_same = verify_competing_causal_conflict(
        &aid,
        &ds1,
        &genuine,
        &bob_v,
        None,
        Some(&cmig.verifying_key().to_bytes()),
        0,
    )
    .unwrap_err();
    assert!(
        matches!(err_same, Error::Validation(ValidationError::SecurityViolation(ref m)) if m.contains("identical"))
    );

    let hop1_ephem = alice
        .with_wallet_and_identity(|aw, id| aw.rederive_secret_seed(&v0_alice, id).unwrap())
        .unwrap();
    let mut hijack = genuine.clone();
    hijack.receiver_pubkey_hash = [0x77; 32];
    hijack.causal_sig = hop1_ephem
        .sign(&hijack.causal_proof(aid).digest().unwrap())
        .to_bytes();
    verify_competing_causal_conflict(
        &aid,
        &ds1,
        &hijack,
        &bob_v,
        None,
        Some(&cmig.verifying_key().to_bytes()),
        0,
    )
    .expect(
        "uncached causal conflict check must catch B1 recipient hijack with identical child_lock",
    );

    let ok_res = bob
        .reconcile_voucher_hop_entry(
            &bob_lid,
            1,
            ObservedSlotState::ConfirmedEntry {
                entry: &genuine,
                responded_matching: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert_eq!(ok_res, VoucherReconciliationResult::UnspentSafe);

    let q_res = bob
        .reconcile_voucher_hop_entry(
            &bob_lid,
            1,
            ObservedSlotState::ConfirmedEntry {
                entry: &hijack,
                responded_matching: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        q_res,
        VoucherReconciliationResult::ConflictDetected { .. }
    ));
}

/// `#6` + `#7`: Moderate forward jump (`1h..=5y`) holds `pending_clock_advance` until 24h soak;
/// post-NTP fallback with future `epoch_start_time` never rejects normal bundles via `BundlePredatesCurrentEpoch`.
#[test]
fn w5_06_07a_24h_soak_and_post_ntp_fallback_epoch_guard() {
    let (dir_a, dir_b) = (TempDir::new().unwrap(), TempDir::new().unwrap());
    let _guard = MockTimeGuard;
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some(base.to_rfc3339()));
    let pw = "pw-w5-06";
    let (mut alice, prof) = setup_service_with_profile(dir_a.path(), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(dir_b.path(), &ACTORS.bob, "Bob", pw);
    let (_v_bob, b_lid) = mint_voucher_on_app_with(
        &mut bob,
        pw,
        None,
        "50.00",
        "P2Y",
        &REGULAR_TEST_STANDARD_TOML,
        &stds_map(),
    );
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // Advance Alice clock +3y (< 5y): before 24h soak, seal timestamp stays at base, `pending_clock_advance` is Some.
    let jump_t = base + Duration::days(365 * 3);
    set_mock_time(Some(jump_t.to_rfc3339()));
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let storage = FileStorage::new(dir_a.path().join(&prof.folder_name));
    let rec = storage
        .load_seal(&AuthMethod::Password(pw))
        .unwrap()
        .unwrap();
    assert_eq!(
        rec.pending_clock_advance
            .as_deref()
            .and_then(|ts| parse_timestamp_ms(ts).ok()),
        Some(parse_timestamp_ms(&jump_t.to_rfc3339()).unwrap())
    );
    assert!(
        parse_timestamp_ms(&rec.seal.payload.timestamp).unwrap()
            <= parse_timestamp_ms(&(base + Duration::minutes(5)).to_rfc3339()).unwrap()
    );

    // Simulate post-NTP fallback back to `base`, while Alice already holds a future-epoch seal record:
    set_mock_time(Some((jump_t + Duration::hours(25)).to_rfc3339()));
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let rec_soaked = storage
        .load_seal(&AuthMethod::Password(pw))
        .unwrap()
        .unwrap();
    assert!(
        parse_timestamp_ms(&rec_soaked.seal.payload.timestamp).unwrap()
            >= parse_timestamp_ms(&jump_t.to_rfc3339()).unwrap()
    );
    let backup = alice
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    let out = alice
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword(pw),
            pw,
            "dev-ntp".into(),
        )
        .unwrap();
    set_mock_time(Some(base.to_rfc3339()));
    alice.logout();
    alice
        .login(&out.folder_name, pw, false, "dev-ntp".into())
        .unwrap();
    alice.unlock_session(pw, 600).unwrap();

    // Receive bundle at `base` despite `epoch_start_time` in `+3y`: post-NTP guard avoids false BundlePredatesCurrentEpoch.
    set_mock_time(Some(base.to_rfc3339()));
    let bundle = bob
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: alice_id,
                sources: vec![SourceTransfer {
                    local_instance_id: b_lid,
                    amount_to_send: "25.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &stds_map(),
            None,
            Some(pw),
            0,
        )
        .unwrap();
    alice
        .receive_bundle(&bundle.bundle_bytes, &stds_map(), None, Some(pw), true)
        .unwrap();
}

/// `#7`: Live `> 5y` clock drift disables `run_storage_cleanup` and blocks `stage_l2_send_intent` eviction.
#[test]
fn w5_07b_large_forward_drift_blocks_cleanup_and_256_intent_eviction() {
    let dir = TempDir::new().unwrap();
    let _guard = MockTimeGuard;
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some(base.to_rfc3339()));
    let pw = "pw-w5-07b";
    let (long_std, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |d| {
        d.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P10Y".into()];
    });
    let long_toml = toml::to_string(&long_std).unwrap();
    let long_stds = HashMap::from([(long_std.immutable.identity.uuid.clone(), long_toml.clone())]);
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let rq = encode_quarter(2038, 1).unwrap();
    let (manifest, _, aid, _) = setup_app_anchored(&mut app, pw, b"w5-07b", 55, rq);
    let (_, v0_lid) = mint_voucher_on_app_with(
        &mut app,
        pw,
        Some(aid),
        "100.00",
        "P10Y",
        &long_toml,
        &long_stds,
    );

    // Seed 256 terminal Confirmed intents (oldest past cutoff) and move clock +6y (> 5y drift).
    {
        let w = app.get_wallet_mut().unwrap();
        for i in 0..256 {
            w.profile.l2_send_intents.insert(
                format!("old-{i}"),
                L2SendIntent {
                    local_instance_id: format!("old-{i}"),
                    anchor_id: aid,
                    manifest: manifest.clone(),
                    genesis_tickets: vec![],
                    entries: vec![],
                    transaction_bytes: vec![],
                    created_at_ms: 1000,
                    root_valid_until_ms: 2000,
                    collected_receipts: vec![],
                    mismatched_first_write_receipts: vec![],
                    created_change_local_id: None,
                    excluded_equivocating_pubs: vec![],
                    conflict_seen_receipts: vec![],
                    terminal_resolution: Some(IntentTerminalResolution::Confirmed {
                        resolved_at_ms: 1_500,
                    }),
                },
            );
        }
    }
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    set_mock_time(Some((base + Duration::days(365 * 6)).to_rfc3339()));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    assert!(app.with_wallet(|w| w.is_clock_drift_detected()).unwrap());
    app.run_storage_cleanup(Some(pw)).unwrap();
    assert_eq!(
        app.with_wallet(|w| w.profile.l2_send_intents.len())
            .unwrap(),
        256
    );

    let err = app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: v0_lid,
                    amount_to_send: "10.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(true),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &long_stds,
            None,
            Some(pw),
            0,
        )
        .unwrap_err();
    assert!(
        matches!(err, Error::Validation(ValidationError::SecurityViolation(ref m)) if m.contains("capacity exhausted"))
    );
}

/// `#8`: A mismatched `FirstWrite` receipt on wave 1 is retained in `mismatched_first_write_receipts`
/// and triggers `EquivocationProof` + server exclusion when a conflicting `FirstWrite` arrives in wave 2.
#[test]
fn w5_08_mismatched_first_write_retained_across_waves_exposes_equivocation() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w5-08";
    let rq = encode_quarter(2035, 1).unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, keys, aid, _) = setup_app_anchored(&mut app, pw, b"w5-08", 61, rq);
    let (_, v0_lid) = mint_voucher_on_app(&mut app, pw, aid, "100.00");
    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest {
            recipient_id: ACTORS.bob.identity.user_id.clone(),
            sources: vec![SourceTransfer {
                local_instance_id: v0_lid,
                amount_to_send: "40.00".into(),
            }],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: Some(true),
            wot_sync_json: None,
            contact_card_json: None,
        },
        &stds_map(),
        None,
        Some(pw),
        0,
    )
    .unwrap();
    let intent = app.unresolved_l2_send_intents().unwrap().remove(0);
    let te = intent.entries.last().unwrap();
    let teh = te.entry_hash().unwrap();
    let n1 = [0xA1; 32];
    let n2 = [0xA2; 32];

    let r0_wrong = sign_rcpt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        manifest.revision,
        te.slot,
        [0xDD; 32],
        [0xEE; 32],
        n1,
    );
    let (term1, eq1) = app
        .record_intent_server_receipts(
            &intent.local_instance_id,
            &n1,
            &[r0_wrong],
            &[],
            1_760_000_000_000,
            Some(pw),
        )
        .unwrap();
    assert!(term1.is_none());
    assert!(eq1.is_empty());
    assert_eq!(
        app.unresolved_l2_send_intents().unwrap()[0]
            .mismatched_first_write_receipts
            .len(),
        1
    );

    let r0_real = sign_rcpt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        manifest.revision,
        te.slot,
        te.child_lock,
        teh,
        n2,
    );
    let r1_real = sign_rcpt(
        &keys[1],
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        manifest.revision,
        te.slot,
        te.child_lock,
        teh,
        n2,
    );
    let r2_real = sign_rcpt(
        &keys[2],
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        manifest.revision,
        te.slot,
        te.child_lock,
        teh,
        n2,
    );
    let (term2, eq2) = app
        .record_intent_server_receipts(
            &intent.local_instance_id,
            &n2,
            &[r0_real, r1_real, r2_real],
            &[],
            1_760_000_001_000,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        term2,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    assert_eq!(
        eq2.len(),
        1,
        "cross-wave mismatched FirstWrite must trigger EquivocationProof"
    );
    assert_eq!(
        eq2[0].receipt_a.lock_pub,
        keys[0].verifying_key().to_bytes()
    );
    let stored = app
        .with_wallet(|w| w.profile.l2_send_intents[&intent.local_instance_id].clone())
        .unwrap();
    assert!(
        stored
            .excluded_equivocating_pubs
            .contains(&keys[0].verifying_key().to_bytes())
    );
    assert!(stored.mismatched_first_write_receipts.is_empty());
}

/// `#9`: Unsigned `reconcile_voucher_hop_entry` and `record_intent_server_receipts` (`None` trust policy)
/// never write Pool-2 `l2_finalized_hops`; `record_intent_server_receipts_with_trust_policy` writes it only on `Confirmed`.
#[test]
fn w5_09_pool2_finality_requires_signed_full_chain_under_trust_policy() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w5-09";
    let rq = encode_quarter(2035, 1).unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_manifest, keys, aid, _) = setup_app_anchored(&mut app, pw, b"w5-09", 65, rq);
    let (_, v0_lid) = mint_voucher_on_app(&mut app, pw, aid, "100.00");
    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest {
            recipient_id: ACTORS.bob.identity.user_id.clone(),
            sources: vec![SourceTransfer {
                local_instance_id: v0_lid.clone(),
                amount_to_send: "40.00".into(),
            }],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: Some(true),
            wot_sync_json: None,
            contact_card_json: None,
        },
        &stds_map(),
        None,
        Some(pw),
        0,
    )
    .unwrap();
    let intent = app.unresolved_l2_send_intents().unwrap().remove(0);
    let init_tid = bs58::encode(intent.entries[0].child_lock).into_string();
    let nonce = [0x91; 32];
    let rcpts: Vec<LockReceipt> = intent
        .entries
        .iter()
        .flat_map(|e| {
            let eh = e.entry_hash().unwrap();
            keys.iter().map(move |sk| {
                sign_rcpt(
                    sk,
                    LockReceiptKind::FirstWrite,
                    &aid,
                    rq,
                    1,
                    e.slot,
                    e.child_lock,
                    eh,
                    nonce,
                )
            })
        })
        .collect();

    let (t1, e1) = app
        .record_intent_server_receipts(
            &intent.local_instance_id,
            &nonce,
            &rcpts,
            &[],
            1_760_000_000_000,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        t1,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    assert!(e1.is_empty());
    assert!(
        app.with_wallet(|w| !w.profile.l2_finalized_hops.contains_key(&init_tid))
            .unwrap()
    );

    let untrusted_tp = IntentCheckoutTrustPolicy {
        base_trusted_keys: vec![],
        independently_pinned_creator_keys: vec![],
        trusted_guarantor_ids: vec![],
    };
    let (t2, e2) = app
        .record_intent_server_receipts_with_trust_policy(
            &intent.local_instance_id,
            &nonce,
            &rcpts,
            &[],
            Some(untrusted_tp),
            1_760_000_000_010,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        t2,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    assert!(e2.is_empty());
    assert!(
        app.with_wallet(|w| !w.profile.l2_finalized_hops.contains_key(&init_tid))
            .unwrap()
    );

    let trusted_keys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let trusted_tp = IntentCheckoutTrustPolicy {
        base_trusted_keys: trusted_keys.clone(),
        independently_pinned_creator_keys: trusted_keys,
        trusted_guarantor_ids: vec![],
    };
    let (t3, e3) = app
        .record_intent_server_receipts_with_trust_policy(
            &intent.local_instance_id,
            &nonce,
            &rcpts,
            &[],
            Some(trusted_tp),
            1_760_000_000_020,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        t3,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    assert!(e3.is_empty());
    assert_eq!(
        app.with_wallet(|w| w.profile.l2_finalized_hops[&init_tid].len())
            .unwrap(),
        2
    );
}

/// `#10` + `#12`: Future-dated manifests are rejected both in `SigningRequestBundle::validate_and_normalize`
/// and `merge_l2_receipts_for_voucher`, which also rejects foreign-anchor manifests (`InvalidL2Proof`).
#[test]
fn w5_10_12_manifest_gatekeeper_rejects_future_and_foreign_manifests() {
    let cmig = SigningKey::from_bytes(&[107u8; 32]);
    let (_sk0, e0) = mk_server(71, NominatedBy::Creator);
    let rq = encode_quarter(2035, 1).unwrap();
    let fut_ms = u64::try_from((now_utc() + Duration::hours(3)).timestamp()).unwrap() * 1_000;
    let fut_m = AnchorManifest {
        revision: 1,
        threshold: 1,
        servers: vec![e0.clone()],
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        migration_chain: vec![],
        issued_at_ms: fut_ms,
        retain_until_quarter: rq,
    };
    let aid_fut = fut_m.rev1_anchor_id().unwrap();
    let mut bad_bundle = SigningRequestBundle {
        voucher: mk_init_voucher_and_hop0(aid_fut, &cmig).0,
        anchor_manifest: Some(fut_m),
        anchor_delegations_json: None,
    };
    let s_err = bad_bundle.validate_and_normalize().unwrap_err();
    assert!(
        matches!(s_err, Error::Validation(ValidationError::SecurityViolation(ref m)) if m.contains("too far in the future"))
    );

    let dir = TempDir::new().unwrap();
    let pw = "pw-w5-12";
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest_a, keys_a, aid_app, _) = setup_app_anchored(&mut app, pw, b"w5-12a", 72, rq);
    let (v, _) = mint_voucher_on_app(&mut app, pw, aid_app, "50.00");
    let init_tid = v.transactions[0].t_id.clone();
    let ds0 = derive_challenge_tag_bytes(&v.transactions[0]).unwrap();
    let slot0 = human_money_core::humoco_proto::derive_slot(&aid_app, &ds0);
    let child0: [u8; 32] = bs58::decode(&init_tid)
        .into_vec()
        .unwrap()
        .try_into()
        .unwrap();
    let r0 = sign_rcpt(
        &keys_a[0],
        LockReceiptKind::FirstWrite,
        &aid_app,
        rq,
        1,
        slot0,
        child0,
        [0x46; 32],
        [0x47; 32],
    );
    let r1 = sign_rcpt(
        &keys_a[1],
        LockReceiptKind::FirstWrite,
        &aid_app,
        rq,
        1,
        slot0,
        child0,
        [0x46; 32],
        [0x47; 32],
    );

    let mut fut_app_m = manifest_a.clone();
    fut_app_m.issued_at_ms =
        u64::try_from((now_utc() + Duration::hours(3)).timestamp()).unwrap() * 1_000;
    let err_fut = app
        .merge_l2_receipts_for_voucher(
            &init_tid,
            &aid_app,
            &fut_app_m,
            &[r0.clone(), r1.clone()],
            Some(pw),
        )
        .unwrap_err();
    assert!(matches!(
        err_fut,
        Error::Validation(ValidationError::InvalidL2Proof)
    ));

    let (foreign_m, _) = mk_manifest(9, &cmig, vec![e0], 1, rq);
    let err_foreign = app
        .merge_l2_receipts_for_voucher(
            &init_tid,
            &aid_app,
            &foreign_m,
            &[r0.clone(), r1.clone()],
            Some(pw),
        )
        .unwrap_err();
    assert!(matches!(
        err_foreign,
        Error::Validation(ValidationError::InvalidL2Proof)
    ));

    let ok_merged = app
        .merge_l2_receipts_for_voucher(&init_tid, &aid_app, &manifest_a, &[r0, r1], Some(pw))
        .unwrap();
    assert!(ok_merged);
}

/// `#11`: `reconcile_voucher_state(ConfirmedEmpty)` fails closed both under `clock_drift_detected`
/// and once `now_ms.max(manifest.issued_at_ms).max(last_tx_ms)` reaches `bucket_purge_after_secs`.
#[test]
fn w5_11_verify_confirmed_empty_slot_fails_closed_on_clock_drift_and_purge_cutoff() {
    let dir = TempDir::new().unwrap();
    let _guard = MockTimeGuard;
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some(base.to_rfc3339()));
    let pw = "pw-w5-11";
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let rq = encode_quarter(2028, 4).unwrap();
    let (manifest, _, aid, _) = setup_app_anchored(&mut app, pw, b"w5-11", 81, rq);
    let (_, v0_lid) = mint_voucher_on_app(&mut app, pw, aid, "100.00");

    // 1. Positive control at base time: passes ConfirmedEmpty.
    let ok = app
        .reconcile_voucher_state(
            &v0_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert_eq!(ok, VoucherReconciliationResult::UnspentSafe);

    // 2. Advance mock clock past 2028-Q4 purge cutoff (~2.67y < 5y so no clock drift, soak +25h so seal advances) -> fails closed at retention cutoff.
    let past_purge = chrono::DateTime::parse_from_rfc3339("2029-02-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some(past_purge.to_rfc3339()));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    set_mock_time(Some((past_purge + Duration::hours(25)).to_rfc3339()));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let err_purge = app
        .reconcile_voucher_state(
            &v0_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(err_purge, VoucherReconciliationResult::Inconclusive { ref reason } if reason.contains("retention deadline"))
    );

    // 3. Live +6y clock drift -> fails closed immediately on clock drift guard.
    set_mock_time(Some((past_purge + Duration::days(365 * 6)).to_rfc3339()));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let err_drift = app
        .reconcile_voucher_state(
            &v0_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(err_drift, VoucherReconciliationResult::Inconclusive { ref reason } if reason.contains("clock drift"))
    );
}
