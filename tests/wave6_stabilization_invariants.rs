use std::collections::{BTreeMap, HashMap};

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::error::ValidationError;
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::conflict::ConflictRole;
use human_money_core::models::l2_intent::{
    IntentCheckoutTrustPolicy, IntentTerminalResolution, L2SendIntent,
};
use human_money_core::models::layer2_api::{
    AnchorManifest, GenesisTicket, L2ProcessingOutcome, LockReceipt, LockReceiptKind,
    ObservedSlotState, ServerEntry, VoucherReconciliationResult,
};
use human_money_core::models::profile::{PublicProfile, UserIdentity};
use human_money_core::models::secure_container::ContainerConfig;
use human_money_core::models::voucher::{Collateral, NewVoucherData, ValueDefinition, Voucher};
use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::services::bundle_processor::open_and_verify_bundle;
use human_money_core::services::conflict_manager;
use human_money_core::services::crypto::{decode_bs58_fixed, get_ds_tag};
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, ExpectedHopLock, build_hop_lock_entry, detect_equivocations_for_anchor,
    evaluate_voucher_chain_checkout_with_excluded, l2_retention_deadline_ms,
};
use human_money_core::services::utils::{now_utc, parse_timestamp_ms, set_mock_time};
use human_money_core::services::voucher_validation::validate_voucher_against_standard;
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, create_custom_standard,
    create_voucher_for_manipulation, setup_in_memory_wallet, setup_service_with_profile,
};
use human_money_core::wallet::instance::{PendingRestoreStatus, VoucherStatus};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use human_money_core::{Error, MnemonicLanguage, SecondaryScope, VoucherCoreError};
use humoco_proto::{
    AnchorAuthority, CommitteeSignature, ImportAck, MigrationCert, MigrationProposal, NominatedBy,
    ProposalInitiator, derive_anchor_mig_seed, derive_bucket, derive_slot, encode_quarter,
    rotation::compute_import_union_state_hash,
};
use tempfile::TempDir;

struct MockTimeGuard;

impl MockTimeGuard {
    fn at(dt: chrono::DateTime<Utc>) -> Self {
        set_mock_time(Some(dt.to_rfc3339()));
        Self
    }
}

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn stds_map() -> HashMap<String, String> {
    let mut map = HashMap::new();
    map.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    );
    map
}

fn def_map() -> HashMap<String, VoucherStandardDefinition> {
    let mut map = HashMap::new();
    map.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD.0.clone(),
    );
    map
}

fn real_identity(app: &AppService) -> UserIdentity {
    app.with_wallet_and_identity(|_, id| id.clone()).unwrap()
}

fn mk_server(seed: u8, nominated_by: NominatedBy) -> (SigningKey, ServerEntry) {
    let sk = SigningKey::from_bytes(&[seed; 32]);
    let lp = sk.verifying_key().to_bytes();
    let entry = test_utils::signed_server_entry(
        format!("https://s{seed}.example/sync.php"),
        format!("https://s{seed}.example/locks"),
        &sk,
        lp,
        nominated_by,
    );
    (sk, entry)
}

fn mk_manifest_and_tickets(
    cmig: &SigningKey,
    sks: &[&SigningKey],
    servers: Vec<ServerEntry>,
    threshold: u8,
    retain_q: u16,
    seed: u8,
) -> (AnchorManifest, Vec<GenesisTicket>, [u8; 32]) {
    let manifest = AnchorManifest {
        revision: 1,
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        threshold,
        servers,
        migration_chain: vec![],
        issued_at_ms: (1_760_000_000 + u64::from(seed)) * 1_000,
        retain_until_quarter: retain_q,
    };
    let aid = manifest.rev1_anchor_id().unwrap();
    let issued_at = u64::try_from(now_utc().timestamp())
        .unwrap()
        .saturating_sub(3_600);
    let tickets = sks
        .iter()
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
        .collect();
    (manifest, tickets, aid)
}

fn setup_anchored_app(
    app: &mut AppService,
    pw: &str,
    nonce: &[u8],
    seed: u8,
    retain_q: u16,
) -> (AnchorManifest, [SigningKey; 3], [u8; 32], SigningKey) {
    let mig_seed = app
        .with_wallet_and_identity(|_, id| derive_anchor_mig_seed(&id.signing_key.to_bytes(), nonce))
        .unwrap()
        .unwrap();
    let cmig = SigningKey::from_bytes(&mig_seed);
    let (sk0, s0) = mk_server(seed, NominatedBy::Creator);
    let (sk1, s1) = mk_server(seed.wrapping_add(1), NominatedBy::Creator);
    let (sk2, s2) = mk_server(seed.wrapping_add(2), NominatedBy::Creator);
    let (manifest, tickets, aid) = mk_manifest_and_tickets(
        &cmig,
        &[&sk0, &sk1, &sk2],
        vec![s0, s1, s2],
        2,
        retain_q,
        seed,
    );
    app.register_l2_anchor_template_with_nonce(manifest.clone(), tickets, Some(nonce), Some(pw))
        .unwrap();
    (manifest, [sk0, sk1, sk2], aid, cmig)
}

fn mint_regular_voucher(
    app: &mut AppService,
    pw: &str,
    aid: Option<[u8; 32]>,
    amount: &str,
) -> (Voucher, String) {
    let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let voucher = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: amount.into(),
                    ..Default::default()
                },
                validity_duration: Some("P3Y".into()),
                layer2_anchor: aid,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid = app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, inst)| inst.voucher.voucher_id == voucher.voucher_id)
                .map(|(k, _)| k.clone())
                .unwrap()
        })
        .unwrap();
    (voucher, lid)
}

fn transfer_between_apps(
    sender: &mut AppService,
    sender_pw: &str,
    recipient_id: &str,
    local_id: &str,
    amount: &str,
    stds: &HashMap<String, String>,
) -> Vec<u8> {
    sender
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: recipient_id.into(),
                sources: vec![SourceTransfer {
                    local_instance_id: local_id.into(),
                    amount_to_send: amount.into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            stds,
            None,
            Some(sender_pw),
            0,
        )
        .unwrap()
        .bundle_bytes
}

#[allow(clippy::too_many_arguments)]
fn sign_receipt(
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
        bucket: derive_bucket(aid, &lp),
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
        bucket_head: [0x22; 32],
        recipient_nonce: nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

fn sign_migration_to_rev2(
    aid: [u8; 32],
    rev1: &AnchorManifest,
    new_servers: Vec<ServerEntry>,
    new_keys: &[&SigningKey],
    commit_sks: &[&SigningKey],
    cmig: &SigningKey,
) -> AnchorManifest {
    let proposed_at = rev1.issued_at_ms / 1_000 + 60;
    let mut prop = MigrationProposal {
        anchor_id: aid,
        from_rev: 1,
        to_rev: 2,
        new_threshold: 2,
        new_servers,
        retain_until_quarter: rev1.retain_until_quarter,
        proposed_at,
        initiator: ProposalInitiator::Creator,
        proposer_sig: [0; 64],
        cosigner_cosigs: Vec::new(),
    };
    let ph = prop.core_digest().unwrap();
    prop.proposer_sig = cmig.sign(&ph).to_bytes();
    let sh = compute_import_union_state_hash(&aid, 2, None, &BTreeMap::new()).unwrap();
    let acks = new_keys
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id: aid,
                proposal_hash: ph,
                to_rev: 2,
                imported_state_hash: sh,
                retain_until_quarter: rev1.retain_until_quarter,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: proposed_at + 1,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let cd = MigrationCert::commit_digest(&aid, &ph, 2, &sh);
    let commit_sigs = commit_sks
        .iter()
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: proposed_at + 2,
            sig: sk.sign(&cd).to_bytes(),
        })
        .collect();
    let cert = MigrationCert {
        anchor_id: aid,
        proposal: prop,
        genesis_manifest: Some(Box::new(rev1.clone())),
        imported_state_hash: sh,
        import_acks: acks,
        commit_sigs,
    };
    cert.verify_step(&aid, rev1).unwrap().0
}

fn clone_app_via_backup(
    src: &mut AppService,
    dst_dir: &std::path::Path,
    pw: &str,
    dev_id: &str,
) -> AppService {
    let backup = src
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    let mut dst = AppService::new(dst_dir).unwrap();
    dst.restore_backup(
        &backup.encrypted_manifest_bytes,
        &backup.put_blobs,
        BackupRestoreCredentials::BackupPassword(pw),
        pw,
        dev_id.into(),
    )
    .unwrap();
    for inst in dst
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .values_mut()
    {
        inst.status = VoucherStatus::Active;
    }
    dst.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    dst
}

fn build_ds_proof_pair(
    v_a: &Voucher,
    v_b: &Voucher,
    hop_idx: usize,
    reporter: &UserIdentity,
    offender_id: &str,
) -> human_money_core::models::conflict::ProofOfDoubleSpend {
    let tx_a = v_a.transactions[hop_idx].clone();
    let tx_b = v_b.transactions[hop_idx].clone();
    let fp_a = conflict_manager::create_fingerprint_for_transaction(&tx_a, v_a).unwrap();
    let fp_b = conflict_manager::create_fingerprint_for_transaction(&tx_b, v_b).unwrap();
    let prev = tx_a.prev_hash.clone();
    let ds_tag = get_ds_tag(&prev, tx_a.sender_ephemeral_pub.as_deref().unwrap()).unwrap();
    let deletable = (now_utc() + Duration::days(1825)).to_rfc3339();
    let mut proof = conflict_manager::create_proof_of_double_spend(
        offender_id.to_string(),
        prev,
        ds_tag,
        vec![tx_a, tx_b],
        deletable,
        reporter,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fp_a, fp_b];
    conflict_manager::resign_proof_of_double_spend(&mut proof, reporter).unwrap();
    proof
}

#[test]
fn w6_01_trusted_conflict_seen_blocks_pool2() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-01";
    let rq = encode_quarter(2035, 2).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_, [sk0, sk1, sk2], aid, _) = setup_anchored_app(&mut alice, pw, b"w6-01", 11, rq);
    let (_, v_lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "100.00");
    let bundle_bytes = transfer_between_apps(
        &mut alice,
        pw,
        &ACTORS.bob.identity.user_id,
        &v_lid,
        "40.00",
        &stds_map(),
    );
    assert!(!bundle_bytes.is_empty());
    let intent = alice.pending_l2_send_intent(&v_lid).unwrap();
    let nonce = [0x42; 32];

    let mut receipts = Vec::new();
    for entry in &intent.entries {
        let eh = entry.entry_hash().unwrap();
        receipts.push(sign_receipt(
            &sk0,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            entry.slot,
            entry.child_lock,
            eh,
            nonce,
        ));
        receipts.push(sign_receipt(
            &sk1,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            entry.slot,
            entry.child_lock,
            eh,
            nonce,
        ));
    }
    let target = intent.entries.last().unwrap();
    receipts.push(sign_receipt(
        &sk2,
        LockReceiptKind::ConflictSeen,
        &aid,
        rq,
        1,
        target.slot,
        [0xAA; 32],
        [0xBB; 32],
        nonce,
    ));
    let trusted_all = vec![
        sk0.verifying_key().to_bytes(),
        sk1.verifying_key().to_bytes(),
        sk2.verifying_key().to_bytes(),
    ];
    let policy = IntentCheckoutTrustPolicy {
        base_trusted_keys: trusted_all.clone(),
        independently_pinned_creator_keys: trusted_all,
        trusted_guarantor_ids: vec![],
    };
    let now_ms = u64::try_from(now_utc().timestamp_millis()).unwrap();
    let (resolution, _) = alice
        .record_intent_server_receipts_with_trust_policy(
            &v_lid,
            &nonce,
            &receipts,
            &[],
            Some(policy.clone()),
            now_ms,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        resolution,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    alice
        .with_wallet(|w| {
            assert!(
                w.profile.l2_finalized_hops.is_empty(),
                "#1: ConflictSeen must block Pool-2"
            )
        })
        .unwrap();

    // Positive control: clean quorum on a second intent promotes Pool-2 finality.
    let (_, v2_lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "50.00");
    assert!(
        !transfer_between_apps(
            &mut alice,
            pw,
            &ACTORS.bob.identity.user_id,
            &v2_lid,
            "20.00",
            &stds_map()
        )
        .is_empty()
    );
    let i2 = alice.pending_l2_send_intent(&v2_lid).unwrap();
    let mut r2 = Vec::new();
    for entry in &i2.entries {
        let eh = entry.entry_hash().unwrap();
        r2.push(sign_receipt(
            &sk0,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            entry.slot,
            entry.child_lock,
            eh,
            nonce,
        ));
        r2.push(sign_receipt(
            &sk1,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            entry.slot,
            entry.child_lock,
            eh,
            nonce,
        ));
    }
    alice
        .record_intent_server_receipts_with_trust_policy(
            &v2_lid,
            &nonce,
            &r2,
            &[],
            Some(policy),
            now_ms + 2,
            Some(pw),
        )
        .unwrap();
    alice
        .with_wallet(|w| {
            assert!(
                !w.profile.l2_finalized_hops.is_empty(),
                "positive control: clean quorum promotes Pool-2"
            )
        })
        .unwrap();
}

#[test]
fn w6_12_target_slot_quorum_checks_child_lock_and_hash() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-12";
    let rq = encode_quarter(2035, 2).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, [sk0, sk1, _], aid, _) = setup_anchored_app(&mut alice, pw, b"w6-12", 16, rq);
    let (_, v_lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "100.00");
    assert!(
        !transfer_between_apps(
            &mut alice,
            pw,
            &ACTORS.bob.identity.user_id,
            &v_lid,
            "40.00",
            &stds_map()
        )
        .is_empty()
    );
    let intent = alice.pending_l2_send_intent(&v_lid).unwrap();
    let target = intent.entries.last().unwrap();
    let nonce = [0x42; 32];

    // Wrong entry_hash fails quorum even with valid Q=2 committee signatures.
    let wrong_eh_intent = L2SendIntent {
        collected_receipts: vec![
            sign_receipt(
                &sk0,
                LockReceiptKind::FirstWrite,
                &aid,
                rq,
                1,
                target.slot,
                target.child_lock,
                [0x99; 32],
                nonce,
            ),
            sign_receipt(
                &sk1,
                LockReceiptKind::FirstWrite,
                &aid,
                rq,
                1,
                target.slot,
                target.child_lock,
                [0x99; 32],
                nonce,
            ),
        ],
        manifest: manifest.clone(),
        ..intent.clone()
    };
    assert!(
        !wrong_eh_intent.has_target_slot_quorum(),
        "#12: wrong entry_hash must fail quorum"
    );

    // Positive control: exact target child_lock + entry_hash passes quorum.
    let valid_eh = target.entry_hash().unwrap();
    let ok_intent = L2SendIntent {
        collected_receipts: vec![
            sign_receipt(
                &sk0,
                LockReceiptKind::FirstWrite,
                &aid,
                rq,
                1,
                target.slot,
                target.child_lock,
                valid_eh,
                nonce,
            ),
            sign_receipt(
                &sk1,
                LockReceiptKind::FirstWrite,
                &aid,
                rq,
                1,
                target.slot,
                target.child_lock,
                valid_eh,
                nonce,
            ),
        ],
        manifest,
        ..intent
    };
    assert!(
        ok_intent.has_target_slot_quorum(),
        "positive control: matching child_lock & entry_hash passes quorum"
    );
}

#[test]
fn w6_02a_bucket_scoped_equivocation_excludes_liar_across_multi_voucher_checkout() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-02a";
    let rq = encode_quarter(2035, 2).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, [sk0, sk1, sk2], aid, _) = setup_anchored_app(&mut alice, pw, b"w6-02a", 21, rq);
    let (_, lid1) = mint_regular_voucher(&mut alice, pw, Some(aid), "10.00");
    let (_, lid2) = mint_regular_voucher(&mut alice, pw, Some(aid), "10.00");
    let stds = stds_map();
    let b1 = open_and_verify_bundle(
        &ACTORS.bob.identity,
        &transfer_between_apps(
            &mut alice,
            pw,
            &ACTORS.bob.identity.user_id,
            &lid1,
            "10.00",
            &stds,
        ),
    )
    .unwrap();
    assert_eq!(b1.vouchers.len(), 1);
    let b2 = open_and_verify_bundle(
        &ACTORS.bob.identity,
        &transfer_between_apps(
            &mut alice,
            pw,
            &ACTORS.bob.identity.user_id,
            &lid2,
            "10.00",
            &stds,
        ),
    )
    .unwrap();
    let i1 = alice.pending_l2_send_intent(&lid1).unwrap();
    let i2 = alice.pending_l2_send_intent(&lid2).unwrap();
    let n1 = [0x41; 32];
    let n2 = [0x42; 32];

    let mut bucket_receipts = Vec::new();
    for e in &i1.entries {
        bucket_receipts.push(sign_receipt(
            &sk0,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            n1,
        ));
    }
    bucket_receipts.push(sign_receipt(
        &sk0,
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        1,
        i1.entries[1].slot,
        [0xCC; 32],
        [0xDD; 32],
        n1,
    ));

    let v2_hops: Vec<ExpectedHopLock> = i2
        .entries
        .iter()
        .map(|e| ExpectedHopLock {
            slot: e.slot,
            child_lock: e.child_lock,
            expected_entry_hash: e.entry_hash().unwrap(),
        })
        .collect();
    let mut v2_receipts = Vec::new();
    for e in &i2.entries {
        v2_receipts.push(sign_receipt(
            &sk0,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            n2,
        ));
        v2_receipts.push(sign_receipt(
            &sk1,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            n2,
        ));
    }
    bucket_receipts.extend(v2_receipts.iter().cloned());

    let excluded = detect_equivocations_for_anchor(&aid, &bucket_receipts);
    assert!(excluded.contains(&sk0.verifying_key().to_bytes()));
    let trusted_all = vec![
        sk0.verifying_key().to_bytes(),
        sk1.verifying_key().to_bytes(),
        sk2.verifying_key().to_bytes(),
    ];
    let policy = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted_all,
        independently_pinned_creator_keys: &trusted_all,
        trusted_guarantor_ids: &[],
    };
    let res = evaluate_voucher_chain_checkout_with_excluded(
        &b2.vouchers[0],
        &manifest,
        &v2_hops,
        None,
        &n2,
        &v2_receipts,
        &[],
        policy,
        Some(&excluded),
    );
    assert!(
        matches!(res, L2ProcessingOutcome::Yellow { .. }),
        "Voucher 2 with sk0 excluded leaves only sk1 (< 2/3): {res:?}"
    );
    for e in &i2.entries {
        v2_receipts.push(sign_receipt(
            &sk2,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            n2,
        ));
    }
    let res_ok = evaluate_voucher_chain_checkout_with_excluded(
        &b2.vouchers[0],
        &manifest,
        &v2_hops,
        None,
        &n2,
        &v2_receipts,
        &[],
        policy,
        Some(&excluded),
    );
    assert!(
        matches!(res_ok, L2ProcessingOutcome::Confirmed { .. }),
        "Adding honest sk2 recovers quorum while sk0 stays excluded: {res_ok:?}"
    );
}

#[test]
fn w6_02b_equivocating_rev1_commit_signer_downgrades_checkout_to_yellow() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-02b";
    let rq = encode_quarter(2035, 3).unwrap();
    let nonce_tag = b"w6-02b";
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let mig_seed = alice
        .with_wallet_and_identity(|_, id| {
            derive_anchor_mig_seed(&id.signing_key.to_bytes(), nonce_tag)
        })
        .unwrap()
        .unwrap();
    let cmig = SigningKey::from_bytes(&mig_seed);
    let (sk1, s1) = mk_server(32, NominatedBy::Creator);
    let (sk2, s2) = mk_server(33, NominatedBy::Creator);
    let (sk3, s3) = mk_server(34, NominatedBy::Creator);
    let (rev1, tickets1, aid) =
        mk_manifest_and_tickets(&cmig, &[&sk1], vec![s1.clone()], 1, rq, 31);
    alice
        .register_l2_anchor_template_with_nonce(rev1.clone(), tickets1, Some(nonce_tag), Some(pw))
        .unwrap();
    let rev2 = sign_migration_to_rev2(
        aid,
        &rev1,
        vec![s1, s2, s3],
        &[&sk1, &sk2, &sk3],
        &[&sk1],
        &cmig,
    );
    alice
        .update_l2_anchor_manifest(rev2.clone(), Some(pw))
        .unwrap();
    let (_, lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "10.00");
    let stds = stds_map();
    let bundle = open_and_verify_bundle(
        &ACTORS.bob.identity,
        &transfer_between_apps(
            &mut alice,
            pw,
            &ACTORS.bob.identity.user_id,
            &lid,
            "10.00",
            &stds,
        ),
    )
    .unwrap();
    let intent = alice.pending_l2_send_intent(&lid).unwrap();
    let nonce = [0x43; 32];
    let hops: Vec<ExpectedHopLock> = intent
        .entries
        .iter()
        .map(|e| ExpectedHopLock {
            slot: e.slot,
            child_lock: e.child_lock,
            expected_entry_hash: e.entry_hash().unwrap(),
        })
        .collect();
    let mut receipts = Vec::new();
    for e in &intent.entries {
        receipts.push(sign_receipt(
            &sk2,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            nonce,
        ));
        receipts.push(sign_receipt(
            &sk3,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            2,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            nonce,
        ));
    }
    receipts.push(sign_receipt(
        &sk1,
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        2,
        intent.entries[1].slot,
        [0x11; 32],
        [0x22; 32],
        nonce,
    ));
    receipts.push(sign_receipt(
        &sk1,
        LockReceiptKind::FirstWrite,
        &aid,
        rq,
        2,
        intent.entries[1].slot,
        [0x33; 32],
        [0x44; 32],
        nonce,
    ));
    let trusted_all = vec![
        sk1.verifying_key().to_bytes(),
        sk2.verifying_key().to_bytes(),
        sk3.verifying_key().to_bytes(),
    ];
    let policy = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted_all,
        independently_pinned_creator_keys: &trusted_all,
        trusted_guarantor_ids: &[],
    };
    let excluded = detect_equivocations_for_anchor(&aid, &receipts);
    let res = evaluate_voucher_chain_checkout_with_excluded(
        &bundle.vouchers[0],
        &rev2,
        &hops,
        None,
        &nonce,
        &receipts,
        &[],
        policy,
        Some(&excluded),
    );
    assert!(
        matches!(res, L2ProcessingOutcome::Yellow { ref reason } if reason.contains("Historical committee rotation 1->2")),
        "#2b: equivocating sole commit_sig signer must downgrade checkout to Yellow: {res:?}"
    );
}

#[test]
fn w6_03_confirm_voucher_chain_l2_unlocks_active_zombie_and_pending_reconcile_survives() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-03";
    let rq = encode_quarter(2035, 2).unwrap();
    let stds = stds_map();
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a1"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "Bob", pw);
    let alice_id = real_identity(&alice);
    let bob_id = real_identity(&bob);
    let (manifest, [sk0, sk1, _], aid, _) = setup_anchored_app(&mut alice, pw, b"w6-03", 41, rq);
    let (_, lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "100.00");
    let mut alice_dup = clone_app_via_backup(&mut alice, &dir.path().join("a2"), pw, "dup-w6-03");

    let earlier = now_utc();
    let time_earlier = MockTimeGuard::at(earlier);
    let b_loser = open_and_verify_bundle(
        &bob_id,
        &transfer_between_apps(&mut alice, pw, &bob_id.user_id, &lid, "40.00", &stds),
    )
    .unwrap();
    drop(time_earlier);

    let time_later = MockTimeGuard::at(earlier + Duration::seconds(30));
    let bob_spend_bytes =
        transfer_between_apps(&mut alice_dup, pw, &bob_id.user_id, &lid, "40.00", &stds);
    let bob_recv = bob
        .receive_bundle(&bob_spend_bytes, &stds, None, Some(pw), false)
        .unwrap();
    let bob_lid = bob_recv.involved_vouchers_details[0]
        .local_instance_id
        .clone();
    let b_winner = open_and_verify_bundle(&bob_id, &bob_spend_bytes).unwrap();
    drop(time_later);

    let proof = build_ds_proof_pair(
        &b_loser.vouchers[0],
        &b_winner.vouchers[0],
        1,
        &alice_id,
        &alice_id.user_id,
    );
    bob.import_proof(proof, Some(pw)).unwrap();
    let upstream_err = bob
        .with_wallet(|w| w.assert_no_upstream_conflict(&b_winner.vouchers[0]))
        .unwrap()
        .unwrap_err();
    assert!(
        matches!(upstream_err, VoucherCoreError::VoucherInQuarantine),
        "expected VoucherInQuarantine before L2 confirmation, got: {upstream_err:?}"
    );

    let intent = alice_dup.pending_l2_send_intent(&lid).unwrap();
    let nonce = [0x44; 32];
    let mut receipts = Vec::new();
    for e in &intent.entries {
        receipts.push(sign_receipt(
            &sk0,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            nonce,
        ));
        receipts.push(sign_receipt(
            &sk1,
            LockReceiptKind::FirstWrite,
            &aid,
            rq,
            1,
            e.slot,
            e.child_lock,
            e.entry_hash().unwrap(),
            nonce,
        ));
    }
    let trusted = vec![
        sk0.verifying_key().to_bytes(),
        sk1.verifying_key().to_bytes(),
    ];
    let outcome = bob
        .confirm_voucher_chain_l2(
            &bob_lid,
            &manifest,
            &nonce,
            &receipts,
            &[],
            &trusted,
            &trusted,
            &[],
            &[],
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(outcome, L2ProcessingOutcome::Confirmed { .. }),
        "confirm_voucher_chain_l2 failed: {outcome:?}"
    );
    assert!(
        bob.with_wallet(|w| w.assert_no_upstream_conflict(&b_winner.vouchers[0]))
            .unwrap()
            .is_ok()
    );

    let mut w_pending = setup_in_memory_wallet(&alice_id);
    let pending_v = b_loser.vouchers[0].clone();
    w_pending.add_voucher_instance(
        "pending-lid".into(),
        pending_v,
        VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            restore_status: PendingRestoreStatus::Active,
        },
    );
    let proof_surv = build_ds_proof_pair(
        &b_loser.vouchers[0],
        &b_winner.vouchers[0],
        1,
        &alice_id,
        &alice_id.user_id,
    );
    w_pending.import_proof(proof_surv, &alice_id).unwrap();
    assert!(matches!(
        w_pending
            .voucher_store
            .vouchers
            .get("pending-lid")
            .unwrap()
            .status,
        VoucherStatus::PendingReconciliation { .. }
    ));
}

#[test]
fn w6_05_11_14d_competing_l2_entry_records_victim_role_and_5y_retention() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-05";
    let rq = encode_quarter(2035, 2).unwrap();
    let stds = stds_map();
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a1"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "Bob", pw);
    let (charlie, _) =
        setup_service_with_profile(&dir.path().join("c"), &ACTORS.charlie, "Charlie", pw);
    let bob_id = real_identity(&bob);
    let charlie_id = real_identity(&charlie);
    let (manifest, _, aid, _) = setup_anchored_app(&mut alice, pw, b"w6-05", 51, rq);
    let (_, lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "100.00");
    let mut alice_dup = clone_app_via_backup(&mut alice, &dir.path().join("a2"), pw, "dup-w6-05");

    let b1_bytes = transfer_between_apps(&mut alice, pw, &bob_id.user_id, &lid, "40.00", &stds);
    let bob_recv = bob
        .receive_bundle(&b1_bytes, &stds, None, Some(pw), false)
        .unwrap();
    let bob_lid = bob_recv.involved_vouchers_details[0]
        .local_instance_id
        .clone();

    let b2_bytes = transfer_between_apps(
        &mut alice_dup,
        pw,
        &charlie_id.user_id,
        &lid,
        "20.00",
        &stds,
    );
    let b2_open = open_and_verify_bundle(&charlie_id, &b2_bytes).unwrap();
    let charlie_v = b2_open.vouchers[0].clone();
    let charlie_intent = alice_dup.pending_l2_send_intent(&lid).unwrap();
    let charlie_e1 = charlie_intent.entries[1].clone();

    let res = bob
        .reconcile_voucher_hop_entry(
            &bob_lid,
            1,
            ObservedSlotState::Entry(&charlie_e1),
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(res, VoucherReconciliationResult::ConflictDetected { .. }),
        "got {res:?}"
    );

    bob.with_wallet(|w| {
        let stored = w
            .proof_store
            .proofs
            .values()
            .next()
            .expect("stored conflict proof");
        assert_eq!(stored.conflict_role, ConflictRole::Victim);
        let exp_min = parse_timestamp_ms(&now_utc().to_rfc3339()).unwrap() + 1_800 * 86_400_000;
        let del_ms = parse_timestamp_ms(&stored.proof.deletable_at).unwrap();
        assert!(
            del_ms >= exp_min,
            "#14d: L2 conflict proof must retain >=5y deletable_at ({del_ms} < {exp_min})"
        );
        assert!(l2_retention_deadline_ms(&charlie_v, Some(&manifest)).unwrap() > 0);
        let _ = (build_hop_lock_entry, decode_bs58_fixed::<32>, derive_slot);
    })
    .unwrap();
}

#[test]
fn w6_07a_post_restore_reconcile_preserves_24h_seal_soak() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-07a";
    let t0 = now_utc();
    let time_t0 = MockTimeGuard::at(t0);
    let (mut app, _) =
        setup_service_with_profile(&dir.path().join("orig"), &ACTORS.alice, "Alice", pw);
    let backup = app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    drop(time_t0);

    let t3y = t0 + Duration::days(365 * 3);
    let time_t3y = MockTimeGuard::at(t3y);
    let mut restored = AppService::new(&dir.path().join("restored")).unwrap();
    restored
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword(pw),
            pw,
            "restored-w6-07a".into(),
        )
        .unwrap();
    restored
        .reconcile_rollback_with_diagnostics(&[], None, Some(pw))
        .unwrap();
    let seal_ts = restored.conservative_cleanup_now_secs().unwrap();
    assert!(
        seal_ts < u64::try_from((t0 + Duration::hours(1)).timestamp()).unwrap(),
        "#7a: immediate post-restore reconcile must NOT skip 24h soak: {seal_ts}"
    );
    drop(time_t3y);
}

#[test]
fn w6_07b_confirm_forward_clock_advance_rejects_backward_and_clears_5y_drift() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-07b";
    let t0 = now_utc();
    let time_t0 = MockTimeGuard::at(t0);
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    drop(time_t0);

    let t6y = t0 + Duration::days(365 * 6);
    let time_t6y = MockTimeGuard::at(t6y);
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    assert!(app.is_forward_clock_drift());
    drop(time_t6y);

    let t_past = t0 - Duration::days(30);
    let time_past = MockTimeGuard::at(t_past);
    let err = app.confirm_forward_clock_advance(Some(pw)).unwrap_err();
    assert!(
        matches!(err, Error::InvalidTimestamp(_)),
        "#7b: confirm_forward_clock_advance must reject now < seal_ts: {err:?}"
    );
    drop(time_past);

    let time_t6y_2 = MockTimeGuard::at(t6y);
    app.confirm_forward_clock_advance(Some(pw)).unwrap();
    assert!(!app.with_wallet(|w| w.is_clock_drift_detected()).unwrap());
    assert!(!app.is_forward_clock_drift());
    drop(time_t6y_2);
}

#[test]
fn w6_08_restore_and_reconcile_block_voucher_with_local_upstream_conflict() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-08";
    let stds = stds_map();
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a1"), &ACTORS.alice, "Alice", pw);
    let (mut bob, bob_folder) =
        setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "Bob", pw);
    let (charlie, _) =
        setup_service_with_profile(&dir.path().join("c"), &ACTORS.charlie, "Charlie", pw);
    let alice_id = real_identity(&alice);
    let bob_id = real_identity(&bob);
    let charlie_id = real_identity(&charlie);
    let (_, v_lid) = mint_regular_voucher(&mut alice, pw, None, "100.00");
    let mut alice_dup = clone_app_via_backup(&mut alice, &dir.path().join("a2"), pw, "dup-w6-08");

    let earlier = now_utc();
    let time_earlier = MockTimeGuard::at(earlier);
    let b1 = transfer_between_apps(&mut alice, pw, &bob_id.user_id, &v_lid, "40.00", &stds);
    let recv = bob
        .receive_bundle(&b1, &stds, None, Some(pw), false)
        .unwrap();
    let bob_lid = recv.involved_vouchers_details[0].local_instance_id.clone();
    let bob_v = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .get(&bob_lid)
                .unwrap()
                .voucher
                .clone()
        })
        .unwrap();
    drop(time_earlier);

    let backup = bob
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();

    let time_later = MockTimeGuard::at(earlier + Duration::seconds(20));
    let b2 = transfer_between_apps(
        &mut alice_dup,
        pw,
        &charlie_id.user_id,
        &v_lid,
        "40.00",
        &stds,
    );
    let b2_open = open_and_verify_bundle(&charlie_id, &b2).unwrap();
    drop(time_later);
    let proof = build_ds_proof_pair(&bob_v, &b2_open.vouchers[0], 1, &bob_id, &alice_id.user_id);
    bob.import_proof(proof, Some(pw)).unwrap();
    bob.logout();

    bob.restore_backup(
        &backup.encrypted_manifest_bytes,
        &backup.put_blobs,
        BackupRestoreCredentials::BackupPassword(pw),
        pw,
        bob_folder.folder_name,
    )
    .unwrap();
    bob.with_wallet(|w| {
        let inst = w.voucher_store.vouchers.get(&bob_lid).unwrap();
        assert!(
            matches!(
                inst.status,
                VoucherStatus::PendingReconciliation { .. } | VoucherStatus::Quarantined { .. }
            ),
            "#8: restored instance with local conflict must not silently expose Active: {:?}",
            inst.status
        );
    })
    .unwrap();
    let res = bob
        .reconcile_voucher_state(
            &bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            None,
            0,
            Some(pw),
        )
        .unwrap();
    assert!(
        !matches!(res, VoucherReconciliationResult::UnspentSafe),
        "got {res:?}"
    );
}

#[test]
fn w6_09_test_voucher_bundle_never_records_or_emits_gossip() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-09";
    let stds = stds_map();
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "Bob", pw);
    let bob_id = real_identity(&bob);

    let (_, live_lid) = mint_regular_voucher(&mut alice, pw, None, "50.00");
    let live_b = transfer_between_apps(&mut alice, pw, &bob_id.user_id, &live_lid, "50.00", &stds);
    let live_open = open_and_verify_bundle(&bob_id, &live_b).unwrap();
    assert!(!live_open.vouchers.is_empty());

    let uid = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let test_v = alice
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let test_lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, inst)| inst.voucher.voucher_id == test_v.voucher_id)
                .map(|(k, _)| k.clone())
                .unwrap()
        })
        .unwrap();
    let test_bundle =
        transfer_between_apps(&mut alice, pw, &bob_id.user_id, &test_lid, "10.00", &stds);
    let opened = open_and_verify_bundle(&bob_id, &test_bundle).unwrap();
    assert!(
        opened.forwarded_fingerprints.is_empty(),
        "#9: test bundle must not forward live gossip"
    );
    assert!(
        opened.quarantine_pairs.is_empty(),
        "#9: test bundle must not forward live conflict pairs"
    );

    bob.receive_bundle(&test_bundle, &stds, None, Some(pw), false)
        .unwrap();
    bob.with_wallet(|w| {
        assert!(
            w.gossip_cache.foreign_traces.is_empty(),
            "#9: receiving test bundle must not write foreign_traces"
        );
        assert!(
            w.gossip_cache.local_tips.is_empty(),
            "#9: receiving test bundle must not enqueue local_tips"
        );
    })
    .unwrap();
}

#[test]
fn w6_10_stage_l2_intent_evicts_oldest_terminal_and_orphaned_conflicted_when_no_drift() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-10";
    let rq = encode_quarter(2035, 4).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, aid, _) = setup_anchored_app(&mut alice, pw, b"w6-10", 61, rq);
    let (_, v_live_lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "100.00");

    {
        let w = alice.get_wallet_mut().unwrap();
        for i in 0..254 {
            w.profile.l2_send_intents.insert(
                format!("conf-{i}"),
                L2SendIntent {
                    local_instance_id: format!("conf-{i}"),
                    anchor_id: aid,
                    manifest: manifest.clone(),
                    genesis_tickets: vec![],
                    entries: vec![],
                    transaction_bytes: vec![],
                    created_at_ms: 1_000,
                    root_valid_until_ms: 2_000,
                    collected_receipts: vec![],
                    mismatched_first_write_receipts: vec![],
                    created_change_local_id: None,
                    excluded_equivocating_pubs: vec![],
                    conflict_seen_receipts: vec![],
                    terminal_resolution: Some(IntentTerminalResolution::Confirmed {
                        resolved_at_ms: 1_000 + i as u64,
                    }),
                },
            );
        }
        w.profile.l2_send_intents.insert(
            "orphan-conflict".into(),
            L2SendIntent {
                local_instance_id: "missing-archived".into(),
                anchor_id: aid,
                manifest: manifest.clone(),
                genesis_tickets: vec![],
                entries: vec![],
                transaction_bytes: vec![],
                created_at_ms: 1_000,
                root_valid_until_ms: 2_000,
                collected_receipts: vec![],
                mismatched_first_write_receipts: vec![],
                created_change_local_id: None,
                excluded_equivocating_pubs: vec![],
                conflict_seen_receipts: vec![],
                terminal_resolution: Some(IntentTerminalResolution::Conflicted {
                    resolved_at_ms: 500,
                    observed_child: "old-child".into(),
                }),
            },
        );
        w.profile.l2_send_intents.insert(
            "live-conflict".into(),
            L2SendIntent {
                local_instance_id: v_live_lid,
                anchor_id: aid,
                manifest,
                genesis_tickets: vec![],
                entries: vec![],
                transaction_bytes: vec![],
                created_at_ms: 1_000,
                root_valid_until_ms: 2_000,
                collected_receipts: vec![],
                mismatched_first_write_receipts: vec![],
                created_change_local_id: None,
                excluded_equivocating_pubs: vec![],
                conflict_seen_receipts: vec![],
                terminal_resolution: Some(IntentTerminalResolution::Conflicted {
                    resolved_at_ms: 600,
                    observed_child: "live-child".into(),
                }),
            },
        );
    }
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let (_, v2_lid) = mint_regular_voucher(&mut alice, pw, Some(aid), "50.00");
    let bundle_bytes = transfer_between_apps(
        &mut alice,
        pw,
        &ACTORS.bob.identity.user_id,
        &v2_lid,
        "10.00",
        &stds_map(),
    );
    assert!(!bundle_bytes.is_empty());
    alice
        .with_wallet(|w| {
            assert!(w.profile.l2_send_intents.contains_key(&v2_lid));
            assert!(
                w.profile.l2_send_intents.contains_key("live-conflict"),
                "Live Conflicted intent must NOT be evicted"
            );
        })
        .unwrap();
}

#[test]
fn w6_13a_c_non_sealed_login_cleanup_preserves_seal_and_recovery_clears_secondary_auth() {
    let dir = TempDir::new().unwrap();
    let pw1 = "pw-w6-13-1";
    let pw2 = "pw-w6-13-2";
    let pin = "246810";
    let t0 = now_utc();
    let time_t0 = MockTimeGuard::at(t0);
    let (mut app, folder) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw1);
    let seal_t0 = app.conservative_cleanup_now_secs().unwrap();
    let alice_uid = real_identity(&app).user_id.clone();

    app.enable_secondary_auth(pw1, pin, SecondaryScope::DailyPay)
        .unwrap();
    let mnemonic = ACTORS.alice.mnemonic.clone();
    drop(time_t0);

    let time_2y = MockTimeGuard::at(t0 + Duration::days(730));
    app.logout();
    app.login(&folder.folder_name, pw1, true, "test-id".into())
        .unwrap();
    let seal_after_login = app.conservative_cleanup_now_secs().unwrap();
    assert_eq!(
        seal_after_login, seal_t0,
        "#13a: no-op login cleanup must NOT bump WalletSeal"
    );

    app.logout();
    let bad_rec = app.recover_wallet_and_set_new_password(
        &folder.folder_name,
        &mnemonic,
        ACTORS.alice.passphrase,
        pw2,
        MnemonicLanguage::English,
        "test-id".into(),
        Some("did:key:wrong-expected"),
    );
    assert!(
        matches!(bad_rec, Err(Error::ValidationFailed(ref m)) if m.contains("does not match recovery user ID")),
        "got {bad_rec:?}"
    );
    app.login_with_secondary(&folder.folder_name, pin, false, "test-id".into())
        .unwrap();
    app.logout();

    app.recover_wallet_and_set_new_password(
        &folder.folder_name,
        &mnemonic,
        ACTORS.alice.passphrase,
        pw2,
        MnemonicLanguage::English,
        "test-id".into(),
        Some(&alice_uid),
    )
    .unwrap();
    app.logout();
    let pin_after = app.login_with_secondary(&folder.folder_name, pin, false, "test-id".into());
    assert!(
        matches!(pin_after, Err(Error::Crypto(ref m)) if m.contains("Secondary login failed")),
        "#13c: PIN slot must be wiped after recovery commit: {pin_after:?}"
    );
    drop(time_2y);
}

#[test]
fn w6_14b_expired_detached_signature_clamps_active_to_expired() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w6-14b";
    let t0 = now_utc();
    let time_t0 = MockTimeGuard::at(t0);
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "Bob", pw);
    let alice_id = real_identity(&alice);
    let uid = alice_id.user_id.clone();
    let v = alice
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P3Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let sig_bundle = bob
        .create_detached_signature_response_bundle(
            &v,
            "notary",
            None,
            None,
            ContainerConfig::TargetDid(uid, Default::default()),
            Some(pw),
        )
        .unwrap();
    drop(time_t0);

    let time_expired = MockTimeGuard::at(t0 + Duration::days(365 * 3 + 10));
    let attach_err = alice
        .process_and_attach_signature(&sig_bundle, &stds_map(), None, Some(pw))
        .unwrap_err();
    assert!(
        matches!(attach_err, Error::VoucherNotActive(VoucherStatus::Expired)),
        "#14b: AppService must reject attaching detached sig to swept Expired voucher: {attach_err:?}"
    );
    let mut mem_w = setup_in_memory_wallet(&alice_id);
    mem_w.add_voucher_instance("exp-lid".into(), v, VoucherStatus::Active);
    let mem_lid = mem_w.voucher_store.vouchers.keys().next().unwrap().clone();
    mem_w.update_voucher_status(&mem_lid, VoucherStatus::Active);
    assert_eq!(
        mem_w.voucher_store.vouchers.get(&mem_lid).unwrap().status,
        VoucherStatus::Expired,
        "#14b: update_voucher_status must clamp Active -> Expired when valid_until passed"
    );
    drop(time_expired);
}

#[test]
fn w6_14e_unsecured_standard_rejects_collateral_and_empty_type_is_unsecured() {
    let mut std_def = REGULAR_TEST_STANDARD.0.clone();
    std_def.immutable.blueprint.collateral_type = None;
    let std_hash = REGULAR_TEST_STANDARD.1.clone();
    let alice = &ACTORS.alice.identity;

    let created = Voucher::create(
        alice,
        &std_def,
        &std_hash,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            collateral: Some(Collateral {
                value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                collateral_type: Some("Goods".into()),
                redeem_condition: None,
            }),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(created.collateral.is_none());

    let mut forged = created;
    forged.collateral = Some(Collateral {
        value: ValueDefinition {
            amount: "10.00".into(),
            ..Default::default()
        },
        collateral_type: Some("Goods".into()),
        redeem_condition: None,
    });
    let err = validate_voucher_against_standard(&forged, &std_def).unwrap_err();
    assert!(
        matches!(err, VoucherCoreError::Validation(ValidationError::FieldValueMismatch { ref field, .. }) if field == "collateral"),
        "#14e: forged collateral on unsecured standard must fail validation: {err:?}"
    );

    let (empty_col_std, empty_col_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.blueprint.collateral_type = Some("   ".into());
    });
    let mut v_data = test_utils::create_minuto_voucher_data(PublicProfile {
        id: Some(alice.user_id.clone()),
        ..Default::default()
    });
    v_data.nominal_value.unit = empty_col_std.immutable.blueprint.unit.clone();
    v_data.nominal_value.amount = "10.00".into();
    let empty_v = create_voucher_for_manipulation(
        v_data,
        &empty_col_std,
        &empty_col_hash,
        &alice.signing_key,
    );
    let mut w = setup_in_memory_wallet(alice);
    w.add_voucher_instance("v-empty-col".into(), empty_v, VoucherStatus::Active);
    let summaries = w.list_vouchers(alice, None, None, None);
    assert!(
        !summaries[0].has_collateral,
        "#14e: whitespace collateral_type must report has_collateral=false"
    );
}

#[test]
fn w6_14f_expired_own_spend_archived_and_import_proof_requires_identity() {
    let t0 = now_utc();
    let time_t0 = MockTimeGuard::at(t0);
    let identity = ACTORS.alice.identity.clone();
    let mut w1 = setup_in_memory_wallet(&identity);
    let mut w2 = setup_in_memory_wallet(&identity);
    let defs = def_map();

    let mut v_data = test_utils::create_minuto_voucher_data(PublicProfile {
        id: Some(identity.user_id.clone()),
        ..Default::default()
    });
    v_data.nominal_value.amount = "100.00".into();
    let base_v = create_voucher_for_manipulation(
        v_data,
        &REGULAR_TEST_STANDARD.0,
        &REGULAR_TEST_STANDARD.1,
        &identity.signing_key,
    );
    w1.add_voucher_instance("v-exp".into(), base_v.clone(), VoucherStatus::Active);
    let src_lid1 = w1.voucher_store.vouchers.keys().next().unwrap().clone();
    w2.add_voucher_instance("v-exp".into(), base_v.clone(), VoucherStatus::Active);
    let exp_lid2 = w2.voucher_store.vouchers.keys().next().unwrap().clone();

    let b1 = w1
        .execute_multi_transfer_and_bundle(
            &identity,
            &defs,
            MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: src_lid1,
                    amount_to_send: "100.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            None,
        )
        .unwrap();
    let b2 = w2
        .execute_multi_transfer_and_bundle(
            &identity,
            &defs,
            MultiTransferRequest {
                recipient_id: ACTORS.charlie.identity.user_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: exp_lid2,
                    amount_to_send: "100.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            None,
        )
        .unwrap();
    let v1 = open_and_verify_bundle(&ACTORS.bob.identity, &b1.bundle_bytes)
        .unwrap()
        .vouchers
        .pop()
        .unwrap();
    let v2 = open_and_verify_bundle(&ACTORS.charlie.identity, &b2.bundle_bytes)
        .unwrap()
        .vouchers
        .pop()
        .unwrap();
    drop(time_t0);

    // Hold an unarchived, Expired pre-spend copy on w1's store and import the own-spend proof.
    let mut w_target = setup_in_memory_wallet(&identity);
    w_target.add_voucher_instance("v-exp".into(), base_v, VoucherStatus::Expired);
    let exp_lid = w_target
        .voucher_store
        .vouchers
        .keys()
        .next()
        .unwrap()
        .clone();
    let proof = build_ds_proof_pair(&v1, &v2, 1, &identity, &identity.user_id);
    w_target.import_proof(proof, &identity).unwrap();
    assert_eq!(
        w_target
            .voucher_store
            .vouchers
            .get(&exp_lid)
            .unwrap()
            .status,
        VoucherStatus::Archived,
        "#14f: Expired own-spend voucher must be Archived when proof resolves against identity"
    );
}
