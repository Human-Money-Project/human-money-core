//! Wave-7 Stabilization Invariant Tests for `human-money-core`.

use std::collections::{BTreeMap, HashMap};

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::archive::file_archive::FileVoucherArchive;
use human_money_core::error::{AppError, Error, ValidationError, VoucherCoreError};
use human_money_core::humoco_proto::{
    AnchorAuthority, AnchorManifest, CommitteeSignature, GenesisTicket, ImportAck, LockReceipt,
    LockReceiptKind, MigrationCert, MigrationProposal, NominatedBy, ProposalInitiator,
    derive_anchor_mig_seed, derive_bucket, derive_slot, encode_quarter,
    rotation::compute_import_union_state_hash,
};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::layer2_api::{
    L2ProcessingOutcome, ObservedSlotState, VoucherReconciliationResult,
};
use human_money_core::models::profile::{FinalizedHopEntry, PublicProfile};
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::models::wallet_event::WalletEventType;
use human_money_core::services::bundle_processor::{
    create_and_encrypt_bundle, open_and_verify_bundle,
};
use human_money_core::services::conflict_manager::{
    create_and_sign_resolution_endorsement, create_fingerprint_for_transaction,
    create_proof_of_double_spend, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::derive_ephemeral_key_pair;
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, build_hop_lock_entry, collect_equivocation_proofs,
    compute_expected_hop_lock, compute_voucher_expected_hop_locks, derive_challenge_tag_bytes,
    evaluate_voucher_chain_checkout, sign_root_mig_auth,
};
use human_money_core::services::mnemonic::{MnemonicLanguage, MnemonicProcessor};
use human_money_core::services::utils::{now_utc, set_mock_time};
use human_money_core::storage::{AccessMode, SecondaryScope, StorageError};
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

fn setup_fresh_profile(
    dir: &std::path::Path,
    seed: u8,
    name: &str,
    pw: &str,
) -> (AppService, String, String) {
    let mut svc = AppService::new(dir).unwrap();
    let entropy = [seed; 16];
    let phrase = MnemonicProcessor::from_entropy(&entropy, MnemonicLanguage::English).unwrap();
    svc.create_profile(
        name,
        &phrase,
        None,
        pw,
        MnemonicLanguage::English,
        format!("dev-{seed}"),
        false,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let folder = svc.list_profiles().unwrap()[0].folder_name.clone();
    (svc, folder, phrase)
}

fn mk_server(
    seed: u8,
    role: NominatedBy,
) -> (SigningKey, human_money_core::humoco_proto::ServerEntry) {
    let sk = SigningKey::from_bytes(&[seed; 32]);
    let entry = signed_server_entry(
        format!("https://s{seed}.example/sync.php"),
        format!("https://s{seed}.example/locks"),
        &sk,
        sk.verifying_key().to_bytes(),
        role,
    );
    (sk, entry)
}

fn mk_anchored_3(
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
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![s0, s1, s2],
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000 + u64::from(seed),
        retain_until_quarter: retain_q,
    };
    let aid = manifest.rev1_anchor_id().unwrap();
    let issued_at = u64::try_from(now_utc().timestamp())
        .unwrap()
        .saturating_sub(3_600);
    let tickets = [&sk0, &sk1, &sk2]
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
    app.register_l2_anchor_template_with_nonce(manifest.clone(), tickets, Some(nonce), Some(pw))
        .unwrap();
    (manifest, [sk0, sk1, sk2], aid, cmig)
}

fn sign_migration_to_rev2(
    aid: [u8; 32],
    rev1: &AnchorManifest,
    new_servers: Vec<human_money_core::humoco_proto::ServerEntry>,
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

fn mint_voucher(
    app: &mut AppService,
    pw: &str,
    aid: Option<[u8; 32]>,
    amount: &str,
) -> (Voucher, String) {
    let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = app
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
                validity_duration: Some("P2Y".into()),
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
                .find(|(_, i)| i.voucher.voucher_id == v.voucher_id)
                .map(|(k, _)| k.clone())
                .unwrap()
        })
        .unwrap();
    (v, lid)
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

// ---------------------------------------------------------------------------
// #1b: Blocking guarantor signature removal on L2-anchored vouchers
// ---------------------------------------------------------------------------
#[test]
fn w7_01b_blocks_guarantor_removal_on_anchored_voucher() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-01b";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let bob_id = &ACTORS.bob.identity;
    let alice_id = alice.with_wallet_and_identity(|_, id| id.clone()).unwrap();

    let (unanchored_v, unanchored_lid) = mint_voucher(&mut alice, pw, None, "50");
    let g_sig_unanchored = create_guarantor_signature_with_time(
        &unanchored_v,
        bob_id,
        "Bob",
        "guarantor",
        "1",
        &unanchored_v.transactions[0].t_time,
    );
    let g_id_1 = g_sig_unanchored.signature_id.clone();
    {
        let w = alice.get_wallet_mut().unwrap();
        let inst = w.voucher_store.vouchers.get_mut(&unanchored_lid).unwrap();
        inst.status = VoucherStatus::Incomplete { reasons: vec![] };
        inst.voucher.signatures.push(g_sig_unanchored);
        w.remove_signature(&alice_id, &unanchored_lid, &g_id_1)
            .expect("unanchored guarantor removal baseline must succeed");
    }
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let (_m, _, aid, _) = mk_anchored_3(&mut alice, pw, b"w7-01b", 21, retain_q);
    let (anchored_v, anchored_lid) = mint_voucher(&mut alice, pw, Some(aid), "50");
    let g_sig_anchored = create_guarantor_signature_with_time(
        &anchored_v,
        bob_id,
        "Bob",
        "guarantor",
        "1",
        &anchored_v.transactions[0].t_time,
    );
    let g_id_2 = g_sig_anchored.signature_id.clone();
    let err = {
        let w = alice.get_wallet_mut().unwrap();
        let inst = w.voucher_store.vouchers.get_mut(&anchored_lid).unwrap();
        inst.status = VoucherStatus::Incomplete { reasons: vec![] };
        inst.voucher.signatures.push(g_sig_anchored);
        w.remove_signature(&alice_id, &anchored_lid, &g_id_2)
            .unwrap_err()
    };
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
        ),
        "#1b must forbid guarantor removal on L2-anchored voucher, got: {err:?}"
    );
}

// ---------------------------------------------------------------------------
// #2a: Multi-server equivocation collects ALL EquivocationProofs per batch
// ---------------------------------------------------------------------------
#[test]
fn w7_02a_collect_equivocation_proofs_returns_all_offenders() {
    let sk0 = SigningKey::from_bytes(&[31; 32]);
    let sk1 = SigningKey::from_bytes(&[32; 32]);
    let aid = [0x44u8; 32];
    let slot = [0x55u8; 32];
    let retain_q = encode_quarter(2032, 1).unwrap();
    let r0a = sign_rcpt(
        &sk0,
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        1,
        slot,
        [1; 32],
        [1; 32],
        [1; 32],
    );
    let r0b = sign_rcpt(
        &sk0,
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        1,
        slot,
        [2; 32],
        [2; 32],
        [2; 32],
    );
    let r1a = sign_rcpt(
        &sk1,
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        1,
        slot,
        [3; 32],
        [3; 32],
        [3; 32],
    );
    let r1b = sign_rcpt(
        &sk1,
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        1,
        slot,
        [4; 32],
        [4; 32],
        [4; 32],
    );
    let proofs = collect_equivocation_proofs(&[r0a, r0b, r1a, r1b]);
    let mut pubs: Vec<[u8; 32]> = proofs.iter().map(|p| p.receipt_a.lock_pub).collect();
    pubs.sort_unstable();
    let mut expected = vec![
        sk0.verifying_key().to_bytes(),
        sk1.verifying_key().to_bytes(),
    ];
    expected.sort_unstable();
    assert_eq!(pubs, expected, "all equivocating servers must yield proofs");
}

// ---------------------------------------------------------------------------
// #2b: Cross-revision competing QC still blocks Green even when equivocator excluded
// ---------------------------------------------------------------------------
#[allow(clippy::too_many_arguments)]
fn build_cross_rev_receipts(
    aid: &[u8; 32],
    retain_q: u16,
    rev1_slots: &[([u8; 32], [u8; 32], [u8; 32])],
    keys1: &[SigningKey; 3],
    keys2: [&SigningKey; 3],
    nonce: [u8; 32],
) -> Vec<LockReceipt> {
    let mut receipts = Vec::new();
    for (slot, cl, eh) in rev1_slots {
        for sk in [&keys1[0], &keys1[1]] {
            receipts.push(sign_rcpt(
                sk,
                LockReceiptKind::FirstWrite,
                aid,
                retain_q,
                1,
                *slot,
                *cl,
                *eh,
                nonce,
            ));
        }
        for sk in keys2 {
            receipts.push(sign_rcpt(
                sk,
                LockReceiptKind::FirstWrite,
                aid,
                retain_q,
                2,
                *slot,
                *cl,
                *eh,
                nonce,
            ));
        }
    }
    let last_slot = rev1_slots.last().unwrap().0;
    for sk in [&keys1[0], &keys1[1]] {
        receipts.push(sign_rcpt(
            sk,
            LockReceiptKind::FirstWrite,
            aid,
            retain_q,
            1,
            last_slot,
            [0xBB; 32],
            [0xBC; 32],
            nonce,
        ));
    }
    receipts.push(sign_rcpt(
        keys2[0],
        LockReceiptKind::FirstWrite,
        aid,
        retain_q,
        2,
        last_slot,
        [0xCC; 32],
        [0xCD; 32],
        nonce,
    ));
    receipts
}

#[test]
fn w7_02b_cross_revision_competing_quorum_surfaces_despite_equivocating_server() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-02b";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (rev1, keys1, aid, cmig) = mk_anchored_3(&mut alice, pw, b"w7-02b", 41, retain_q);
    let (v0, v0_lid) = mint_voucher(&mut alice, pw, Some(aid), "100");
    let stds = stds_map();
    let res = alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v0_lid,
                    amount_to_send: "100".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let intent = alice.unresolved_l2_send_intents().unwrap().pop().unwrap();
    let rev1_slots: Vec<_> = intent
        .entries
        .iter()
        .map(|e| (e.slot, e.child_lock, e.entry_hash().unwrap()))
        .collect();

    let (nsk0, ns0) = mk_server(44, NominatedBy::Creator);
    let (nsk1, ns1) = mk_server(45, NominatedBy::Creator);
    let (nsk2, ns2) = mk_server(46, NominatedBy::Creator);
    let rev2 = sign_migration_to_rev2(
        aid,
        &rev1,
        vec![ns0, ns1, ns2],
        &[&nsk0, &nsk1, &nsk2],
        &[&keys1[0], &keys1[1], &keys1[2]],
        &cmig,
    );

    let bundle = open_and_verify_bundle(&ACTORS.bob.identity, &res.bundle_bytes).unwrap();
    let target_v = &bundle.vouchers[0];
    let root_sig = alice
        .with_wallet(|w| {
            let h = w
                .profile
                .l2_root_mig_sigs
                .get(&v0.transactions[0].t_id)
                .unwrap();
            human_money_core::humoco_proto::types::decode_hex_fixed::<64>(h).unwrap()
        })
        .unwrap();
    let expected_hops =
        compute_voucher_expected_hop_locks(target_v, &bundle.causal_outputs, Some(root_sig))
            .unwrap();
    let nonce = [7; 32];
    let receipts = build_cross_rev_receipts(
        &aid,
        retain_q,
        &rev1_slots,
        &keys1,
        [&nsk0, &nsk1, &nsk2],
        nonce,
    );
    let trusted: Vec<_> = keys1
        .iter()
        .chain([&nsk0, &nsk1, &nsk2])
        .map(|k| k.verifying_key().to_bytes())
        .collect();
    let policy = CheckoutTrustPolicy {
        merchant_id: &ACTORS.bob.identity.user_id,
        base_trusted_keys: &trusted,
        independently_pinned_creator_keys: &[],
        trusted_guarantor_ids: &[],
    };
    let outcome = evaluate_voucher_chain_checkout(
        target_v,
        &rev2,
        &expected_hops,
        None,
        &nonce,
        &receipts,
        &[],
        policy,
    );
    assert!(
        matches!(outcome, L2ProcessingOutcome::Quarantined { .. }),
        "#2: cross-revision competing quorum must quarantine even alongside equivocator exclusion, got: {outcome:?}"
    );
}

// ---------------------------------------------------------------------------
// #3: 32x conflicting fork bundle excludes quarantined forks from summary & events
// ---------------------------------------------------------------------------
#[test]
fn w7_03_duplicate_32x_fork_bundle_reports_single_winner_and_single_event() {
    let dir = TempDir::new().unwrap();
    let bob_pw = "pw-bob-03";
    let (mut bob, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", bob_pw);
    let mut alice_w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let (std, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let stds = stds_map();

    let _guard = MockTimeGuard;
    let base_time = now_utc() - Duration::minutes(40);
    set_mock_time(Some(base_time.to_rfc3339()));
    let base_v = alice_w
        .create_new_voucher(
            &ACTORS.alice.identity,
            std,
            std_hash,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
        )
        .unwrap();
    let bob_uid = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_identity = bob.with_wallet_and_identity(|_, id| id.clone()).unwrap();
    let mut forks = Vec::with_capacity(32);
    for i in 0..32i64 {
        let mut w_tmp = setup_in_memory_wallet(&ACTORS.alice.identity);
        let lid = human_money_core::wallet::Wallet::calculate_local_instance_id(
            &base_v,
            &ACTORS.alice.identity.user_id,
        )
        .unwrap();
        w_tmp.add_voucher_instance(lid.clone(), base_v.clone(), VoucherStatus::Active);
        set_mock_time(Some(
            (base_time + Duration::minutes(2) + Duration::seconds(i)).to_rfc3339(),
        ));
        let bundle = w_tmp
            .execute_multi_transfer_and_bundle(
                &ACTORS.alice.identity,
                &HashMap::from([(std.immutable.identity.uuid.clone(), std.clone())]),
                MultiTransferRequest::new(
                    bob_uid.clone(),
                    vec![SourceTransfer {
                        local_instance_id: lid,
                        amount_to_send: "100".into(),
                    }],
                ),
                None,
            )
            .unwrap();
        let opened = open_and_verify_bundle(&bob_identity, &bundle.bundle_bytes).unwrap();
        forks.push(opened.vouchers.into_iter().next().unwrap());
    }
    let (container_bytes, _) = create_and_encrypt_bundle(
        &ACTORS.alice.identity,
        forks,
        &bob_uid,
        None,
        vec![],
        vec![],
        None,
    )
    .unwrap();
    let recv = bob
        .receive_bundle(&container_bytes, &stds, None, Some(bob_pw), false)
        .unwrap();
    assert_eq!(recv.involved_vouchers.len(), 32);
    assert_eq!(
        recv.transfer_summary
            .summable_amounts
            .values()
            .next()
            .map(String::as_str),
        Some("100.00"),
        "#3: 32x conflicting fork bundle must credit only the 1 winning fork (100.00), got: {:?}",
        recv.transfer_summary
    );
    let received_events = bob
        .get_event_history(0, 50, Some(bob_pw))
        .unwrap()
        .into_iter()
        .filter(|ev| matches!(ev.event_type, WalletEventType::TransferReceived))
        .count();
    assert_eq!(
        received_events, 1,
        "#3 must emit TransferReceived only for the winning fork"
    );
    let active_count = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .filter(|v| matches!(v.status, VoucherStatus::Active))
                .count()
        })
        .unwrap();
    assert_eq!(active_count, 1);
}

// ---------------------------------------------------------------------------
// #4: Reconciling depth-0 wrong child_lock from creator quarantines via Tier 1
// ---------------------------------------------------------------------------
#[test]
fn w7_04_reconcile_hop0_wrong_child_lock_quarantines_voucher() {
    let dir = TempDir::new().unwrap();
    let bob_dir = TempDir::new().unwrap();
    let pw = "pw-04";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(bob_dir.path(), &ACTORS.bob, "Bob", pw);
    let (manifest, _keys, aid, cmig) = mk_anchored_3(&mut alice, pw, b"w7-04", 51, retain_q);
    let (_v0, v0_lid) = mint_voucher(&mut alice, pw, Some(aid), "100");
    let stds = stds_map();
    let bob_uid = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let b = alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_uid,
                vec![SourceTransfer {
                    local_instance_id: v0_lid,
                    amount_to_send: "100".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let bob_lid = bob
        .receive_bundle(&b.bundle_bytes, &stds, None, Some(pw), false)
        .unwrap()
        .involved_vouchers[0]
        .clone();
    let (bob_v, outputs) = bob
        .with_wallet(|w| {
            let inst = w.get_voucher_instance(&bob_lid).unwrap();
            (inst.voucher.clone(), w.profile.l2_causal_outputs.clone())
        })
        .unwrap();
    let ds0 = derive_challenge_tag_bytes(&bob_v.transactions[0]).unwrap();
    let slot0 = derive_slot(&aid, &ds0);
    let eph0 = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        bob_v.transactions[0]
            .sender_ephemeral_pub
            .as_deref()
            .unwrap(),
        "eph0",
    )
    .unwrap();
    let rms = sign_root_mig_auth(&cmig, &aid, &slot0, &eph0);
    let mut wrong_entry = build_hop_lock_entry(&bob_v, 0, &outputs, Some(rms), 0).unwrap();
    let init_nonce = bs58::decode(&bob_v.voucher_nonce).into_vec().unwrap();
    let (gen_sk, _) =
        derive_ephemeral_key_pair(&ACTORS.alice.identity.signing_key, &init_nonce, "genesis")
            .unwrap();
    wrong_entry.child_lock = [0xDE; 32];
    let mut cp = wrong_entry.causal_proof(aid);
    cp.child_lock = [0xDE; 32];
    wrong_entry.causal_sig = gen_sk.sign(&cp.digest().unwrap()).to_bytes();

    let res = bob
        .reconcile_voucher_hop_entry(
            &bob_lid,
            0,
            ObservedSlotState::Entry(&wrong_entry),
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        res,
        VoucherReconciliationResult::ConflictDetected { .. }
    ));
    let status = bob
        .with_wallet(|w| w.get_voucher_instance(&bob_lid).unwrap().status.clone())
        .unwrap();
    assert!(
        matches!(status, VoucherStatus::Quarantined { conflict_tx_id: Some(ref tid), .. } if tid == &bob_v.transactions[0].t_id)
    );
}

// ---------------------------------------------------------------------------
// #5: Outgoing slot reconciliation promotes own_fingerprints before Archiving
// ---------------------------------------------------------------------------
#[test]
fn w7_05_outgoing_reconciliation_promotes_own_fingerprint_before_archived() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-05";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _keys, aid, _) = mk_anchored_3(&mut alice, pw, b"w7-05", 55, retain_q);
    let (v0, v0_lid) = mint_voucher(&mut alice, pw, Some(aid), "100");

    let mut shadow = setup_in_memory_wallet(&ACTORS.alice.identity);
    shadow.add_voucher_instance(v0_lid.clone(), v0, VoucherStatus::Active);
    let bundle_res = shadow
        .execute_multi_transfer_and_bundle(
            &ACTORS.alice.identity,
            &HashMap::from([(
                REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
                REGULAR_TEST_STANDARD.0.clone(),
            )]),
            MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v0_lid.clone(),
                    amount_to_send: "100".into(),
                }],
            ),
            None,
        )
        .unwrap();
    let opened = open_and_verify_bundle(&ACTORS.bob.identity, &bundle_res.bundle_bytes).unwrap();
    let spend_entry =
        build_hop_lock_entry(&opened.vouchers[0], 1, &opened.causal_outputs, None, 0).unwrap();

    let before_len = alice
        .with_wallet(|w| w.own_fingerprints.history.len())
        .unwrap();
    let rec = alice
        .reconcile_voucher_state(
            &v0_lid,
            ObservedSlotState::Entry(&spend_entry),
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        rec,
        VoucherReconciliationResult::AlreadySpent { .. }
    ));
    alice
        .with_wallet(|w| {
            assert_eq!(
                w.own_fingerprints.history.len(),
                before_len + 1,
                "#5 must promote own_fingerprints before archiving"
            );
            assert!(matches!(
                w.get_voucher_instance(&v0_lid).unwrap().status,
                VoucherStatus::Archived
            ));
        })
        .unwrap();
}

// ---------------------------------------------------------------------------
// #6B / #7: Recovery fails closed on corrupt disk state & handover rekeys PIN
// ---------------------------------------------------------------------------
#[test]
fn w7_06_07_recovery_fails_closed_and_handover_rotates_salt_and_wipes_pin() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-06-07";
    let (mut app, folder, phrase) = setup_fresh_profile(dir.path(), 71, "Alice", pw);
    let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    app.enable_secondary_auth(pw, "654321", SecondaryScope::DailyPay)
        .unwrap();
    app.logout();

    let prof_dir = dir.path().join(&folder);
    let orig_profile = std::fs::read_to_string(prof_dir.join("profile.enc")).unwrap();
    let orig_vouchers = std::fs::read(prof_dir.join("vouchers.enc")).unwrap();
    let orig_sec_auth = std::fs::read(prof_dir.join(".secondary_auth.json")).unwrap();
    assert!(prof_dir.join(".secondary_auth.json").exists());

    std::fs::write(prof_dir.join("vouchers.enc"), b"corrupt-recovery-vouchers").unwrap();
    let rec_err = app
        .recover_wallet_and_set_new_password(
            &folder,
            &phrase,
            None,
            "new-pw-07",
            MnemonicLanguage::English,
            "dev-b".into(),
            Some(&uid),
        )
        .unwrap_err();
    assert!(matches!(rec_err, Error::Crypto(_)));
    std::fs::write(prof_dir.join("vouchers.enc"), orig_vouchers).unwrap();

    app.handover_to_this_device(&folder, pw, "dev-handover".into())
        .unwrap();
    app.logout();
    assert!(
        !prof_dir.join(".secondary_auth.json").exists(),
        "#7 handover must wipe Quick-PIN slot"
    );
    let new_profile = std::fs::read_to_string(prof_dir.join("profile.enc")).unwrap();
    assert_ne!(
        orig_profile, new_profile,
        "#7 handover must rekey profile KDF container"
    );
    let pin_err = app
        .login_with_secondary(&folder, "654321", false, "dev-handover".into())
        .unwrap_err();
    assert!(matches!(pin_err, Error::Crypto(_)));

    // Replay pre-handover `.secondary_auth.json` against the rekeyed `profile.enc`: HKDF salt rotation
    // must still cryptographically reject the stolen/replayed Quick-PIN slot.
    std::fs::write(prof_dir.join(".secondary_auth.json"), &orig_sec_auth).unwrap();
    let replay_err = app
        .login_with_secondary(&folder, "654321", false, "dev-handover".into())
        .unwrap_err();
    assert!(matches!(replay_err, Error::Crypto(_)));
}

// ---------------------------------------------------------------------------
// #8 / #15b: Unresolved L2 send intent shields Archived parent from cleanup
// ---------------------------------------------------------------------------
#[test]
fn w7_08_15b_unresolved_intent_shields_archived_voucher_during_cleanup() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-08-15";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_m, _, aid, _) = mk_anchored_3(&mut alice, pw, b"w7-15b", 63, retain_q);
    let (_v0, v0_lid) = mint_voucher(&mut alice, pw, Some(aid), "100");
    let stds = stds_map();
    alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v0_lid,
                    amount_to_send: "100".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let archived_lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, i)| matches!(i.status, VoucherStatus::Archived))
                .map(|(k, _)| k.clone())
                .unwrap()
        })
        .unwrap();

    let _guard = MockTimeGuard;
    set_mock_time(Some((Utc::now() + Duration::days(3650)).to_rfc3339()));
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    alice.run_storage_cleanup(Some(pw)).unwrap();
    alice
        .with_wallet(|w| {
            assert!(
                w.voucher_store.vouchers.contains_key(&archived_lid),
                "#15b: unresolved send intent must shield Archived voucher from cleanup"
            );
        })
        .unwrap();
}

// ---------------------------------------------------------------------------
// #10: Archive read queries on nonexistent root do not create directory/lockfile
// ---------------------------------------------------------------------------
#[test]
fn w7_10_archive_read_queries_do_not_create_missing_root() {
    let dir = TempDir::new().unwrap();
    let missing_root = dir.path().join("never_created_archive");
    let archive = FileVoucherArchive::new_secure(&missing_root, "archive-pw-10");
    let err = archive.get_archived_voucher("nonexistent-vid").unwrap_err();
    assert!(matches!(err, StorageError::NotFound));
    let not_found = archive.find_transaction_by_id("nonexistent-tx").unwrap();
    assert!(not_found.is_none());
    assert!(
        !missing_root.exists(),
        "#10 read queries must never create archive root or .archive.lock"
    );
}

// ---------------------------------------------------------------------------
// #11 / #12: Conflicted intent moves unfinalized change out of Active & hop-0 heal
// ---------------------------------------------------------------------------
#[test]
fn w7_11_12_conflicted_intent_guards_change_and_hop0_reconcile_heals_sidecars() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-11-12";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, keys, aid, _) = mk_anchored_3(&mut alice, pw, b"w7-11-12", 77, retain_q);
    let (_v0, v0_lid) = mint_voucher(&mut alice, pw, Some(aid), "100");
    let stds = stds_map();
    alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v0_lid.clone(),
                    amount_to_send: "40".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let change_lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .keys()
                .find(|k| *k != &v0_lid)
                .cloned()
                .unwrap()
        })
        .unwrap();

    let (init_tid, gen_entry) = alice
        .with_wallet(|w| {
            let v = &w.voucher_store.vouchers[&change_lid].voucher;
            let init = &v.transactions[0];
            let rms = humoco_proto::types::decode_hex_fixed::<64>(
                w.profile.l2_root_mig_sigs.get(&init.t_id).unwrap(),
            )
            .unwrap();
            let entry =
                build_hop_lock_entry(v, 0, &w.profile.l2_causal_outputs, Some(rms), 0).unwrap();
            (init.t_id.clone(), entry)
        })
        .unwrap();
    {
        let w = alice.get_wallet_mut().unwrap();
        w.profile.l2_causal_outputs.remove(&init_tid);
        w.profile.l2_root_mig_sigs.remove(&init_tid);
    }
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let hop_res = alice
        .reconcile_voucher_hop_entry(
            &change_lid,
            0,
            ObservedSlotState::Entry(&gen_entry),
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(hop_res, VoucherReconciliationResult::UnspentSafe));
    alice
        .with_wallet(|w| {
            assert!(
                w.profile.l2_causal_outputs.contains_key(&init_tid),
                "#12 must heal missing l2_causal_outputs"
            );
            assert!(
                w.profile.l2_root_mig_sigs.contains_key(&init_tid),
                "#12 must heal missing l2_root_mig_sigs"
            );
        })
        .unwrap();

    let intent = alice.unresolved_l2_send_intents().unwrap().pop().unwrap();
    let target = intent.entries.last().unwrap().clone();
    let change_v = alice
        .with_wallet(|w| w.voucher_store.vouchers[&change_lid].voucher.clone())
        .unwrap();
    let competing = sign_competing_hop1(&ACTORS.alice.identity, &change_v);
    let comp_eh = competing.entry_hash().unwrap();
    let nonce = [0x66; 32];
    let cs = sign_rcpt(
        &keys[0],
        LockReceiptKind::ConflictSeen,
        &aid,
        retain_q,
        1,
        target.slot,
        competing.child_lock,
        comp_eh,
        nonce,
    );
    let (term, _) = alice
        .record_intent_server_receipts(
            &v0_lid,
            &nonce,
            &[cs],
            &[competing],
            1_760_000_000_000,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        term,
        Some(IntentTerminalResolution::Conflicted { .. })
    ));
    alice
        .with_wallet(|w| {
            assert!(
                w.profile.l2_send_intents[&v0_lid]
                    .created_change_local_id
                    .is_none()
            );
            assert!(!matches!(
                w.voucher_store.vouchers[&change_lid].status,
                VoucherStatus::Active
            ));
        })
        .unwrap();
}

fn sign_competing_hop1(
    id: &human_money_core::UserIdentity,
    v: &Voucher,
) -> humoco_proto::causal::LockEntry {
    let mut alt_w = setup_in_memory_wallet(id);
    let mut alt_v = v.clone();
    alt_v.transactions.truncate(1);
    let lid =
        human_money_core::wallet::Wallet::calculate_local_instance_id(&alt_v, &id.user_id).unwrap();
    alt_w.add_voucher_instance(lid.clone(), alt_v, VoucherStatus::Active);
    let std = &REGULAR_TEST_STANDARD.0;
    let res = alt_w
        .execute_multi_transfer_and_bundle(
            id,
            &HashMap::from([(std.immutable.identity.uuid.clone(), std.clone())]),
            MultiTransferRequest::new(
                ACTORS.charlie.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "100".into(),
                }],
            ),
            None,
        )
        .unwrap();
    let opened = open_and_verify_bundle(&ACTORS.charlie.identity, &res.bundle_bytes).unwrap();
    build_hop_lock_entry(&opened.vouchers[0], 1, &opened.causal_outputs, None, 0).unwrap()
}

// ---------------------------------------------------------------------------
// #13 / #14: Non-positive validity window rejected & auto_redeem post-expiry
// ---------------------------------------------------------------------------
#[test]
fn w7_13_14_rejects_nonpositive_validity_and_auto_redeems_post_expiry_to_creator() {
    let dir = TempDir::new().unwrap();
    let bob_dir = TempDir::new().unwrap();
    let pw = "pw-13-14";
    let (mut alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(bob_dir.path(), &ACTORS.bob, "Bob", pw);
    let stds = stds_map();

    let (v, v_lid) = mint_voucher(&mut alice, pw, None, "50");
    let (expired_req_v, _) = mint_voucher(&mut alice, pw, None, "25");
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // Positive control: valid unexpired detached signing request succeeds before valid_until.
    bob.create_detached_signature_response_bundle(
        &expired_req_v,
        "guarantor",
        None,
        None,
        human_money_core::models::secure_container::ContainerConfig::TargetDid(
            alice_id.clone(),
            human_money_core::models::secure_container::PrivacyMode::TrialDecryption,
        ),
        Some(pw),
    )
    .expect("positive control: unexpired signing request must succeed");

    // #13: Advance wall clock past `valid_until` while keeping voucher hash intact -> exact Expired rejection.
    let _guard = MockTimeGuard;
    let req_valid_until_dt = chrono::DateTime::parse_from_rfc3339(&expired_req_v.valid_until)
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some((req_valid_until_dt + Duration::days(1)).to_rfc3339()));
    let sign_req_err = bob
        .create_detached_signature_response_bundle(
            &expired_req_v,
            "guarantor",
            None,
            None,
            human_money_core::models::secure_container::ContainerConfig::TargetDid(
                alice_id.clone(),
                human_money_core::models::secure_container::PrivacyMode::TrialDecryption,
            ),
            Some(pw),
        )
        .unwrap_err();
    assert!(
        matches!(
            sign_req_err,
            Error::VoucherNotActive(VoucherStatus::Expired)
        ),
        "#13: expired detached signing request must fail with VoucherStatus::Expired, got: {sign_req_err:?}"
    );
    let eval_expired_err = bob
        .evaluate_signature_suitability(
            &expired_req_v,
            "guarantor",
            &REGULAR_TEST_STANDARD_TOML,
            None,
        )
        .unwrap_err();
    assert!(
        matches!(
            eval_expired_err,
            Error::VoucherNotActive(VoucherStatus::Expired)
        ),
        "#13: expired suitability check via verify_signing_request_voucher_integrity must fail with VoucherStatus::Expired, got: {eval_expired_err:?}"
    );
    set_mock_time(None);

    // #13: Non-positive validity duration ("P0D") must fail during voucher creation with InvalidValidityDuration.
    let (zero_std, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.issuance_minimum_validity_duration = "P0D".into();
        s.immutable.issuance.validity_duration_range = vec!["P0D".into(), "P5Y".into()];
        s.immutable.issuance.round_up_validity_to = None;
    });
    let zero_std_toml = toml::to_string(&zero_std).unwrap();
    let zero_err = alice
        .create_new_voucher(
            &zero_std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "25".into(),
                    ..Default::default()
                },
                validity_duration: Some("P0D".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap_err();
    assert!(
        matches!(zero_err, VoucherCoreError::InvalidValidityDuration(_)),
        "#13: zero validity duration (P0D) must fail with InvalidValidityDuration, got: {zero_err:?}"
    );

    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let b = alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id,
                vec![SourceTransfer {
                    local_instance_id: v_lid,
                    amount_to_send: "50".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();
    let bob_lid = bob
        .receive_bundle(&b.bundle_bytes, &stds, None, Some(pw), false)
        .unwrap()
        .involved_vouchers[0]
        .clone();
    let valid_until_dt = chrono::DateTime::parse_from_rfc3339(&v.valid_until)
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some((valid_until_dt + Duration::days(2)).to_rfc3339()));
    let ret = bob
        .create_transfer_bundle(
            MultiTransferRequest::new(
                alice_id,
                vec![SourceTransfer {
                    local_instance_id: bob_lid,
                    amount_to_send: "50".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();
    let ret_opened = open_and_verify_bundle(&ACTORS.alice.identity, &ret.bundle_bytes).unwrap();
    assert_eq!(
        ret_opened.vouchers[0].transactions.last().unwrap().t_type,
        "redeem"
    );
}

// ---------------------------------------------------------------------------
// #16: Pool-2 equivocation overrides FingerprintOnly override & revokes finality
// ---------------------------------------------------------------------------
#[test]
fn w7_16_pool2_equivocation_overrides_local_override_in_fingerprint_only_mode() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-16";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_svc, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_m, _, aid_a, _) = mk_anchored_3(&mut alice_svc, pw, b"w7-16a", 93, retain_q);
    let (v0_a, lid) = mint_voucher(&mut alice_svc, pw, Some(aid_a), "50");
    let aid_b = [0x94u8; 32];

    let alice_id = &ACTORS.alice.identity;
    let bob_id = &ACTORS.bob.identity;
    let std = &REGULAR_TEST_STANDARD.0;
    let stds = HashMap::from([(std.immutable.identity.uuid.clone(), std.clone())]);

    let mut w_a = setup_in_memory_wallet(alice_id);
    w_a.add_voucher_instance(lid.clone(), v0_a.clone(), VoucherStatus::Active);
    let ba = w_a
        .execute_multi_transfer_and_bundle(
            alice_id,
            &stds,
            MultiTransferRequest::new(
                bob_id.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: lid.clone(),
                    amount_to_send: "50".into(),
                }],
            ),
            None,
        )
        .unwrap();
    let oa = open_and_verify_bundle(bob_id, &ba.bundle_bytes).unwrap();
    let va_winner = oa.vouchers.into_iter().next().unwrap();

    let _guard = MockTimeGuard;
    set_mock_time(Some((now_utc() + Duration::seconds(5)).to_rfc3339()));
    let mut w_b = setup_in_memory_wallet(alice_id);
    w_b.add_voucher_instance(lid.clone(), v0_a.clone(), VoucherStatus::Active);
    let bb = w_b
        .execute_multi_transfer_and_bundle(
            alice_id,
            &stds,
            MultiTransferRequest::new(
                bob_id.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "50".into(),
                }],
            ),
            None,
        )
        .unwrap();
    let mut ob = open_and_verify_bundle(bob_id, &bb.bundle_bytes).unwrap();
    let mut vb_loser = ob.vouchers.into_iter().next().unwrap();
    vb_loser.layer2_anchor = Some(aid_b);
    let spend_eph_sk = w_b.rederive_secret_seed(&v0_a, alice_id).unwrap();
    let vb_causal1 = create_output_proof(&vb_loser, spend_eph_sk).unwrap();
    ob.causal_outputs
        .insert(vb_loser.transactions[1].t_id.clone(), vb_causal1);

    let mut bob_w = setup_in_memory_wallet(bob_id);
    bob_w.profile.l2_causal_outputs.extend(oa.causal_outputs);
    bob_w.profile.l2_causal_outputs.extend(ob.causal_outputs);
    let lid_a = "bob-pool2-a".to_string();
    let lid_b = "bob-pool2-b".to_string();
    bob_w.add_voucher_instance(lid_a.clone(), va_winner.clone(), VoucherStatus::Active);
    bob_w.add_voucher_instance(lid_b.clone(), vb_loser.clone(), VoucherStatus::Active);

    let init_tid = va_winner.transactions[0].t_id.clone();
    for (aid, v) in [(aid_a, &va_winner), (aid_b, &vb_loser)] {
        let slot_hex = hex::encode(derive_slot(
            &aid,
            &derive_challenge_tag_bytes(&v.transactions[1]).unwrap(),
        ));
        let hop_lock =
            compute_expected_hop_lock(v, 1, &bob_w.profile.l2_causal_outputs, None).unwrap();
        bob_w
            .profile
            .l2_finalized_hops
            .entry(init_tid.clone())
            .or_default()
            .insert(
                slot_hex,
                FinalizedHopEntry {
                    child_lock: hex::encode(hop_lock.child_lock),
                    entry_hash: hex::encode(hop_lock.expected_entry_hash),
                },
            );
    }

    let fp_a = create_fingerprint_for_transaction(&va_winner.transactions[1], &va_winner).unwrap();
    let fp_b = create_fingerprint_for_transaction(&vb_loser.transactions[1], &vb_loser).unwrap();
    let mut ph_tx = vb_loser.transactions[1].clone();
    ph_tx.t_type = "gossip_soft_placeholder".into();
    let mut proof = create_proof_of_double_spend(
        alice_id.user_id.clone(),
        v0_a.transactions[0].t_id.clone(),
        fp_b.ds_tag.clone(),
        vec![va_winner.transactions[1].clone(), ph_tx],
        vb_loser.valid_until.clone(),
        bob_id,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fp_a, fp_b];
    resign_proof_of_double_spend(&mut proof, bob_id).unwrap();

    // Seed local_override = true first (without second fp so merge runs), then import via FingerprintOnly.
    let pid = proof.proof_id.clone();
    let mut seed_w = setup_in_memory_wallet(bob_id);
    seed_w.import_proof(proof.clone(), bob_id).unwrap();
    let mut seeded = seed_w.proof_store.proofs.remove(&pid).unwrap();
    seeded.proof.fingerprints.truncate(1);
    seeded.local_override = true;
    bob_w.proof_store.proofs.insert(pid, seeded);
    bob_w.import_proof(proof, bob_id).unwrap();

    assert!(matches!(
        bob_w.voucher_store.vouchers[&lid_a].status,
        VoucherStatus::Quarantined { .. }
    ));
    assert!(matches!(
        bob_w.voucher_store.vouchers[&lid_b].status,
        VoucherStatus::Quarantined { .. }
    ));
    assert_eq!(
        bob_w
            .profile
            .l2_finalized_hops
            .get(&init_tid)
            .map_or(0, |m| m.len()),
        0,
        "#16 must revoke finalized hops on Pool-2 equivocation even under local_override"
    );
}

// ---------------------------------------------------------------------------
// #17c.2 / #17c.3 / #17c.5: DailyPay backup, sibling wipe & resolution keep
// ---------------------------------------------------------------------------
#[test]
fn w7_17c_backup_access_mode_and_restore_sibling_secondary_wipe() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-17c";
    let (mut app, orig_folder, phrase) = setup_fresh_profile(dir.path(), 91, "Alice", pw);
    app.enable_secondary_auth(pw, "246810", SecondaryScope::DailyPay)
        .unwrap();
    app.logout();

    let granted = app
        .login_with_secondary(&orig_folder, "246810", false, "dev-91".into())
        .unwrap();
    assert_eq!(granted, AccessMode::DailyPay);
    app.unlock_secondary_session("246810", 300).unwrap();
    let backup = app
        .create_differential_backup(None, BackupProtection::MnemonicOnly, None)
        .unwrap();
    let inspected = app
        .inspect_mnemonic_backup_with_unlocked_identity(&backup.encrypted_manifest_bytes, None)
        .unwrap();
    assert_eq!(inspected.manifest.profile_name, "Alice");
    let custom_err = app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword("secret"), None)
        .unwrap_err();
    assert!(matches!(
        custom_err,
        Error::App(AppError::InsufficientAccessMode { .. })
    ));
    app.logout();

    let restored = app
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: &phrase,
                passphrase: None,
                language: MnemonicLanguage::English,
            },
            pw,
            "dev-91b".into(),
        )
        .unwrap();
    assert_ne!(restored.folder_name, orig_folder);
    assert!(
        !dir.path()
            .join(&orig_folder)
            .join(".secondary_auth.json")
            .exists(),
        "#17c.2 restore_backup must wipe superseded sibling Quick-PIN file"
    );
}

#[test]
fn w7_17c5_witness_resolutions_preserved_when_promoted_to_proof_store() {
    let mut alice_w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let (std, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
    let v0 = alice_w
        .create_new_voucher(
            &ACTORS.alice.identity,
            std,
            std_hash,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
        )
        .unwrap();
    let lid = human_money_core::wallet::Wallet::calculate_local_instance_id(
        &v0,
        &ACTORS.alice.identity.user_id,
    )
    .unwrap();
    let stds = HashMap::from([(std.immutable.identity.uuid.clone(), std.clone())]);

    let mut wa = setup_in_memory_wallet(&ACTORS.alice.identity);
    wa.add_voucher_instance(lid.clone(), v0.clone(), VoucherStatus::Active);
    let ba = wa
        .execute_multi_transfer_and_bundle(
            &ACTORS.alice.identity,
            &stds,
            MultiTransferRequest::new(
                ACTORS.bob.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: lid.clone(),
                    amount_to_send: "50".into(),
                }],
            ),
            None,
        )
        .unwrap();
    let va = open_and_verify_bundle(&ACTORS.bob.identity, &ba.bundle_bytes)
        .unwrap()
        .vouchers
        .into_iter()
        .next()
        .unwrap();

    let _guard = MockTimeGuard;
    set_mock_time(Some((now_utc() + Duration::seconds(5)).to_rfc3339()));
    let mut wb = setup_in_memory_wallet(&ACTORS.alice.identity);
    wb.add_voucher_instance(lid.clone(), v0.clone(), VoucherStatus::Active);
    let bb = wb
        .execute_multi_transfer_and_bundle(
            &ACTORS.alice.identity,
            &stds,
            MultiTransferRequest::new(
                ACTORS.charlie.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "50".into(),
                }],
            ),
            None,
        )
        .unwrap();
    let vb = open_and_verify_bundle(&ACTORS.charlie.identity, &bb.bundle_bytes)
        .unwrap()
        .vouchers
        .into_iter()
        .next()
        .unwrap();

    let fp_a = create_fingerprint_for_transaction(&va.transactions[1], &va).unwrap();
    let fp_b = create_fingerprint_for_transaction(&vb.transactions[1], &vb).unwrap();
    let mut proof = create_proof_of_double_spend(
        ACTORS.alice.identity.user_id.clone(),
        v0.transactions[0].t_id.clone(),
        fp_a.ds_tag.clone(),
        vec![va.transactions[1].clone(), vb.transactions[1].clone()],
        va.valid_until.clone(),
        &ACTORS.david.identity,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fp_a, fp_b];
    resign_proof_of_double_spend(&mut proof, &ACTORS.david.identity).unwrap();
    let endorsement =
        create_and_sign_resolution_endorsement(&proof.proof_id, &ACTORS.charlie.identity, None)
            .unwrap();
    proof.resolutions = Some(vec![endorsement]);

    let mut bob_w = setup_in_memory_wallet(&ACTORS.bob.identity);
    let pid = proof.proof_id.clone();
    bob_w.witness_proof_store.insert_live_witness(proof.clone());
    assert!(bob_w.witness_proof_store.find_by_proof_id(&pid).is_some());

    // Promoting via import_proof when Bob holds one of the branches must preserve witness endorsement (#17c.5).
    bob_w.add_voucher_instance("victim-bob".into(), va, VoucherStatus::Active);
    let mut dup_without_resolutions = proof;
    dup_without_resolutions.resolutions = None;
    resign_proof_of_double_spend(&mut dup_without_resolutions, &ACTORS.david.identity).unwrap();
    bob_w
        .import_proof(dup_without_resolutions, &ACTORS.bob.identity)
        .unwrap();
    let promoted = bob_w.proof_store.proofs.get(&pid).unwrap();
    assert_eq!(promoted.proof.resolutions.as_ref().map(Vec::len), Some(1));
    assert!(bob_w.witness_proof_store.find_by_proof_id(&pid).is_none());
}
