//! Focused Fail-First Invariant Tests for Post-Fix Review Findings (`human-money-core`).
//!
//! Covers R1-F1, R1-F2, R1-F4, R1-F6, R2-1, R2-2, R2-4 (import upgrade), and R3-3.

use std::collections::{BTreeMap, HashMap};

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::MnemonicLanguage;
use human_money_core::app_service::AppService;
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::models::conflict::{
    ConflictRole, ProofOfDoubleSpend, ProofOrigin, ProofStoreEntry, TransactionFingerprint,
};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::layer2_api::{
    AnchorManifest, GenesisTicket, L2ProcessingOutcome, LockPubKey, LockReceipt, LockReceiptKind,
    QuorumCertificate, ReceiveGreenCheckout, ReceiveL2Evidence, ServerEntry,
};
use human_money_core::models::profile::{PublicProfile, UserIdentity};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks;
use human_money_core::services::conflict_manager::{
    create_proof_of_double_spend, encrypt_transaction_timestamp, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::{
    EphemeralKey, create_user_id, decode_bs58_fixed, derive_ed25519_keypair,
    derive_ephemeral_key_pair, derive_holder_ephemeral_key, get_ds_tag, get_hash,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, ExpectedHopLock, TRAP_NONE_PLACEHOLDER, build_hop_lock_entry,
    calculate_l2_payload_hash_raw, evaluate_voucher_chain_checkout, merge_quorum_certificates,
    privacy_guard_commitment, sign_root_mig_auth,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, cosign_proposal_as_cosigner,
};
use human_money_core::services::trap_manager::generate_sst_v5_proof;
use human_money_core::services::utils::{
    current_unix_timestamp_ms, parse_timestamp_ms, set_mock_time, to_canonical_json,
};
use human_money_core::storage::{AuthMethod, FileStorage};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, bound_test_key,
    setup_service_with_profile,
};
use human_money_core::wallet::instance::{VoucherInstance, VoucherStatus};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::causal::CausalOutputProof;
use humoco_proto::rotation::compute_import_union_state_hash;
use humoco_proto::{
    AnchorAuthority, CommitteeSignature, ImportAck, MigrationCert, MigrationProposal, NominatedBy,
    ProposalInitiator, derive_bucket, derive_slot, encode_quarter,
};
use rust_decimal::Decimal;
use tempfile::TempDir;

struct StrictEnvGuard {
    prev_bypass: bool,
}

impl StrictEnvGuard {
    fn run<R>(f: impl FnOnce() -> R) -> R {
        let guard = Self {
            prev_bypass: human_money_core::is_signature_bypass_active(),
        };
        human_money_core::set_signature_bypass(false);
        set_mock_time(None);
        let out = f();
        drop(guard);
        out
    }
}

impl Drop for StrictEnvGuard {
    fn drop(&mut self) {
        set_mock_time(None);
        human_money_core::set_signature_bypass(self.prev_bypass);
    }
}

fn freetaler_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn real_identity(actor: &test_utils::TestUser) -> UserIdentity {
    let (public_key, signing_key) =
        derive_ed25519_keypair(&actor.mnemonic, actor.passphrase, MnemonicLanguage::English)
            .unwrap();
    let user_id = create_user_id(&public_key).unwrap();
    UserIdentity {
        signing_key,
        public_key,
        user_id,
        mnemonic_entropy: None,
        mnemonic_language: None,
        has_bip39_passphrase: false,
    }
}

fn mk_server(idx: u8, sk: &SigningKey, nom: NominatedBy) -> ServerEntry {
    test_utils::signed_server_entry(
        format!("https://s{idx}.example/sync.php"),
        format!("https://s{idx}.example/locks"),
        sk,
        sk.verifying_key().to_bytes(),
        nom,
    )
}

#[allow(clippy::too_many_arguments)]
fn sign_receipt(
    kind: LockReceiptKind,
    sk: &SigningKey,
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
        bucket_head: [0x66; 32],
        recipient_nonce: nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

fn build_committee_with_sks(
    seed_base: u8,
    server_count: usize,
    threshold: u8,
) -> (
    Vec<SigningKey>,
    SigningKey,
    SigningKey,
    AnchorManifest,
    Vec<GenesisTicket>,
    [u8; 32],
) {
    let sks: Vec<SigningKey> = (0..server_count)
        .map(|i| SigningKey::from_bytes(&[seed_base + i as u8; 32]))
        .collect();
    let cmig = SigningKey::from_bytes(&[seed_base + 10; 32]);
    let gmig = SigningKey::from_bytes(&[seed_base + 11; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let servers = sks
        .iter()
        .enumerate()
        .map(|(i, sk)| mk_server((i + 1) as u8, sk, NominatedBy::Cosigner(0)))
        .collect();
    let manifest = AnchorManifest {
        revision: 1,
        threshold,
        servers,
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![gmig.verifying_key().to_bytes()],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    let tickets = sks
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
    (sks, cmig, gmig, manifest, tickets, anchor_id)
}

fn rotate_rev1_to_rev2(
    rev1: &AnchorManifest,
    anchor_id: [u8; 32],
    cmig: &SigningKey,
    gmig: &SigningKey,
    old_sks: &[&SigningKey],
    new_servers: Vec<ServerEntry>,
    ack_sks: &[&SigningKey],
) -> AnchorManifest {
    let retain_q = rev1.retain_until_quarter;
    let mut p = MigrationProposal {
        anchor_id,
        from_rev: 1,
        to_rev: 2,
        new_threshold: 2,
        new_servers,
        retain_until_quarter: retain_q,
        proposed_at: 1_760_000_100,
        initiator: ProposalInitiator::Creator,
        proposer_sig: [0u8; 64],
        cosigner_cosigs: vec![],
    };
    p.proposer_sig = cmig.sign(&p.core_digest().unwrap()).to_bytes();
    cosign_proposal_as_cosigner(&mut p, rev1, 0, gmig).unwrap();
    let ph = p.core_digest().unwrap();
    let empty = compute_import_union_state_hash(&anchor_id, 2, None, &Default::default()).unwrap();
    let acks: Vec<_> = ack_sks
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id,
                proposal_hash: ph,
                to_rev: 2,
                imported_state_hash: empty,
                retain_until_quarter: retain_q,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: 1_760_000_101,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let cd = MigrationCert::commit_digest(&anchor_id, &ph, 2, &empty);
    let cs = old_sks
        .iter()
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: 1_760_000_101,
            sig: sk.sign(&cd).to_bytes(),
        })
        .collect();
    assemble_migrated_manifest(rev1, &anchor_id, p, empty, acks, cs)
        .unwrap()
        .0
}

fn mint_anchored_voucher_with_guarantor(
    alice: &mut AppService,
    pw: &str,
    cmig: &SigningKey,
    manifest: &AnchorManifest,
    tickets: &[GenesisTicket],
    anchor_id: [u8; 32],
) -> (Voucher, String) {
    let standards = freetaler_map();
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    alice
        .register_l2_anchor_template(manifest.clone(), tickets.to_vec(), Some(pw))
        .unwrap();
    let voucher = alice
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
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
        &voucher,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &voucher.creation_date,
    );
    let gwallet = test_utils::setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
    let gsig_bytes = gwallet
        .create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &voucher,
            human_money_core::models::signature::DetachedSignature::new(gsig),
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    let local_id = alice
        .process_and_attach_signature(&gsig_bytes, &standards, None, Some(pw))
        .unwrap();
    let init = &voucher.transactions[0];
    let root_ds = decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
    let gen_pub =
        decode_bs58_fixed::<32>(init.sender_ephemeral_pub.as_deref().unwrap(), "gen_pub").unwrap();
    let rms = sign_root_mig_auth(
        cmig,
        &anchor_id,
        &derive_slot(&anchor_id, &root_ds),
        &gen_pub,
    );
    alice
        .register_l2_root_mig_sig(&init.t_id, rms, Some(pw))
        .unwrap();
    let stored = alice
        .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
        .unwrap();
    (stored, local_id)
}

#[allow(clippy::too_many_arguments)]
fn build_tx_and_bundle_with_causal(
    sender_identity: &UserIdentity,
    base: &Voucher,
    prior_causal: &BTreeMap<String, CausalOutputProof>,
    recipient_id: &str,
    amount: &str,
    cmig: &SigningKey,
    manifest: &AnchorManifest,
    tickets: &[GenesisTicket],
    attached_qcs: Vec<QuorumCertificate>,
) -> (Voucher, Vec<u8>, BTreeMap<String, CausalOutputProof>) {
    let nonce_bytes = bs58::decode(&base.voucher_nonce).into_vec().unwrap();
    let eph_for_tx = if base.transactions.len() == 1 {
        derive_holder_ephemeral_key(&sender_identity.signing_key, &nonce_bytes).unwrap()
    } else {
        test_utils::setup_in_memory_wallet(sender_identity)
            .rederive_secret_seed(base, sender_identity)
            .unwrap()
    };
    let eph_for_proof = eph_for_tx.clone();
    let (spent, _secrets) = base
        .create_transfer_transaction(
            &REGULAR_TEST_STANDARD.0,
            &sender_identity.user_id,
            &sender_identity.signing_key,
            eph_for_tx,
            recipient_id,
            amount,
            None,
        )
        .unwrap();
    let mut causal = prior_causal.clone();
    if base.transactions.len() == 1 {
        let (genesis_eph, _) =
            derive_ephemeral_key_pair(&sender_identity.signing_key, &nonce_bytes, "genesis")
                .unwrap();
        causal.insert(
            base.transactions[0].t_id.clone(),
            create_output_proof(base, &genesis_eph).unwrap(),
        );
    }
    let last_tid = spent.transactions.last().unwrap().t_id.clone();
    causal.insert(
        last_tid,
        create_output_proof(&spent, &eph_for_proof).unwrap(),
    );
    let anchor_id = base.layer2_anchor.unwrap();
    let init = &base.transactions[0];
    let root_ds = decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
    let gen_pub =
        decode_bs58_fixed::<32>(init.sender_ephemeral_pub.as_deref().unwrap(), "gen_pub").unwrap();
    let rms = sign_root_mig_auth(
        cmig,
        &anchor_id,
        &derive_slot(&anchor_id, &root_ds),
        &gen_pub,
    );
    let root_mig_sigs = BTreeMap::from([(init.t_id.clone(), hex::encode(rms))]);
    let bundle = create_and_encrypt_bundle_with_sync_locks(
        sender_identity,
        vec![spent.clone()],
        recipient_id,
        None,
        vec![],
        vec![],
        None,
        causal.clone(),
        BTreeMap::from([(hex::encode(anchor_id), manifest.clone())]),
        tickets.to_vec(),
        root_mig_sigs,
        attached_qcs,
        None,
        None,
    )
    .unwrap()
    .0;
    (spent, bundle, causal)
}

#[allow(clippy::too_many_arguments)]
fn build_sst_branch(
    owner_sk: &SigningKey,
    eph: &EphemeralKey,
    fork_point: &str,
    ds_tag: &str,
    recipient_id: &str,
    amount: &str,
    t_time: &str,
    is_test: bool,
) -> (Transaction, TransactionFingerprint) {
    let eph_pub_32 = eph.verifying_key().to_bytes();
    let eph_pub = bs58::encode(eph_pub_32).into_string();
    let mut tx = Transaction {
        t_id: String::new(),
        t_type: "transfer".into(),
        prev_hash: fork_point.into(),
        sender_ephemeral_pub: Some(eph_pub.clone()),
        t_time: t_time.into(),
        amount: amount.into(),
        recipient_id: recipient_id.into(),
        ..Default::default()
    };
    let t_id = get_hash(to_canonical_json(&tx).unwrap());
    let t_id_32 = decode_bs58_fixed::<32>(&t_id, "t_id").unwrap();
    let guard = privacy_guard_commitment(None);
    let trap = generate_sst_v5_proof(
        owner_sk,
        &eph.blinding_scalar().unwrap(),
        &eph.public_point().unwrap(),
        &eph.commitment_point().unwrap(),
        ds_tag,
        &t_id,
        &guard,
    )
    .unwrap();
    tx.t_id = t_id.clone();
    tx.trap_data = Some(trap.clone());
    let enc_ts = encrypt_transaction_timestamp(&tx).unwrap();
    let created_ms = parse_timestamp_ms(t_time).unwrap();
    let payload_hash = calculate_l2_payload_hash_raw(
        TRAP_NONE_PLACEHOLDER,
        ds_tag,
        &t_id_32,
        &eph_pub_32,
        &trap.commitment_c,
        &trap.trap_p,
        &trap.sigma_c,
        &trap.sigma_z_x,
        &trap.sigma_z_h,
        enc_ts,
        created_ms,
        None,
        &guard,
        is_test,
    );
    let sig = bs58::encode(eph.sign(&payload_hash).to_bytes()).into_string();
    tx.layer2_signature = Some(sig.clone());
    let fp = TransactionFingerprint {
        ds_tag: ds_tag.into(),
        t_id,
        commitment_c: trap.commitment_c,
        trap_p: trap.trap_p,
        sigma_c: trap.sigma_c,
        sigma_z_x: trap.sigma_z_x,
        sigma_z_h: trap.sigma_z_h,
        sender_ephemeral_pub: eph_pub,
        layer2_signature: sig,
        privacy_guard_hash: guard,
        layer2_voucher_id: TRAP_NONE_PLACEHOLDER.into(),
        encrypted_timestamp: enc_ts,
        created_at_ms: created_ms,
        deletable_at: "2099-01-01T00:00:00Z".into(),
        non_redeemable_test_voucher: is_test,
    };
    (tx, fp)
}

fn mint_and_sign_off_test_or_live(
    svc: &mut AppService,
    pw: &str,
    amount: &str,
    is_test: bool,
) -> (Voucher, String) {
    let uid = svc.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let voucher = svc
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
                non_redeemable_test_voucher: is_test,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let gsig = test_utils::create_guarantor_signature_with_time(
        &voucher,
        &ACTORS.male_guarantor.identity,
        "Guarantor",
        "guarantor",
        "1",
        &voucher.creation_date,
    );
    let gw = test_utils::setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
    let gsig_bytes = gw
        .create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &voucher,
            human_money_core::models::signature::DetachedSignature::new(gsig),
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    let lid = svc
        .process_and_attach_signature(&gsig_bytes, &freetaler_map(), None, Some(pw))
        .unwrap();
    let v = svc
        .with_wallet(|w| w.voucher_store.vouchers[&lid].voucher.clone())
        .unwrap();
    (v, lid)
}

#[allow(clippy::too_many_arguments)]
fn mk_qc_for_hash(
    sks: &[&SigningKey],
    anchor_id: &[u8; 32],
    retain_q: u16,
    rev: u64,
    slot: [u8; 32],
    child_lock: [u8; 32],
    entry_hash: [u8; 32],
    nonce: [u8; 32],
) -> QuorumCertificate {
    QuorumCertificate {
        slot,
        child_lock,
        receipts: sks
            .iter()
            .map(|sk| {
                sign_receipt(
                    LockReceiptKind::FirstWrite,
                    sk,
                    anchor_id,
                    retain_q,
                    rev,
                    slot,
                    child_lock,
                    entry_hash,
                    nonce,
                )
            })
            .collect(),
    }
}

fn build_signed_proof(
    offender_id: String,
    fork_point: &str,
    ds_tag: &str,
    txs: Vec<Transaction>,
    fps: Vec<TransactionFingerprint>,
    reporter: &UserIdentity,
    is_test: bool,
) -> ProofOfDoubleSpend {
    let mut proof = create_proof_of_double_spend(
        offender_id,
        fork_point.to_string(),
        ds_tag.to_string(),
        txs,
        "2099-01-01T00:00:00Z".into(),
        reporter,
        is_test,
    )
    .unwrap();
    proof.fingerprints = fps;
    resign_proof_of_double_spend(&mut proof, reporter).unwrap();
    proof
}

fn mk_sixteen_branch_proof(
    owner: &UserIdentity,
    reporter: &UserIdentity,
    fork_point: &str,
    ds_tag: &str,
) -> ProofOfDoubleSpend {
    let eph = bound_test_key(&owner.signing_key);
    let mut txs = Vec::new();
    let mut fps = Vec::new();
    for i in 0..16u8 {
        let (tx, fp) = build_sst_branch(
            &owner.signing_key,
            &eph,
            fork_point,
            ds_tag,
            &reporter.user_id,
            "10.00",
            &format!("2026-06-01T10:{:02}:00Z", i + 1),
            false,
        );
        txs.push(tx);
        fps.push(fp);
    }
    build_signed_proof(
        owner.user_id.clone(),
        fork_point,
        ds_tag,
        txs,
        fps,
        reporter,
        false,
    )
}

#[test]
fn f1_equivocating_bundle_qc_against_profile_qc_quarantines_checkout_and_blocks_active_commit() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-f1";
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let (sks, cmig, _, manifest, tickets, anchor_id) = build_committee_with_sks(11, 3, 2);
        let retain_q = manifest.retain_until_quarter;
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice, pw, &cmig, &manifest, &tickets, anchor_id,
        );

        let alice_real = real_identity(&ACTORS.alice);
        let mid_real = real_identity(&ACTORS.charlie);
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let (v1, _, causal1) = build_tx_and_bundle_with_causal(
            &alice_real,
            &v0,
            &BTreeMap::new(),
            &mid_real.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let e1 = build_hop_lock_entry(&v1, 1, &causal1, None, 0).unwrap();
        let qc1_good = mk_qc_for_hash(
            &[&sks[0], &sks[1]],
            &anchor_id,
            retain_q,
            1,
            e1.slot,
            e1.child_lock,
            e1.entry_hash().unwrap(),
            [0x11; 32],
        );
        let qc1_evil = mk_qc_for_hash(
            &[&sks[0], &sks[1]],
            &anchor_id,
            retain_q,
            1,
            e1.slot,
            e1.child_lock,
            [0xEE; 32],
            [0x11; 32],
        );

        bob.register_l2_anchor_template(manifest.clone(), tickets.clone(), Some(pw))
            .unwrap();
        bob.record_l2_quorum_certificates(&v0.transactions[0].t_id, vec![qc1_good], Some(pw))
            .unwrap();
        let (_, bundle_evil, _) = build_tx_and_bundle_with_causal(
            &mid_real,
            &v1,
            &causal1,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![qc1_evil],
        );

        let (ctx, _) = bob
            .prepare_checkout_requests(
                "p-f1",
                &bundle_evil,
                0,
                current_unix_timestamp_ms(),
                &HashMap::new(),
                Some(pw),
            )
            .unwrap();
        let hop2_only: Vec<LockReceipt> = sks[1..3]
            .iter()
            .map(|sk| {
                sign_receipt(
                    LockReceiptKind::FirstWrite,
                    sk,
                    &anchor_id,
                    retain_q,
                    1,
                    ctx.target_slot,
                    ctx.target_child_lock,
                    ctx.target_entry_hash,
                    ctx.recipient_nonce,
                )
            })
            .collect();
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];

        let err = bob
            .complete_checkout_purchase(
                "p-f1",
                &bundle_evil,
                &hop2_only,
                &[],
                &trusted,
                &[],
                &gids,
                &freetaler_map(),
                current_unix_timestamp_ms() + 10,
                Some(pw),
            )
            .expect_err("R1-F1: equivocating bundle QC vs cached profile QC must fail checkout");
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
            ),
            "expected SecurityViolation on equivocation, got {err:?}"
        );
        bob.with_wallet(|w| assert!(w.voucher_store.vouchers.is_empty()))
            .unwrap();
    });
}

#[test]
fn f2_cross_revision_conflicting_qcs_rejected_in_merge_and_checkout() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-f2";
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (sks1, cmig, gmig, rev1, tickets1, anchor_id) = build_committee_with_sks(21, 2, 2);
        let (s3, s4) = (
            SigningKey::from_bytes(&[23; 32]),
            SigningKey::from_bytes(&[24; 32]),
        );
        let retain_q = rev1.retain_until_quarter;
        let rev2 = rotate_rev1_to_rev2(
            &rev1,
            anchor_id,
            &cmig,
            &gmig,
            &[&sks1[0], &sks1[1]],
            vec![
                mk_server(3, &s3, NominatedBy::Cosigner(0)),
                mk_server(4, &s4, NominatedBy::Cosigner(0)),
            ],
            &[&s3, &s4],
        );
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice, pw, &cmig, &rev1, &tickets1, anchor_id,
        );
        let (alice_real, mid_real, bob_id) = (
            real_identity(&ACTORS.alice),
            real_identity(&ACTORS.charlie),
            real_identity(&ACTORS.bob).user_id.clone(),
        );
        let (v1, _, causal1) = build_tx_and_bundle_with_causal(
            &alice_real,
            &v0,
            &BTreeMap::new(),
            &mid_real.user_id,
            "100.00",
            &cmig,
            &rev2,
            &[],
            vec![],
        );
        let (v2, _, causal2) = build_tx_and_bundle_with_causal(
            &mid_real,
            &v1,
            &causal1,
            &bob_id,
            "100.00",
            &cmig,
            &rev2,
            &[],
            vec![],
        );

        let init = &v0.transactions[0];
        let rms = sign_root_mig_auth(
            &cmig,
            &anchor_id,
            &derive_slot(
                &anchor_id,
                &decode_bs58_fixed::<32>(&init.t_id, "init").unwrap(),
            ),
            &decode_bs58_fixed::<32>(init.sender_ephemeral_pub.as_deref().unwrap(), "gen").unwrap(),
        );
        let (e0, e1, e2) = (
            build_hop_lock_entry(&v2, 0, &causal2, Some(rms), 0).unwrap(),
            build_hop_lock_entry(&v2, 1, &causal2, None, 0).unwrap(),
            build_hop_lock_entry(&v2, 2, &causal2, None, 0).unwrap(),
        );
        let nonce = [0x22; 32];
        let (r1_a1, r1_a2) = (
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks1[0],
                &anchor_id,
                retain_q,
                1,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks1[1],
                &anchor_id,
                retain_q,
                1,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
        );
        let (r2_b3, r2_b4) = (
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &s3,
                &anchor_id,
                retain_q,
                2,
                e1.slot,
                [0x99; 32],
                [0x88; 32],
                nonce,
            ),
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &s4,
                &anchor_id,
                retain_q,
                2,
                e1.slot,
                [0x99; 32],
                [0x88; 32],
                nonce,
            ),
        );

        let mut target = Vec::new();
        let merge_err = merge_quorum_certificates(
            &mut target,
            &[r1_a1.clone(), r1_a2.clone(), r2_b3.clone(), r2_b4.clone()],
            &rev2,
            &anchor_id,
            None,
            10,
        )
        .expect_err("R1-F2: merge_quorum_certificates must reject cross-revision competing QCs");
        assert!(matches!(
            merge_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
        ));

        let mut receipts = vec![
            r1_a1,
            r1_a2,
            r2_b3,
            r2_b4,
            sign_receipt(
                LockReceiptKind::ConflictSeen,
                &s3,
                &anchor_id,
                retain_q,
                2,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
        ];
        for e in [&e0, &e2] {
            let eh = e.entry_hash().unwrap();
            receipts.push(sign_receipt(
                LockReceiptKind::FirstWrite,
                &s3,
                &anchor_id,
                retain_q,
                2,
                e.slot,
                e.child_lock,
                eh,
                nonce,
            ));
            receipts.push(sign_receipt(
                LockReceiptKind::FirstWrite,
                &s4,
                &anchor_id,
                retain_q,
                2,
                e.slot,
                e.child_lock,
                eh,
                nonce,
            ));
        }
        let trusted = [
            sks1[0].verifying_key().to_bytes(),
            sks1[1].verifying_key().to_bytes(),
            s3.verifying_key().to_bytes(),
            s4.verifying_key().to_bytes(),
        ];
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let policy = CheckoutTrustPolicy {
            merchant_id: &bob_id,
            base_trusted_keys: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &gids,
        };
        let expected_hops = vec![
            ExpectedHopLock {
                slot: e0.slot,
                child_lock: e0.child_lock,
                expected_entry_hash: e0.entry_hash().unwrap(),
            },
            ExpectedHopLock {
                slot: e1.slot,
                child_lock: e1.child_lock,
                expected_entry_hash: e1.entry_hash().unwrap(),
            },
            ExpectedHopLock {
                slot: e2.slot,
                child_lock: e2.child_lock,
                expected_entry_hash: e2.entry_hash().unwrap(),
            },
        ];
        let outcome = evaluate_voucher_chain_checkout(
            &v2,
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
            "expected Quarantined checkout, got {outcome:?}"
        );

        // 3. Even WITHOUT ConflictSeen receipt, Rev-1 QC(rival) + Rev-2 QC(e1) must quarantine checkout via has_cross_revision_quorum_conflict!
        let mut cross_no_cs = vec![
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks1[0],
                &anchor_id,
                retain_q,
                1,
                e1.slot,
                [0x99; 32],
                [0x88; 32],
                nonce,
            ),
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks1[1],
                &anchor_id,
                retain_q,
                1,
                e1.slot,
                [0x99; 32],
                [0x88; 32],
                nonce,
            ),
        ];
        for e in [&e0, &e1, &e2] {
            let eh = e.entry_hash().unwrap();
            cross_no_cs.push(sign_receipt(
                LockReceiptKind::FirstWrite,
                &s3,
                &anchor_id,
                retain_q,
                2,
                e.slot,
                e.child_lock,
                eh,
                nonce,
            ));
            cross_no_cs.push(sign_receipt(
                LockReceiptKind::FirstWrite,
                &s4,
                &anchor_id,
                retain_q,
                2,
                e.slot,
                e.child_lock,
                eh,
                nonce,
            ));
        }
        let outcome_no_cs = evaluate_voucher_chain_checkout(
            &v2,
            &rev2,
            &expected_hops,
            None,
            &nonce,
            &cross_no_cs,
            &[],
            policy,
        );
        assert!(
            matches!(outcome_no_cs, L2ProcessingOutcome::Quarantined { .. }),
            "expected Quarantined checkout on Rev1 rival vs Rev2 active even without ConflictSeen, got {outcome_no_cs:?}"
        );

        // 4. Positive baseline: identical (child_lock, entry_hash) across Rev 1 & Rev 2 stays Confirmed (proves has_cross_revision_quorum_conflict != true).
        let mut clean_cross = vec![
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks1[0],
                &anchor_id,
                retain_q,
                1,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks1[1],
                &anchor_id,
                retain_q,
                1,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
        ];
        clean_cross.extend(cross_no_cs.into_iter().skip(2));
        let ok_outcome = evaluate_voucher_chain_checkout(
            &v2,
            &rev2,
            &expected_hops,
            None,
            &nonce,
            &clean_cross,
            &[],
            policy,
        );
        assert!(
            matches!(ok_outcome, L2ProcessingOutcome::Confirmed { .. }),
            "identical cross-revision QCs must stay Confirmed, got {ok_outcome:?}"
        );
    });
}

#[test]
fn f4_l2_intent_receipts_never_suppress_ancestor_conflict_via_unverified_pool1_qc() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-f4";
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let (sks, cmig, _, manifest, tickets, anchor_id) = build_committee_with_sks(31, 2, 2);
        let retain_q = manifest.retain_until_quarter;
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice, pw, &cmig, &manifest, &tickets, anchor_id,
        );
        let (alice_real, bob_real, charlie_id) = (
            real_identity(&ACTORS.alice),
            real_identity(&ACTORS.bob),
            real_identity(&ACTORS.charlie).user_id.clone(),
        );

        let (_, bundle_ab, _) = build_tx_and_bundle_with_causal(
            &alice_real,
            &v0,
            &BTreeMap::new(),
            &bob_real.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let opened = human_money_core::services::bundle_processor::open_and_verify_bundle(
            &bob_real, &bundle_ab,
        )
        .unwrap();
        let v1_ab = opened.vouchers[0].clone();
        let e1_ab = build_hop_lock_entry(&v1_ab, 1, &opened.causal_outputs, None, 0).unwrap();
        let qc1_ab = mk_qc_for_hash(
            &[&sks[0], &sks[1]],
            &anchor_id,
            retain_q,
            1,
            e1_ab.slot,
            e1_ab.child_lock,
            e1_ab.entry_hash().unwrap(),
            [0x41; 32],
        );
        let bob_lid = bob
            .receive_bundle(&bundle_ab, &freetaler_map(), None, Some(pw), false)
            .unwrap()
            .involved_vouchers[0]
            .clone();
        bob.record_l2_quorum_certificates(&v0.transactions[0].t_id, vec![qc1_ab], Some(pw))
            .unwrap();
        bob.with_wallet(|w| {
            assert!(
                !w.profile
                    .l2_finalized_hops
                    .contains_key(&v0.transactions[0].t_id)
            )
        })
        .unwrap();

        let send_res = bob
            .create_transfer_bundle_with_l2_intents(
                MultiTransferRequest::new(
                    charlie_id,
                    vec![SourceTransfer {
                        local_instance_id: bob_lid.clone(),
                        amount_to_send: "100.00".into(),
                    }],
                ),
                &freetaler_map(),
                None,
                Some(pw),
                0,
            )
            .unwrap();
        assert!(!send_res.bundle_bytes.is_empty());
        let nonce = [0x99; 32];

        let (v1_rival, _, causal_rival) = build_tx_and_bundle_with_causal(
            &alice_real,
            &v0,
            &BTreeMap::new(),
            &real_identity(&ACTORS.david).user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let comp_rival = build_hop_lock_entry(&v1_rival, 1, &causal_rival, None, 0).unwrap();
        let e2 = bob
            .pending_l2_send_intent(&bob_lid)
            .unwrap()
            .entries
            .last()
            .unwrap()
            .clone();

        let receipts = vec![
            sign_receipt(
                LockReceiptKind::ConflictSeen,
                &sks[0],
                &anchor_id,
                retain_q,
                1,
                comp_rival.slot,
                comp_rival.child_lock,
                comp_rival.entry_hash().unwrap(),
                nonce,
            ),
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks[0],
                &anchor_id,
                retain_q,
                1,
                e2.slot,
                e2.child_lock,
                e2.entry_hash().unwrap(),
                nonce,
            ),
            sign_receipt(
                LockReceiptKind::FirstWrite,
                &sks[1],
                &anchor_id,
                retain_q,
                1,
                e2.slot,
                e2.child_lock,
                e2.entry_hash().unwrap(),
                nonce,
            ),
        ];
        let (term, _) = bob
            .record_intent_server_receipts(
                &bob_lid,
                &nonce,
                &receipts,
                &[comp_rival],
                current_unix_timestamp_ms(),
                Some(pw),
            )
            .unwrap();
        assert!(
            matches!(term, Some(IntentTerminalResolution::Conflicted { .. })),
            "R1-F4: Pool-1 QC must not hide ancestor conflict, got {term:?}"
        );
        bob.with_wallet(|w| {
            let has_rival = w
                .gossip_cache
                .foreign_traces
                .iter()
                .any(|f| f.t_id == v1_rival.transactions[1].t_id);
            assert!(
                has_rival,
                "conflicting ancestor fingerprint must be recorded in gossip_cache when Pool-1 QC is ignored"
            );
        })
        .unwrap();
    });
}

#[test]
fn f6_receive_bundle_with_companions_propagates_manifest_conflict_error() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-f6";
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let (sks1, cmig, gmig, rev1, tickets1, anchor_id) = build_committee_with_sks(41, 2, 2);
        let (s3a, s3b) = (
            SigningKey::from_bytes(&[43; 32]),
            SigningKey::from_bytes(&[44; 32]),
        );
        let retain_q = rev1.retain_until_quarter;
        let rev2_a = rotate_rev1_to_rev2(
            &rev1,
            anchor_id,
            &cmig,
            &gmig,
            &[&sks1[0], &sks1[1]],
            vec![
                rev1.servers[0].clone(),
                rev1.servers[1].clone(),
                mk_server(3, &s3a, NominatedBy::Cosigner(0)),
            ],
            &[&sks1[0], &sks1[1], &s3a],
        );
        let rev2_b = rotate_rev1_to_rev2(
            &rev1,
            anchor_id,
            &cmig,
            &gmig,
            &[&sks1[0], &sks1[1]],
            vec![
                rev1.servers[0].clone(),
                rev1.servers[1].clone(),
                mk_server(4, &s3b, NominatedBy::Cosigner(0)),
            ],
            &[&sks1[0], &sks1[1], &s3b],
        );

        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice, pw, &cmig, &rev1, &tickets1, anchor_id,
        );
        let (alice_real, bob_id) = (
            real_identity(&ACTORS.alice),
            real_identity(&ACTORS.bob).user_id.clone(),
        );
        bob.register_l2_anchor_template(rev1.clone(), tickets1.clone(), Some(pw))
            .unwrap();
        bob.get_wallet_mut()
            .unwrap()
            .profile
            .l2_anchor_manifests
            .insert(hex::encode(anchor_id), rev2_a);
        bob.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

        let (v1, bundle_rev1, causal1) = build_tx_and_bundle_with_causal(
            &alice_real,
            &v0,
            &BTreeMap::new(),
            &bob_id,
            "100.00",
            &cmig,
            &rev1,
            &tickets1,
            vec![],
        );
        let rms = sign_root_mig_auth(
            &cmig,
            &anchor_id,
            &derive_slot(
                &anchor_id,
                &decode_bs58_fixed::<32>(&v0.transactions[0].t_id, "init").unwrap(),
            ),
            &decode_bs58_fixed::<32>(
                v0.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
                "gen",
            )
            .unwrap(),
        );
        let (e0, e1) = (
            build_hop_lock_entry(&v1, 0, &causal1, Some(rms), 0).unwrap(),
            build_hop_lock_entry(&v1, 1, &causal1, None, 0).unwrap(),
        );
        let nonce = [0x66; 32];
        let rcpts: Vec<LockReceipt> = [&e0, &e1]
            .iter()
            .flat_map(|e| {
                let eh = e.entry_hash().unwrap();
                [&sks1[0], &sks1[1]].into_iter().map(move |sk| {
                    sign_receipt(
                        LockReceiptKind::FirstWrite,
                        sk,
                        &anchor_id,
                        retain_q,
                        2,
                        e.slot,
                        e.child_lock,
                        eh,
                        nonce,
                    )
                })
            })
            .collect();
        let trusted: Vec<LockPubKey> = rev2_b.servers.iter().map(|s| s.lock_pub).collect();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let gc = ReceiveGreenCheckout {
            voucher_init_t_id: &v0.transactions[0].t_id,
            voucher_tip_t_id: &v1.transactions.last().unwrap().t_id,
            manifest: &rev2_b,
            expected_recipient_nonce: &nonce,
            receipts: &rcpts,
            base_trusted_servers: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &gids,
            extra_excluded_pubs: &[],
        };
        let ev = ReceiveL2Evidence {
            green_checkouts: &[gc],
            ..Default::default()
        };
        let err = bob
            .receive_bundle_with_companions(
                &bundle_rev1,
                &freetaler_map(),
                None,
                Some(pw),
                true,
                Some(&ev),
                |_, _| Ok(vec![]),
            )
            .expect_err("R1-F6: conflicting manifest propagation must fail closed");
        assert!(
            matches!(err, VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg)) if msg.contains("Conflicting AnchorManifest")),
            "got {err:?}"
        );
    });
}

#[test]
fn r2_1_gate4_rejects_cross_realm_test_proof_colliding_with_live_ds_tag_despite_test_decoy() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-r2-1";
        let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let (bob_id, alice_id, charlie_id) = (
            real_identity(&ACTORS.bob),
            real_identity(&ACTORS.alice),
            real_identity(&ACTORS.charlie),
        );
        let (live_v, live_lid) = mint_and_sign_off_test_or_live(&mut bob, pw, "40.00", false);

        let nonce_bytes = bs58::decode(&live_v.voucher_nonce).into_vec().unwrap();
        let bob_eph = derive_holder_ephemeral_key(&bob_id.signing_key, &nonce_bytes).unwrap();
        let bob_eph_pub = bs58::encode(bob_eph.verifying_key().to_bytes()).into_string();
        let live_ds = get_ds_tag(&live_v.transactions[0].t_id, &bob_eph_pub).unwrap();
        let (tx_live_legit, _) = build_sst_branch(
            &bob_id.signing_key,
            &bob_eph,
            &live_v.transactions[0].t_id,
            &live_ds,
            &alice_id.user_id,
            "40.00",
            "2026-06-01T10:00:00Z",
            false,
        );
        let (tx_test_a, fp_test_a) = build_sst_branch(
            &bob_id.signing_key,
            &bob_eph,
            &live_v.transactions[0].t_id,
            &live_ds,
            &charlie_id.user_id,
            "40.00",
            "2026-06-01T10:01:00Z",
            true,
        );
        let (tx_test_b, fp_test_b) = build_sst_branch(
            &bob_id.signing_key,
            &bob_eph,
            &live_v.transactions[0].t_id,
            &live_ds,
            &ACTORS.david.user_id,
            "40.00",
            "2026-06-01T10:02:00Z",
            true,
        );
        let proof = build_signed_proof(
            bob_id.user_id.clone(),
            &live_v.transactions[0].t_id,
            &live_ds,
            vec![tx_test_a.clone(), tx_test_b],
            vec![fp_test_a, fp_test_b],
            &alice_id,
            true,
        );

        bob.with_wallet(|_| ()).unwrap();
        let w = bob.get_wallet_mut().unwrap();
        w.voucher_store
            .vouchers
            .get_mut(&live_lid)
            .unwrap()
            .voucher
            .transactions
            .push(tx_live_legit);
        let mut decoy_v = live_v;
        decoy_v.non_redeemable_test_voucher = true;
        decoy_v.voucher_id = "decoy-test-vid".into();
        decoy_v.transactions.push(tx_test_a);
        w.voucher_store.vouchers.insert(
            "unsolicited-test-id".into(),
            VoucherInstance {
                local_instance_id: "unsolicited-test-id".into(),
                voucher: decoy_v,
                status: VoucherStatus::Quarantined {
                    reason: "unsolicited".into(),
                    conflict_tx_id: None,
                },
            },
        );

        let err = w.import_proof_with_priority(proof, |_| false, &bob_id)
            .expect_err("R2-1: cross-realm Test proof colliding with local Live ds_tag must be rejected despite Test decoy");
        assert!(
            matches!(err, VoucherCoreError::ProofImport(_)),
            "got {err:?}"
        );
        assert!(w.proof_store.proofs.is_empty());
    });
}

#[test]
fn r2_2_unsolicited_test_voucher_does_not_brick_live_prepare_transfer() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-r2-2";
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (_live_v, live_lid) = mint_and_sign_off_test_or_live(&mut alice, pw, "30.00", false);
        let (_test_v, _test_lid) = mint_and_sign_off_test_or_live(&mut alice, pw, "30.00", true);
        let bob_id = real_identity(&ACTORS.bob).user_id.clone();

        let err = alice
            .prepare_transfer_with_wot("60.00", None, &bob_id, None)
            .expect_err(
                "R2-2: unsolicited Test voucher must not mix into default Live coin selection",
            );
        assert!(
            matches!(err, VoucherCoreError::InsufficientFunds { .. }),
            "got {err:?}"
        );

        let ok_live = alice.prepare_transfer("30.00", None, &bob_id).unwrap();
        assert_eq!(ok_live.selected.len(), 1);
        assert_eq!(ok_live.selected[0].local_instance_id, live_lid);

        let mixed = alice
            .with_wallet_and_identity(|w, id| {
                human_money_core::wallet::coin_selection::prepare_transfer_with_rules(
                    w,
                    id,
                    Decimal::from(60),
                    None,
                    None,
                    &bob_id,
                    None,
                    None,
                    None,
                )
            })
            .unwrap()
            .expect_err("explicit None filter across mixed realms must fail closed");
        assert!(matches!(
            mixed,
            VoucherCoreError::Validation(
                ValidationError::MixedTestAndLiveVouchersInBundleForbidden
            )
        ));
    });
}

#[test]
fn r2_4_import_double_spend_proof_upgrades_gossip_witness_to_imported() {
    StrictEnvGuard::run(|| {
        let mut w = test_utils::setup_in_memory_wallet(&real_identity(&ACTORS.alice));
        let (owner, reporter) = (real_identity(&ACTORS.bob), real_identity(&ACTORS.charlie));
        let fork_point = bs58::encode([1u8; 32]).into_string();
        let eph = bound_test_key(&owner.signing_key);
        let eph_pub = bs58::encode(eph.verifying_key().to_bytes()).into_string();
        let ds_tag = get_ds_tag(&fork_point, &eph_pub).unwrap();
        let base_proof = mk_sixteen_branch_proof(&owner, &reporter, &fork_point, &ds_tag);
        let proof_id = base_proof.proof_id.clone();

        w.proof_store.proofs.insert(
            proof_id.clone(),
            ProofStoreEntry {
                proof: base_proof.clone(),
                local_override: false,
                local_note: None,
                conflict_role: ConflictRole::Witness,
                origin: ProofOrigin::Local,
            },
        );

        let (tx_new, fp_new) = build_sst_branch(
            &owner.signing_key,
            &eph,
            &fork_point,
            &ds_tag,
            &ACTORS.david.user_id,
            "10.00",
            "2026-06-01T11:00:00Z",
            false,
        );
        let up_proof = build_signed_proof(
            owner.user_id.clone(),
            &fork_point,
            &ds_tag,
            vec![base_proof.conflicting_transactions[0].clone(), tx_new],
            vec![base_proof.fingerprints[0].clone(), fp_new],
            &reporter,
            false,
        );
        let outcome = w
            .import_proof_with_priority(up_proof, |_| false, &real_identity(&ACTORS.alice))
            .unwrap();
        assert!(outcome.already_known);
        assert!(matches!(
            w.proof_store.proofs[&proof_id].origin,
            ProofOrigin::Local
        ));
    });
}

#[test]
fn r3_3_pin_backup_seal_hash_is_idempotent_no_reencryption_churn() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-r3-3";
        let (mut app, folder) = setup_service_with_profile(dir.path(), &ACTORS.alice, "A", pw);
        let storage = FileStorage::new(dir.path().join(&folder.folder_name));
        let current_hash = storage
            .load_seal(&AuthMethod::Password(pw))
            .unwrap()
            .unwrap()
            .seal
            .compute_hash()
            .unwrap();

        app.pin_backup_seal_hash(&current_hash, Some(pw)).unwrap();
        let seal_path = dir.path().join(&folder.folder_name).join("seal.enc");
        let bytes_after_first_pin = std::fs::read(&seal_path).unwrap();

        app.pin_backup_seal_hash(&current_hash, Some(pw)).unwrap();
        let bytes_after_second_pin = std::fs::read(&seal_path).unwrap();

        assert_eq!(
            bytes_after_first_pin, bytes_after_second_pin,
            "R3-3: repeated pin of same hash must be a no-op without re-encrypting seal.enc"
        );
        let rec = storage
            .load_seal(&AuthMethod::Password(pw))
            .unwrap()
            .unwrap();
        assert_eq!(
            rec.pinned_backup_hashes
                .iter()
                .filter(|h| *h == &current_hash)
                .count(),
            1
        );
    });
}
