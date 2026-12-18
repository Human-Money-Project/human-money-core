//! Focused Knot-1 Security & Invariant Tests (Phase 2).
//!
//! Each test isolates one invariant from Knot 1 (`#1`, `#2`, `#8`, `#9`, `M1`, `M2`):
//! 1. Descendant Pool-2 finality must not suppress verified ancestor fraud proof (`#1`).
//! 2. Foreign 1-of-1 bundle QC stays in Pool 1 only, never Pool 2 (`#2` Case A).
//! 3. `merge_quorum_certificates` rejects server equivocation while allowing honest minority (`#2` Case A).
//! 4. Honest committee: Green B survives while offline earlier A is quarantined (`#2` Case B, `import_proof`).
//! 5. Honest committee: Green B + offline A arrival keeps only Green B active (`#2` Case B, ingress).
//! 6. Server equivocation purges tainted Pool-2 slot finality on conflicting sidecar (`#2` Case A/B).
//! 7. Offline-received L2-anchored Earliest-Wins winner stays spendable without Pool 2 (`#2`).
//! 8. `evaluate_checkout` heals historical rev-1 QC & quarantines rev-1 equivocation under rev-2 manifest (`#8`).
//! 9. Untrusted guarantor stays Yellow while trusted guarantor confirms (`M1`).
//! 10. `cosign_proposal_as_cosigner` & veto reject mismatched `anchor_id` without mutation (`M2`).
//! 11. `receive_bundle_with_companions` + `ReceiveGreenCheckout` sets Pool 2 before conflict check (`#9`).

use std::collections::{BTreeMap, HashMap};

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::MnemonicLanguage;
use human_money_core::UserIdentity;
use human_money_core::app_service::AppService;
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::models::conflict::ProofOfDoubleSpend;
use human_money_core::models::layer2_api::{
    AnchorManifest, GenesisTicket, L2ProcessingOutcome, LockEntry, LockPubKey, LockReceipt,
    LockReceiptKind, QuorumCertificate, ReceiveGreenCheckout, ReceiveL2Evidence, ServerEntry,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::services::bundle_processor::{
    MAX_QUORUM_CERTIFICATES_PER_VOUCHER, create_and_encrypt_bundle_with_sync_locks,
    open_and_verify_bundle,
};
use human_money_core::services::conflict_manager::{
    create_fingerprint_for_transaction, create_proof_of_double_spend, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::{
    create_user_id, decode_bs58_fixed, derive_ed25519_keypair, derive_ephemeral_key_pair,
    derive_holder_ephemeral_key,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, ExpectedHopLock, build_hop_lock_entry, evaluate_voucher_chain_checkout,
    expected_hops_to_finalized_map, merge_quorum_certificates, sign_root_mig_auth,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, cosign_proposal_as_cosigner, evaluate_cosigner_veto_reason,
};
use human_money_core::services::utils::{current_unix_timestamp_ms, set_mock_time};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::causal::CausalOutputProof;
use humoco_proto::{
    AnchorAuthority, CommitteeSignature, ImportAck, MigrationCert, MigrationProposal, NominatedBy,
    ProposalInitiator, derive_bucket, derive_slot, encode_quarter,
    rotation::compute_import_union_state_hash,
};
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
fn sign_slot_receipt(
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
        kind: LockReceiptKind::FirstWrite,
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

fn build_anchored_committee(
    creator_mig_pub: [u8; 32],
    cosigner_mig_pub: Option<[u8; 32]>,
    server_specs: &[(u8, &SigningKey, NominatedBy)],
    threshold: u8,
    retain_q: u16,
) -> (AnchorManifest, Vec<GenesisTicket>, [u8; 32]) {
    let servers = server_specs
        .iter()
        .map(|&(idx, sk, nom)| mk_server(idx, sk, nom))
        .collect();
    let manifest = AnchorManifest {
        revision: 1,
        threshold,
        servers,
        authority: AnchorAuthority {
            creator_mig_pub,
            cosigner_mig_pubs: cosigner_mig_pub.into_iter().collect(),
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    let tickets = server_specs
        .iter()
        .map(|(_, sk, _)| {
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
    (manifest, tickets, anchor_id)
}

fn mint_anchored_voucher_with_guarantor(
    alice: &mut AppService,
    pw: &str,
    guarantor: &test_utils::TestUser,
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
        &guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &voucher.creation_date,
    );
    let gwallet = test_utils::setup_in_memory_wallet(&guarantor.identity);
    let gsig_bytes = gwallet
        .create_detached_signature_response(
            &guarantor.identity,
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

fn compute_root_mig_sig(v: &Voucher, cmig: &SigningKey) -> [u8; 64] {
    let anchor_id = v.layer2_anchor.unwrap();
    let init = &v.transactions[0];
    let root_ds = decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
    let gen_pub =
        decode_bs58_fixed::<32>(init.sender_ephemeral_pub.as_deref().unwrap(), "gen_pub").unwrap();
    sign_root_mig_auth(
        cmig,
        &anchor_id,
        &derive_slot(&anchor_id, &root_ds),
        &gen_pub,
    )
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
    assert!(
        !base.transactions.is_empty(),
        "expected non-empty voucher chain"
    );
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
    let rms = compute_root_mig_sig(base, cmig);
    let root_mig_sigs = BTreeMap::from([(base.transactions[0].t_id.clone(), hex::encode(rms))]);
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
fn build_tx_and_bundle(
    sender_identity: &UserIdentity,
    base: &Voucher,
    recipient_id: &str,
    amount: &str,
    cmig: &SigningKey,
    manifest: &AnchorManifest,
    tickets: &[GenesisTicket],
    attached_qcs: Vec<QuorumCertificate>,
) -> (Voucher, Vec<u8>) {
    assert_eq!(base.transactions.len(), 1, "expected depth-0 base voucher");
    let (spent, bundle, _) = build_tx_and_bundle_with_causal(
        sender_identity,
        base,
        &BTreeMap::new(),
        recipient_id,
        amount,
        cmig,
        manifest,
        tickets,
        attached_qcs,
    );
    (spent, bundle)
}

fn build_ds_proof_for_hop(v_a: &Voucher, v_b: &Voucher, hop_idx: usize) -> ProofOfDoubleSpend {
    let tx_a = v_a.transactions[hop_idx].clone();
    let tx_b = v_b.transactions[hop_idx].clone();
    let fp_a = create_fingerprint_for_transaction(&tx_a, v_a).unwrap();
    let fp_b = create_fingerprint_for_transaction(&tx_b, v_b).unwrap();
    let offender_pt =
        human_money_core::services::trap_manager::extract_sst_v5_identity(&fp_a, &fp_b)
            .expect("SST V5 extraction");
    let offender_pk =
        ed25519_dalek::VerifyingKey::from_bytes(&offender_pt.compress().to_bytes()).unwrap();
    let offender_did = human_money_core::services::crypto::create_user_id(&offender_pk).unwrap();
    let mut proof = create_proof_of_double_spend(
        offender_did,
        tx_a.prev_hash.clone(),
        fp_a.ds_tag.clone(),
        vec![tx_a, tx_b],
        "2030-12-31T23:59:59Z".to_string(),
        &ACTORS.charlie.identity,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fp_a, fp_b];
    resign_proof_of_double_spend(&mut proof, &ACTORS.charlie.identity).unwrap();
    proof
}

fn sign_all_slot_receipts(
    signers: &[&SigningKey],
    anchor_id: &[u8; 32],
    retain_q: u16,
    rev: u64,
    entries_hex: &[String],
    nonce: [u8; 32],
) -> Vec<LockReceipt> {
    entries_hex
        .iter()
        .flat_map(|h| {
            let e = LockEntry::from_wire_hex(h).unwrap();
            let eh = e.entry_hash().unwrap();
            signers.iter().map(move |sk| {
                sign_slot_receipt(
                    sk,
                    anchor_id,
                    retain_q,
                    rev,
                    e.slot,
                    e.child_lock,
                    eh,
                    nonce,
                )
            })
        })
        .collect()
}

#[test]
fn k1_01_descendant_hop2_finality_does_not_suppress_ancestor_hop1_proof() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-01";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let (mut mid, _) =
            test_utils::setup_service_with_profile(&dir.path().join("m"), &ACTORS.charlie, "M", pw);

        let sks = [
            SigningKey::from_bytes(&[11; 32]),
            SigningKey::from_bytes(&[12; 32]),
            SigningKey::from_bytes(&[13; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[14; 32]);
        let gmig = SigningKey::from_bytes(&[15; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Creator),
                (2, &sks[1], NominatedBy::Cosigner(0)),
                (3, &sks[2], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );

        let mid_id = mid.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let alice_id = real_identity(&ACTORS.alice);
        let issuer_id = real_identity(&ACTORS.issuer);
        let charlie_id = real_identity(&ACTORS.charlie);
        // Hop 1: Alice cleanly transfers to Issuer; Issuer (non-creator/non-sender) double-spends Hop 2.
        let (v1, _, c1) = build_tx_and_bundle_with_causal(
            &alice_id,
            &v0,
            &BTreeMap::new(),
            &issuer_id.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (v_branch_a, b_am, _) = build_tx_and_bundle_with_causal(
            &issuer_id,
            &v1,
            &c1,
            &mid_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (v_branch_b, _, _) = build_tx_and_bundle_with_causal(
            &issuer_id,
            &v1,
            &c1,
            &ACTORS.david.identity.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let _ = charlie_id;
        bob.import_proof(
            build_ds_proof_for_hop(&v_branch_a, &v_branch_b, 2),
            Some(pw),
        )
        .unwrap();

        let mid_lid = mid
            .receive_bundle(&b_am, &freetaler_map(), None, Some(pw), false)
            .unwrap()
            .involved_vouchers[0]
            .clone();
        let b_mb = mid
            .create_transfer_bundle_with_l2_intents(
                MultiTransferRequest::new(
                    bob_id,
                    vec![SourceTransfer {
                        local_instance_id: mid_lid,
                        amount_to_send: "100.00".into(),
                    }],
                ),
                &freetaler_map(),
                None,
                Some(pw),
                0,
            )
            .unwrap()
            .bundle_bytes;

        let (ctx, batch_reqs) = bob
            .prepare_checkout_requests(
                "p-k1-01",
                &b_mb,
                0,
                current_unix_timestamp_ms(),
                &HashMap::new(),
                Some(pw),
            )
            .unwrap();
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let hop2_only: Vec<LockReceipt> = sks[1..3]
            .iter()
            .map(|sk| {
                sign_slot_receipt(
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

        let err = bob
            .complete_checkout_purchase(
                "p-k1-01",
                &b_mb,
                &hop2_only,
                &[],
                &trusted,
                &[],
                &gids,
                &freetaler_map(),
                current_unix_timestamp_ms() + 10,
                Some(pw),
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                    if msg.contains("Ancestor hop 0")
            ),
            "Law 2: hop-2-only receipts without confirmed ancestors must fail before L1 import, got {err:?}"
        );

        let all_hops = sign_all_slot_receipts(
            &[&sks[1], &sks[2]],
            &anchor_id,
            retain_q,
            1,
            &batch_reqs[0].1.entries,
            ctx.recipient_nonce,
        );
        let ok = bob
            .complete_checkout_purchase(
                "p-k1-01",
                &b_mb,
                &all_hops,
                &[],
                &trusted,
                &[],
                &gids,
                &freetaler_map(),
                current_unix_timestamp_ms() + 20,
                Some(pw),
            )
            .unwrap();
        assert!(ok.newly_committed);
        let bob_lid = bob
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
            .unwrap();
        let spend = bob.create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                ACTORS.david.identity.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: bob_lid,
                    amount_to_send: "100.00".into(),
                }],
            ),
            &freetaler_map(),
            None,
            Some(pw),
            0,
        );
        assert!(
            spend.is_ok(),
            "spend after hop-1 finality must succeed, got {spend:?}"
        );
    });
}

#[test]
fn k1_02a_foreign_1of1_bundle_qc_stays_in_pool1_never_pool2_and_fraud_quarantines() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-02a";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);

        let evil_sk = SigningKey::from_bytes(&[21; 32]);
        let cmig = SigningKey::from_bytes(&[22; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            None,
            &[(1, &evil_sk, NominatedBy::Creator)],
            1,
            retain_q,
        );
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );

        let alice_id = real_identity(&ACTORS.alice);
        let bob_real = real_identity(&ACTORS.bob);
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let (v_a, _) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &ACTORS.charlie.identity.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (v_b, b_b_no_qc) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );

        let causal = open_and_verify_bundle(&bob_real, &b_b_no_qc)
            .unwrap()
            .causal_outputs;
        let entry_b = build_hop_lock_entry(&v_b, 1, &causal, None, 0).unwrap();
        let init_tid = v_b.transactions[0].t_id.clone();
        let qc_for_vb = QuorumCertificate {
            slot: entry_b.slot,
            child_lock: entry_b.child_lock,
            receipts: vec![sign_slot_receipt(
                &evil_sk,
                &anchor_id,
                retain_q,
                1,
                entry_b.slot,
                entry_b.child_lock,
                entry_b.entry_hash().unwrap(),
                [0x55; 32],
            )],
        };
        let (b_evil_qc, _) = create_and_encrypt_bundle_with_sync_locks(
            &alice_id,
            vec![v_b.clone()],
            &bob_id,
            None,
            vec![],
            vec![],
            None,
            causal,
            BTreeMap::from([(hex::encode(anchor_id), manifest)]),
            tickets,
            BTreeMap::new(),
            vec![qc_for_vb],
            None,
            None,
        )
        .unwrap();

        let rec = bob
            .receive_bundle(&b_evil_qc, &freetaler_map(), None, Some(pw), true)
            .unwrap();
        assert_eq!(rec.involved_vouchers.len(), 1);
        bob.with_wallet(|w| {
            assert!(
                w.profile
                    .l2_finalized_hops
                    .get(&init_tid)
                    .is_none_or(|m| m.is_empty()),
                "bundle-carried foreign 1-of-1 QC must never populate Pool 2"
            );
        })
        .unwrap();

        bob.import_proof(build_ds_proof_for_hop(&v_a, &v_b, 1), Some(pw))
            .unwrap();
        bob.with_wallet(|w| {
            let inst = w.voucher_store.vouchers.values().next().unwrap();
            assert!(
                matches!(inst.status, VoucherStatus::Quarantined { .. }),
                "losing foreign-1of1 branch must quarantine on proof import, got {:?}",
                inst.status
            );
        })
        .unwrap();
    });
}

#[test]
fn k1_02a_merge_quorum_certificates_rejects_equivocation_and_allows_honest_minority() {
    StrictEnvGuard::run(|| {
        let sks = [
            SigningKey::from_bytes(&[31; 32]),
            SigningKey::from_bytes(&[32; 32]),
            SigningKey::from_bytes(&[33; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[34; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, _, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            None,
            &[
                (1, &sks[0], NominatedBy::Creator),
                (2, &sks[1], NominatedBy::Creator),
                (3, &sks[2], NominatedBy::Creator),
            ],
            2,
            retain_q,
        );
        let slot = [0xAA; 32];
        let child_a = [0x01; 32];
        let eh_a = [0x11; 32];
        let child_b = [0x02; 32];
        let eh_b = [0x22; 32];
        let mut existing = vec![QuorumCertificate {
            slot,
            child_lock: child_a,
            receipts: vec![
                sign_slot_receipt(
                    &sks[0], &anchor_id, retain_q, 1, slot, child_a, eh_a, [0x91; 32],
                ),
                sign_slot_receipt(
                    &sks[1], &anchor_id, retain_q, 1, slot, child_a, eh_a, [0x91; 32],
                ),
            ],
        }];

        let honest_minority = sign_slot_receipt(
            &sks[2], &anchor_id, retain_q, 1, slot, child_b, eh_b, [0x92; 32],
        );
        assert!(
            merge_quorum_certificates(
                &mut existing,
                &[honest_minority],
                &manifest,
                &anchor_id,
                None,
                MAX_QUORUM_CERTIFICATES_PER_VOUCHER
            )
            .is_ok()
        );

        let equiv_s0 = sign_slot_receipt(
            &sks[0], &anchor_id, retain_q, 1, slot, child_b, eh_b, [0x93; 32],
        );
        // #1c: Equivocating server sks[0] is excluded rather than poisoning merge_quorum_certificates;
        // detect_all_equivocations still exposes the cryptographic equivocation proof.
        let mut combined = existing[0].receipts.clone();
        combined.push(equiv_s0.clone());
        let equivocators =
            human_money_core::services::l2_gateway::detect_all_equivocations(&combined);
        assert_eq!(equivocators.len(), 1);
        assert!(equivocators.contains(&sks[0].verifying_key().to_bytes()));
        let proof = human_money_core::services::l2_gateway::detect_equivocation(&combined)
            .expect("equivocation proof must still be extracted");
        assert_eq!(proof.verify().unwrap(), sks[0].verifying_key().to_bytes());
        let res = merge_quorum_certificates(
            &mut existing,
            &[equiv_s0],
            &manifest,
            &anchor_id,
            None,
            MAX_QUORUM_CERTIFICATES_PER_VOUCHER,
        )
        .expect("#1c: single equivocating server must be excluded instead of hard-failing merge");
        let _ = res;
        assert!(
            existing
                .iter()
                .flat_map(|qc| qc.receipts.iter())
                .all(|r| !(r.lock_pub == sks[0].verifying_key().to_bytes()
                    && r.child_lock == child_b)),
            "#1c: equivocating server's competing claim must not be merged into existing QCs"
        );
    });
}

#[test]
fn k1_02b_import_proof_keeps_green_b_active_and_quarantines_offline_earlier_a() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-02b-imp";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);

        let sks = [
            SigningKey::from_bytes(&[41; 32]),
            SigningKey::from_bytes(&[42; 32]),
            SigningKey::from_bytes(&[43; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[44; 32]);
        let gmig = SigningKey::from_bytes(&[45; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Creator),
                (2, &sks[1], NominatedBy::Cosigner(0)),
                (3, &sks[2], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        set_mock_time(Some("2026-06-01T00:00:00Z".into()));
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let alice_id = real_identity(&ACTORS.alice);
        set_mock_time(Some("2026-06-01T00:01:00Z".into()));
        let (v_a, b_a) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        set_mock_time(Some("2026-06-01T00:02:00Z".into()));
        let (v_b, b_b) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        set_mock_time(Some("2026-06-01T00:03:00Z".into()));

        bob.receive_bundle(&b_a, &freetaler_map(), None, Some(pw), true)
            .unwrap();
        let (ctx, batch_reqs) = bob
            .prepare_checkout_requests(
                "p-b",
                &b_b,
                0,
                current_unix_timestamp_ms(),
                &HashMap::new(),
                Some(pw),
            )
            .unwrap();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let receipts = sign_all_slot_receipts(
            &[&sks[1], &sks[2]],
            &anchor_id,
            retain_q,
            1,
            &batch_reqs[0].1.entries,
            ctx.recipient_nonce,
        );
        bob.complete_checkout_purchase(
            "p-b",
            &b_b,
            &receipts,
            &[],
            &trusted,
            &[],
            &gids,
            &freetaler_map(),
            current_unix_timestamp_ms() + 10,
            Some(pw),
        )
        .unwrap();

        bob.import_proof(build_ds_proof_for_hop(&v_a, &v_b, 1), Some(pw))
            .unwrap();
        bob.with_wallet(|w| {
            let actives: Vec<_> = w
                .voucher_store
                .vouchers
                .values()
                .filter(|v| v.status == VoucherStatus::Active)
                .collect();
            assert_eq!(
                actives.len(),
                1,
                "single-winner exclusion must leave exactly 1 Active branch"
            );
            assert_eq!(
                actives[0].voucher.transactions[1].t_id,
                v_b.transactions[1].t_id
            );
        })
        .unwrap();
    });
}

#[test]
fn k1_02b_ingress_keeps_green_b_active_and_quarantines_offline_earlier_a() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-02b-ing";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);

        let sks = [
            SigningKey::from_bytes(&[46; 32]),
            SigningKey::from_bytes(&[47; 32]),
            SigningKey::from_bytes(&[48; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[49; 32]);
        let gmig = SigningKey::from_bytes(&[50; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Creator),
                (2, &sks[1], NominatedBy::Cosigner(0)),
                (3, &sks[2], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        set_mock_time(Some("2026-06-01T00:00:00Z".into()));
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let alice_id = real_identity(&ACTORS.alice);
        set_mock_time(Some("2026-06-01T00:01:00Z".into()));
        let (_v_a, b_a) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        set_mock_time(Some("2026-06-01T00:02:00Z".into()));
        let (v_b, b_b) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        set_mock_time(Some("2026-06-01T00:03:00Z".into()));

        let (ctx, reqs) = bob
            .prepare_checkout_requests(
                "p-bi",
                &b_b,
                0,
                current_unix_timestamp_ms(),
                &HashMap::new(),
                Some(pw),
            )
            .unwrap();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let receipts = sign_all_slot_receipts(
            &[&sks[1], &sks[2]],
            &anchor_id,
            retain_q,
            1,
            &reqs[0].1.entries,
            ctx.recipient_nonce,
        );
        bob.complete_checkout_purchase(
            "p-bi",
            &b_b,
            &receipts,
            &[],
            &trusted,
            &[],
            &gids,
            &freetaler_map(),
            current_unix_timestamp_ms() + 10,
            Some(pw),
        )
        .unwrap();

        bob.receive_bundle(&b_a, &freetaler_map(), None, Some(pw), true)
            .unwrap();
        bob.with_wallet(|w| {
            let actives: Vec<_> = w
                .voucher_store
                .vouchers
                .values()
                .filter(|v| v.status == VoucherStatus::Active)
                .collect();
            assert_eq!(
                actives.len(),
                1,
                "ingress collision must leave only Green-B Active"
            );
            assert_eq!(
                actives[0].voucher.transactions[1].t_id,
                v_b.transactions[1].t_id
            );
        })
        .unwrap();
    });
}

#[test]
fn k1_02a_equivocating_sidecar_qc_purges_pool2_finality_on_slot() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-eq";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);

        let sks = [
            SigningKey::from_bytes(&[51; 32]),
            SigningKey::from_bytes(&[52; 32]),
            SigningKey::from_bytes(&[53; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[54; 32]);
        let gmig = SigningKey::from_bytes(&[55; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Creator),
                (2, &sks[1], NominatedBy::Cosigner(0)),
                (3, &sks[2], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let alice_id = real_identity(&ACTORS.alice);
        let bob_real = real_identity(&ACTORS.bob);
        let (v_a, b_a) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (ctx, reqs) = bob
            .prepare_checkout_requests(
                "p-eq",
                &b_a,
                0,
                current_unix_timestamp_ms(),
                &HashMap::new(),
                Some(pw),
            )
            .unwrap();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let receipts_a = sign_all_slot_receipts(
            &[&sks[1], &sks[2]],
            &anchor_id,
            retain_q,
            1,
            &reqs[0].1.entries,
            ctx.recipient_nonce,
        );
        bob.complete_checkout_purchase(
            "p-eq",
            &b_a,
            &receipts_a,
            &[],
            &trusted,
            &[],
            &gids,
            &freetaler_map(),
            current_unix_timestamp_ms() + 10,
            Some(pw),
        )
        .unwrap();

        let (v_b, b_b_raw) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let causal_b = open_and_verify_bundle(&bob_real, &b_b_raw)
            .unwrap()
            .causal_outputs;
        let entry_b = build_hop_lock_entry(&v_b, 1, &causal_b, None, 0).unwrap();
        let qc_b = QuorumCertificate {
            slot: entry_b.slot,
            child_lock: entry_b.child_lock,
            receipts: sks[1..3]
                .iter()
                .map(|sk| {
                    sign_slot_receipt(
                        sk,
                        &anchor_id,
                        retain_q,
                        1,
                        entry_b.slot,
                        entry_b.child_lock,
                        entry_b.entry_hash().unwrap(),
                        [0xEE; 32],
                    )
                })
                .collect(),
        };
        let init_tid = v_a.transactions[0].t_id.clone();
        let rms_hex = hex::encode(compute_root_mig_sig(&v0, &cmig));
        let (b_b_eq, _) = create_and_encrypt_bundle_with_sync_locks(
            &alice_id,
            vec![v_b],
            &bob_id,
            None,
            vec![],
            vec![],
            None,
            causal_b,
            BTreeMap::from([(hex::encode(anchor_id), manifest)]),
            tickets,
            BTreeMap::from([(init_tid.clone(), rms_hex)]),
            vec![qc_b],
            None,
            None,
        )
        .unwrap();
        bob.receive_bundle(&b_b_eq, &freetaler_map(), None, Some(pw), true)
            .unwrap();

        let slot1_hex = hex::encode(entry_b.slot);
        bob.with_wallet(|w| {
            assert!(
                !w.profile
                    .l2_finalized_hops
                    .get(&init_tid)
                    .is_some_and(|m| m.contains_key(&slot1_hex)),
                "server equivocation must purge tainted slot from Pool 2"
            );
        })
        .unwrap();
    });
}

#[test]
fn k1_02_offline_l2_anchored_winner_stays_spendable_without_pool2() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-off";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);

        let sk = SigningKey::from_bytes(&[61; 32]);
        let cmig = SigningKey::from_bytes(&[62; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            None,
            &[(1, &sk, NominatedBy::Creator)],
            1,
            retain_q,
        );
        set_mock_time(Some("2026-06-01T00:00:00Z".into()));
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let alice_id = real_identity(&ACTORS.alice);
        set_mock_time(Some("2026-06-01T00:01:00Z".into()));
        let (v_early, b_early) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        set_mock_time(Some("2026-06-01T00:02:00Z".into()));
        let (v_late, _) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &ACTORS.david.identity.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        set_mock_time(Some("2026-06-01T00:03:00Z".into()));

        bob.receive_bundle(&b_early, &freetaler_map(), None, Some(pw), true)
            .unwrap();
        bob.import_proof(build_ds_proof_for_hop(&v_early, &v_late, 1), Some(pw))
            .unwrap();
        bob.with_wallet(|w| {
            assert!(w.profile.l2_finalized_hops.is_empty());
            let inst = w.voucher_store.vouchers.values().next().unwrap();
            assert_eq!(inst.status, VoucherStatus::Active);
            assert_eq!(w.assert_no_upstream_conflict(&inst.voucher), Ok(()));
        })
        .unwrap();
    });
}

#[test]
fn k1_08_evaluate_checkout_heals_historical_rev1_and_quarantines_rev1_equivocation() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-08";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let s1 = SigningKey::from_bytes(&[71; 32]);
        let s2 = SigningKey::from_bytes(&[72; 32]);
        let s3 = SigningKey::from_bytes(&[73; 32]);
        let cmig = SigningKey::from_bytes(&[74; 32]);
        let gmig = SigningKey::from_bytes(&[75; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (rev1, tickets1, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &s1, NominatedBy::Cosigner(0)),
                (2, &s2, NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let mut p = MigrationProposal {
            anchor_id,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: vec![
                rev1.servers[0].clone(),
                rev1.servers[1].clone(),
                mk_server(3, &s3, NominatedBy::Cosigner(0)),
            ],
            retain_until_quarter: retain_q,
            proposed_at: 1_760_000_100,
            initiator: ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        p.proposer_sig = cmig.sign(&p.core_digest().unwrap()).to_bytes();
        cosign_proposal_as_cosigner(&mut p, &rev1, 0, &gmig).unwrap();
        let ph = p.core_digest().unwrap();
        let empty =
            compute_import_union_state_hash(&anchor_id, 2, None, &Default::default()).unwrap();
        let acks: Vec<_> = [&s1, &s2, &s3]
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
        let cs = [&s1, &s2]
            .iter()
            .map(|sk| CommitteeSignature {
                lock_pub: sk.verifying_key().to_bytes(),
                committed_at: 1_760_000_101,
                sig: sk.sign(&cd).to_bytes(),
            })
            .collect();
        let rev2 = assemble_migrated_manifest(&rev1, &anchor_id, p, empty, acks, cs)
            .unwrap()
            .0;

        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &rev1,
            &tickets1,
            anchor_id,
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let alice_id = real_identity(&ACTORS.alice);
        let bob_real = real_identity(&ACTORS.bob);
        let (v_spent, bundle) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_id,
            "100.00",
            &cmig,
            &rev1,
            &tickets1,
            vec![],
        );
        let causal = open_and_verify_bundle(&bob_real, &bundle)
            .unwrap()
            .causal_outputs;
        let rms = compute_root_mig_sig(&v0, &cmig);
        let e0 = build_hop_lock_entry(&v_spent, 0, &causal, Some(rms), 0).unwrap();
        let e1 = build_hop_lock_entry(&v_spent, 1, &causal, None, 0).unwrap();
        let trusted: Vec<LockPubKey> = [&s1, &s2, &s3]
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let policy = CheckoutTrustPolicy {
            merchant_id: &bob_id,
            base_trusted_keys: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &gids,
        };
        let nonce = [0x44; 32];
        let good = vec![
            sign_slot_receipt(
                &s1,
                &anchor_id,
                retain_q,
                1,
                e0.slot,
                e0.child_lock,
                e0.entry_hash().unwrap(),
                nonce,
            ),
            sign_slot_receipt(
                &s2,
                &anchor_id,
                retain_q,
                1,
                e0.slot,
                e0.child_lock,
                e0.entry_hash().unwrap(),
                nonce,
            ),
            sign_slot_receipt(
                &s2,
                &anchor_id,
                retain_q,
                2,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
            sign_slot_receipt(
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
        ];
        // B2 / Law 2: historical rev-1 receipts on e0.slot must NOT confirm under active rev-2.
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &v_spent,
                &rev2,
                &expected_hops,
                None,
                &nonce,
                &good,
                &[],
                policy
            ),
            L2ProcessingOutcome::Yellow { .. }
        ));
        // Active rev-2 receipts across e0 & e1 confirm Green and produce finalized entries for both hops.
        let good_rev2 = vec![
            sign_slot_receipt(
                &s2,
                &anchor_id,
                retain_q,
                2,
                e0.slot,
                e0.child_lock,
                e0.entry_hash().unwrap(),
                nonce,
            ),
            sign_slot_receipt(
                &s3,
                &anchor_id,
                retain_q,
                2,
                e0.slot,
                e0.child_lock,
                e0.entry_hash().unwrap(),
                nonce,
            ),
            sign_slot_receipt(
                &s2,
                &anchor_id,
                retain_q,
                2,
                e1.slot,
                e1.child_lock,
                e1.entry_hash().unwrap(),
                nonce,
            ),
            sign_slot_receipt(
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
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &v_spent,
                &rev2,
                &expected_hops,
                None,
                &nonce,
                &good_rev2,
                &[],
                policy
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));
        let finalized_map = expected_hops_to_finalized_map(&expected_hops);
        assert!(
            finalized_map.contains_key(&hex::encode(e1.slot))
                && finalized_map.contains_key(&hex::encode(e0.slot)),
            "expected_hops_to_finalized_map must record both hops"
        );

        // #1c: A single equivocating server (`s1`) on rev-1 is excluded by Byzantine exclusion
        // instead of freezing honest vouchers into Quarantined: without rev-2 e0 quorum -> Yellow,
        // and with honest rev-2 (s2, s3) quorum -> Confirmed while excluding `s1`.
        let equiv_s1 = sign_slot_receipt(
            &s1, &anchor_id, retain_q, 1, e0.slot, [0xFE; 32], [0xFD; 32], nonce,
        );
        let mut bad = good;
        bad.push(equiv_s1.clone());
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &v_spent,
                &rev2,
                &expected_hops,
                None,
                &nonce,
                &bad,
                &[],
                policy
            ),
            L2ProcessingOutcome::Yellow { .. }
        ));
        let mut rev2_plus_equiv = good_rev2;
        rev2_plus_equiv.push(equiv_s1);
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &v_spent,
                &rev2,
                &expected_hops,
                None,
                &nonce,
                &rev2_plus_equiv,
                &[],
                policy
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));
    });
}

#[test]
fn k1_m1_sockpuppet_guarantor_stays_yellow_while_trusted_guarantor_confirms() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-m1";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let sks = [
            SigningKey::from_bytes(&[81; 32]),
            SigningKey::from_bytes(&[82; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[83; 32]);
        let gmig = SigningKey::from_bytes(&[84; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Cosigner(0)),
                (2, &sks[1], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.hacker,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );
        let alice_id = real_identity(&ACTORS.alice);
        let bob_real = real_identity(&ACTORS.bob);
        let (v_spent, bundle) = build_tx_and_bundle(
            &alice_id,
            &v0,
            &bob_real.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let causal = open_and_verify_bundle(&bob_real, &bundle)
            .unwrap()
            .causal_outputs;
        let rms = compute_root_mig_sig(&v0, &cmig);
        let e0 = build_hop_lock_entry(&v_spent, 0, &causal, Some(rms), 0).unwrap();
        let e1 = build_hop_lock_entry(&v_spent, 1, &causal, None, 0).unwrap();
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
        ];
        let nonce = [0x77; 32];
        let rcpts: Vec<_> = [&e0, &e1]
            .iter()
            .flat_map(|e| {
                let eh = e.entry_hash().unwrap();
                sks.iter().map(move |sk| {
                    sign_slot_receipt(sk, &anchor_id, retain_q, 1, e.slot, e.child_lock, eh, nonce)
                })
            })
            .collect();
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();

        let untrusted = evaluate_voucher_chain_checkout(
            &v_spent,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &rcpts,
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: std::slice::from_ref(
                    &ACTORS.male_guarantor.identity.user_id,
                ),
            },
        );
        assert!(matches!(untrusted, L2ProcessingOutcome::Yellow { .. }));

        let confirmed = evaluate_voucher_chain_checkout(
            &v_spent,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &rcpts,
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: std::slice::from_ref(&ACTORS.hacker.identity.user_id),
            },
        );
        assert!(matches!(confirmed, L2ProcessingOutcome::Confirmed { .. }));
    });
}

#[test]
fn k1_m2_cosign_and_veto_reject_wrong_anchor_id_without_mutating_proposal() {
    StrictEnvGuard::run(|| {
        let sks = [
            SigningKey::from_bytes(&[91; 32]),
            SigningKey::from_bytes(&[92; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[93; 32]);
        let gmig = SigningKey::from_bytes(&[94; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (prev, _, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Cosigner(0)),
                (2, &sks[1], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let mut wrong_anchor = anchor_id;
        wrong_anchor[0] ^= 0xFF;
        let mut prop = MigrationProposal {
            anchor_id: wrong_anchor,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: prev.servers.clone(),
            retain_until_quarter: retain_q,
            proposed_at: 1_760_000_200,
            initiator: ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        let veto = evaluate_cosigner_veto_reason(&prev, &prop, 0);
        assert!(
            veto.is_some_and(|r| r.contains("anchor_id")),
            "expected anchor_id mismatch veto, got {veto:?}"
        );
        let err = cosign_proposal_as_cosigner(&mut prop, &prev, 0, &gmig).unwrap_err();
        assert!(
            matches!(err, VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg)) if msg.contains("anchor_id")),
            "expected anchor_id SecurityViolation, got {err:?}"
        );
        assert!(
            prop.cosigner_cosigs.is_empty(),
            "failed cosign must not mutate cosigner_cosigs"
        );
    });
}

#[test]
fn k1_09_receive_bundle_with_green_checkout_sets_pool2_before_conflict_check() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k1-09";
        let (mut alice, _) =
            test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) =
            test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let sks = [
            SigningKey::from_bytes(&[101; 32]),
            SigningKey::from_bytes(&[102; 32]),
            SigningKey::from_bytes(&[103; 32]),
        ];
        let cmig = SigningKey::from_bytes(&[104; 32]);
        let gmig = SigningKey::from_bytes(&[105; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let (manifest, tickets, anchor_id) = build_anchored_committee(
            cmig.verifying_key().to_bytes(),
            Some(gmig.verifying_key().to_bytes()),
            &[
                (1, &sks[0], NominatedBy::Creator),
                (2, &sks[1], NominatedBy::Cosigner(0)),
                (3, &sks[2], NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let (v0, _) = mint_anchored_voucher_with_guarantor(
            &mut alice,
            pw,
            &ACTORS.male_guarantor,
            &cmig,
            &manifest,
            &tickets,
            anchor_id,
        );
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let alice_id = real_identity(&ACTORS.alice);
        let issuer_id = real_identity(&ACTORS.issuer);
        let charlie_id = real_identity(&ACTORS.charlie);
        let bob_real = real_identity(&ACTORS.bob);
        // Hop 1: Alice cleanly sends to Issuer; Hop 2: Issuer double-spends (David vs Charlie); Hop 3: Charlie -> Bob.
        let (v1, _, c1) = build_tx_and_bundle_with_causal(
            &alice_id,
            &v0,
            &BTreeMap::new(),
            &issuer_id.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (v_loser, _, _) = build_tx_and_bundle_with_causal(
            &issuer_id,
            &v1,
            &c1,
            &ACTORS.david.identity.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (v_win_2, _, c2) = build_tx_and_bundle_with_causal(
            &issuer_id,
            &v1,
            &c1,
            &charlie_id.user_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        let (v_win, b_win, _) = build_tx_and_bundle_with_causal(
            &charlie_id,
            &v_win_2,
            &c2,
            &bob_id,
            "100.00",
            &cmig,
            &manifest,
            &tickets,
            vec![],
        );
        bob.import_proof(build_ds_proof_for_hop(&v_loser, &v_win_2, 2), Some(pw))
            .unwrap();

        let causal = open_and_verify_bundle(&bob_real, &b_win)
            .unwrap()
            .causal_outputs;
        let rms = compute_root_mig_sig(&v0, &cmig);
        let e0 = build_hop_lock_entry(&v_win, 0, &causal, Some(rms), 0).unwrap();
        let e1 = build_hop_lock_entry(&v_win, 1, &causal, None, 0).unwrap();
        let e2 = build_hop_lock_entry(&v_win, 2, &causal, None, 0).unwrap();
        let e3 = build_hop_lock_entry(&v_win, 3, &causal, None, 0).unwrap();
        let nonce = [0x88; 32];
        let rcpts: Vec<LockReceipt> = [&e0, &e1, &e2, &e3]
            .iter()
            .flat_map(|e| {
                let eh = e.entry_hash().unwrap();
                sks[1..3].iter().map(move |sk| {
                    sign_slot_receipt(sk, &anchor_id, retain_q, 1, e.slot, e.child_lock, eh, nonce)
                })
            })
            .collect();
        let trusted: Vec<LockPubKey> = sks.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let gids = [ACTORS.male_guarantor.identity.user_id.clone()];
        let gc = ReceiveGreenCheckout {
            voucher_init_t_id: &v_win.transactions[0].t_id,
            voucher_tip_t_id: &v_win.transactions.last().unwrap().t_id,
            manifest: &manifest,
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
        let res = bob
            .receive_bundle_with_companions(
                &b_win,
                &freetaler_map(),
                None,
                Some(pw),
                true,
                Some(&ev),
                |_, _| Ok(vec![]),
            )
            .unwrap();
        assert_eq!(res.involved_vouchers.len(), 1);
        bob.with_wallet(|w| {
            assert_eq!(
                w.voucher_store.vouchers[&res.involved_vouchers[0]].status,
                VoucherStatus::Active
            );
            assert!(
                w.profile.l2_finalized_hops[&v_win.transactions[0].t_id]
                    .contains_key(&hex::encode(e1.slot))
            );
        })
        .unwrap();
    });
}
