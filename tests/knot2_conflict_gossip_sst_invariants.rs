//! Focused Knot-2 Security & Invariant Tests (Phase 3).
//!
//! Each test isolates one invariant from Knot 2 (`#3`, `#4a`, `#4b`, `#10`, `#13a`, `#13b`, `M5`, `M6`):
//! 1. `#3` (E5a): Test vs Live `proof_id`, spend check & reputation complete isolation.
//! 2. `#4a`: 2-Wave foreign gossip never escalates to Tier 3 (`Local`) and stays strictly capped in `OfflineGossipCache` / `WitnessProofStore`.
//! 3. `#4b`: Fresh Test proofs never evict older Live proofs across `MAX_PROOFS`; Live evicts Test.
//! 4. `#10`: Extractable SST-V5 `ephemeral:` proofs rejected at Gate 3c and self-endorsement blocked.
//! 5. `#13a`: Mixed Live + Test bundles and mixed `is_test_filter: None` coin selection fail closed.
//! 6. `#13b`: Multi-conflict `record_intent_server_receipts` records/quarantines all verified competing entries.
//! 7. `M5`: Unified `OfflineGossipCache` cleanup & `ForkKey` isolation without cross-realm theft.
//! 8. `M6`: `merge_proof_of_double_spend` enforces causal predecessor floor against backdated decoy floods.

use std::collections::{BTreeMap, HashMap};

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::MnemonicLanguage;
use human_money_core::app_service::AppService;
use human_money_core::error::{ValidationError, VoucherCoreError, WalletError};
use human_money_core::models::conflict::{
    ConflictRole, ProofOfDoubleSpend, ProofOrigin, ProofStoreEntry, TransactionFingerprint,
    TrustStatus,
};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::profile::{PublicProfile, UserIdentity};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::services::bundle_processor::create_and_encrypt_bundle;
use human_money_core::services::conflict_manager::{
    ForeignGossipOutcome, create_and_sign_resolution_endorsement,
    create_fingerprint_for_transaction, create_proof_of_double_spend, derive_proof_id,
    encrypt_transaction_timestamp, insert_foreign_gossip_trace, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::{
    EphemeralKey, create_user_id, decode_bs58_fixed, derive_ed25519_keypair,
    derive_owned_ephemeral_key, get_ds_tag, get_hash, get_hash_from_slices,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    TRAP_NONE_PLACEHOLDER, build_voucher_lock_batch, calculate_l2_payload_hash_raw,
    privacy_guard_commitment, sign_root_mig_auth,
};
use human_money_core::services::trap_manager::generate_sst_v5_proof;
use human_money_core::services::utils::{
    current_unix_timestamp_ms, parse_timestamp_ms, set_mock_time, to_canonical_json,
};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, derive_holder_key,
    setup_in_memory_wallet, setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::coin_selection::StandardSelectionRules;
use human_money_core::wallet::instance::{VoucherInstance, VoucherStatus};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::{
    AnchorAuthority, AnchorManifest, GenesisTicket, LockReceipt, LockReceiptKind, NominatedBy,
    derive_bucket, derive_slot, encode_quarter,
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

fn freetaler_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn mk_sst_branch(
    owner_sk: &SigningKey,
    eph: &EphemeralKey,
    fork_point: &str,
    ds_tag: &str,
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
        recipient_id: ACTORS.charlie.user_id.clone(),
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

fn mk_did_proof(
    owner: &UserIdentity,
    reporter: &UserIdentity,
    seed: u8,
    ts_override: Option<&str>,
    is_test: bool,
) -> ProofOfDoubleSpend {
    let fork = get_hash_from_slices(&[b"k2-fork", &[seed], &[u8::from(is_test)]]);
    let eph = derive_owned_ephemeral_key(&owner.signing_key, &[seed; 32]).unwrap();
    let eph_b58 = bs58::encode(eph.verifying_key().to_bytes()).into_string();
    let ds_tag = get_ds_tag(&fork, &eph_b58).unwrap();
    let (tx1, fp1) = mk_sst_branch(
        &owner.signing_key,
        &eph,
        &fork,
        &ds_tag,
        "10.00",
        "2026-08-24T12:00:00Z",
        is_test,
    );
    let (tx2, fp2) = mk_sst_branch(
        &owner.signing_key,
        &eph,
        &fork,
        &ds_tag,
        "11.00",
        "2026-08-24T12:01:00Z",
        is_test,
    );
    let mut proof = create_proof_of_double_spend(
        owner.user_id.clone(),
        fork,
        ds_tag,
        vec![tx1, tx2],
        "2099-01-01T00:00:00Z".into(),
        reporter,
        is_test,
    )
    .unwrap();
    proof.fingerprints = vec![fp1, fp2];
    resign_proof_of_double_spend(&mut proof, reporter).unwrap();
    if let Some(ts) = ts_override {
        proof.report_timestamp = ts.into();
    }
    proof
}

fn mint_standard_voucher(
    app: &mut AppService,
    pw: &str,
    amount: &str,
    is_test: bool,
    layer2_anchor: Option<[u8; 32]>,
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
                non_redeemable_test_voucher: is_test,
                layer2_anchor,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let g = &ACTORS.male_guarantor;
    let gsig = test_utils::create_guarantor_signature_with_time(
        &v,
        &g.identity,
        "M",
        "guarantor",
        "1",
        &v.creation_date,
    );
    let gwallet = setup_in_memory_wallet(&g.identity);
    let gbytes = gwallet
        .create_detached_signature_response(
            &g.identity,
            &v,
            human_money_core::models::signature::DetachedSignature::new(gsig),
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    let lid = app
        .process_and_attach_signature(&gbytes, &freetaler_map(), None, Some(pw))
        .unwrap();
    let updated = app
        .with_wallet(|w| w.voucher_store.vouchers[&lid].voucher.clone())
        .unwrap();
    (updated, lid)
}

fn transfer_voucher_to(
    sender: &mut AppService,
    sender_pw: &str,
    lid: &str,
    recipient_did: &str,
    amount: &str,
) -> Vec<u8> {
    sender
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                recipient_did.into(),
                vec![SourceTransfer {
                    local_instance_id: lid.into(),
                    amount_to_send: amount.into(),
                }],
            ),
            &freetaler_map(),
            None,
            Some(sender_pw),
            0,
        )
        .unwrap()
        .bundle_bytes
}

#[test]
fn k2_03_test_proof_isolated_from_live_proof_id_spend_and_reputation() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k2-03";
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let alice_real = real_identity(&ACTORS.alice);
        bob.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let (v0_alice, lid_a) = mint_standard_voucher(&mut alice, pw, "100.00", false, None);
        let b_ab = transfer_voucher_to(&mut alice, pw, &lid_a, &bob_id, "100.00");
        let mut bob_probe =
            setup_service_with_profile(&dir.path().join("b2"), &ACTORS.bob, "B2", pw).0;
        let bob_lid = bob_probe
            .receive_bundle(&b_ab, &freetaler_map(), None, Some(pw), false)
            .unwrap()
            .involved_vouchers[0]
            .clone();
        let v_live = bob_probe
            .with_wallet(|w| w.voucher_store.vouchers[&bob_lid].voucher.clone())
            .unwrap();

        let tx_live = v_live.transactions[1].clone();
        let ds_tag = tx_live.trap_data.as_ref().unwrap().ds_tag.clone();
        let eph = derive_holder_key(&v0_alice, &alice_real.signing_key);
        let (v_live2, _) = v0_alice
            .create_transaction(
                &REGULAR_TEST_STANDARD.0,
                &alice_real.user_id,
                &alice_real.signing_key,
                eph.clone(),
                &ACTORS.charlie.user_id,
                "90.00",
                None,
            )
            .unwrap();
        let tx_live2 = v_live2.transactions[1].clone();
        let fp_live2 = create_fingerprint_for_transaction(&tx_live2, &v_live2).unwrap();
        let fp_live1 = create_fingerprint_for_transaction(&tx_live, &v_live).unwrap();
        let dummy_eph = bs58::encode([0xE1; 32]).into_string();
        let dummy_c = bs58::encode([0xC1; 32]).into_string();
        assert_ne!(
            derive_proof_id(&alice_real.user_id, &ds_tag, &dummy_eph, &dummy_c, false).unwrap(),
            derive_proof_id(&alice_real.user_id, &ds_tag, &dummy_eph, &dummy_c, true).unwrap()
        );

        let (tx_t1, fp_t1) = mk_sst_branch(
            &alice_real.signing_key,
            &eph,
            &tx_live.prev_hash,
            &ds_tag,
            "10.00",
            "2026-08-24T12:00:00Z",
            true,
        );
        let (tx_t2, fp_t2) = mk_sst_branch(
            &alice_real.signing_key,
            &eph,
            &tx_live.prev_hash,
            &ds_tag,
            "20.00",
            "2026-08-24T12:01:00Z",
            true,
        );
        let mut test_proof = create_proof_of_double_spend(
            alice_real.user_id.clone(),
            tx_live.prev_hash.clone(),
            ds_tag.clone(),
            vec![tx_t1, tx_t2],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.charlie.identity,
            true,
        )
        .unwrap();
        test_proof.fingerprints = vec![fp_t1, fp_t2];
        resign_proof_of_double_spend(&mut test_proof, &ACTORS.charlie.identity).unwrap();

        assert!(tx_live.t_time < tx_live2.t_time);
        // Cross-realm test proof imported first must NOT block receiving Live voucher or leave Alice KnownOffender.
        bob.import_proof(test_proof.clone(), Some(pw)).unwrap();
        bob.receive_bundle(&b_ab, &freetaler_map(), None, Some(pw), false)
            .unwrap();
        assert_eq!(
            bob.with_wallet(|w| w.check_reputation(&alice_real.user_id))
                .unwrap(),
            TrustStatus::Clean
        );
        bob.with_wallet(|w| w.assert_no_upstream_conflict(&v_live2))
            .unwrap()
            .expect("Test proof must not block Live voucher");
        assert!(matches!(
            bob_probe.import_proof(test_proof, Some(pw)),
            Err(VoucherCoreError::ProofImport(_))
        ));

        let mut live_proof = create_proof_of_double_spend(
            alice_real.user_id.clone(),
            tx_live.prev_hash.clone(),
            ds_tag,
            vec![tx_live, tx_live2],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.charlie.identity,
            false,
        )
        .unwrap();
        live_proof.fingerprints = vec![fp_live1, fp_live2];
        resign_proof_of_double_spend(&mut live_proof, &ACTORS.charlie.identity).unwrap();
        let live_pid = live_proof.proof_id.clone();
        bob.import_proof(live_proof, Some(pw)).unwrap();

        assert_eq!(
            bob.with_wallet(|w| w.check_reputation(&alice_real.user_id))
                .unwrap(),
            TrustStatus::KnownOffender(live_pid)
        );
        assert!(
            bob.with_wallet(|w| w.assert_no_upstream_conflict(&v_live))
                .unwrap()
                .is_ok()
        );
        assert!(matches!(
            bob.with_wallet(|w| w.assert_no_upstream_conflict(&v_live2))
                .unwrap(),
            Err(VoucherCoreError::VoucherInQuarantine)
        ));
    });
}

#[test]
fn k2_04a_two_wave_gossip_never_escalates_to_tier3_or_floods_cache() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k2-04a";
        let (mut charlie, _) =
            setup_service_with_profile(&dir.path().join("c"), &ACTORS.charlie, "C", pw);
        let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let charlie_id = charlie
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();

        let mut seeded_ids = Vec::new();
        bob.get_wallet_mut().unwrap().proof_store.proofs = (0..20u8)
            .map(|i| {
                let p = mk_did_proof(
                    &ACTORS.alice.identity,
                    &ACTORS.bob.identity,
                    10 + i,
                    Some("2020-01-01T00:00:00Z"),
                    false,
                );
                let pid = p.proof_id.clone();
                seeded_ids.push(pid.clone());
                (
                    pid,
                    ProofStoreEntry {
                        proof: p,
                        local_override: false,
                        local_note: None,
                        conflict_role: ConflictRole::Witness,
                        origin: ProofOrigin::Local,
                    },
                )
            })
            .collect();

        bob.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let (mut wave1, mut wave2, mut foreign_tags) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..25u8 {
            let fork = get_hash_from_slices(&[b"two-wave", &[i]]);
            let eph =
                derive_owned_ephemeral_key(&ACTORS.hacker.signing_key, &[100 + i; 32]).unwrap();
            let eph_b58 = bs58::encode(eph.verifying_key().to_bytes()).into_string();
            let ds = get_ds_tag(&fork, &eph_b58).unwrap();
            let (_, fp1) = mk_sst_branch(
                &ACTORS.hacker.signing_key,
                &eph,
                &fork,
                &ds,
                "5.00",
                "2026-08-24T12:00:00Z",
                false,
            );
            let (_, fp2) = mk_sst_branch(
                &ACTORS.hacker.signing_key,
                &eph,
                &fork,
                &ds,
                "6.00",
                "2026-08-24T12:01:00Z",
                false,
            );
            foreign_tags.push(ds);
            wave1.push(fp1);
            wave2.push(fp2);
        }
        let mut charlie_id_struct = real_identity(&ACTORS.charlie);
        charlie_id_struct.user_id = charlie_id.clone();
        let mk_carrier = |c: &mut AppService| -> Vec<Voucher> {
            let (v, _) = mint_standard_voucher(c, pw, "10.00", false, None);
            let hk = derive_holder_key(&v, &charlie_id_struct.signing_key);
            vec![
                v.create_transaction(
                    &REGULAR_TEST_STANDARD.0,
                    &charlie_id_struct.user_id,
                    &charlie_id_struct.signing_key,
                    hk,
                    &bob_id,
                    "10.00",
                    None,
                )
                .unwrap()
                .0,
            ]
        };
        // Send in Ein-Topf-compliant chunks of <= 8 traces per bundle.
        for chunk in wave1.chunks(8) {
            let b = create_and_encrypt_bundle(
                &charlie_id_struct,
                mk_carrier(&mut charlie),
                &bob_id,
                None,
                chunk.to_vec(),
                vec![],
                None,
            )
            .unwrap()
            .0;
            bob.receive_bundle(&b, &freetaler_map(), None, Some(pw), false)
                .unwrap();
        }
        for chunk in wave2.chunks(8) {
            let b = create_and_encrypt_bundle(
                &charlie_id_struct,
                mk_carrier(&mut charlie),
                &bob_id,
                None,
                chunk.to_vec(),
                vec![],
                None,
            )
            .unwrap()
            .0;
            bob.receive_bundle(&b, &freetaler_map(), None, Some(pw), false)
                .unwrap();
        }

        bob.with_wallet(|w| {
            // Law 1 firewall: purely foreign 2-wave gossip collisions NEVER enter sealed `proof_store`;
            // verified Live DID proofs enter separated `witness_proof_store` (capped at MAX_WITNESS_PROOFS_PER_OFFENDER = 5 per offender!).
            assert!(
                w.proof_store
                    .proofs
                    .values()
                    .all(|e| !foreign_tags.contains(&e.proof.ds_tag)),
                "foreign 2-wave witness proofs must NEVER enter sealed proof_store"
            );
            assert_eq!(
                w.witness_proof_store.entries.len(),
                human_money_core::models::conflict::MAX_WITNESS_PROOFS_PER_OFFENDER,
                "WitnessProofStore must admit at most MAX_WITNESS_PROOFS_PER_OFFENDER (5) distinct proofs per offender DID (hacker)"
            );
            assert!(
                seeded_ids
                    .iter()
                    .all(|id| w.proof_store.proofs.contains_key(id)),
                "older sealed proofs must survive 100% intact"
            );
        })
        .unwrap();
    });
}

#[test]
fn k2_04b_test_proofs_never_evict_live_proofs_across_caps() {
    StrictEnvGuard::run(|| {
        let mut wallet = setup_in_memory_wallet(&ACTORS.bob.identity);
        for i in 0..1000usize {
            let pid = format!("live-{i:04}");
            let mut p = mk_did_proof(
                &ACTORS.hacker.identity,
                &ACTORS.alice.identity,
                1,
                Some("2020-01-01T00:00:00Z"),
                false,
            );
            p.proof_id = pid.clone();
            wallet.proof_store.proofs.insert(
                pid,
                ProofStoreEntry {
                    proof: p,
                    local_override: false,
                    local_note: None,
                    conflict_role: ConflictRole::Witness,
                    origin: ProofOrigin::Local,
                },
            );
        }
        let fresh_test = mk_did_proof(
            &ACTORS.hacker.identity,
            &ACTORS.alice.identity,
            2,
            None,
            true,
        );
        let test_id = fresh_test.proof_id.clone();
        wallet
            .import_proof(fresh_test, &ACTORS.alice.identity)
            .unwrap();
        assert!(
            !wallet.proof_store.proofs.contains_key(&test_id),
            "fresh Test proof must not evict older Live proof"
        );

        // Replace one slot with an older Victim Test proof; incoming Live witness must evict the Test proof.
        let (_, old_test_id) = {
            wallet.proof_store.proofs.remove("live-0000");
            let mut tp = mk_did_proof(
                &ACTORS.hacker.identity,
                &ACTORS.alice.identity,
                3,
                Some("2020-01-01T00:00:00Z"),
                true,
            );
            tp.proof_id = "old-test-victim".into();
            wallet.proof_store.proofs.insert(
                tp.proof_id.clone(),
                ProofStoreEntry {
                    proof: tp,
                    local_override: false,
                    local_note: None,
                    conflict_role: ConflictRole::Victim,
                    origin: ProofOrigin::Local,
                },
            );
            ((), "old-test-victim".to_string())
        };
        let fresh_live = mk_did_proof(
            &ACTORS.hacker.identity,
            &ACTORS.alice.identity,
            4,
            None,
            false,
        );
        let live_id = fresh_live.proof_id.clone();
        wallet
            .import_proof(fresh_live, &ACTORS.alice.identity)
            .unwrap();
        assert!(
            wallet.proof_store.proofs.contains_key(&live_id),
            "Live proof must evict older Test proof"
        );
        assert!(!wallet.proof_store.proofs.contains_key(&old_test_id));
    });
}

#[test]
fn k2_10_extractable_sst_v5_ephemeral_rejected_and_self_endorsement_blocked() {
    StrictEnvGuard::run(|| {
        let mut wallet = setup_in_memory_wallet(&ACTORS.bob.identity);
        let fork = get_hash_from_slices(&[b"k2-10-fork"]);
        let eph = derive_owned_ephemeral_key(&ACTORS.hacker.signing_key, &[55u8; 32]).unwrap();
        let eph_b58 = bs58::encode(eph.verifying_key().to_bytes()).into_string();
        let ds_tag = get_ds_tag(&fork, &eph_b58).unwrap();
        let (tx1, _) = mk_sst_branch(
            &ACTORS.hacker.signing_key,
            &eph,
            &fork,
            &ds_tag,
            "10.00",
            "2026-08-24T12:00:00Z",
            false,
        );
        let (tx2, _) = mk_sst_branch(
            &ACTORS.hacker.signing_key,
            &eph,
            &fork,
            &ds_tag,
            "11.00",
            "2026-08-24T12:01:00Z",
            false,
        );
        let eph_proof = create_proof_of_double_spend(
            format!("ephemeral:{eph_b58}"),
            fork,
            ds_tag,
            vec![tx1, tx2],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.alice.identity,
            false,
        )
        .unwrap();

        let err = wallet
            .import_proof(eph_proof.clone(), &ACTORS.bob.identity)
            .unwrap_err();
        assert!(
            matches!(err, VoucherCoreError::Wallet(WalletError::InvariantViolation { ref message }) if message.contains("ephemeral:<pubkey> attribution is not allowed")),
            "Gate 3c must reject disguised ephemeral SST-V5 proof, got {err:?}"
        );

        // Even if pre-existing in ProofStore, offender's extracted permanent did:key cannot self-endorse.
        let pid = eph_proof.proof_id.clone();
        wallet.proof_store.proofs.insert(
            pid.clone(),
            ProofStoreEntry {
                proof: eph_proof,
                local_override: false,
                local_note: None,
                conflict_role: ConflictRole::Victim,
                origin: ProofOrigin::Local,
            },
        );
        let self_end = create_and_sign_resolution_endorsement(
            &pid,
            &ACTORS.hacker.identity,
            Some("self".into()),
        )
        .unwrap();
        let self_err = wallet.add_resolution_endorsement(self_end).unwrap_err();
        assert!(
            matches!(
                self_err,
                VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
            ),
            "extracted permanent offender must not self-endorse ephemeral proof, got {self_err:?}"
        );

        let ok_end = create_and_sign_resolution_endorsement(
            &pid,
            &ACTORS.charlie.identity,
            Some("witness".into()),
        )
        .unwrap();
        wallet
            .add_resolution_endorsement(ok_end)
            .expect("non-offender endorsement succeeds");
    });
}

#[test]
fn k2_13a_mixed_live_and_test_bundle_and_coin_selection_rejected() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k2-13a";
        let (mut app, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (v_live, _) = mint_standard_voucher(&mut app, pw, "50.00", false, None);
        let (v_test, _) = mint_standard_voucher(&mut app, pw, "50.00", true, None);

        let bundle_err = create_and_encrypt_bundle(
            &ACTORS.alice.identity,
            vec![v_live, v_test],
            &ACTORS.bob.user_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap_err();
        assert!(
            matches!(
                bundle_err,
                VoucherCoreError::Validation(
                    ValidationError::MixedTestAndLiveVouchersInBundleForbidden
                )
            ),
            "mixed bundle must fail closed, got {bundle_err:?}"
        );

        let uuid = REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone();
        let rules_map = HashMap::from([(
            uuid.clone(),
            StandardSelectionRules::from_standard(&REGULAR_TEST_STANDARD.0).unwrap(),
        )]);
        let mixed_err = app
            .prepare_transfer_with_rules(
                "10.00",
                Some(&uuid),
                None,
                &ACTORS.bob.user_id,
                None,
                Some(&rules_map),
                None,
            )
            .unwrap_err();
        assert!(
            matches!(
                mixed_err,
                VoucherCoreError::Validation(
                    ValidationError::MixedTestAndLiveVouchersInBundleForbidden
                )
            ),
            "mixed wallet with filter=None must fail closed, got {mixed_err:?}"
        );

        let live_plan = app
            .prepare_transfer_with_rules(
                "10.00",
                Some(&uuid),
                Some(false),
                &ACTORS.bob.user_id,
                None,
                Some(&rules_map),
                None,
            )
            .unwrap();
        let test_plan = app
            .prepare_transfer_with_rules(
                "10.00",
                Some(&uuid),
                Some(true),
                &ACTORS.bob.user_id,
                None,
                Some(&rules_map),
                None,
            )
            .unwrap();
        assert_eq!(live_plan.selected.len(), 1);
        assert_eq!(test_plan.selected.len(), 1);
        assert_ne!(
            live_plan.selected[0].local_instance_id,
            test_plan.selected[0].local_instance_id
        );
    });
}

#[test]
fn k2_13b_record_intent_server_receipts_processes_multiple_competing_entries() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k2-13b";
        let (mut app, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let sks = [
            SigningKey::from_bytes(&[31; 32]),
            SigningKey::from_bytes(&[32; 32]),
        ];
        let alice_real = real_identity(&ACTORS.alice);
        let anchor_nonce = b"k2-13b-nonce";
        let cmig = SigningKey::from_bytes(
            &humoco_proto::derive_anchor_mig_seed(&alice_real.signing_key.to_bytes(), anchor_nonce)
                .unwrap(),
        );
        let gmig = SigningKey::from_bytes(&[34; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = AnchorManifest {
            revision: 1,
            authority: AnchorAuthority {
                creator_mig_pub: cmig.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![gmig.verifying_key().to_bytes()],
            },
            servers: vec![
                signed_server_entry(
                    "https://s0.example/s",
                    "https://s0.example/l",
                    &sks[0],
                    sks[0].verifying_key().to_bytes(),
                    NominatedBy::Creator,
                ),
                signed_server_entry(
                    "https://s1.example/s",
                    "https://s1.example/l",
                    &sks[1],
                    sks[1].verifying_key().to_bytes(),
                    NominatedBy::Cosigner(0),
                ),
            ],
            migration_chain: vec![],
            issued_at_ms: 1_760_000_000_000,
            threshold: 2,
            retain_until_quarter: retain_q,
        };
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let tickets: Vec<GenesisTicket> = sks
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
        app.register_l2_anchor_template_with_nonce(
            manifest.clone(),
            tickets,
            Some(anchor_nonce),
            Some(pw),
        )
        .unwrap();
        let (v0, lid) = mint_standard_voucher(&mut app, pw, "100.00", false, Some(anchor_id));
        let holder = derive_holder_key(&v0, &alice_real.signing_key);
        let rms = sign_root_mig_auth(
            &cmig,
            &anchor_id,
            &derive_slot(
                &anchor_id,
                &decode_bs58_fixed::<32>(&v0.transactions[0].t_id, "init").unwrap(),
            ),
            &decode_bs58_fixed::<32>(
                v0.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
                "g",
            )
            .unwrap(),
        );

        let sent_bundle = transfer_voucher_to(&mut app, pw, &lid, &ACTORS.bob.user_id, "100.00");
        assert!(!sent_bundle.is_empty());
        let mk_comp = |rec_id: &str, amt: &str, root_sig: Option<[u8; 64]>| {
            let (cv, _) = v0
                .create_transaction(
                    &REGULAR_TEST_STANDARD.0,
                    &alice_real.user_id,
                    &alice_real.signing_key,
                    holder.clone(),
                    rec_id,
                    amt,
                    None,
                )
                .unwrap();
            let causal = BTreeMap::from([(
                cv.transactions[1].t_id.clone(),
                create_output_proof(&cv, &holder).unwrap(),
            )]);
            (
                cv.transactions[1].t_id.clone(),
                build_voucher_lock_batch(&cv, 1, &causal, root_sig, 0)
                    .unwrap()
                    .pop()
                    .unwrap(),
            )
        };
        let (tid1, comp1) = mk_comp(&ACTORS.charlie.user_id, "50.00", Some(rms));
        let (tid2, comp2) = mk_comp(&ACTORS.david.user_id, "60.00", None);
        let nonce = [0x99; 32];
        let mk_cs = |sk: &SigningKey, e: &humoco_proto::LockEntry| {
            let lp = sk.verifying_key().to_bytes();
            let mut r = LockReceipt {
                kind: LockReceiptKind::ConflictSeen,
                lock_pub: lp,
                bucket: derive_bucket(&anchor_id, &lp),
                slot: e.slot,
                child_lock: e.child_lock,
                entry_hash: e.entry_hash().unwrap(),
                retain_until_quarter: retain_q,
                manifest_revision: 1,
                write_seq: 1,
                bucket_head: [1; 32],
                recipient_nonce: nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            r
        };
        let (term, _) = app
            .record_intent_server_receipts(
                &lid,
                &nonce,
                &[mk_cs(&sks[0], &comp1), mk_cs(&sks[1], &comp2)],
                &[comp1, comp2],
                current_unix_timestamp_ms(),
                Some(pw),
            )
            .unwrap();
        assert!(matches!(
            term,
            Some(IntentTerminalResolution::Conflicted { .. })
        ));
        app.with_wallet(|w| {
            let pair_ids: Vec<&str> = w
                .gossip_cache
                .proven_live_pairs
                .iter()
                .flat_map(|p| [p[0].t_id.as_str(), p[1].t_id.as_str()])
                .collect();
            assert!(
                pair_ids.contains(&tid1.as_str()) && pair_ids.contains(&tid2.as_str()),
                "both competing branches must be preserved in proven_live_pairs: {pair_ids:?}"
            );
        })
        .unwrap();
    });
}

#[test]
fn k2_m5_test_traces_never_enter_live_gossip_cache_and_cleanup_preserves_local_history() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k2-m5";
        let (mut app, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", pw);
        let (mut v_live, _) = mint_standard_voucher(&mut app, pw, "50.00", false, None);
        let fork = get_hash_from_slices(&[b"m5-fork"]);
        let eph =
            derive_owned_ephemeral_key(&ACTORS.alice.identity.signing_key, &[77u8; 32]).unwrap();
        let ds_t = get_ds_tag(
            &fork,
            &bs58::encode(eph.verifying_key().to_bytes()).into_string(),
        )
        .unwrap();
        let (tx_live, mut fp_live) = mk_sst_branch(
            &ACTORS.alice.identity.signing_key,
            &eph,
            &fork,
            &ds_t,
            "10.00",
            "2026-08-24T12:00:00Z",
            false,
        );
        fp_live.deletable_at = "2040-01-01T00:00:00Z".into();
        let mut fp_test = mk_sst_branch(
            &ACTORS.alice.identity.signing_key,
            &eph,
            &fork,
            &ds_t,
            "20.00",
            "2026-08-24T12:01:00Z",
            true,
        )
        .1;
        fp_test.deletable_at = "2041-01-01T00:00:00Z".into();
        v_live.transactions.push(tx_live);
        let w = app.get_wallet_mut().unwrap();
        w.voucher_store.vouchers.insert(
            "local-live-m5".into(),
            VoucherInstance {
                voucher: v_live,
                status: VoucherStatus::Active,
                local_instance_id: "local-live-m5".into(),
            },
        );
        assert_eq!(
            insert_foreign_gossip_trace(&mut w.gossip_cache, fp_live),
            ForeignGossipOutcome::Inserted
        );
        assert_eq!(
            insert_foreign_gossip_trace(&mut w.gossip_cache, fp_test),
            ForeignGossipOutcome::Rejected,
            "Test trace must NEVER enter Live OfflineGossipCache"
        );
        let rep = w.run_storage_cleanup(Some(10), 50).unwrap();
        assert_eq!(rep.limit_based_fingerprints_removed, 0);
        assert_eq!(
            w.gossip_cache.foreign_traces.len(),
            1,
            "Live trace must survive cleanup untouched while Test trace was never admitted"
        );
        assert!(
            w.gossip_cache
                .foreign_traces
                .iter()
                .all(|f| !f.non_redeemable_test_voucher)
        );
    });
}

#[test]
fn k2_m6_merge_proof_enforces_causal_predecessor_floor() {
    StrictEnvGuard::run(|| {
        let mut wallet = setup_in_memory_wallet(&ACTORS.bob.identity);
        let dir = TempDir::new().unwrap();
        let (mut alice, _) =
            setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "A", "pw");
        let alice_real = real_identity(&ACTORS.alice);
        set_mock_time(Some("2026-05-30T12:00:00Z".into()));
        let (v0, lid) = mint_standard_voucher(&mut alice, "pw", "100.00", false, None);
        let h0 = derive_holder_key(&v0, &alice_real.signing_key);
        set_mock_time(Some("2026-06-01T12:00:00Z".into()));
        let (mut v1, _) = v0
            .create_transfer_transaction(
                &REGULAR_TEST_STANDARD.0,
                &alice_real.user_id,
                &alice_real.signing_key,
                h0,
                &ACTORS.hacker.user_id,
                "100.00",
                None,
            )
            .unwrap();
        set_mock_time(Some("2026-06-02T12:00:00Z".into()));
        let h2 = wallet
            .rederive_secret_seed(&v1, &ACTORS.hacker.identity)
            .unwrap();
        let (v2_valid, _) = v1
            .create_transfer_transaction(
                &REGULAR_TEST_STANDARD.0,
                &ACTORS.hacker.user_id,
                &ACTORS.hacker.identity.signing_key,
                h2.clone(),
                &ACTORS.charlie.user_id,
                "100.00",
                None,
            )
            .unwrap();
        let tx_valid_a = v2_valid.transactions[2].clone();
        let fp_valid_a = create_fingerprint_for_transaction(&tx_valid_a, &v2_valid).unwrap();
        let fork = tx_valid_a.prev_hash.clone();
        let ds_tag = fp_valid_a.ds_tag.clone();
        v1.transactions.push(tx_valid_a.clone());
        set_mock_time(None);
        let local_lid = format!("m6-local-{lid}");
        wallet.voucher_store.vouchers.insert(
            local_lid.clone(),
            VoucherInstance {
                voucher: v1,
                status: VoucherStatus::Active,
                local_instance_id: local_lid,
            },
        );

        let mut decoys = Vec::new();
        for i in 0..16u8 {
            let (mut tx_b, fp_b) = mk_sst_branch(
                &ACTORS.hacker.signing_key,
                &h2,
                &fork,
                &ds_tag,
                &format!("{}.00", 10 + i),
                "2026-05-01T00:00:00Z",
                false,
            );
            tx_b.t_type = "gossip_soft_placeholder".into();
            decoys.push((tx_b, fp_b));
        }
        let mut init_p = create_proof_of_double_spend(
            ACTORS.hacker.user_id.clone(),
            fork.clone(),
            ds_tag.clone(),
            vec![tx_valid_a.clone(), decoys[0].0.clone()],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.alice.identity,
            false,
        )
        .unwrap();
        init_p.fingerprints = vec![fp_valid_a.clone(), decoys[0].1.clone()];
        resign_proof_of_double_spend(&mut init_p, &ACTORS.alice.identity).unwrap();
        let pid = init_p.proof_id.clone();
        wallet.import_proof(init_p, &ACTORS.bob.identity).unwrap();

        for decoy in decoys.iter().take(15).skip(1) {
            let mut inc = create_proof_of_double_spend(
                ACTORS.hacker.user_id.clone(),
                fork.clone(),
                ds_tag.clone(),
                vec![tx_valid_a.clone(), decoy.0.clone()],
                "2099-01-01T00:00:00Z".into(),
                &ACTORS.alice.identity,
                false,
            )
            .unwrap();
            inc.fingerprints = vec![fp_valid_a.clone(), decoy.1.clone()];
            resign_proof_of_double_spend(&mut inc, &ACTORS.alice.identity).unwrap();
            wallet.import_proof(inc, &ACTORS.bob.identity).unwrap();
        }
        let (mut plausible_tx, plausible_fp) = mk_sst_branch(
            &ACTORS.hacker.signing_key,
            &h2,
            &fork,
            &ds_tag,
            "99.00",
            "2026-06-02T13:00:00Z",
            false,
        );
        plausible_tx.t_type = "gossip_soft_placeholder".into();
        let plausible_tid = plausible_tx.t_id.clone();
        let mut plausible_inc = create_proof_of_double_spend(
            ACTORS.hacker.user_id.clone(),
            fork,
            ds_tag,
            vec![tx_valid_a, plausible_tx],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.alice.identity,
            false,
        )
        .unwrap();
        plausible_inc.fingerprints = vec![fp_valid_a, plausible_fp];
        resign_proof_of_double_spend(&mut plausible_inc, &ACTORS.alice.identity).unwrap();
        wallet
            .import_proof(plausible_inc, &ACTORS.bob.identity)
            .unwrap();

        let kept_tids: Vec<&str> = wallet.proof_store.proofs[&pid]
            .proof
            .conflicting_transactions
            .iter()
            .map(|t| t.t_id.as_str())
            .collect();
        assert_eq!(kept_tids.len(), 16);
        assert!(
            kept_tids.contains(&plausible_tid.as_str()),
            "causal floor must prioritize plausible 2026-06-02 branch over backdated 2026-05-01 decoys"
        );
    });
}
