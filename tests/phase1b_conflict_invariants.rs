//! Fail-First Regression Tests for Block C1 Phase 1B (`#3a`, `#3b`, `#11`, `#4`).
//!
//! 1. `#3a`: L2 conflict detection on received stealth/flexible vouchers must extract and flag the
//!    real foreign offender (`KnownOffender`), while self-clone stealth double-spends stay `Clean`.
//! 2. `#3b`: Honest L2-QC-confirmed winner must survive `record_checkout_upstream_conflict` and
//!    gossip/proof import (even with a forged earlier timestamp on the competing branch) and stay
//!    spendable, while losing/unrecorded branches stay quarantined & blocked.
//! 3. `#11`: In a 2-victim offline double-spend (Alice wins, Bob loses), Alice's local `Active`
//!    Earliest-Wins branch stays spendable without holding Bob's quarantined branch, while stale
//!    `Active` losers and Dave's third-party ingress remain blocked (`VoucherInQuarantine`).
//! 4. `#4`: Admission cap enforces `MAX_CONFLICT_BRANCHES` (`16` ok / `17` error) and cross-voucher
//!    `t_id` / `fork_point_prev_hash` framing under an unrelated `(ds_tag, sender_ephemeral_pub)`
//!    never quarantines, blocks, or links unrelated honest vouchers.

use std::collections::HashMap;

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::app_service::checkout::CheckoutChallengeContext;
use human_money_core::error::VoucherCoreError;
use human_money_core::models::conflict::{
    ConflictRole, ProofOfDoubleSpend, TransactionFingerprint, TrustStatus,
};
use human_money_core::models::layer2_api::{
    AnchorManifest, GenesisTicket, LockPubKey, LockReceipt, LockReceiptKind,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::models::voucher_standard_definition::PrivacyMode;
use human_money_core::services::conflict_manager::{
    MAX_CONFLICT_BRANCHES, create_fingerprint_for_transaction, derive_proof_id,
    encrypt_transaction_timestamp,
};
use human_money_core::services::crypto::{
    self, EphemeralKey, decode_bs58_fixed, derive_owned_ephemeral_key,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{self, sign_root_mig_auth};
use human_money_core::services::trap_manager::generate_sst_v5_proof;
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, derive_holder_key,
    setup_in_memory_wallet, setup_service_with_profile,
};
use human_money_core::wallet::coin_selection;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use human_money_core::{UserIdentity, VoucherStatus};
use humoco_proto::{AnchorAuthority, NominatedBy, derive_bucket, derive_slot, encode_quarter};
use rust_decimal::Decimal;
use tempfile::TempDir;

struct MockTimeGuard;

impl MockTimeGuard {
    fn set(rfc3339: &str) -> Self {
        human_money_core::utils::set_mock_time(Some(rfc3339.to_string()));
        Self
    }

    fn advance(&self, rfc3339: &str) {
        human_money_core::utils::set_mock_time(Some(rfc3339.to_string()));
    }
}

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        human_money_core::utils::set_mock_time(None);
    }
}

struct SignatureBypassGuard {
    prev: bool,
}

impl SignatureBypassGuard {
    fn run<T>(f: impl FnOnce() -> T) -> T {
        let prev = human_money_core::is_signature_bypass_active();
        let guard = Self { prev };
        human_money_core::set_signature_bypass(false);
        let out = f();
        drop(guard);
        out
    }
}

impl Drop for SignatureBypassGuard {
    fn drop(&mut self) {
        human_money_core::set_signature_bypass(self.prev);
    }
}

fn standards_toml_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn setup_public_standard() -> (
    human_money_core::models::voucher_standard_definition::VoucherStandardDefinition,
    String,
) {
    test_utils::create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.features.privacy_mode = PrivacyMode::Public;
    })
}

fn spend_and_decrypt(
    voucher: &Voucher,
    sender: &UserIdentity,
    sender_eph: &EphemeralKey,
    recipient: &UserIdentity,
    amount: &str,
    privacy: Option<bool>,
) -> (Voucher, EphemeralKey) {
    let std_def = if privacy == Some(false) {
        setup_public_standard().0
    } else {
        REGULAR_TEST_STANDARD.0.clone()
    };
    let (next_v, secrets) = voucher
        .create_transaction(
            &std_def,
            &sender.user_id,
            &sender.signing_key,
            sender_eph,
            &recipient.user_id,
            amount,
            privacy,
        )
        .unwrap();
    let r_seed = decode_bs58_fixed::<32>(&secrets.recipient_seed, "r_seed").unwrap();
    let recv_key = derive_owned_ephemeral_key(&recipient.signing_key, &r_seed).unwrap();
    (next_v, recv_key)
}

fn build_signed_proof(
    offender: &UserIdentity,
    txs: Vec<Transaction>,
    fingerprints: Vec<TransactionFingerprint>,
) -> ProofOfDoubleSpend {
    let reporter = &ACTORS.charlie;
    let ds_tag = txs[0].trap_data.as_ref().unwrap().ds_tag.clone();
    let eph = txs[0].sender_ephemeral_pub.as_deref().unwrap_or("");
    let comm_c = &txs[0].trap_data.as_ref().unwrap().commitment_c;
    let fork_prev = txs[0].prev_hash.clone();
    let proof_id = derive_proof_id(&offender.user_id, &ds_tag, eph, comm_c, false).unwrap();
    let mut proof = ProofOfDoubleSpend {
        fingerprints,
        relay_evidence: None,
        proof_id,
        offender_id: offender.user_id.clone(),
        fork_point_prev_hash: fork_prev,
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

#[allow(clippy::type_complexity)]
fn build_l2_committee_env(
    root: &std::path::Path,
) -> (
    AppService,
    AppService,
    AppService,
    [SigningKey; 3],
    SigningKey,
    AnchorManifest,
    [u8; 32],
    HashMap<String, String>,
) {
    let pw = "pw-phase1b";
    let (mut hacker, _) =
        setup_service_with_profile(&root.join("hacker"), &ACTORS.hacker, "Hacker", pw);
    let (mut alice, _) =
        setup_service_with_profile(&root.join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut charlie, _) =
        setup_service_with_profile(&root.join("charlie"), &ACTORS.charlie, "Charlie", pw);

    let keys = [
        SigningKey::from_bytes(&[61; 32]),
        SigningKey::from_bytes(&[62; 32]),
        SigningKey::from_bytes(&[63; 32]),
    ];
    let cmig = SigningKey::from_bytes(&[64; 32]);
    let gmig = SigningKey::from_bytes(&[65; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![
            test_utils::signed_server_entry(
                "https://s1.example/sync.php",
                "https://s1.example/locks",
                &keys[0],
                keys[0].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
            test_utils::signed_server_entry(
                "https://s2.example/sync.php",
                "https://s2.example/locks",
                &keys[1],
                keys[1].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
            test_utils::signed_server_entry(
                "https://s3.example/sync.php",
                "https://s3.example/locks",
                &keys[2],
                keys[2].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
        ],
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![gmig.verifying_key().to_bytes()],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    let tickets: Vec<GenesisTicket> = keys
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
    hacker
        .register_l2_anchor_template(manifest.clone(), tickets.clone(), Some(pw))
        .unwrap();
    alice
        .register_l2_anchor_template(manifest.clone(), tickets.clone(), Some(pw))
        .unwrap();
    charlie
        .register_l2_anchor_template(manifest.clone(), tickets, Some(pw))
        .unwrap();
    let standards = standards_toml_map();
    (
        hacker, alice, charlie, keys, cmig, manifest, anchor_id, standards,
    )
}

fn sign_checkout_receipts(
    keys: &[SigningKey; 3],
    ctx: &CheckoutChallengeContext,
    entries: &[String],
) -> Vec<LockReceipt> {
    let mut out = Vec::new();
    for entry_hex in entries {
        let entry = human_money_core::humoco_proto::LockEntry::from_wire_hex(entry_hex).unwrap();
        let entry_hash = entry.entry_hash().unwrap();
        for sk in &keys[1..3] {
            let lp = sk.verifying_key().to_bytes();
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub: lp,
                bucket: derive_bucket(&ctx.anchor_id, &lp),
                slot: entry.slot,
                child_lock: entry.child_lock,
                entry_hash,
                retain_until_quarter: ctx.manifest.retain_until_quarter,
                manifest_revision: ctx.manifest.revision,
                write_seq: 1,
                bucket_head: [0x77; 32],
                recipient_nonce: ctx.recipient_nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            out.push(r);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn mint_and_transfer_l2_pair(
    hacker: &mut AppService,
    pw: &str,
    cmig: &SigningKey,
    anchor_id: [u8; 32],
    recipient_a: &str,
    recipient_b: &str,
    standards: &HashMap<String, String>,
    privacy: Option<bool>,
    clock: Option<&MockTimeGuard>,
) -> (Voucher, Vec<u8>, Vec<u8>) {
    let dir_clone = TempDir::new().unwrap();
    let hacker_id = hacker.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    if let Some(c) = clock {
        c.advance("2026-01-01T10:00:00Z");
    }
    let mut v0 = hacker
        .create_new_voucher(
            standards.values().next().unwrap(),
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(hacker_id),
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
    let gsig = human_money_core::test_utils::create_guarantor_signature_with_time(
        &v0,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v0.creation_date,
    );
    let detached = human_money_core::models::signature::DetachedSignature::new(gsig);
    let gwallet = setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
    let gsig_bytes = gwallet
        .create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &v0,
            detached,
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    hacker
        .process_and_attach_signature(&gsig_bytes, standards, None, Some(pw))
        .unwrap();
    v0 = hacker
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|inst| inst.voucher.voucher_id == v0.voucher_id)
                .unwrap()
                .voucher
                .clone()
        })
        .unwrap();
    let init = &v0.transactions[0];
    let root_slot = derive_slot(
        &anchor_id,
        &decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
    );
    let gen_pub =
        decode_bs58_fixed::<32>(init.sender_ephemeral_pub.as_deref().unwrap(), "gp").unwrap();
    let rms = sign_root_mig_auth(cmig, &anchor_id, &root_slot, &gen_pub);
    hacker
        .register_l2_root_mig_sig(&init.t_id, rms, Some(pw))
        .unwrap();

    // Clone hacker's wallet state onto a second independent service before spend A
    let (mut hacker_clone, _) =
        setup_service_with_profile(dir_clone.path(), &ACTORS.hacker, "Hacker", pw);
    hacker_clone
        .register_l2_anchor_template(
            hacker
                .with_wallet(|w| {
                    w.profile
                        .l2_anchor_manifests
                        .values()
                        .next()
                        .unwrap()
                        .clone()
                })
                .unwrap(),
            vec![],
            Some(pw),
        )
        .unwrap();
    let init_causal = hacker
        .with_wallet(|w| w.profile.l2_causal_outputs.get(&init.t_id).cloned())
        .unwrap();
    let clone_wallet = hacker_clone.get_wallet_mut().unwrap();
    if let Some(cp) = init_causal {
        clone_wallet
            .profile
            .l2_causal_outputs
            .insert(init.t_id.clone(), cp);
    }
    clone_wallet.add_voucher_instance("v0-clone".into(), v0.clone(), VoucherStatus::Active);
    hacker_clone
        .flush_wallet_and_seal_for_test(Some(pw))
        .unwrap();
    hacker_clone
        .register_l2_root_mig_sig(&init.t_id, rms, Some(pw))
        .unwrap();

    let lid = hacker
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, i)| i.voucher.voucher_id == v0.voucher_id)
                .map(|(k, _)| k.clone())
                .unwrap()
        })
        .unwrap();

    if let Some(c) = clock {
        c.advance("2026-01-01T10:05:00Z");
    }
    let res_a = hacker
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: recipient_a.to_string(),
                sources: vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "100.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: privacy,
                wot_sync_json: None,
                contact_card_json: None,
            },
            standards,
            None,
            Some(pw),
            0,
        )
        .unwrap();

    if let Some(c) = clock {
        c.advance("2026-01-01T10:02:00Z");
    }
    let res_b = hacker_clone
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: recipient_b.to_string(),
                sources: vec![SourceTransfer {
                    local_instance_id: "v0-clone".into(),
                    amount_to_send: "100.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: privacy,
                wot_sync_json: None,
                contact_card_json: None,
            },
            standards,
            None,
            Some(pw),
            0,
        )
        .unwrap();

    (v0, res_a.bundle_bytes, res_b.bundle_bytes)
}

fn make_gossip_placeholder(
    prev_hash: &str,
    fp: &human_money_core::models::conflict::TransactionFingerprint,
) -> Transaction {
    Transaction {
        t_id: fp.t_id.clone(),
        t_type: "gossip_soft_placeholder".into(),
        prev_hash: prev_hash.to_string(),
        amount: "0.00 (Gossip)".into(),
        sender_ephemeral_pub: Some(fp.sender_ephemeral_pub.clone()),
        layer2_signature: Some(fp.layer2_signature.clone()),
        trap_data: Some(human_money_core::models::voucher::TrapData {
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

#[test]
fn test_3a_stealth_foreign_l2_conflict_exposes_offender_while_self_clone_stays_clean() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-phase1b";
        let (mut hacker, mut alice, _charlie, keys, cmig, manifest, anchor_id, standards) =
            build_l2_committee_env(dir.path());
        let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let (mut bob, _) =
            setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
        let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let (v0, bundle_a, bundle_b) = mint_and_transfer_l2_pair(
            &mut hacker,
            pw,
            &cmig,
            anchor_id,
            &bob_id,
            &alice_id,
            &standards,
            Some(true),
            None,
        );

        // Bob settles bundle_a on L2 (obtaining FirstWrite LockEntry for tx_A)
        let now_ms = 1_760_000_000_000u64;
        let (ctx_a, reqs_a) = bob
            .prepare_checkout_requests("p-a", &bundle_a, 0, now_ms, &HashMap::new(), Some(pw))
            .unwrap();
        let trusted: Vec<LockPubKey> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let receipts_a = sign_checkout_receipts(&keys, &ctx_a, &reqs_a[0].1.entries);
        bob.complete_checkout_purchase(
            "p-a",
            &bundle_a,
            &receipts_a,
            &[],
            &trusted,
            &[],
            std::slice::from_ref(&ACTORS.male_guarantor.identity.user_id),
            &standards,
            now_ms + 10,
            Some(pw),
        )
        .unwrap();
        let v_a = bob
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
        let causal_a = bob
            .with_wallet(|w| w.profile.l2_causal_outputs.clone())
            .unwrap();
        let rms_a = hacker
            .with_wallet(|w| {
                w.profile
                    .l2_root_mig_sigs
                    .get(&v0.transactions[0].t_id)
                    .map(|h| humoco_proto::decode_hex_fixed::<64>(h).unwrap())
            })
            .unwrap();
        let batch_a = l2_gateway::build_voucher_lock_batch(&v_a, 0, &causal_a, rms_a, 0).unwrap();
        let entry_a = batch_a.last().unwrap().clone();

        // Alice receives competing stealth bundle_b offline -> verify precondition that ds_tag enters own_fingerprints
        alice
            .receive_bundle(&bundle_b, &standards, None, Some(pw), false)
            .unwrap();
        let (alice_lid, v_fork_b) = alice
            .with_wallet(|w| {
                let (lid, inst) = w.voucher_store.vouchers.iter().next().unwrap();
                let ds = inst.voucher.transactions[1]
                    .trap_data
                    .as_ref()
                    .unwrap()
                    .ds_tag
                    .clone();
                assert!(
                    w.own_fingerprints.history.contains_key(&ds),
                    "precondition: received stealth ds_tag in own_fingerprints"
                );
                (lid.clone(), inst.voucher.clone())
            })
            .unwrap();

        // Alice reconciles hop 1 with entry_a -> MUST detect KnownOffender(Hacker)
        alice
            .get_wallet_mut()
            .unwrap()
            .reconcile_voucher_hop_entry(
                &ACTORS.alice.identity,
                &alice_lid,
                1,
                human_money_core::models::layer2_api::ObservedSlotState::Entry(&entry_a),
                Some(&manifest),
                0,
            )
            .unwrap();

        let hacker_id = hacker.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        assert!(
            matches!(
                alice.check_reputation(&hacker_id).unwrap(),
                TrustStatus::KnownOffender(_)
            ),
            "#3a: Foreign stealth double-spend via L2 must mark Hacker KnownOffender"
        );

        // Positive control: Hacker reconciles own stealth double-spend -> stays Clean (P1-OP-01)
        let hack_wallet = hacker.get_wallet_mut().unwrap();
        hack_wallet.add_voucher_instance("hack_b".into(), v_fork_b, VoucherStatus::Active);
        hack_wallet
            .reconcile_voucher_hop_entry(
                &ACTORS.hacker.identity,
                "hack_b",
                1,
                human_money_core::models::layer2_api::ObservedSlotState::Entry(&entry_a),
                Some(&manifest),
                0,
            )
            .unwrap();
        assert_eq!(
            hacker.check_reputation(&hacker_id).unwrap(),
            TrustStatus::Clean
        );
    });
}

#[test]
fn test_3b_honest_l2_qc_winner_survives_competing_conflict_and_stays_spendable() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-phase1b";
        let (mut hacker, mut alice, charlie, keys, cmig, _manifest, anchor_id, standards) =
            build_l2_committee_env(dir.path());
        let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let bob_id = ACTORS.bob.user_id.clone();
        let charlie_id = charlie
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();

        let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
        let (v0, bundle_a, _) = mint_and_transfer_l2_pair(
            &mut hacker,
            pw,
            &cmig,
            anchor_id,
            &alice_id,
            &bob_id,
            &standards,
            Some(true),
            Some(&clock),
        );
        clock.advance("2026-01-01T10:01:00Z");
        let hack_k0 = derive_holder_key(&v0, &ACTORS.hacker.identity.signing_key);
        let (v_fork_b, _) = spend_and_decrypt(
            &v0,
            &ACTORS.hacker.identity,
            &hack_k0,
            &ACTORS.bob.identity,
            "100.00",
            Some(true),
        );
        drop(clock);

        // Alice settles bundle_a with Q=2/3 L2 QC
        let now_ms = 1_760_000_000_000u64;
        let (ctx_a, reqs_a) = alice
            .prepare_checkout_requests("p-alice", &bundle_a, 0, now_ms, &HashMap::new(), Some(pw))
            .unwrap();
        let trusted: Vec<LockPubKey> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let receipts_a = sign_checkout_receipts(&keys, &ctx_a, &reqs_a[0].1.entries);
        alice
            .complete_checkout_purchase(
                "p-alice",
                &bundle_a,
                &receipts_a,
                &[],
                &trusted,
                &[],
                std::slice::from_ref(&ACTORS.male_guarantor.identity.user_id),
                &standards,
                now_ms + 10,
                Some(pw),
            )
            .unwrap();
        let alice_lid = alice
            .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
            .unwrap();
        let v_a = alice
            .with_wallet(|w| w.voucher_store.vouchers[&alice_lid].voucher.clone())
            .unwrap();

        let rms = hacker
            .with_wallet(|w| {
                w.profile
                    .l2_root_mig_sigs
                    .get(&v0.transactions[0].t_id)
                    .map(|h| humoco_proto::decode_hex_fixed::<64>(h).unwrap())
            })
            .unwrap();
        let mut causal = alice
            .with_wallet(|w| w.profile.l2_causal_outputs.clone())
            .unwrap();
        causal.insert(
            v_a.transactions[1].t_id.clone(),
            create_output_proof(&v_a, &hack_k0).unwrap(),
        );
        let entry_a = l2_gateway::build_voucher_lock_batch(&v_a, 0, &causal, rms, 0)
            .unwrap()
            .pop()
            .unwrap();

        let (mut bob, _) =
            setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);
        let proof = build_signed_proof(
            &ACTORS.hacker.identity,
            vec![
                v_a.transactions[1].clone(),
                v_fork_b.transactions[1].clone(),
            ],
            vec![
                create_fingerprint_for_transaction(&v_a.transactions[1], &v_a).unwrap(),
                create_fingerprint_for_transaction(&v_fork_b.transactions[1], &v_fork_b).unwrap(),
            ],
        );

        // 1. Offline proof with forged earlier tx_B must NOT quarantine L2-QC-confirmed v_a
        alice.import_proof(proof, Some(pw)).unwrap();
        alice
            .with_wallet(|w| {
                assert_eq!(
                    w.voucher_store.vouchers[&alice_lid].status,
                    VoucherStatus::Active
                );
                assert!(
                    w.assert_no_upstream_conflict(&v_a).is_ok(),
                    "#3b: L2-QC winner must pass assert_no_upstream_conflict"
                );
            })
            .unwrap();

        // 2. Negative control: Bob holding competing losing tx_B triggers conflict against entry_a & stays Quarantined/blocked
        let bob_wallet = bob.get_wallet_mut().unwrap();
        bob_wallet.add_voucher_instance(
            "bob_b".to_string(),
            v_fork_b.clone(),
            VoucherStatus::Active,
        );
        bob_wallet
            .reconcile_voucher_hop_entry(
                &ACTORS.bob.identity,
                "bob_b",
                1,
                human_money_core::models::layer2_api::ObservedSlotState::Entry(&entry_a),
                None,
                0,
            )
            .unwrap();
        assert!(matches!(
            bob_wallet.voucher_store.vouchers["bob_b"].status,
            VoucherStatus::Quarantined { .. }
        ));
        assert!(matches!(
            bob_wallet.assert_no_upstream_conflict(&v_fork_b),
            Err(VoucherCoreError::VoucherInQuarantine)
        ));

        // 3. Alice spends her L2-QC-confirmed v_a to Charlie cleanly!
        let spent = alice
            .create_transfer_bundle_with_l2_intents(
                MultiTransferRequest {
                    recipient_id: charlie_id,
                    sources: vec![SourceTransfer {
                        local_instance_id: alice_lid,
                        amount_to_send: "100.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(true),
                    wot_sync_json: None,
                    contact_card_json: None,
                },
                &standards,
                None,
                Some(pw),
                0,
            )
            .unwrap();
        assert!(!spent.bundle_bytes.is_empty());
    });
}

#[test]
fn test_11_two_victim_offline_winner_stays_spendable_while_loser_and_relay_stay_blocked() {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let creator = &ACTORS.guarantor1.identity;
    let hacker = &ACTORS.hacker.identity;
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (std_def, std_hash) = setup_public_standard();
    let v_mint = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(creator.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &creator.signing_key,
    )
    .unwrap();
    let creator_k0 = derive_holder_key(&v_mint, &creator.signing_key);
    clock.advance("2026-06-01T09:00:00Z");
    let (v0, hack_k0) =
        spend_and_decrypt(&v_mint, creator, &creator_k0, hacker, "100", Some(false));

    clock.advance("2026-06-01T10:00:00Z");
    let (v_alice, alice_k) = spend_and_decrypt(&v0, hacker, &hack_k0, alice, "100", Some(false));
    clock.advance("2026-06-01T10:05:00Z");
    let (v_bob, _) = spend_and_decrypt(&v0, hacker, &hack_k0, bob, "100", Some(false));
    clock.advance("2026-06-01T10:10:00Z");
    let (v_third, _) = spend_and_decrypt(
        &v0,
        hacker,
        &hack_k0,
        &ACTORS.charlie.identity,
        "100",
        Some(false),
    );
    drop(clock);

    let proof = build_signed_proof(
        hacker,
        vec![
            v_alice.transactions[2].clone(),
            v_bob.transactions[2].clone(),
        ],
        vec![
            create_fingerprint_for_transaction(&v_alice.transactions[2], &v_alice).unwrap(),
            create_fingerprint_for_transaction(&v_bob.transactions[2], &v_bob).unwrap(),
        ],
    );

    // Alice holds ONLY v_alice (Earliest-Wins winner) and imports {tx_alice, tx_bob}
    let mut w_alice = setup_in_memory_wallet(&ACTORS.alice);
    w_alice.add_voucher_instance("v_a".to_string(), v_alice.clone(), VoucherStatus::Active);
    w_alice.import_proof(proof.clone(), alice).unwrap();
    assert_eq!(
        w_alice.voucher_store.vouchers["v_a"].status,
        VoucherStatus::Active
    );
    w_alice
        .assert_no_upstream_conflict(&v_alice)
        .expect("#11: Honest offline 2-victim winner must pass assert_no_upstream_conflict");
    let plan = coin_selection::prepare_transfer_with_context(
        &w_alice,
        alice,
        Decimal::from(100),
        None,
        Some(false),
        &ACTORS.charlie.user_id,
        None,
    )
    .expect("#11: Coin selection must plan transfer with Alice's winning voucher");
    assert_eq!(plan.selected.len(), 1);
    let (v_to_charlie, _) = spend_and_decrypt(
        &v_alice,
        alice,
        &alice_k,
        &ACTORS.charlie.identity,
        "100",
        Some(false),
    );
    assert_eq!(v_to_charlie.transactions.len(), 4);

    // Negative control 1: Bob holding loser v_bob (even if artificially left Active!) is blocked
    let mut w_bob = setup_in_memory_wallet(&ACTORS.bob);
    w_bob.import_proof(proof.clone(), &ACTORS.bob).unwrap();
    w_bob.add_voucher_instance("v_b".to_string(), v_bob.clone(), VoucherStatus::Active);
    assert!(matches!(
        w_bob.assert_no_upstream_conflict(&v_bob),
        Err(VoucherCoreError::VoucherInQuarantine)
    ));
    assert!(matches!(
        w_bob.assert_no_upstream_conflict(&v_third),
        Err(VoucherCoreError::VoucherInQuarantine)
    ));

    // Negative control 2: Dave (third party owning neither branch) blocks incoming v_alice at ingress
    let mut w_dave = setup_in_memory_wallet(&ACTORS.david);
    w_dave.import_proof(proof, &ACTORS.david).unwrap();
    assert!(matches!(
        w_dave.assert_no_upstream_conflict(&v_alice),
        Err(VoucherCoreError::VoucherInQuarantine)
    ));
}

fn make_framed_fp(
    hacker: &UserIdentity,
    hack_k: &EphemeralKey,
    base_tx: &Transaction,
    base_fp: &human_money_core::models::conflict::TransactionFingerprint,
    victim_tid: &str,
) -> human_money_core::models::conflict::TransactionFingerprint {
    let blinding_h = hack_k.blinding_scalar().unwrap();
    let e_pt = hack_k.public_point().unwrap();
    let c_pt = hack_k.commitment_point().unwrap();
    let trap = generate_sst_v5_proof(
        &hacker.signing_key,
        &blinding_h,
        &e_pt,
        &c_pt,
        &base_fp.ds_tag,
        victim_tid,
        &base_fp.privacy_guard_hash,
    )
    .unwrap();
    let mut forged = base_fp.clone();
    forged.t_id = victim_tid.to_string();
    forged.commitment_c = trap.commitment_c;
    forged.trap_p = trap.trap_p;
    forged.sigma_c = trap.sigma_c;
    forged.sigma_z_x = trap.sigma_z_x;
    forged.sigma_z_h = trap.sigma_z_h;
    forged.encrypted_timestamp = encrypt_transaction_timestamp(&Transaction {
        t_id: victim_tid.to_string(),
        prev_hash: base_tx.prev_hash.clone(),
        t_time: base_tx.t_time.clone(),
        ..Default::default()
    })
    .unwrap();
    let tid_b = decode_bs58_fixed::<32>(victim_tid, "tid").unwrap();
    let eph_b = decode_bs58_fixed::<32>(&forged.sender_ephemeral_pub, "eph").unwrap();
    let digest = l2_gateway::calculate_l2_payload_hash_raw(
        &forged.layer2_voucher_id,
        &forged.ds_tag,
        &tid_b,
        &eph_b,
        &forged.commitment_c,
        &forged.trap_p,
        &forged.sigma_c,
        &forged.sigma_z_x,
        &forged.sigma_z_h,
        forged.encrypted_timestamp,
        forged.created_at_ms,
        None,
        &forged.privacy_guard_hash,
        forged.non_redeemable_test_voucher,
    );
    forged.layer2_signature = bs58::encode(hack_k.sign(&digest).to_bytes()).into_string();
    forged
}

#[test]
fn test_4a_proof_admission_cap_enforces_max_conflict_branches() {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let hacker = &ACTORS.hacker.identity;
    let (std_def, std_hash) = setup_public_standard();
    let hack_base = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(hacker.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &hacker.signing_key,
    )
    .unwrap();
    let hack_k = derive_holder_key(&hack_base, &hacker.signing_key);
    clock.advance("2026-01-01T10:01:00Z");
    let m1 = spend_and_decrypt(
        &hack_base,
        hacker,
        &hack_k,
        &ACTORS.david.identity,
        "50",
        Some(false),
    )
    .0;
    clock.advance("2026-01-01T10:02:00Z");
    let m2 = spend_and_decrypt(
        &hack_base,
        hacker,
        &hack_k,
        &ACTORS.charlie.identity,
        "50",
        Some(false),
    )
    .0;
    drop(clock);

    let hack_tx1 = m1.transactions[1].clone();
    let hack_tx2 = m2.transactions[1].clone();
    let fp1 = create_fingerprint_for_transaction(&hack_tx1, &m1).unwrap();
    let fp2 = create_fingerprint_for_transaction(&hack_tx2, &m2).unwrap();

    let mut cap16 = build_signed_proof(
        hacker,
        vec![hack_tx1.clone(), hack_tx2],
        vec![fp1.clone(), fp2],
    );
    for i in 2..MAX_CONFLICT_BRANCHES {
        let tid = crypto::get_hash(format!("branch-{i}"));
        let fp_i = make_framed_fp(hacker, &hack_k, &hack_tx1, &fp1, &tid);
        cap16
            .conflicting_transactions
            .push(make_gossip_placeholder(&hack_tx1.prev_hash, &fp_i));
        cap16.fingerprints.push(fp_i);
    }
    human_money_core::services::conflict_manager::resign_proof_of_double_spend(
        &mut cap16,
        &ACTORS.charlie.identity,
    )
    .unwrap();
    let mut w_cap = setup_in_memory_wallet(&ACTORS.bob);
    w_cap
        .import_proof(cap16.clone(), &ACTORS.bob)
        .expect("MAX_CONFLICT_BRANCHES (16) must import cleanly");

    let mut cap17 = cap16;
    let extra_tid = crypto::get_hash("branch-17");
    let extra_fp = make_framed_fp(hacker, &hack_k, &hack_tx1, &fp1, &extra_tid);
    cap17
        .conflicting_transactions
        .push(make_gossip_placeholder(&hack_tx1.prev_hash, &extra_fp));
    cap17.fingerprints.push(extra_fp);
    human_money_core::services::conflict_manager::resign_proof_of_double_spend(
        &mut cap17,
        &ACTORS.charlie.identity,
    )
    .unwrap();
    let err = w_cap
        .import_proof(cap17, &ACTORS.bob)
        .expect_err("17th branch must exceed admission cap");
    assert!(
        matches!(err, VoucherCoreError::ProofImport(ref m) if m.contains("exceeds the admission limit"))
    );
}

#[test]
fn test_4b_cross_voucher_tid_framing_leaves_unrelated_vouchers_clean() {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let hacker = &ACTORS.hacker.identity;
    let bob = &ACTORS.bob.identity;
    let (std_def, std_hash) = setup_public_standard();

    let make_honest = |creator: &UserIdentity| {
        Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(creator.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &creator.signing_key,
        )
        .unwrap()
    };
    let base1 = make_honest(&ACTORS.alice.identity);
    let base2 = make_honest(&ACTORS.charlie.identity);
    let base3 = make_honest(&ACTORS.david.identity);
    let hack_base = make_honest(hacker);

    clock.advance("2026-01-01T10:01:00Z");
    let k1 = derive_holder_key(&base1, &ACTORS.alice.identity.signing_key);
    let v1 = spend_and_decrypt(&base1, &ACTORS.alice.identity, &k1, bob, "50", Some(false)).0;
    let k2 = derive_holder_key(&base2, &ACTORS.charlie.identity.signing_key);
    let v2 = spend_and_decrypt(
        &base2,
        &ACTORS.charlie.identity,
        &k2,
        bob,
        "50",
        Some(false),
    )
    .0;
    let k3 = derive_holder_key(&base3, &ACTORS.david.identity.signing_key);
    let v3 = spend_and_decrypt(&base3, &ACTORS.david.identity, &k3, bob, "50", Some(false)).0;

    let hack_k = derive_holder_key(&hack_base, &hacker.signing_key);
    let m1 = spend_and_decrypt(
        &hack_base,
        hacker,
        &hack_k,
        &ACTORS.david.identity,
        "50",
        Some(false),
    )
    .0;
    clock.advance("2026-01-01T10:02:00Z");
    let m2 = spend_and_decrypt(
        &hack_base,
        hacker,
        &hack_k,
        &ACTORS.charlie.identity,
        "50",
        Some(false),
    )
    .0;
    drop(clock);

    let hack_tx1 = m1.transactions[1].clone();
    let hack_tx2 = m2.transactions[1].clone();
    let fp1 = create_fingerprint_for_transaction(&hack_tx1, &m1).unwrap();
    let fp2 = create_fingerprint_for_transaction(&hack_tx2, &m2).unwrap();

    let framed_fps = vec![
        fp1.clone(),
        fp2,
        make_framed_fp(hacker, &hack_k, &hack_tx1, &fp1, &v1.transactions[1].t_id),
        make_framed_fp(hacker, &hack_k, &hack_tx1, &fp1, &v2.transactions[1].t_id),
        make_framed_fp(hacker, &hack_k, &hack_tx1, &fp1, &v3.transactions[1].t_id),
    ];
    let framed_txs = vec![
        hack_tx1.clone(),
        hack_tx2,
        make_gossip_placeholder(&hack_tx1.prev_hash, &framed_fps[2]),
        make_gossip_placeholder(&hack_tx1.prev_hash, &framed_fps[3]),
        make_gossip_placeholder(&hack_tx1.prev_hash, &framed_fps[4]),
    ];
    let exploit_proof = build_signed_proof(hacker, framed_txs, framed_fps);

    let mut w_bob = setup_in_memory_wallet(&ACTORS.bob);
    w_bob.add_voucher_instance("v1".into(), v1.clone(), VoucherStatus::Active);
    w_bob.add_voucher_instance("v2".into(), v2.clone(), VoucherStatus::Active);
    w_bob.add_voucher_instance("v3".into(), v3.clone(), VoucherStatus::Active);
    w_bob
        .import_proof(exploit_proof.clone(), &ACTORS.bob)
        .unwrap();

    for lid in ["v1", "v2", "v3"] {
        assert_eq!(
            w_bob.voucher_store.vouchers[lid].status,
            VoucherStatus::Active,
            "{lid} must remain Active"
        );
        assert_eq!(
            w_bob.get_proof_id_for_voucher(lid),
            None,
            "{lid} must not link to unrelated framed proof"
        );
    }
    w_bob
        .assert_no_upstream_conflict(&v1)
        .expect("v1 must remain spendable");
    w_bob
        .assert_no_upstream_conflict(&v2)
        .expect("v2 must remain spendable");
    w_bob
        .assert_no_upstream_conflict(&v3)
        .expect("v3 must remain spendable");
    assert_eq!(
        w_bob.proof_store.proofs[&exploit_proof.proof_id].conflict_role,
        ConflictRole::Witness
    );
}

#[test]
fn single_sided_offline_witness_proof_blocks_until_local_override() {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let creator = &ACTORS.guarantor1.identity;
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (std_def, std_hash) = setup_public_standard();
    let v_mint = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(creator.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &creator.signing_key,
    )
    .unwrap();
    let creator_k = derive_holder_key(&v_mint, &creator.signing_key);
    clock.advance("2026-06-01T09:00:00Z");
    let (v_alice, _) = spend_and_decrypt(&v_mint, creator, &creator_k, alice, "100", Some(false));
    drop(clock);

    let last_tx = v_alice.transactions.last().unwrap().clone();
    let proof_id = "witness-single-sided-offline".to_string();
    let mut wallet = setup_in_memory_wallet(&ACTORS.bob);
    wallet.add_voucher_instance("v-alice".into(), v_alice.clone(), VoucherStatus::Active);
    wallet.proof_store.proofs.insert(
        proof_id.clone(),
        human_money_core::models::conflict::ProofStoreEntry {
            proof: ProofOfDoubleSpend {
                proof_id: proof_id.clone(),
                offender_id: "ephemeral:dummy".into(),
                fork_point_prev_hash: last_tx.prev_hash.clone(),
                ds_tag: last_tx.trap_data.as_ref().unwrap().ds_tag.clone(),
                conflicting_transactions: vec![last_tx],
                fingerprints: Vec::new(),
                relay_evidence: None,
                deletable_at: "2099-01-01T00:00:00Z".into(),
                reporter_id: bob.user_id.clone(),
                report_timestamp: "2026-01-01T00:00:00Z".into(),
                reporter_signature: "sig".into(),
                affected_voucher_name: None,
                voucher_standard_uuid: None,
                resolutions: None,
                non_redeemable_test_voucher: false,
            },
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: Default::default(),
        },
    );

    assert_eq!(
        wallet.assert_no_upstream_conflict(&v_alice),
        Err(VoucherCoreError::VoucherInQuarantine),
        "single-sided Witness proof without competing branch must fail closed"
    );

    wallet
        .proof_store
        .proofs
        .get_mut(&proof_id)
        .unwrap()
        .local_override = true;
    wallet
        .assert_no_upstream_conflict(&v_alice)
        .expect("local_override = true must lift the block");
}

fn setup_h1_split_hop_quarantine_wallet(
    conflict_tx_at_hop3: bool,
) -> (human_money_core::wallet::Wallet, Voucher) {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let creator = &ACTORS.guarantor1.identity;
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let (std_def, std_hash) = setup_public_standard();
    let v_mint = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(creator.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "100".into(),
                ..Default::default()
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        &std_def,
        &std_hash,
        &creator.signing_key,
    )
    .unwrap();
    let creator_k = derive_holder_key(&v_mint, &creator.signing_key);
    clock.advance("2026-06-01T09:00:00Z");
    let (v_hop1_win, alice_k) =
        spend_and_decrypt(&v_mint, creator, &creator_k, alice, "100", Some(false));
    clock.advance("2026-06-01T09:05:00Z");
    let (v_hop1_lose, _) = spend_and_decrypt(&v_mint, creator, &creator_k, bob, "100", Some(false));
    let hop1_win_tx = v_hop1_win.transactions.last().unwrap().clone();
    let hop1_lose_tx = v_hop1_lose.transactions.last().unwrap().clone();
    let mut v_90 = v_hop1_win.clone();
    let mut v_10_t2 = v_hop1_win.clone();
    clock.advance("2026-06-01T09:10:00Z");
    let (v_split_out, _) = Transaction::create(
        &v_hop1_win,
        &std_def,
        &alice.user_id,
        &alice.signing_key,
        &alice_k,
        &bob.user_id,
        "10",
        Some(false),
    )
    .unwrap();
    let split_tx = v_split_out.transactions.last().unwrap().clone();
    v_90.transactions.push(split_tx.clone());
    v_10_t2.transactions.push(split_tx);
    let mut t3_desc = hop1_lose_tx.clone();
    t3_desc.t_id = format!("{}_t3_desc", hop1_win_tx.t_id);
    t3_desc.t_type = "transfer".into();
    t3_desc.trap_data = None;
    let mut v_10_t3 = v_10_t2.clone();
    v_10_t3.transactions.push(t3_desc.clone());
    drop(clock);

    let fp_w = human_money_core::services::conflict_manager::create_fingerprint_for_transaction(
        &hop1_win_tx,
        &v_hop1_win,
    )
    .unwrap();
    let fp_l = human_money_core::services::conflict_manager::create_fingerprint_for_transaction(
        &hop1_lose_tx,
        &v_hop1_lose,
    )
    .unwrap();
    let conflict_tid = if conflict_tx_at_hop3 {
        t3_desc.t_id.clone()
    } else {
        hop1_win_tx.t_id.clone()
    };

    let mut wallet = setup_in_memory_wallet(&ACTORS.alice);
    wallet.add_voucher_instance("v_90".into(), v_90.clone(), VoucherStatus::Active);
    wallet.add_voucher_instance(
        "v_10_t3".into(),
        v_10_t3,
        VoucherStatus::Quarantined {
            reason: "L2 conflict test".into(),
            conflict_tx_id: Some(conflict_tid),
        },
    );
    wallet.proof_store.proofs.insert(
        "proof-hop1".into(),
        human_money_core::models::conflict::ProofStoreEntry {
            proof: ProofOfDoubleSpend {
                proof_id: "proof-hop1".into(),
                offender_id: creator.user_id.clone(),
                fork_point_prev_hash: hop1_win_tx.prev_hash.clone(),
                ds_tag: hop1_win_tx.trap_data.as_ref().unwrap().ds_tag.clone(),
                conflicting_transactions: vec![hop1_win_tx, hop1_lose_tx],
                fingerprints: vec![fp_w, fp_l],
                relay_evidence: None,
                deletable_at: "2099-01-01T00:00:00Z".into(),
                reporter_id: charlie.user_id.clone(),
                report_timestamp: "2026-06-01T09:15:00Z".into(),
                reporter_signature: "sig".into(),
                affected_voucher_name: None,
                voucher_standard_uuid: None,
                resolutions: None,
                non_redeemable_test_voucher: false,
            },
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Victim,
            origin: Default::default(),
        },
    );
    (wallet, v_90)
}

#[test]
fn h1_hop3_quarantined_split_sibling_preserves_hop1_winner_spendability() {
    let (wallet, v_90) = setup_h1_split_hop_quarantine_wallet(true);
    let res = wallet.assert_no_upstream_conflict(&v_90);
    assert!(
        res.is_ok(),
        "V_90 sharing Hop 1 MUST stay spendable when V_10 is quarantined only at Hop 3, got: {res:?}"
    );
}

#[test]
fn h1_hop1_quarantined_split_sibling_keeps_v90_blocked() {
    let (wallet, v_90) = setup_h1_split_hop_quarantine_wallet(false);
    assert_eq!(
        wallet.assert_no_upstream_conflict(&v_90),
        Err(VoucherCoreError::VoucherInQuarantine),
        "V_90 MUST stay blocked when V_10 (tip T3) is quarantined for the SAME Hop-1 conflict"
    );
}
