//! Fail-First & Wire-Freeze Invariant Tests for Wave 2 E5a & E5b:
//! - E5a: Cryptographic test-voucher vs live-voucher domain separation (`HMC_TX_AUTH_V5_TEST`,
//!   `HopPlaintextPayload` bit `0x04`, `TransactionFingerprint.non_redeemable_test_voucher`, and
//!   anti-relabelling guards across gossip, `import_proof`, SST V5, and L2 proofs).
//! - E5b: Explicit Ed25519 signature domain separation across all 9 Core signature contexts.

use std::collections::{HashMap, HashSet};

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::MnemonicLanguage;
use human_money_core::Wallet;
use human_money_core::app_service::AppService;
use human_money_core::error::{ValidationError, VoucherCoreError, WalletError};
use human_money_core::models::conflict::{ProofOfDoubleSpend, TransactionFingerprint};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::{SealValidationResult, WalletSeal};
use human_money_core::models::secure_container::{
    ContainerConfig, PayloadType, PrivacyMode, SecureContainer,
};
use human_money_core::models::storage_integrity::{IntegrityReport, LocalIntegrityRecord};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition};
use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::services::crypto::{
    EphemeralKey, SIG_DOMAIN_BUNDLE, SIG_DOMAIN_CONFLICT_PROOF, SIG_DOMAIN_CONTAINER,
    SIG_DOMAIN_ENDORSEMENT, SIG_DOMAIN_INTEGRITY, SIG_DOMAIN_SEAL, SIG_DOMAIN_STANDARD,
    SIG_DOMAIN_TX_SENDER, SIG_DOMAIN_VOUCHER_SIG, decode_bs58_fixed, derive_ed25519_keypair,
    derive_owned_ephemeral_key, ed25519_pk_to_curve_point, encode_base64, get_ds_tag, get_hash,
    sign_ed25519, sign_ed25519_domain,
};
use human_money_core::services::l2_gateway::{
    HMC_TX_AUTH_V5_DOMAIN, HMC_TX_AUTH_V5_TEST_DOMAIN, HOP_PLAINTEXT_LEN, HopPlaintextPayload,
    build_hop_lock_entry, calculate_l2_payload_hash_raw, derive_challenge_tag_bytes,
    extract_hop_aead_secret, extract_layer2_voucher_id, sign_root_mig_auth,
    verify_lock_entry_proof,
};
use human_money_core::services::utils::{current_unix_timestamp_ms, to_canonical_json};
use human_money_core::services::{
    bundle_processor, conflict_manager, trap_manager, voucher_validation,
};
use human_money_core::set_signature_bypass;
use human_money_core::test_utils::{
    self, ACTORS, FREETALER_STANDARD, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, TestUser,
    sign_fingerprint_with_key,
};
use human_money_core::wallet::instance::{VoucherInstance, VoucherStatus};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::{
    AnchorAuthority, AnchorManifest, GenesisTicket, NominatedBy, derive_anchor_mig_seed,
    derive_slot, encode_quarter,
};
use sha3::{Digest, Sha3_256};
use tempfile::tempdir;

struct SignatureBypassGuard {
    prev: bool,
}

impl SignatureBypassGuard {
    fn run<T>(f: impl FnOnce() -> T) -> T {
        let prev = human_money_core::is_signature_bypass_active();
        let guard = Self { prev };
        set_signature_bypass(false);
        let out = f();
        drop(guard);
        out
    }
}

impl Drop for SignatureBypassGuard {
    fn drop(&mut self) {
        set_signature_bypass(self.prev);
    }
}

fn freetaler_toml() -> String {
    toml::to_string(&FREETALER_STANDARD.0).expect("serialize FREETALER_STANDARD")
}

fn standards_map() -> HashMap<String, String> {
    HashMap::from([
        (
            FREETALER_STANDARD.0.immutable.identity.uuid.clone(),
            freetaler_toml(),
        ),
        (
            REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
            REGULAR_TEST_STANDARD_TOML.clone(),
        ),
    ])
}

fn setup_actor(
    dir: &std::path::Path,
    actor: &TestUser,
    name: &str,
    pw: &str,
) -> (AppService, String) {
    let (svc, _) = test_utils::setup_service_with_profile(dir, actor, name, pw);
    let id = svc.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    (svc, id)
}

fn mint_test_voucher_proof_pair(
    root: &std::path::Path,
    pw: &str,
) -> (
    AppService,
    AppService,
    AppService,
    String,
    ProofOfDoubleSpend,
) {
    let standards = standards_map();
    let freetaler = freetaler_toml();
    let (mut minter, minter_id) = setup_actor(&root.join("minter"), &ACTORS.alice, "Alice", pw);
    let (mut bob1, bob_id) = setup_actor(&root.join("bob1"), &ACTORS.bob, "Bob", pw);
    let (mut bob2, _) = setup_actor(&root.join("bob2"), &ACTORS.bob, "Bob", pw);
    let (mut relay_a, relay_a_id) =
        setup_actor(&root.join("relay_a"), &ACTORS.charlie, "Charlie", pw);
    let (mut relay_b, relay_b_id) = setup_actor(&root.join("relay_b"), &ACTORS.david, "David", pw);
    let (mut witness, witness_id) =
        setup_actor(&root.join("witness"), &ACTORS.victim, "Victim", pw);

    // 1. Alice mints a test-only voucher (FREETALER_STANDARD has test_only = true) and sends to Bob.
    let v_test = minter
        .create_new_voucher(
            &freetaler,
            NewVoucherData {
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                creator_profile: PublicProfile {
                    id: Some(minter_id.clone()),
                    ..Default::default()
                },
                validity_duration: Some("P3Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    assert!(v_test.non_redeemable_test_voucher);
    let v_test_lid = Wallet::calculate_local_instance_id(&v_test, &ACTORS.alice.user_id).unwrap();
    let b_to_bob = minter
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: bob_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: v_test_lid,
                    amount_to_send: "50.00".into(),
                }],
                ..Default::default()
            },
            &standards,
            None,
            Some(pw),
        )
        .unwrap();

    let bob1_res = bob1
        .receive_bundle(&b_to_bob.bundle_bytes, &standards, None, Some(pw), false)
        .unwrap();
    let bob2_res = bob2
        .receive_bundle(&b_to_bob.bundle_bytes, &standards, None, Some(pw), false)
        .unwrap();

    // 2. Bob double-spends V_test concurrently to Relay A and Relay B.
    let branch_a = bob1
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: relay_a_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: bob1_res.involved_vouchers[0].clone(),
                    amount_to_send: "50.00".into(),
                }],
                ..Default::default()
            },
            &standards,
            None,
            Some(pw),
        )
        .unwrap();
    let branch_b = bob2
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: relay_b_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: bob2_res.involved_vouchers[0].clone(),
                    amount_to_send: "50.00".into(),
                }],
                ..Default::default()
            },
            &standards,
            None,
            Some(pw),
        )
        .unwrap();

    relay_a
        .receive_bundle(&branch_a.bundle_bytes, &standards, None, Some(pw), false)
        .unwrap();
    relay_b
        .receive_bundle(&branch_b.bundle_bytes, &standards, None, Some(pw), false)
        .unwrap();

    // 3. Alice sends two unrelated live carrier vouchers to Relay A and Relay B so each relay
    //    gossips its received test-voucher spend fingerprint onwards to Witness (who never sees V_test).
    let mint_and_deliver_carrier =
        |issuer: &mut AppService, dest: &mut AppService, dest_id: &str| {
            let vc = issuer
                .create_new_voucher(
                    &REGULAR_TEST_STANDARD_TOML,
                    NewVoucherData {
                        nominal_value: ValueDefinition {
                            amount: "10.00".into(),
                            ..Default::default()
                        },
                        creator_profile: PublicProfile {
                            id: Some(minter_id.clone()),
                            ..Default::default()
                        },
                        validity_duration: Some("P3Y".into()),
                        ..Default::default()
                    },
                    Some(pw),
                )
                .unwrap();
            let lid = Wallet::calculate_local_instance_id(&vc, &ACTORS.alice.user_id).unwrap();
            let cb = issuer
                .create_transfer_bundle(
                    MultiTransferRequest {
                        recipient_id: dest_id.to_string(),
                        sources: vec![SourceTransfer {
                            local_instance_id: lid,
                            amount_to_send: "10.00".into(),
                        }],
                        ..Default::default()
                    },
                    &standards,
                    None,
                    Some(pw),
                )
                .unwrap();
            dest.receive_bundle(&cb.bundle_bytes, &standards, None, Some(pw), false)
                .unwrap()
                .involved_vouchers[0]
                .clone()
        };

    let carrier_a_lid = mint_and_deliver_carrier(&mut minter, &mut relay_a, &relay_a_id);
    let carrier_b_lid = mint_and_deliver_carrier(&mut minter, &mut relay_b, &relay_b_id);

    let gossip_a = relay_a
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: witness_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: carrier_a_lid,
                    amount_to_send: "10.00".into(),
                }],
                ..Default::default()
            },
            &standards,
            None,
            Some(pw),
        )
        .unwrap();
    let gossip_b = relay_b
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: witness_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: carrier_b_lid,
                    amount_to_send: "10.00".into(),
                }],
                ..Default::default()
            },
            &standards,
            None,
            Some(pw),
        )
        .unwrap();

    witness
        .receive_bundle(&gossip_a.bundle_bytes, &standards, None, Some(pw), false)
        .unwrap();
    witness
        .receive_bundle(&gossip_b.bundle_bytes, &standards, None, Some(pw), false)
        .unwrap();

    // Law 1 (Ein-Topf-Offline-Gossip): Test vouchers NEVER enter offline gossip, so witness
    // must receive ZERO Test traces and mint ZERO Test/Live proofs via gossip carriers.
    witness
        .with_wallet(|w| {
            assert!(
                w.proof_store.proofs.is_empty() && w.witness_proof_store.entries.is_empty(),
                "Law 1: Test vouchers must never enter gossip or mint proofs at an unrelated witness"
            );
            assert!(
                w.gossip_cache
                    .foreign_traces
                    .iter()
                    .all(|fp| !fp.non_redeemable_test_voucher),
                "Law 1: OfflineGossipCache must never hold Test voucher traces"
            );
        })
        .unwrap();

    // Forward Relay B's conflicting Test voucher branch to Relay A so Relay A detects the local
    // Test double-spend directly via `receive_bundle` and creates an authentic cryptographic Test
    // `ProofOfDoubleSpend` (`non_redeemable_test_voucher == true`) for downstream E5a/E5b tests.
    let test_b_lid = relay_b
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, inst)| inst.voucher.non_redeemable_test_voucher)
                .map(|(lid, _)| lid.clone())
                .expect("relay_b holds branch_b test voucher")
        })
        .unwrap();
    let relay_b_to_a = relay_b
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: relay_a_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: test_b_lid,
                    amount_to_send: "50.00".into(),
                }],
                ..Default::default()
            },
            &standards,
            None,
            Some(pw),
        )
        .unwrap();
    relay_a
        .receive_bundle(
            &relay_b_to_a.bundle_bytes,
            &standards,
            None,
            Some(pw),
            false,
        )
        .unwrap();
    let witness_proof = relay_a
        .with_wallet(|w| {
            assert_eq!(
                w.proof_store.proofs.len(),
                1,
                "Relay A seeing both conflicting Test branches must mint a Test ProofOfDoubleSpend"
            );
            w.proof_store.proofs.values().next().unwrap().proof.clone()
        })
        .unwrap();

    (relay_a, relay_b, witness, bob_id, witness_proof)
}

#[test]
fn e5a_gossip_witness_on_test_voucher_must_not_mint_live_offender_proof() {
    let dir = tempdir().unwrap();
    let pw = "pw-e5a-gossip";

    SignatureBypassGuard::run(|| {
        let (_ra, _rb, witness, bob_id, proof) = mint_test_voucher_proof_pair(dir.path(), pw);
        assert_eq!(proof.offender_id, bob_id);
        assert!(
            proof.non_redeemable_test_voucher,
            "E5a VIOLATION: Gossip-only witness without local voucher must still classify a test-voucher conflict as non_redeemable_test_voucher == true"
        );
        let status = witness.check_reputation(&bob_id).unwrap();
        assert!(
            !matches!(
                status,
                human_money_core::models::conflict::TrustStatus::KnownOffender(_)
            ),
            "Test-voucher conflict must not brand Bob as a KnownOffender for live vouchers: got {status:?}"
        );
    });
}

#[test]
fn e5a_import_proof_rejects_test_voucher_relabelled_as_live() {
    let dir = tempdir().unwrap();
    let pw = "pw-e5a-import";

    SignatureBypassGuard::run(|| {
        let (_ra, _rb, _witness, _bob_id, mut genuine_proof) =
            mint_test_voucher_proof_pair(dir.path(), pw);

        // Ensure baseline genuine test-voucher proof is flagged as test and imports cleanly.
        genuine_proof.non_redeemable_test_voucher = true;
        conflict_manager::resign_proof_of_double_spend(
            &mut genuine_proof,
            &ACTORS.charlie.identity,
        )
        .unwrap();
        let (mut clean_importer, _) = setup_actor(
            &dir.path().join("clean_importer"),
            &ACTORS.issuer,
            "Imp1",
            pw,
        );
        clean_importer
            .import_proof(genuine_proof.clone(), Some(pw))
            .expect("baseline test-voucher proof must import cleanly");

        // Attack: flip proof.non_redeemable_test_voucher to false and re-sign as attacker.
        let mut tampered = genuine_proof;
        tampered.non_redeemable_test_voucher = false;
        conflict_manager::resign_proof_of_double_spend(&mut tampered, &ACTORS.hacker.identity)
            .unwrap();

        let (mut victim_importer, _) = setup_actor(
            &dir.path().join("victim_importer"),
            &ACTORS.issuer,
            "Imp2",
            pw,
        );
        let res = victim_importer.import_proof(tampered, Some(pw));
        assert!(
            matches!(
                res,
                Err(VoucherCoreError::ProofImport(_))
                    | Err(VoucherCoreError::Wallet(
                        WalletError::InvariantViolation { .. }
                    ))
            ),
            "E5a VIOLATION: Relabelling a test-voucher proof as a live offender proof must be rejected, got {res:?}"
        );
    });
}

#[test]
fn e5b_ed25519_rejects_raw_undomained_and_cross_context_signatures() {
    SignatureBypassGuard::run(|| {
        let alice = &ACTORS.alice.identity;
        let state_hash = get_hash("state-e5b");

        // 1. WalletSeal with raw undomained Ed25519 signature over payload_hash
        let mut seal =
            WalletSeal::create_initial(&alice.user_id, alice, &state_hash, "inst-e5b").unwrap();
        // Baseline positive control: freshly created seal must verify Valid.
        assert_eq!(
            seal.verify_integrity(&alice.user_id, &alice.user_id, "inst-e5b")
                .unwrap(),
            SealValidationResult::Valid
        );
        let seal_hash = get_hash(to_canonical_json(&seal.payload).unwrap().as_bytes());
        let raw_seal_sig = sign_ed25519(&alice.signing_key, seal_hash.as_bytes());
        seal.signature = bs58::encode(raw_seal_sig.to_bytes()).into_string();
        assert_eq!(
            seal.verify_integrity(&alice.user_id, &alice.user_id, "inst-e5b")
                .unwrap(),
            SealValidationResult::InvalidSignature,
            "E5b VIOLATION: WalletSeal must reject raw undomained Ed25519 signature"
        );

        // 2. LocalIntegrityRecord with raw undomained Ed25519 signature over payload_hash
        let valid_seal =
            WalletSeal::create_initial(&alice.user_id, alice, &state_hash, "inst-e5b").unwrap();
        let item_hashes = HashMap::from([("vouchers".to_string(), get_hash("v"))]);
        let mut integrity =
            LocalIntegrityRecord::create_record(alice, &valid_seal, item_hashes.clone()).unwrap();
        // Baseline positive control: freshly created integrity record must verify Valid.
        assert_eq!(
            integrity
                .verify(&valid_seal, item_hashes.clone(), &alice.user_id)
                .unwrap(),
            IntegrityReport::Valid
        );
        let int_hash = get_hash(to_canonical_json(&integrity.payload).unwrap().as_bytes());
        let raw_int_sig = sign_ed25519(&alice.signing_key, int_hash.as_bytes());
        integrity.signature = bs58::encode(raw_int_sig.to_bytes()).into_string();
        assert_eq!(
            integrity
                .verify(&valid_seal, item_hashes, &alice.user_id)
                .unwrap(),
            IntegrityReport::InvalidSignature,
            "E5b VIOLATION: LocalIntegrityRecord must reject raw undomained Ed25519 signature"
        );

        // 3. SecureContainer with raw undomained Ed25519 signature over container.i
        let mut container = SecureContainer::seal(
            alice,
            &ContainerConfig::TargetDid(
                ACTORS.bob.user_id.clone(),
                human_money_core::models::secure_container::PrivacyMode::CleartextRouting,
            ),
            b"e5b-container-payload",
            PayloadType::Generic("e5b-test".to_string()),
        )
        .unwrap();
        // Baseline positive control
        container
            .verify_container_signature(&alice.user_id)
            .expect("freshly sealed container must verify");
        let raw_c_sig = sign_ed25519(&alice.signing_key, container.i.as_bytes());
        container.signature = encode_base64(&raw_c_sig.to_bytes());
        let c_err = container
            .verify_container_signature(&alice.user_id)
            .unwrap_err();
        assert_eq!(
            c_err,
            VoucherCoreError::Validation(ValidationError::InvalidContainerSignature),
            "E5b VIOLATION: SecureContainer must reject raw undomained Ed25519 signature"
        );
    });
}

// ============================================================================
// Expanded Wire-Freeze & Domain-Separation Invariants (E5a & E5b)
// ============================================================================

fn build_signed_fp(
    owner_sk: &SigningKey,
    prev_hash: &str,
    eph_seed: [u8; 32],
    branch: u8,
    non_redeemable_test_voucher: bool,
) -> TransactionFingerprint {
    let eph_key =
        derive_owned_ephemeral_key(owner_sk, &eph_seed).expect("derive_owned_ephemeral_key");
    let eph_pub = bs58::encode(eph_key.verifying_key().to_bytes()).into_string();
    let ds_tag = get_ds_tag(prev_hash, &eph_pub).expect("get_ds_tag");
    let t_id = bs58::encode([branch; 32]).into_string();
    let trap = trap_manager::generate_sst_v5_proof_with_rng(
        owner_sk,
        &eph_key.blinding_scalar().unwrap(),
        &eph_key.public_point().unwrap(),
        &eph_key.commitment_point().unwrap(),
        &ds_tag,
        &t_id,
        "",
        &[branch; 32],
    )
    .expect("generate_sst_v5_proof_with_rng");

    let mut fp = TransactionFingerprint {
        ds_tag,
        t_id,
        encrypted_timestamp: 123_456_789 + branch as u128,
        layer2_signature: String::new(),
        sender_ephemeral_pub: eph_pub,
        deletable_at: "2035-01-01T00:00:00Z".to_string(),
        commitment_c: trap.commitment_c,
        trap_p: trap.trap_p,
        sigma_c: trap.sigma_c,
        sigma_z_x: trap.sigma_z_x,
        sigma_z_h: trap.sigma_z_h,
        layer2_voucher_id: "00".repeat(32),
        privacy_guard_hash: String::new(),
        created_at_ms: 1_700_000_000_000,
        non_redeemable_test_voucher,
    };
    sign_fingerprint_with_key(&mut fp, &eph_key);
    fp
}

fn setup_l2_anchored_alice(
    dir: &std::path::Path,
    pw: &str,
) -> (AppService, AnchorManifest, [u8; 32], SigningKey) {
    let mut svc = AppService::new(dir).expect("AppService::new");
    svc.create_profile(
        "Alice",
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        pw,
        MnemonicLanguage::English,
        "alice-e5a-l2".to_string(),
        false,
        human_money_core::ProfileCreationOrigin::Fresh,
    )
    .expect("create_profile");

    let lock_sk = SigningKey::from_bytes(&[71u8; 32]);
    let admin_sk = SigningKey::from_bytes(&[72u8; 32]);
    let (_, alice_sk) = derive_ed25519_keypair(
        &ACTORS.alice.mnemonic,
        ACTORS.alice.passphrase,
        MnemonicLanguage::English,
    )
    .unwrap();
    let nonce = b"e5a-l2-test-nonce";
    let mig_seed = derive_anchor_mig_seed(&alice_sk.to_bytes(), nonce).unwrap();
    let cmig_sk = SigningKey::from_bytes(&mig_seed);
    let creator_mig_pub = cmig_sk.verifying_key().to_bytes();
    let g_mig_pub = SigningKey::from_bytes(&[99u8; 32])
        .verifying_key()
        .to_bytes();

    let now_secs = current_unix_timestamp_ms() / 1000;
    let retain_q = encode_quarter(2035, 4).unwrap();
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 1,
        servers: vec![test_utils::signed_server_entry(
            "https://l2.invalid/sync.php",
            "https://l2.invalid/humoco_sync_data",
            &admin_sk,
            lock_sk.verifying_key().to_bytes(),
            NominatedBy::Creator,
        )],
        authority: AnchorAuthority {
            creator_mig_pub,
            cosigner_mig_pubs: vec![g_mig_pub],
        },
        migration_chain: vec![],
        issued_at_ms: now_secs * 1000,
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    let mut ticket = GenesisTicket {
        anchor_id,
        retain_until_quarter: retain_q,
        issued_at: now_secs,
        lock_pub: lock_sk.verifying_key().to_bytes(),
        bound_root_slot: None,
        sig: [0u8; 64],
    };
    ticket.sig = lock_sk.sign(&ticket.digest()).to_bytes();
    svc.register_l2_anchor_template_with_nonce(
        manifest.clone(),
        vec![ticket],
        Some(nonce),
        Some(pw),
    )
    .expect("register_l2_anchor_template_with_nonce");

    (svc, manifest, anchor_id, cmig_sk)
}

#[test]
fn e5a_calculate_l2_payload_hash_raw_separates_live_and_test_domains() {
    let t_id_bytes = [0x11u8; 32];
    let sender_pub_bytes = [0x22u8; 32];
    let enc_ts = 123_456_789u128;
    let created_ms = 1_700_000_000_000u64;
    let l2_vid = "vid-e5a-kat";
    let ds_tag = "ds-e5a-kat";
    let c_str = "c-val";
    let p_str = "p-val";
    let sc_str = "sc-val";
    let zx_str = "zx-val";
    let zh_str = "zh-val";
    let deletable = "2099-01-01T00:00:00Z";
    let guard_hash = "pg-e5a-kat";

    let digest_live = calculate_l2_payload_hash_raw(
        l2_vid,
        ds_tag,
        &t_id_bytes,
        &sender_pub_bytes,
        c_str,
        p_str,
        sc_str,
        zx_str,
        zh_str,
        enc_ts,
        created_ms,
        Some(deletable),
        guard_hash,
        false,
    );
    let digest_test = calculate_l2_payload_hash_raw(
        l2_vid,
        ds_tag,
        &t_id_bytes,
        &sender_pub_bytes,
        c_str,
        p_str,
        sc_str,
        zx_str,
        zh_str,
        enc_ts,
        created_ms,
        Some(deletable),
        guard_hash,
        true,
    );

    assert_ne!(
        digest_live, digest_test,
        "HMC_TX_AUTH_V5 and HMC_TX_AUTH_V5_TEST MUST produce distinct payload hashes"
    );
    assert_eq!(
        digest_test,
        calculate_l2_payload_hash_raw(
            l2_vid,
            ds_tag,
            &t_id_bytes,
            &sender_pub_bytes,
            c_str,
            p_str,
            sc_str,
            zx_str,
            zh_str,
            enc_ts,
            created_ms,
            Some(deletable),
            guard_hash,
            true,
        )
    );

    let independent_kat = |domain: &[u8]| -> [u8; 32] {
        let enc_le = enc_ts.to_le_bytes();
        let ms_le = created_ms.to_le_bytes();
        let slices: &[&[u8]] = &[
            domain,
            l2_vid.as_bytes(),
            ds_tag.as_bytes(),
            &t_id_bytes,
            &sender_pub_bytes,
            c_str.as_bytes(),
            p_str.as_bytes(),
            sc_str.as_bytes(),
            zx_str.as_bytes(),
            zh_str.as_bytes(),
            &enc_le,
            &ms_le,
            deletable.as_bytes(),
            guard_hash.as_bytes(),
        ];
        let mut h = Sha3_256::new();
        for s in slices {
            h.update((s.len() as u32).to_le_bytes());
            h.update(s);
        }
        h.finalize().into()
    };

    assert_eq!(HMC_TX_AUTH_V5_DOMAIN, b"HMC_TX_AUTH_V5");
    assert_eq!(HMC_TX_AUTH_V5_TEST_DOMAIN, b"HMC_TX_AUTH_V5_TEST");
    assert_eq!(digest_live, independent_kat(b"HMC_TX_AUTH_V5"));
    assert_eq!(digest_test, independent_kat(b"HMC_TX_AUTH_V5_TEST"));
}

#[test]
fn e5a_hop_plaintext_flag_0x04_roundtrip_and_unknown_0x08_rejected() {
    let base = HopPlaintextPayload {
        is_genesis: false,
        non_redeemable_test_voucher: true,
        l2_voucher_id: [0x10u8; 32],
        commitment_c: [0x21u8; 32],
        trap_p: [0x32u8; 32],
        sigma_c: [0x43u8; 32],
        sigma_z_x: [0x54u8; 32],
        sigma_z_h: [0x65u8; 32],
        privacy_guard_hash: None,
        encrypted_timestamp: 9_876_543_210u128,
        created_at_ms: 1_700_000_000_000u64,
        deletable_at_ms: None,
        layer2_signature: [0x76u8; 64],
    };
    let mut buf_test = base.to_bytes().expect("encode test HopPlaintextPayload");
    assert_eq!(buf_test.len(), HOP_PLAINTEXT_LEN);
    assert_ne!(buf_test[0] & 0x04, 0, "flag bit 0x04 must be set for test");
    let decoded_test = HopPlaintextPayload::from_bytes(&buf_test).expect("decode test");
    assert!(decoded_test.non_redeemable_test_voucher);
    assert_eq!(decoded_test.l2_voucher_id, base.l2_voucher_id);

    let mut live_pt = base;
    live_pt.non_redeemable_test_voucher = false;
    let buf_live = live_pt.to_bytes().expect("encode live HopPlaintextPayload");
    assert_eq!(
        buf_live[0] & 0x04,
        0,
        "flag bit 0x04 must be clear for live"
    );
    let decoded_live = HopPlaintextPayload::from_bytes(&buf_live).expect("decode live");
    assert!(!decoded_live.non_redeemable_test_voucher);

    buf_test[0] |= 0x08;
    let err = HopPlaintextPayload::from_bytes(&buf_test)
        .expect_err("unknown flag bit 0x08 must fail closed");
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
        ),
        "expected SecurityViolation for unknown hop flag 0x08, got {err:?}"
    );
}

#[test]
fn e5a_verify_lock_entry_proof_rejects_test_vs_live_mismatch() {
    let dir = tempdir().unwrap();
    let pw = "pw-e5a-lock-proof";

    SignatureBypassGuard::run(|| {
        let (mut alice_svc, manifest, anchor_id, cmig) = setup_l2_anchored_alice(dir.path(), pw);
        let alice_id = alice_svc
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();

        let v_test = alice_svc
            .create_new_voucher(
                &freetaler_toml(),
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(alice_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "20.00".into(),
                        ..Default::default()
                    },
                    non_redeemable_test_voucher: true,
                    layer2_anchor: Some(anchor_id),
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();
        assert!(v_test.non_redeemable_test_voucher);

        let v_live = alice_svc
            .create_new_voucher(
                &REGULAR_TEST_STANDARD_TOML,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(alice_id),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "20.00".into(),
                        ..Default::default()
                    },
                    layer2_anchor: Some(anchor_id),
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();
        assert!(!v_live.non_redeemable_test_voucher);

        let outputs = alice_svc
            .with_wallet(|w| w.profile.l2_causal_outputs.clone())
            .unwrap();
        let verify_for = |v: &human_money_core::models::voucher::Voucher| {
            let init_ds = derive_challenge_tag_bytes(&v.transactions[0]).unwrap();
            let root_slot = derive_slot(&anchor_id, &init_ds);
            let init_eph = decode_bs58_fixed::<32>(
                v.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
                "sender_ephemeral_pub",
            )
            .unwrap();
            let rms = sign_root_mig_auth(&cmig, &anchor_id, &root_slot, &init_eph);
            let entry = build_hop_lock_entry(v, 0, &outputs, Some(rms), 0).unwrap();
            let l2_vid = extract_layer2_voucher_id(v).unwrap();
            let v_secret = extract_hop_aead_secret(v).unwrap();

            let hp_match = verify_lock_entry_proof(
                &entry,
                &anchor_id,
                &v_secret,
                &init_ds,
                &l2_vid,
                Some(&manifest.authority.creator_mig_pub),
                None,
                0,
                v.transactions[0].deletable_at.as_deref(),
                None,
                v.non_redeemable_test_voucher,
            )
            .expect("matching test/live flag must verify");
            assert_eq!(
                hp_match.non_redeemable_test_voucher,
                v.non_redeemable_test_voucher
            );

            let mismatch_err = verify_lock_entry_proof(
                &entry,
                &anchor_id,
                &v_secret,
                &init_ds,
                &l2_vid,
                Some(&manifest.authority.creator_mig_pub),
                None,
                0,
                v.transactions[0].deletable_at.as_deref(),
                None,
                !v.non_redeemable_test_voucher,
            )
            .expect_err("mismatched expected_non_redeemable_test_voucher must fail closed");
            assert!(
                matches!(
                    mismatch_err,
                    VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
                ),
                "expected SecurityViolation on test/live mismatch, got {mismatch_err:?}"
            );
        };

        verify_for(&v_test);
        verify_for(&v_live);
    });
}

#[test]
fn e5a_extract_sst_v5_identity_rejects_mixed_test_and_live_fingerprints() {
    SignatureBypassGuard::run(|| {
        let bob_sk = &ACTORS.bob.identity.signing_key;
        let expected_point = ed25519_pk_to_curve_point(&ACTORS.bob.identity.public_key).unwrap();
        let prev_hash = bs58::encode([0xABu8; 32]).into_string();
        let seed = [0x07u8; 32];

        let fp1_test = build_signed_fp(bob_sk, &prev_hash, seed, 1, true);
        let fp2_test = build_signed_fp(bob_sk, &prev_hash, seed, 2, true);
        let fp2_live = build_signed_fp(bob_sk, &prev_hash, seed, 2, false);

        assert!(trap_manager::fingerprints_conflict(&fp1_test, &fp2_test));
        let extracted = trap_manager::extract_sst_v5_identity(&fp1_test, &fp2_test)
            .expect("matching test fingerprints must extract Bob curve point");
        assert_eq!(extracted, expected_point);

        assert!(
            !trap_manager::fingerprints_conflict(&fp1_test, &fp2_live),
            "mixed test/live fingerprints must not report as conflicting"
        );
        let err = trap_manager::extract_sst_v5_identity(&fp1_test, &fp2_live).expect_err(
            "mixed test/live fingerprints must be rejected even if each is validly signed",
        );
        assert!(
            matches!(err, VoucherCoreError::Crypto(_)),
            "expected Crypto error on mixed test/live extraction, got {err:?}"
        );
    });
}

fn build_synthetic_ephemeral_tx(
    template: &Transaction,
    recipient_id: String,
    eph_key: &EphemeralKey,
    owner_sk: &SigningKey,
    ds_tag: &str,
    for_test: bool,
) -> Transaction {
    let eph_pub_32 = eph_key.verifying_key().to_bytes();
    let eph_pub = bs58::encode(eph_pub_32).into_string();
    let mut tx = template.clone();
    tx.sender_id = None;
    tx.sender_identity_signature = None;
    tx.sender_blinding_scalar = None;
    tx.recipient_id = recipient_id;
    tx.sender_ephemeral_pub = Some(eph_pub);
    tx.trap_data = None;
    tx.layer2_signature = None;
    tx.t_id = String::new();
    tx.t_id = get_hash(to_canonical_json(&tx).unwrap());

    let guard_hash = human_money_core::services::l2_gateway::privacy_guard_commitment(
        tx.privacy_guard.as_deref(),
    );
    let trap = trap_manager::generate_sst_v5_proof(
        owner_sk,
        &eph_key.blinding_scalar().unwrap(),
        &eph_key.public_point().unwrap(),
        &eph_key.commitment_point().unwrap(),
        ds_tag,
        &tx.t_id,
        &guard_hash,
    )
    .unwrap();
    let t_id_32 = decode_bs58_fixed::<32>(&tx.t_id, "t_id").unwrap();
    let enc_ts = conflict_manager::encrypt_transaction_timestamp(&tx).unwrap();
    let created_ms = human_money_core::services::utils::parse_timestamp_ms(&tx.t_time).unwrap();
    let payload_hash = calculate_l2_payload_hash_raw(
        "",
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
        &guard_hash,
        for_test,
    );
    tx.trap_data = Some(trap);
    tx.layer2_signature = Some(bs58::encode(eph_key.sign(&payload_hash).to_bytes()).into_string());
    tx
}

fn build_relabelling_variant_d(relay_a: &AppService) -> (Wallet, ProofOfDoubleSpend) {
    let mut local_v = relay_a
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|inst| inst.voucher.non_redeemable_test_voucher)
                .expect("relay_a must hold V_test")
                .voucher
                .clone()
        })
        .unwrap();
    assert!(local_v.non_redeemable_test_voucher);
    assert!(local_v.transactions.len() >= 2);

    let eph_key = derive_owned_ephemeral_key(&ACTORS.bob.identity.signing_key, &[9u8; 32])
        .expect("derive_owned_ephemeral_key");
    let eph_pub = bs58::encode(eph_key.verifying_key().to_bytes()).into_string();
    let prev_hash = local_v.transactions[1].prev_hash.clone();
    let ds_tag = get_ds_tag(&prev_hash, &eph_pub).unwrap();
    let template = local_v.transactions[1].clone();

    local_v.transactions[1] = build_synthetic_ephemeral_tx(
        &template,
        ACTORS.charlie.user_id.clone(),
        &eph_key,
        &ACTORS.bob.identity.signing_key,
        &ds_tag,
        true,
    );
    let fork_tx = build_synthetic_ephemeral_tx(
        &template,
        ACTORS.david.user_id.clone(),
        &eph_key,
        &ACTORS.bob.identity.signing_key,
        &ds_tag,
        false,
    );
    let fork_tx_2 = build_synthetic_ephemeral_tx(
        &template,
        ACTORS.victim.user_id.clone(),
        &eph_key,
        &ACTORS.bob.identity.signing_key,
        &ds_tag,
        false,
    );

    let (mut wallet_d, _) = Wallet::new_from_mnemonic(
        &ACTORS.charlie.mnemonic,
        ACTORS.charlie.passphrase,
        MnemonicLanguage::English,
        "var-d-inst".to_string(),
        false,
    )
    .unwrap();
    wallet_d.voucher_store.vouchers.insert(
        "local-v-test".to_string(),
        VoucherInstance {
            voucher: local_v,
            status: VoucherStatus::Active,
            local_instance_id: "local-v-test".to_string(),
        },
    );

    let mut fork_txs = vec![fork_tx, fork_tx_2];
    let fps = human_money_core::test_utils::sign_proof_fingerprints(&mut fork_txs, &eph_key);
    let mut var_d = conflict_manager::create_proof_of_double_spend(
        ACTORS.bob.user_id.clone(),
        prev_hash,
        ds_tag,
        fork_txs,
        "2035-01-01T00:00:00Z".to_string(),
        &ACTORS.hacker.identity,
        false,
    )
    .unwrap();
    var_d.fingerprints = fps;
    conflict_manager::resign_proof_of_double_spend(&mut var_d, &ACTORS.hacker.identity).unwrap();
    (wallet_d, var_d)
}

#[test]
fn e5a_import_proof_rejects_test_to_live_relabelling_all_variants() {
    let dir = tempdir().unwrap();
    let pw = "pw-e5a-relabelling";

    SignatureBypassGuard::run(|| {
        let (relay_a, _rb, _witness, _bob_id, mut genuine_proof) =
            mint_test_voucher_proof_pair(dir.path(), pw);

        // Positive baseline: honest test proof imports cleanly.
        genuine_proof.non_redeemable_test_voucher = true;
        conflict_manager::resign_proof_of_double_spend(
            &mut genuine_proof,
            &ACTORS.charlie.identity,
        )
        .unwrap();
        let (mut ok_imp, _) = setup_actor(&dir.path().join("ok_imp"), &ACTORS.issuer, "OkImp", pw);
        ok_imp
            .import_proof(genuine_proof.clone(), Some(pw))
            .expect("baseline test proof must import cleanly");

        // Variant (a): proof flipped to false, fingerprints still true -> ProofImport.
        let mut var_a = genuine_proof.clone();
        var_a.non_redeemable_test_voucher = false;
        conflict_manager::resign_proof_of_double_spend(&mut var_a, &ACTORS.hacker.identity)
            .unwrap();
        let (mut imp_a, _) = setup_actor(&dir.path().join("imp_a"), &ACTORS.issuer, "ImpA", pw);
        assert!(
            matches!(
                imp_a.import_proof(var_a, Some(pw)),
                Err(VoucherCoreError::ProofImport(_))
            ),
            "Variant (a) MUST fail with ProofImport"
        );

        // Variant (b): proof & fingerprints flipped to false (original L2 sigs under test domain) -> Gate 3b InvariantViolation.
        let mut var_b = genuine_proof.clone();
        var_b.non_redeemable_test_voucher = false;
        for fp in &mut var_b.fingerprints {
            fp.non_redeemable_test_voucher = false;
        }
        conflict_manager::resign_proof_of_double_spend(&mut var_b, &ACTORS.hacker.identity)
            .unwrap();
        let (mut imp_b, _) = setup_actor(&dir.path().join("imp_b"), &ACTORS.issuer, "ImpB", pw);
        let res_b = imp_b.import_proof(var_b, Some(pw));
        assert!(
            matches!(
                res_b,
                Err(VoucherCoreError::Wallet(
                    WalletError::InvariantViolation { .. }
                ))
            ),
            "Variant (b) MUST fail Gate 3b SST V5 extraction with InvariantViolation, got {res_b:?}"
        );

        // Variant (c): stripped fingerprints + ephemeral:<pk> + false -> Gate 3c Wallet::InvariantViolation.
        let eph_pub_c = genuine_proof.conflicting_transactions[0]
            .sender_ephemeral_pub
            .clone()
            .unwrap();
        let var_c = conflict_manager::create_proof_of_double_spend(
            format!("ephemeral:{eph_pub_c}"),
            genuine_proof.fork_point_prev_hash.clone(),
            genuine_proof.ds_tag.clone(),
            genuine_proof.conflicting_transactions.clone(),
            genuine_proof.deletable_at.clone(),
            &ACTORS.hacker.identity,
            false,
        )
        .unwrap();
        let (mut imp_c, _) = setup_actor(&dir.path().join("imp_c"), &ACTORS.issuer, "ImpC", pw);
        assert!(
            matches!(
                imp_c.import_proof(var_c, Some(pw)),
                Err(VoucherCoreError::Wallet(
                    WalletError::InvariantViolation { .. }
                ))
            ),
            "Variant (c) MUST fail Gate 3c with InvariantViolation"
        );

        // Variant (d): local test voucher present in wallet + did:key false proof with valid live sig -> Gate 4 ProofImport.
        let (mut wallet_d, var_d) = build_relabelling_variant_d(&relay_a);
        let res_d = wallet_d.import_proof(var_d, &ACTORS.issuer.identity);
        assert!(
            matches!(res_d, Err(VoucherCoreError::ProofImport(_))),
            "Variant (d) MUST fail Gate 4 local test-voucher check with ProofImport, got {res_d:?}"
        );
    });
}

#[test]
fn e5b_all_nine_domain_tags_are_distinct_and_prefix_free() {
    let all_domains: [&[u8]; 9] = [
        SIG_DOMAIN_TX_SENDER,
        SIG_DOMAIN_VOUCHER_SIG,
        SIG_DOMAIN_BUNDLE,
        SIG_DOMAIN_CONTAINER,
        SIG_DOMAIN_SEAL,
        SIG_DOMAIN_INTEGRITY,
        SIG_DOMAIN_CONFLICT_PROOF,
        SIG_DOMAIN_ENDORSEMENT,
        SIG_DOMAIN_STANDARD,
    ];
    let mut unique = HashSet::new();
    for &dom in &all_domains {
        assert!(!dom.is_empty(), "domain tag must be non-empty");
        assert!(dom.is_ascii(), "domain tag must be pure ASCII");
        assert_eq!(
            dom.last().copied(),
            Some(b':'),
            "domain tag must end with ':'"
        );
        assert!(
            !dom[..dom.len() - 1].contains(&b':'),
            "domain tag must not contain ':' before final terminator: {:?}",
            std::str::from_utf8(dom)
        );
        assert!(unique.insert(dom), "duplicate domain tag found");
    }
    assert_eq!(unique.len(), 9);
}

fn assert_tx_voucher_bundle_container_domains(
    voucher: &human_money_core::models::voucher::Voucher,
) -> usize {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;

    // 1. SIG_DOMAIN_TX_SENDER (Transaction.sender_identity_signature)
    let mut tx = voucher.transactions[0].clone();
    voucher_validation::verify_transaction_core_integrity(&tx)
        .expect("baseline TX_SENDER must verify");
    let t_id_32 = decode_bs58_fixed::<32>(&tx.t_id, "t_id").unwrap();
    let raw_tx_sig = sign_ed25519(&alice.signing_key, &t_id_32);
    let xdom_tx_sig = sign_ed25519_domain(&alice.signing_key, SIG_DOMAIN_VOUCHER_SIG, &t_id_32);
    for sig in [raw_tx_sig, xdom_tx_sig] {
        tx.sender_identity_signature = Some(bs58::encode(sig.to_bytes()).into_string());
        assert!(matches!(
            voucher_validation::verify_transaction_core_integrity(&tx),
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(_)
            ))
        ));
    }

    // 2. SIG_DOMAIN_VOUCHER_SIG (VoucherSignature)
    voucher_validation::verify_signatures(voucher, &FREETALER_STANDARD.0)
        .expect("baseline VOUCHER_SIG must verify");
    let sig_id_bytes = voucher.signatures[0].signature_id.as_bytes();
    let raw_vsig = sign_ed25519(&alice.signing_key, sig_id_bytes);
    let xdom_vsig = sign_ed25519_domain(&alice.signing_key, SIG_DOMAIN_TX_SENDER, sig_id_bytes);
    for sig in [raw_vsig, xdom_vsig] {
        let mut bad_v = voucher.clone();
        bad_v.signatures[0].signature = bs58::encode(sig.to_bytes()).into_string();
        assert!(matches!(
            voucher_validation::verify_signatures(&bad_v, &FREETALER_STANDARD.0),
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidSignature { .. }
            ))
        ));
    }

    // 3. SIG_DOMAIN_BUNDLE (TransactionBundle inner sender_signature)
    let (ok_bundle_bytes, bundle) = bundle_processor::create_and_encrypt_bundle(
        alice,
        vec![voucher.clone()],
        &bob.user_id,
        None,
        vec![],
        vec![],
        None,
    )
    .unwrap();
    bundle_processor::open_and_verify_bundle(bob, &ok_bundle_bytes)
        .expect("baseline BUNDLE must verify");
    let raw_bsig = sign_ed25519(&alice.signing_key, bundle.bundle_id.as_bytes());
    let xdom_bsig = sign_ed25519_domain(
        &alice.signing_key,
        SIG_DOMAIN_CONTAINER,
        bundle.bundle_id.as_bytes(),
    );
    for sig in [raw_bsig, xdom_bsig] {
        let mut bad_b = bundle.clone();
        bad_b.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        let wrapped = SecureContainer::seal(
            alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &serde_json::to_vec(&bad_b).unwrap(),
            PayloadType::TransactionBundle,
        )
        .unwrap();
        let wrapped_bytes = serde_json::to_vec(&wrapped).unwrap();
        assert_eq!(
            bundle_processor::open_and_verify_bundle(bob, &wrapped_bytes).unwrap_err(),
            VoucherCoreError::Validation(ValidationError::InvalidBundleSignature)
        );
    }

    // 4. SIG_DOMAIN_CONTAINER (SecureContainer)
    let mut container = SecureContainer::seal(
        alice,
        &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::CleartextRouting),
        b"e5b-9-container",
        PayloadType::Generic("e5b-9".to_string()),
    )
    .unwrap();
    container
        .verify_container_signature(&alice.user_id)
        .expect("baseline CONTAINER must verify");
    let raw_csig = sign_ed25519(&alice.signing_key, container.i.as_bytes());
    let xdom_csig = sign_ed25519_domain(
        &alice.signing_key,
        SIG_DOMAIN_BUNDLE,
        container.i.as_bytes(),
    );
    for sig in [raw_csig, xdom_csig] {
        container.signature = encode_base64(&sig.to_bytes());
        assert_eq!(
            container
                .verify_container_signature(&alice.user_id)
                .unwrap_err(),
            VoucherCoreError::Validation(ValidationError::InvalidContainerSignature)
        );
    }
    4
}

fn assert_seal_integrity_domains() -> usize {
    let alice = &ACTORS.alice.identity;
    let state_hash = get_hash("state-e5b-9");

    // 5. SIG_DOMAIN_SEAL (WalletSeal)
    let mut seal =
        WalletSeal::create_initial(&alice.user_id, alice, &state_hash, "inst-e5b-9").unwrap();
    assert_eq!(
        seal.verify_integrity(&alice.user_id, &alice.user_id, "inst-e5b-9")
            .unwrap(),
        SealValidationResult::Valid
    );
    let seal_hash = get_hash(to_canonical_json(&seal.payload).unwrap().as_bytes());
    let raw_ssig = sign_ed25519(&alice.signing_key, seal_hash.as_bytes());
    let xdom_ssig = sign_ed25519_domain(
        &alice.signing_key,
        SIG_DOMAIN_INTEGRITY,
        seal_hash.as_bytes(),
    );
    for sig in [raw_ssig, xdom_ssig] {
        seal.signature = bs58::encode(sig.to_bytes()).into_string();
        assert_eq!(
            seal.verify_integrity(&alice.user_id, &alice.user_id, "inst-e5b-9")
                .unwrap(),
            SealValidationResult::InvalidSignature
        );
    }

    // 6. SIG_DOMAIN_INTEGRITY (LocalIntegrityRecord)
    let valid_seal =
        WalletSeal::create_initial(&alice.user_id, alice, &state_hash, "inst-e5b-9").unwrap();
    let item_hashes = HashMap::from([("vouchers".to_string(), get_hash("v"))]);
    let mut integrity =
        LocalIntegrityRecord::create_record(alice, &valid_seal, item_hashes.clone()).unwrap();
    assert_eq!(
        integrity
            .verify(&valid_seal, item_hashes.clone(), &alice.user_id)
            .unwrap(),
        IntegrityReport::Valid
    );
    assert!(integrity.verify_signature(&alice.user_id).unwrap());
    let int_hash = get_hash(to_canonical_json(&integrity.payload).unwrap().as_bytes());
    let raw_isig = sign_ed25519(&alice.signing_key, int_hash.as_bytes());
    let xdom_isig = sign_ed25519_domain(&alice.signing_key, SIG_DOMAIN_SEAL, int_hash.as_bytes());
    for sig in [raw_isig, xdom_isig] {
        integrity.signature = bs58::encode(sig.to_bytes()).into_string();
        assert_eq!(
            integrity
                .verify(&valid_seal, item_hashes.clone(), &alice.user_id)
                .unwrap(),
            IntegrityReport::InvalidSignature
        );
        assert!(!integrity.verify_signature(&alice.user_id).unwrap());
    }
    2
}

fn assert_conflict_endorsement_standard_domains(dir: &std::path::Path, pw: &str) -> usize {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;

    // 7. SIG_DOMAIN_CONFLICT_PROOF (ProofOfDoubleSpend reporter signature)
    let (_ra, _rb, _witness, _bob_id, proof) =
        mint_test_voucher_proof_pair(&dir.join("conflict"), pw);
    conflict_manager::verify_reporter_signature(&proof)
        .expect("baseline CONFLICT_PROOF must verify");
    let digest = conflict_manager::compute_proof_reporter_digest(&proof).unwrap();
    let reporter_sk = &ACTORS.victim.identity.signing_key;
    let raw_psig = sign_ed25519(reporter_sk, digest.as_bytes());
    let xdom_psig = sign_ed25519_domain(reporter_sk, SIG_DOMAIN_ENDORSEMENT, digest.as_bytes());
    for sig in [raw_psig, xdom_psig] {
        let mut bad_proof = proof.clone();
        bad_proof.reporter_signature = bs58::encode(sig.to_bytes()).into_string();
        assert!(matches!(
            conflict_manager::verify_reporter_signature(&bad_proof),
            Err(VoucherCoreError::ProofImport(_))
        ));
    }

    // 8. SIG_DOMAIN_ENDORSEMENT (ResolutionEndorsement)
    let endorsement = conflict_manager::create_and_sign_resolution_endorsement(
        &proof.proof_id,
        bob,
        Some("reimbursed".to_string()),
    )
    .unwrap();
    let (mut w_ok, _) = Wallet::new_from_mnemonic(
        &ACTORS.issuer.mnemonic,
        ACTORS.issuer.passphrase,
        MnemonicLanguage::English,
        "end-ok".to_string(),
        false,
    )
    .unwrap();
    w_ok.import_proof(proof.clone(), &ACTORS.issuer.identity)
        .unwrap();
    w_ok.add_resolution_endorsement(endorsement.clone())
        .expect("baseline ENDORSEMENT must verify");

    let end_id_bytes = endorsement.endorsement_id.as_bytes();
    let raw_esig = sign_ed25519(&bob.signing_key, end_id_bytes);
    let xdom_esig = sign_ed25519_domain(&bob.signing_key, SIG_DOMAIN_CONFLICT_PROOF, end_id_bytes);
    for sig in [raw_esig, xdom_esig] {
        let mut bad_end = endorsement.clone();
        bad_end.endorser_signature = bs58::encode(sig.to_bytes()).into_string();
        let (mut w_bad, _) = Wallet::new_from_mnemonic(
            &ACTORS.issuer.mnemonic,
            ACTORS.issuer.passphrase,
            MnemonicLanguage::English,
            "end-bad".to_string(),
            false,
        )
        .unwrap();
        w_bad
            .import_proof(proof.clone(), &ACTORS.issuer.identity)
            .unwrap();
        let res_end = w_bad.add_resolution_endorsement(bad_end);
        assert!(
            matches!(
                res_end,
                Err(VoucherCoreError::Wallet(
                    WalletError::InvariantViolation { .. }
                ))
            ),
            "expected WalletError::InvariantViolation on bad endorsement sig, got {res_end:?}"
        );
    }

    // 9. SIG_DOMAIN_STANDARD (VoucherStandardDefinition)
    let mut std_def: VoucherStandardDefinition = toml::from_str(&freetaler_toml()).unwrap();
    assert!(
        std_def.verify_signature().unwrap(),
        "baseline STANDARD must verify"
    );
    std_def.immutable.identity.issuer_id = alice.user_id.clone();
    std_def.sign(&alice.signing_key).unwrap();
    assert!(
        std_def.verify_signature().unwrap(),
        "Alice-signed standard must verify before tamper"
    );
    let logic_hash_alice = std_def.compute_logic_hash().unwrap();
    let raw_std_sig = sign_ed25519(&alice.signing_key, logic_hash_alice.as_bytes());
    let xdom_std_sig = sign_ed25519_domain(
        &alice.signing_key,
        SIG_DOMAIN_VOUCHER_SIG,
        logic_hash_alice.as_bytes(),
    );
    for sig in [raw_std_sig, xdom_std_sig] {
        let mut bad_sig = std_def.signature.clone().unwrap();
        bad_sig.signature = bs58::encode(sig.to_bytes()).into_string();
        std_def.signature = Some(bad_sig);
        assert!(
            !std_def.verify_signature().unwrap(),
            "STANDARD must reject raw/cross-domain signature"
        );
    }
    3
}

#[test]
fn e5b_all_nine_contexts_reject_raw_undomained_signature_and_cross_domain_replay() {
    let dir = tempdir().unwrap();
    let pw = "pw-e5b-9";

    SignatureBypassGuard::run(|| {
        let (mut alice_svc, alice_id) =
            setup_actor(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
        let voucher = alice_svc
            .create_new_voucher(
                &freetaler_toml(),
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(alice_id),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "25.00".into(),
                        ..Default::default()
                    },
                    non_redeemable_test_voucher: true,
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();

        let checked = assert_tx_voucher_bundle_container_domains(&voucher)
            + assert_seal_integrity_domains()
            + assert_conflict_endorsement_standard_domains(dir.path(), pw);
        assert_eq!(
            checked, 9,
            "All 9 E5b Ed25519 signature contexts must be verified"
        );
    });
}
