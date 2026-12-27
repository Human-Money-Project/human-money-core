//! Concept-Audit Regression Suite (`concept_audit_v1_invariants.rs`)
//!
//! Focused, single-invariant tests covering approved Phase-3 concept-audit fixes:
//! `A1..=A11`, `B1`, `B4`, `B5`, `B6`, `B7b`, and `B7c`.

use std::collections::{BTreeMap, HashMap, HashSet};

use chrono::{DateTime, Datelike, Duration, SecondsFormat, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::{AppService, VoucherCheckoutTrustPolicy};
use human_money_core::archive::FileVoucherArchive;
use human_money_core::error::{
    StandardDefinitionError, StorageError, ValidationError, VoucherCoreError,
};
use human_money_core::humoco_proto::hmnn::constants::MAX_HMNN_RETENTION_QUARTERS;
use human_money_core::models::conflict::{
    ConflictRole, KnownFingerprints, MAX_FOREIGN_TRACES_PER_SENDER, MAX_WITNESS_PROOFS,
    OwnFingerprints, ProofOfDoubleSpend, ProofOrigin, ProofStoreEntry, TransactionFingerprint,
    TrustStatus,
};
use human_money_core::models::layer2_api::{AnchorManifest, L2ProcessingOutcome};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::{LocalSealRecord, WalletSeal};
use human_money_core::models::secure_container::SecureContainer;
use human_money_core::models::signature::{DetachedSignature, SigningRequestBundle};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition};
use human_money_core::models::voucher_standard_definition::DynamicRule;
use human_money_core::services::conflict_manager::{
    create_and_sign_resolution_endorsement, derive_proof_id, encrypt_transaction_timestamp,
    enforce_local_history_cap,
};
use human_money_core::services::crypto::{
    create_user_id, derive_owned_ephemeral_key, get_ds_tag, get_hash, sign_ed25519_domain,
};
use human_money_core::services::l2_gateway::{
    HOP_PLAINTEXT_LEN, HopPlaintextPayload, calculate_l2_payload_hash_raw,
    calculate_voucher_hop_binding_bytes, sign_root_mig_auth, verify_voucher_l2_retention_coverage,
};
use human_money_core::services::trap_manager::generate_sst_v5_proof;
use human_money_core::services::utils::{add_iso8601_duration, set_mock_time, to_canonical_json};
use human_money_core::services::voucher_validation::validate_voucher_against_standard;
use human_money_core::wallet::L2TransferMode;
use human_money_core::wallet::coin_selection::{
    MAX_SELECTION_BUNDLE_BYTES, prepare_transfer_with_context,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer, UnspendableReason};
use human_money_core::{Error, VoucherSignature, VoucherStandardDefinition, Wallet};
use humoco_proto::{LockReceipt, LockReceiptKind, derive_bucket, derive_slot, encode_quarter};
use rust_decimal::Decimal;
use tempfile::tempdir;

struct MockTimeGuard;

impl MockTimeGuard {
    fn with<T>(dt: DateTime<Utc>, f: impl FnOnce() -> T) -> T {
        set_mock_time(Some(dt.to_rfc3339_opts(SecondsFormat::Micros, true)));
        let guard = Self;
        let out = f();
        drop(guard);
        out
    }
}

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn signed_test_manifest(
    seed: u8,
    issued_at_ms: u64,
    retain_until_quarter: u16,
) -> (AnchorManifest, [u8; 32], SigningKey) {
    let admin_sk = SigningKey::from_bytes(&[seed; 32]);
    let lock_sk = SigningKey::from_bytes(&[seed.wrapping_add(100); 32]);
    let cmig_sk = SigningKey::from_bytes(&[seed.wrapping_add(200); 32]);
    let server = human_money_core::test_utils::signed_server_entry(
        format!("https://sync-{seed}.example"),
        format!("https://sync-{seed}.example"),
        &admin_sk,
        lock_sk.verifying_key().to_bytes(),
    );
    let manifest = AnchorManifest {
        server,
        creator_root_pub: cmig_sk.verifying_key().to_bytes(),
        issued_at_ms,
        retain_until_quarter,
    };
    let aid = manifest.anchor_id().unwrap();
    (manifest, aid, cmig_sk)
}

fn build_signed_conflict_proof(
    reporter: &human_money_core::models::profile::UserIdentity,
    offender: &human_money_core::models::profile::UserIdentity,
    seed: u8,
) -> ProofOfDoubleSpend {
    let ds_tag = bs58::encode([seed.wrapping_add(10); 32]).into_string();
    let eph_pub = bs58::encode([seed.wrapping_add(11); 32]).into_string();
    let commit_c = bs58::encode([seed.wrapping_add(12); 32]).into_string();
    let trap = human_money_core::models::voucher::TrapData {
        ds_tag: ds_tag.clone(),
        commitment_c: commit_c.clone(),
        ..Default::default()
    };
    let t1 = Transaction {
        t_id: bs58::encode([seed; 32]).into_string(),
        t_type: "transfer".into(),
        t_time: "2026-08-01T10:00:00.000000Z".into(),
        sender_ephemeral_pub: Some(eph_pub.clone()),
        trap_data: Some(trap.clone()),
        ..Default::default()
    };
    let mut t2 = t1.clone();
    t2.t_id = bs58::encode([seed.wrapping_add(1); 32]).into_string();
    t2.t_time = "2026-08-01T10:01:00.000000Z".into();

    let mut proof = ProofOfDoubleSpend {
        schema_version: human_money_core::models::conflict::CURRENT_PROOF_SCHEMA_VERSION,
        proof_id: String::new(),
        offender_id: offender.user_id.clone(),
        fork_point_prev_hash: bs58::encode([seed.wrapping_add(2); 32]).into_string(),
        ds_tag: ds_tag.clone(),
        conflicting_transactions: vec![t1, t2],
        fingerprints: Vec::new(),
        relay_evidence: None,
        deletable_at: "2099-01-01T00:00:00.000000Z".into(),
        reporter_id: reporter.user_id.clone(),
        report_timestamp: "2026-08-01T10:02:00.000000Z".into(),
        reporter_signature: String::new(),
        affected_voucher_name: None,
        voucher_standard_uuid: None,
        resolutions: None,
        non_redeemable_test_voucher: false,
    };
    proof.proof_id =
        derive_proof_id(&proof.offender_id, &ds_tag, &eph_pub, &commit_c, false).unwrap();
    let sig_digest = get_hash(to_canonical_json(&proof).unwrap());
    let sig = sign_ed25519_domain(
        &reporter.signing_key,
        human_money_core::services::crypto::SIG_DOMAIN_CONFLICT_PROOF,
        sig_digest.as_bytes(),
    );
    proof.reporter_signature = bs58::encode(sig.to_bytes()).into_string();
    proof
}

fn make_signed_sst_collision_pair(
    offender_sk: &SigningKey,
    seed_byte: u8,
) -> (TransactionFingerprint, TransactionFingerprint) {
    let fork_prev = bs58::encode([seed_byte; 32]).into_string();
    let eph = derive_owned_ephemeral_key(offender_sk, &[seed_byte.wrapping_add(10); 32]).unwrap();
    let eph_b58 = bs58::encode(eph.verifying_key().to_bytes()).into_string();
    let eph_32 = eph.verifying_key().to_bytes();
    let ds_tag = get_ds_tag(&fork_prev, &eph_b58).unwrap();
    let e_pt = eph.public_point().unwrap();
    let c_pt = eph.commitment_point().unwrap();
    let h_blind = eph.blinding_scalar().unwrap();

    let mk_fp = |idx: u8, time: &str| {
        let mut tx = Transaction::default();
        tx.t_type = "transfer".into();
        tx.prev_hash = fork_prev.clone();
        tx.sender_ephemeral_pub = Some(eph_b58.clone());
        tx.t_time = time.into();
        tx.amount = format!("{}.00", 10 + idx);
        tx.recipient_id = human_money_core::test_utils::ACTORS.bob.user_id.clone();
        tx.t_id = get_hash(to_canonical_json(&tx).unwrap());
        let tid_32 =
            human_money_core::services::crypto::decode_bs58_fixed::<32>(&tx.t_id, "tid").unwrap();
        let trap =
            generate_sst_v5_proof(offender_sk, &h_blind, &e_pt, &c_pt, &ds_tag, &tx.t_id, "")
                .unwrap();
        tx.trap_data = Some(trap.clone());
        let enc_ts = encrypt_transaction_timestamp(&tx).unwrap();
        let digest = calculate_l2_payload_hash_raw(
            "none",
            &ds_tag,
            &tid_32,
            &eph_32,
            &trap.commitment_c,
            &trap.trap_p,
            &trap.sigma_c,
            &trap.sigma_z_x,
            &trap.sigma_z_h,
            enc_ts,
            None,
            "",
            false,
        );
        let sig = bs58::encode(eph.sign(&digest).to_bytes()).into_string();
        TransactionFingerprint {
            ds_tag: ds_tag.clone(),
            t_id: tx.t_id,
            encrypted_timestamp: enc_ts,
            layer2_signature: sig,
            sender_ephemeral_pub: eph_b58.clone(),
            commitment_c: trap.commitment_c,
            trap_p: trap.trap_p,
            sigma_c: trap.sigma_c,
            sigma_z_x: trap.sigma_z_x,
            sigma_z_h: trap.sigma_z_h,
            voucher_hop_binding: "none".into(),
            deletable_at: "2099-01-01T00:00:00Z".into(),
            privacy_guard_hash: String::new(),
            non_redeemable_test_voucher: false,
        }
    };

    (
        mk_fp(1, "2026-08-20T12:00:00Z"),
        mk_fp(2, "2026-08-20T12:05:00Z"),
    )
}

fn dt_quarter(dt: DateTime<Utc>) -> u16 {
    let q = ((dt.month() - 1) / 3 + 1) as u8;
    encode_quarter(u16::try_from(dt.year()).unwrap(), q).unwrap()
}

fn build_mixed_tier2_bundle(
    alice: &mut AppService,
    bob: &mut AppService,
    pw: &str,
    now_ms: u64,
) -> Vec<u8> {
    let (manifest, aid, cmig) = signed_test_manifest(21, now_ms, encode_quarter(2035, 1).unwrap());
    alice
        .update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();
    bob.update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();

    let toml_str = &*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML;
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let bob_uid = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let (_, alice_ident) = alice.get_unlocked_for_test();
    let alice_ident = alice_ident.clone();
    let v_on = alice
        .create_new_voucher(
            toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_ident.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "20.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let v_off = alice
        .create_new_voucher(
            toml_str,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_ident.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();

    let init_tx = &v_on.transactions[0];
    let root_slot = derive_slot(
        &aid,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&init_tx.t_id, "id").unwrap(),
    );
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init_tx.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    alice
        .register_l2_root_mig_sig(
            &init_tx.t_id,
            sign_root_mig_auth(&cmig, &aid, &root_slot, &gen_pub),
            Some(pw),
        )
        .unwrap();
    let std_toml_map = HashMap::from([(std_def.immutable.identity.uuid.clone(), toml_str.clone())]);
    let lid_on = Wallet::calculate_local_instance_id(&v_on, &alice_ident.user_id).unwrap();
    let lid_off = Wallet::calculate_local_instance_id(&v_off, &alice_ident.user_id).unwrap();
    alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_uid,
                vec![
                    SourceTransfer {
                        local_instance_id: lid_on,
                        amount_to_send: "20.00".into(),
                    },
                    SourceTransfer {
                        local_instance_id: lid_off,
                        amount_to_send: "10.00".into(),
                    },
                ],
            ),
            &std_toml_map,
            None,
            Some(pw),
            0,
        )
        .unwrap()
        .bundle_bytes
}

// ============================================================================
// A1: Per-Hop Blinded Voucher Binding & Zero Reserved Padding [241..249]
// ============================================================================

#[test]
fn a1_hop_binding_is_unlinkable_across_hops_and_reserved_bytes_must_be_zero() {
    let bind_a = calculate_voucher_hop_binding_bytes("voucher-id-1", "ds-tag-hop-1");
    let bind_b = calculate_voucher_hop_binding_bytes("voucher-id-1", "ds-tag-hop-2");
    assert_ne!(
        bind_a, bind_b,
        "A1: same voucher across two hops must emit unlinkable hop bindings"
    );

    let pt = HopPlaintextPayload {
        is_genesis: true,
        non_redeemable_test_voucher: false,
        voucher_hop_binding: bind_a,
        commitment_c: [0u8; 32],
        trap_p: [0u8; 32],
        sigma_c: [0u8; 32],
        sigma_z_x: [0u8; 32],
        sigma_z_h: [0u8; 32],
        privacy_guard_hash: None,
        encrypted_timestamp: 123_456,
        deletable_at_ms: Some(1_900_000_000_000),
        layer2_signature: [0x11u8; 64],
    };
    let mut raw = pt.to_bytes().unwrap();
    assert_eq!(raw.len(), HOP_PLAINTEXT_LEN);
    assert_eq!(&raw[241..249], &[0u8; 8]);
    assert_eq!(HopPlaintextPayload::from_bytes(&raw).unwrap(), pt);

    raw[245] = 1;
    let err = HopPlaintextPayload::from_bytes(&raw).unwrap_err();
    assert!(matches!(
        err,
        VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
    ));
}

#[test]
fn a1_l2_payload_hash_omits_created_at_ms() {
    let h1 = calculate_l2_payload_hash_raw(
        "hop-bind-1",
        "ds-tag",
        &[1u8; 32],
        &[2u8; 32],
        "c",
        "p",
        "sc",
        "zx",
        "zh",
        42u128,
        None,
        "pg",
        false,
    );
    let h2 = calculate_l2_payload_hash_raw(
        "hop-bind-2",
        "ds-tag",
        &[1u8; 32],
        &[2u8; 32],
        "c",
        "p",
        "sc",
        "zx",
        "zh",
        42u128,
        None,
        "pg",
        false,
    );
    assert_ne!(
        h1, h2,
        "A1: changing voucher_hop_binding must change L2 payload hash"
    );

    let fp = TransactionFingerprint {
        ds_tag: "ds-tag".into(),
        t_id: "tx-1".into(),
        voucher_hop_binding: "hop-bind-1".into(),
        ..Default::default()
    };
    let fp_json = serde_json::to_value(&fp).unwrap();
    let fp_obj = fp_json.as_object().unwrap();
    assert!(fp_obj.contains_key("voucher_hop_binding"));
    assert!(!fp_obj.contains_key("created_at_ms"));
    assert!(!fp_obj.contains_key("layer2_voucher_id"));

    let pt = HopPlaintextPayload {
        is_genesis: false,
        non_redeemable_test_voucher: false,
        voucher_hop_binding: [0x11u8; 32],
        commitment_c: [0x01u8; 32],
        trap_p: [0x02u8; 32],
        sigma_c: [0x03u8; 32],
        sigma_z_x: [0x04u8; 32],
        sigma_z_h: [0x05u8; 32],
        privacy_guard_hash: None,
        encrypted_timestamp: 99,
        deletable_at_ms: None,
        layer2_signature: [0xAAu8; 64],
    };
    let bytes = pt.to_bytes().unwrap();
    assert_eq!(&bytes[241..249], &[0u8; 8]);
}

// ============================================================================
// A2: Uniform Empty Outer Signature & Forbidden Unprotected Header on Bundles
// ============================================================================

#[test]
fn a2_transaction_bundle_envelope_has_empty_sig_and_rejects_unprotected_header() {
    let alice = &human_money_core::test_utils::ACTORS.alice.identity;
    let bob = &human_money_core::test_utils::ACTORS.bob.identity;

    let (bytes, _) =
        human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks(
            alice,
            Vec::new(),
            &bob.user_id,
            Some("hello".into()),
            Vec::new(),
            Vec::new(),
            None,
            BTreeMap::new(),
            BTreeMap::new(),
            Vec::new(),
            BTreeMap::new(),
            Vec::new(),
            None,
            None,
        )
        .unwrap();

    let mut container: SecureContainer = serde_json::from_slice(&bytes).unwrap();
    assert!(container.signature.is_empty());
    assert!(container.unprotected.is_none());

    human_money_core::services::bundle_processor::open_and_verify_bundle(bob, &bytes)
        .expect("baseline A2 bundle must decrypt and verify cleanly");

    container.unprotected = Some(serde_json::json!({ "leak": "meta" }));
    container.i = String::new();
    container.i = get_hash(to_canonical_json(&container).unwrap());
    let tainted = serde_json::to_vec(&container).unwrap();

    let err = human_money_core::services::bundle_processor::open_and_verify_bundle(bob, &tainted)
        .expect_err("A2: unprotected header on TransactionBundle must be rejected");
    assert!(matches!(
        err,
        VoucherCoreError::Validation(ValidationError::InvalidContainerSignature)
    ));
}

// ============================================================================
// A3 + B1: Archived Sidecar Unpinning, Cold-Archive Offload & History Cap
// ============================================================================

#[test]
fn a3_b1_cleanup_offloads_expired_retention_archived_voucher_and_clears_hot_store() {
    let dir = tempdir().unwrap();
    let archive_dir = tempdir().unwrap();
    let pw = "pw-a3-b1";
    let t0 = Utc::now() - Duration::days(65);
    let (mut app, v, lid) = MockTimeGuard::with(t0, || {
        let (mut app, _) = human_money_core::test_utils::setup_service_with_profile(
            dir.path(),
            &human_money_core::test_utils::ACTORS.alice,
            "Alice",
            pw,
        );
        let toml_str = &*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML;
        let v = app
            .create_new_voucher(
                toml_str,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(human_money_core::test_utils::ACTORS.alice.user_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "20.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();
        let alice_uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let lid = Wallet::calculate_local_instance_id(&v, &alice_uid).unwrap();
        let std_map = HashMap::from([(
            human_money_core::test_utils::REGULAR_TEST_STANDARD
                .0
                .immutable
                .identity
                .uuid
                .clone(),
            (*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).clone(),
        )]);
        app.create_transfer_bundle(
            MultiTransferRequest::new(
                human_money_core::test_utils::ACTORS.bob.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: lid.clone(),
                    amount_to_send: "20.00".into(),
                }],
            ),
            &std_map,
            None,
            Some(pw),
        )
        .unwrap();
        (app, v, lid)
    });

    // Two-step sealed clock advance (>24h confirmation window) so conservative_cleanup_now() reaches Utc::now().
    let toml_str = &*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML;
    let probe_voucher = || NewVoucherData {
        creator_profile: PublicProfile {
            id: Some(human_money_core::test_utils::ACTORS.alice.user_id.clone()),
            ..Default::default()
        },
        nominal_value: ValueDefinition {
            amount: "5.00".into(),
            ..Default::default()
        },
        validity_duration: Some("P2Y".into()),
        ..Default::default()
    };
    MockTimeGuard::with(t0 + Duration::days(60), || {
        app.create_new_voucher(toml_str, probe_voucher(), Some(pw))
            .unwrap();
    });
    app.create_new_voucher(toml_str, probe_voucher(), Some(pw))
        .unwrap();

    let archive = FileVoucherArchive::with_key(archive_dir.path(), [0x5Au8; 32]);
    let report = app
        .run_storage_cleanup_with_archive(Some(pw), Some(&archive))
        .unwrap();
    assert!(report.archived_items_removed >= 1);
    assert!(
        !app.with_wallet(|w| w
            .voucher_store
            .vouchers
            .values()
            .any(|i| i.voucher.voucher_id == v.voucher_id))
            .unwrap(),
        "B1: offloaded voucher >30d old must leave hot wallet ({lid})"
    );
    assert_eq!(
        archive
            .get_archived_voucher(&v.voucher_id)
            .unwrap()
            .voucher_id,
        v.voucher_id
    );
}

#[test]
fn b1_enforce_local_history_cap_protects_own_touchpoints_and_evicts_oldest_foreign() {
    let mut own = OwnFingerprints::default();
    let mut known = KnownFingerprints::default();
    let mut protected = HashSet::new();

    let mk_fp = |tid: &str, ds: &str, days: i64| TransactionFingerprint {
        ds_tag: ds.to_string(),
        t_id: tid.to_string(),
        deletable_at: (Utc::now() + Duration::days(days)).to_rfc3339(),
        ..Default::default()
    };

    own.history
        .entry("ds-own".into())
        .or_default()
        .push(mk_fp("tid-own", "ds-own", 1));
    known
        .local_history
        .entry("ds-own".into())
        .or_default()
        .push(mk_fp("tid-own", "ds-own", 1));
    protected.insert("tid-prot".to_string());
    known
        .local_history
        .entry("ds-prot".into())
        .or_default()
        .push(mk_fp("tid-prot", "ds-prot", 2));

    for i in 0..6u32 {
        known
            .local_history
            .entry("ds-foreign".into())
            .or_default()
            .push(mk_fp(
                &format!("tid-foreign-{i}"),
                "ds-foreign",
                10 + i64::from(i),
            ));
    }

    let evicted = enforce_local_history_cap(&mut known, &own, &protected, 4);
    assert_eq!(evicted, 4);
    let remaining: HashSet<String> = known
        .local_history
        .values()
        .flatten()
        .map(|f| f.t_id.clone())
        .collect();
    assert!(remaining.contains("tid-own"));
    assert!(remaining.contains("tid-prot"));
    assert!(!remaining.contains("tid-foreign-0"));
    assert!(remaining.contains("tid-foreign-5"));
}

// ============================================================================
// A4: Pre-Parse `schema_version` Rejection on Future Formats
// ============================================================================

#[test]
fn a4_future_schema_versions_rejected_pre_parse() {
    // Positive baselines: supported current v1 payloads succeed
    let sig_v1 = serde_json::to_vec(&DetachedSignature::new(VoucherSignature::default())).unwrap();
    assert!(DetachedSignature::from_json_bytes(&sig_v1).is_ok());
    let proof_v1 = serde_json::to_vec(&build_signed_conflict_proof(
        &human_money_core::test_utils::ACTORS.alice.identity,
        &human_money_core::test_utils::ACTORS.bob.identity,
        44,
    ))
    .unwrap();
    assert!(ProofOfDoubleSpend::from_json_bytes(&proof_v1).is_ok());
    let seal_v1 = serde_json::to_vec(
        &WalletSeal::create_initial(
            &human_money_core::test_utils::ACTORS.alice.user_id,
            &human_money_core::test_utils::ACTORS.alice.identity,
            "h",
            "dev",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(WalletSeal::from_json_bytes(&seal_v1).is_ok());

    assert_eq!(
        SigningRequestBundle::from_json_bytes(br#"{"schema_version":99,"future_field":1}"#)
            .unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "signing_request_bundle".into(),
            found: 99,
            max_supported: 1,
        }
    );
    assert_eq!(
        DetachedSignature::from_json_bytes(br#"{"schema_version":99,"extra":true}"#).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "detached_signature".into(),
            found: 99,
            max_supported: 1,
        }
    );
    assert_eq!(
        ProofOfDoubleSpend::from_json_bytes(br#"{"schema_version":99,"unknown":true}"#)
            .unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "double_spend_proof".into(),
            found: 99,
            max_supported: 1,
        }
    );
    assert!(matches!(
        WalletSeal::from_json_bytes(br#"{"payload":{"version":99,"unknown":1},"signature":"x"}"#)
            .unwrap_err(),
        Error::UnsupportedFutureFormat { found: 99, .. }
    ));
    assert!(matches!(
        LocalSealRecord::from_json_bytes(
            br#"{"seal":{"payload":{"version":99,"unknown":1}},"sync_status":"Synced"}"#
        )
        .unwrap_err(),
        StorageError::UnsupportedFutureFormat { found: 99, .. }
    ));
}

// ============================================================================
// A5: 10y + P1Y + P6M Retained Inside MAX_HMNN_RETENTION_QUARTERS == 48
// ============================================================================

#[test]
fn a5_10y_validity_plus_p1y_archive_plus_p6m_safety_fits_48_quarters() {
    assert_eq!(MAX_HMNN_RETENTION_QUARTERS, 48);
    let now_dt = Utc::now();
    let mut v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(human_money_core::test_utils::ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P10Y".into()),
            ..Default::default()
        },
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
        &human_money_core::test_utils::ACTORS.alice.signing_key,
    );
    let valid_until_dt = DateTime::parse_from_rfc3339(&v.valid_until)
        .unwrap()
        .with_timezone(&Utc);
    let with_margin =
        add_iso8601_duration(add_iso8601_duration(valid_until_dt, "P1Y").unwrap(), "P6M").unwrap();
    let rq = dt_quarter(with_margin);
    let now_q = dt_quarter(now_dt);
    assert!(rq.saturating_sub(now_q) <= MAX_HMNN_RETENTION_QUARTERS);

    let (m_ok, aid_ok, _) = signed_test_manifest(55, 1_760_000_000_000, rq);
    v.layer2_anchor = Some(aid_ok);
    verify_voucher_l2_retention_coverage(&v, &m_ok)
        .expect("A5: 10y+P1Y+P6M must fit cleanly inside 48 quarters");

    let (m_short, aid_short, _) = signed_test_manifest(
        56,
        1_760_000_000_000,
        dt_quarter(valid_until_dt).saturating_sub(1),
    );
    v.layer2_anchor = Some(aid_short);
    assert!(matches!(
        verify_voucher_l2_retention_coverage(&v, &m_short),
        Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(_)
        ))
    ));
}

// ============================================================================
// A6: Future Manifest Skips to Offline-Yellow on Bundle Receive
// ============================================================================

#[test]
fn a6_future_manifest_validation_error_maps_and_degrades_to_yellow_on_receive() {
    let dir = tempdir().unwrap();
    let pw = "pw-a6";
    let (mut bob, _) = human_money_core::test_utils::setup_service_with_profile(
        dir.path(),
        &human_money_core::test_utils::ACTORS.bob,
        "Bob",
        pw,
    );
    let far_future_ms =
        u64::try_from((Utc::now() + Duration::hours(24)).timestamp()).unwrap() * 1_000;
    let (future_manifest, aid, _) =
        signed_test_manifest(11, far_future_ms, encode_quarter(2035, 1).unwrap());
    let fut_err = bob
        .update_l2_anchor_manifest(future_manifest.clone(), Some(pw))
        .unwrap_err();
    assert!(matches!(
        fut_err,
        Error::Validation(ValidationError::FutureTimestampRejected { .. })
    ));

    let future_v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(human_money_core::test_utils::ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            layer2_anchor: Some(aid),
            ..Default::default()
        },
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
        &human_money_core::test_utils::ACTORS.alice.signing_key,
    );
    let bob_uid = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let hk_f = human_money_core::test_utils::derive_holder_key(
        &future_v,
        &human_money_core::test_utils::ACTORS.alice.signing_key,
    );
    let (v_bob_on, _) = future_v
        .create_transaction(
            &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
            &human_money_core::test_utils::ACTORS.alice.user_id,
            &human_money_core::test_utils::ACTORS.alice.signing_key,
            hk_f.clone(),
            &bob_uid,
            "10.00",
            None,
        )
        .unwrap();
    let mut causal = BTreeMap::new();
    causal.insert(
        v_bob_on.transactions[1].t_id.clone(),
        human_money_core::services::l2_causality::create_output_proof(&v_bob_on, hk_f).unwrap(),
    );

    let mut manifests = BTreeMap::new();
    manifests.insert(hex::encode(aid), future_manifest);
    let (bundle_bytes, _) =
        human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks(
            &human_money_core::test_utils::ACTORS.alice.identity,
            vec![v_bob_on],
            &bob_uid,
            None,
            Vec::new(),
            Vec::new(),
            None,
            causal,
            manifests,
            Vec::new(),
            BTreeMap::new(),
            Vec::new(),
            None,
            None,
        )
        .unwrap();

    let std_toml_map = HashMap::from([(
        human_money_core::test_utils::REGULAR_TEST_STANDARD
            .0
            .immutable
            .identity
            .uuid
            .clone(),
        (*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).clone(),
    )]);
    let recv = bob
        .receive_bundle(&bundle_bytes, &std_toml_map, None, Some(pw), false)
        .expect("A6: bundle with unrelated future manifest must degrade cleanly");
    assert_eq!(recv.involved_vouchers.len(), 1);
    bob.with_wallet(|w| {
        assert!(
            !w.profile
                .l2_anchor_manifests
                .contains_key(&hex::encode(aid))
        );
    })
    .unwrap();
}

// ============================================================================
// A7: B7 Tier-2 Mixed Online + Offline Checkout Produces Yellow Outcome
// ============================================================================

#[test]
fn a7_tier2_mixed_online_plus_offline_checkout_returns_yellow_live_and_replay() {
    let dir = tempdir().unwrap();
    let bob_dir = tempdir().unwrap();
    let pw = "pw-a7";
    let (mut alice, _) = human_money_core::test_utils::setup_service_with_profile(
        dir.path(),
        &human_money_core::test_utils::ACTORS.alice,
        "Alice",
        pw,
    );
    let (mut bob, _) = human_money_core::test_utils::setup_service_with_profile(
        bob_dir.path(),
        &human_money_core::test_utils::ACTORS.bob,
        "Bob",
        pw,
    );
    let now_ms = u64::try_from(Utc::now().timestamp()).unwrap() * 1_000;
    let bundle_bytes = build_mixed_tier2_bundle(&mut alice, &mut bob, pw, now_ms);

    let ctxs = bob
        .begin_multi_checkout_purchase("purchase-mixed-b7", &bundle_bytes, now_ms, Some(pw))
        .unwrap();
    assert!(ctxs[0].is_some() && ctxs[1].is_none());

    let ctx = ctxs[0].as_ref().unwrap();
    let srv_lock_sk = SigningKey::from_bytes(&[21u8.wrapping_add(100); 32]);
    let srv_lock_pub = srv_lock_sk.verifying_key().to_bytes();
    let receipts: Vec<LockReceipt> = {
        let (wallet, identity) = bob.get_unlocked_for_test();
        let opened = human_money_core::services::bundle_processor::open_and_verify_bundle(
            identity,
            &bundle_bytes,
        )
        .unwrap();
        let sidecars = human_money_core::services::l2_gateway::merge_verified_voucher_l2_sidecars(
            &opened.vouchers[0],
            &ctx.anchor_id,
            &ctx.manifest,
            &opened,
            Some(&wallet.profile),
        );
        let hops = human_money_core::services::l2_gateway::compute_voucher_expected_hop_locks(
            &opened.vouchers[0],
            &sidecars.causal_outputs,
            sidecars.init_mig_sig,
        )
        .unwrap();
        let bucket = derive_bucket(&ctx.anchor_id, &srv_lock_pub);
        hops.into_iter()
            .map(|hop| {
                let mut r = LockReceipt {
                    kind: LockReceiptKind::FirstWrite,
                    lock_pub: srv_lock_pub,
                    bucket,
                    slot: hop.slot,
                    child_lock: hop.child_lock,
                    entry_hash: hop.expected_entry_hash,
                    retain_until_quarter: ctx.manifest.retain_until_quarter,
                    write_seq: 1,
                    bucket_head: [0x66; 32],
                    recipient_nonce: ctx.recipient_nonce,
                    sig: [0; 64],
                };
                r.sig = srv_lock_sk.sign(&r.digest()).to_bytes();
                r
            })
            .collect()
    };

    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let std_toml_map = HashMap::from([(
        std_def.immutable.identity.uuid.clone(),
        (*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).clone(),
    )]);
    let trusted_srvs = [srv_lock_pub];
    let policy = VoucherCheckoutTrustPolicy {
        base_trusted_servers: &trusted_srvs,
        independently_pinned_creator_keys: &trusted_srvs,
        trusted_guarantor_ids: &[],
    };
    let policies = vec![policy.clone(), policy];
    let res = bob
        .complete_multi_checkout_purchase_with_companions(
            "purchase-mixed-b7",
            &bundle_bytes,
            &receipts,
            &[],
            &policies,
            &std_toml_map,
            now_ms,
            false,
            &[],
            Some(pw),
            |_r, _w| Ok(Vec::new()),
        )
        .unwrap();
    assert!(matches!(
        res.verdict.outcome,
        L2ProcessingOutcome::Yellow { .. }
    ));
    let replay = bob
        .complete_multi_checkout_purchase_with_companions(
            "purchase-mixed-b7",
            &bundle_bytes,
            &receipts,
            &[],
            &policies,
            &std_toml_map,
            now_ms,
            false,
            &[],
            Some(pw),
            |_r, _w| Ok(Vec::new()),
        )
        .unwrap();
    assert!(matches!(
        replay.verdict.outcome,
        L2ProcessingOutcome::Yellow { .. }
    ));
}

// ============================================================================
// A8: KnownOffender Allows Redeem, Guarantor Claim & Explicit Opt-In
// ============================================================================

#[test]
fn a8_known_offender_permits_redeem_claim_and_explicit_single_payment_opt_in() {
    let dir = tempdir().unwrap();
    let pw = "pw-a8";
    let (mut alice, _) = human_money_core::test_utils::setup_service_with_profile(
        dir.path(),
        &human_money_core::test_utils::ACTORS.alice,
        "Alice",
        pw,
    );
    let (_, alice_id) = alice.get_unlocked_for_test();
    let alice_id = alice_id.clone();
    let bob_id = human_money_core::test_utils::ACTORS.bob.identity.clone();
    let charlie_id = human_money_core::test_utils::ACTORS
        .charlie
        .identity
        .clone();
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let std_hash = &human_money_core::test_utils::REGULAR_TEST_STANDARD.1;

    let v_alice = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "40.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice_id.signing_key,
    );
    let v_alice_lid = Wallet::calculate_local_instance_id(&v_alice, &alice_id.user_id).unwrap();

    let proof = build_signed_conflict_proof(&charlie_id, &bob_id, 77);
    {
        let (w, _) = alice.get_unlocked_mut_for_test();
        w.add_voucher_instance(v_alice_lid.clone(), v_alice, VoucherStatus::Active);
        w.proof_store.proofs.insert(
            proof.proof_id.clone(),
            ProofStoreEntry {
                proof,
                local_override: false,
                local_note: None,
                conflict_role: ConflictRole::Witness,
                origin: ProofOrigin::Local,
            },
        );
    }
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    assert!(matches!(
        alice.check_reputation(&bob_id.user_id).unwrap(),
        TrustStatus::KnownOffender(_)
    ));

    let std_toml_map = HashMap::from([(
        std_def.immutable.identity.uuid.clone(),
        (*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).clone(),
    )]);

    let default_err = alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v_alice_lid.clone(),
                    amount_to_send: "10.00".into(),
                }],
            ),
            &std_toml_map,
            None,
            Some(pw),
        )
        .unwrap_err();
    assert!(matches!(
        default_err,
        Error::KnownOffenderTransactionBlocked { .. }
    ));

    let mut opt_in_req = MultiTransferRequest::new(
        bob_id.user_id.clone(),
        vec![SourceTransfer {
            local_instance_id: v_alice_lid,
            amount_to_send: "10.00".into(),
        }],
    );
    opt_in_req.allow_known_offender_recipient = true;
    alice
        .create_transfer_bundle(opt_in_req, &std_toml_map, None, Some(pw))
        .expect("A8: explicit allow_known_offender_recipient must permit single transfer");

    let mut v_bob_raw = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(bob_id.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "20.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &bob_id.signing_key,
    );
    let g_sig = DetachedSignature::new(VoucherSignature {
        role: "guarantor".into(),
        signature_time: v_bob_raw.creation_date.clone(),
        ..Default::default()
    })
    .complete_and_sign(
        &charlie_id,
        None,
        &v_bob_raw.voucher_id,
        &v_bob_raw.transactions[0].t_id,
    )
    .unwrap();
    v_bob_raw.signatures.push(g_sig.inner().clone());
    let hk_bob = human_money_core::test_utils::derive_holder_key(&v_bob_raw, &bob_id.signing_key);
    let (v_bob_to_alice, _) = v_bob_raw
        .create_transaction(
            std_def,
            &bob_id.user_id,
            &bob_id.signing_key,
            hk_bob,
            &alice_id.user_id,
            "20.00",
            None,
        )
        .unwrap();
    let bob_lid = Wallet::calculate_local_instance_id(&v_bob_to_alice, &alice_id.user_id).unwrap();
    {
        let (w, _) = alice.get_unlocked_mut_for_test();
        w.add_voucher_instance(bob_lid.clone(), v_bob_to_alice, VoucherStatus::Active);
    }
    alice.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: bob_lid,
                    amount_to_send: "20.00".into(),
                }],
            ),
            &std_toml_map,
            None,
            Some(pw),
        )
        .expect("A8: full redeem back to KnownOffender creator must succeed");
}

#[test]
fn a8_guarantor_claim_to_known_offender_guarantor_is_permitted() {
    let alice_id = &human_money_core::test_utils::ACTORS.alice.identity;
    let bob_id = &human_money_core::test_utils::ACTORS.bob.identity;
    let charlie_id = &human_money_core::test_utils::ACTORS.charlie.identity;
    let guar = &human_money_core::test_utils::ACTORS.guarantor1.identity;
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let std_hash = &human_money_core::test_utils::REGULAR_TEST_STANDARD.1;

    let mut wallet = human_money_core::test_utils::setup_in_memory_wallet(alice_id);
    let mut v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(bob_id.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "20.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &bob_id.signing_key,
    );
    let guar_sig = DetachedSignature::new(VoucherSignature {
        role: "guarantor".into(),
        signature_time: v.creation_date.clone(),
        ..Default::default()
    })
    .complete_and_sign(guar, None, &v.voucher_id, &v.transactions[0].t_id)
    .unwrap();
    v.signatures.push(guar_sig.inner().clone());

    let hk_bob = human_money_core::test_utils::derive_holder_key(&v, &bob_id.signing_key);
    let (v_alice, _) = v
        .create_transaction(
            std_def,
            &bob_id.user_id,
            &bob_id.signing_key,
            hk_bob,
            &alice_id.user_id,
            "20.00",
            None,
        )
        .unwrap();
    let lid = Wallet::calculate_local_instance_id(&v_alice, &alice_id.user_id).unwrap();
    wallet.add_voucher_instance(lid.clone(), v_alice, VoucherStatus::Active);

    let proof = build_signed_conflict_proof(charlie_id, guar, 88);
    wallet.proof_store.proofs.insert(
        proof.proof_id.clone(),
        ProofStoreEntry {
            proof,
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: ProofOrigin::Local,
        },
    );
    assert!(matches!(
        wallet.check_reputation(&guar.user_id),
        TrustStatus::KnownOffender(_)
    ));

    wallet
        .execute_guarantor_claim(
            alice_id,
            std_def,
            &lid,
            &guar.user_id,
            "20.00",
            None,
            None,
            L2TransferMode::Offline,
            None,
        )
        .expect("A8: Tx_claim against KnownOffender guarantor must succeed");
}

// ============================================================================
// A9: Exhausted-Voucher Round-Up & Pre-Commit Bundle Byte Cap
// ============================================================================

#[test]
fn a9_coin_selection_exhausted_roundup_within_25pct_and_capacity_exceeded() {
    let alice = &human_money_core::test_utils::ACTORS.alice.identity;
    let bob = &human_money_core::test_utils::ACTORS.bob.identity;
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let std_hash = &human_money_core::test_utils::REGULAR_TEST_STANDARD.1;

    let mut wallet2 = human_money_core::test_utils::setup_in_memory_wallet(alice);
    let mut s_v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "180.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    let mut cur_hk = human_money_core::test_utils::derive_holder_key(&s_v, &alice.signing_key);
    for _ in 0..6 {
        let (next, secrets) = s_v
            .create_transaction(
                std_def,
                &alice.user_id,
                &alice.signing_key,
                cur_hk,
                &bob.user_id,
                "10.00",
                None,
            )
            .unwrap();
        let chg_seed = human_money_core::services::crypto::decode_bs58_fixed::<32>(
            secrets.change_seed.as_deref().unwrap(),
            "chg",
        )
        .unwrap();
        cur_hk = derive_owned_ephemeral_key(&alice.signing_key, &chg_seed).unwrap();
        s_v = next;
    }
    assert_eq!(
        s_v.transactions
            .last()
            .unwrap()
            .sender_remaining_amount
            .as_deref(),
        Some("120.00")
    );
    let lid = Wallet::calculate_local_instance_id(&s_v, &alice.user_id).unwrap();
    wallet2.add_voucher_instance(lid, s_v, VoucherStatus::Active);
    let fresh_v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "110.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    let fresh_lid = Wallet::calculate_local_instance_id(&fresh_v, &alice.user_id).unwrap();
    wallet2.add_voucher_instance(fresh_lid, fresh_v, VoucherStatus::Active);

    let plan = prepare_transfer_with_context(
        &wallet2,
        alice,
        Decimal::from(100),
        Some(&std_def.immutable.identity.uuid),
        Some(false),
        &bob.user_id,
        None,
    )
    .unwrap();
    assert!(
        plan.round_up_options
            .iter()
            .any(|o| o.amount == Decimal::from(120)),
        "A9: exhausted 120.00 must be surfaced in round_up_options for target=100"
    );

    let mut cap_wallet = human_money_core::test_utils::setup_in_memory_wallet(alice);
    let big_v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "1.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );
    let one_sz = serde_json::to_vec(&big_v).unwrap().len();
    let count = (MAX_SELECTION_BUNDLE_BYTES / one_sz) + 20;
    for idx in 0..count {
        cap_wallet.add_voucher_instance(format!("big-{idx}"), big_v.clone(), VoucherStatus::Active);
    }
    let cap_err = prepare_transfer_with_context(
        &cap_wallet,
        alice,
        Decimal::from(count as u64),
        Some(&std_def.immutable.identity.uuid),
        Some(false),
        &bob.user_id,
        None,
    )
    .unwrap_err();
    assert!(matches!(cap_err, Error::BundleCapacityExceeded { .. }));
}

// ============================================================================
// B7c: Law 1 Strict Foreign Endorsement Isolation & Self-Promotion
// ============================================================================

#[test]
fn b7c_foreign_endorsement_stays_in_witness_store_while_own_promotes_to_sealed() {
    let dir = tempdir().unwrap();
    let pw = "pw-b7c";
    let (mut bob, _) = human_money_core::test_utils::setup_service_with_profile(
        dir.path(),
        &human_money_core::test_utils::ACTORS.bob,
        "Bob",
        pw,
    );
    let alice_id = &human_money_core::test_utils::ACTORS.alice.identity;
    let charlie_id = &human_money_core::test_utils::ACTORS.charlie.identity;
    let hacker_id = &human_money_core::test_utils::ACTORS.hacker.identity;

    let witness_proof = build_signed_conflict_proof(alice_id, hacker_id, 31);
    let pid = witness_proof.proof_id.clone();
    {
        let (w, _) = bob.get_unlocked_mut_for_test();
        w.witness_proof_store.entries.push(witness_proof);
    }

    let foreign_end =
        create_and_sign_resolution_endorsement(&pid, charlie_id, Some("ok".into())).unwrap();
    bob.import_resolution_endorsement(foreign_end, Some(pw))
        .unwrap();
    bob.with_wallet(|w| {
        assert!(!w.proof_store.proofs.contains_key(&pid));
        let stored = w
            .witness_proof_store
            .entries
            .iter()
            .find(|p| p.proof_id == pid)
            .unwrap();
        assert_eq!(stored.resolutions.as_ref().unwrap().len(), 1);
    })
    .unwrap();

    bob.endorse_conflict_resolution(&pid, Some("reconciled".into()), false, Some(pw))
        .unwrap();
    bob.with_wallet(|w| {
        assert!(w.proof_store.proofs.contains_key(&pid));
        assert!(
            !w.witness_proof_store
                .entries
                .iter()
                .any(|p| p.proof_id == pid)
        );
    })
    .unwrap();

    let exported = bob
        .export_proof_as_container(&pid, &charlie_id.user_id)
        .unwrap();
    let container = SecureContainer::from_json_bytes(&exported).unwrap();
    let raw = container.open(Some(charlie_id), None).unwrap();
    let decoded = ProofOfDoubleSpend::from_json_bytes(&raw).unwrap();
    assert_eq!(decoded.proof_id, pid);
}

// ============================================================================
// A11 + B4 + B7b: NTP 60s Tolerance, >90d Seal Advance, Summary Flags & CEL Caps
// ============================================================================

#[test]
fn b7b_ntp_60s_backward_drift_allowed_and_61s_rejected() {
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let alice = &human_money_core::test_utils::ACTORS.alice.identity;
    let bob = &human_money_core::test_utils::ACTORS.bob.identity;
    let mut wallet = human_money_core::test_utils::setup_in_memory_wallet(alice);

    let v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
        &alice.signing_key,
    );
    let tx_dt = DateTime::parse_from_rfc3339(&v.transactions[0].t_time)
        .unwrap()
        .with_timezone(&Utc);
    let lid = Wallet::calculate_local_instance_id(&v, &alice.user_id).unwrap();
    wallet.add_voucher_instance(lid.clone(), v.clone(), VoucherStatus::Active);

    MockTimeGuard::with(tx_dt - Duration::seconds(60), || {
        validate_voucher_against_standard(&v, std_def)
            .expect("B7b: <= 60s backward NTP drift must validate cleanly");
        assert_eq!(
            wallet.list_vouchers(alice, None, None, None)[0].unspendable_reason,
            None
        );
    });

    MockTimeGuard::with(tx_dt - Duration::seconds(61), || {
        let summaries = wallet.list_vouchers(alice, None, None, None);
        assert!(matches!(
            summaries[0].unspendable_reason,
            Some(UnspendableReason::TimeLockedUntil { .. })
        ));
        let std_map = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_def.clone())]);
        let err = wallet
            .execute_multi_transfer_and_bundle(
                alice,
                &std_map,
                MultiTransferRequest::new(
                    bob.user_id.clone(),
                    vec![SourceTransfer {
                        local_instance_id: lid.clone(),
                        amount_to_send: "10.00".into(),
                    }],
                ),
                None,
            )
            .unwrap_err();
        assert!(matches!(err, VoucherCoreError::VoucherLockedUntil { .. }));
    });
}

fn setup_pending_split_change(
    dir: &std::path::Path,
    pw: &str,
) -> (AppService, String, String, u64, [u8; 32]) {
    let (mut alice, _) = human_money_core::test_utils::setup_service_with_profile(
        dir,
        &human_money_core::test_utils::ACTORS.alice,
        "Alice",
        pw,
    );
    let bob_uid = human_money_core::test_utils::ACTORS.bob.user_id.clone();
    let (_, alice_id) = alice.get_unlocked_for_test();
    let alice_id = alice_id.clone();
    let toml_str = &*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML;
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let std_map = HashMap::from([(std_def.immutable.identity.uuid.clone(), toml_str.clone())]);

    let now_ms = u64::try_from(Utc::now().timestamp()).unwrap() * 1_000;
    let (manifest, aid, cmig) = signed_test_manifest(61, now_ms, encode_quarter(2035, 1).unwrap());
    alice.update_l2_anchor_manifest(manifest, Some(pw)).unwrap();
    let mk_voucher = |amt: &str, anchor: Option<[u8; 32]>| NewVoucherData {
        creator_profile: PublicProfile {
            id: Some(alice_id.user_id.clone()),
            ..Default::default()
        },
        nominal_value: ValueDefinition {
            amount: amt.into(),
            ..Default::default()
        },
        validity_duration: Some("P2Y".into()),
        layer2_anchor: anchor,
        ..Default::default()
    };
    let v_parent = alice
        .create_new_voucher(toml_str, mk_voucher("30.00", Some(aid)), Some(pw))
        .unwrap();
    let v_other = alice
        .create_new_voucher(toml_str, mk_voucher("10.00", None), Some(pw))
        .unwrap();
    let init_tx = &v_parent.transactions[0];
    let root_slot = derive_slot(
        &aid,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(&init_tx.t_id, "id").unwrap(),
    );
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init_tx.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    alice
        .register_l2_root_mig_sig(
            &init_tx.t_id,
            sign_root_mig_auth(&cmig, &aid, &root_slot, &gen_pub),
            Some(pw),
        )
        .unwrap();

    let parent_lid = Wallet::calculate_local_instance_id(&v_parent, &alice_id.user_id).unwrap();
    let other_lid = Wallet::calculate_local_instance_id(&v_other, &alice_id.user_id).unwrap();
    alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_uid,
                vec![SourceTransfer {
                    local_instance_id: parent_lid.clone(),
                    amount_to_send: "10.00".into(),
                }],
            ),
            &std_map,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    (alice, parent_lid, other_lid, now_ms, root_slot)
}

#[test]
fn b4_split_change_spendable_unless_parent_conflicted_or_quarantined() {
    let dir = tempdir().unwrap();
    let (mut alice, parent_lid, other_lid, now_ms, root_slot) =
        setup_pending_split_change(dir.path(), "pw-b4");

    let (w, _) = alice.get_unlocked_mut_for_test();
    let change_lid = w.profile.l2_send_intents[&parent_lid]
        .created_change_local_id
        .clone()
        .unwrap();
    assert!(!w.has_pending_parent_l2_intent(&other_lid));
    assert!(!w.has_pending_parent_l2_intent(&parent_lid));
    w.assert_no_blocking_l2_intent(&other_lid).unwrap();
    assert!(matches!(
        w.assert_no_blocking_l2_intent(&parent_lid),
        Err(Error::Validation(ValidationError::SecurityViolation(ref m)))
            if m.contains("unresolved durable L2 send intent")
    ));
    assert!(w.has_pending_parent_l2_intent(&change_lid));
    w.assert_no_blocking_l2_intent(&change_lid)
        .expect("B4: clean pending split change must remain spendable offline");

    w.voucher_store
        .vouchers
        .get_mut(&change_lid)
        .unwrap()
        .status = VoucherStatus::Quarantined {
        reason: "test quarantine".into(),
        conflict_tx_id: None,
    };
    assert!(matches!(
        w.assert_no_blocking_l2_intent(&change_lid),
        Err(Error::Validation(ValidationError::SecurityViolation(ref m))) if m.contains("conflicted or suspicious")
    ));

    w.voucher_store
        .vouchers
        .get_mut(&change_lid)
        .unwrap()
        .status = VoucherStatus::Active;

    w.profile
        .l2_send_intents
        .get_mut(&parent_lid)
        .unwrap()
        .conflict_seen_receipts
        .push(LockReceipt {
            kind: LockReceiptKind::ConflictSeen,
            lock_pub: [1u8; 32],
            bucket: [2u8; 32],
            slot: root_slot,
            child_lock: [3u8; 32],
            entry_hash: [4u8; 32],
            retain_until_quarter: encode_quarter(2035, 1).unwrap(),
            write_seq: 0,
            bucket_head: [5u8; 32],
            recipient_nonce: [6u8; 32],
            sig: [0u8; 64],
        });
    assert!(matches!(
        w.assert_no_blocking_l2_intent(&change_lid),
        Err(Error::Validation(ValidationError::SecurityViolation(ref m)))
            if m.contains("conflicted or suspicious parent intent")
    ));
    w.profile
        .l2_send_intents
        .get_mut(&parent_lid)
        .unwrap()
        .conflict_seen_receipts
        .clear();
    let intent = w.profile.l2_send_intents.get_mut(&parent_lid).unwrap();
    intent.terminal_resolution = Some(
        human_money_core::models::l2_intent::IntentTerminalResolution::Conflicted {
            resolved_at_ms: now_ms + 1,
            observed_child: "fork".into(),
        },
    );
    assert!(!w.has_pending_parent_l2_intent(&change_lid));
    assert!(matches!(
        w.assert_no_blocking_l2_intent(&parent_lid),
        Err(Error::Validation(ValidationError::SecurityViolation(ref m)))
            if m.contains("unresolved durable L2 send intent")
    ));
    assert!(matches!(
        w.assert_no_blocking_l2_intent(&change_lid),
        Err(Error::Validation(ValidationError::SecurityViolation(ref m)))
            if m.contains("conflicted or suspicious parent intent")
    ));

    let intent = w.profile.l2_send_intents.get_mut(&parent_lid).unwrap();
    intent.terminal_resolution = Some(
        human_money_core::models::l2_intent::IntentTerminalResolution::Confirmed {
            resolved_at_ms: now_ms + 2,
        },
    );
    assert!(!w.has_pending_parent_l2_intent(&change_lid));
    w.assert_no_blocking_l2_intent(&parent_lid).unwrap();
    w.assert_no_blocking_l2_intent(&change_lid).unwrap();
}

#[test]
fn a11_cel_rule_cap_and_draft_min_validity_vs_max_range() {
    let mut base: VoucherStandardDefinition =
        toml::from_str(&human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).unwrap();
    base.immutable.issuance.issuance_minimum_validity_duration = "P50Y".into();
    let range_err = base.validate_draft_invariants().unwrap_err();
    assert!(matches!(
        range_err,
        VoucherCoreError::Standard(StandardDefinitionError::InvalidFormat(_))
    ));

    let mut rule_boundary: VoucherStandardDefinition =
        toml::from_str(&human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).unwrap();
    for i in 0..32 {
        rule_boundary.immutable.custom_rules.insert(
            format!("rule_{i}"),
            DynamicRule {
                message: "ok".into(),
                expression: "true".into(),
            },
        );
    }
    rule_boundary
        .validate_draft_invariants()
        .expect("A11: exactly 32 CEL rules must pass");

    rule_boundary.immutable.custom_rules.insert(
        "rule_32".into(),
        DynamicRule {
            message: "ok".into(),
            expression: "true".into(),
        },
    );
    let draft_err = rule_boundary.validate_draft_invariants().unwrap_err();
    assert!(matches!(
        draft_err,
        VoucherCoreError::Standard(StandardDefinitionError::InvalidFormat(_))
    ));
}

#[test]
fn a11_seal_accepts_gt_90d_advance_and_replace_profile_guards_seal() {
    let dir = tempdir().unwrap();
    let pw = "pw-a11-seal";
    let t0 = DateTime::parse_from_rfc3339("2026-01-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let (mut app, folder) = MockTimeGuard::with(t0, || {
        human_money_core::test_utils::setup_service_with_profile(
            dir.path(),
            &human_money_core::test_utils::ACTORS.alice,
            "Alice",
            pw,
        )
    });
    app.logout();
    MockTimeGuard::with(t0 + Duration::days(120), || {
        app.login(&folder.folder_name, pw, false, "test-id".into())
            .expect("A11: >90d offline seal advance confirmation must succeed");
    });

    let unknown_err = app
        .replace_profile_with_active("nonexistent-folder")
        .unwrap_err();
    assert!(matches!(unknown_err, Error::ProfileNotFound(_)));
}

// ============================================================================
// B5: Witness Cap 512, 1 Foreign Witness/Bundle, Local Contact Protection & 64/Sender FIFO
// ============================================================================

#[test]
fn b5_foreign_witness_cap_512_protects_local_contacts_and_limits_one_per_bundle() {
    assert_eq!(MAX_WITNESS_PROOFS, 512);
    assert_eq!(MAX_FOREIGN_TRACES_PER_SENDER, 64);

    let dir = tempdir().unwrap();
    let pw = "pw-b5";
    let (mut bob, _) = human_money_core::test_utils::setup_service_with_profile(
        dir.path(),
        &human_money_core::test_utils::ACTORS.bob,
        "Bob",
        pw,
    );
    let alice_id = &human_money_core::test_utils::ACTORS.alice.identity;
    let hacker_id = &human_money_core::test_utils::ACTORS.hacker.identity;
    let charlie_id = &human_money_core::test_utils::ACTORS.charlie.identity;

    let contact_v = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(charlie_id.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "5.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
        &charlie_id.signing_key,
    );
    let contact_proof = build_signed_conflict_proof(alice_id, charlie_id, 10);
    let contact_pid = contact_proof.proof_id.clone();

    {
        let (w, _) = bob.get_unlocked_mut_for_test();
        w.add_voucher_instance("local-charlie".into(), contact_v, VoucherStatus::Active);
        w.witness_proof_store.entries.push(contact_proof);
        for i in 1..MAX_WITNESS_PROOFS {
            let mut key_bytes = [0u8; 32];
            key_bytes[0..2].copy_from_slice(&(i as u16).to_le_bytes());
            let sk = SigningKey::from_bytes(&key_bytes);
            let did = create_user_id(&sk.verifying_key()).unwrap();
            let off = human_money_core::models::profile::UserIdentity {
                user_id: did,
                signing_key: sk.clone(),
                public_key: sk.verifying_key(),
                mnemonic_entropy: None,
                mnemonic_language: None,
                has_bip39_passphrase: false,
                mnemonic_retained: false,
            };
            let mut p = build_signed_conflict_proof(alice_id, &off, 20);
            let mut raw_tag = [9u8; 32];
            raw_tag[0] = (i as u8).wrapping_add(1);
            raw_tag[1] = (i >> 8) as u8;
            let tag_i = bs58::encode(raw_tag).into_string();
            p.ds_tag = tag_i.clone();
            p.proof_id = derive_proof_id(&p.offender_id, &tag_i, "e", "c", false).unwrap();
            w.witness_proof_store.entries.push(p);
        }
        assert_eq!(w.witness_proof_store.entries.len(), MAX_WITNESS_PROOFS);
    }
    bob.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let bob_uid = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let carrier_raw = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "10.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
        &human_money_core::test_utils::REGULAR_TEST_STANDARD.1,
        &alice_id.signing_key,
    );
    let hk_carrier =
        human_money_core::test_utils::derive_holder_key(&carrier_raw, &alice_id.signing_key);
    let (carrier_v, _) = carrier_raw
        .create_transaction(
            &human_money_core::test_utils::REGULAR_TEST_STANDARD.0,
            &alice_id.user_id,
            &alice_id.signing_key,
            hk_carrier,
            &bob_uid,
            "10.00",
            None,
        )
        .unwrap();
    let (h1, h2) = make_signed_sst_collision_pair(&hacker_id.signing_key, 1);
    let (c1, c2) = make_signed_sst_collision_pair(&alice_id.signing_key, 2);
    let (bundle_bytes, _) =
        human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks(
            alice_id,
            vec![carrier_v],
            &bob_uid,
            None,
            vec![h1, h2, c1, c2],
            Vec::new(),
            None,
            BTreeMap::new(),
            BTreeMap::new(),
            Vec::new(),
            BTreeMap::new(),
            Vec::new(),
            None,
            None,
        )
        .unwrap();
    let std_toml_map = HashMap::from([(
        human_money_core::test_utils::REGULAR_TEST_STANDARD
            .0
            .immutable
            .identity
            .uuid
            .clone(),
        (*human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML).clone(),
    )]);
    bob.receive_bundle(&bundle_bytes, &std_toml_map, None, Some(pw), false)
        .unwrap();

    bob.with_wallet(|w| {
        assert_eq!(w.witness_proof_store.entries.len(), MAX_WITNESS_PROOFS);
        assert!(
            w.witness_proof_store
                .entries
                .iter()
                .any(|p| p.proof_id == contact_pid),
            "B5: locally known contact witness proof must survive eviction"
        );
        let new_from_bundle = w
            .witness_proof_store
            .entries
            .iter()
            .filter(|p| p.offender_id == hacker_id.user_id || p.offender_id == alice_id.user_id)
            .count();
        assert_eq!(
            new_from_bundle, 1,
            "B5: at most 1 new foreign witness proof may be admitted per bundle"
        );
    })
    .unwrap();
}

// ============================================================================
// B6: Obfuscated Archive Filenames, Location Binding & `purge_expired`
// ============================================================================

#[test]
fn b6_archive_obfuscates_paths_enforces_location_binding_and_purges_expired() {
    let dir = tempdir().unwrap();
    let archive = FileVoucherArchive::with_key(dir.path(), [0x42u8; 32]);
    let alice = &human_money_core::test_utils::ACTORS.alice.identity;
    let std_def = &human_money_core::test_utils::REGULAR_TEST_STANDARD.0;
    let std_hash = &human_money_core::test_utils::REGULAR_TEST_STANDARD.1;

    let old_dt = DateTime::parse_from_rfc3339("2020-01-15T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let v_old = MockTimeGuard::with(old_dt, || {
        human_money_core::test_utils::create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
    });
    let v_live = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "15.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P5Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    );

    archive
        .archive_voucher(&v_old, &alice.user_id, std_def)
        .unwrap();
    archive
        .archive_voucher(&v_live, &alice.user_id, std_def)
        .unwrap();

    assert!(!dir.path().join(&v_old.voucher_id).exists());
    assert!(
        archive
            .test_obfuscated_record_path(&v_old.voucher_id, &v_old.transactions[0].t_id)
            .exists()
    );

    let old_path =
        archive.test_obfuscated_record_path(&v_old.voucher_id, &v_old.transactions[0].t_id);
    let live_path =
        archive.test_obfuscated_record_path(&v_live.voucher_id, &v_live.transactions[0].t_id);
    let saved_live = std::fs::read(&live_path).unwrap();
    std::fs::copy(&old_path, &live_path).unwrap();
    let swap_err = archive
        .get_archived_voucher(&v_live.voucher_id)
        .unwrap_err();
    assert!(matches!(swap_err, StorageError::IntegrityViolation(_)));
    std::fs::write(&live_path, saved_live).unwrap();

    let purged = archive
        .purge_expired(Utc::now(), Duration::days(365))
        .unwrap();
    assert_eq!(purged, 1);
    assert!(matches!(
        archive.get_archived_voucher(&v_old.voucher_id),
        Err(StorageError::NotFound)
    ));
    assert_eq!(
        archive
            .get_archived_voucher(&v_live.voucher_id)
            .unwrap()
            .voucher_id,
        v_live.voucher_id
    );
}
