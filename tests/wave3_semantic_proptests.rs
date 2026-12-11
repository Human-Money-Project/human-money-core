//! Wave-3 Semantic Proptests & Regression Invariants for `human-money-core` v0.7.4.
//!
//! Covers:
//! - Proptest 1 (`#2`): Zero-knowledge Hop AEAD key requires the private L1 `voucher_secret`
//! - Proptest 2 (`#4`): Canonical `derive_proof_id` is deterministic and bijective over `(ds_tag, sender_ephemeral_pub, commitment_c, is_test)`
//! - Proptest 3 (`#6`): `derive_deterministic_change_key` separates distinct `(prev_hash, input_eph_pub)` pairs (including concatenation boundaries)
//! - Regression `#3`: Unrelated dust split embedding a target `eph_pub` in its change anchor never suppresses legitimate `import_proof` / gossip fraud detection for the real target voucher
//! - Regression `#5`: Stale/Rev-1 conflicting QC sidecars in an incoming offline bundle never purge active Rev-2 `l2_finalized_hops`
//! - Regression `#6`: Foreign split transactions whose change anchor collides with the recipient's deterministic change key are rejected on receive (`SecurityViolation`); non-colliding positive control succeeds with exact `spendable_balance`
//! - Regression `#7`: Post-restore reconciliation verifies own unfinalized split-change hop via full `N/N` `ConfirmedEntry` (and fails closed as `Inconclusive` below `N/N`) before unlocking
//! - Regression `#9`: Moderate forward clock jump (`< 5Y`) clamps `run_storage_cleanup`, `expire_intent_if_overdue`, and `cleanup_terminal_intents` to `min(now, last_seal_timestamp)` without writing future seal timestamps
//! - Regression `#10`: Proven live gossip pair (`witness_proof_store` / `gossip_cache.proven_live_pairs`) blocks accepting downstream transfers of that spent fork via an innocent intermediary
//! - Regression `#11`: Creator recirculation at depth `>= CONSOLIDATION_ZONE_THRESHOLD` is rejected with `ValidationError::IssuerRecirculationForbidden`
//! - Regression `#12`: `AppService::record_intent_server_receipts` accepts valid `PoW = 0` competing `LockEntry` conflict evidence
//! - Regression `#13`: `AppService::login` rejects a tampered `WalletSeal` whose `payload.user_id` matches another user (`AppError::SealIntegrityFailed`)

use std::collections::{BTreeMap, HashMap};
use std::str::FromStr;

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::error::{AppError, Error, ValidationError, VoucherCoreError};
use human_money_core::humoco_proto::{
    AnchorAuthority, AnchorManifest, CommitteeSignature, GenesisTicket, ImportAck, LockEntry,
    LockReceipt, LockReceiptKind, MigrationCert, NominatedBy, QuorumCertificate, derive_bucket,
    derive_hop_aead_key, derive_slot, encode_quarter, rotation::compute_import_union_state_hash,
};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::layer2_api::{
    ObservedSlotState, ReceiveL2Evidence, VoucherReconciliationResult,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::{LocalSealRecord, SyncStatus, WalletSeal};
use human_money_core::models::signature::DetachedSignature;
use human_money_core::models::voucher::{
    CONSOLIDATION_ZONE_THRESHOLD, NewVoucherData, ValueDefinition, Voucher,
};
use human_money_core::services::conflict_manager::{
    create_fingerprint_for_transaction, create_proof_of_double_spend, derive_proof_id,
    encrypt_transaction_timestamp, resign_proof_of_double_spend,
};
use human_money_core::services::crypto::{
    EphemeralKey, decode_bs58_fixed, derive_deterministic_change_key, get_hash,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    HopPlaintextPayload, build_hop_lock_entry, calculate_l2_payload_hash_raw, decrypt_hop_payload,
    derive_anchor_mig_signing_key, derive_challenge_tag_bytes, encrypt_hop_payload,
    extract_layer2_voucher_id, privacy_guard_commitment,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, build_creator_rotation_proposal,
};
use human_money_core::services::trap_manager::generate_sst_v5_proof;
use human_money_core::services::utils::{
    current_unix_timestamp_ms, parse_timestamp_ms, set_mock_time, to_canonical_json,
};
use human_money_core::storage::{AuthMethod, FileStorage};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, TestUser, derive_holder_key,
    setup_in_memory_wallet, setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::instance::{PendingRestoreStatus, VoucherStatus};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use proptest::prelude::*;
use rust_decimal::Decimal;
use tempfile::TempDir;

struct MockTimeGuard;

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn standards_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn make_committee_3(
    seed: u8,
    creator_mig_pub: [u8; 32],
    cosigner_mig_pub: [u8; 32],
    retain_q: u16,
) -> (AnchorManifest, [SigningKey; 3], [u8; 32]) {
    let keys = [
        SigningKey::from_bytes(&[seed; 32]),
        SigningKey::from_bytes(&[seed.wrapping_add(1); 32]),
        SigningKey::from_bytes(&[seed.wrapping_add(2); 32]),
    ];
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![
            signed_server_entry(
                format!("https://s{seed}a.example/sync.php"),
                format!("https://s{seed}a.example/locks"),
                &keys[0],
                keys[0].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
            signed_server_entry(
                format!("https://s{seed}b.example/sync.php"),
                format!("https://s{seed}b.example/locks"),
                &keys[1],
                keys[1].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
            signed_server_entry(
                format!("https://s{seed}c.example/sync.php"),
                format!("https://s{seed}c.example/locks"),
                &keys[2],
                keys[2].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
        ],
        authority: AnchorAuthority {
            creator_mig_pub,
            cosigner_mig_pubs: vec![cosigner_mig_pub],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000 + u64::from(seed),
        retain_until_quarter: retain_q,
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    (manifest, keys, anchor_id)
}

fn make_tickets(
    anchor_id: [u8; 32],
    retain_q: u16,
    issued_at: u64,
    keys: &[SigningKey; 3],
) -> Vec<GenesisTicket> {
    keys.iter()
        .map(|sk| {
            let mut t = GenesisTicket {
                anchor_id,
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

fn build_rev2_rotation(
    rev1_manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    rev1_keys: &[SigningKey; 3],
    cmig: &SigningKey,
    retain_q: u16,
) -> (AnchorManifest, Vec<GenesisTicket>) {
    let rev2_s0_key = SigningKey::from_bytes(&[80u8; 32]);
    let s0_replacement = signed_server_entry(
        "https://r2a.example/sync.php",
        "https://r2a.example/locks",
        &rev2_s0_key,
        rev2_s0_key.verifying_key().to_bytes(),
        NominatedBy::Creator,
    );
    let prop = build_creator_rotation_proposal(
        *anchor_id,
        rev1_manifest,
        2,
        vec![
            s0_replacement,
            rev1_manifest.servers[1].clone(),
            rev1_manifest.servers[2].clone(),
        ],
        rev1_manifest.issued_at_ms / 1_000 + 1_000,
        cmig,
    )
    .unwrap();
    let ph = prop.core_digest().unwrap();
    let sh = compute_import_union_state_hash(anchor_id, 2, None, &BTreeMap::new()).unwrap();
    let acks: Vec<_> = [&rev2_s0_key, &rev1_keys[1], &rev1_keys[2]]
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id: *anchor_id,
                proposal_hash: ph,
                to_rev: 2,
                imported_state_hash: sh,
                retain_until_quarter: retain_q,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: rev1_manifest.issued_at_ms / 1_000 + 1_010,
                sig: [0; 64],
            };
            a.sig = sk.sign(&a.digest()).to_bytes();
            a
        })
        .collect();
    let cd = MigrationCert::commit_digest(anchor_id, &ph, 2, &sh);
    let csigs: Vec<_> = [&rev1_keys[0], &rev1_keys[1]]
        .iter()
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: rev1_manifest.issued_at_ms / 1_000 + 1_020,
            sig: sk.sign(&cd).to_bytes(),
        })
        .collect();
    let rev2_manifest = assemble_migrated_manifest(rev1_manifest, anchor_id, prop, sh, acks, csigs)
        .unwrap()
        .0;
    let rev2_keys = [rev2_s0_key, rev1_keys[1].clone(), rev1_keys[2].clone()];
    let tickets = make_tickets(*anchor_id, retain_q, 1_760_005_000, &rev2_keys);
    (rev2_manifest, tickets)
}

#[allow(clippy::too_many_arguments)]
fn sign_receipt(
    sk: &SigningKey,
    kind: LockReceiptKind,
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
        bucket_head: [0x44; 32],
        recipient_nonce: nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

fn build_qc(receipts: Vec<LockReceipt>) -> QuorumCertificate {
    let first = &receipts[0];
    QuorumCertificate {
        slot: first.slot,
        child_lock: first.child_lock,
        receipts,
    }
}

fn setup_anchored_committee_on_app_with_quarter(
    app: &mut AppService,
    pw: &str,
    nonce: &[u8],
    seed: u8,
    retain_q: u16,
) -> (
    AnchorManifest,
    Vec<GenesisTicket>,
    [SigningKey; 3],
    [u8; 32],
    SigningKey,
) {
    let cmig = app
        .with_wallet_and_identity(|_, id| derive_anchor_mig_signing_key(id, nonce))
        .unwrap()
        .unwrap();
    let gmig = SigningKey::from_bytes(&[seed.wrapping_add(1); 32]);
    let (manifest, keys, anchor_id) = make_committee_3(
        seed,
        cmig.verifying_key().to_bytes(),
        gmig.verifying_key().to_bytes(),
        retain_q,
    );
    let tickets = make_tickets(anchor_id, retain_q, 1_760_000_000, &keys);
    app.register_l2_anchor_template_with_nonce(
        manifest.clone(),
        tickets.clone(),
        Some(nonce),
        Some(pw),
    )
    .unwrap();
    (manifest, tickets, keys, anchor_id, cmig)
}

fn setup_anchored_committee_on_app(
    app: &mut AppService,
    pw: &str,
    nonce: &[u8],
    seed: u8,
) -> (
    AnchorManifest,
    Vec<GenesisTicket>,
    [SigningKey; 3],
    [u8; 32],
    SigningKey,
) {
    let retain_q = encode_quarter(2035, 4).unwrap();
    setup_anchored_committee_on_app_with_quarter(app, pw, nonce, seed, retain_q)
}

fn mint_anchored_active_voucher_on_app(
    app: &mut AppService,
    pw: &str,
    anchor_id: [u8; 32],
    amount: &str,
) -> (Voucher, String) {
    let stds = standards_map();
    let toml = stds.values().next().unwrap();
    let creator_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = app
        .create_new_voucher(
            toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(creator_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: amount.into(),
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
        &v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    let detached = DetachedSignature::new(gsig);
    let gwallet = setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
    let gsig_bytes = gwallet
        .create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &v,
            detached,
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    app.process_and_attach_signature(&gsig_bytes, &stds, None, Some(pw))
        .unwrap();

    app.with_wallet(|w| {
        w.voucher_store
            .vouchers
            .iter()
            .find(|(_, inst)| inst.voucher.voucher_id == v.voucher_id)
            .map(|(lid, inst)| (inst.voucher.clone(), lid.clone()))
            .unwrap()
    })
    .unwrap()
}

fn make_plain_guaranteed_live_voucher(creator: &TestUser, amount: &str) -> Voucher {
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let mut v = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(creator.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: amount.into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &creator.identity.signing_key,
    )
    .unwrap();
    let gsig = test_utils::create_guarantor_signature_with_time(
        &v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    v.signatures.push(gsig);
    v
}

fn resign_non_init_tx(
    voucher: &mut Voucher,
    tx_idx: usize,
    sender_perm_key: &SigningKey,
    eph_key: &EphemeralKey,
) {
    let l2_voucher_id = extract_layer2_voucher_id(voucher).unwrap();
    let is_test = voucher.non_redeemable_test_voucher;
    let ds_tag = voucher.transactions[tx_idx]
        .trap_data
        .as_ref()
        .expect("trap_data")
        .ds_tag
        .clone();

    let mut tx_for_id = voucher.transactions[tx_idx].clone();
    tx_for_id.t_id.clear();
    tx_for_id.trap_data = None;
    tx_for_id.privacy_guard = None;
    tx_for_id.layer2_signature = None;
    tx_for_id.sender_identity_signature = None;
    let new_tid = get_hash(to_canonical_json(&tx_for_id).unwrap());

    let tx = &mut voucher.transactions[tx_idx];
    tx.t_id = new_tid.clone();
    let guard_hash = privacy_guard_commitment(tx.privacy_guard.as_deref());
    let trap = generate_sst_v5_proof(
        sender_perm_key,
        &eph_key.blinding_scalar().unwrap(),
        &eph_key.public_point().unwrap(),
        &eph_key.commitment_point().unwrap(),
        &ds_tag,
        &new_tid,
        &guard_hash,
    )
    .unwrap();
    tx.trap_data = Some(trap.clone());

    let t_id_32 = decode_bs58_fixed::<32>(&new_tid, "t_id").unwrap();
    let eph_pub_32 = eph_key.verifying_key().to_bytes();
    let enc_ts = encrypt_transaction_timestamp(tx).unwrap();
    let created_ms = parse_timestamp_ms(&tx.t_time).unwrap();
    let payload_hash = calculate_l2_payload_hash_raw(
        &l2_voucher_id,
        &ds_tag,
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
        is_test,
    );
    tx.layer2_signature = Some(bs58::encode(eph_key.sign(&payload_hash).to_bytes()).into_string());
}

// ---------------------------------------------------------------------------
// 3 Compact Proptest Harnesses (#2, #4, #6)
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// Invariant #2 (Proptest 1): Hop AEAD key strictly depends on the private L1 `voucher_secret`.
    /// Arbitrary public-server-visible inputs (`anchor_id`, `ds_tag`, `sender_pubkey`) cannot
    /// decrypt a `LockEntry` encrypted under a different 32-byte `voucher_secret`.
    #[test]
    fn proptest_wave3_2_zk_aead_secret_domain_separation(
        anchor_id in prop::array::uniform32(any::<u8>()),
        secret_a in prop::array::uniform32(any::<u8>()),
        secret_b in prop::array::uniform32(any::<u8>()),
        ds_tag in prop::array::uniform32(any::<u8>()),
        sender_pub in prop::array::uniform32(any::<u8>()),
        child_lock in prop::array::uniform32(any::<u8>()),
        timestamp_ms in 1_700_000_000_000u64..2_000_000_000_000u64,
    ) {
        prop_assume!(secret_a != secret_b);
        let key_a = derive_hop_aead_key(&anchor_id, &secret_a, &ds_tag, &sender_pub);
        let key_b = derive_hop_aead_key(&anchor_id, &secret_b, &ds_tag, &sender_pub);
        prop_assert_ne!(key_a, key_b);

        let slot = derive_slot(&anchor_id, &ds_tag);
        let plaintext = HopPlaintextPayload {
            is_genesis: false,
            non_redeemable_test_voucher: false,
            l2_voucher_id: [0x11; 32],
            commitment_c: [0x22; 32],
            trap_p: [0x33; 32],
            sigma_c: [0x44; 32],
            sigma_z_x: [0x55; 32],
            sigma_z_h: [0x66; 32],
            privacy_guard_hash: None,
            encrypted_timestamp: u128::from(timestamp_ms),
            created_at_ms: timestamp_ms,
            deletable_at_ms: None,
            layer2_signature: [0x77; 64],
        };
        let enc = encrypt_hop_payload(
            &anchor_id,
            &secret_a,
            &ds_tag,
            &slot,
            &child_lock,
            &sender_pub,
            &plaintext,
        )
        .expect("encrypt_hop_payload must succeed");

        let entry = LockEntry {
            slot,
            parent_slot: [0; 32],
            output_branch: 0,
            depth: 1,
            child_lock,
            sender_pubkey: sender_pub,
            receiver_pubkey_hash: [0x88; 32],
            change_pubkey_hash: None,
            causal_sig: [0; 64],
            root_mig_sig: None,
            encrypted_payload: enc,
            pow_nonce: 0,
        };

        let decrypted = decrypt_hop_payload(&anchor_id, &secret_a, &ds_tag, &entry)
            .expect("decrypt with matching secret must succeed");
        prop_assert_eq!(decrypted.l2_voucher_id, plaintext.l2_voucher_id);
        prop_assert_eq!(decrypted.created_at_ms, plaintext.created_at_ms);

        let wrong_secret_res = decrypt_hop_payload(&anchor_id, &secret_b, &ds_tag, &entry);
        prop_assert!(
            matches!(wrong_secret_res, Err(VoucherCoreError::Validation(ValidationError::SecurityViolation(_)))),
            "Decryption with wrong voucher_secret must fail with SecurityViolation error, got: {:?}",
            wrong_secret_res
        );
    }

    /// Invariant #4 (Proptest 2): Canonical `derive_proof_id` is deterministic and strictly
    /// separates `(offender_id, ds_tag, sender_ephemeral_pub, commitment_c, is_test)`.
    #[test]
    fn proptest_wave3_4_derive_proof_id_bijection(
        offender in "[a-zA-Z0-9:]{8,24}",
        ds_tag_bytes in prop::array::uniform32(any::<u8>()),
        eph_bytes_a in prop::array::uniform32(any::<u8>()),
        eph_bytes_b in prop::array::uniform32(any::<u8>()),
        c_bytes_a in prop::array::uniform32(any::<u8>()),
        c_bytes_b in prop::array::uniform32(any::<u8>()),
        is_test in any::<bool>(),
    ) {
        prop_assume!(eph_bytes_a != eph_bytes_b || c_bytes_a != c_bytes_b);
        let ds_tag = bs58::encode(ds_tag_bytes).into_string();
        let eph_a = bs58::encode(eph_bytes_a).into_string();
        let eph_b = bs58::encode(eph_bytes_b).into_string();
        let c_a = bs58::encode(c_bytes_a).into_string();
        let c_b = bs58::encode(c_bytes_b).into_string();

        let id_a1 = derive_proof_id(&offender, &ds_tag, &eph_a, &c_a, is_test).unwrap();
        let id_a2 = derive_proof_id(&offender, &ds_tag, &eph_a, &c_a, is_test).unwrap();
        let id_b = derive_proof_id(&offender, &ds_tag, &eph_b, &c_b, is_test).unwrap();
        let id_other_realm = derive_proof_id(&offender, &ds_tag, &eph_a, &c_a, !is_test).unwrap();

        prop_assert_eq!(&id_a1, &id_a2);
        prop_assert_ne!(&id_a1, &id_b);
        prop_assert_ne!(&id_a1, &id_other_realm);
        if c_bytes_a != c_bytes_b {
            let id_diff_c = derive_proof_id(&offender, &ds_tag, &eph_a, &c_b, is_test).unwrap();
            prop_assert_ne!(&id_a1, &id_diff_c);
        }
        if eph_bytes_a != eph_bytes_b {
            let id_diff_eph = derive_proof_id(&offender, &ds_tag, &eph_b, &c_a, is_test).unwrap();
            prop_assert_ne!(&id_a1, &id_diff_eph);
        }

        let id_none_c = derive_proof_id(&offender, &ds_tag, &eph_a, "none", is_test).unwrap();
        let id_empty_c = derive_proof_id(&offender, &ds_tag, &eph_a, "", is_test).unwrap();
        let id_none_eph = derive_proof_id(&offender, &ds_tag, "none", &c_a, is_test).unwrap();
        prop_assert_ne!(&id_a1, &id_none_c);
        prop_assert_ne!(&id_none_c, &id_empty_c);
        prop_assert_ne!(&id_a1, &id_none_eph);
    }

    /// Invariant #6 (Proptest 3): Deterministic change key derivation separates `(prev_hash, input_eph_pub)`,
    /// including length-ambiguous boundary concatenations like `("ab", "c")` vs `("a", "bc")`.
    #[test]
    fn proptest_wave3_6_change_key_input_ephemeral_separation(
        sk_seed in prop::array::uniform32(any::<u8>()),
        prev_a in "[a-zA-Z0-9]{1,20}",
        prev_b in "[a-zA-Z0-9]{1,20}",
        eph_a in "[a-zA-Z0-9]{1,20}",
        eph_b in "[a-zA-Z0-9]{1,20}",
    ) {
        let sk = SigningKey::from_bytes(&sk_seed);
        let k_aa = derive_deterministic_change_key(&sk, &prev_a, &eph_a).unwrap();
        let k_aa_repeat = derive_deterministic_change_key(&sk, &prev_a, &eph_a).unwrap();
        prop_assert_eq!(k_aa.verifying_key().to_bytes(), k_aa_repeat.verifying_key().to_bytes());

        if (prev_a.as_str(), eph_a.as_str()) != (prev_b.as_str(), eph_b.as_str()) {
            let k_bb = derive_deterministic_change_key(&sk, &prev_b, &eph_b).unwrap();
            prop_assert_ne!(k_aa.verifying_key().to_bytes(), k_bb.verifying_key().to_bytes());
        }
        if eph_a != eph_b {
            let k_ab = derive_deterministic_change_key(&sk, &prev_a, &eph_b).unwrap();
            prop_assert_ne!(k_aa.verifying_key().to_bytes(), k_ab.verifying_key().to_bytes());
        }

        let boundary_1 = derive_deterministic_change_key(&sk, "ab", "c").unwrap();
        let boundary_2 = derive_deterministic_change_key(&sk, "a", "bc").unwrap();
        prop_assert_ne!(
            boundary_1.verifying_key().to_bytes(),
            boundary_2.verifying_key().to_bytes()
        );
    }
}

// ---------------------------------------------------------------------------
// Focused Wave-3 Regression Tests (#3, #5, #6, #7, #9, #10, #11, #12, #13)
// ---------------------------------------------------------------------------

/// `#3`: Holding a small foreign dust split whose change anchor hashes reference a target
/// voucher's `sender_ephemeral_pub` on an unrelated `parent_t_id` MUST NOT prevent admitting a
/// genuine double-spend proof or rejecting the double-spent target voucher on receive.
#[test]
fn wave3_f3_dust_split_unrelated_change_anchor_does_not_suppress_target_fraud_proof() {
    let dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;
    let david = &ACTORS.david.identity;
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let stds = standards_map();

    let pw = "charlie-pw";
    let (mut charlie_app, _) =
        setup_service_with_profile(dir.path(), &ACTORS.charlie, "Charlie", pw);
    let charlie_id = charlie_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    let v_target = make_plain_guaranteed_live_voucher(&ACTORS.alice, "500.00");
    let target_spend_key = derive_holder_key(&v_target, &alice.signing_key);
    let target_eph_bytes = target_spend_key.verifying_key().to_bytes();

    let (v_spend_a, _) = v_target
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            derive_holder_key(&v_target, &alice.signing_key),
            &david.user_id,
            "500.00",
            None,
        )
        .unwrap();
    let (v_spend_b, _) = v_target
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            derive_holder_key(&v_target, &alice.signing_key),
            &charlie_id,
            "500.00",
            None,
        )
        .unwrap();
    let tx_a = v_spend_a.transactions.last().unwrap().clone();
    let tx_b = v_spend_b.transactions.last().unwrap().clone();
    let fp_a = create_fingerprint_for_transaction(&tx_a, &v_spend_a).unwrap();
    let fp_b = create_fingerprint_for_transaction(&tx_b, &v_spend_b).unwrap();
    let mut genuine_proof = create_proof_of_double_spend(
        alice.user_id.clone(),
        v_target.transactions[0].t_id.clone(),
        fp_a.ds_tag.clone(),
        vec![tx_a, tx_b],
        v_target.valid_until.clone(),
        david,
        false,
    )
    .unwrap();
    genuine_proof.fingerprints = vec![fp_a, fp_b];
    resign_proof_of_double_spend(&mut genuine_proof, david).unwrap();

    let v_dust = make_plain_guaranteed_live_voucher(&ACTORS.alice, "10.00");
    let dust_key = derive_holder_key(&v_dust, &alice.signing_key);
    let dust_eph = derive_holder_key(&v_dust, &alice.signing_key);
    let (mut v_dust_split, _) = v_dust
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            dust_key,
            &charlie_id,
            "1.00",
            Some(true),
        )
        .unwrap();
    {
        // Pair target's `eph_pub` with a DECOY `commitment_c` hash (different from `genuine_proof`'s
        // real `target_c_bytes`) so global `(eph, false)` whitelisting would fail-closed reject `genuine_proof`.
        let dust_last = v_dust_split.transactions.last_mut().unwrap();
        dust_last.change_ephemeral_pub_hash = Some(get_hash(target_eph_bytes));
        dust_last.change_commitment_hash = Some(get_hash([0xDEu8; 32]));
    }
    resign_non_init_tx(&mut v_dust_split, 1, &alice.signing_key, &dust_eph);

    let (dust_bundle, _) = setup_in_memory_wallet(alice)
        .create_and_encrypt_transaction_bundle(
            alice,
            vec![v_dust_split],
            &charlie_id,
            None,
            vec![],
            vec![],
            Some("Alice".into()),
        )
        .unwrap();
    charlie_app
        .receive_bundle(&dust_bundle, &stds, None, Some(pw), true)
        .unwrap();

    charlie_app.import_proof(genuine_proof, Some(pw)).unwrap();
    let proofs: Vec<_> = charlie_app
        .with_wallet(|w| w.proof_store.proofs.values().cloned().collect())
        .unwrap();
    assert_eq!(proofs.len(), 1);
    assert_eq!(proofs[0].proof.offender_id, alice.user_id);

    let (fraud_bundle, _) = setup_in_memory_wallet(alice)
        .create_and_encrypt_transaction_bundle(
            alice,
            vec![v_spend_b],
            &charlie_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    let recv_res = charlie_app.receive_bundle(&fraud_bundle, &stds, None, Some(pw), true);
    assert!(
        matches!(recv_res, Err(Error::KnownOffenderTransactionBlocked { .. })),
        "#3: Target fraud spend must be blocked once genuine proof is admitted despite unrelated dust change anchor, got: {recv_res:?}"
    );
}

fn build_conflicting_rev1_qc(
    rev1_keys: &[SigningKey; 3],
    anchor_id: &[u8; 32],
    retain_q: u16,
    slot1: [u8; 32],
) -> QuorumCertificate {
    let alt_child = [0xAAu8; 32];
    let conflicting_eh_rev1 = [0x88u8; 32];
    let rev1_r0 = sign_receipt(
        &rev1_keys[0],
        LockReceiptKind::FirstWrite,
        anchor_id,
        retain_q,
        1,
        slot1,
        alt_child,
        conflicting_eh_rev1,
        [1u8; 32],
    );
    let rev1_r1 = sign_receipt(
        &rev1_keys[1],
        LockReceiptKind::FirstWrite,
        anchor_id,
        retain_q,
        1,
        slot1,
        alt_child,
        conflicting_eh_rev1,
        [2u8; 32],
    );
    build_qc(vec![rev1_r0, rev1_r1])
}

#[allow(clippy::too_many_arguments)]
fn send_unrelated_bundle_with_rev1_qc(
    app: &mut AppService,
    alice: &human_money_core::models::profile::UserIdentity,
    bob_id: &str,
    pw: &str,
    stds: &HashMap<String, String>,
    init_t_id: &str,
    anchor_id: &[u8; 32],
    rev1_keys: &[SigningKey; 3],
    retain_q: u16,
    slot1: [u8; 32],
) {
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let v_unrelated = make_plain_guaranteed_live_voucher(&ACTORS.alice, "5.00");
    let k_unrel = derive_holder_key(&v_unrelated, &alice.signing_key);
    let (v_unrel_sent, _) = v_unrelated
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            k_unrel,
            bob_id,
            "5.00",
            None,
        )
        .unwrap();
    let (unrel_bundle, _) = setup_in_memory_wallet(alice)
        .create_and_encrypt_transaction_bundle(
            alice,
            vec![v_unrel_sent],
            bob_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    let sidecars = [(
        init_t_id.to_string(),
        vec![build_conflicting_rev1_qc(
            rev1_keys, anchor_id, retain_q, slot1,
        )],
    )];
    let ev = ReceiveL2Evidence {
        quorum_certificates: &sidecars,
        competing_entries: &[],
        outgoing_slot_states: &[],
        green_checkouts: &[],
    };
    app.receive_bundle_with_companions(
        &unrel_bundle,
        stds,
        None,
        Some(pw),
        true,
        Some(&ev),
        |_, _| Ok(Vec::new()),
    )
    .unwrap();
}

struct F5Fixture {
    alice_dir: TempDir,
    bob_dir: TempDir,
    alice_app: AppService,
    bob_app: AppService,
    bob_id: String,
    alice_change_lid: String,
    rev1_keys: [SigningKey; 3],
    rev2_s0_key: SigningKey,
    rev2_manifest: AnchorManifest,
    anchor_id: [u8; 32],
    retain_q: u16,
    init_t_id: String,
    slot1: [u8; 32],
    slot1_hex: String,
    built_entry: LockEntry,
    eh2: [u8; 32],
    rev2_finalized_before: Option<human_money_core::FinalizedHopEntry>,
}

fn setup_f5_rev2_finalized_bob(pw: &str, stds: &HashMap<String, String>) -> F5Fixture {
    let alice_dir = TempDir::new().unwrap();
    let bob_dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;

    let (mut alice_app, _) =
        setup_service_with_profile(alice_dir.path(), &ACTORS.alice, "Alice", pw);
    let (rev1_manifest, rev1_tickets, rev1_keys, anchor_id, cmig) =
        setup_anchored_committee_on_app(&mut alice_app, pw, b"wave3-f5-committee", 70);
    let retain_q = rev1_manifest.retain_until_quarter;
    let rev2_s0_key = SigningKey::from_bytes(&[80u8; 32]);
    let (rev2_manifest, _) =
        build_rev2_rotation(&rev1_manifest, &anchor_id, &rev1_keys, &cmig, retain_q);

    let (mut bob_app, _) = setup_service_with_profile(bob_dir.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    bob_app
        .register_l2_anchor_template(rev1_manifest, rev1_tickets, Some(pw))
        .unwrap();
    bob_app
        .update_l2_anchor_manifest(rev2_manifest.clone(), Some(pw))
        .unwrap();

    let (v0, v0_lid) = mint_anchored_active_voucher_on_app(&mut alice_app, pw, anchor_id, "100.00");
    let res1 = alice_app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: bob_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: v0_lid.clone(),
                    amount_to_send: "40.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: None,
                wot_sync_json: None,
                contact_card_json: None,
            },
            stds,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let alice_change_lid = alice_app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .keys()
                .find(|k| *k != &v0_lid)
                .cloned()
                .unwrap()
        })
        .unwrap();

    bob_app
        .receive_bundle(&res1.bundle_bytes, stds, None, Some(pw), true)
        .unwrap();
    let (bob_lid, v1) = bob_app
        .with_wallet(|w| {
            let (lid, inst) = w.voucher_store.vouchers.iter().next().unwrap();
            (lid.clone(), inst.voucher.clone())
        })
        .unwrap();

    let k1_proof = derive_holder_key(&v0, &alice.signing_key);
    let causal_1 = create_output_proof(&v1, k1_proof).unwrap();
    let causal_map = BTreeMap::from([(v1.transactions[1].t_id.clone(), causal_1)]);
    let built_entry = build_hop_lock_entry(&v1, 1, &causal_map, None, 0).unwrap();

    assert_eq!(
        bob_app
            .reconcile_voucher_hop_entry(
                &bob_lid,
                1,
                ObservedSlotState::ConfirmedEntry {
                    entry: &built_entry,
                    responded_matching: 3,
                    total_servers: 3,
                    threshold: 2,
                },
                Some(&rev2_manifest),
                0,
                Some(pw),
            )
            .unwrap(),
        VoucherReconciliationResult::UnspentSafe
    );

    let init_t_id = v1.transactions[0].t_id.clone();
    let slot1 = derive_slot(
        &anchor_id,
        &derive_challenge_tag_bytes(&v1.transactions[1]).unwrap(),
    );
    let slot1_hex = hex::encode(slot1);
    let eh2 = built_entry.entry_hash().unwrap();
    // #1: Unsigned HTTP `GET` reconciliation on a foreign transfer hop must NOT pollute Pool-2 finality.
    bob_app
        .with_wallet(|w| {
            assert!(
                w.profile
                    .l2_finalized_hops
                    .get(&init_t_id)
                    .and_then(|m| m.get(&slot1_hex))
                    .is_none()
            );
        })
        .unwrap();
    // Pre-seed Pool-2 finality on Bob's wallet (as produced by a prior verified Green checkout)
    // so `wave3_f5a` / `wave3_f5b` verify active-revision finality protection against stale Rev-1 QCs.
    bob_app
        .get_wallet_mut()
        .unwrap()
        .profile
        .l2_finalized_hops
        .entry(init_t_id.clone())
        .or_default()
        .insert(
            slot1_hex.clone(),
            human_money_core::FinalizedHopEntry {
                child_lock: hex::encode(built_entry.child_lock),
                entry_hash: hex::encode(eh2),
            },
        );
    bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    bob_app
        .update_l2_anchor_manifest(rev2_manifest.clone(), Some(pw))
        .unwrap();
    let rev2_finalized_before = bob_app
        .with_wallet(|w| {
            w.profile
                .l2_finalized_hops
                .get(&init_t_id)
                .and_then(|m| m.get(&slot1_hex))
                .cloned()
        })
        .unwrap();
    assert_eq!(
        rev2_finalized_before
            .as_ref()
            .map(|e| e.entry_hash.as_str()),
        Some(hex::encode(eh2).as_str())
    );

    F5Fixture {
        alice_dir,
        bob_dir,
        alice_app,
        bob_app,
        bob_id,
        alice_change_lid,
        rev1_keys,
        rev2_s0_key,
        rev2_manifest,
        anchor_id,
        retain_q,
        init_t_id,
        slot1,
        slot1_hex,
        built_entry,
        eh2,
        rev2_finalized_before,
    }
}

/// `#5a`: `verify_and_insert_qcs` skips stale conflicting Rev-1 QCs when the slot already holds
/// active Rev-2 `l2_finalized_hops`, keeping both Pool-2 finality and Pool-1 QCs clean.
#[test]
fn wave3_f5a_verify_and_insert_qcs_skips_stale_rev1_qc_when_rev2_finalized() {
    let pw = "pw-f5a";
    let stds = standards_map();
    let mut fx = setup_f5_rev2_finalized_bob(pw, &stds);
    let _keep_dirs = (&fx.alice_dir, &fx.bob_dir);

    send_unrelated_bundle_with_rev1_qc(
        &mut fx.bob_app,
        &ACTORS.alice.identity,
        &fx.bob_id,
        pw,
        &stds,
        &fx.init_t_id,
        &fx.anchor_id,
        &fx.rev1_keys,
        fx.retain_q,
        fx.slot1,
    );
    let qcs_after = fx
        .bob_app
        .with_wallet(|w| {
            w.profile
                .l2_quorum_certificates
                .get(&fx.init_t_id)
                .cloned()
                .unwrap_or_default()
        })
        .unwrap();
    assert!(
        qcs_after.is_empty(),
        "#5a: Stale Rev-1 QC must be skipped when slot is already Rev-2 finalized, got: {qcs_after:?}"
    );
    let finalized_after = fx
        .bob_app
        .with_wallet(|w| {
            w.profile
                .l2_finalized_hops
                .get(&fx.init_t_id)
                .and_then(|m| m.get(&fx.slot1_hex))
                .cloned()
        })
        .unwrap();
    assert_eq!(finalized_after, fx.rev2_finalized_before);
}

/// `#5b`: An anchored sibling bundle embedding a conflicting Rev-1 QC in `bundle.quorum_certificates`
/// exercises `stage_validated_l2_sidecars` + `commit_staged_l2_sidecars` without purging Rev-2
/// `l2_finalized_hops` or persisting the stale `[0xAA; 32]` Rev-1 QC.
#[test]
fn wave3_f5b_stage_validated_l2_sidecars_ignores_stale_rev1_qc_in_sibling_bundle() {
    let pw = "pw-f5b";
    let stds = standards_map();
    let mut fx = setup_f5_rev2_finalized_bob(pw, &stds);
    let _keep_dirs = (&fx.alice_dir, &fx.bob_dir);
    let _ = &fx.rev2_manifest;

    let rev2_qc = build_qc(vec![
        sign_receipt(
            &fx.rev2_s0_key,
            LockReceiptKind::FirstWrite,
            &fx.anchor_id,
            fx.retain_q,
            2,
            fx.slot1,
            fx.built_entry.child_lock,
            fx.eh2,
            [0x11u8; 32],
        ),
        sign_receipt(
            &fx.rev1_keys[1],
            LockReceiptKind::FirstWrite,
            &fx.anchor_id,
            fx.retain_q,
            2,
            fx.slot1,
            fx.built_entry.child_lock,
            fx.eh2,
            [0x12u8; 32],
        ),
    ]);
    fx.bob_app
        .record_l2_quorum_certificates(&fx.init_t_id, vec![rev2_qc], Some(pw))
        .unwrap();

    let rev1_conflict_qc =
        build_conflicting_rev1_qc(&fx.rev1_keys, &fx.anchor_id, fx.retain_q, fx.slot1);
    fx.alice_app
        .record_l2_quorum_certificates(&fx.init_t_id, vec![rev1_conflict_qc], Some(pw))
        .unwrap();
    fx.alice_app
        .get_wallet_mut()
        .unwrap()
        .profile
        .l2_send_intents
        .clear();
    fx.alice_app
        .flush_wallet_and_seal_for_test(Some(pw))
        .unwrap();
    let res2 = fx
        .alice_app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: fx.bob_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: fx.alice_change_lid.clone(),
                    amount_to_send: "60.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: None,
                wot_sync_json: None,
                contact_card_json: None,
            },
            &stds,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    fx.bob_app
        .receive_bundle(&res2.bundle_bytes, &stds, None, Some(pw), true)
        .unwrap();

    let finalized_after = fx
        .bob_app
        .with_wallet(|w| {
            w.profile
                .l2_finalized_hops
                .get(&fx.init_t_id)
                .and_then(|m| m.get(&fx.slot1_hex))
                .cloned()
        })
        .unwrap();
    assert_eq!(
        finalized_after, fx.rev2_finalized_before,
        "#5b: Stale Rev-1 conflicting QC in sibling bundle must NEVER purge Rev-2 l2_finalized_hops"
    );
    let qcs_after = fx
        .bob_app
        .with_wallet(|w| {
            w.profile
                .l2_quorum_certificates
                .get(&fx.init_t_id)
                .cloned()
                .unwrap_or_default()
        })
        .unwrap();
    assert!(
        !qcs_after.iter().any(|q| q.child_lock == [0xAAu8; 32]),
        "#5b: Conflicting Rev-1 QC ([0xAA; 32]) must NOT be persisted alongside Rev-2 QC"
    );
}

/// `#6`: Foreign split transaction whose `change_ephemeral_pub_hash` collides with Bob's own
/// deterministic change key MUST be rejected on receive with `ValidationError::SecurityViolation`;
/// non-colliding positive control succeeds and computes Bob's exact recipient balance (`99.00`).
#[test]
fn wave3_f6_foreign_colliding_change_anchor_rejected_positive_control_exact() {
    let dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;
    let pw = "pw-f6";
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let stds = standards_map();

    let (mut bob_app, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", pw);
    let bob_identity = bob_app
        .with_wallet_and_identity(|_, id| id.clone())
        .unwrap();

    let v_ok = make_plain_guaranteed_live_voucher(&ACTORS.alice, "200.00");
    let k_ok = derive_holder_key(&v_ok, &alice.signing_key);
    let (v_ok_split, _) = v_ok
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            k_ok,
            &bob_identity.user_id,
            "99.00",
            Some(true),
        )
        .unwrap();
    assert_eq!(
        v_ok_split.spendable_balance(None, Some(&bob_identity)),
        Decimal::from_str("99.00").unwrap()
    );

    let (ok_bundle, _) = setup_in_memory_wallet(alice)
        .create_and_encrypt_transaction_bundle(
            alice,
            vec![v_ok_split],
            &bob_identity.user_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    bob_app
        .receive_bundle(&ok_bundle, &stds, None, Some(pw), true)
        .unwrap();

    let v_atk = make_plain_guaranteed_live_voucher(&ACTORS.alice, "100.00");
    let k_atk = derive_holder_key(&v_atk, &alice.signing_key);
    let k_atk_sign = derive_holder_key(&v_atk, &alice.signing_key);
    let (mut v_atk_split, _) = v_atk
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            k_atk,
            &bob_identity.user_id,
            "99.00",
            Some(true),
        )
        .unwrap();
    {
        let last_tx = v_atk_split.transactions.last_mut().unwrap();
        let bob_chg = derive_deterministic_change_key(
            &bob_identity.signing_key,
            &last_tx.prev_hash,
            last_tx.sender_ephemeral_pub.as_deref().unwrap(),
        )
        .unwrap();
        last_tx.change_ephemeral_pub_hash = Some(get_hash(bob_chg.verifying_key().to_bytes()));
        last_tx.change_commitment_hash = Some(get_hash(bob_chg.commitment_bytes().unwrap()));
    }
    resign_non_init_tx(&mut v_atk_split, 1, &alice.signing_key, &k_atk_sign);
    let (atk_bundle, _) = setup_in_memory_wallet(alice)
        .create_and_encrypt_transaction_bundle(
            alice,
            vec![v_atk_split],
            &bob_identity.user_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    let res = bob_app.receive_bundle(&atk_bundle, &stds, None, Some(pw), true);
    assert!(
        matches!(
            res,
            Err(Error::Validation(ValidationError::SecurityViolation(_)))
        ),
        "#6: Foreign split colliding with recipient deterministic change key must fail with SecurityViolation, got: {res:?}"
    );
}

/// `#7`: Restored own L2 split-change voucher starts in `PendingReconciliation`, exposes
/// `unfinalized_own_split_change_hop_index`, rejects `< N` coverage on `ConfirmedEntry` as
/// `Inconclusive`, finalizes on full `N/N` active-rev `ConfirmedEntry`, and then unlocks via empty outgoing slot `k+1`.
fn sign_full_chain_receipts_for_intent(
    intent: &human_money_core::models::l2_intent::L2SendIntent,
    keys: &[SigningKey; 3],
    anchor_id: &[u8; 32],
    retain_q: u16,
    nonce: [u8; 32],
) -> Vec<LockReceipt> {
    let mut receipts = Vec::new();
    for entry in &intent.entries {
        let eh = entry.entry_hash().unwrap();
        for sk in keys {
            receipts.push(sign_receipt(
                sk,
                LockReceiptKind::FirstWrite,
                anchor_id,
                retain_q,
                1,
                entry.slot,
                entry.child_lock,
                eh,
                nonce,
            ));
        }
    }
    receipts
}

/// `#7`: Restored own split-change stays `PendingReconciliation` until signed `confirm_voucher_chain_l2`
/// populates Pool-2 finality (unsigned static-GET `reconcile_voucher_hop_entry` must not clear it).
#[test]
fn wave3_f7_restored_own_split_change_requires_full_nn_entry_before_unlock() {
    let (dir_a, dir_b) = (TempDir::new().unwrap(), TempDir::new().unwrap());
    let pw = "pw-f7";
    let stds = standards_map();
    let (mut alice_app, _) = setup_service_with_profile(dir_a.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_committee_on_app(&mut alice_app, pw, b"wave3-f7-committee", 90);
    let (_, v0_lid) = mint_anchored_active_voucher_on_app(&mut alice_app, pw, anchor_id, "100.00");
    let req = MultiTransferRequest {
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
    };
    alice_app
        .create_transfer_bundle_with_l2_intents(req, &stds, None, Some(pw), 0)
        .unwrap();
    let intent = alice_app.unresolved_l2_send_intents().unwrap().remove(0);
    let split_lid = alice_app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .keys()
                .find(|k| *k != &v0_lid)
                .cloned()
                .unwrap()
        })
        .unwrap();
    let backup = alice_app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();

    let (mut restored, _) = setup_service_with_profile(dir_b.path(), &ACTORS.bob, "Dummy", pw);
    restored
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword(pw),
            "pw-restored",
            "dev-r2".into(),
        )
        .unwrap();
    assert_eq!(
        restored
            .with_wallet(|w| w.voucher_store.vouchers[&split_lid].status.clone())
            .unwrap(),
        VoucherStatus::PendingReconciliation {
            has_l2_anchor: true,
            restore_status: PendingRestoreStatus::Active,
        }
    );
    assert_eq!(
        restored
            .with_wallet_and_identity(
                |w, id| w.unfinalized_own_split_change_hop_index(id, &split_lid)
            )
            .unwrap(),
        Some(1)
    );

    let hop_entry = intent.entries.last().unwrap();
    let partial = restored
        .reconcile_voucher_hop_entry(
            &split_lid,
            1,
            ObservedSlotState::ConfirmedEntry {
                entry: hop_entry,
                responded_matching: 2,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some("pw-restored"),
        )
        .unwrap();
    assert!(matches!(
        partial,
        VoucherReconciliationResult::Inconclusive { .. }
    ));

    let full = restored
        .reconcile_voucher_hop_entry(
            &split_lid,
            1,
            ObservedSlotState::ConfirmedEntry {
                entry: hop_entry,
                responded_matching: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some("pw-restored"),
        )
        .unwrap();
    assert_eq!(full, VoucherReconciliationResult::UnspentSafe);
    assert_eq!(
        restored
            .with_wallet_and_identity(
                |w, id| w.unfinalized_own_split_change_hop_index(id, &split_lid)
            )
            .unwrap(),
        Some(1)
    );
    let unsigned_unlock = restored
        .reconcile_voucher_state(
            &split_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some("pw-restored"),
        )
        .unwrap();
    assert!(matches!(
        unsigned_unlock,
        VoucherReconciliationResult::Inconclusive { .. }
    ));

    let confirm_nonce = [0x66u8; 32];
    let chain_receipts = sign_full_chain_receipts_for_intent(
        &intent,
        &keys,
        &anchor_id,
        manifest.retain_until_quarter,
        confirm_nonce,
    );
    let trusted_keys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let confirm_out = restored
        .confirm_voucher_chain_l2(
            &split_lid,
            &manifest,
            &confirm_nonce,
            &chain_receipts,
            &[],
            &trusted_keys,
            &trusted_keys,
            &[],
            &[],
            Some("pw-restored"),
        )
        .unwrap();
    assert!(matches!(
        confirm_out,
        human_money_core::L2ProcessingOutcome::Confirmed { .. }
    ));
    assert_eq!(
        restored
            .with_wallet_and_identity(
                |w, id| w.unfinalized_own_split_change_hop_index(id, &split_lid)
            )
            .unwrap(),
        None
    );
    let outgoing_unlock = restored
        .reconcile_voucher_state(
            &split_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some("pw-restored"),
        )
        .unwrap();
    assert_eq!(outgoing_unlock, VoucherReconciliationResult::UnspentSafe);
    assert_eq!(
        restored
            .with_wallet(|w| w.voucher_store.vouchers[&split_lid].status.clone())
            .unwrap(),
        VoucherStatus::Active
    );
}

/// `#7` (intent N/N path): `AppService::record_intent_server_receipts` records Pool-2
/// `l2_finalized_hops` ONLY when full `N-of-N` matching receipts confirm `target_entry`,
/// leaving `l2_finalized_hops` empty on partial `Q/N < N/N` quorum.
#[test]
fn wave3_f7_intent_nn_receipts_record_l2_finalized_hops() {
    let dir = TempDir::new().unwrap();
    let bob = &ACTORS.bob.identity;
    let pw = "pw-f7-intent";
    let stds = standards_map();

    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_committee_on_app(&mut app, pw, b"wave3-f7-intent-nn", 91);
    let retain_q = manifest.retain_until_quarter;
    let (_, v0_lid) = mint_anchored_active_voucher_on_app(&mut app, pw, anchor_id, "100.00");

    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest {
            recipient_id: bob.user_id.clone(),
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
        &stds,
        None,
        Some(pw),
        0,
    )
    .unwrap();
    let intent = app.unresolved_l2_send_intents().unwrap().remove(0);
    let init_t_id = bs58::encode(intent.entries[0].child_lock).into_string();
    let target_entry = intent.entries.last().unwrap();
    let target_eh = target_entry.entry_hash().unwrap();
    let slot_hex = hex::encode(target_entry.slot);
    let nonce = [0x42u8; 32];

    let mut all_receipts: Vec<LockReceipt> = Vec::new();
    for entry in &intent.entries {
        let eh = entry.entry_hash().unwrap();
        for sk in &keys {
            all_receipts.push(sign_receipt(
                sk,
                LockReceiptKind::FirstWrite,
                &anchor_id,
                retain_q,
                1,
                entry.slot,
                entry.child_lock,
                eh,
                nonce,
            ));
        }
    }

    // Step 1 (#9): Without explicit CheckoutTrustPolicy (`None`), even full N/N receipts confirm
    // the intent without bypassing full-chain checkout to write Pool-2 `l2_finalized_hops`.
    let (term_no_policy, equiv_no_policy) = app
        .record_intent_server_receipts(
            &intent.local_instance_id,
            &nonce,
            &all_receipts,
            &[],
            current_unix_timestamp_ms(),
            Some(pw),
        )
        .unwrap();
    assert!(equiv_no_policy.is_empty());
    assert!(matches!(
        term_no_policy,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    let no_policy_finalized = app
        .with_wallet(|w| w.profile.l2_finalized_hops.get(&init_t_id).cloned())
        .unwrap();
    assert!(
        no_policy_finalized.is_none(),
        "#9: record_intent_server_receipts(trust_policy=None) must NOT write l2_finalized_hops"
    );

    // Step 2 (#9): With explicit IntentCheckoutTrustPolicy passing full-chain Confirmed evaluation,
    // Pool-2 `l2_finalized_hops` IS populated for the unfinalized chain hops.
    let trusted_keys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let tp = human_money_core::models::l2_intent::IntentCheckoutTrustPolicy {
        base_trusted_keys: trusted_keys.clone(),
        independently_pinned_creator_keys: trusted_keys,
        trusted_guarantor_ids: Vec::new(),
    };
    let (term_full, equiv_full) = app
        .record_intent_server_receipts_with_trust_policy(
            &intent.local_instance_id,
            &nonce,
            &all_receipts,
            &[],
            Some(tp),
            current_unix_timestamp_ms(),
            Some(pw),
        )
        .unwrap();
    assert!(equiv_full.is_empty());
    assert!(matches!(
        term_full,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    let finalized = app
        .with_wallet(|w| {
            w.profile
                .l2_finalized_hops
                .get(&init_t_id)
                .and_then(|m| m.get(&slot_hex))
                .cloned()
        })
        .unwrap()
        .expect(
            "#9: confirmed full-chain evaluation under trust policy must persist l2_finalized_hops",
        );
    assert_eq!(finalized.child_lock, hex::encode(target_entry.child_lock));
    assert_eq!(finalized.entry_hash, hex::encode(target_eh));
}

/// `#9`: Under a moderate forward clock jump (`+2 years`, `< 5Y`), `run_storage_cleanup`,
/// `expire_intent_if_overdue`, and `cleanup_terminal_intents` clamp cleanup time to
/// `min(now, last_seal_timestamp)`, preserve valid intents and post-base archived items, and
/// still preserve `seal.enc`'s timestamp when an actually overdue archive item is purged.
#[test]
fn wave3_f9_moderate_forward_clock_jump_clamps_cleanup_and_seal_timestamp() {
    let dir = TempDir::new().unwrap();
    let _guard = MockTimeGuard;
    // Fixed deterministic base clock (note: `make_committee_3` sets issued_at_ms ~1.76e12;
    // use 2026-06-01 so 2027-Q4 ends 2027-12-31 -> retention deadline 2028-01-30 < jump_dt 2028-05-31).
    let base_dt = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    set_mock_time(Some(base_dt.to_rfc3339()));
    let base_ms = current_unix_timestamp_ms();

    let pw = "pw-f9";
    let (mut app, profile_info) =
        setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let stds = standards_map();

    // Retention quarter 2029-Q3 covers 2Y voucher (valid_until 2028-06-01, deletable_at 2029-06-30 ->
    // deadline ~2029-10-30), AFTER base_dt (2026-06-01) and BEFORE +4Y jump (2030-05-31).
    let short_q = encode_quarter(2029, 3).unwrap();
    let (_, _, _, anchor_id, _) = setup_anchored_committee_on_app_with_quarter(
        &mut app,
        pw,
        b"wave3-f9-committee",
        95,
        short_q,
    );
    let (_, anchored_lid) = mint_anchored_active_voucher_on_app(&mut app, pw, anchor_id, "25.00");

    // Seed two Archived vouchers and one Terminal intent BEFORE final transfer commit so
    // `WalletSeal` at `base_dt` covers them cleanly:
    // 1. `v_arch_overdue` (`valid_until = 2024-01-15`, grace +1Y = 2025-01 -> pruned even at base_dt, forcing SealTimestampPolicy::AlwaysPreserve commit!)
    // 2. `v_arch_future` (`valid_until = 2026-06-15`, EOM 2026-06-30 +1Y = 2027-06-30 -> MUST survive at seal_ts=2026-06-01, would be pruned at 2028-05-31 without clamping!)
    let mut v_arch_overdue = make_plain_guaranteed_live_voucher(&ACTORS.alice, "5.00");
    v_arch_overdue.valid_until = "2024-01-15T00:00:00Z".into();
    let mut v_arch_future = make_plain_guaranteed_live_voucher(&ACTORS.alice, "6.00");
    v_arch_future.valid_until = "2026-06-15T00:00:00Z".into();

    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest {
            recipient_id: ACTORS.bob.identity.user_id.clone(),
            sources: vec![SourceTransfer {
                local_instance_id: anchored_lid,
                amount_to_send: "25.00".into(),
            }],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: None,
            wot_sync_json: None,
            contact_card_json: None,
        },
        &stds,
        None,
        Some(pw),
        0,
    )
    .unwrap();
    let pending_intent = app.unresolved_l2_send_intents().unwrap().remove(0);
    let real_intent_id = pending_intent.local_instance_id.clone();

    let mut term_intent = pending_intent.clone();
    term_intent.local_instance_id = "f9-terminal-intent".into();
    term_intent.root_valid_until_ms = (base_dt + Duration::days(365)).timestamp_millis() as u64;
    term_intent.terminal_resolution = Some(IntentTerminalResolution::Expired {
        resolved_at_ms: base_ms,
    });

    {
        let w = app.get_wallet_mut().unwrap();
        w.voucher_store.vouchers.insert(
            "arch-overdue".into(),
            human_money_core::wallet::instance::VoucherInstance {
                voucher: v_arch_overdue,
                local_instance_id: "arch-overdue".into(),
                status: VoucherStatus::Archived,
            },
        );
        w.voucher_store.vouchers.insert(
            "arch-future".into(),
            human_money_core::wallet::instance::VoucherInstance {
                voucher: v_arch_future,
                local_instance_id: "arch-future".into(),
                status: VoucherStatus::Archived,
            },
        );
        w.profile
            .l2_send_intents
            .insert(term_intent.local_instance_id.clone(), term_intent);
    }
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let auth = AuthMethod::Password(pw);
    let storage = FileStorage::new(dir.path().join(&profile_info.folder_name));
    let seal_before = storage.load_seal(&auth).unwrap().unwrap();
    let seal_ts_before = chrono::DateTime::parse_from_rfc3339(&seal_before.seal.payload.timestamp)
        .unwrap()
        .with_timezone(&Utc);
    assert_eq!(seal_ts_before, base_dt);

    // Jump clock forward by +4 years (2030-05-31: < 5Y drift threshold, AFTER 2029-Q3 retention
    // deadline (~2029-10-30), AFTER `arch-future` grace (2027-06-30), AFTER `term_intent` resolved_at + 1s).
    let jump_dt = base_dt + Duration::days(1460);
    set_mock_time(Some(jump_dt.to_rfc3339()));
    let jump_ms = current_unix_timestamp_ms();
    assert!(
        jump_ms > pending_intent.retention_deadline_ms().unwrap(),
        "test setup must put jump_ms past 2029-Q3 retention deadline"
    );

    let expired = app
        .expire_intent_if_overdue(&real_intent_id, jump_ms, Some(pw))
        .unwrap();
    assert_eq!(
        expired, None,
        "#9: Moderate +2Y forward clock jump must NOT prematurely expire pending intent beyond 2027-Q4 under seal_ts=2026-06-01"
    );

    let cleanup_report = app.run_storage_cleanup(Some(pw)).unwrap();
    assert_eq!(
        cleanup_report.archived_items_removed, 1,
        "#9: Clamped run_storage_cleanup must remove ONLY the pre-seal overdue archive (`arch-overdue`), preserving `arch-future`"
    );
    app.with_wallet(|w| {
        assert!(w.voucher_store.vouchers.contains_key("arch-future"));
        assert!(!w.voucher_store.vouchers.contains_key("arch-overdue"));
    })
    .unwrap();

    let cleaned = app
        .cleanup_terminal_intents(1_000, jump_ms, Some(pw))
        .unwrap();
    assert_eq!(
        cleaned, 0,
        "#9: Clamped cleanup_terminal_intents must preserve terminal intent whose 2027-Q4 deadline exceeds seal_ts"
    );

    // Because `run_storage_cleanup` genuinely committed (`archived_items_removed == 1`),
    // this directly verifies `SealTimestampPolicy::AlwaysPreserve` prevented writing `jump_dt` (`+2Y`)!
    let disk_seal = storage.load_seal(&auth).unwrap().unwrap();
    let disk_ts = chrono::DateTime::parse_from_rfc3339(&disk_seal.seal.payload.timestamp)
        .unwrap()
        .with_timezone(&Utc);
    assert_eq!(
        disk_ts, seal_ts_before,
        "#9: Committed cleanup under forward clock jump must NEVER advance seal.enc timestamp into future (+2Y)"
    );
}

/// `#10`: A proven live gossip conflict pair stored in `witness_proof_store` / `gossip_cache.proven_live_pairs`
/// MUST flag & quarantine downstream transfers of that spent fork received via an innocent intermediary
/// (even when neither the minter nor the forwarding intermediary is the offender!).
#[test]
fn wave3_f10_proven_live_gossip_pair_quarantines_intermediary_transfer() {
    let dir = TempDir::new().unwrap();
    let alice = &ACTORS.alice.identity;
    let charlie = &ACTORS.charlie.identity;
    let david = &ACTORS.david.identity;
    let reporter = &ACTORS.reporter.identity;
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let stds = standards_map();
    let pw = "pw-f10";

    let (mut bob_app, _) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    // Innocent creator Charlie mints `v0` -> sends cleanly to Alice so `creator_id == charlie`
    // (NOT Alice), ensuring `verify_bundle_ingress_gates` passes and Layer-2b upstream check runs.
    let v_mint = make_plain_guaranteed_live_voucher(&ACTORS.charlie, "100.00");
    let (v0, _) = v_mint
        .create_transaction(
            std_def,
            &charlie.user_id,
            &charlie.signing_key,
            derive_holder_key(&v_mint, &charlie.signing_key),
            &alice.user_id,
            "100.00",
            None,
        )
        .unwrap();
    let alice_wallet = setup_in_memory_wallet(alice);
    let k_alice = alice_wallet.rederive_secret_seed(&v0, alice).unwrap();
    let k_alice_b = alice_wallet.rederive_secret_seed(&v0, alice).unwrap();

    let (v_to_reporter, _) = v0
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            k_alice,
            &reporter.user_id,
            "100.00",
            None,
        )
        .unwrap();
    let (v_to_david, _) = v0
        .create_transaction(
            std_def,
            &alice.user_id,
            &alice.signing_key,
            k_alice_b,
            &david.user_id,
            "100.00",
            None,
        )
        .unwrap();

    let mut david_wallet = setup_in_memory_wallet(david);
    let k_david = david_wallet
        .rederive_secret_seed(&v_to_david, david)
        .unwrap();
    let (v_david_to_bob, _) = v_to_david
        .create_transaction(
            std_def,
            &david.user_id,
            &david.signing_key,
            k_david,
            &bob_id,
            "100.00",
            None,
        )
        .unwrap();

    let tx_e = v_to_reporter.transactions.last().unwrap().clone();
    let tx_d = v_to_david.transactions.last().unwrap().clone();
    let fp_e = create_fingerprint_for_transaction(&tx_e, &v_to_reporter).unwrap();
    let fp_d = create_fingerprint_for_transaction(&tx_d, &v_to_david).unwrap();

    // Deliver the proven conflicting fingerprint pair to Bob exclusively via offline gossip forwarding.
    let v_unrel_gossip = make_plain_guaranteed_live_voucher(&ACTORS.reporter, "5.00");
    let k_gossip = derive_holder_key(&v_unrel_gossip, &reporter.signing_key);
    let (v_gossip_sent, _) = v_unrel_gossip
        .create_transaction(
            std_def,
            &reporter.user_id,
            &reporter.signing_key,
            k_gossip,
            &bob_id,
            "5.00",
            None,
        )
        .unwrap();
    let (gossip_bundle, _) = setup_in_memory_wallet(reporter)
        .create_and_encrypt_transaction_bundle(
            reporter,
            vec![v_gossip_sent],
            &bob_id,
            None,
            vec![fp_e, fp_d],
            vec![],
            None,
        )
        .unwrap();
    bob_app
        .receive_bundle(&gossip_bundle, &stds, None, Some(pw), true)
        .unwrap();
    bob_app
        .with_wallet(|w| {
            assert!(w.proof_store.proofs.is_empty());
            assert_eq!(w.gossip_cache.proven_live_pairs.len(), 1);
            assert_eq!(w.witness_proof_store.entries.len(), 1);
        })
        .unwrap();

    // Also clear `witness_proof_store` (simulating its 1-per-offender slot occupied by an earlier
    // voucher of Alice) so ONLY `gossip_cache.proven_live_pairs` holds this fork's evidence.
    bob_app
        .get_wallet_mut()
        .unwrap()
        .witness_proof_store
        .entries
        .clear();

    let (david_bundle, _) = david_wallet
        .create_and_encrypt_transaction_bundle(
            david,
            vec![v_david_to_bob],
            &bob_id,
            None,
            vec![],
            vec![],
            None,
        )
        .unwrap();
    let recv = bob_app.receive_bundle(&david_bundle, &stds, None, Some(pw), true);
    assert!(
        matches!(recv, Err(Error::VoucherInQuarantine)),
        "#10: Proven live gossip pair in `gossip_cache.proven_live_pairs` must block intermediary David's transfer with VoucherInQuarantine, got: {recv:?}"
    );
    let entered_wallet = bob_app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .any(|inst| inst.voucher.voucher_id == v0.voucher_id)
        })
        .unwrap();
    assert!(
        !entered_wallet,
        "#10: Double-spent intermediary voucher must never enter Bob's wallet store"
    );
}

/// `#11`: At chain depth `>= CONSOLIDATION_ZONE_THRESHOLD`, creator attempting to recirculate
/// the voucher fails with `ValidationError::IssuerRecirculationForbidden`.
#[test]
fn wave3_f11_issuer_recirculation_at_consolidation_depth_is_forbidden() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;

    let mut v = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "200.00".into(),
                ..Default::default()
            },
            validity_duration: Some("P2Y".into()),
            ..Default::default()
        },
        std_def,
        std_hash,
        &alice.signing_key,
    )
    .unwrap();
    let alice_wallet = setup_in_memory_wallet(alice);
    // Creator splits 0.01 to Bob 127 times, always keeping the split-change output as Alice.
    for step in 0..(CONSOLIDATION_ZONE_THRESHOLD - 1) {
        let k = if step == 0 {
            derive_holder_key(&v, &alice.signing_key)
        } else {
            alice_wallet.rederive_secret_seed(&v, alice).unwrap()
        };
        let (next, _) = v
            .create_transaction(
                std_def,
                &alice.user_id,
                &alice.signing_key,
                k,
                &bob.user_id,
                "0.01",
                None,
            )
            .unwrap_or_else(|e| panic!("step {step} failed: {e:?}"));
        v = next;
    }
    assert_eq!(v.transactions.len(), CONSOLIDATION_ZONE_THRESHOLD);

    let k_creator = alice_wallet.rederive_secret_seed(&v, alice).unwrap();
    let res = v.create_transaction(
        std_def,
        &alice.user_id,
        &alice.signing_key,
        k_creator,
        &ACTORS.charlie.identity.user_id,
        "10.00",
        None,
    );
    assert!(
        matches!(
            res,
            Err(VoucherCoreError::Validation(
                ValidationError::IssuerRecirculationForbidden {
                    threshold: CONSOLIDATION_ZONE_THRESHOLD,
                    ..
                }
            ))
        ),
        "#11: Creator recirculation at depth >= {} must fail with IssuerRecirculationForbidden, got: {res:?}",
        CONSOLIDATION_ZONE_THRESHOLD
    );
}

/// `#12`: `AppService::record_intent_server_receipts` accepts a valid `PoW = 0` competing `LockEntry`
/// conflict receipt without requiring nonzero work and quarantines/resolves the conflicting intent.
#[test]
fn wave3_f12_record_intent_server_receipts_accepts_pow0_competing_entry() {
    let dir = TempDir::new().unwrap();
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let pw = "pw-f12";
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let stds = standards_map();

    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let alice_id = app.with_wallet_and_identity(|_, id| id.clone()).unwrap();
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_committee_on_app(&mut app, pw, b"wave3-f12-committee", 100);
    let retain_q = manifest.retain_until_quarter;
    let (v0, v0_lid) = mint_anchored_active_voucher_on_app(&mut app, pw, anchor_id, "50.00");

    let k_comp = derive_holder_key(&v0, &alice_id.signing_key);
    let k_comp_proof = derive_holder_key(&v0, &alice_id.signing_key);
    let (v_comp, _) = v0
        .create_transaction(
            std_def,
            &alice_id.user_id,
            &alice_id.signing_key,
            k_comp,
            &charlie.user_id,
            "50.00",
            None,
        )
        .unwrap();
    let causal_comp = create_output_proof(&v_comp, k_comp_proof).unwrap();
    let causal_map = BTreeMap::from([(v_comp.transactions[1].t_id.clone(), causal_comp)]);
    let comp_entry = build_hop_lock_entry(&v_comp, 1, &causal_map, None, 0).unwrap();
    assert_eq!(comp_entry.pow_nonce, 0);

    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest {
            recipient_id: bob.user_id.clone(),
            sources: vec![SourceTransfer {
                local_instance_id: v0_lid,
                amount_to_send: "50.00".into(),
            }],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: None,
            wot_sync_json: None,
            contact_card_json: None,
        },
        &stds,
        None,
        Some(pw),
        0,
    )
    .unwrap();
    let intent = app.unresolved_l2_send_intents().unwrap().remove(0);
    let expected_nonce = [0x33u8; 32];
    let comp_eh = comp_entry.entry_hash().unwrap();
    let conflict_receipt = sign_receipt(
        &keys[0],
        LockReceiptKind::ConflictSeen,
        &anchor_id,
        retain_q,
        1,
        comp_entry.slot,
        comp_entry.child_lock,
        comp_eh,
        expected_nonce,
    );

    let (term, equiv) = app
        .record_intent_server_receipts(
            &intent.local_instance_id,
            &expected_nonce,
            &[conflict_receipt],
            &[comp_entry],
            current_unix_timestamp_ms(),
            Some(pw),
        )
        .unwrap();
    assert!(equiv.is_empty());
    assert!(
        matches!(term, Some(IntentTerminalResolution::Conflicted { .. })),
        "#12: Competing entry with PoW = 0 must be accepted and resolve intent as Conflicted, got: {term:?}"
    );
}

/// `#13`: `AppService::login` verifies the loaded `WalletSeal` against `wallet.profile.user_id`,
/// rejecting a valid seal signed by a different identity (`AppError::SealIntegrityFailed`).
#[test]
fn wave3_f13_login_rejects_seal_signed_by_different_identity() {
    let dir = TempDir::new().unwrap();
    let bob = &ACTORS.bob.identity;
    let pw = "pw-f13";

    let (mut alice_app, profile_info) =
        setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    alice_app.logout();

    alice_app
        .login(&profile_info.folder_name, pw, false, "test-id".into())
        .unwrap();
    alice_app.logout();

    let auth = AuthMethod::Password(pw);
    let mut storage = FileStorage::new(dir.path().join(&profile_info.folder_name));
    let orig_record = storage.load_seal(&auth).unwrap().unwrap();
    let forged_bob_seal = WalletSeal::create_initial(
        &bob.user_id,
        bob,
        &orig_record.seal.payload.state_hash,
        "test-id",
    )
    .unwrap();
    let forged_record = LocalSealRecord {
        seal: forged_bob_seal,
        sync_status: SyncStatus::Synced,
        lock_reason: None,
        recent_seals: vec![],
        pinned_backup_hashes: vec![],
        pending_clock_advance: None,
    };
    storage.save_seal(&auth, &forged_record).unwrap();

    let res = alice_app.login(&profile_info.folder_name, pw, false, "test-id".into());
    assert!(
        matches!(res, Err(Error::App(AppError::SealIntegrityFailed { .. }))),
        "#13: Login must reject WalletSeal belonging to another user_id with SealIntegrityFailed, got: {res:?}"
    );
}
