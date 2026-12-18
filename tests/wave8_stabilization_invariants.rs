//! Wave-8 Stabilization Invariants (`human-money-core` v0.7.8).
//!
//! One focused test per invariant, independent spec expectations, exact error variants,
//! and explicit positive baselines proving the guarded paths execute.

use std::collections::{BTreeMap, HashMap};
use std::str::FromStr;

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::IntegrityReport;
use human_money_core::app_service::AppService;
use human_money_core::archive::file_archive::FileVoucherArchive;
use human_money_core::error::{Error, StorageError, ValidationError, VoucherCoreError};
use human_money_core::humoco_proto::rotation::compute_import_union_state_hash;
use human_money_core::humoco_proto::{
    AnchorAuthority, AnchorManifest, CommitteeSignature, GenesisTicket, ImportAck, LockEntry,
    LockReceipt, LockReceiptKind, MigrationCert, MigrationProposal, NominatedBy, ProposalInitiator,
    ServerEntry, derive_anchor_mig_seed, derive_bucket, derive_slot, encode_quarter,
};
use human_money_core::models::conflict::{ConflictRole, ProofStoreEntry};
use human_money_core::models::l2_intent::IntentTerminalResolution;
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::{SealLockReason, calculate_voucher_merkle_root};
use human_money_core::models::secure_container::{ContainerConfig, PrivacyMode, SecureContainer};
use human_money_core::models::signature::DetachedSignature;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::services::bundle_processor::open_and_verify_bundle;
use human_money_core::services::conflict_manager::{
    create_and_sign_resolution_endorsement, create_proof_of_double_spend,
    merge_proof_of_double_spend,
};
use human_money_core::services::crypto::get_hash;
use human_money_core::services::l2_gateway::{compute_l2_deadline_ms, verify_lock_entry_proof};
use human_money_core::services::utils::{now_utc, set_mock_time};
use human_money_core::services::voucher_validation::{
    exact_add_nonneg_decimal, exact_sub_nonneg_decimal, parse_and_validate_standard_amount,
};
use human_money_core::storage::{AccessMode, AuthMethod, FileStorage, SecondaryScope, StorageTier};
use human_money_core::test_utils::{
    ACTORS, MINUTO_STANDARD, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
    setup_in_memory_wallet, setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::coin_selection::prepare_transfer_with_context;
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::{L2TransferMode, MultiTransferRequest, SourceTransfer, Wallet};
use rust_decimal::Decimal;
use rust_decimal_macros::dec;
use tempfile::tempdir;

struct MockTimeGuard;
impl MockTimeGuard {
    fn set(iso: String) -> Self {
        set_mock_time(Some(iso));
        Self
    }
    fn advance(&self, iso: String) {
        set_mock_time(Some(iso));
    }
}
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

fn minuto_toml_and_map() -> (String, HashMap<String, String>) {
    let toml_str = include_str!("../voucher_standards/minuto_v1/standard.toml").to_string();
    let map = HashMap::from([(
        MINUTO_STANDARD.0.immutable.identity.uuid.clone(),
        toml_str.clone(),
    )]);
    (toml_str, map)
}

fn mk_server(seed: u8, role: NominatedBy) -> (SigningKey, ServerEntry) {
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

struct MinutoFixture {
    _dir: tempfile::TempDir,
    bob: AppService,
    g1: AppService,
    g1_id: String,
    bob_lid: String,
    valid_until_dt: chrono::DateTime<Utc>,
    minuto_toml: String,
    stds: HashMap<String, String>,
    pw: &'static str,
}

fn setup_minuto_held_by_bob(base: chrono::DateTime<Utc>, clock: &MockTimeGuard) -> MinutoFixture {
    let dir = tempdir().unwrap();
    let pw = "pw-w8-minuto";
    let (std_def, _) = &*MINUTO_STANDARD;
    let (minuto_toml, stds) = minuto_toml_and_map();

    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "Bob", pw);
    let (mut g1, _) =
        setup_service_with_profile(&dir.path().join("g1"), &ACTORS.guarantor1, "G1", pw);
    let (mut g2, _) =
        setup_service_with_profile(&dir.path().join("g2"), &ACTORS.guarantor2, "G2", pw);

    let alice_id = alice.with_wallet(|w| w.profile.user_id.clone()).unwrap();
    let bob_id = bob.with_wallet(|w| w.profile.user_id.clone()).unwrap();
    let g1_id = g1.with_wallet(|w| w.profile.user_id.clone()).unwrap();

    let v_draft = alice
        .create_new_voucher(
            &minuto_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    first_name: Some("Alice".into()),
                    gender: Some("2".into()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "60".into(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    description: None,
                },
                validity_duration: Some("P4Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let v_lid = alice
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();
    let valid_until_dt = chrono::DateTime::parse_from_rfc3339(&v_draft.valid_until)
        .unwrap()
        .with_timezone(&Utc);

    clock.advance((base + Duration::minutes(5)).to_rfc3339());
    for (signer, name, gender) in [(&mut g1, "G1", "1"), (&mut g2, "G2", "2")] {
        let sig_bytes = signer
            .create_detached_signature_response_bundle(
                &v_draft,
                "guarantor",
                None,
                Some(PublicProfile {
                    first_name: Some(name.into()),
                    gender: Some(gender.into()),
                    ..Default::default()
                }),
                ContainerConfig::TargetDid(alice_id.clone(), PrivacyMode::TrialDecryption),
                Some(pw),
            )
            .unwrap();
        alice
            .process_and_attach_signature(&sig_bytes, &stds, None, Some(pw))
            .unwrap();
    }

    clock.advance((base + Duration::hours(1)).to_rfc3339());
    let tx_res = alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id,
                vec![SourceTransfer {
                    local_instance_id: v_lid,
                    amount_to_send: "60".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();
    bob.receive_bundle(&tx_res.bundle_bytes, &stds, None, Some(pw), false)
        .unwrap();
    let bob_lid = bob
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();

    MinutoFixture {
        _dir: dir,
        bob,
        g1,
        g1_id,
        bob_lid,
        valid_until_dt,
        minuto_toml,
        stds,
        pw,
    }
}

#[test]
fn w8_01_decimal_exact_arithmetic_blocks_silent_rounding_and_preserves_scale() {
    let sum = exact_add_nonneg_decimal(dec!(10.00), dec!(5.00)).unwrap();
    assert_eq!(sum.to_string(), "15.00");
    let diff = exact_sub_nonneg_decimal(dec!(10.00), dec!(2.50)).unwrap();
    assert_eq!(diff.to_string(), "7.50");

    let large = Decimal::from_str("100000000000000000000").unwrap(); // 10^20
    let zero_9 = Decimal::from_str("0.000000000").unwrap();
    assert_eq!(exact_add_nonneg_decimal(large, zero_9), Some(large));

    // Mixed non-zero scales in both operand orders (kills scale-shift arithmetic mutants).
    assert_eq!(
        exact_add_nonneg_decimal(dec!(1.25), dec!(0.5)),
        Some(dec!(1.75))
    );
    assert_eq!(
        exact_add_nonneg_decimal(dec!(0.5), dec!(1.25)),
        Some(dec!(1.75))
    );
    assert_eq!(
        exact_sub_nonneg_decimal(dec!(1.25), dec!(0.5)),
        Some(dec!(0.75))
    );
    assert_eq!(
        exact_sub_nonneg_decimal(dec!(1.5), dec!(0.25)),
        Some(dec!(1.25))
    );

    // Signed negative zero (sign bit set via `set_sign_negative(true)`) rejected in either position.
    let mut neg_zero = dec!(0.00);
    neg_zero.set_sign_negative(true);
    assert_eq!(exact_add_nonneg_decimal(neg_zero, dec!(1.00)), None);
    assert_eq!(exact_add_nonneg_decimal(dec!(1.00), neg_zero), None);
    assert_eq!(exact_sub_nonneg_decimal(neg_zero, dec!(0.00)), None);
    assert_eq!(exact_sub_nonneg_decimal(dec!(1.00), neg_zero), None);

    // Decimal::MAX + 0.01 must return None instead of silently rounding back to Decimal::MAX.
    assert_eq!(exact_add_nonneg_decimal(Decimal::MAX, dec!(0.01)), None);
    assert_eq!(exact_sub_nonneg_decimal(Decimal::MAX, dec!(0.01)), None);

    // 29-digit amount that cannot fit at standard scale=2 must be rejected.
    let err = parse_and_validate_standard_amount(&Decimal::MAX.to_string(), 2).unwrap_err();
    assert!(matches!(err, VoucherCoreError::AmountConversion(_)));
    assert_eq!(exact_add_nonneg_decimal(dec!(-1.00), dec!(2.00)), None);
    assert_eq!(exact_sub_nonneg_decimal(dec!(1.00), dec!(2.00)), None);
}

#[test]
fn w8_04_guarantor_claim_72h_auto_grace_180d_ceiling_and_l2_deadline() {
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let clock = MockTimeGuard::set(base.to_rfc3339());
    let mut fx = setup_minuto_held_by_bob(base, &clock);

    // Bob creates a timely partial guarantor claim (20 of 60 -> G1) 1 hour BEFORE valid_until.
    clock.advance((fx.valid_until_dt - Duration::hours(1)).to_rfc3339());
    let (claim_res, _) = fx
        .bob
        .create_guarantor_claim_bundle(
            &fx.bob_lid,
            &fx.g1_id,
            "20",
            &fx.minuto_toml,
            None,
            None,
            L2TransferMode::Offline,
            None,
            Some(fx.pw),
        )
        .unwrap();

    // L2 deadline grants full 180d window to timely L2-anchored partial guarantor claim (transactions.len() == 4),
    // while clamping a late claim (`t_time > valid_until`) back to `valid_until`.
    let opened = fx
        .g1
        .with_wallet_and_identity(|_, id| {
            open_and_verify_bundle(id, &claim_res.bundle_bytes).unwrap()
        })
        .unwrap();
    let mut claimed_anchored = opened.vouchers[0].clone();
    assert_eq!(claimed_anchored.transactions.len(), 4);
    let retain_q = encode_quarter(2034, 1).unwrap();
    let (_, s0) = mk_server(61, NominatedBy::Creator);
    let cmig_04 = SigningKey::from_bytes(&[0x61; 32]);
    let manifest = AnchorManifest {
        revision: 1,
        threshold: 1,
        servers: vec![s0],
        authority: AnchorAuthority {
            creator_mig_pub: cmig_04.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    claimed_anchored.layer2_anchor = Some(manifest.rev1_anchor_id().unwrap());
    let expected_180d_ms = (fx.valid_until_dt + Duration::days(180)).timestamp_millis() as u64;
    assert_eq!(
        compute_l2_deadline_ms(&claimed_anchored, &fx.g1_id, Some(&manifest)).unwrap(),
        expected_180d_ms
    );
    let mut late_claim = claimed_anchored.clone();
    late_claim.transactions.last_mut().unwrap().t_time =
        (fx.valid_until_dt + Duration::hours(1)).to_rfc3339();
    assert_eq!(
        compute_l2_deadline_ms(&late_claim, &fx.g1_id, Some(&manifest)).unwrap(),
        fx.valid_until_dt.timestamp_millis() as u64
    );

    // +5 days past valid_until (between 72h and 180d): fails with DelayedGuarantorClaimPastExpiry.
    clock.advance((fx.valid_until_dt + Duration::days(5)).to_rfc3339());
    let err_5d = fx
        .g1
        .receive_bundle(&claim_res.bundle_bytes, &fx.stds, None, Some(fx.pw), false)
        .unwrap_err();
    assert!(
        matches!(
            err_5d,
            Error::Validation(ValidationError::DelayedGuarantorClaimPastExpiry { .. })
        ),
        "W8-#4: expected DelayedGuarantorClaimPastExpiry at +5d, got {err_5d:?}"
    );

    // +181 days past valid_until: hard VoucherExpired even when force_accept == true.
    clock.advance((fx.valid_until_dt + Duration::days(181)).to_rfc3339());
    let err_181d = fx
        .g1
        .receive_bundle(&claim_res.bundle_bytes, &fx.stds, None, Some(fx.pw), true)
        .unwrap_err();
    assert!(
        matches!(
            err_181d,
            Error::Validation(ValidationError::VoucherExpired { .. })
        ),
        "W8-#4: expected hard VoucherExpired past 180d, got {err_181d:?}"
    );

    // +24h past valid_until (inside 72h auto-grace): automatic acceptance succeeds.
    clock.advance((fx.valid_until_dt + Duration::hours(24)).to_rfc3339());
    fx.g1
        .receive_bundle(&claim_res.bundle_bytes, &fx.stds, None, Some(fx.pw), false)
        .expect("W8-#4: timely guarantor claim within 72h post-expiry grace must auto-succeed");
    let count = fx
        .g1
        .with_wallet(|w| w.voucher_store.vouchers.len())
        .unwrap();
    assert!(count >= 2);
}

#[test]
fn w8_04_guarantor_claim_at_day_5_succeeds_with_force_accept() {
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let clock = MockTimeGuard::set(base.to_rfc3339());
    let mut fx = setup_minuto_held_by_bob(base, &clock);

    clock.advance((fx.valid_until_dt - Duration::hours(1)).to_rfc3339());
    let (claim_res, _) = fx
        .bob
        .create_guarantor_claim_bundle(
            &fx.bob_lid,
            &fx.g1_id,
            "20",
            &fx.minuto_toml,
            None,
            None,
            L2TransferMode::Offline,
            None,
            Some(fx.pw),
        )
        .unwrap();

    let before_count = fx
        .g1
        .with_wallet(|w| w.voucher_store.vouchers.len())
        .unwrap();
    clock.advance((fx.valid_until_dt + Duration::days(5)).to_rfc3339());
    fx.g1
        .receive_bundle(&claim_res.bundle_bytes, &fx.stds, None, Some(fx.pw), true)
        .expect("W8-#4: timely guarantor claim at +5d must succeed with force_accept=true");
    let after_count = fx
        .g1
        .with_wallet(|w| w.voucher_store.vouchers.len())
        .unwrap();
    assert_eq!(after_count, before_count + 1);
}

#[test]
fn w8_08_coin_selection_prefers_pure_anchored_pool_and_homogeneous_round_up() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;
    let charlie = &ACTORS.charlie.identity;
    let (std_def, std_hash) = &*REGULAR_TEST_STANDARD;
    let std_uuid = std_def.immutable.identity.uuid.as_str();

    let mk_held = |issuer: &human_money_core::models::profile::UserIdentity,
                   amt: &str,
                   anchored: bool|
     -> Voucher {
        let mut v = Voucher::create(
            issuer,
            std_def,
            std_hash,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(issuer.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: amt.to_string(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    description: None,
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
        )
        .unwrap();
        let hk = human_money_core::test_utils::derive_holder_key(&v, &issuer.signing_key);
        let (mut v_to_alice, _) = v
            .create_transaction(
                std_def,
                &issuer.user_id,
                &issuer.signing_key,
                hk,
                &alice.user_id,
                amt,
                None,
            )
            .unwrap();
        v_to_alice.layer2_anchor = anchored.then_some([0xABu8; 32]);
        let _ = &mut v;
        v_to_alice
    };

    let mut w = setup_in_memory_wallet(alice);
    w.add_voucher_instance(
        "off-10".into(),
        mk_held(charlie, "10.00", false),
        VoucherStatus::Active,
    );
    w.add_voucher_instance(
        "l2-6".into(),
        mk_held(charlie, "6.00", true),
        VoucherStatus::Active,
    );
    w.add_voucher_instance(
        "l2-6b".into(),
        mk_held(charlie, "6.00", true),
        VoucherStatus::Active,
    );
    let wot = HashMap::from([
        ("off-10".into(), 3_500),
        ("l2-6".into(), 3_000),
        ("l2-6b".into(), 3_000),
    ]);

    let plan = prepare_transfer_with_context(
        &w,
        alice,
        dec!(10.00),
        Some(std_uuid),
        None,
        &bob.user_id,
        Some(&wot),
    )
    .unwrap();
    assert!(
        plan.selected
            .iter()
            .all(|s| s.local_instance_id.starts_with("l2-")),
        "W8-#8: anchored pool within TRUST_BAND_MARGIN must win over offline pool"
    );
    assert!(
        plan.round_up_options
            .iter()
            .any(|o| o.amount == dec!(12.00))
    );

    // Exception preserved: offline creator-return (+10,000 >> TRUST_BAND_MARGIN) still wins.
    let mut w2 = setup_in_memory_wallet(alice);
    w2.add_voucher_instance(
        "creator-off".into(),
        mk_held(bob, "10.00", false),
        VoucherStatus::Active,
    );
    w2.add_voucher_instance(
        "l2-10".into(),
        mk_held(charlie, "10.00", true),
        VoucherStatus::Active,
    );
    let plan2 = prepare_transfer_with_context(
        &w2,
        alice,
        dec!(10.00),
        Some(std_uuid),
        None,
        &bob.user_id,
        None,
    )
    .unwrap();
    assert_eq!(plan2.selected.len(), 1);
    assert_eq!(plan2.selected[0].local_instance_id, "creator-off");
}

#[test]
fn w8_13c_partial_guarantor_claim_archives_split_and_claim_inside_core() {
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let clock = MockTimeGuard::set(base.to_rfc3339());
    let mut fx = setup_minuto_held_by_bob(base, &clock);

    let archive_dir = tempdir().unwrap();
    let archive = FileVoucherArchive::new_secure(archive_dir.path().to_path_buf(), fx.pw);
    let (claim_res, _) = fx
        .bob
        .create_guarantor_claim_bundle(
            &fx.bob_lid,
            &fx.g1_id,
            "20",
            &fx.minuto_toml,
            None,
            None,
            L2TransferMode::Offline,
            Some(&archive),
            Some(fx.pw),
        )
        .unwrap();
    assert!(claim_res.forensic_archive_incomplete.is_empty());
    let archived_files: Vec<_> = std::fs::read_dir(archive_dir.path())
        .unwrap()
        .flatten()
        .collect();
    assert!(
        !archived_files.is_empty(),
        "W8-#13c: partial guarantor claim must archive voucher states inside Core"
    );
}

#[test]
fn w8_13c_offline_cosign_is_idempotent_and_rejects_already_attached_signer() {
    let dir = tempdir().unwrap();
    let pw = "pw-w8-13c-cosign";
    let (std_def, _) = &*MINUTO_STANDARD;
    let (minuto_toml, stds) = minuto_toml_and_map();

    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "Alice", pw);
    let (mut g1, _) =
        setup_service_with_profile(&dir.path().join("g1"), &ACTORS.guarantor1, "G1", pw);
    let alice_id = alice.with_wallet(|w| w.profile.user_id.clone()).unwrap();

    let v_draft = alice
        .create_new_voucher(
            &minuto_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    first_name: Some("Alice".into()),
                    gender: Some("2".into()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "60".into(),
                    abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                    description: None,
                },
                validity_duration: Some("P4Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let v_lid = alice
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();

    let g1_profile = Some(PublicProfile {
        first_name: Some("G1".into()),
        gender: Some("1".into()),
        ..Default::default()
    });
    let sig1 = g1
        .create_detached_signature_response_bundle(
            &v_draft,
            "guarantor",
            None,
            g1_profile.clone(),
            ContainerConfig::TargetDid(alice_id.clone(), PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .unwrap();
    let sig2 = g1
        .create_detached_signature_response_bundle(
            &v_draft,
            "guarantor",
            None,
            g1_profile,
            ContainerConfig::TargetDid(alice_id, PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .unwrap();
    let det1: DetachedSignature = serde_json::from_slice(
        &SecureContainer::from_json_bytes(&sig1)
            .unwrap()
            .open(Some(&ACTORS.alice.identity), None)
            .unwrap(),
    )
    .unwrap();
    let det2: DetachedSignature = serde_json::from_slice(
        &SecureContainer::from_json_bytes(&sig2)
            .unwrap()
            .open(Some(&ACTORS.alice.identity), None)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(det1.signature.signature_id, det2.signature.signature_id);

    alice
        .process_and_attach_signature(&sig1, &stds, None, Some(pw))
        .unwrap();
    let v_with_g1 = alice
        .with_wallet(|w| w.voucher_store.vouchers[&v_lid].voucher.clone())
        .unwrap();
    let dup_err = g1
        .create_detached_signature_response_bundle(
            &v_with_g1,
            "guarantor",
            None,
            None,
            ContainerConfig::Cleartext,
            Some(pw),
        )
        .unwrap_err();
    assert!(matches!(
        dup_err,
        Error::Validation(ValidationError::DuplicateIdentityDetected { .. })
    ));
}

#[test]
fn w8_03_hop0_lock_entry_proof_fails_closed_without_creator_mig_pub() {
    let aid = [0x42u8; 32];
    let ds = [0x11u8; 32];
    let dummy_entry = LockEntry {
        slot: derive_slot(&aid, &ds),
        child_lock: [0x22u8; 32],
        output_branch: 0,
        depth: 0,
        sender_pubkey: [0x33u8; 32],
        receiver_pubkey_hash: [0x44u8; 32],
        change_pubkey_hash: None,
        parent_slot: [0u8; 32],
        causal_sig: [0u8; 64],
        encrypted_payload: [0u8; 361],
        pow_nonce: 0,
        root_mig_sig: Some([0u8; 64]),
    };
    let err = verify_lock_entry_proof(
        &dummy_entry,
        &aid,
        &[0x55u8; 32],
        &ds,
        "vid-test",
        None,
        None,
        0,
        None,
        None,
        false,
    )
    .unwrap_err();
    assert!(
        matches!(
            err,
            VoucherCoreError::Validation(ValidationError::InvalidL2Proof)
        ),
        "W8-#3: depth-0 verify_lock_entry_proof without creator_mig_pub must fail closed with InvalidL2Proof, got {err:?}"
    );
}

#[test]
fn w8_13d_integrity_ignores_os_clutter_and_hidden_events_while_blocking_symlinks() {
    let dir = tempdir().unwrap();
    let pw = "pw-w8-13d";
    let (mut app, profile) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice13d", pw);
    let wallet_dir = dir.path().join(&profile.folder_name);

    assert_eq!(
        app.check_integrity(Some(pw)).unwrap(),
        IntegrityReport::Valid
    );

    std::fs::write(wallet_dir.join("Thumbs.db"), b"thumb").unwrap();
    std::fs::write(wallet_dir.join("desktop.ini"), b"[.ShellClassInfo]").unwrap();
    std::fs::create_dir_all(wallet_dir.join("events")).unwrap();
    std::fs::write(wallet_dir.join("events").join(".DS_Store.json.enc"), b"mac").unwrap();
    assert_eq!(
        app.check_integrity(Some(pw)).unwrap(),
        IntegrityReport::Valid
    );

    let rogue_enc = wallet_dir.join("rogue_extra.enc");
    std::fs::write(&rogue_enc, b"rogue").unwrap();
    assert!(matches!(
        app.check_integrity(Some(pw)).unwrap(),
        IntegrityReport::UnknownItems(ref items) if items.contains(&"rogue_extra.enc".to_string())
    ));
    std::fs::remove_file(&rogue_enc).unwrap();

    #[cfg(unix)]
    {
        let link_path = wallet_dir.join("harmless_link.txt");
        std::os::unix::fs::symlink(wallet_dir.join("profile.enc"), &link_path).unwrap();
        let err = app.check_integrity(Some(pw)).unwrap_err();
        assert!(
            matches!(err, Error::Storage(StorageError::IntegrityViolation(_))),
            "W8-#13d: symlinks must still fail closed, got {err:?}"
        );
    }
}

#[test]
fn w8_13a_monotonic_lock_escalation_and_lock_latch_on_corrupt_disk() {
    let dir = tempdir().unwrap();
    let pw = "pw-w8-13a";
    let (mut app, profile) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice13a", pw);
    let wallet_dir = dir.path().join(&profile.folder_name);

    app.persist_seal_lock_reason(SealLockReason::ForkDetected, Some(pw))
        .unwrap();
    assert_eq!(
        app.get_seal_lock_reason(Some(pw)).unwrap(),
        Some(SealLockReason::ForkDetected)
    );

    let handover = SealLockReason::SupersededByHandover {
        target_epoch: 2,
        is_seed_recovery: false,
        detected_at: "2026-06-01T00:00:00Z".into(),
    };
    app.persist_seal_lock_reason(handover.clone(), Some(pw))
        .unwrap();
    assert_eq!(
        app.get_seal_lock_reason(Some(pw)).unwrap(),
        Some(handover.clone())
    );

    app.persist_seal_lock_reason(SealLockReason::ForkDetected, Some(pw))
        .unwrap();
    assert_eq!(app.get_seal_lock_reason(Some(pw)).unwrap(), Some(handover));

    // Corrupt vouchers.enc on disk — ReloadPolicy::LockLatch must STILL escalate!
    std::fs::write(wallet_dir.join("vouchers.enc"), b"corrupt-bytes").unwrap();
    let clone_lock = SealLockReason::ConcurrentCloneDetected {
        detected_at: "2026-06-02T00:00:00Z".into(),
    };
    app.persist_seal_lock_reason(clone_lock.clone(), Some(pw))
        .unwrap();
    assert_eq!(
        app.get_seal_lock_reason(Some(pw)).unwrap(),
        Some(clone_lock.clone())
    );

    app.persist_seal_lock_reason(
        SealLockReason::SupersededByHandover {
            target_epoch: 99,
            is_seed_recovery: true,
            detected_at: "2026-06-03T00:00:00Z".into(),
        },
        Some(pw),
    )
    .unwrap();
    assert_eq!(
        app.get_seal_lock_reason(Some(pw)).unwrap(),
        Some(clone_lock)
    );
}

#[test]
fn w8_06_secondary_auth_salt_rekey_invalidates_stolen_slot_and_preserves_full_session() {
    let dir = tempdir().unwrap();
    let pw = "Master-W8-06!";
    let (mut app, profile) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice06", pw);
    let wallet_dir = dir.path().join(&profile.folder_name);

    app.unlock_session(pw, 300).unwrap();
    app.enable_secondary_auth(pw, "111111", SecondaryScope::DailyPay)
        .unwrap();
    let stolen_slot_1 = std::fs::read(wallet_dir.join(".secondary_auth.json")).unwrap();
    let salt_1: serde_json::Value =
        serde_json::from_slice(&std::fs::read(wallet_dir.join("profile.enc")).unwrap()).unwrap();

    // Active Full SessionCache was rotated and continues working with password=None!
    assert_eq!(app.check_integrity(None).unwrap(), IntegrityReport::Valid);

    app.enable_secondary_auth(pw, "222222", SecondaryScope::ReceiveOnly)
        .unwrap();
    let stolen_slot_2 = std::fs::read(wallet_dir.join(".secondary_auth.json")).unwrap();
    let salt_2: serde_json::Value =
        serde_json::from_slice(&std::fs::read(wallet_dir.join("profile.enc")).unwrap()).unwrap();
    assert_ne!(salt_1["password_kdf_salt"], salt_2["password_kdf_salt"]);
    assert_eq!(app.check_integrity(None).unwrap(), IntegrityReport::Valid);
    app.logout();

    // Replay stolen slot 1 on disk -> MUST fail cryptographically because salt rotated!
    std::fs::write(wallet_dir.join(".secondary_auth.json"), &stolen_slot_1).unwrap();
    let err1 = app
        .login_with_secondary(&profile.folder_name, "111111", false, "test-id".into())
        .unwrap_err();
    assert!(matches!(err1, Error::Crypto(_)));

    // Positive baseline: slot 2 logs in as ReceiveOnly.
    std::fs::write(wallet_dir.join(".secondary_auth.json"), &stolen_slot_2).unwrap();
    let mode = app
        .login_with_secondary(&profile.folder_name, "222222", false, "test-id".into())
        .unwrap();
    assert_eq!(mode, AccessMode::ReceiveOnly);

    // Updating PIN from ReceiveOnly must NOT escalate base_access_mode to Full.
    app.enable_secondary_auth(pw, "333333", SecondaryScope::ReceiveOnly)
        .unwrap();
    assert_eq!(app.get_access_mode().unwrap(), AccessMode::ReceiveOnly);

    // Disabling secondary auth rotates salt AND restores AccessMode::Full (H2 contract).
    app.disable_secondary_auth(pw).unwrap();
    assert_eq!(app.get_access_mode().unwrap(), AccessMode::Full);
    app.logout();

    std::fs::write(wallet_dir.join(".secondary_auth.json"), &stolen_slot_2).unwrap();
    let err2 = app
        .login_with_secondary(&profile.folder_name, "222222", false, "test-id".into())
        .unwrap_err();
    assert!(matches!(err2, Error::Crypto(_)));
}

#[test]
fn w8_02_seal_v2_covers_status_proof_store_and_companion_only_no_brick() {
    let base = chrono::DateTime::parse_from_rfc3339("2026-06-01T12:00:00Z")
        .unwrap()
        .with_timezone(&Utc);
    let clock = MockTimeGuard::set(base.to_rfc3339());

    let dir = tempdir().unwrap();
    let pw = "pw-w8-02";
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let (mut app, profile) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice02", pw);
    let alice_id = app.with_wallet(|w| w.profile.user_id.clone()).unwrap();

    app.create_new_voucher(
        &REGULAR_TEST_STANDARD_TOML,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "50.00".into(),
                abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                description: None,
            },
            validity_duration: Some("P1Y".into()),
            ..Default::default()
        },
        Some(pw),
    )
    .unwrap();
    let lid = app
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();

    // 1) V2 merkle root commits to VoucherStatus (including Archived)!
    let (root_active, root_archived, root_quarantined) = app
        .with_wallet(|w| {
            let mut m1 = w.voucher_store.vouchers.clone();
            let r_act = calculate_voucher_merkle_root(&m1);
            m1.get_mut(&lid).unwrap().status = VoucherStatus::Archived;
            let r_arch = calculate_voucher_merkle_root(&m1);
            m1.get_mut(&lid).unwrap().status = VoucherStatus::Quarantined {
                reason: "tamper-test".into(),
                conflict_tx_id: None,
            };
            let r_quar = calculate_voucher_merkle_root(&m1);
            (r_act, r_arch, r_quar)
        })
        .unwrap();
    assert_ne!(root_active, root_archived);
    assert_ne!(root_active, root_quarantined);
    assert_ne!(root_archived, root_quarantined);

    // 2) Tampering proofs.enc on disk without resealing triggers StateRollbackDetected on login!
    let wallet_dir = dir.path().join(&profile.folder_name);
    let auth = AuthMethod::Password(pw);
    app.logout();
    {
        let mut storage = FileStorage::new(&wallet_dir);
        let (mut w, ident) = Wallet::load(&storage, &auth, "test-id".into()).unwrap();
        let proof = create_proof_of_double_spend(
            "offender-x".into(),
            get_hash(b"fp"),
            get_hash(b"ds"),
            vec![],
            "2099-01-01T00:00:00Z".into(),
            &ident,
            false,
        )
        .unwrap();
        w.proof_store.proofs.insert(
            proof.proof_id.clone(),
            ProofStoreEntry {
                proof,
                local_override: false,
                local_note: None,
                conflict_role: ConflictRole::Witness,
                origin: Default::default(),
            },
        );
        storage.save_proofs(&auth, &w.proof_store).unwrap();
    }
    let err_tamper = app
        .login(&profile.folder_name, pw, false, "test-id".into())
        .unwrap_err();
    assert!(
        matches!(err_tamper, Error::StateRollbackDetected),
        "W8-#2: tampering proofs.enc must fail login with StateRollbackDetected, got {err_tamper:?}"
    );
    {
        let mut storage = FileStorage::new(&wallet_dir);
        storage.save_proofs(&auth, &Default::default()).unwrap();
    }

    // 3) CompanionOnly no-brick test after RAM expiration sweep (`needs_lifecycle_persist == true`):
    clock.advance((base + Duration::days(400)).to_rfc3339());
    app.login(&profile.folder_name, pw, false, "test-id".into())
        .unwrap();
    app.save_blob(
        StorageTier::Sealed,
        "w8_companion_blob",
        b"hello-sealed",
        Some(pw),
    )
    .unwrap();
    app.logout();
    app.login(&profile.folder_name, pw, false, "test-id".into())
        .expect("W8-#2: CompanionOnly commit after RAM expiry sweep must NOT brick next login");
    assert_eq!(
        app.check_integrity(Some(pw)).unwrap(),
        IntegrityReport::Valid
    );
}

#[test]
fn w8_13b_endorsement_merge_strictly_binds_proof_id_and_verifies_signatures() {
    let alice = &ACTORS.alice.identity;
    let bob = &ACTORS.bob.identity;

    let fp_prev = get_hash(b"fork-13b");
    let ds = get_hash(b"ds-13b");
    let mut existing = create_proof_of_double_spend(
        "offender-13b".into(),
        fp_prev.clone(),
        ds.clone(),
        vec![],
        "2099-01-01T00:00:00Z".into(),
        alice,
        false,
    )
    .unwrap();
    let mut incoming = existing.clone();

    // Attach 1 valid endorsement bound to existing.proof_id AND 1 forged endorsement for another proof_id.
    let valid_end =
        create_and_sign_resolution_endorsement(&existing.proof_id, bob, Some("valid".into()))
            .unwrap();
    let wrong_id_end = create_and_sign_resolution_endorsement(
        &get_hash(b"different-proof-id"),
        alice,
        Some("wrong-id".into()),
    )
    .unwrap();
    incoming.resolutions = Some(vec![valid_end.clone(), wrong_id_end]);

    let changed = merge_proof_of_double_spend(
        &mut existing,
        incoming,
        &std::collections::HashSet::new(),
        Some(alice),
        None,
    )
    .unwrap();
    assert!(changed);
    let merged_res = existing.resolutions.unwrap();
    assert_eq!(merged_res.len(), 1);
    assert_eq!(merged_res[0].endorsement_id, valid_end.endorsement_id);
}

#[test]
fn w8_12b_confirmed_intent_preserves_rev1_receipts_across_manifest_rotation() {
    let dir = tempdir().unwrap();
    let pw = "pw-w8-12b";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice12b", pw);
    let (rev1, keys1, aid, cmig) = mk_anchored_3(&mut app, pw, b"w8-12b-nonce", 41, retain_q);
    let (sk3, s3) = mk_server(44, NominatedBy::Creator);
    let (std_def, _) = &*REGULAR_TEST_STANDARD;
    let stds = stds_map();

    let alice_id = app.with_wallet(|w| w.profile.user_id.clone()).unwrap();
    app.create_new_voucher(
        &REGULAR_TEST_STANDARD_TOML,
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                unit: std_def.immutable.blueprint.unit.clone(),
                amount: "50.00".into(),
                abbreviation: std_def.immutable.blueprint.abbreviation.clone(),
                description: None,
            },
            validity_duration: Some("P1Y".into()),
            layer2_anchor: Some(aid),
            ..Default::default()
        },
        Some(pw),
    )
    .unwrap();
    let lid = app
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();
    app.create_transfer_bundle_with_l2_intents(
        MultiTransferRequest::new(
            ACTORS.bob.identity.user_id.clone(),
            vec![SourceTransfer {
                local_instance_id: lid.clone(),
                amount_to_send: "20.00".into(),
            }],
        ),
        &stds,
        None,
        Some(pw),
        0,
    )
    .unwrap();

    let intent = app.pending_l2_send_intent(&lid).unwrap();
    let target = intent.entries.last().unwrap().clone();
    let eh = target.entry_hash().unwrap();
    let nonce = [0x99u8; 32];
    let rcpts: Vec<LockReceipt> = [&keys1[0], &keys1[1]]
        .iter()
        .map(|sk| {
            let lp = sk.verifying_key().to_bytes();
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub: lp,
                bucket: derive_bucket(&aid, &lp),
                slot: target.slot,
                child_lock: target.child_lock,
                entry_hash: eh,
                retain_until_quarter: retain_q,
                manifest_revision: 1,
                write_seq: 1,
                bucket_head: [0x11; 32],
                recipient_nonce: nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            r
        })
        .collect();
    let (term, _) = app
        .record_intent_server_receipts(&lid, &nonce, &rcpts, &[], 1_760_000_000_000, Some(pw))
        .unwrap();
    assert!(matches!(
        term,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));

    let rev2 = sign_migration_to_rev2(
        aid,
        &rev1,
        vec![s3, rev1.servers[1].clone(), rev1.servers[2].clone()],
        &[&sk3, &keys1[1], &keys1[2]],
        &[&keys1[0], &keys1[1]],
        &cmig,
    );

    app.update_l2_anchor_manifest(rev2, Some(pw)).unwrap();
    app.with_wallet(|w| {
        let stored = &w.profile.l2_send_intents[&lid];
        assert_eq!(stored.manifest.revision, 1);
        assert_eq!(
            stored.collected_receipts.len(),
            2,
            "W8-#12b: Confirmed intent must preserve its rev-1 collected_receipts across rotation"
        );
    })
    .unwrap();

    // Multi-wave post-rotation competing FirstWrite quorum (2 separate per-server calls) must
    // accumulate mismatched_first_write_receipts under rev-2 and escalate Confirmed -> Conflicted!
    let alt_child = [0xCCu8; 32];
    let alt_eh = [0xDDu8; 32];
    let nonce2 = [0x88u8; 32];
    let mk_comp = |sk: &SigningKey| -> LockReceipt {
        let lp = sk.verifying_key().to_bytes();
        let mut r = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub: lp,
            bucket: derive_bucket(&aid, &lp),
            slot: target.slot,
            child_lock: alt_child,
            entry_hash: alt_eh,
            retain_until_quarter: retain_q,
            manifest_revision: 2,
            write_seq: 1,
            bucket_head: [0x22; 32],
            recipient_nonce: nonce2,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        r
    };
    let (term_wave1, _) = app
        .record_intent_server_receipts(
            &lid,
            &nonce2,
            &[mk_comp(&sk3)],
            &[],
            1_760_000_001_000,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        term_wave1,
        Some(IntentTerminalResolution::Confirmed { .. })
    ));
    let (term_wave2, _) = app
        .record_intent_server_receipts(
            &lid,
            &nonce2,
            &[mk_comp(&keys1[2])],
            &[],
            1_760_000_002_000,
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(
            term_wave2,
            Some(IntentTerminalResolution::Conflicted { .. })
        ),
        "W8-#12a: multi-wave post-rotation competing FirstWrite quorum must escalate Confirmed -> Conflicted, got {term_wave2:?}"
    );
}
