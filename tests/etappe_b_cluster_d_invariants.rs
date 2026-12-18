//! Etappe B Cluster D Invariant Tests (`#9`, `#15`, `#7`, `#6`, `#13`).

use std::collections::HashMap;
use std::sync::{Mutex, MutexGuard};

use chrono::{DateTime, Duration, Utc};
use human_money_core::error::{StandardDefinitionError, ValidationError, VoucherCoreError};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::secure_container::{ContainerConfig, PayloadType, SecureContainer};
use human_money_core::models::signature::DetachedSignature;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::services::utils::{set_mock_time, to_canonical_json};
use human_money_core::test_utils::{
    ACTORS, MINUTO_STANDARD, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML,
    create_custom_standard, create_guarantor_signature_data, create_guarantor_signature_with_time,
    setup_in_memory_wallet, setup_service_with_profile,
};
use human_money_core::wallet::coin_selection::prepare_transfer_with_rules;
use human_money_core::wallet::{MultiTransferRequest, SignatureAttachPolicy, SourceTransfer};
use human_money_core::{PrivacyMode, VoucherStatus};
use rust_decimal_macros::dec;
use tempfile::TempDir;

static MOCK_TIME_MUTEX: Mutex<()> = Mutex::new(());

struct MockTimeGuard {
    _guard: MutexGuard<'static, ()>,
}

impl MockTimeGuard {
    fn set(iso: &str) -> Self {
        let guard = MOCK_TIME_MUTEX
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        set_mock_time(Some(iso.to_string()));
        Self { _guard: guard }
    }
}

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn parse_utc(s: &str) -> DateTime<Utc> {
    DateTime::parse_from_rfc3339(s).unwrap().with_timezone(&Utc)
}

fn std_map() -> HashMap<String, String> {
    HashMap::from([
        (
            REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
            REGULAR_TEST_STANDARD_TOML.clone(),
        ),
        (
            MINUTO_STANDARD.0.immutable.identity.uuid.clone(),
            toml::to_string(&MINUTO_STANDARD.0).unwrap(),
        ),
    ])
}

#[test]
fn d_09_detached_signature_5s_ahead_creator_clock_clamps_and_avoids_broken_cache() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:05Z");

    let dir = TempDir::new().unwrap();
    let pw = "pw-d09";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let draft = alice
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "20.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();

    // Simulate Bob's phone clock being 5 seconds behind Alice's creation_date.
    set_mock_time(Some("2026-06-01T12:00:00Z".to_string()));
    let (mut bob, _) =
        setup_service_with_profile(&dir.path().join("bob"), &ACTORS.male_guarantor, "Bob", pw);
    let resp_bytes = bob
        .create_detached_signature_response_bundle_with_tickets(
            &draft,
            "guarantor",
            &REGULAR_TEST_STANDARD_TOML,
            None,
            None,
            Vec::new(),
            ContainerConfig::Cleartext,
            Some(pw),
        )
        .expect("#9: 5s F2F clock skew must clamp guarantor signature_time above creation_date");

    // Alice attaches Bob's clamped response without time-order failure.
    let mut standards = HashMap::new();
    standards.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    );
    alice
        .process_and_attach_signature(&resp_bytes, &standards, None, Some(pw))
        .expect("#9: Alice must accept F2F clamped guarantor signature");

    // Verify stored guarantor signature satisfies creation_date <= signature_time <= valid_until.
    let creation_dt = parse_utc(&draft.creation_date);
    let attached_sig_time = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .next()
                .unwrap()
                .voucher
                .signatures
                .last()
                .unwrap()
                .signature_time
                .clone()
        })
        .unwrap();
    let attached_dt = parse_utc(&attached_sig_time);
    assert!(
        attached_dt > creation_dt,
        "#9 INVARIANT: clamped signature_time ({attached_sig_time}) must be > creation_date ({})",
        draft.creation_date
    );

    // Negative control: skew > MAX_FUTURE_GRACE_PERIOD_SECONDS (7200s) behind creation_date
    // MUST fail with InvalidTimeOrder (use a fresh signer without cached reusable_sig for `draft`).
    let (mut carol, _) = setup_service_with_profile(
        &dir.path().join("carol"),
        &ACTORS.female_guarantor,
        "Carol",
        pw,
    );
    set_mock_time(Some("2026-06-01T09:59:00Z".to_string()));
    let skew_err = carol
        .create_detached_signature_response_bundle_with_tickets(
            &draft,
            "guarantor",
            &REGULAR_TEST_STANDARD_TOML,
            None,
            None,
            Vec::new(),
            ContainerConfig::Cleartext,
            Some(pw),
        )
        .expect_err(
            "#13: >7200s future creation_date in signing request must fail FutureTimestampRejected",
        );
    assert!(matches!(
        skew_err,
        VoucherCoreError::Validation(ValidationError::FutureTimestampRejected { .. })
    ));
}

#[test]
fn d_09b_reusable_sig_valid_bounds_reached_with_nonempty_tickets() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:00Z");

    let dir = TempDir::new().unwrap();
    let pw = "pw-d09b";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let anchor_id = [0x91u8; 32];

    let draft = alice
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
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();

    let init_ds = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        &draft.transactions[0].t_id,
        "init.t_id",
    )
    .unwrap();
    let root_slot = human_money_core::humoco_proto::derive_slot(&anchor_id, &init_ds);
    let srv_sk = ed25519_dalek::SigningKey::from_bytes(&[0x92u8; 32]);
    let mut ticket = human_money_core::humoco_proto::GenesisTicket {
        anchor_id,
        retain_until_quarter: human_money_core::humoco_proto::encode_quarter(2035, 4).unwrap(),
        issued_at: 1_760_000_000,
        lock_pub: srv_sk.verifying_key().to_bytes(),
        sig: [0u8; 64],
        bound_root_slot: Some(root_slot),
    };
    {
        use ed25519_dalek::Signer;
        ticket.sig = srv_sk.sign(&ticket.digest()).to_bytes();
    }

    let (mut bob, _) =
        setup_service_with_profile(&dir.path().join("bob"), &ACTORS.male_guarantor, "Bob", pw);
    let first_bytes = bob
        .create_detached_signature_response_bundle_with_tickets(
            &draft,
            "guarantor",
            &REGULAR_TEST_STANDARD_TOML,
            None,
            None,
            vec![ticket.clone()],
            ContainerConfig::Cleartext,
            Some(pw),
        )
        .unwrap();

    // Advance clock +10s inside validity window and resend with bound tickets -> hits reusable_sig valid_bounds cache.
    set_mock_time(Some("2026-06-01T12:00:10Z".to_string()));
    let second_bytes = bob
        .create_detached_signature_response_bundle_with_tickets(
            &draft,
            "guarantor",
            &REGULAR_TEST_STANDARD_TOML,
            None,
            None,
            vec![ticket],
            ContainerConfig::Cleartext,
            Some(pw),
        )
        .unwrap();

    let extract_sig_id_and_time = |bytes: &[u8]| -> (String, String) {
        let env: human_money_core::models::secure_container::SecureContainer =
            serde_json::from_slice(bytes).unwrap();
        let opened = env.open(Some(&ACTORS.alice.identity), None).unwrap();
        let det: DetachedSignature = serde_json::from_slice(&opened).unwrap();
        (det.signature.signature_id, det.signature.signature_time)
    };
    assert_eq!(
        extract_sig_id_and_time(&first_bytes),
        extract_sig_id_and_time(&second_bytes),
        "reusable_sig valid_bounds check must reuse the valid cached signature verbatim"
    );
}

#[test]
fn d_15_expired_draft_rejected_and_public_l1_attach_enforces_creation_dup_creator() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:00Z");

    let mut alice_w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let g1_w = setup_in_memory_wallet(&ACTORS.guarantor1.identity);
    let (std_def, std_hash) = (&MINUTO_STANDARD.0, &MINUTO_STANDARD.1);

    let voucher = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "60".into(),
                unit: std_def.immutable.blueprint.unit.clone(),
                ..Default::default()
            },
            validity_duration: Some("P3Y".into()),
            non_redeemable_test_voucher: true,
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.alice.identity.signing_key,
    );
    let lid = human_money_core::Wallet::calculate_local_instance_id(
        &voucher,
        &ACTORS.alice.identity.user_id,
    )
    .unwrap();
    alice_w.add_voucher_instance(
        lid.clone(),
        voucher.clone(),
        VoucherStatus::Incomplete {
            reasons: vec![human_money_core::ValidationFailureReason::BusinessRule {
                message: "missing guarantors".to_string(),
            }],
        },
    );

    // 1. Public L1 attach must reject signature_time < creation_date.
    let pre_creation_ts = (parse_utc(&voucher.creation_date) - Duration::seconds(10)).to_rfc3339();
    let backdated_sig = create_guarantor_signature_with_time(
        &voucher,
        &ACTORS.guarantor1.identity,
        "Greta",
        "guarantor",
        "2",
        &pre_creation_ts,
    );
    let detached_back = DetachedSignature::new(backdated_sig);
    let back_container = SecureContainer::seal(
        &ACTORS.guarantor1.identity,
        &ContainerConfig::TargetDid(
            ACTORS.alice.identity.user_id.clone(),
            PrivacyMode::TrialDecryption,
        ),
        to_canonical_json(&detached_back).unwrap().as_bytes(),
        PayloadType::DetachedSignature,
    )
    .unwrap();
    let err_back = alice_w
        .process_and_attach_signature(
            &ACTORS.alice.identity,
            &serde_json::to_vec(&back_container).unwrap(),
            None,
        )
        .expect_err("#15: signature_time < creation_date must fail in public L1 attach");
    assert!(matches!(
        err_back,
        VoucherCoreError::Validation(ValidationError::InvalidTimeOrder { .. })
    ));

    // 2. Public L1 attach must reject creator self-signature as detached guarantor signature.
    let creator_detached =
        create_guarantor_signature_data(&ACTORS.alice.identity, "1", &voucher.voucher_id)
            .complete_and_sign(
                &ACTORS.alice.identity,
                None,
                &voucher.voucher_id,
                &voucher.transactions[0].t_id,
            )
            .unwrap();
    let self_container = SecureContainer::seal(
        &ACTORS.alice.identity,
        &ContainerConfig::Cleartext,
        to_canonical_json(&creator_detached).unwrap().as_bytes(),
        PayloadType::DetachedSignature,
    )
    .unwrap();
    let err_self = alice_w
        .process_and_attach_signature(
            &ACTORS.alice.identity,
            &serde_json::to_vec(&self_container).unwrap(),
            None,
        )
        .expect_err("#15: creator self-signature as detached guarantor must fail");
    assert!(matches!(
        err_self,
        VoucherCoreError::Validation(ValidationError::DuplicateIdentityDetected { .. })
    ));

    // 3. Valid attach succeeds once; attaching a second distinct signature from same signer_id fails.
    let valid_sig1 =
        create_guarantor_signature_data(&ACTORS.guarantor1.identity, "2", &voucher.voucher_id);
    let resp1 = g1_w
        .create_detached_signature_response(
            &ACTORS.guarantor1.identity,
            &voucher,
            std_def,
            valid_sig1,
            None,
            ContainerConfig::Cleartext,
        )
        .unwrap();
    alice_w
        .process_and_attach_signature(&ACTORS.alice.identity, &resp1, None)
        .unwrap();

    set_mock_time(Some("2026-06-01T12:00:02Z".to_string()));
    let valid_sig1_dup =
        create_guarantor_signature_data(&ACTORS.guarantor1.identity, "2", &voucher.voucher_id);
    let resp1_dup = g1_w
        .create_detached_signature_response(
            &ACTORS.guarantor1.identity,
            &voucher,
            std_def,
            valid_sig1_dup,
            None,
            ContainerConfig::Cleartext,
        )
        .unwrap();
    let err_dup = alice_w
        .process_and_attach_signature(&ACTORS.alice.identity, &resp1_dup, None)
        .expect_err("#15: second signature by same signer_id must fail");
    assert!(matches!(
        err_dup,
        VoucherCoreError::Validation(ValidationError::DuplicateIdentityDetected { .. })
    ));
}

#[test]
fn d_15b_expired_draft_rejected_in_signing_request_and_response() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:00Z");

    let mut alice_w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let g1_w = setup_in_memory_wallet(&ACTORS.guarantor1.identity);
    let (std_def, std_hash) = (&MINUTO_STANDARD.0, &MINUTO_STANDARD.1);

    let voucher = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "60".into(),
                unit: std_def.immutable.blueprint.unit.clone(),
                ..Default::default()
            },
            validity_duration: Some("P3Y".into()),
            non_redeemable_test_voucher: true,
            ..Default::default()
        },
        std_def,
        std_hash,
        &ACTORS.alice.identity.signing_key,
    );
    let lid = human_money_core::Wallet::calculate_local_instance_id(
        &voucher,
        &ACTORS.alice.identity.user_id,
    )
    .unwrap();
    alice_w.add_voucher_instance(
        lid.clone(),
        voucher.clone(),
        VoucherStatus::Incomplete {
            reasons: vec![human_money_core::ValidationFailureReason::BusinessRule {
                message: "missing guarantors".to_string(),
            }],
        },
    );

    // Positive baseline: before expiry, creating a signing request succeeds.
    assert!(
        alice_w
            .create_signing_request(
                &ACTORS.alice.identity,
                &lid,
                ContainerConfig::Cleartext,
                None
            )
            .is_ok()
    );

    // Advance clock past expiry: both signing request & detached response must fail.
    set_mock_time(Some("2030-07-01T00:00:00Z".to_string()));
    let err_req = alice_w
        .create_signing_request(
            &ACTORS.alice.identity,
            &lid,
            ContainerConfig::Cleartext,
            None,
        )
        .expect_err("#15: signing request for expired draft must fail");
    assert!(matches!(
        err_req,
        VoucherCoreError::VoucherNotActive(VoucherStatus::Expired)
    ));
    let err_sign = g1_w
        .create_detached_signature_response(
            &ACTORS.guarantor1.identity,
            &voucher,
            std_def,
            create_guarantor_signature_data(&ACTORS.guarantor1.identity, "2", &voucher.voucher_id),
            None,
            ContainerConfig::Cleartext,
        )
        .expect_err("#15: co-signing expired draft must fail");
    assert!(matches!(
        err_sign,
        VoucherCoreError::VoucherNotActive(VoucherStatus::Expired)
    ));
}

#[test]
fn d_07_unspent_single_init_active_draft_allows_signature_removal_and_delete() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:00Z");

    let dir = TempDir::new().unwrap();
    let pw = "pw-d07";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let minuto_toml = toml::to_string(&MINUTO_STANDARD.0).unwrap();

    alice
        .create_new_voucher(
            &minuto_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    gender: Some("2".into()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "60".into(),
                    ..Default::default()
                },
                validity_duration: Some("P4Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let draft = alice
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
    let lid = alice
        .with_wallet(|w| w.voucher_store.vouchers.keys().next().unwrap().clone())
        .unwrap();

    // Unsolicited guarantors attach via BackgroundInboxOnlyIncomplete -> Incomplete turns Active.
    let stds = std_map();
    let mut last_sig_bundle = Vec::new();
    for (dir_name, actor, gender) in [
        ("rogue1", &ACTORS.guarantor1, "2"),
        ("rogue2", &ACTORS.guarantor2, "1"),
    ] {
        let (mut rogue, _) =
            setup_service_with_profile(&dir.path().join(dir_name), actor, dir_name, pw);
        let sig_bundle = rogue
            .create_detached_signature_response_bundle_with_tickets(
                &draft,
                "guarantor",
                &stds[&draft.voucher_standard.uuid],
                None,
                Some(PublicProfile {
                    gender: Some(gender.to_string()),
                    ..Default::default()
                }),
                Vec::new(),
                ContainerConfig::Cleartext,
                Some(pw),
            )
            .unwrap();
        alice
            .process_and_attach_signature_with_policy_and_companions(
                &sig_bundle,
                &stds,
                None,
                Some(pw),
                SignatureAttachPolicy::BackgroundInboxOnlyIncomplete,
                |_, _| Ok(Vec::new()),
            )
            .unwrap();
        last_sig_bundle = sig_bundle;
    }
    let sig_id = alice
        .with_wallet(|w| {
            let inst = &w.voucher_store.vouchers[&lid];
            assert_eq!(inst.status, VoucherStatus::Active);
            inst.voucher.signatures.last().unwrap().signature_id.clone()
        })
        .unwrap();

    // #7 INVARIANT: Creator can remove the unwanted signature even after it turned Active,
    // dropping status back to Incomplete, AND can delete an unspent single-`init` Active draft.
    alice
        .remove_voucher_signature(&lid, &sig_id, &stds, Some(pw))
        .unwrap();
    let after_rm = alice
        .with_wallet(|w| {
            let inst = &w.voucher_store.vouchers[&lid];
            (inst.status.clone(), inst.voucher.signatures.len())
        })
        .unwrap();
    assert!(matches!(after_rm.0, VoucherStatus::Incomplete { .. }));
    assert_eq!(after_rm.1, 2);

    // Re-attach so voucher is Active again and verify delete_incomplete_voucher works cleanly.
    alice
        .process_and_attach_signature(&last_sig_bundle, &stds, None, Some(pw))
        .unwrap();
    assert_eq!(
        alice
            .with_wallet(|w| w.voucher_store.vouchers[&lid].status.clone())
            .unwrap(),
        VoucherStatus::Active
    );
    alice.delete_incomplete_voucher(&lid, Some(pw)).unwrap();
    assert!(
        alice
            .with_wallet(|w| w.voucher_store.vouchers.is_empty())
            .unwrap()
    );
}

#[test]
fn d_06_mixed_standards_rejected_in_coin_selection_and_multi_transfer() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:00Z");

    let mut wallet = setup_in_memory_wallet(&ACTORS.alice.identity);
    let mut std_defs = HashMap::new();
    std_defs.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD.0.clone(),
    );
    let (alt_std, alt_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.identity.uuid = "ALT-STD-V1".to_string();
        s.immutable.identity.name = "Alt Standard".to_string();
    });
    std_defs.insert(alt_std.immutable.identity.uuid.clone(), alt_std.clone());

    let id_a = human_money_core::test_utils::add_voucher_to_wallet(
        &mut wallet,
        &ACTORS.alice.identity,
        "50",
        &REGULAR_TEST_STANDARD.0,
        true,
    )
    .unwrap();
    let mut v_b = human_money_core::test_utils::create_voucher_for_manipulation(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(ACTORS.alice.identity.user_id.clone()),
                ..Default::default()
            },
            nominal_value: ValueDefinition {
                amount: "50".into(),
                unit: alt_std.immutable.blueprint.unit.clone(),
                ..Default::default()
            },
            validity_duration: Some("P3Y".into()),
            non_redeemable_test_voucher: true,
            ..Default::default()
        },
        &alt_std,
        &alt_hash,
        &ACTORS.alice.identity.signing_key,
    );
    v_b.signatures.push(create_guarantor_signature_with_time(
        &v_b,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v_b.creation_date,
    ));
    let id_b =
        human_money_core::Wallet::calculate_local_instance_id(&v_b, &ACTORS.alice.identity.user_id)
            .unwrap();
    wallet.add_voucher_instance(id_b.clone(), v_b, VoucherStatus::Active);

    let err_sel = prepare_transfer_with_rules(
        &wallet,
        &ACTORS.alice.identity,
        dec!(80),
        None,
        None,
        &ACTORS.bob.identity.user_id,
        None,
        None,
        None,
    )
    .expect_err("#6 INVARIANT: prepare_transfer_with_rules without standard filter must reject mixed standards");
    assert!(matches!(
        err_sel,
        VoucherCoreError::Validation(ValidationError::MixedStandardsInBundleForbidden)
    ));

    let err_tx = wallet
        .execute_multi_transfer_and_bundle(
            &ACTORS.alice.identity,
            &std_defs,
            MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![
                    SourceTransfer {
                        local_instance_id: id_a.clone(),
                        amount_to_send: "20".into(),
                    },
                    SourceTransfer {
                        local_instance_id: id_b,
                        amount_to_send: "20".into(),
                    },
                ],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
                allow_known_offender_recipient: false,
            },
            None,
        )
        .expect_err("#6 INVARIANT: execute_multi_transfer_and_bundle must reject mixed standards");
    assert!(matches!(
        err_tx,
        VoucherCoreError::Validation(ValidationError::MixedStandardsInBundleForbidden)
    ));

    // Positive controls: filtered single-standard selection & single-standard multi-transfer succeed.
    let regular_uuid = REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone();
    assert!(
        prepare_transfer_with_rules(
            &wallet,
            &ACTORS.alice.identity,
            dec!(30),
            Some(&regular_uuid),
            None,
            &ACTORS.bob.identity.user_id,
            None,
            None,
            None,
        )
        .is_ok(),
        "positive control: single-standard filter must allow transfer selection"
    );
    assert!(
        wallet
            .execute_multi_transfer_and_bundle(
                &ACTORS.alice.identity,
                &std_defs,
                MultiTransferRequest {
                    recipient_id: ACTORS.bob.identity.user_id.clone(),
                    sources: vec![SourceTransfer {
                        local_instance_id: id_a,
                        amount_to_send: "20".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                    allow_known_offender_recipient: false,
                },
                None,
            )
            .is_ok(),
        "positive control: single-standard bundle transfer must succeed"
    );
}

#[test]
fn d_13_standard_allowed_t_types_validated_and_spendability_excludes_own_spent_tip() {
    let _tg = MockTimeGuard::set("2026-06-01T12:00:00Z");

    // 1. Validate allowed_t_types checks
    for bad_types in [
        vec![],
        vec!["transfer".to_string()],
        vec!["init".to_string(), "bogus_op".to_string()],
        vec![
            "init".to_string(),
            "transfer".to_string(),
            "transfer".to_string(),
        ],
        vec!["init ".to_string()],
    ] {
        let mut s = REGULAR_TEST_STANDARD.0.clone();
        s.immutable.features.allowed_t_types = bad_types.clone();
        let err = s
            .validate_draft_invariants()
            .expect_err("#13: invalid allowed_t_types must fail validation");
        assert!(
            matches!(
                err,
                VoucherCoreError::Standard(StandardDefinitionError::InvalidFormat(_))
            ),
            "expected InvalidFormat for {bad_types:?}, got {err:?}"
        );
    }

    // 2. Spendability parity: voucher whose tip has a local own_fingerprints entry is excluded.
    let mut wallet = setup_in_memory_wallet(&ACTORS.alice.identity);
    let lid = human_money_core::test_utils::add_voucher_to_wallet(
        &mut wallet,
        &ACTORS.alice.identity,
        "40",
        &REGULAR_TEST_STANDARD.0,
        true,
    )
    .unwrap();
    let now = human_money_core::services::utils::now_utc();
    assert!(
        wallet
            .evaluate_voucher_spendability(
                &lid,
                &wallet.voucher_store.vouchers[&lid],
                &ACTORS.alice.identity,
                None,
                None,
                now,
            )
            .is_some(),
        "positive control: clean unspent voucher must be spendable"
    );

    // Record a real own spend on a cloned copy, then copy only `own_fingerprints` onto `wallet`.
    let mut std_defs = HashMap::new();
    std_defs.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD.0.clone(),
    );
    let mut cloned = wallet.clone();
    cloned
        .execute_multi_transfer_and_bundle(
            &ACTORS.alice.identity,
            &std_defs,
            MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: lid.clone(),
                    amount_to_send: "40.00".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
                allow_known_offender_recipient: false,
            },
            None,
        )
        .unwrap();
    wallet.own_fingerprints = cloned.own_fingerprints;
    assert!(
        wallet
            .evaluate_voucher_spendability(
                &lid,
                &wallet.voucher_store.vouchers[&lid],
                &ACTORS.alice.identity,
                None,
                None,
                now,
            )
            .is_none(),
        "#13 INVARIANT: evaluate_voucher_spendability must exclude vouchers with recorded own-spend tip trace"
    );
}
