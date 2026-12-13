//! Paket 3 (Law 4) stability and security invariant tests for `human-money-core`.
//!
//! Covers one focused invariant per test with explicit positive baselines and exact error variants:
//! - `#7`: Receive-side time firewall blocks backdated `last_tx.t_time` bypasses
//! - `#8`: Detached signature future-time check, `signature_time <= valid_until`, and
//!         `SignatureAttachPolicy::BackgroundInboxOnlyIncomplete` protection on `Active` vouchers
//! - `#9`: `create_profile` scans all indexed folders (incl. `restore_<uuid>`) and cleans unindexed orphans
//! - `#10`: Single-commit `restore_backup` keeps original sibling unlocked on pre-commit failure, and
//!          `login` / `login_with_secondary` fail closed on superseded unlocked siblings
//! - `#11`: Conservative `cleanup_now = min(now, last_seal_timestamp)` protects valid data on forward
//!          clock jumps (< 5Y) and backward jumps set `clock_drift_detected` with zero deletions
//! - `#17`: `change_password` and `reset_local_password_with_mnemonic` cryptographically invalidate
//!          Quick-PIN via HKDF salt binding (even if `.secondary_auth.json` is restored from backup)
//! - `#20`: Creation & validation enforce `min_transfer_amount`, and the single canonical spendability
//!          evaluator keeps balance aggregation, coin selection, and transfer execution in lockstep

use std::collections::HashMap;
use std::fs;
use std::str::FromStr;

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::error::{Error, ValidationError};
use human_money_core::humoco_proto::{
    AnchorManifest, GenesisTicket, ServerEntry, encode_quarter, format_lock_delegate_message,
};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::seal::{ProfileCreationOrigin, WalletSeal};
use human_money_core::models::secure_container::{
    ContainerConfig, PayloadType, PrivacyMode, SecureContainer,
};
use human_money_core::models::signature::DetachedSignature;
use human_money_core::models::storage_integrity::StorageIntegrityRecord;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::services::utils::set_mock_time;
use human_money_core::services::voucher_validation::validate_voucher_structure;
use human_money_core::storage::file_storage::inject_write_fault_once;
use human_money_core::storage::{AuthMethod, FileStorage, SecondaryScope, StorageError};
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, create_custom_standard, setup_service_with_profile,
};
use human_money_core::wallet::coin_selection::{StandardSelectionRules, rank_vouchers_with_rules};
use human_money_core::wallet::{
    MultiTransferRequest, SignatureAttachPolicy, SourceTransfer, Wallet,
};
use human_money_core::{MnemonicLanguage, VoucherStatus};
use rust_decimal::Decimal;
use rust_decimal_macros::dec;
use tempfile::TempDir;

struct MockTimeGuard;

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        set_mock_time(None);
    }
}

fn signed_server(sk: &SigningKey, url: &str) -> ServerEntry {
    let pub_bytes = sk.verifying_key().to_bytes();
    let write_url = format!("{url}/sync.php");
    let read_url = format!("{url}/d");
    let issued_at = 1_760_000_000u64;
    let msg =
        format_lock_delegate_message(&pub_bytes, &pub_bytes, &write_url, &read_url, issued_at);
    let sig = sk.sign(msg.as_bytes()).to_bytes();
    ServerEntry {
        write_url,
        read_url,
        admin_pub: pub_bytes,
        lock_pub: pub_bytes,
        locator_issued_at: issued_at,
        locator_sig: sig,
    }
}

struct GuarantorFixture {
    _dir: TempDir,
    alice: AppService,
    g1: AppService,
    g2: AppService,
    stds: HashMap<String, String>,
    alice_id: String,
    aid: [u8; 32],
    ticket_g1: GenesisTicket,
    active_lid: String,
    g1_sig_no_ticket: Vec<u8>,
    pw: &'static str,
}

fn setup_active_guarantor_fixture() -> GuarantorFixture {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-08b";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut g1, _) = setup_service_with_profile(&dir.path().join("g1"), &ACTORS.bob, "G1", pw);
    let (g2, _) = setup_service_with_profile(&dir.path().join("g2"), &ACTORS.charlie, "G2", pw);

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.additional_signatures_range = vec![1, 2];
        s.immutable.issuance.allowed_signature_roles = vec!["guarantor".into()];
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let stds = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_toml.clone())]);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let srv_creator = SigningKey::from_bytes(&[91u8; 32]);
    let srv_g1 = SigningKey::from_bytes(&[92u8; 32]);
    let anchor_nonce = [93u8; 32];
    let creator_mig_pub = alice
        .with_wallet_and_identity(|_, id| {
            human_money_core::services::l2_gateway::derive_anchor_root_signing_key(
                id,
                &anchor_nonce,
            )
            .unwrap()
            .verifying_key()
            .to_bytes()
        })
        .unwrap();
    let _g1_mig_pub = g1
        .with_wallet_and_identity(|_, id| {
            human_money_core::services::l2_gateway::derive_anchor_root_signing_key(
                id,
                &anchor_nonce,
            )
            .unwrap()
            .verifying_key()
            .to_bytes()
        })
        .unwrap();
    let manifest = AnchorManifest {
        threshold: 2,
        servers: vec![
            signed_server(&srv_creator, "https://creator.l4"),
            signed_server(&srv_g1, "https://g1.l4"),
        ],
        creator_root_pub: creator_mig_pub,
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: encode_quarter(2035, 4).unwrap(),
    };
    let aid = manifest.anchor_id().unwrap();
    let mut ticket_creator = GenesisTicket {
        anchor_id: aid,
        retain_until_quarter: manifest.retain_until_quarter,
        issued_at: 1_760_000_000,
        lock_pub: srv_creator.verifying_key().to_bytes(),
        sig: [0u8; 64],
        bound_root_slot: None,
    };
    ticket_creator.sig = srv_creator.sign(&ticket_creator.digest()).to_bytes();

    alice
        .register_l2_anchor_template_with_nonce(
            manifest,
            vec![ticket_creator],
            Some(&anchor_nonce),
            Some(pw),
        )
        .unwrap();

    let v = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let init_ds = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        &v.transactions[0].t_id,
        "init.t_id",
    )
    .unwrap();
    let root_slot = human_money_core::humoco_proto::derive_slot(&aid, &init_ds);
    let mut ticket_g1 = GenesisTicket {
        anchor_id: aid,
        retain_until_quarter: encode_quarter(2035, 4).unwrap(),
        issued_at: 1_760_000_000,
        lock_pub: srv_g1.verifying_key().to_bytes(),
        sig: [0u8; 64],
        bound_root_slot: Some(root_slot),
    };
    ticket_g1.sig = srv_g1.sign(&ticket_g1.digest()).to_bytes();
    let g1_sig_no_ticket = g1
        .create_detached_signature_response_bundle(
            &v,
            "guarantor",
            &std_toml,
            None,
            None,
            ContainerConfig::TargetDid(alice_id.clone(), PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .unwrap();
    let active_lid = alice
        .process_and_attach_signature_with_policy_and_companions(
            &g1_sig_no_ticket,
            &stds,
            None,
            Some(pw),
            SignatureAttachPolicy::BackgroundInboxOnlyIncomplete,
            |_, _| Ok(Vec::new()),
        )
        .expect("background policy must allow attaching signature to Incomplete draft");
    GuarantorFixture {
        _dir: dir,
        alice,
        g1,
        g2,
        stds,
        alice_id,
        aid,
        ticket_g1,
        active_lid,
        g1_sig_no_ticket,
        pw,
    }
}

struct FirewallFixture {
    _dir: TempDir,
    alice: AppService,
    alice_profile_dir: std::path::PathBuf,
    alice_dev_id: String,
    std_uuid: String,
    stds: HashMap<String, String>,
    rules: HashMap<String, StandardSelectionRules>,
    lid_foreign: String,
    pw: &'static str,
}

fn setup_own_and_foreign_firewall_fixture() -> FirewallFixture {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-20b";
    let (mut alice, alice_folder) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&dir.path().join("bob"), &ACTORS.bob, "Bob", pw);

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P5Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let std_uuid = std_def.immutable.identity.uuid.clone();
    let std_toml = toml::to_string(&std_def).unwrap();
    let stds = HashMap::from([(std_uuid.clone(), std_toml.clone())]);

    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let alice_dev_id = alice.with_wallet(|w| w.local_instance_id.clone()).unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "30.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();

    let v_bob = bob
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(bob_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "40.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid_bob = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v_bob.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();
    let b_ba = bob
        .create_transfer_bundle(
            MultiTransferRequest::new(
                alice_id,
                vec![SourceTransfer {
                    local_instance_id: lid_bob,
                    amount_to_send: "40.00".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();
    alice
        .receive_bundle(&b_ba.bundle_bytes, &stds, None, Some(pw), false)
        .unwrap();
    let lid_foreign = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v_bob.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();

    let mut rules = HashMap::new();
    rules.insert(
        std_uuid.clone(),
        StandardSelectionRules {
            allow_partial_transfers: true,
            min_transfer_amount: None,
            issuance_minimum_validity_duration: Some("P1Y".into()),
        },
    );
    let alice_profile_dir = dir.path().join("alice").join(alice_folder.folder_name);
    FirewallFixture {
        _dir: dir,
        alice,
        alice_profile_dir,
        alice_dev_id,
        std_uuid,
        stds,
        rules,
        lid_foreign,
        pw,
    }
}

/// `#7` (Law 4): Receive-side time firewall evaluates against `max(last_tx.t_time, now - 2h)`
/// so backdating `last_tx.t_time` cannot smuggle near-expiry or expired first-issuance vouchers.
#[test]
fn law4_07_receive_time_firewall_blocks_backdated_tx_time() {
    let _time_guard = MockTimeGuard;
    let t0 = Utc::now();
    set_mock_time(Some(t0.to_rfc3339()));

    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-07";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob_ok, _) =
        setup_service_with_profile(&dir.path().join("bob_ok"), &ACTORS.bob, "BobOk", pw);
    let (mut bob_fw, _) =
        setup_service_with_profile(&dir.path().join("bob_fw"), &ACTORS.bob, "BobFw", pw);

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P5Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let stds = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_toml.clone())]);

    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_id = bob_ok.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let v = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();

    // Alice signs the bundle at `t0` (`last_tx.t_time == t0`, 24 months before `valid_until`).
    let bundle = alice
        .create_transfer_bundle(
            MultiTransferRequest::new(
                bob_id,
                vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "50.00".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();

    // Positive baseline: received at t0 + 60 days (~22 months remaining >= 1Y firewall) -> accepted.
    set_mock_time(Some((t0 + Duration::days(60)).to_rfc3339()));
    bob_ok
        .receive_bundle(&bundle.bundle_bytes, &stds, None, Some(pw), false)
        .expect("positive control within remaining minimum validity must succeed");

    // Attack 1: received at t0 + 14 months (~10 months left < 1Y firewall), despite `last_tx.t_time == t0`.
    set_mock_time(Some((t0 + Duration::days(430)).to_rfc3339()));
    let err_fw = bob_fw
        .receive_bundle(&bundle.bundle_bytes, &stds, None, Some(pw), false)
        .expect_err("backdated tx time must not bypass receive-side minimum validity firewall");
    assert!(
        matches!(
            err_fw,
            Error::Validation(ValidationError::IssuanceMinimumValidityViolated { .. })
        ),
        "expected IssuanceMinimumValidityViolated, got: {err_fw:?}"
    );

    // Attack 2: Bob sends the voucher back to creator Alice as a normal transfer at t0 + 60d
    // (outside firewall at send time), then Alice receives it at t0 + 14m (inside 1Y firewall)
    // -> MUST fail with RedeemRequiredForExpiredIssuance despite backdated `last_tx.t_time`!
    set_mock_time(Some(
        (t0 + Duration::days(60) + Duration::seconds(1)).to_rfc3339(),
    ));
    let bob_lid = bob_ok
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();
    let alice_id_for_return = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let return_bundle = bob_ok
        .create_transfer_bundle(
            MultiTransferRequest::new(
                alice_id_for_return,
                vec![SourceTransfer {
                    local_instance_id: bob_lid,
                    amount_to_send: "50.00".into(),
                }],
            ),
            &stds,
            None,
            Some(pw),
        )
        .unwrap();
    set_mock_time(Some((t0 + Duration::days(430)).to_rfc3339()));
    let err_return = alice
        .receive_bundle(&return_bundle.bundle_bytes, &stds, None, Some(pw), false)
        .expect_err("backdated tx time must not bypass RedeemRequiredForExpiredIssuance");
    assert!(
        matches!(
            err_return,
            Error::Validation(ValidationError::RedeemRequiredForExpiredIssuance { .. })
        ),
        "expected RedeemRequiredForExpiredIssuance, got: {err_return:?}"
    );
}

/// `#8a` (Law 4): `DetachedSignature::validate` rejects future-dated signatures beyond clock grace,
/// and `process_and_attach_signature` rejects `signature_time > voucher.valid_until`.
#[test]
fn law4_08_detached_signature_rejects_future_and_post_expiry_timestamps() {
    let _time_guard = MockTimeGuard;
    let t0 = Utc::now();
    set_mock_time(Some(t0.to_rfc3339()));

    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-08a";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut g1, _) = setup_service_with_profile(&dir.path().join("g1"), &ACTORS.bob, "G1", pw);

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.additional_signatures_range = vec![1, 2];
        s.immutable.issuance.allowed_signature_roles = vec!["guarantor".into()];
        s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P5Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let stds = HashMap::from([(std_def.immutable.identity.uuid.clone(), std_toml.clone())]);

    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "40.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();

    // 1. Signature created 3h in the future -> FutureTimestampRejected on validate().
    set_mock_time(Some((t0 + Duration::hours(3)).to_rfc3339()));
    let future_bytes = g1
        .create_detached_signature_response_bundle(
            &v,
            "guarantor",
            &std_toml,
            None,
            None,
            ContainerConfig::TargetDid(alice_id.clone(), PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .unwrap();
    set_mock_time(Some(t0.to_rfc3339()));
    let err_future = alice
        .process_and_attach_signature(&future_bytes, &stds, None, Some(pw))
        .expect_err("future-dated detached signature must be rejected");
    assert!(
        matches!(
            err_future,
            Error::Validation(ValidationError::FutureTimestampRejected { .. })
        ),
        "expected FutureTimestampRejected, got: {err_future:?}"
    );

    // 2. Signature created after voucher.valid_until -> #15 rejects co-signing expired drafts
    //    AND receiver ingress rejects rogue post-expiry detached containers with InvalidDateLogic.
    set_mock_time(Some((t0 + Duration::days(800)).to_rfc3339()));
    let err_cosign_exp = g1
        .create_detached_signature_response_bundle(
            &v,
            "guarantor",
            &std_toml,
            None,
            None,
            ContainerConfig::TargetDid(alice_id.clone(), PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .expect_err("#15: co-signing already-expired draft must fail");
    assert!(matches!(
        err_cosign_exp,
        Error::VoucherNotActive(VoucherStatus::Expired)
    ));
    let rogue_sig = DetachedSignature::new(human_money_core::models::voucher::VoucherSignature {
        role: "guarantor".to_string(),
        ..Default::default()
    })
    .complete_and_sign(
        &ACTORS.guarantor1.identity,
        None,
        &v.voucher_id,
        &v.transactions[0].t_id,
    )
    .unwrap();
    let rogue_container = SecureContainer::seal(
        &ACTORS.guarantor1.identity,
        &ContainerConfig::TargetDid(alice_id.clone(), PrivacyMode::TrialDecryption),
        human_money_core::services::utils::to_canonical_json(&rogue_sig)
            .unwrap()
            .as_bytes(),
        human_money_core::models::secure_container::PayloadType::DetachedSignature,
    )
    .unwrap();
    let post_expiry_bytes = serde_json::to_vec(&rogue_container).unwrap();
    let err_post_exp = alice
        .process_and_attach_signature(&post_expiry_bytes, &stds, None, Some(pw))
        .expect_err("signature signed after valid_until must be rejected");
    assert!(
        matches!(
            err_post_exp,
            Error::Validation(ValidationError::InvalidDateLogic { .. })
        ),
        "expected InvalidDateLogic for signature_time > valid_until, got: {err_post_exp:?}"
    );

    // Positive control: current-time signature validates and attaches cleanly.
    set_mock_time(Some(t0.to_rfc3339()));
    let ok_bytes = g1
        .create_detached_signature_response_bundle(
            &v,
            "guarantor",
            &std_toml,
            None,
            None,
            ContainerConfig::TargetDid(alice_id, PrivacyMode::TrialDecryption),
            Some(pw),
        )
        .unwrap();
    let container = SecureContainer::from_json_bytes(&ok_bytes).unwrap();
    let payload = container.open(Some(&ACTORS.alice.identity), None).unwrap();
    let det: DetachedSignature = serde_json::from_slice(&payload).unwrap();
    det.validate(&v.transactions[0].t_id)
        .expect("positive control: current-time DetachedSignature must pass validate()");
    alice
        .process_and_attach_signature(&ok_bytes, &stds, None, Some(pw))
        .expect("positive control: valid signature must attach cleanly");
}

/// `#8b` (Law 4): `SignatureAttachPolicy::BackgroundInboxOnlyIncomplete` rejects attaching NEW
/// signatures onto an already-`Active` voucher, while `ManualImport` still permits it.
#[test]
fn law4_08_background_policy_rejects_new_signature_on_active_while_manual_import_allows() {
    let mut fx = setup_active_guarantor_fixture();
    let active_v = fx
        .alice
        .with_wallet(|w| {
            let inst = &w.voucher_store.vouchers[&fx.active_lid];
            assert_eq!(inst.status, VoucherStatus::Active);
            inst.voucher.clone()
        })
        .unwrap();

    let g2_sig = fx
        .g2
        .create_detached_signature_response_bundle(
            &active_v,
            "guarantor",
            &fx.stds[&active_v.voucher_standard.uuid],
            None,
            None,
            ContainerConfig::TargetDid(fx.alice_id.clone(), PrivacyMode::TrialDecryption),
            Some(fx.pw),
        )
        .unwrap();

    let err_bg = fx
        .alice
        .process_and_attach_signature_with_policy_and_companions(
            &g2_sig,
            &fx.stds,
            None,
            Some(fx.pw),
            SignatureAttachPolicy::BackgroundInboxOnlyIncomplete,
            |_, _| Ok(Vec::new()),
        )
        .expect_err("background policy must refuse attaching NEW signature onto Active voucher");
    assert!(
        matches!(err_bg, Error::VoucherNotActive(VoucherStatus::Active)),
        "expected Error::VoucherNotActive(Active) under BackgroundInboxOnlyIncomplete, got: {err_bg:?}"
    );
    let sig_count_bg = fx
        .alice
        .with_wallet(|w| {
            w.voucher_store.vouchers[&fx.active_lid]
                .voucher
                .signatures
                .len()
        })
        .unwrap();
    assert_eq!(sig_count_bg, 2);

    // Positive control: ManualImport attaches G2's optional signature onto uncirculated Active.
    fx.alice
        .process_and_attach_signature_with_policy_and_companions(
            &g2_sig,
            &fx.stds,
            None,
            Some(fx.pw),
            SignatureAttachPolicy::ManualImport,
            |_, _| Ok(Vec::new()),
        )
        .expect("ManualImport must allow attaching optional signature on uncirculated Active");
    let sig_count_manual = fx
        .alice
        .with_wallet(|w| {
            w.voucher_store.vouchers[&fx.active_lid]
                .voucher
                .signatures
                .len()
        })
        .unwrap();
    assert_eq!(sig_count_manual, 3);
}

/// `#8c` (Law 4): `BackgroundInboxOnlyIncomplete` still accepts late `GenesisTicket` delivery
/// carried by an ALREADY-attached signature on an `Active` voucher.
#[test]
fn law4_08_background_policy_allows_late_genesis_ticket_for_already_attached_signature() {
    let mut fx = setup_active_guarantor_fixture();

    let alice_identity = fx
        .alice
        .with_wallet_and_identity(|_, id| id.clone())
        .unwrap();
    let g1_identity = fx.g1.with_wallet_and_identity(|_, id| id.clone()).unwrap();

    let container = SecureContainer::from_json_bytes(&fx.g1_sig_no_ticket).unwrap();
    let payload = container.open(Some(&alice_identity), None).unwrap();
    let mut g1_det: DetachedSignature = serde_json::from_slice(&payload).unwrap();
    g1_det.genesis_tickets = vec![fx.ticket_g1.clone()];

    let sealed = SecureContainer::seal(
        &g1_identity,
        &ContainerConfig::TargetDid(fx.alice_id.clone(), PrivacyMode::TrialDecryption),
        &serde_json::to_vec(&g1_det).unwrap(),
        PayloadType::DetachedSignature,
    )
    .unwrap();
    let late_ticket_bytes = serde_json::to_vec(&sealed).unwrap();

    fx.alice
        .process_and_attach_signature_with_policy_and_companions(
            &late_ticket_bytes,
            &fx.stds,
            None,
            Some(fx.pw),
            SignatureAttachPolicy::BackgroundInboxOnlyIncomplete,
            |_, _| Ok(Vec::new()),
        )
        .expect("late GenesisTicket delivery for already-attached signature must succeed");

    let ticket_count = fx
        .alice
        .with_wallet(|w| {
            w.profile
                .l2_genesis_tickets
                .get(&hex::encode(fx.aid))
                .map_or(0, Vec::len)
        })
        .unwrap();
    assert_eq!(
        ticket_count, 2,
        "late GenesisTicket from G1 must be persisted"
    );
}

/// `#9` (Law 4): `create_profile` checks ALL indexed profiles (including `restore_<uuid>`) for
/// duplicate identities and cleans up unindexed orphaned `restore_*` directories.
#[test]
fn law4_09_create_profile_blocks_restore_folder_duplicate_and_cleans_unindexed_orphans() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-09";
    let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();
    let mut src = AppService::new(&src_dir).unwrap();
    src.create_profile(
        "Alice",
        mnemonic,
        None,
        pw,
        MnemonicLanguage::English,
        "dev-src".into(),
        false,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let backup = src
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    src.logout();

    let dst_dir = dir.path().join("dst");
    fs::create_dir_all(&dst_dir).unwrap();
    let mut dst = AppService::new(&dst_dir).unwrap();
    let restored = dst
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: mnemonic,
                passphrase: None,
                language: MnemonicLanguage::English,
            },
            pw,
            "dev-dst".into(),
        )
        .unwrap();
    assert!(restored.folder_name.starts_with("restore_"));
    dst.logout();

    let err_dup = dst
        .create_profile(
            "Alice Dup",
            mnemonic,
            None,
            pw,
            MnemonicLanguage::English,
            "dev-dst-2".into(),
            false,
            ProfileCreationOrigin::Fresh,
        )
        .expect_err("create_profile must reject duplicate identity living in restore_<uuid>");
    assert!(
        matches!(err_dup, Error::ProfileAlreadyExists(_)),
        "expected ProfileAlreadyExists, got: {err_dup:?}"
    );

    let orphan_dir = dst_dir.join("restore_aborted_orphan");
    fs::create_dir_all(&orphan_dir).unwrap();
    fs::write(orphan_dir.join("junk.bin"), b"partial").unwrap();

    let other_mnemonic = "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo wrong";
    dst.create_profile(
        "Bob Fresh",
        other_mnemonic,
        None,
        pw,
        MnemonicLanguage::English,
        "dev-dst-bob".into(),
        false,
        ProfileCreationOrigin::Fresh,
    )
    .expect("create_profile for distinct identity must succeed");
    assert!(
        !orphan_dir.exists(),
        "unindexed orphaned restore_* directory must be cleaned up"
    );
}

/// `#10a` (Law 4): Pre-commit `profiles.json` failure during `restore_backup` leaves the
/// original sibling profile unlocked and fully usable (single commit point).
#[test]
fn law4_10_pre_commit_profiles_failure_leaves_original_sibling_unlocked() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-10a";
    let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

    let mut app = AppService::new(dir.path()).unwrap();
    app.create_profile(
        "Alice",
        mnemonic,
        None,
        pw,
        MnemonicLanguage::English,
        "dev-orig".into(),
        false,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let orig_folder = app.list_profiles().unwrap()[0].folder_name.clone();
    let backup = app
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    app.logout();

    inject_write_fault_once("profiles.json");
    let err = app
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: mnemonic,
                passphrase: None,
                language: MnemonicLanguage::English,
            },
            "new-pw-123",
            "dev-new".into(),
        )
        .expect_err("injected profiles.json failure must abort restore_backup");
    assert!(
        matches!(err, Error::Storage(StorageError::Io(_))),
        "expected StorageError::Io, got: {err:?}"
    );

    app.login(&orig_folder, pw, false, "dev-orig".into())
        .expect(
            "original sibling must stay unlocked when restore fails before profiles.json commit",
        );
}

/// `#10b` (Law 4): If a crash occurs AFTER `profiles.json` commit BEFORE the older sibling's
/// seal is locked, both `login` and `login_with_secondary` on the older sibling MUST fail closed
/// with `Error::WalletSupersededByHandover`.
#[test]
fn law4_10_superseded_unlocked_sibling_fails_closed_on_password_and_secondary_login() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-10b";
    let pin = "123456";
    let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

    let mut app = AppService::new(dir.path()).unwrap();
    app.create_profile(
        "Alice",
        mnemonic,
        None,
        pw,
        MnemonicLanguage::English,
        "dev-a".into(),
        false,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let orig_folder = app.list_profiles().unwrap()[0].folder_name.clone();
    app.enable_secondary_auth(pw, pin, SecondaryScope::DailyPay)
        .unwrap();

    let orig_dir = dir.path().join(&orig_folder);
    let saved_seal = fs::read(orig_dir.join("seal.enc")).unwrap();
    let saved_integrity = fs::read(orig_dir.join("storage_integrity.json")).unwrap();
    let saved_secondary = fs::read(orig_dir.join(".secondary_auth.json")).unwrap();

    let backup = app
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    app.logout();

    let restored = app
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: mnemonic,
                passphrase: None,
                language: MnemonicLanguage::English,
            },
            pw,
            "dev-b".into(),
        )
        .unwrap();
    assert_ne!(restored.folder_name, orig_folder);
    app.logout();

    // Simulate crash window: older sibling still unlocked while newer epoch-2 sibling is in profiles.json.
    fs::write(orig_dir.join("seal.enc"), &saved_seal).unwrap();
    fs::write(orig_dir.join("storage_integrity.json"), &saved_integrity).unwrap();
    fs::write(orig_dir.join(".secondary_auth.json"), &saved_secondary).unwrap();

    let err_pw = app
        .login(&orig_folder, pw, false, "dev-a".into())
        .expect_err("older unlocked sibling must fail closed on password login");
    assert!(
        matches!(err_pw, Error::WalletSupersededByHandover { .. }),
        "expected WalletSupersededByHandover on login, got: {err_pw:?}"
    );

    let err_sec = app
        .login_with_secondary(&orig_folder, pin, false, "dev-a".into())
        .expect_err("older unlocked sibling must fail closed on secondary login");
    assert!(
        matches!(err_sec, Error::WalletSupersededByHandover { .. }),
        "expected WalletSupersededByHandover on login_with_secondary, got: {err_sec:?}"
    );

    app.login(&restored.folder_name, pw, false, "dev-b".into())
        .expect("positive control: newer restored sibling must log in cleanly");
}

/// `#11` (Law 4): Conservative `cleanup_now = min(now, last_seal_timestamp)` deletes ZERO valid
/// items on a forward clock jump (< 5Y), sets `is_clock_drift_detected() == true` on a backward
/// clock jump with ZERO deletions, and prunes normally once real commits advance `last_seal_timestamp`.
#[test]
fn law4_11_conservative_cleanup_protects_on_forward_and_backward_clock_jumps() {
    let _time_guard = MockTimeGuard;
    let t0 = Utc::now();
    set_mock_time(Some(t0.to_rfc3339()));

    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-11";
    let (mut alice, folder) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P5Y".into()];
        s.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        s.immutable.issuance.round_up_validity_to = None;
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let v = alice
        .create_new_voucher(
            &std_toml,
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
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .values()
                .find(|i| i.voucher.voucher_id == v.voucher_id)
                .unwrap()
                .local_instance_id
                .clone()
        })
        .unwrap();
    let dev_id = alice.with_wallet(|w| w.local_instance_id.clone()).unwrap();
    let profile_dir = dir.path().join("alice").join(&folder.folder_name);
    alice.logout();
    {
        let mut storage = FileStorage::new(&profile_dir);
        let auth = AuthMethod::Password(pw);
        let (mut w, id) = Wallet::load(&storage, &auth, dev_id.clone()).unwrap();
        w.voucher_store.vouchers.get_mut(&lid).unwrap().status = VoucherStatus::Archived;
        w.save(&mut storage, &id, &auth).unwrap();
        human_money_core::storage::seal_service::SealService::persist_seal_for_wallet_state(
            &mut storage,
            &id,
            &auth,
            &w,
        )
        .unwrap();
        let seal_rec = storage.load_seal(&auth).unwrap().unwrap();
        let hashes = storage.get_all_item_hashes().unwrap();
        let integ = StorageIntegrityRecord::create_record(&id, &seal_rec.seal, hashes).unwrap();
        storage.save_integrity(&integ).unwrap();
    }

    // 1. Forward jump +4Y (< 5Y drift threshold, > 2Y validity + 1Y archive grace):
    //    cleanup_now clamps to t0 -> ZERO deletions!
    set_mock_time(Some((t0 + Duration::days(365 * 4)).to_rfc3339()));
    let mut svc_fwd = AppService::new(&dir.path().join("alice")).unwrap();
    svc_fwd
        .login(&folder.folder_name, pw, true, dev_id.clone())
        .unwrap();
    assert!(
        svc_fwd
            .with_wallet(|w| w.voucher_store.vouchers.contains_key(&lid))
            .unwrap(),
        "forward clock jump (+4Y) must NOT purge archived voucher"
    );
    svc_fwd.logout();

    // 2. Mid-session backward jump (-10m AFTER a clean login where clock_drift_detected == false):
    //    `run_storage_cleanup` MUST detect `now < seal_ts`, flip `is_clock_drift_detected()`, and purge ZERO items!
    set_mock_time(Some(t0.to_rfc3339()));
    let mut svc_mid = AppService::new(&dir.path().join("alice")).unwrap();
    svc_mid
        .login(&folder.folder_name, pw, false, dev_id.clone())
        .unwrap();
    assert!(!svc_mid.is_clock_drift_detected());
    set_mock_time(Some((t0 - Duration::minutes(10)).to_rfc3339()));
    let report = svc_mid.run_storage_cleanup(Some(pw)).unwrap();
    assert_eq!(report.archived_items_removed, 0);
    // Even after restoring the clock to `t0`, drift observed during cleanup stays latched!
    set_mock_time(Some(t0.to_rfc3339()));
    assert!(
        svc_mid.is_clock_drift_detected(),
        "mid-session backward clock jump during cleanup must flip is_clock_drift_detected()"
    );
    assert!(
        svc_mid
            .with_wallet(|w| w.voucher_store.vouchers.contains_key(&lid))
            .unwrap()
    );
    svc_mid.logout();

    // 3. Exact boundary `now == seal_ts`: once seal advances to t0 + 4Y (exact whole second),
    //    `now == seal_ts` MUST NOT trigger drift and genuinely expired archived voucher prunes!
    let t_future_secs = (t0 + Duration::days(365 * 4)).timestamp();
    let t_future = chrono::DateTime::<Utc>::from_timestamp(t_future_secs, 0).unwrap();
    set_mock_time(Some(
        t_future.to_rfc3339_opts(chrono::SecondsFormat::Secs, true),
    ));
    {
        let mut storage = FileStorage::new(&profile_dir);
        let auth = AuthMethod::Password(pw);
        let (_w, id) = Wallet::load(&storage, &auth, dev_id.clone()).unwrap();
        let mut record = storage.load_seal(&auth).unwrap().unwrap();
        let mut payload = record.seal.payload.clone();
        payload.timestamp = t_future.to_rfc3339_opts(chrono::SecondsFormat::Secs, true);
        let canonical = human_money_core::services::utils::to_canonical_json(&payload).unwrap();
        let digest = human_money_core::services::crypto::get_hash(canonical.as_bytes());
        let sig = human_money_core::services::crypto::sign_ed25519_domain(
            &id.signing_key,
            human_money_core::services::crypto::SIG_DOMAIN_SEAL,
            digest.as_bytes(),
        );
        let resigned = WalletSeal {
            payload,
            signature: bs58::encode(sig.to_bytes()).into_string(),
        };
        record.seal = resigned.clone();
        record.recent_seals.clear();
        record.push_seal(resigned.clone());
        storage.save_seal(&auth, &record).unwrap();
        let hashes = storage.get_all_item_hashes().unwrap();
        let integ = StorageIntegrityRecord::create_record(&id, &resigned, hashes).unwrap();
        storage.save_integrity(&integ).unwrap();
    }
    let mut svc_ok = AppService::new(&dir.path().join("alice")).unwrap();
    svc_ok.login(&folder.folder_name, pw, true, dev_id).unwrap();
    assert!(!svc_ok.is_clock_drift_detected());
    assert!(
        !svc_ok
            .with_wallet(|w| w.voucher_store.vouchers.contains_key(&lid))
            .unwrap(),
        "positive control: genuinely expired archived voucher must prune once seal advances"
    );
}

/// `#11b` (Law 4): Freshly created profiles (`create_profile`) immediately populate
/// `last_seal_timestamp` so mid-session backward clock drift is detected before any re-login.
#[test]
fn law4_11_create_profile_populates_last_seal_timestamp_immediately() {
    let _time_guard = MockTimeGuard;
    let t0 = Utc::now();
    set_mock_time(Some(t0.to_rfc3339()));

    let dir = tempfile::tempdir().unwrap();
    let (alice, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", "pw-law4-11b");
    assert!(!alice.is_clock_drift_detected());

    set_mock_time(Some((t0 - Duration::minutes(10)).to_rfc3339()));
    assert!(
        alice.is_clock_drift_detected(),
        "freshly created profile must detect backward clock jump without requiring a re-login"
    );
}

/// `#17` (Law 4): `change_password` and `reset_local_password_with_mnemonic` rotate
/// `password_kdf_salt`, cryptographically invalidating backed-up `.secondary_auth.json` files
/// via HKDF wrap-key derivation.
#[test]
fn law4_17_password_change_and_reset_cryptographically_invalidate_quick_pin() {
    let dir = tempfile::tempdir().unwrap();
    let pw1 = "pw-initial-1";
    let pw2 = "pw-changed-2";
    let pw3 = "pw-reset-3";
    let pin = "654321";
    let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

    let mut app = AppService::new(dir.path()).unwrap();
    app.create_profile(
        "Alice",
        mnemonic,
        None,
        pw1,
        MnemonicLanguage::English,
        "dev-17".into(),
        false,
        ProfileCreationOrigin::Fresh,
    )
    .unwrap();
    let folder = app.list_profiles().unwrap()[0].folder_name.clone();
    let sec_file_path = dir.path().join(&folder).join(".secondary_auth.json");

    // Positive control BEFORE password change: Quick-PIN works.
    app.enable_secondary_auth(pw1, pin, SecondaryScope::DailyPay)
        .unwrap();
    let stolen_sec_file = fs::read(&sec_file_path).unwrap();
    app.logout();
    app.login_with_secondary(&folder, pin, false, "dev-17".into())
        .expect("positive control: Quick-PIN works before password change");
    app.logout();

    // 1. Run `change_password` -> wipes `.secondary_auth.json` AND rotates `password_kdf_salt`.
    app.login(&folder, pw1, false, "dev-17".into()).unwrap();
    app.change_password(pw1, pw2).unwrap();
    assert!(!sec_file_path.exists());
    app.logout();

    // Attack: restore stolen `.secondary_auth.json` -> MUST still fail cryptographically!
    fs::write(&sec_file_path, &stolen_sec_file).unwrap();
    let err_change = app
        .login_with_secondary(&folder, pin, false, "dev-17".into())
        .expect_err(
            "restored .secondary_auth.json must fail cryptographically after change_password",
        );
    assert!(
        matches!(
            err_change,
            Error::Storage(human_money_core::StorageError::AuthenticationFailed)
        ),
        "expected StorageError::AuthenticationFailed after change_password, got: {err_change:?}"
    );

    // 2. Re-enable Quick-PIN under `pw2`, steal new file, then run `reset_local_password_with_mnemonic`.
    fs::remove_file(&sec_file_path).unwrap();
    app.login(&folder, pw2, false, "dev-17".into()).unwrap();
    app.enable_secondary_auth(pw2, pin, SecondaryScope::DailyPay)
        .unwrap();
    let stolen_sec_file_2 = fs::read(&sec_file_path).unwrap();
    app.logout();

    app.reset_local_password_with_mnemonic(
        &folder,
        mnemonic,
        None,
        pw3,
        MnemonicLanguage::English,
        "dev-17".into(),
        None,
    )
    .unwrap();
    app.logout();

    fs::write(&sec_file_path, &stolen_sec_file_2).unwrap();
    let err_reset = app
        .login_with_secondary(&folder, pin, false, "dev-17".into())
        .expect_err(
            "restored .secondary_auth.json must fail cryptographically after reset_password",
        );
    assert!(
        matches!(
            err_reset,
            Error::Storage(human_money_core::StorageError::AuthenticationFailed)
        ),
        "expected StorageError::AuthenticationFailed after reset_password, got: {err_reset:?}"
    );
}

/// `#20a` (Law 4): `min_transfer_amount` is enforced at voucher creation AND during structure
/// validation so unspendable dust vouchers can never be minted or accepted.
#[test]
fn law4_20_min_transfer_amount_enforced_at_creation_and_structure_validation() {
    let dir = tempfile::tempdir().unwrap();
    let pw = "pw-law4-20a";
    let (mut alice, _) =
        setup_service_with_profile(&dir.path().join("alice"), &ACTORS.alice, "Alice", pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.features.min_transfer_amount = Some("5.00".into());
    });
    let std_toml = toml::to_string(&std_def).unwrap();
    let (verified_std, _) = VoucherStandardDefinition::from_toml(&std_toml).unwrap();

    let err_dust = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "4.99".into(),
                    ..Default::default()
                },
                ..Default::default()
            },
            Some(pw),
        )
        .expect_err("minting voucher below min_transfer_amount must be rejected");
    assert!(
        matches!(
            err_dust,
            Error::Validation(ValidationError::MinTransferAmountViolated { .. })
        ),
        "expected MinTransferAmountViolated, got: {err_dust:?}"
    );

    let mut valid_v = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "5.00".into(),
                    ..Default::default()
                },
                ..Default::default()
            },
            Some(pw),
        )
        .expect("positive control: exact min_transfer_amount (5.00) must succeed");
    validate_voucher_structure(&valid_v, &verified_std)
        .expect("valid 5.00 voucher must pass structure validation");

    valid_v.nominal_value.amount = "4.99".into();
    let mut to_hash = valid_v.clone();
    to_hash.voucher_id = String::new();
    to_hash.transactions.clear();
    to_hash.signatures.clear();
    valid_v.voucher_id =
        human_money_core::crypto::get_hash(human_money_core::to_canonical_json(&to_hash).unwrap());
    let err_val = validate_voucher_structure(&valid_v, &verified_std)
        .expect_err("validate_voucher_structure must reject nominal_value < min_transfer_amount");
    assert!(
        matches!(
            err_val,
            Error::Validation(ValidationError::MinTransferAmountViolated { .. })
        ),
        "expected MinTransferAmountViolated on structure validation, got: {err_val:?}"
    );
}

/// `#20b` (Law 4): Own time-firewall (`is_eigen` inside `issuance_minimum_validity_duration`)
/// excludes Alice's own voucher from BOTH balance aggregation AND coin selection in lockstep,
/// while leaving a foreign voucher spendable in both.
#[test]
fn law4_20_own_time_firewall_parity_between_balance_and_coin_selection() {
    let _time_guard = MockTimeGuard;
    let t0 = Utc::now();
    set_mock_time(Some(t0.to_rfc3339()));

    let fx = setup_own_and_foreign_firewall_fixture();
    // Advance clock +1s past Bob's strictly monotonic transfer timestamp (`t0 + 1ms`).
    set_mock_time(Some((t0 + Duration::seconds(1)).to_rfc3339()));

    let (bal_t0, ranked_t0) = fx
        .alice
        .with_wallet_and_identity(|w, id| {
            let bal = w.get_total_balance_by_currency_with_rules(id, Some(&fx.rules));
            let ranked = rank_vouchers_with_rules(
                w,
                id,
                dec!(10),
                Some(&fx.std_uuid),
                None,
                &ACTORS.charlie.user_id,
                None,
                Some(&fx.rules),
                None,
            );
            (bal, ranked)
        })
        .unwrap();
    assert_eq!(
        Decimal::from_str(&bal_t0[0].total_amount).unwrap(),
        dec!(70)
    );
    assert_eq!(ranked_t0.len(), 2);

    // Advance 14 months (~10 months left < 1Y firewall): own 30 excluded, foreign 40 stays spendable.
    set_mock_time(Some((t0 + Duration::days(430)).to_rfc3339()));
    let (bal_fw, ranked_fw) = fx
        .alice
        .with_wallet_and_identity(|w, id| {
            let bal = w.get_total_balance_by_currency_with_rules(id, Some(&fx.rules));
            let ranked = rank_vouchers_with_rules(
                w,
                id,
                dec!(10),
                Some(&fx.std_uuid),
                None,
                &ACTORS.charlie.user_id,
                None,
                Some(&fx.rules),
                None,
            );
            (bal, ranked)
        })
        .unwrap();
    assert_eq!(
        Decimal::from_str(&bal_fw[0].total_amount).unwrap(),
        dec!(40)
    );
    assert_eq!(ranked_fw.len(), 1);
    assert_eq!(ranked_fw[0].local_instance_id, fx.lid_foreign);
}

/// `#20c` (Law 4): Unparseable `last_tx.t_time` fails closed across balance aggregation,
/// coin selection, AND transfer execution (`check_voucher_not_locked_until`).
#[test]
fn law4_20_unparseable_last_tx_time_fails_closed_across_balance_selection_and_transfer() {
    let mut fx = setup_own_and_foreign_firewall_fixture();
    fx.alice.logout();

    let storage = FileStorage::new(&fx.alice_profile_dir);
    let auth = AuthMethod::Password(fx.pw);
    let (mut wallet, identity) = Wallet::load(&storage, &auth, fx.alice_dev_id).unwrap();

    // Corrupt `last_tx.t_time` on foreign voucher to unparseable garbage.
    wallet
        .voucher_store
        .vouchers
        .get_mut(&fx.lid_foreign)
        .unwrap()
        .voucher
        .transactions
        .last_mut()
        .unwrap()
        .t_time = "not-a-timestamp".into();

    let now = Utc::now();
    assert!(
        wallet
            .evaluate_voucher_spendability(
                &fx.lid_foreign,
                &wallet.voucher_store.vouchers[&fx.lid_foreign],
                &identity,
                Some(&ACTORS.charlie.user_id),
                fx.rules.get(&fx.std_uuid),
                now,
            )
            .is_none(),
        "evaluate_voucher_spendability must fail closed on unparseable last_tx.t_time"
    );

    let ranked = rank_vouchers_with_rules(
        &wallet,
        &identity,
        dec!(10),
        Some(&fx.std_uuid),
        None,
        &ACTORS.charlie.user_id,
        None,
        Some(&fx.rules),
        None,
    );
    assert!(
        ranked.iter().all(|r| r.local_instance_id != fx.lid_foreign),
        "coin selection must exclude voucher with unparseable last_tx.t_time"
    );

    let std_defs: HashMap<String, VoucherStandardDefinition> = fx
        .stds
        .iter()
        .map(|(k, v)| {
            (
                k.clone(),
                VoucherStandardDefinition::from_toml(v).unwrap().0,
            )
        })
        .collect();
    let err_send = wallet
        .execute_multi_transfer_and_bundle(
            &identity,
            &std_defs,
            MultiTransferRequest::new(
                ACTORS.charlie.user_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: fx.lid_foreign,
                    amount_to_send: "10.00".into(),
                }],
            ),
            None,
        )
        .expect_err("transfer execution must fail closed on unparseable last_tx.t_time");
    assert!(
        matches!(
            err_send,
            Error::Validation(ValidationError::InvalidTimeOrder { .. })
        ),
        "expected InvalidTimeOrder on unparseable last_tx.t_time, got: {err_send:?}"
    );
}
