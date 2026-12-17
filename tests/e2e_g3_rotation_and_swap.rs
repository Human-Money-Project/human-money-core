//! Gate G3 live end-to-end tests against real `humoco-sync-server` child processes (`Phase B`):
//! 1. Committee outage rotation without QC lock loss + `409 epoch_frozen` on retired server.
//! 2. Pre-proposal freeze TTL expiry (no DoS) + crash/resume across `propose`, `import`, and `commit`.
//! 3. Malicious creator blocked from replacing guarantor seat + shrink flags `reduced_guarantor_protection`.
//! 4. Compromised creator key rotation stopped by guarantor `MigrationVeto` during timelock.
//! 5. Guarantor 30-day inactivity takeover & `CreatorHeartbeat` reset guard.
//! 6. Total quorum death -> offline partial `Tx_claim`, pragmatic L1 return & SST V4 exposure.
//! 7. Long-term "drawer find" across 3 rotations (`Rev 1 -> Rev 2 -> Rev 3 -> Rev 4`) reaching Green `Confirmed`.

use std::collections::HashMap;
use std::path::Path;

use human_money_core::MnemonicLanguage;
use human_money_core::app_service::AppService;
use human_money_core::models::backup::{
    BackupDiff, BackupProtection, BackupRestoreCredentials, RestoreOutcome,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::test_utils::{self, ACTORS, REGULAR_TEST_STANDARD, TestUser};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use tempfile::TempDir;

fn freetaler_map() -> HashMap<String, String> {
    let toml = human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML.clone();
    let mut map = HashMap::new();
    map.insert(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        toml,
    );
    map
}

fn restore_wallet_from_diff(
    root: &Path,
    subdir: &str,
    diff: &BackupDiff,
    actor: &TestUser,
    new_pw: &str,
    device_id: &str,
) -> (AppService, RestoreOutcome) {
    let mut svc = AppService::new(&root.join(subdir)).unwrap();
    let outcome = svc
        .restore_backup(
            &diff.encrypted_manifest_bytes,
            &diff.put_blobs,
            BackupRestoreCredentials::Mnemonic {
                phrase: &actor.mnemonic,
                passphrase: actor.passphrase,
                language: MnemonicLanguage::English,
            },
            new_pw,
            device_id.into(),
        )
        .unwrap();
    svc.login(&outcome.folder_name, new_pw, false, device_id.into())
        .unwrap();
    for id in &outcome.voucher_ids_to_check {
        assert_eq!(
            svc.with_wallet(|w| w.get_voucher_instance(id).unwrap().status.clone())
                .unwrap(),
            human_money_core::wallet::instance::VoucherStatus::PendingReconciliation {
                has_l2_anchor: true,
                restore_status: human_money_core::wallet::instance::PendingRestoreStatus::Active,
            }
        );
        svc.confirm_restored_voucher_unspent(id, Some(new_pw))
            .unwrap();
    }
    (svc, outcome)
}

fn find_local_id(svc: &mut AppService, voucher_id: &str) -> String {
    svc.with_wallet(|w| {
        w.voucher_store
            .vouchers
            .iter()
            .find(|(_, v)| {
                v.voucher.voucher_id == voucher_id
                    && matches!(
                        v.status,
                        human_money_core::wallet::instance::VoucherStatus::Active
                    )
            })
            .map(|(k, _)| k.clone())
            .unwrap()
    })
    .unwrap()
}

fn make_transfer_bundle(
    sender: &mut AppService,
    local_id: &str,
    recipient_did: &str,
    amount: &str,
    standards: &HashMap<String, String>,
    pw: &str,
) -> Vec<u8> {
    sender
        .create_transfer_bundle(
            MultiTransferRequest {
                recipient_id: recipient_did.to_string(),
                sources: vec![SourceTransfer {
                    local_instance_id: local_id.to_string(),
                    amount_to_send: amount.to_string(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
                allow_known_offender_recipient: false,
            },
            standards,
            None,
            Some(pw),
        )
        .unwrap()
        .bundle_bytes
}

fn issue_anchored_voucher(
    issuer: &mut AppService,
    anchor_id: [u8; 32],
    amount: &str,
    standards: &HashMap<String, String>,
    pw: &str,
) -> String {
    let issuer_id = issuer.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let voucher = issuer
        .create_new_voucher(
            standards.values().next().unwrap(),
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(issuer_id),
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
    voucher.voucher_id
}

fn transfer_and_receive(
    sender: &mut AppService,
    recipient: &mut AppService,
    voucher_id: &str,
    amount: &str,
    standards: &HashMap<String, String>,
    pw: &str,
) {
    let recipient_did = recipient
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let local_id = find_local_id(sender, voucher_id);
    let bundle = make_transfer_bundle(sender, &local_id, &recipient_did, amount, standards, pw);
    recipient
        .receive_bundle(&bundle, standards, None, Some(pw), false)
        .unwrap();
}

fn attach_guarantor(
    issuer: &mut AppService,
    guarantor: &mut AppService,
    voucher_id: &str,
    standards: &HashMap<String, String>,
    pw: &str,
) {
    let issuer_id = issuer.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let guarantor_id = guarantor
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let local_id = find_local_id(issuer, voucher_id);
    let sig_req = issuer
        .create_signing_request_bundle(
            &local_id,
            human_money_core::models::secure_container::ContainerConfig::TargetDid(
                guarantor_id,
                human_money_core::models::secure_container::PrivacyMode::TrialDecryption,
            ),
            None,
            Some(pw),
        )
        .unwrap();
    let opened_req = guarantor
        .open_voucher_signing_request(&sig_req, Some(pw))
        .unwrap();
    let detached = guarantor
        .create_detached_signature_response_bundle(
            &opened_req.voucher,
            "guarantor",
            &standards[&opened_req.voucher.voucher_standard.uuid],
            None,
            None,
            human_money_core::models::secure_container::ContainerConfig::TargetDid(
                issuer_id,
                human_money_core::models::secure_container::PrivacyMode::TrialDecryption,
            ),
            Some(pw),
        )
        .unwrap();
    issuer
        .process_and_attach_signature(&detached, standards, None, Some(pw))
        .unwrap();
}

#[allow(clippy::too_many_arguments)]
fn verify_dead_anchor_partial_claim_and_return(
    alice: &mut AppService,
    bob_g: &mut AppService,
    charlie: &mut AppService,
    david: &mut AppService,
    dead_anchor: [u8; 32],
    standards: &HashMap<String, String>,
    pw: &str,
) -> (VoucherStatus, Option<[u8; 32]>) {
    let ft_toml = standards.values().next().unwrap().clone();
    let bob_id = bob_g.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let clean_vid = issue_anchored_voucher(alice, dead_anchor, "80.00", standards, pw);
    attach_guarantor(alice, bob_g, &clean_vid, standards, pw);

    transfer_and_receive(alice, charlie, &clean_vid, "80.00", standards, pw);

    // Partial Tx_claim test (30.00 claimed at Bob guarantor -> change stays 50.00!)
    let claim_c_local = find_local_id(charlie, &clean_vid);
    let (claim_partial, _) = charlie
        .create_guarantor_claim_bundle(
            &claim_c_local,
            &bob_id,
            "30.00",
            &ft_toml,
            Some(true),
            Some("Partial G3 claim".into()),
            human_money_core::L2TransferMode::Offline,
            None,
            Some(pw),
        )
        .unwrap();
    bob_g
        .receive_bundle(
            &claim_partial.bundle_bytes,
            standards,
            None,
            Some(pw),
            false,
        )
        .unwrap();

    // Remaining 50.00 Charlie -> David (depth 2), then David returns to creator Alice offline.
    transfer_and_receive(charlie, david, &clean_vid, "50.00", standards, pw);
    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let local_d = find_local_id(david, &clean_vid);
    let b_da = make_transfer_bundle(david, &local_d, &alice_id, "50.00", standards, pw);
    let recv_back = alice
        .receive_bundle(&b_da, standards, None, Some(pw), false)
        .unwrap();
    assert_eq!(recv_back.involved_vouchers.len(), 1);
    alice
        .with_wallet(|w| {
            let inst = &w.voucher_store.vouchers[&recv_back.involved_vouchers[0]];
            (inst.status.clone(), inst.voucher.layer2_anchor)
        })
        .unwrap()
}

#[allow(clippy::too_many_arguments)]
fn verify_dead_anchor_fraud_sst_exposure(
    root: &Path,
    alice: &mut AppService,
    charlie: &mut AppService,
    david: &mut AppService,
    eve: &mut AppService,
    dead_anchor: [u8; 32],
    standards: &HashMap<String, String>,
    pw: &str,
) -> (usize, bool) {
    let eve_id = eve.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let charlie_id = charlie
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let david_id = david.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let fraud_vid = issue_anchored_voucher(alice, dead_anchor, "100.00", standards, pw);
    transfer_and_receive(alice, eve, &fraud_vid, "100.00", standards, pw);

    let eve_pre_spend = eve
        .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
        .unwrap();
    let eve_f_local = find_local_id(eve, &fraud_vid);
    let f_ec = make_transfer_bundle(eve, &eve_f_local, &charlie_id, "100.00", standards, pw);
    let (mut eve_clone, _) = restore_wallet_from_diff(
        root,
        "e_clone",
        &eve_pre_spend,
        &ACTORS.reporter,
        pw,
        "eve-clone-dev",
    );
    let f_ed = make_transfer_bundle(
        &mut eve_clone,
        &eve_f_local,
        &david_id,
        "100.00",
        standards,
        pw,
    );
    charlie
        .receive_bundle(&f_ec, standards, None, Some(pw), false)
        .unwrap();
    david
        .receive_bundle(&f_ed, standards, None, Some(pw), false)
        .unwrap();

    transfer_and_receive(charlie, alice, &fraud_vid, "100.00", standards, pw);
    transfer_and_receive(david, alice, &fraud_vid, "100.00", standards, pw);

    let conflicts = alice.list_conflicts().unwrap();
    let eve_pk = human_money_core::services::crypto::get_pubkey_from_user_id(&eve_id)
        .unwrap()
        .to_bytes();
    let exposed_eve = alice
        .with_wallet(|w| {
            w.proof_store.proofs.values().any(|entry| {
                human_money_core::services::crypto::get_pubkey_from_user_id(
                    &entry.proof.offender_id,
                )
                .ok()
                .is_some_and(|k| k.to_bytes() == eve_pk)
            })
        })
        .unwrap();
    (conflicts.len(), exposed_eve)
}

#[tokio::test]
async fn g3_06_offline_dead_anchor_partial_claim_return_and_sst_v4_exposure() {
    human_money_core::set_signature_bypass(false);
    let dir = TempDir::new().unwrap();
    let pw = "pw";

    let (mut alice, _) =
        test_utils::setup_service_with_profile(&dir.path().join("a"), &ACTORS.alice, "Alice", pw);
    let (mut bob_g, _) =
        test_utils::setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "BobGuar", pw);
    let (mut charlie, _) = test_utils::setup_service_with_profile(
        &dir.path().join("c"),
        &ACTORS.charlie,
        "Charlie",
        pw,
    );
    let (mut david, _) =
        test_utils::setup_service_with_profile(&dir.path().join("d"), &ACTORS.david, "David", pw);
    let (mut eve, _) =
        test_utils::setup_service_with_profile(&dir.path().join("e"), &ACTORS.reporter, "Eve", pw);

    let standards = freetaler_map();
    let dead_anchor = [0xD0u8; 32];

    // Part A: Partial Tx_claim at guarantor + pragmatic offline L1 return of dead-anchor voucher!
    let (ret_status, ret_anchor) = verify_dead_anchor_partial_claim_and_return(
        &mut alice,
        &mut bob_g,
        &mut charlie,
        &mut david,
        dead_anchor,
        &standards,
        pw,
    );
    assert_eq!(ret_status, VoucherStatus::Active);
    assert_eq!(ret_anchor, Some(dead_anchor));

    // Part B: Double-spending fraud voucher -> pragmatic L1 return exposes offender via SST V4!
    let (conflict_count, exposed_eve) = verify_dead_anchor_fraud_sst_exposure(
        dir.path(),
        &mut alice,
        &mut charlie,
        &mut david,
        &mut eve,
        dead_anchor,
        &standards,
        pw,
    );
    assert!(
        conflict_count > 0,
        "SST V4 must expose ProofOfDoubleSpend when conflicted dead-anchor branches return to creator"
    );
    assert!(exposed_eve, "SST V4 must identify double-spender Eve");
}
