// tests/wallet_api/voucher_states.rs
// cargo test --test wallet_api_tests wallet_api::voucher_states
//!
//! Tests the behavior of vouchers in various states,
//! especially restrictions for Quarantine.

use human_money_core::error::ValidationError;
use human_money_core::models::secure_container::{ContainerConfig, PrivacyMode};
use human_money_core::test_utils::{
    ACTORS, MINUTO_STANDARD, add_voucher_to_wallet, setup_in_memory_wallet,
};
use human_money_core::{VoucherCoreError, VoucherStatus};

#[test]
fn test_quarantined_voucher_behavior() {
    let alice = &ACTORS.alice;
    let mut wallet = setup_in_memory_wallet(alice);
    let (standard, _) = (&MINUTO_STANDARD.0, &MINUTO_STANDARD.1);
    let local_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, true).unwrap();

    // Manually set instance to Quarantined
    let instance = wallet.voucher_store.vouchers.get_mut(&local_id).unwrap();
    instance.status = VoucherStatus::Quarantined {
        reason: "Test".to_string(),
        conflict_tx_id: None,
    };

    // 1. Test execute_multi_transfer_and_bundle
    let request = human_money_core::wallet::MultiTransferRequest {
        recipient_id: ACTORS.bob.user_id.clone(),
        sources: vec![human_money_core::wallet::SourceTransfer {
            local_instance_id: local_id.clone(),
            amount_to_send: "50".to_string(),
        }],
        notes: None,
        sender_profile_name: None,
        use_privacy_mode: None,
        wot_sync_json: None,
        contact_card_json: None,
        allow_known_offender_recipient: false,
    };
    let mut standards_map = std::collections::HashMap::new();
    standards_map.insert(standard.immutable.identity.uuid.clone(), standard.clone());
    let transfer_result =
        wallet.execute_multi_transfer_and_bundle(alice, &standards_map, request, None);
    assert!(
        matches!(
            transfer_result,
            Err(VoucherCoreError::VoucherNotActive(
                VoucherStatus::Quarantined { .. }
            ))
        ),
        "create_transfer should fail for a quarantined voucher"
    );

    // 2. Test create_signing_request
    let signing_request_result = wallet.create_signing_request(
        alice,
        &local_id,
        ContainerConfig::TargetDid(
            ACTORS.guarantor1.user_id.clone(),
            PrivacyMode::TrialDecryption,
        ),
        None,
    );
    assert!(
        matches!(
            signing_request_result,
            Err(VoucherCoreError::VoucherNotActive(
                VoucherStatus::Quarantined { .. }
            ))
        ),
        "create_signing_request should fail for a quarantined voucher"
    );
}

#[test]
fn test_delete_incomplete_voucher() {
    let alice = &ACTORS.alice;
    let bob = &ACTORS.bob;
    let mut wallet = setup_in_memory_wallet(alice);
    let (standard, _) = (&MINUTO_STANDARD.0, &MINUTO_STANDARD.1);

    // 1. Create incomplete voucher (without guarantors)
    let incomplete_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, false).unwrap();
    assert!(matches!(
        wallet.voucher_store.vouchers[&incomplete_id].status,
        VoucherStatus::Incomplete { .. }
    ));

    // 2. Foreign user cannot delete it
    let foreign_del = wallet.delete_incomplete_voucher(&incomplete_id, &bob.user_id);
    assert!(
        matches!(
            foreign_del,
            Err(VoucherCoreError::Validation(ValidationError::InvalidTransaction(ref msg)))
                if msg.contains("Cannot delete circulating, endorsed, quarantined, or foreign voucher")
        ),
        "Foreign user must not be allowed to delete voucher, got: {foreign_del:?}"
    );
    assert!(wallet.voucher_store.vouchers.contains_key(&incomplete_id));

    // 3. Create unspent single-`init` active voucher (#7) - creator CAN clean up unused drafts,
    //    while circulating/endorsed/foreign vouchers remain undeletable.
    let active_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, true).unwrap();
    let endorsed_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, false).unwrap();
    wallet.update_voucher_status(
        &endorsed_id,
        VoucherStatus::Endorsed {
            role: "guarantor".to_string(),
        },
    );
    let endorsed_del = wallet.delete_incomplete_voucher(&endorsed_id, &alice.user_id);
    assert!(
        matches!(
            endorsed_del,
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(_)
            ))
        ),
        "Endorsed voucher must not be allowed to be deleted, got: {endorsed_del:?}"
    );
    assert!(wallet.voucher_store.vouchers.contains_key(&endorsed_id));
    wallet
        .delete_incomplete_voucher(&active_id, &alice.user_id)
        .expect("#7: unspent single-init creator Active voucher must be deletable");
    assert!(!wallet.voucher_store.vouchers.contains_key(&active_id));

    // 4. Non-existent voucher cannot be deleted
    let non_existent_del = wallet.delete_incomplete_voucher("non-existent-id", &alice.user_id);
    assert!(
        matches!(
            non_existent_del,
            Err(VoucherCoreError::Validation(ValidationError::InvalidTransaction(ref msg)))
                if msg.contains("Cannot delete circulating, endorsed, quarantined, or foreign voucher")
        ),
        "Non-existent voucher deletion must fail with InvalidTransaction, got: {non_existent_del:?}"
    );

    // 5. Creator can delete incomplete voucher
    let success_del = wallet.delete_incomplete_voucher(&incomplete_id, &alice.user_id);
    assert!(
        success_del.is_ok(),
        "Creator must be able to delete incomplete voucher"
    );
    assert!(
        !wallet.voucher_store.vouchers.contains_key(&incomplete_id),
        "Deleted voucher must be removed from store"
    );

    // 6. Creator can delete own unspent single-`init` Expired voucher
    let expired_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, true).unwrap();
    wallet.update_voucher_status(&expired_id, VoucherStatus::Expired);
    wallet
        .delete_incomplete_voucher(&expired_id, &alice.user_id)
        .expect("unspent single-init creator Expired voucher must be deletable");
    assert!(!wallet.voucher_store.vouchers.contains_key(&expired_id));

    // 7. Voucher referenced by an unresolved L2 send intent must NOT be deleted
    let guarded_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, true).unwrap();
    let sample_manifest = human_money_core::humoco_proto::AnchorManifest {
        server: human_money_core::humoco_proto::ServerEntry {
            admin_pub: [0; 32],
            lock_pub: [0; 32],
            write_url: String::new(),
            read_url: String::new(),
            locator_issued_at: 0,
            locator_sig: [0; 64],
        },
        creator_root_pub: [1; 32],
        issued_at_ms: 0,
        retain_until_quarter: 0,
    };
    wallet.profile.l2_send_intents.insert(
        "intent-1".to_string(),
        human_money_core::models::l2_intent::L2SendIntent {
            local_instance_id: guarded_id.clone(),
            anchor_id: [0u8; 32],
            entries: vec![],
            manifest: sample_manifest,
            genesis_tickets: vec![],
            transaction_bytes: vec![],
            created_at_ms: 0,
            root_valid_until_ms: 0,
            collected_receipts: vec![],
            mismatched_first_write_receipts: vec![],
            created_change_local_id: None,
            excluded_equivocating_pubs: vec![],
            conflict_seen_receipts: vec![],
            terminal_resolution: None,
        },
    );
    let intent_del = wallet.delete_incomplete_voucher(&guarded_id, &alice.user_id);
    assert!(
        matches!(
            intent_del,
            Err(VoucherCoreError::Validation(ValidationError::InvalidTransaction(ref msg)))
                if msg.contains("unresolved L2 send intent")
        ),
        "Voucher referenced by unresolved L2 intent must not be deleted, got: {intent_del:?}"
    );
    assert!(wallet.voucher_store.vouchers.contains_key(&guarded_id));

    // Once resolved, deleting the unused single-init voucher succeeds cleanly.
    wallet
        .profile
        .l2_send_intents
        .get_mut("intent-1")
        .unwrap()
        .terminal_resolution = Some(
        human_money_core::models::l2_intent::IntentTerminalResolution::AbandonedByUser {
            resolved_at_ms: 0,
        },
    );
    wallet
        .delete_incomplete_voucher(&guarded_id, &alice.user_id)
        .expect("resolved L2 intent must not block deleting unused voucher");
    assert!(!wallet.voucher_store.vouchers.contains_key(&guarded_id));
}

#[test]
fn test_detached_signature_reception_in_process_bundle() {
    let alice = &ACTORS.alice;
    let guarantor1 = &ACTORS.guarantor1;
    let guarantor2 = &ACTORS.guarantor2;
    let mut wallet = setup_in_memory_wallet(alice);
    let g1_wallet = setup_in_memory_wallet(guarantor1);
    let g2_wallet = setup_in_memory_wallet(guarantor2);
    let (standard, _) = (&MINUTO_STANDARD.0, &MINUTO_STANDARD.1);

    // Create incomplete voucher (needs 2 guarantors)
    let local_id = add_voucher_to_wallet(&mut wallet, alice, "100", standard, false).unwrap();
    assert!(matches!(
        wallet.voucher_store.vouchers[&local_id].status,
        VoucherStatus::Incomplete { .. }
    ));

    let voucher = wallet.voucher_store.vouchers[&local_id].voucher.clone();

    // Create first detached signature container (guarantor 1: gender "1")
    let sig1_data = human_money_core::test_utils::voucher_setup::create_guarantor_signature_data(
        guarantor1,
        "1",
        &voucher.voucher_id,
    );
    let sig1_container = g1_wallet
        .create_detached_signature_response(
            guarantor1,
            &voucher,
            standard,
            sig1_data,
            Some(human_money_core::models::profile::PublicProfile {
                gender: Some("1".to_string()),
                ..Default::default()
            }),
            ContainerConfig::TargetDid(alice.user_id.clone(), PrivacyMode::TrialDecryption),
        )
        .unwrap();

    let mut standards_map = std::collections::HashMap::new();
    standards_map.insert(standard.immutable.identity.uuid.clone(), standard.clone());

    // #12 / Law 4: process_encrypted_transaction_bundle must reject DetachedSignature with InvalidPayloadType.
    let res1 =
        wallet.process_encrypted_transaction_bundle(alice, &sig1_container, None, &standards_map);
    assert!(
        matches!(
            res1,
            Err(human_money_core::VoucherCoreError::InvalidPayloadType)
        ),
        "General bundle ingress must reject DetachedSignature with InvalidPayloadType, got: {res1:?}"
    );

    // Explicit detached signature attachment works via process_and_attach_signature.
    wallet
        .process_and_attach_signature(alice, &sig1_container, None)
        .expect("Explicit process_and_attach_signature for G1 must succeed");
    assert_eq!(
        wallet.voucher_store.vouchers[&local_id]
            .voucher
            .signatures
            .len(),
        2
    );
    assert!(matches!(
        wallet.voucher_store.vouchers[&local_id].status,
        VoucherStatus::Incomplete { .. }
    ));

    // Voucher now has G1 signature attached
    let voucher_with_g1 = wallet.voucher_store.vouchers[&local_id].voucher.clone();

    // Create second detached signature container (guarantor 2: gender "2")
    let sig2_data = human_money_core::test_utils::voucher_setup::create_guarantor_signature_data(
        guarantor2,
        "2",
        &voucher.voucher_id,
    );
    let sig2_container = g2_wallet
        .create_detached_signature_response(
            guarantor2,
            &voucher_with_g1,
            standard,
            sig2_data,
            Some(human_money_core::models::profile::PublicProfile {
                gender: Some("2".to_string()),
                ..Default::default()
            }),
            ContainerConfig::TargetDid(alice.user_id.clone(), PrivacyMode::TrialDecryption),
        )
        .unwrap();

    // General bundle ingress must also reject G2 DetachedSignature; explicit attach succeeds.
    let res2 =
        wallet.process_encrypted_transaction_bundle(alice, &sig2_container, None, &standards_map);
    assert!(
        matches!(
            res2,
            Err(human_money_core::VoucherCoreError::InvalidPayloadType)
        ),
        "General bundle ingress must reject DetachedSignature with InvalidPayloadType, got: {res2:?}"
    );
    wallet
        .process_and_attach_signature(alice, &sig2_container, None)
        .expect("Explicit process_and_attach_signature for G2 must succeed");
    assert_eq!(
        wallet.voucher_store.vouchers[&local_id]
            .voucher
            .signatures
            .len(),
        3
    );
}
