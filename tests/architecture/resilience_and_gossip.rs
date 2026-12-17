// tests/architecture/resilience_and_gossip.rs
// cargo test --test architecture_tests
//!
//! Tests the core functions of the architecture:
//! - Resilience: Storage cleanup and recovery.
//! - Gossip: KISS-Gossip 30/70 propagation and selection.

#[cfg(test)]
mod tests {
    use chrono::{Duration, Utc};
    use human_money_core::NewVoucherData;
    use human_money_core::app_service::{AppService, ProfileInfo};
    use human_money_core::models::conflict::{MAX_OUTBOUND_GOSSIP_TOTAL, MAX_PROVEN_PAIR_CACHE};
    use human_money_core::services::bundle_processor;
    use human_money_core::test_utils::{self, ACTORS, REGULAR_TEST_STANDARD};
    use std::collections::HashMap;
    use tempfile::{TempDir, tempdir};

    const PASSWORD: &str = "test-password-123";

    /// Helper function to create a clean test environment with two AppService instances.
    fn setup_test_environment(
        dir: &TempDir,
    ) -> ((AppService, ProfileInfo), (AppService, ProfileInfo)) {
        // Create Alice
        let (alice_service, alice_profile) =
            test_utils::setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", PASSWORD);

        // Create Bob
        let (bob_service, bob_profile) =
            test_utils::setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", "password");

        ((alice_service, alice_profile), (bob_service, bob_profile))
    }

    //==============================================================================
    // C. Storage Cleanup Tests (Resilience in Operation)
    //==============================================================================

    #[test]
    fn test_cleanup_phase1_removes_expired_fingerprints() {
        let dir = tempdir().unwrap();
        let (mut service, profile) = test_utils::setup_service_with_profile(
            dir.path(),
            &ACTORS.bob,
            "CleanupTest1",
            "password",
        );
        let wallet_path = dir.path().join(&profile.folder_name);
        let lock_file = wallet_path.join(".wallet.lock");
        service.logout();
        assert!(
            !lock_file.exists(),
            "logout must clear .wallet.lock before re-login"
        );
        service
            .login(
                &profile.folder_name,
                "password",
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let wallet_state = service.get_unlocked_mut_for_test().0;
        let now = Utc::now();
        let expired_date = (now - Duration::days(181)).to_rfc3339();
        let valid_date = (now + Duration::days(1)).to_rfc3339();
        let mut expired_fp = test_utils::make_signed_fingerprint("expired_key", "", 0);
        expired_fp.deletable_at = expired_date.clone();
        let mut valid_fp = test_utils::make_signed_fingerprint("valid_key", "", 0);
        valid_fp.deletable_at = valid_date;
        let mut expired_local_fp = test_utils::make_signed_fingerprint("expired_local_key", "", 0);
        expired_local_fp.deletable_at = expired_date;
        let valid_ds_tag = valid_fp.ds_tag.clone();
        wallet_state.gossip_cache.foreign_traces.push(expired_fp);
        wallet_state.gossip_cache.foreign_traces.push(valid_fp);
        wallet_state
            .known_fingerprints
            .local_history
            .insert("expired_local_key".to_string(), vec![expired_local_fp]);
        service
            .flush_wallet_and_seal_for_test(Some("password"))
            .unwrap();

        let report = service.run_storage_cleanup(Some("password")).unwrap();
        let wallet_state = service.get_unlocked_mut_for_test().0;

        assert_eq!(report.limit_based_fingerprints_removed, 0);
        assert_eq!(report.expired_fingerprints_removed, 1);
        assert_eq!(wallet_state.gossip_cache.foreign_traces.len(), 1);
        assert_eq!(
            wallet_state.gossip_cache.foreign_traces[0].ds_tag,
            valid_ds_tag
        );
        assert!(
            wallet_state
                .known_fingerprints
                .local_history
                .contains_key("expired_local_key")
        );

        service.logout();
    }

    #[test]
    fn test_cleanup_phase2_preserves_local_history_and_gossip_cache_unexpired_traces() {
        let dir = tempdir().unwrap();
        let (mut service, profile) = test_utils::setup_service_with_profile(
            dir.path(),
            &ACTORS.test_user,
            "CleanupTest2",
            "password",
        );
        let wallet_path = dir.path().join(&profile.folder_name);
        let lock_file = wallet_path.join(".wallet.lock");
        service.logout();
        assert!(
            !lock_file.exists(),
            "logout must clear .wallet.lock before re-login"
        );
        service
            .login(
                &profile.folder_name,
                "password",
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let wallet = service.get_unlocked_mut_for_test().0;
        for i in 0..12 {
            let key = format!("key_{:02}", i);
            let mut fp = human_money_core::test_utils::make_signed_fingerprint(
                &key,
                &format!("tx_{:02}", i),
                0,
            );
            fp.deletable_at = if i < 2 {
                format!("2020-01-{:02}T00:00:00Z", i + 1)
            } else {
                format!("2099-01-{:02}T00:00:00Z", i + 1)
            };
            wallet.gossip_cache.foreign_traces.push(fp);
        }

        let report = service
            .get_unlocked_mut_for_test()
            .0
            .run_storage_cleanup(Some(10), 2)
            .unwrap();
        assert_eq!(report.expired_fingerprints_removed, 2);
        assert_eq!(report.limit_based_fingerprints_removed, 0);

        let final_wallet = service.get_unlocked_mut_for_test().0;
        assert_eq!(final_wallet.gossip_cache.foreign_traces.len(), 10);

        service.logout();
    }

    //==============================================================================
    // D. Tests for Robustness and Recovery
    //==============================================================================

    #[test]
    fn test_recovery_rebuilds_if_fingerprint_stores_missing() {
        let dir = tempdir().unwrap();
        let (mut service, profile) = test_utils::setup_service_with_profile(
            dir.path(),
            &ACTORS.alice,
            "RecoveryTest2",
            PASSWORD,
        );
        let wallet_path = dir.path().join(&profile.folder_name);
        let lock_file = wallet_path.join(".wallet.lock");
        service.logout();
        assert!(
            !lock_file.exists(),
            "logout must clear .wallet.lock before re-login"
        );
        service
            .login(&profile.folder_name, PASSWORD, false, "test-id".to_string())
            .unwrap();
        let new_voucher_data = NewVoucherData {
            nominal_value: human_money_core::models::voucher::ValueDefinition {
                amount: "100".to_string(),
                ..Default::default()
            },
            creator_profile: human_money_core::models::profile::PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            ..Default::default()
        };
        service
            .create_new_voucher(
                &toml::to_string(&REGULAR_TEST_STANDARD.0).unwrap(),
                new_voucher_data,
                Some(PASSWORD),
            )
            .unwrap();
        let wallet_path = dir.path().join(&profile.folder_name);
        service.logout();
        std::fs::remove_file(wallet_path.join("own_fingerprints.enc")).unwrap();
        std::fs::remove_file(wallet_path.join("known_fingerprints.enc")).unwrap();
        let seal_path = wallet_path.join("seal.enc");
        assert!(
            seal_path.exists(),
            "seal.enc must exist after profile creation and voucher issuance"
        );
        std::fs::remove_file(seal_path).unwrap();

        let login_err = service
            .login(&profile.folder_name, PASSWORD, false, "test-id".to_string())
            .unwrap_err();
        assert!(matches!(
            login_err,
            human_money_core::Error::App(human_money_core::error::AppError::MissingLocalSeal)
        ));

        let storage = human_money_core::storage::FileStorage::new(&wallet_path);
        let auth = human_money_core::storage::AuthMethod::Password(PASSWORD);
        let (mut wallet, _identity) =
            human_money_core::wallet::Wallet::load(&storage, &auth, "test-id".to_string()).unwrap();
        assert_eq!(wallet.own_fingerprints.history.len(), 0);
        wallet.scan_and_rebuild_fingerprints().unwrap();
        assert_eq!(wallet.own_fingerprints.history.len(), 1);
    }

    //==============================================================================
    // A. Gossip Propagation & Selection Tests
    //==============================================================================

    #[test]
    fn test_gossip_ingress_accepts_valid_fingerprint() {
        let dir = tempdir().unwrap();
        let ((mut alice_service, alice_profile), (mut bob_service, bob_profile)) =
            setup_test_environment(&dir);

        let alice_wallet_path = dir.path().join(&alice_profile.folder_name);
        let alice_lock_file = alice_wallet_path.join(".wallet.lock");
        assert!(
            alice_lock_file.exists(),
            "setup_test_environment must hold active .wallet.lock before logout"
        );
        alice_service.logout();
        assert!(
            !alice_lock_file.exists(),
            "logout must remove Alice's .wallet.lock before re-login"
        );
        let bob_wallet_path = dir.path().join(&bob_profile.folder_name);
        let bob_lock_file = bob_wallet_path.join(".wallet.lock");
        assert!(
            bob_lock_file.exists(),
            "setup_test_environment must hold active Bob .wallet.lock before logout"
        );
        bob_service.logout();
        assert!(
            !bob_lock_file.exists(),
            "logout must remove Bob's .wallet.lock before re-login"
        );

        alice_service
            .login(
                &alice_profile.folder_name,
                PASSWORD,
                false,
                "test-id".to_string(),
            )
            .unwrap();

        // Create a voucher for Alice so the bundle carries V = 1 voucher
        let new_voucher_data = NewVoucherData {
            nominal_value: human_money_core::models::voucher::ValueDefinition {
                amount: "100".to_string(),
                ..Default::default()
            },
            creator_profile: human_money_core::models::profile::PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            ..Default::default()
        };
        alice_service
            .create_new_voucher(
                &toml::to_string(&REGULAR_TEST_STANDARD.0).unwrap(),
                new_voucher_data,
                Some(PASSWORD),
            )
            .unwrap();

        let local_id = alice_service
            .get_unlocked_mut_for_test()
            .0
            .voucher_store
            .vouchers
            .keys()
            .next()
            .unwrap()
            .clone();

        let fp_key = "test_fp_key".to_string();
        let mut fingerprint = human_money_core::test_utils::make_signed_fingerprint(&fp_key, "", 0);
        fingerprint.deletable_at = (Utc::now() + Duration::days(10)).to_rfc3339();

        let (alice_wallet, _) = alice_service.get_unlocked_mut_for_test();
        alice_wallet
            .gossip_cache
            .push_local_tip(fingerprint.clone());

        let mut standards = HashMap::new();
        standards.insert(
            REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
            toml::to_string(&REGULAR_TEST_STANDARD.0).unwrap(),
        );

        bob_service
            .login(
                &bob_profile.folder_name,
                "password",
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let bob_id = bob_service
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();
        bob_service.logout();

        let request = human_money_core::wallet::MultiTransferRequest {
            recipient_id: bob_id,
            sources: vec![human_money_core::wallet::SourceTransfer {
                local_instance_id: local_id,
                amount_to_send: "100".to_string(),
            }],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: None,
            wot_sync_json: None,
            contact_card_json: None,
            allow_known_offender_recipient: false,
        };

        let bundle_res = alice_service
            .create_transfer_bundle(request, &standards, None, Some(PASSWORD))
            .unwrap();

        alice_service.logout();

        bob_service
            .login(
                &bob_profile.folder_name,
                "password",
                false,
                "test-id".to_string(),
            )
            .unwrap();

        bob_service
            .receive_bundle(
                &bundle_res.bundle_bytes,
                &standards,
                None,
                Some("password"),
                false,
            )
            .unwrap();

        let (bob_wallet, _) = bob_service.get_unlocked_mut_for_test();
        assert!(
            bob_wallet
                .gossip_cache
                .foreign_traces
                .iter()
                .any(|f| f.ds_tag == fingerprint.ds_tag),
            "Bob's disposable gossip cache must receive Alice's offline tip"
        );
    }

    #[test]
    fn test_selection_heuristic_ein_topf_budget_8() {
        let dir = tempdir().unwrap();
        let ((mut alice_service, alice_profile), (mut bob_service, bob_profile)) =
            setup_test_environment(&dir);

        let alice_wallet_path = dir.path().join(&alice_profile.folder_name);
        let alice_lock_file = alice_wallet_path.join(".wallet.lock");
        assert!(
            alice_lock_file.exists(),
            "setup_test_environment must hold active .wallet.lock before logout"
        );
        alice_service.logout();
        assert!(
            !alice_lock_file.exists(),
            "logout must remove Alice's .wallet.lock before re-login"
        );
        let bob_wallet_path = dir.path().join(&bob_profile.folder_name);
        let bob_lock_file = bob_wallet_path.join(".wallet.lock");
        assert!(
            bob_lock_file.exists(),
            "setup_test_environment must hold active Bob .wallet.lock before logout"
        );
        bob_service.logout();
        assert!(
            !bob_lock_file.exists(),
            "logout must remove Bob's .wallet.lock before re-login"
        );

        alice_service
            .login(
                &alice_profile.folder_name,
                PASSWORD,
                false,
                "test-id".to_string(),
            )
            .unwrap();

        let new_voucher_data = NewVoucherData {
            nominal_value: human_money_core::models::voucher::ValueDefinition {
                amount: "100".to_string(),
                ..Default::default()
            },
            creator_profile: human_money_core::models::profile::PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            ..Default::default()
        };
        alice_service
            .create_new_voucher(
                &toml::to_string(&REGULAR_TEST_STANDARD.0).unwrap(),
                new_voucher_data,
                Some(PASSWORD),
            )
            .unwrap();

        let (wallet, alice_identity) = alice_service.get_unlocked_mut_for_test();
        let voucher = wallet
            .voucher_store
            .vouchers
            .values()
            .next()
            .unwrap()
            .voucher
            .clone();

        // Populate local_tips and foreign_traces in Ein-Topf gossip_cache
        for i in 0..10 {
            let key = format!("direct_key_{i}");
            let fp = human_money_core::test_utils::make_signed_fingerprint(&key, "", 0);
            wallet.gossip_cache.push_local_tip(fp.clone());
            wallet
                .known_fingerprints
                .local_history
                .insert(fp.ds_tag.clone(), vec![fp]);
        }
        for i in 0..20 {
            let key = format!("foreign_key_{i}");
            let fp = human_money_core::test_utils::make_signed_fingerprint(&key, "", 0);
            wallet.gossip_cache.foreign_traces.push(fp);
        }

        bob_service
            .login(
                &bob_profile.folder_name,
                "password",
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let bob_id = bob_service
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();
        bob_service.logout();

        // 1. V = 0 vouchers -> budget is strictly 0 (no leakage)
        let (fps_empty, q_empty) = wallet.select_fingerprints_for_bundle(&bob_id, &[]).unwrap();
        assert!(fps_empty.is_empty());
        assert!(q_empty.is_empty());

        // 2. V = 1 voucher -> Ein-Topf novelty mix budget = 8 (3 local tips + 3 recent + 2 full)
        let (fingerprints_to_send, quarantine_to_send) = wallet
            .select_fingerprints_for_bundle(&bob_id, std::slice::from_ref(&voucher))
            .unwrap();

        assert_eq!(fingerprints_to_send.len(), MAX_OUTBOUND_GOSSIP_TOTAL);
        assert!(quarantine_to_send.is_empty());

        let (bundle_bytes, _header) = wallet
            .create_and_encrypt_transaction_bundle(
                alice_identity,
                vec![voucher],
                &bob_id,
                None,
                fingerprints_to_send,
                quarantine_to_send,
                None,
            )
            .unwrap();

        alice_service.logout();

        bob_service
            .login(
                &bob_profile.folder_name,
                "password",
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let bob_identity = &bob_service.get_unlocked_mut_for_test().1;
        let bundle = bundle_processor::open_and_verify_bundle(bob_identity, &bundle_bytes).unwrap();
        assert_eq!(
            bundle.forwarded_fingerprints.len(),
            MAX_OUTBOUND_GOSSIP_TOTAL
        );
    }

    #[test]
    fn test_gossip_zero_voucher_bundle_emits_no_fingerprints() {
        let dir = tempdir().unwrap();
        let ((mut alice_service, alice_profile), (_, _)) = setup_test_environment(&dir);

        let alice_wallet_path = dir.path().join(&alice_profile.folder_name);
        let alice_lock_file = alice_wallet_path.join(".wallet.lock");
        assert!(
            alice_lock_file.exists(),
            "setup_test_environment must hold active .wallet.lock before logout"
        );
        alice_service.logout();
        assert!(
            !alice_lock_file.exists(),
            "logout must remove Alice's .wallet.lock before re-login"
        );

        alice_service
            .login(
                &alice_profile.folder_name,
                PASSWORD,
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let (wallet, _) = alice_service.get_unlocked_mut_for_test();

        for i in 0..5 {
            let fp =
                human_money_core::test_utils::make_signed_fingerprint(&format!("dq_{i}"), "", 0);
            wallet.gossip_cache.push_local_tip(fp);
        }
        for i in 0..5 {
            let fp =
                human_money_core::test_utils::make_signed_fingerprint(&format!("gp_{i}"), "", 0);
            wallet.gossip_cache.foreign_traces.push(fp);
        }

        let (fps, qps) = wallet
            .select_fingerprints_for_bundle(&ACTORS.bob.user_id, &[])
            .unwrap();
        assert!(
            fps.is_empty(),
            "0-voucher bundle must select 0 fingerprints"
        );
        assert!(
            qps.is_empty(),
            "0-voucher bundle must select 0 quarantine pairs"
        );
    }

    #[test]
    fn test_gossip_lottery_preservation_for_bundle_vouchers() {
        let dir = tempdir().unwrap();
        let ((mut alice_service, alice_profile), _) = setup_test_environment(&dir);

        let alice_wallet_path = dir.path().join(&alice_profile.folder_name);
        let alice_lock_file = alice_wallet_path.join(".wallet.lock");
        assert!(
            alice_lock_file.exists(),
            "setup_test_environment must hold active .wallet.lock before logout"
        );
        alice_service.logout();
        assert!(
            !alice_lock_file.exists(),
            "logout must remove Alice's .wallet.lock before re-login"
        );

        alice_service
            .login(
                &alice_profile.folder_name,
                PASSWORD,
                false,
                "test-id".to_string(),
            )
            .unwrap();

        let new_voucher_data = NewVoucherData {
            nominal_value: human_money_core::models::voucher::ValueDefinition {
                amount: "100".to_string(),
                ..Default::default()
            },
            creator_profile: human_money_core::models::profile::PublicProfile {
                id: Some(ACTORS.alice.user_id.clone()),
                ..Default::default()
            },
            ..Default::default()
        };
        alice_service
            .create_new_voucher(
                &toml::to_string(&REGULAR_TEST_STANDARD.0).unwrap(),
                new_voucher_data,
                Some(PASSWORD),
            )
            .unwrap();

        let (wallet, _) = alice_service.get_unlocked_mut_for_test();
        let voucher = wallet
            .voucher_store
            .vouchers
            .values()
            .next()
            .unwrap()
            .voucher
            .clone();

        let voucher_tx = &voucher.transactions[0];
        let voucher_fp =
            human_money_core::services::conflict_manager::create_fingerprint_for_transaction(
                voucher_tx, &voucher,
            )
            .unwrap();

        wallet.gossip_cache.foreign_traces.push(voucher_fp.clone());
        for i in 0..10 {
            let fp =
                human_money_core::test_utils::make_signed_fingerprint(&format!("other_{i}"), "", 0);
            wallet.gossip_cache.foreign_traces.push(fp);
        }

        let (fps, _) = wallet
            .select_fingerprints_for_bundle(&ACTORS.bob.user_id, &[voucher])
            .unwrap();

        assert!(
            !fps.iter().any(|f| f.ds_tag == voucher_fp.ds_tag),
            "Bundle ds_tag must not be gossiped"
        );
        assert!(
            wallet
                .gossip_cache
                .foreign_traces
                .iter()
                .any(|f| f.ds_tag == voucher_fp.ds_tag),
            "Bundle ds_tag must remain preserved in gossip cache"
        );
    }

    #[test]
    fn test_gossip_proven_live_pair_cache_strict_fifo_cap() {
        let dir = tempdir().unwrap();
        let ((mut alice_service, alice_profile), (_, _)) = setup_test_environment(&dir);

        let alice_wallet_path = dir.path().join(&alice_profile.folder_name);
        let alice_lock_file = alice_wallet_path.join(".wallet.lock");
        assert!(
            alice_lock_file.exists(),
            "setup_test_environment must hold active .wallet.lock before logout"
        );
        alice_service.logout();
        assert!(
            !alice_lock_file.exists(),
            "logout must remove Alice's .wallet.lock before re-login"
        );

        alice_service
            .login(
                &alice_profile.folder_name,
                PASSWORD,
                false,
                "test-id".to_string(),
            )
            .unwrap();
        let (wallet, _) = alice_service.get_unlocked_mut_for_test();

        let mut tags = Vec::new();
        for i in 0..(MAX_PROVEN_PAIR_CACHE as u64 + 5) {
            let pair = human_money_core::test_utils::make_conflicting_fingerprint_pair(
                &ACTORS.bob.signing_key,
                800 + i,
                1,
                2,
            );
            tags.push(pair[0].ds_tag.clone());
            wallet.gossip_cache.push_proven_live_pair(pair);
        }

        assert_eq!(
            wallet.gossip_cache.proven_live_pairs.len(),
            MAX_PROVEN_PAIR_CACHE
        );
        assert_eq!(wallet.gossip_cache.proven_live_pairs[0][0].ds_tag, tags[5]);
        assert_eq!(
            wallet.gossip_cache.proven_live_pairs[MAX_PROVEN_PAIR_CACHE - 1][0].ds_tag,
            tags[MAX_PROVEN_PAIR_CACHE + 4]
        );
    }
}
