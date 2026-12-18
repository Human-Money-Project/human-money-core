//! Fail-First Regression Tests for Phase 3 Safe Cleanup, Sort Parity & Cap Alignment
//! (`#9a`, `#9c`, safe `#9b` subset, `#17c-1` cap=`10_000`).

use human_money_core::models::conflict::TransactionFingerprint;
use human_money_core::models::profile::{PublicProfile, VoucherStore};
use human_money_core::models::voucher::{NewVoucherData, Transaction, ValueDefinition, Voucher};
use human_money_core::models::voucher_standard_definition::PrivacyMode;
use human_money_core::services::conflict_manager::{
    MAX_TOTAL_FOREIGN_FINGERPRINTS, scan_and_rebuild_fingerprints,
};
use human_money_core::storage::seal_service::SealService;
use human_money_core::storage::{AuthMethod, FileStorage};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, derive_holder_key, setup_in_memory_wallet,
    setup_service_with_profile,
};
use human_money_core::wallet::instance::{VoucherInstance, VoucherStatus};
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

#[test]
fn p3_9a_fingerprint_state_hash_invariant_across_hashmap_orders() {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let alice = &ACTORS.alice;
    let (std_def, std_hash) = test_utils::create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.features.privacy_mode = PrivacyMode::Public;
    });
    let base = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice.user_id.clone()),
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
        &alice.identity.signing_key,
    )
    .unwrap();
    let holder = derive_holder_key(&base, &alice.identity.signing_key);

    let mut v_list = Vec::new();
    for i in 0..8usize {
        clock.advance(&format!("2026-06-{:02}T10:00:00Z", i + 1));
        let v_i = Transaction::create(
            &base,
            &std_def,
            &alice.user_id,
            &alice.identity.signing_key,
            holder.clone(),
            &ACTORS.bob.user_id,
            &format!("{}", 10 + i),
            Some(false),
        )
        .unwrap()
        .0;
        v_list.push((format!("k{i}"), v_i));
    }
    drop(clock);

    let mut store_1 = VoucherStore::default();
    for (k, v) in &v_list {
        store_1.vouchers.insert(
            k.clone(),
            VoucherInstance {
                local_instance_id: k.clone(),
                voucher: v.clone(),
                status: VoucherStatus::Active,
            },
        );
    }

    let mut store_2 = VoucherStore::default();
    for (k, v) in v_list.into_iter().rev() {
        store_2.vouchers.insert(
            k.clone(),
            VoucherInstance {
                local_instance_id: k,
                voucher: v,
                status: VoucherStatus::Active,
            },
        );
    }

    let (own_1, _) = scan_and_rebuild_fingerprints(&store_1, &alice.user_id).unwrap();
    let (own_2, _) = scan_and_rebuild_fingerprints(&store_2, &alice.user_id).unwrap();

    let h1 = SealService::calculate_state_hash(&own_1).unwrap();
    let h2 = SealService::calculate_state_hash(&own_2).unwrap();
    assert_eq!(
        h1, h2,
        "#9a: scan_and_rebuild_fingerprints state hash must be order-invariant"
    );
}

#[test]
fn p3_9b_protocol_epoch_sweep_persists_incomplete_status_on_login() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-epoch";
    let (mut svc, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let std_toml = human_money_core::test_utils::REGULAR_TEST_STANDARD_TOML.clone();
    let alice_id = svc.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let mut broken = svc
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    broken.transactions[0].layer2_signature = Some("invalid-sig-for-epoch-sweep".into());
    let lid = "legacy_epoch_id".to_string();
    let profile_folder = svc.list_profiles().unwrap()[0].folder_name.clone();
    let profile_dir = dir.path().join(&profile_folder);
    svc.logout();

    // Persist the tampered active voucher directly & update seal so storage starts Valid
    {
        let mut storage = FileStorage::new(&profile_dir);
        let auth = AuthMethod::Password(pw);
        let (mut w, id) =
            human_money_core::Wallet::load(&storage, &auth, "dev1".to_string()).unwrap();
        w.add_voucher_instance(lid.clone(), broken, VoucherStatus::Active);
        w.save(&mut storage, &id, &auth).unwrap();
        SealService::persist_seal_for_wallet_state(&mut storage, &id, &auth, &w).unwrap();
    }

    // Login with cleanup_on_login = false -> protocol-epoch sweep marks Incomplete AND must persist to disk!
    svc.login(&profile_folder, pw, false, "dev1".into())
        .unwrap();
    svc.with_wallet(|w| {
        assert!(matches!(
            w.voucher_store.vouchers[&lid].status,
            VoucherStatus::Incomplete { .. }
        ));
    })
    .unwrap();
    svc.logout();

    let storage = FileStorage::new(&profile_dir);
    let auth = AuthMethod::Password(pw);
    let (_, raw_vouchers, _) = storage.load_wallet(&auth).unwrap();
    assert!(
        matches!(
            raw_vouchers.vouchers[&lid].status,
            VoucherStatus::Incomplete { .. }
        ),
        "#9b: Protocol-epoch sweep mutation during Wallet::load must persist to disk on login"
    );
}

#[test]
fn p3_9b_end_of_month_retention_aligns_archived_vouchers_with_spend_fingerprints() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-eom";
    let (mut svc, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let alice_id = svc.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let now = chrono::Utc::now();
    // Mint with custom standard allowing P1M so spending after minting always succeeds,
    // while valid_until falls on the 1st of the current month (already expired, yet inside
    // the current UTC month for EOM retention across month boundaries and leap years).
    let (std_def, std_hash) = test_utils::create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.issuance.issuance_minimum_validity_duration = "P1M".into();
        s.immutable.issuance.validity_duration_range = vec!["P1M".into(), "P10Y".into()];
    });
    let creation_dt = {
        use chrono::Datelike;
        chrono::NaiveDate::from_ymd_opt(now.year() - 1, now.month(), 1)
            .expect("valid 1st of month 1 year ago")
            .and_hms_opt(0, 0, 0)
            .expect("valid midnight")
            .and_utc()
    };
    let clock = MockTimeGuard::set(&creation_dt.to_rfc3339());
    let v = Voucher::create_with_key(
        NewVoucherData {
            creator_profile: PublicProfile {
                id: Some(alice_id.clone()),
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
        &ACTORS.alice.identity.signing_key,
    )
    .unwrap();
    clock.advance(&(creation_dt + chrono::Duration::hours(1)).to_rfc3339());
    let holder = derive_holder_key(&v, &ACTORS.alice.identity.signing_key);
    let v_spent = Transaction::create(
        &v,
        &std_def,
        &alice_id,
        &ACTORS.alice.identity.signing_key,
        holder,
        &ACTORS.bob.user_id,
        "50",
        Some(false),
    )
    .unwrap()
    .0;
    drop(clock);

    let wallet = svc.get_wallet_mut().unwrap();
    wallet.add_voucher_instance("arch_eom".into(), v_spent, VoucherStatus::Archived);
    let report = wallet.run_storage_cleanup(None, 0).unwrap();
    assert_eq!(report.archived_items_removed, 0);
    assert!(
        wallet.voucher_store.vouchers.contains_key("arch_eom"),
        "#9b: Archived voucher in current month must stay retained until end_of_month(valid_until) + grace"
    );
}

#[test]
fn p3_9c_delete_incomplete_voucher_leaves_no_orphan_init_fp() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-9c";
    let (mut svc, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let alice_id = svc.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    let s1 = ed25519_dalek::SigningKey::from_bytes(&[0x41; 32]);
    let cmig = ed25519_dalek::SigningKey::from_bytes(&[0x42; 32]);
    let manifest = humoco_proto::AnchorManifest {
        revision: 1,
        threshold: 1,
        servers: vec![human_money_core::test_utils::signed_server_entry(
            "https://s1.example/sync.php",
            "https://s1.example/locks",
            &s1,
            s1.verifying_key().to_bytes(),
            humoco_proto::NominatedBy::Creator,
        )],
        successors: vec![],
        authority: humoco_proto::AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: humoco_proto::encode_quarter(2035, 4).unwrap(),
    };
    let anchor_id = manifest.rev1_anchor_id().unwrap();
    svc.register_l2_anchor_template(manifest, vec![], Some(pw))
        .unwrap();

    // Mint an incomplete voucher (needs guarantor signatures under Minuto)
    let ft_toml = std::fs::read_to_string(format!(
        "{}/voucher_standards/minuto_v1/standard.toml",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let draft = svc
        .create_new_voucher(
            &ft_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100".into(),
                    ..Default::default()
                },
                validity_duration: Some("P3Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let draft_lid = svc
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, i)| i.voucher.voucher_id == draft.voucher_id)
                .unwrap()
                .0
                .clone()
        })
        .unwrap();
    let init_tx = &draft.transactions[0];
    let init_t_id = init_tx.t_id.clone();
    let init_ds_tag = human_money_core::services::crypto::get_ds_tag(
        &init_tx.prev_hash,
        init_tx.sender_ephemeral_pub.as_deref().unwrap(),
    )
    .unwrap();
    let init_ds =
        human_money_core::services::crypto::decode_bs58_fixed::<32>(&init_t_id, "id").unwrap();
    let root_slot = humoco_proto::derive_slot(&anchor_id, &init_ds);
    let gen_pub = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        init_tx.sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    let rms = human_money_core::services::l2_gateway::sign_root_mig_auth(
        &cmig, &anchor_id, &root_slot, &gen_pub,
    );
    svc.register_l2_root_mig_sig(&init_t_id, rms, Some(pw))
        .unwrap();
    svc.with_wallet(|w| {
        assert!(
            w.own_fingerprints.history.contains_key(&init_ds_tag),
            "baseline: own_fingerprints must contain init ds_tag before deletion"
        );
        assert!(
            w.known_fingerprints
                .local_history
                .contains_key(&init_ds_tag),
            "baseline: local_history must contain init ds_tag before deletion"
        );
        assert!(
            w.profile.l2_root_mig_sigs.contains_key(&init_t_id),
            "baseline: root_mig_sig must exist before deletion"
        );
    })
    .unwrap();

    svc.delete_incomplete_voucher(&draft_lid, Some(pw)).unwrap();
    svc.with_wallet(|w| {
        assert!(
            !w.own_fingerprints.history.contains_key(&init_ds_tag),
            "#9c: own_fingerprints must drop deleted draft init ds_tag"
        );
        assert!(
            !w.known_fingerprints
                .local_history
                .contains_key(&init_ds_tag),
            "#9c: known_fingerprints must drop deleted draft init ds_tag"
        );
        assert!(!w.profile.l2_causal_outputs.contains_key(&init_t_id));
        assert!(!w.profile.l2_root_mig_sigs.contains_key(&init_t_id));
    })
    .unwrap();
}

#[test]
fn p3_proof_retention_overflow_retains_valid_proof_and_purges_corrupt() {
    use human_money_core::models::conflict::{ConflictRole, ProofOfDoubleSpend, ProofStoreEntry};

    let mut wallet = setup_in_memory_wallet(&ACTORS.alice);
    let make_proof = |id: &str, deletable_at: &str, report_timestamp: &str| ProofOfDoubleSpend {
        proof_id: id.into(),
        offender_id: ACTORS.bob.user_id.clone(),
        fork_point_prev_hash: "prev".into(),
        ds_tag: "ds".into(),
        conflicting_transactions: vec![],
        fingerprints: vec![],
        relay_evidence: None,
        deletable_at: deletable_at.into(),
        reporter_id: ACTORS.alice.user_id.clone(),
        report_timestamp: report_timestamp.into(),
        reporter_signature: "sig".into(),
        affected_voucher_name: None,
        voucher_standard_uuid: None,
        resolutions: None,
        non_redeemable_test_voucher: false,
    };
    wallet.proof_store.proofs.insert(
        "proof-overflow".into(),
        ProofStoreEntry {
            proof: make_proof(
                "proof-overflow",
                "9999-12-31T23:59:59Z",
                "2026-01-01T00:00:00Z",
            ),
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: Default::default(),
        },
    );
    wallet.proof_store.proofs.insert(
        "proof-corrupt".into(),
        ProofStoreEntry {
            proof: make_proof("proof-corrupt", "not-a-timestamp", "also-invalid"),
            local_override: false,
            local_note: None,
            conflict_role: ConflictRole::Witness,
            origin: Default::default(),
        },
    );

    let report = wallet.run_storage_cleanup(Some(500), 1000).unwrap();
    assert_eq!(report.archived_items_removed, 1);
    assert!(
        wallet.proof_store.proofs.contains_key("proof-overflow"),
        "overflowing valid deletable_at + grace_period must retain valid proof"
    );
    assert!(
        !wallet.proof_store.proofs.contains_key("proof-corrupt"),
        "corrupt unparseable retention timestamps must still be purged"
    );
}

#[test]
fn p3_17c1_max_foreign_fingerprints_aligned_to_10_000() {
    assert_eq!(
        MAX_TOTAL_FOREIGN_FINGERPRINTS, 10_000,
        "#17c-1: MAX_TOTAL_FOREIGN_FINGERPRINTS must match 10_000"
    );
    let mut wallet = setup_in_memory_wallet(&ACTORS.alice);
    // Insert 10_050 foreign fingerprints across buckets and run default cleanup (max_override = None)
    for i in 0..10_050usize {
        let ds_tag = format!("ds-bucket-{}", i % 100);
        wallet
            .known_fingerprints
            .foreign_fingerprints
            .entry(ds_tag.clone())
            .or_default()
            .push(TransactionFingerprint {
                t_id: format!("tx-{i}"),
                ds_tag,
                deletable_at: (chrono::Utc::now() + chrono::Duration::days(60)).to_rfc3339(),
                ..Default::default()
            });
    }
    let report = wallet.run_storage_cleanup(None, 5).unwrap();
    let remaining: usize = wallet
        .known_fingerprints
        .foreign_fingerprints
        .values()
        .map(|v| v.len())
        .sum();
    assert!(
        report.limit_based_fingerprints_removed > 0 && remaining <= 10_000,
        "#17c-1: Default cleanup limit must prune 10_050 foreign fps below 10_000 (remaining={remaining})"
    );
}
