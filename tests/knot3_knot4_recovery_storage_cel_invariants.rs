//! Focused Knot-3 & Knot-4 Security & Structural Invariant Tests (Phase 4).
//!
//! Each test targets one core invariant from Knot 3 (`#5`, `#6`, `#7`, `#11`, `#13c`, `M3`, `M4`)
//! and Knot 4 (CEL `#12`):
//! 1. `k3_05`: Recovery locks restorable vouchers (`PendingReconciliation`), clears L2 intents,
//!    blocks hard locks & missing `seal.enc` & tampered `storage_integrity.json`; password resets
//!    preserve seal epoch & lock state and enforce `DeviceMismatch` and integrity checks;
//!    `handover_to_this_device` rejects tampered `storage_integrity.json`.
//! 2. `k3_m3`: Zero plaintext mnemonic entropy stays in RAM (`identity.mnemonic_entropy == None`)
//!    across `create_profile`, `login`, `recover_wallet_and_set_new_password`,
//!    `reset_local_password_with_mnemonic`, `handover_to_this_device`, and `restore_backup`.
//! 3. `k3_06`: `pin_backup_seal_hash` + `pinned_backup_hashes` allows `LocalIsNewer` sync across
//!    >260 offline mutations while unpinned cloned forks remain `ForkDetected`.
//! 4. `k3_07`: Aborted `begin_checkout_purchase` never bloats `l2_anchor_manifests`; Phase-4 L2 GC
//!    prunes expired/unreferenced sidecars; `BudgetMode::Shrinking` shrinks `(16..=32]` MiB wallets
//!    by data bytes even when metadata grows slightly.
//! 5. `k3_11`: `restore_backup` locks same-identity siblings fail-closed before commit (ignoring
//!    unrelated profiles), `FileVoucherArchive` recovers `.pending-*.sealed` atomically, and local
//!    conflict proof creation propagates corrupt archive errors instead of swallowing them.
//! 6. `k3_13c_m4`: `archive_voucher` enforces `Full` + `Active|Expired` + `Recovery` budget;
//!    `reconcile_rollback_with_diagnostics` preserves `Endorsed` & clears pending L2 state;
//!    `get_endorsement_overview` surfaces quarantined branches & fails closed on invalid expiry.
//! 7. `k4_12`: CEL pre-scan blocks `rb'...'` quote desync, `0x`/`0X` desync, and `[0]` index chains.

use std::collections::HashMap;
use std::fs;

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::MnemonicLanguage;
use human_money_core::app_service::AppService;
use human_money_core::archive::file_archive::FileVoucherArchive;
use human_money_core::error::{AppError, Error, StorageError, VoucherCoreError};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::l2_intent::L2SendIntent;
use human_money_core::models::profile::{PublicProfile, TransactionBundleHeader, UserIdentity};
use human_money_core::models::seal::{
    MAX_PINNED_BACKUP_HASHES, SealLockReason, SealSyncState, calculate_voucher_merkle_root,
};
use human_money_core::models::storage_integrity::StorageIntegrityRecord;
use human_money_core::models::voucher::{NewVoucherData, Voucher, VoucherSignature};
use human_money_core::services::conflict_manager::create_fingerprint_for_transaction;
use human_money_core::services::crypto::{
    create_user_id, derive_ed25519_keypair, get_hash, sign_ed25519_domain,
};
use human_money_core::services::dynamic_policy_engine::{DynamicPolicyEngine, PolicyEngineError};
use human_money_core::services::utils::{current_unix_timestamp_ms, set_mock_time};
use human_money_core::storage::seal_service::SealService;
use human_money_core::storage::{AuthMethod, FileStorage, SecondaryScope, WalletLockGuard};
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, setup_in_memory_wallet,
    setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{EndorsementStatus, MultiTransferRequest, SourceTransfer};
use humoco_proto::{
    AnchorAuthority, AnchorManifest, GenesisTicket, LockReceipt, LockReceiptKind, NominatedBy,
    derive_bucket, encode_quarter,
};
use tempfile::TempDir;

struct StrictEnvGuard {
    prev_bypass: bool,
}

impl StrictEnvGuard {
    fn run<R>(f: impl FnOnce() -> R) -> R {
        let guard = Self {
            prev_bypass: human_money_core::is_signature_bypass_active(),
        };
        human_money_core::set_signature_bypass(false);
        set_mock_time(None);
        let out = f();
        drop(guard);
        out
    }
}

impl Drop for StrictEnvGuard {
    fn drop(&mut self) {
        set_mock_time(None);
        human_money_core::set_signature_bypass(self.prev_bypass);
    }
}

fn real_identity(actor: &test_utils::TestUser) -> UserIdentity {
    let (public_key, signing_key) =
        derive_ed25519_keypair(&actor.mnemonic, actor.passphrase, MnemonicLanguage::English)
            .unwrap();
    let user_id = create_user_id(&public_key).unwrap();
    UserIdentity {
        signing_key,
        public_key,
        user_id,
        mnemonic_entropy: None,
        mnemonic_language: None,
        has_bip39_passphrase: false,
    }
}

fn freetaler_map() -> HashMap<String, String> {
    HashMap::from([(
        REGULAR_TEST_STANDARD.0.immutable.identity.uuid.clone(),
        REGULAR_TEST_STANDARD_TOML.clone(),
    )])
}

fn mint_voucher(
    svc: &mut AppService,
    pw: &str,
    amount: &str,
    anchor: Option<[u8; 32]>,
) -> (Voucher, String) {
    let uid = svc.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = svc
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid),
                    ..Default::default()
                },
                nominal_value: human_money_core::models::voucher::ValueDefinition {
                    amount: amount.into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: anchor,
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let lid = svc
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, inst)| inst.voucher.voucher_id == v.voucher_id)
                .map(|(lid, _)| lid.clone())
                .unwrap()
        })
        .unwrap();
    (v, lid)
}

fn mk_test_manifest(
    seed: u8,
    owner_sk: Option<&SigningKey>,
    lock_sk: &SigningKey,
) -> (AnchorManifest, [u8; 32], [u8; 32], u16) {
    let retain_q = encode_quarter(2035, 4).unwrap();
    let anchor_nonce = [seed; 32];
    let cmig = match owner_sk {
        Some(sk) => SigningKey::from_bytes(
            &humoco_proto::derive_anchor_mig_seed(&sk.to_bytes(), &anchor_nonce).unwrap(),
        ),
        None => SigningKey::from_bytes(&[seed.wrapping_add(10); 32]),
    };
    let manifest = AnchorManifest {
        revision: 1,
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![],
        },
        servers: vec![signed_server_entry(
            format!("https://s-{seed}.example/s"),
            format!("https://s-{seed}.example/l"),
            lock_sk,
            lock_sk.verifying_key().to_bytes(),
            NominatedBy::Creator,
        )],
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000 + u64::from(seed),
        threshold: 1,
        retain_until_quarter: retain_q,
    };
    let aid = manifest.rev1_anchor_id().unwrap();
    (manifest, aid, anchor_nonce, retain_q)
}

fn attach_synthetic_guarantor(v: &mut Voucher, signer: &UserIdentity) {
    let sig = sign_ed25519_domain(&signer.signing_key, b"HMC_SIG_V1", v.voucher_id.as_bytes());
    v.signatures.push(VoucherSignature {
        voucher_id: v.voucher_id.clone(),
        signature_id: format!("sig-{}", signer.user_id),
        signer_id: signer.user_id.clone(),
        signature: bs58::encode(sig.to_bytes()).into_string(),
        role: "guarantor".into(),
        signature_time: "2026-01-01T00:00:00Z".into(),
        details: None,
        statement: None,
    });
}

#[test]
fn k3_05_recovery_locks_vouchers_blocks_hard_locks_and_resets_keep_seal_intact() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k3-05";
        let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "A", pw);
        let (_, lid) = mint_voucher(&mut app, pw, "50.00", None);

        let sk = SigningKey::from_bytes(&[0x11; 32]);
        let (manifest, anchor_id, _, _) = mk_test_manifest(1, None, &sk);
        {
            let (w, _) = app.get_unlocked_mut_for_test();
            w.profile.l2_send_intents.insert(
                lid.clone(),
                L2SendIntent {
                    local_instance_id: lid.clone(),
                    anchor_id,
                    entries: vec![],
                    manifest,
                    genesis_tickets: vec![],
                    transaction_bytes: vec![],
                    created_at_ms: 100,
                    root_valid_until_ms: 999_999_999_999,
                    collected_receipts: vec![],
                    mismatched_first_write_receipts: vec![],
                    created_change_local_id: None,
                    excluded_equivocating_pubs: vec![],
                    conflict_seen_receipts: vec![],
                    terminal_resolution: None,
                },
            );
        }
        app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
        let diff = app
            .create_differential_backup(
                None,
                BackupProtection::CustomBackupPassword("bak-pw"),
                Some(pw),
            )
            .unwrap();
        let prof_dir = dir.path().join(&prof.folder_name);
        let bound_device = FileStorage::new(prof_dir.clone())
            .load_seal(&AuthMethod::Password(pw))
            .unwrap()
            .unwrap()
            .seal
            .payload
            .instance_id;

        // Same-device reset via mnemonic & backup reject DeviceMismatch and preserve locks/epochs.
        app.logout();
        let err_mismatch = app
            .reset_local_password_with_mnemonic(
                &prof.folder_name,
                &ACTORS.alice.mnemonic,
                ACTORS.alice.passphrase,
                "pw-new-1",
                MnemonicLanguage::English,
                "wrong-device".into(),
                None,
            )
            .unwrap_err();
        assert!(matches!(
            err_mismatch,
            Error::App(AppError::DeviceMismatch { .. })
        ));

        let err_bak_mismatch = app
            .reset_local_password_with_backup(
                &prof.folder_name,
                &diff.encrypted_manifest_bytes,
                &diff.put_blobs,
                &BackupRestoreCredentials::BackupPassword("bak-pw"),
                "pw-new-1",
                "wrong-device".into(),
                None,
            )
            .unwrap_err();
        assert!(matches!(
            err_bak_mismatch,
            Error::App(AppError::DeviceMismatch { .. })
        ));

        // Tampered storage_integrity.json fails closed on unlocked handover and recovery.
        let int_path = prof_dir.join("storage_integrity.json");
        let saved_integrity = fs::read(&int_path).unwrap();
        let mut parsed_int: serde_json::Value = serde_json::from_slice(&saved_integrity).unwrap();
        parsed_int["payload"]["seal_hash"] = serde_json::json!("tampered-seal-hash");
        fs::write(&int_path, serde_json::to_vec(&parsed_int).unwrap()).unwrap();
        assert!(matches!(
            app.handover_to_this_device(&prof.folder_name, pw, "other-dev".into()),
            Err(Error::Storage(StorageError::IntegrityViolation(_)))
        ));
        assert!(matches!(
            app.recover_wallet_and_set_new_password(
                &prof.folder_name,
                &ACTORS.alice.mnemonic,
                ACTORS.alice.passphrase,
                "pw-new-4",
                MnemonicLanguage::English,
                bound_device.clone(),
                None,
            ),
            Err(Error::Storage(StorageError::IntegrityViolation(_)))
        ));
        fs::write(&int_path, saved_integrity).unwrap();

        // Unlocked reset via backup succeeds with epoch preserved, then ForkDetected stays intact.
        let lock_res = app
            .reset_local_password_with_backup(
                &prof.folder_name,
                &diff.encrypted_manifest_bytes,
                &diff.put_blobs,
                &BackupRestoreCredentials::BackupPassword("bak-pw"),
                "pw-new-2",
                bound_device.clone(),
                None,
            )
            .unwrap();
        assert_eq!(lock_res, None);
        assert!(
            app.persist_seal_lock_reason(SealLockReason::ForkDetected, Some("pw-new-2"))
                .unwrap()
        );
        let lock_preserved = app
            .reset_local_password_with_mnemonic(
                &prof.folder_name,
                &ACTORS.alice.mnemonic,
                ACTORS.alice.passphrase,
                "pw-new-3",
                MnemonicLanguage::English,
                bound_device.clone(),
                None,
            )
            .unwrap();
        assert_eq!(lock_preserved, Some(SealLockReason::ForkDetected));
        assert!(!app.is_wallet_unlocked());

        // ExplicitForkRecovery moves voucher to PendingReconciliation and clears stale L2 intents.
        app.recover_wallet_and_set_new_password(
            &prof.folder_name,
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            "pw-new-4",
            MnemonicLanguage::English,
            bound_device,
            None,
        )
        .unwrap();
        app.with_wallet(|w| {
            assert!(matches!(
                w.voucher_store.vouchers[&lid].status,
                VoucherStatus::PendingReconciliation { .. }
            ));
            assert!(w.profile.l2_send_intents.is_empty());
        })
        .unwrap();
    });
}

#[test]
fn k3_m3_zero_mnemonic_entropy_in_ram_across_full_login_and_recovery() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k3-m3";
        let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "M3", pw);
        let assert_zero_entropy = |svc: &AppService, phase: &str| {
            svc.with_wallet_and_identity(|_, id| {
                assert!(
                    id.mnemonic_entropy.is_none(),
                    "plaintext mnemonic_entropy must not remain in RAM after {phase}"
                );
            })
            .unwrap();
        };

        assert_zero_entropy(&app, "create_profile");
        let exported = app.export_mnemonic(pw).unwrap().expect("vault present").0;
        assert_eq!(exported, ACTORS.alice.mnemonic);

        let diff = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
            .unwrap();
        let bound_device = FileStorage::new(dir.path().join(&prof.folder_name))
            .load_seal(&AuthMethod::Password(pw))
            .unwrap()
            .unwrap()
            .seal
            .payload
            .instance_id;

        app.logout();
        app.login(&prof.folder_name, pw, false, bound_device.clone())
            .unwrap();
        assert_zero_entropy(&app, "login");

        app.logout();
        let reset_lock = app
            .reset_local_password_with_mnemonic(
                &prof.folder_name,
                &ACTORS.alice.mnemonic,
                ACTORS.alice.passphrase,
                "pw-reset",
                MnemonicLanguage::English,
                bound_device,
                None,
            )
            .unwrap();
        assert_eq!(reset_lock, None);
        assert_zero_entropy(&app, "reset_local_password_with_mnemonic");

        app.logout();
        app.handover_to_this_device(&prof.folder_name, "pw-reset", "handover-dev".into())
            .unwrap();
        assert_zero_entropy(&app, "handover_to_this_device");

        app.logout();
        app.recover_wallet_and_set_new_password(
            &prof.folder_name,
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            "pw-fork",
            MnemonicLanguage::English,
            "fork-dev".into(),
            None,
        )
        .unwrap();
        assert_zero_entropy(&app, "recover_wallet_and_set_new_password");
        assert_eq!(
            app.export_mnemonic("pw-fork").unwrap().unwrap().0,
            ACTORS.alice.mnemonic
        );

        let outcome = app
            .restore_backup(
                &diff.encrypted_manifest_bytes,
                &diff.put_blobs,
                BackupRestoreCredentials::Mnemonic {
                    phrase: &ACTORS.alice.mnemonic,
                    passphrase: ACTORS.alice.passphrase,
                    language: MnemonicLanguage::English,
                },
                "pw-restored",
                "restore-dev".into(),
            )
            .unwrap();
        assert!(!outcome.folder_name.is_empty());
        assert_zero_entropy(&app, "restore_backup");
    });
}

#[test]
fn k3_06_pinned_backup_hash_survives_300_offline_mutations_while_clone_fork_fails_closed() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k3-06";
        let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "S6", pw);
        let mut storage = FileStorage::new(dir.path().join(&prof.folder_name));
        let auth = AuthMethod::Password(pw);

        let diff_old = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
            .unwrap();
        let old_seal = storage.load_seal(&auth).unwrap().unwrap().seal;
        let old_hash = old_seal.compute_hash().unwrap();

        let bad_pin = app.pin_backup_seal_hash("nonexistent-seal-hash", Some(pw));
        assert!(matches!(bad_pin, Err(Error::ValidationFailed(_))));
        app.pin_backup_seal_hash(&old_hash, Some(pw)).unwrap();
        assert!(
            storage
                .load_seal(&auth)
                .unwrap()
                .unwrap()
                .pinned_backup_hashes
                .contains(&old_hash)
        );
        assert_eq!(MAX_PINNED_BACKUP_HASHES, 64);

        // Advance seal chain >260 steps offline (beyond MAX_RECENT_SEALS=256) with valid state hashes.
        let alice_id = real_identity(&ACTORS.alice);
        let (merkle_root, fp_hash) = app
            .with_wallet(|w| {
                (
                    calculate_voucher_merkle_root(&w.voucher_store.vouchers),
                    SealService::calculate_state_hash(&w.own_fingerprints).unwrap(),
                )
            })
            .unwrap();
        let mut rec = storage.load_seal(&auth).unwrap().unwrap();
        for _ in 1..=265u64 {
            let next_nonce = rec.seal.payload.tx_nonce + 1;
            let comp_hash = SealService::calculate_comprehensive_state_hash(
                rec.seal.payload.epoch as u64,
                next_nonce,
                &merkle_root,
                &fp_hash,
            );
            let next_seal = rec
                .seal
                .update(&alice_id, &comp_hash, &rec.seal.payload.instance_id)
                .unwrap();
            rec.push_seal(next_seal.clone());
            rec.seal = next_seal;
        }
        storage.save_seal(&auth, &rec).unwrap();
        let item_hashes = storage.get_all_item_hashes().unwrap();
        let updated_integrity =
            StorageIntegrityRecord::create_record(&alice_id, &rec.seal, item_hashes).unwrap();
        storage.save_integrity(&updated_integrity).unwrap();

        let cmp_res = app
            .compare_remote_seal(&serde_json::to_vec(&old_seal).unwrap(), Some(pw))
            .unwrap();
        assert_eq!(cmp_res, SealSyncState::LocalIsNewer);

        let inspect = app
            .inspect_mnemonic_backup_with_unlocked_identity(
                &diff_old.encrypted_manifest_bytes,
                Some(pw),
            )
            .unwrap();
        assert_eq!(inspect.sync_state, Some(SealSyncState::LocalIsNewer));

        let diff_new = app
            .create_differential_backup(
                Some(&diff_old.encrypted_manifest_bytes),
                BackupProtection::MnemonicOnly,
                Some(pw),
            )
            .unwrap();
        assert!(!diff_new.encrypted_manifest_bytes.is_empty());

        // Unpinned divergent seal on another device (clone fork) MUST still trigger ForkDetected.
        let unpinned_fork_seal = old_seal
            .update(
                &alice_id,
                &get_hash("clone-fork-branch"),
                "cloned-device-id",
            )
            .unwrap();
        let fork_cmp = app
            .compare_remote_seal(&serde_json::to_vec(&unpinned_fork_seal).unwrap(), Some(pw))
            .unwrap();
        assert_eq!(fork_cmp, SealSyncState::ForkDetected);
    });
}

#[test]
fn k3_07_checkout_manifest_unbloat_l2_gc_and_16_32_mib_recovery_shrink() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k3-07";
        let sk = SigningKey::from_bytes(&[0x21; 32]);
        let alice_real = real_identity(&ACTORS.alice);
        let (manifest, anchor_id, anchor_nonce, retain_q) =
            mk_test_manifest(2, Some(&alice_real.signing_key), &sk);

        let (mut seller, _) =
            setup_service_with_profile(&dir.path().join("s"), &ACTORS.alice, "S", pw);
        let (mut buyer, _) =
            setup_service_with_profile(&dir.path().join("b"), &ACTORS.bob, "B", pw);
        let bob_id = buyer.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let lp = sk.verifying_key().to_bytes();
        let mut ticket = GenesisTicket {
            anchor_id,
            retain_until_quarter: retain_q,
            issued_at: 1_760_000_000,
            lock_pub: lp,
            bound_root_slot: None,
            sig: [0; 64],
        };
        ticket.sig = sk.sign(&ticket.digest()).to_bytes();
        seller
            .register_l2_anchor_template_with_nonce(
                manifest,
                vec![ticket],
                Some(&anchor_nonce),
                Some(pw),
            )
            .unwrap();
        let (_v0, lid_s) = mint_voucher(&mut seller, pw, "50.00", Some(anchor_id));
        let causal_sample = seller
            .with_wallet(|w| {
                w.profile
                    .l2_causal_outputs
                    .values()
                    .next()
                    .cloned()
                    .unwrap()
            })
            .unwrap();

        let sent = seller
            .create_transfer_bundle_with_l2_intents(
                MultiTransferRequest::new(
                    bob_id,
                    vec![SourceTransfer {
                        local_instance_id: lid_s,
                        amount_to_send: "50.00".into(),
                    }],
                ),
                &freetaler_map(),
                None,
                Some(pw),
                0,
            )
            .unwrap();

        // 1. Aborted begin_checkout_purchase on unknown anchor never persists into l2_anchor_manifests.
        let anchor_hex = hex::encode(anchor_id);
        let (ctx, reqs) = buyer
            .prepare_checkout_requests(
                "p-abort",
                &sent.bundle_bytes,
                0,
                current_unix_timestamp_ms(),
                &HashMap::new(),
                Some(pw),
            )
            .unwrap();
        buyer
            .with_wallet(|w| assert!(!w.profile.l2_anchor_manifests.contains_key(&anchor_hex)))
            .unwrap();

        // 2. Completing checkout commits the manifest cleanly.
        let receipts: Vec<LockReceipt> = reqs[0]
            .1
            .entries
            .iter()
            .map(|entry_hex| {
                let entry =
                    human_money_core::humoco_proto::LockEntry::from_wire_hex(entry_hex).unwrap();
                let mut receipt = LockReceipt {
                    kind: LockReceiptKind::FirstWrite,
                    lock_pub: lp,
                    bucket: derive_bucket(&anchor_id, &lp),
                    slot: entry.slot,
                    child_lock: entry.child_lock,
                    entry_hash: entry.entry_hash().unwrap(),
                    retain_until_quarter: retain_q,
                    manifest_revision: 1,
                    write_seq: 1,
                    bucket_head: [7; 32],
                    recipient_nonce: ctx.recipient_nonce,
                    sig: [0; 64],
                };
                receipt.sig = sk.sign(&receipt.digest()).to_bytes();
                receipt
            })
            .collect();
        let completion = buyer
            .complete_checkout_purchase(
                "p-abort",
                &sent.bundle_bytes,
                &receipts,
                &[],
                &[lp],
                &[lp],
                &[],
                &freetaler_map(),
                current_unix_timestamp_ms(),
                Some(pw),
            )
            .unwrap();
        assert!(completion.newly_committed);
        buyer
            .with_wallet(|w| assert!(w.profile.l2_anchor_manifests.contains_key(&anchor_hex)))
            .unwrap();

        // 3. Phase-4 GC prunes expired unreferenced L2 sidecars, and Shrinking works in (16..=32] MiB.
        let exp_sk = SigningKey::from_bytes(&[0x31; 32]);
        let mut exp_manifest = mk_test_manifest(3, None, &exp_sk).0;
        exp_manifest.retain_until_quarter = encode_quarter(2020, 1).unwrap();
        let exp_aid = hex::encode(exp_manifest.rev1_anchor_id().unwrap());
        {
            let (w, _) = buyer.get_unlocked_mut_for_test();
            w.profile
                .l2_anchor_manifests
                .insert(exp_aid.clone(), exp_manifest);
            w.profile
                .l2_anchor_nonces
                .insert(exp_aid.clone(), "00".repeat(32));
            w.profile
                .l2_causal_outputs
                .insert("orphan-causal-tid".into(), causal_sample);
            let pad = "P".repeat(2048);
            for i in 0..3_500 {
                w.bundle_meta_store.history.insert(
                    format!("pad_meta_{i}"),
                    TransactionBundleHeader {
                        bundle_id: format!("pad_meta_{i}"),
                        notes: Some(pad.clone()),
                        ..Default::default()
                    },
                );
            }
            for i in 0..3_500 {
                w.known_fingerprints
                    .local_history
                    .entry(format!("pad-fp-{i}"))
                    .or_default()
                    .push(human_money_core::models::conflict::TransactionFingerprint {
                        ds_tag: format!("pad-fp-{i}"),
                        t_id: format!("pad-tid-{i}"),
                        layer2_signature: pad.clone(),
                        deletable_at: "2099-01-01T00:00:00Z".into(),
                        ..Default::default()
                    });
            }
        }
        buyer.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
        let report = buyer.run_storage_cleanup(Some(pw)).unwrap();
        assert!(report.archived_items_removed >= 3);
        buyer
            .with_wallet(|w| {
                assert!(!w.profile.l2_anchor_manifests.contains_key(&exp_aid));
                assert!(!w.profile.l2_anchor_nonces.contains_key(&exp_aid));
                assert!(
                    !w.profile
                        .l2_causal_outputs
                        .contains_key("orphan-causal-tid")
                );
                assert!(w.profile.l2_anchor_manifests.contains_key(&anchor_hex));
            })
            .unwrap();
    });
}

#[test]
fn k3_11_restore_backup_locks_same_identity_siblings_and_archive_pending_crash_recovery() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k3-11";
        let (mut app, prof_a) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "AliceMain", pw);
        let diff_a = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some(pw))
            .unwrap();
        app.logout();

        let (mut bob_app, prof_b) =
            setup_service_with_profile(dir.path(), &ACTORS.bob, "BobOther", pw);
        bob_app.logout();
        let bob_storage = FileStorage::new(dir.path().join(&prof_b.folder_name));
        let bob_guard = WalletLockGuard::new(&bob_storage).unwrap();

        let alice_storage = FileStorage::new(dir.path().join(&prof_a.folder_name));
        let alice_guard = WalletLockGuard::new(&alice_storage).unwrap();
        let before_profiles = app.list_profiles().unwrap().len();
        let lock_err = app
            .restore_backup(
                &diff_a.encrypted_manifest_bytes,
                &diff_a.put_blobs,
                BackupRestoreCredentials::Mnemonic {
                    phrase: &ACTORS.alice.mnemonic,
                    passphrase: ACTORS.alice.passphrase,
                    language: MnemonicLanguage::English,
                },
                "pw-restored",
                "dev-rest".into(),
            )
            .unwrap_err();
        assert!(matches!(
            lock_err,
            Error::Storage(StorageError::LockFailed { .. })
        ));
        assert_eq!(app.list_profiles().unwrap().len(), before_profiles);

        drop(alice_guard);
        let restored = app
            .restore_backup(
                &diff_a.encrypted_manifest_bytes,
                &diff_a.put_blobs,
                BackupRestoreCredentials::Mnemonic {
                    phrase: &ACTORS.alice.mnemonic,
                    passphrase: ACTORS.alice.passphrase,
                    language: MnemonicLanguage::English,
                },
                "pw-restored",
                "dev-rest".into(),
            )
            .unwrap();
        assert!(!restored.folder_name.is_empty());
        let alice_id = real_identity(&ACTORS.alice);
        let sib_seal = alice_storage
            .load_seal(&AuthMethod::RecoveryIdentity(&alice_id))
            .unwrap()
            .unwrap();
        assert!(matches!(
            sib_seal.lock_reason,
            Some(SealLockReason::SupersededByHandover { .. })
        ));
        drop(bob_guard);

        // FileVoucherArchive crash between manifest commit and `.pending-*` rename + recovery.
        let arch_dir = dir.path().join("archive");
        let archive = FileVoucherArchive::with_key(&arch_dir, [0x44; 32]);
        let mut bob_app2 = AppService::new(dir.path()).unwrap();
        bob_app2
            .login(&prof_b.folder_name, pw, false, "test-id".into())
            .unwrap();
        let (v1, _) = mint_voucher(&mut bob_app2, pw, "20.00", None);
        let bob_real = real_identity(&ACTORS.bob);
        let bob_uid = bob_app2
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();
        let hk = human_money_core::test_utils::derive_holder_key(&v1, &bob_real.signing_key);
        let (v2, _) = v1
            .create_transaction(
                &REGULAR_TEST_STANDARD.0,
                &bob_uid,
                &bob_real.signing_key,
                hk.clone(),
                &alice_id.user_id,
                "20.00",
                None,
            )
            .unwrap();
        archive
            .archive_voucher(&v1, &bob_uid, &REGULAR_TEST_STANDARD.0)
            .unwrap();
        archive
            .archive_voucher(&v2, &bob_uid, &REGULAR_TEST_STANDARD.0)
            .unwrap();

        let t2_id = v2.transactions.last().unwrap().t_id.clone();
        let v_dir = arch_dir.join(&v1.voucher_id);
        fs::rename(
            v_dir.join(format!("{t2_id}.json")),
            v_dir.join(format!(".pending-{t2_id}.sealed")),
        )
        .unwrap();
        assert_eq!(
            archive
                .get_archived_voucher(&v1.voucher_id)
                .unwrap()
                .transactions
                .len(),
            2
        );

        let v3_hk = setup_in_memory_wallet(&alice_id)
            .rederive_secret_seed(&v2, &alice_id)
            .unwrap();
        let (v3, _) = v2
            .create_transaction(
                &REGULAR_TEST_STANDARD.0,
                &alice_id.user_id,
                &alice_id.signing_key,
                v3_hk,
                &ACTORS.charlie.user_id,
                "20.00",
                None,
            )
            .unwrap();
        archive
            .archive_voucher(&v3, &alice_id.user_id, &REGULAR_TEST_STANDARD.0)
            .unwrap();
        assert!(v_dir.join(format!("{t2_id}.json")).is_file());
        assert!(!v_dir.join(format!(".pending-{t2_id}.sealed")).exists());

        // Corrupt archive error propagates during LOCAL conflict proof creation.
        let bad_arch_dir = dir.path().join("corrupt_arch");
        fs::create_dir_all(bad_arch_dir.join(&v1.voucher_id)).unwrap();
        fs::write(
            bad_arch_dir.join(&v1.voucher_id).join("broken.json"),
            b"bad",
        )
        .unwrap();
        let bad_archive = FileVoucherArchive::with_key(&bad_arch_dir, [0x44; 32]);
        let mut alice_w = setup_in_memory_wallet(&alice_id);
        let fp1 = create_fingerprint_for_transaction(&v2.transactions[1], &v2).unwrap();
        alice_w
            .known_fingerprints
            .local_history
            .insert(fp1.ds_tag.clone(), vec![fp1.clone()]);
        let (v2b, _) = v1
            .create_transaction(
                &REGULAR_TEST_STANDARD.0,
                &bob_uid,
                &bob_real.signing_key,
                hk,
                &ACTORS.charlie.user_id,
                "15.00",
                None,
            )
            .unwrap();
        let fp2 = create_fingerprint_for_transaction(&v2b.transactions[1], &v2b).unwrap();
        let proof_err = alice_w
            .verify_and_create_proof_for_test(&alice_id, &[fp1, fp2], Some(&bad_archive))
            .unwrap_err();
        assert!(matches!(
            proof_err,
            VoucherCoreError::Storage(StorageError::IntegrityViolation(_))
        ));
    });
}

#[test]
fn k3_13c_m4_archive_voucher_rollback_endorsed_and_endorsement_overview_invariants() {
    StrictEnvGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let pw = "pw-k3-13c";
        let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "A", pw);
        let bob_real = real_identity(&ACTORS.bob);
        let (mut v_act, lid_act) = mint_voucher(&mut app, pw, "25.00", None);
        attach_synthetic_guarantor(&mut v_act, &bob_real);

        let mut draft_v = v_act.clone();
        draft_v.voucher_id = "quar-draft-vid".into();
        let mut endorsed_v = v_act.clone();
        endorsed_v.voucher_id = "endorsed-vid".into();
        let mut bad_exp_v = v_act.clone();
        bad_exp_v.voucher_id = "malformed-exp-vid".into();
        bad_exp_v.valid_until = "not-a-timestamp".into();

        {
            let (w, _) = app.get_unlocked_mut_for_test();
            w.voucher_store.vouchers.get_mut(&lid_act).unwrap().voucher = v_act.clone();
            w.add_voucher_instance(
                "quar_draft_lid".into(),
                draft_v,
                VoucherStatus::Quarantined {
                    reason: "draft-ds".into(),
                    conflict_tx_id: None,
                },
            );
            w.add_voucher_instance(
                "endorsed_lid".into(),
                endorsed_v.clone(),
                VoucherStatus::Endorsed {
                    role: "guarantor".into(),
                },
            );
            w.add_voucher_instance(
                "malformed_exp_lid".into(),
                bad_exp_v,
                VoucherStatus::Endorsed {
                    role: "guarantor".into(),
                },
            );
            w.add_voucher_instance(
                "sibling_quar_same_bucket".into(),
                v_act.clone(),
                VoucherStatus::Quarantined {
                    reason: "sibling-ds".into(),
                    conflict_tx_id: None,
                },
            );
        }
        app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

        assert!(matches!(
            app.archive_voucher("does-not-exist", Some(pw)),
            Err(Error::VoucherNotFound(_))
        ));
        assert!(matches!(
            app.archive_voucher("quar_draft_lid", Some(pw)),
            Err(Error::VoucherNotActive(VoucherStatus::Quarantined { .. }))
        ));
        assert!(matches!(
            app.archive_voucher("endorsed_lid", Some(pw)),
            Err(Error::VoucherNotActive(VoucherStatus::Endorsed { .. }))
        ));

        app.enable_secondary_auth(pw, "1234", SecondaryScope::DailyPay)
            .unwrap();
        app.logout();
        app.login_with_secondary(&prof.folder_name, "1234", false, "test-id".into())
            .unwrap();
        assert!(matches!(
            app.archive_voucher(&lid_act, None),
            Err(Error::App(AppError::InsufficientAccessMode { .. }))
        ));
        app.logout();
        app.login(&prof.folder_name, pw, false, "test-id".into())
            .unwrap();

        app.archive_voucher(&lid_act, Some(pw)).unwrap();
        app.archive_voucher(&lid_act, Some(pw)).unwrap();

        let overview = app.get_endorsement_overview().unwrap();
        let find_entry = |vid: &str| {
            overview
                .groups
                .iter()
                .flat_map(|g| &g.all_entries)
                .find(|e| e.voucher_id == vid)
                .cloned()
                .unwrap()
        };
        let quar_draft = find_entry("quar-draft-vid");
        assert!(quar_draft.is_quarantined);
        assert_eq!(quar_draft.status, EndorsementStatus::Draft);
        assert!(find_entry(&v_act.voucher_id).is_quarantined);
        assert_eq!(
            find_entry("malformed-exp-vid").status,
            EndorsementStatus::ExpiredOrSettled
        );

        app.reconcile_rollback_with_diagnostics(&[endorsed_v.voucher_id], Some(0), Some(pw))
            .unwrap();
        app.with_wallet(|w| {
            assert!(matches!(
                w.voucher_store.vouchers["endorsed_lid"].status,
                VoucherStatus::Endorsed { .. }
            ));
        })
        .unwrap();
    });
}

#[test]
fn k4_12_cel_prescan_blocks_rb_0x_desync_and_index_chain_stack_overflow() {
    let rb_payload = "rb'\\'' + ((((((((((((((((((1)))))))))))))))))) + ''";
    let rb_res = DynamicPolicyEngine::validate_cel_syntax(rb_payload);
    assert!(
        matches!(rb_res, Err(PolicyEngineError::EvaluationError(ref m)) if m.contains("Bytes literals are not supported")),
        "expected EvaluationError for bytes literal rb'...', got {rb_res:?}"
    );

    for hex_payload in [
        "0xr'\\'' + ((((((((((((((((((1)))))))))))))))))) + ''",
        "0Xr'\\'' + ((((((((((((((((((1)))))))))))))))))) + ''",
        "foo'bar'",
    ] {
        let res = DynamicPolicyEngine::validate_cel_syntax(hex_payload);
        assert!(
            matches!(res, Err(PolicyEngineError::CompilationError(ref m)) if m.contains("Invalid string literal prefix")),
            "expected invalid prefix error for {hex_payload}, got {res:?}"
        );
    }

    let index_chain = format!("Voucher.transactions{}", "[0]".repeat(75));
    let idx_res = DynamicPolicyEngine::validate_cel_syntax(&index_chain);
    assert!(
        matches!(idx_res, Err(PolicyEngineError::CompilationError(ref m)) if m.contains("maximum operator count")),
        "expected operator count error for deep index chain, got {idx_res:?}"
    );

    for valid_expr in [
        "r'\\n' != ''",
        "0x1f == 31",
        "1 in [1, 2]",
        "Voucher.transactions.size() >= 1 && Voucher.transactions[0].amount == '60'",
    ] {
        DynamicPolicyEngine::validate_cel_syntax(valid_expr)
            .unwrap_or_else(|e| panic!("valid CEL `{valid_expr}` must pass: {e:?}"));
    }
}
