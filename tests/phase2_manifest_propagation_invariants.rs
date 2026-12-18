//! Fail-First Regression Tests for `#13b` & `#18e-2` (Manifest Propagation & Same-Rev Locator Merge).
//!
//! 1. `#13b`: Unresolved `L2SendIntent` and incomplete `CheckoutPurchase` must upgrade on ANY
//!    manifest arrival (`receive_bundle`, `prepare_checkout_challenge`, `update_l2_anchor_manifest`,
//!    and `register_l2_anchor_manifest`), pruning obsolete prior-revision receipts and never
//!    early-aborting when `l2_anchor_manifests` is already at Rev 2 while an intent lags at Rev 1.
//! 2. `#18e-2`: Parallel signed same-revision locator relocations merge cleanly across Core
//!    ingress/checkout/registration paths, preserving same-rev `collected_receipts`, while
//!    conflicting same-revision manifests fail closed cleanly (never swallowed by `_ => None`).

use std::collections::{BTreeMap, HashMap};

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::error::{Error, ValidationError};
use human_money_core::models::layer2_api::{
    AnchorManifest, GenesisTicket, LockReceipt, LockReceiptKind,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition};
use human_money_core::services::l2_gateway::sign_root_mig_auth;
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, build_creator_rotation_proposal,
};
use human_money_core::test_utils::{
    ACTORS, FREETALER_STANDARD, setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use humoco_proto::{
    AnchorAuthority, CommitteeSignature, ImportAck, MigrationCert, MigrationProposal, NominatedBy,
    ServerEntry, compute_import_union_state_hash, derive_bucket, derive_slot, encode_quarter,
    format_lock_delegate_message,
};
use tempfile::TempDir;

struct SignatureBypassGuard {
    prev: bool,
}

impl SignatureBypassGuard {
    fn run<T>(f: impl FnOnce() -> T) -> T {
        let prev = human_money_core::is_signature_bypass_active();
        let guard = Self { prev };
        human_money_core::set_signature_bypass(false);
        let out = f();
        drop(guard);
        out
    }
}

impl Drop for SignatureBypassGuard {
    fn drop(&mut self) {
        human_money_core::set_signature_bypass(self.prev);
    }
}

fn relocate_server_entry(entry: &ServerEntry, sk: &SigningKey, suffix: &str) -> ServerEntry {
    let mut updated = entry.clone();
    updated.write_url = format!("https://{suffix}.example/sync.php");
    updated.read_url = format!("https://{suffix}.example/humoco_sync_data");
    updated.locator_issued_at = entry.locator_issued_at + 100;
    let msg = format_lock_delegate_message(
        &updated.admin_pub,
        &updated.lock_pub,
        &updated.write_url,
        &updated.read_url,
        updated.locator_issued_at,
    );
    updated.locator_sig = sk.sign(msg.as_bytes()).to_bytes();
    updated
}

fn make_rev2_manifest(
    anchor_id: &[u8; 32],
    rev1: &AnchorManifest,
    old_keys: &[&SigningKey],
    new_keys: &[&SigningKey],
    new_servers: Vec<ServerEntry>,
    cmig: &SigningKey,
) -> AnchorManifest {
    make_rev2_manifest_at(
        anchor_id,
        rev1,
        old_keys,
        new_keys,
        new_servers,
        cmig,
        1_760_300_000,
    )
}

fn make_rev2_manifest_at(
    anchor_id: &[u8; 32],
    rev1: &AnchorManifest,
    old_keys: &[&SigningKey],
    new_keys: &[&SigningKey],
    new_servers: Vec<ServerEntry>,
    cmig: &SigningKey,
    ts_secs: u64,
) -> AnchorManifest {
    let proposal: MigrationProposal = build_creator_rotation_proposal(
        *anchor_id,
        rev1,
        rev1.threshold,
        new_servers,
        ts_secs,
        cmig,
    )
    .unwrap();
    let prop_hash = proposal.core_digest().unwrap();
    let state_hash =
        compute_import_union_state_hash(anchor_id, proposal.to_rev, None, &Default::default())
            .unwrap();
    let acks: Vec<ImportAck> = new_keys
        .iter()
        .map(|sk| {
            let mut ack = ImportAck {
                anchor_id: *anchor_id,
                proposal_hash: prop_hash,
                to_rev: proposal.to_rev,
                imported_state_hash: state_hash,
                retain_until_quarter: proposal.retain_until_quarter,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: ts_secs + 10,
                sig: [0; 64],
            };
            ack.sig = sk.sign(&ack.digest()).to_bytes();
            ack
        })
        .collect();
    let commit_digest =
        MigrationCert::commit_digest(anchor_id, &prop_hash, proposal.to_rev, &state_hash);
    let commit_sigs: Vec<CommitteeSignature> = old_keys
        .iter()
        .take(usize::from(rev1.threshold))
        .map(|sk| CommitteeSignature {
            lock_pub: sk.verifying_key().to_bytes(),
            committed_at: ts_secs + 10,
            sig: sk.sign(&commit_digest).to_bytes(),
        })
        .collect();
    let (rev2, _) =
        assemble_migrated_manifest(rev1, anchor_id, proposal, state_hash, acks, commit_sigs)
            .unwrap();
    rev2
}

struct Phase2Env {
    alice: AppService,
    bob: AppService,
    keys: [SigningKey; 4],
    cmig: SigningKey,
    rev1: AnchorManifest,
    rev2: AnchorManifest,
    anchor_id: [u8; 32],
    standards: HashMap<String, String>,
    alice_lid: String,
    bundle_from_bob_v1: Vec<u8>,
    bundle_rev2_from_bob: Vec<u8>,
}

fn setup_phase2_env(root: &std::path::Path) -> Phase2Env {
    let pw = "pw";
    let (mut alice, _) =
        setup_service_with_profile(&root.join("alice"), &ACTORS.alice, "Alice", pw);
    let (mut bob, _) = setup_service_with_profile(&root.join("bob"), &ACTORS.bob, "Bob", pw);
    let keys = [
        SigningKey::from_bytes(&[71; 32]),
        SigningKey::from_bytes(&[72; 32]),
        SigningKey::from_bytes(&[73; 32]),
        SigningKey::from_bytes(&[74; 32]),
    ];
    let cmig = SigningKey::from_bytes(&[75; 32]);
    let gmig = SigningKey::from_bytes(&[76; 32]);
    let retain_q = encode_quarter(2035, 4).unwrap();
    let rev1 = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![
            signed_server_entry(
                "https://s1.example/sync.php",
                "https://s1.example/locks",
                &keys[0],
                keys[0].verifying_key().to_bytes(),
                NominatedBy::Creator,
            ),
            signed_server_entry(
                "https://s2.example/sync.php",
                "https://s2.example/locks",
                &keys[1],
                keys[1].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
            signed_server_entry(
                "https://s3.example/sync.php",
                "https://s3.example/locks",
                &keys[2],
                keys[2].verifying_key().to_bytes(),
                NominatedBy::Cosigner(0),
            ),
        ],
        authority: AnchorAuthority {
            creator_mig_pub: cmig.verifying_key().to_bytes(),
            cosigner_mig_pubs: vec![gmig.verifying_key().to_bytes()],
        },
        migration_chain: vec![],
        issued_at_ms: 1_760_000_000_000,
        retain_until_quarter: retain_q,
    };
    let s4 = signed_server_entry(
        "https://s4.example/sync.php",
        "https://s4.example/locks",
        &keys[3],
        keys[3].verifying_key().to_bytes(),
        NominatedBy::Creator,
    );
    let anchor_id = rev1.rev1_anchor_id().unwrap();
    let rev2 = make_rev2_manifest(
        &anchor_id,
        &rev1,
        &[&keys[0], &keys[1]],
        &[&keys[3], &keys[1], &keys[2]],
        vec![s4, rev1.servers[1].clone(), rev1.servers[2].clone()],
        &cmig,
    );
    let tickets: Vec<GenesisTicket> = keys
        .iter()
        .map(|sk| {
            let mut t = GenesisTicket {
                anchor_id,
                retain_until_quarter: retain_q,
                issued_at: 1_760_000_000,
                lock_pub: sk.verifying_key().to_bytes(),
                bound_root_slot: None,
                sig: [0; 64],
            };
            t.sig = sk.sign(&t.digest()).to_bytes();
            t
        })
        .collect();
    alice
        .register_l2_anchor_template(rev1.clone(), tickets[..3].to_vec(), Some(pw))
        .unwrap();
    bob.register_l2_anchor_template(rev1.clone(), tickets[..3].to_vec(), Some(pw))
        .unwrap();

    let std_toml = std::fs::read_to_string(format!(
        "{}/voucher_standards/freetaler_v1/standard.toml",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let standards = HashMap::from([(
        FREETALER_STANDARD.0.immutable.identity.uuid.clone(),
        std_toml.clone(),
    )]);

    let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let bob_id = bob.with_wallet(|w| w.get_user_id().to_string()).unwrap();

    // Voucher 1 created by Alice -> split transfer (40 -> Bob, 60 -> Alice change intent at Rev 1)
    let v1 = alice
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "100.00".into(),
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
    let root_slot1 = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(
            &v1.transactions[0].t_id,
            "id",
        )
        .unwrap(),
    );
    let gen_pub1 = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        v1.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    alice
        .register_l2_root_mig_sig(
            &v1.transactions[0].t_id,
            sign_root_mig_auth(&cmig, &anchor_id, &root_slot1, &gen_pub1),
            Some(pw),
        )
        .unwrap();
    let v1_lid = alice
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, i)| i.voucher.voucher_id == v1.voucher_id)
                .unwrap()
                .0
                .clone()
        })
        .unwrap();
    let res1 = alice
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                bob_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v1_lid.clone(),
                    amount_to_send: "40.00".into(),
                }],
            ),
            &standards,
            None,
            Some(pw),
            0,
        )
        .unwrap();
    let _ = res1;

    // Record 1 Rev-1 receipt on Alice's send intent from keys[0] (replaced in Rev 2!)
    let intent = alice.pending_l2_send_intent(&v1_lid).unwrap();
    let target = intent.entries.last().unwrap();
    let lp0 = keys[0].verifying_key().to_bytes();
    let mut r1 = LockReceipt {
        kind: LockReceiptKind::FirstWrite,
        lock_pub: lp0,
        bucket: derive_bucket(&anchor_id, &lp0),
        slot: target.slot,
        child_lock: target.child_lock,
        entry_hash: target.entry_hash().unwrap(),
        retain_until_quarter: rev1.retain_until_quarter,
        manifest_revision: 1,
        write_seq: 1,
        bucket_head: [0x11; 32],
        recipient_nonce: [0x22; 32],
        sig: [0; 64],
    };
    r1.sig = keys[0].sign(&r1.digest()).to_bytes();
    alice
        .record_intent_server_receipts(&v1_lid, &[0x22; 32], &[r1], &[], 100, Some(pw))
        .unwrap();

    // Voucher 1b created by Bob at Rev 1 -> sent to Alice so Alice has a Rev-1 checkout purchase
    let v_bob_v1 = bob
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(bob_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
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
    let v_bob_v1_lid = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, i)| i.voucher.voucher_id == v_bob_v1.voucher_id)
                .unwrap()
                .0
                .clone()
        })
        .unwrap();
    let root_slot_b1 = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(
            &v_bob_v1.transactions[0].t_id,
            "id",
        )
        .unwrap(),
    );
    let gen_pub_b1 = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        v_bob_v1.transactions[0]
            .sender_ephemeral_pub
            .as_deref()
            .unwrap(),
        "gp",
    )
    .unwrap();
    bob.register_l2_root_mig_sig(
        &v_bob_v1.transactions[0].t_id,
        sign_root_mig_auth(&cmig, &anchor_id, &root_slot_b1, &gen_pub_b1),
        Some(pw),
    )
    .unwrap();
    let res_bob_v1 = bob
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                alice_id.clone(),
                vec![SourceTransfer {
                    local_instance_id: v_bob_v1_lid,
                    amount_to_send: "50.00".into(),
                }],
            ),
            &standards,
            None,
            Some(pw),
            0,
        )
        .unwrap();

    // Voucher 2 created by Bob (with Rev 2 manifest cached) -> sends bundle carrying Rev 2 to Alice!
    let v2 = bob
        .create_new_voucher(
            &std_toml,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(bob_id),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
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
    let v2_lid = bob
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .iter()
                .find(|(_, i)| i.voucher.voucher_id == v2.voucher_id)
                .unwrap()
                .0
                .clone()
        })
        .unwrap();
    let root_slot2 = derive_slot(
        &anchor_id,
        &human_money_core::services::crypto::decode_bs58_fixed::<32>(
            &v2.transactions[0].t_id,
            "id",
        )
        .unwrap(),
    );
    let gen_pub2 = human_money_core::services::crypto::decode_bs58_fixed::<32>(
        v2.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
        "gp",
    )
    .unwrap();
    bob.register_l2_root_mig_sig(
        &v2.transactions[0].t_id,
        sign_root_mig_auth(&cmig, &anchor_id, &root_slot2, &gen_pub2),
        Some(pw),
    )
    .unwrap();
    bob.update_l2_anchor_manifest(rev2.clone(), Some(pw))
        .unwrap();
    let res2 = bob
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest::new(
                alice_id,
                vec![SourceTransfer {
                    local_instance_id: v2_lid,
                    amount_to_send: "50.00".into(),
                }],
            ),
            &standards,
            None,
            Some(pw),
            0,
        )
        .unwrap();

    Phase2Env {
        alice,
        bob,
        keys,
        cmig,
        rev1,
        rev2,
        anchor_id,
        standards,
        alice_lid: v1_lid,
        bundle_from_bob_v1: res_bob_v1.bundle_bytes,
        bundle_rev2_from_bob: res2.bundle_bytes,
    }
}

#[test]
fn test_receive_bundle_with_rev2_manifest_updates_pending_send_intents_and_drops_rev1_receipts() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        // Create an incomplete checkout purchase on Alice at Rev 1 before Rev 2 arrives
        env.alice
            .begin_checkout_purchase(
                "chk-1",
                &env.bundle_from_bob_v1,
                1_760_000_000_000,
                Some("pw"),
            )
            .unwrap();

        env.alice
            .receive_bundle(
                &env.bundle_rev2_from_bob,
                &env.standards,
                None,
                Some("pw"),
                false,
            )
            .unwrap();

        let anchor_hex = hex::encode(env.anchor_id);
        env.alice
            .with_wallet(|w| {
                assert_eq!(w.profile.l2_anchor_manifests[&anchor_hex].revision, 2);
                let intent = &w.profile.l2_send_intents[&env.alice_lid];
                assert_eq!(
                    intent.manifest.revision, 2,
                    "#13b: receive_bundle must upgrade pending send intent to Rev 2"
                );
                assert!(
                    intent.collected_receipts.is_empty(),
                    "#13b: obsolete Rev 1 receipt from removed server must be dropped"
                );
                assert_eq!(
                    w.profile.l2_checkout_purchases["chk-1"].contexts[0]
                        .manifest
                        .revision,
                    2
                );
            })
            .unwrap();
    });
}

#[test]
fn test_prepare_checkout_challenge_with_rev2_manifest_updates_pending_send_intents() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        let now_ms = 1_760_400_000_000u64;
        env.alice
            .begin_checkout_purchase("chk-2", &env.bundle_rev2_from_bob, now_ms, Some("pw"))
            .unwrap();
        env.alice
            .with_wallet(|w| {
                let intent = &w.profile.l2_send_intents[&env.alice_lid];
                assert_eq!(
                    intent.manifest.revision, 2,
                    "#13b: begin_checkout_purchase must upgrade lagging send intents"
                );
                assert!(intent.collected_receipts.is_empty());
            })
            .unwrap();
    });
}

#[test]
fn test_update_l2_anchor_manifest_heals_lagging_intent_even_when_cache_already_at_rev2() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        let anchor_hex = hex::encode(env.anchor_id);
        // Simulate cache already upgraded to Rev 2 while intent lagged behind at Rev 1
        env.alice
            .get_wallet_mut()
            .unwrap()
            .profile
            .l2_anchor_manifests
            .insert(anchor_hex, env.rev2.clone());
        env.alice
            .flush_wallet_and_seal_for_test(Some("pw"))
            .unwrap();

        env.alice
            .update_l2_anchor_manifest(env.rev2.clone(), Some("pw"))
            .unwrap();
        env.alice
            .with_wallet(|w| {
                let intent = &w.profile.l2_send_intents[&env.alice_lid];
                assert_eq!(intent.manifest.revision, 2, "#13b: update_l2_anchor_manifest must heal lagging intent instead of early-Abort");
                assert!(intent.collected_receipts.is_empty());
            })
            .unwrap();
    });
}

#[test]
fn test_same_revision_locator_update_preserves_intent_collected_receipts() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        let mut moved_rev1 = env.rev1.clone();
        moved_rev1.servers[0] = relocate_server_entry(&env.rev1.servers[0], &env.keys[0], "s1-new");

        env.alice
            .update_l2_anchor_manifest(moved_rev1, Some("pw"))
            .unwrap();
        env.alice
            .with_wallet(|w| {
                let intent = &w.profile.l2_send_intents[&env.alice_lid];
                assert_eq!(
                    intent.manifest.servers[0].write_url,
                    "https://s1-new.example/sync.php"
                );
                assert_eq!(
                    intent.collected_receipts.len(),
                    1,
                    "Same-rev locator move must preserve collected_receipts"
                );
            })
            .unwrap();
    });
}

#[test]
fn test_select_best_verified_manifest_merges_parallel_same_rev_locators_and_rejects_conflict() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        let anchor_hex = hex::encode(env.anchor_id);
        // Wallet has Rev 1 with S2 relocated
        let mut wallet_rev1 = env.rev1.clone();
        wallet_rev1.servers[1] =
            relocate_server_entry(&env.rev1.servers[1], &env.keys[1], "s2-wallet");
        env.alice
            .update_l2_anchor_manifest(wallet_rev1, Some("pw"))
            .unwrap();

        // Bundle has Rev 1 with S1 relocated
        let mut bundle_rev1 = env.rev1.clone();
        bundle_rev1.servers[0] =
            relocate_server_entry(&env.rev1.servers[0], &env.keys[0], "s1-bundle");
        let bob_voucher = env
            .bob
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
        let alice_id = env
            .alice
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();
        let (bundle_bytes, _) = human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks(
            &ACTORS.bob.identity,
            vec![bob_voucher.clone()],
            &alice_id,
            None,
            Vec::new(),
            Vec::new(),
            None,
            BTreeMap::new(),
            BTreeMap::from([(anchor_hex.clone(), bundle_rev1)]),
            Vec::new(),
            BTreeMap::new(),
            Vec::new(),
            None,
            None,
        )
        .unwrap();

        let targets = env
            .alice
            .inspect_incoming_bundle_outgoing_targets(&bundle_bytes)
            .unwrap();
        assert_eq!(targets.len(), 1);
        assert!(
            targets[0]
                .1
                .server_paths
                .iter()
                .any(|(s, _)| s.write_url.contains("s1-bundle")),
            "#18e-2: merged manifest must keep newer S1 bundle locator"
        );
        assert!(
            targets[0]
                .1
                .server_paths
                .iter()
                .any(|(s, _)| s.write_url.contains("s2-wallet")),
            "#18e-2: merged manifest must keep newer S2 wallet locator"
        );

        // Conflicting same-rev manifest (same locator timestamp, forged locator sig) -> must fail closed!
        let mut bad_rev1 = env.rev1.clone();
        bad_rev1.servers[0].write_url = "https://forged.example/sync.php".into();
        let bad_key = SigningKey::from_bytes(&[99; 32]);
        bad_rev1.servers[0].locator_sig = bad_key.sign(b"wrong").to_bytes();
        let (bad_bundle, _) = human_money_core::services::bundle_processor::create_and_encrypt_bundle_with_sync_locks(
            &ACTORS.bob.identity,
            vec![bob_voucher],
            &alice_id,
            None,
            Vec::new(),
            Vec::new(),
            None,
            BTreeMap::new(),
            BTreeMap::from([(anchor_hex, bad_rev1)]),
            Vec::new(),
            BTreeMap::new(),
            Vec::new(),
            None,
            None,
        )
        .unwrap();
        let err = env
            .alice
            .inspect_incoming_bundle_outgoing_targets(&bad_bundle)
            .expect_err("conflicting same-rev manifest must be rejected");
        assert!(matches!(
            err,
            Error::Validation(ValidationError::SecurityViolation(_))
        ));
    });
}

#[test]
fn test_register_l2_anchor_manifest_accepts_same_rev_locator_update() {
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        let mut moved_rev1 = env.rev1.clone();
        moved_rev1.servers[0] =
            relocate_server_entry(&env.rev1.servers[0], &env.keys[0], "s1-reg-moved");

        env.alice
            .register_l2_anchor_template(moved_rev1, vec![], Some("pw"))
            .unwrap();
        env.alice
            .with_wallet(|w| {
                assert_eq!(
                    w.profile.l2_anchor_manifests[&hex::encode(env.anchor_id)].servers[0].write_url,
                    "https://s1-reg-moved.example/sync.php"
                );
            })
            .unwrap();
    });
}

#[test]
fn test_prepare_checkout_challenge_existing_purchase_rejects_conflicting_same_rev_cached_manifest()
{
    SignatureBypassGuard::run(|| {
        let dir = TempDir::new().unwrap();
        let mut env = setup_phase2_env(dir.path());
        let now_ms = 1_760_000_000_000u64;
        env.alice
            .begin_checkout_purchase(
                "chk-conflict",
                &env.bundle_rev2_from_bob,
                now_ms,
                Some("pw"),
            )
            .unwrap();

        let rev2_alt = make_rev2_manifest_at(
            &env.anchor_id,
            &env.rev1,
            &[&env.keys[0], &env.keys[1]],
            &[&env.keys[3], &env.keys[1], &env.keys[2]],
            env.rev2.servers.clone(),
            &env.cmig,
            1_760_305_000,
        );
        let anchor_hex = hex::encode(env.anchor_id);
        env.alice
            .get_wallet_mut()
            .unwrap()
            .profile
            .l2_anchor_manifests
            .insert(anchor_hex, rev2_alt);
        env.alice
            .flush_wallet_and_seal_for_test(Some("pw"))
            .unwrap();

        let err = env
            .alice
            .begin_checkout_purchase(
                "chk-conflict",
                &env.bundle_rev2_from_bob,
                now_ms + 1_000,
                Some("pw"),
            )
            .expect_err("conflicting same-rev cached manifest must not be silently swallowed");
        assert!(matches!(
            err,
            Error::Validation(ValidationError::SecurityViolation(_))
        ));
    });
}
