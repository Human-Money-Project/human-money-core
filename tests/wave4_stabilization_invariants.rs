//! Wave-4 Stabilization Invariant Tests for `human-money-core`.

use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;

use chrono::{Duration, Utc};
use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::error::{Error, ValidationError, VoucherCoreError, WalletError};
use human_money_core::humoco_proto::{
    AnchorAuthority, AnchorManifest, CommitteeSignature, GenesisTicket, ImportAck, LockReceipt,
    LockReceiptKind, MigrationCert, NominatedBy, QuorumCertificate, encode_quarter,
    rotation::compute_import_union_state_hash,
};
use human_money_core::models::backup::{BackupProtection, BackupRestoreCredentials};
use human_money_core::models::conflict::{ProofOfDoubleSpend, TrustStatus};
use human_money_core::models::layer2_api::{
    L2ProcessingOutcome, ObservedSlotState, VoucherReconciliationResult,
};
use human_money_core::models::profile::{FinalizedHopEntry, PublicProfile};
use human_money_core::models::signature::{DetachedSignature, KnownSignatureRole};
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::models::voucher_standard_definition::{
    BUILTIN_MINUTO_V1_TOML, PrivacyMode as StandardPrivacyMode, VoucherStandardDefinition,
};
use human_money_core::services::bundle_processor::open_and_verify_bundle;
use human_money_core::services::conflict_manager::{
    ForeignGossipOutcome, create_fingerprint_for_transaction, create_proof_of_double_spend,
    insert_foreign_gossip_trace, resign_proof_of_double_spend, verify_reporter_signature,
};
use human_money_core::services::l2_causality::create_output_proof;
use human_money_core::services::l2_gateway::{
    CheckoutTrustPolicy, ExpectedHopLock, build_hop_lock_entry, compute_voucher_expected_hop_locks,
    derive_anchor_mig_signing_key, effective_trusted_servers_for_voucher,
    evaluate_voucher_chain_checkout, merge_verified_voucher_l2_sidecars,
};
use human_money_core::services::l2_rotation::{
    assemble_migrated_manifest, build_creator_rotation_proposal,
};
use human_money_core::services::utils::{now_utc, set_mock_time};
use human_money_core::services::voucher_validation::{
    parse_canonical_decimal_amount, validate_voucher_against_standard,
};
use human_money_core::storage::{AuthMethod, StorageError};
use human_money_core::test_utils::{
    ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, create_custom_standard,
    create_guarantor_signature_with_time, derive_holder_key, setup_in_memory_wallet,
    setup_service_with_profile, signed_server_entry,
};
use human_money_core::wallet::instance::VoucherStatus;
use human_money_core::wallet::types::{MultiTransferRequest, SourceTransfer};
use human_money_core::{UserIdentity, VoucherInstance};
use tempfile::TempDir;

struct MockTimeGuard;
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

fn mk_committee_3(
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
    let m = AnchorManifest {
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
    let aid = m.rev1_anchor_id().unwrap();
    (m, keys, aid)
}

fn mk_tickets(
    anchor_id: [u8; 32],
    retain_q: u16,
    issued_at: u64,
    keys: &[&SigningKey],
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

#[allow(clippy::too_many_arguments)]
fn sign_rcpt(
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
        bucket: human_money_core::humoco_proto::derive_bucket(anchor_id, &lp),
        slot,
        child_lock,
        entry_hash,
        retain_until_quarter: retain_q,
        manifest_revision: rev,
        write_seq: if kind == LockReceiptKind::FirstWrite {
            1
        } else {
            0
        },
        bucket_head: [0x44; 32],
        recipient_nonce: nonce,
        sig: [0; 64],
    };
    r.sig = sk.sign(&r.digest()).to_bytes();
    r
}

fn setup_anchored_on_app(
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
    let (m, keys, aid) = mk_committee_3(
        seed,
        cmig.verifying_key().to_bytes(),
        gmig.verifying_key().to_bytes(),
        retain_q,
    );
    let tickets = mk_tickets(
        aid,
        retain_q,
        1_760_000_000,
        &[&keys[0], &keys[1], &keys[2]],
    );
    app.register_l2_anchor_template_with_nonce(m.clone(), tickets.clone(), Some(nonce), Some(pw))
        .unwrap();
    (m, tickets, keys, aid, cmig)
}

fn mint_anchored_voucher(
    app: &mut AppService,
    pw: &str,
    anchor_id: [u8; 32],
    amount: &str,
    validity_duration: &str,
) -> (Voucher, String) {
    let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: amount.into(),
                    ..Default::default()
                },
                validity_duration: Some(validity_duration.into()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let g = &ACTORS.male_guarantor;
    let gsig = create_guarantor_signature_with_time(
        &v,
        &g.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    let gw = setup_in_memory_wallet(&g.identity);
    let bytes = gw
        .create_detached_signature_response(
            &g.identity,
            &v,
            DetachedSignature::new(gsig),
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    let lid = app
        .process_and_attach_signature(&bytes, &stds_map(), None, Some(pw))
        .unwrap();
    let stored = app
        .with_wallet(|w| w.voucher_store.vouchers[&lid].voucher.clone())
        .unwrap();
    (stored, lid)
}

fn create_short_lived_victim_proof(
    offender_identity: &UserIdentity,
    reporter_identity: &UserIdentity,
) -> (ProofOfDoubleSpend, Voucher) {
    let (std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |d| {
        d.immutable.identity.uuid = "W4-VICTIM".to_string();
        d.immutable.issuance.validity_duration_range = vec!["P1Y".into(), "P10Y".into()];
        d.immutable.issuance.issuance_minimum_validity_duration = "P1Y".into();
        d.immutable.issuance.round_up_validity_to = None;
        d.immutable.features.allow_partial_transfers = true;
        d.immutable.features.privacy_mode = StandardPrivacyMode::Public;
    });
    let mut off_w = setup_in_memory_wallet(offender_identity);
    let mut v0 = off_w
        .create_new_voucher(
            offender_identity,
            &std_def,
            &std_hash,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(offender_identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
        )
        .unwrap();
    let g1 = create_guarantor_signature_with_time(
        &v0,
        &ACTORS.male_guarantor.identity,
        "M",
        "guarantor",
        "1",
        &v0.creation_date,
    );
    let g2 = create_guarantor_signature_with_time(
        &v0,
        &ACTORS.female_guarantor.identity,
        "F",
        "guarantor",
        "2",
        &v0.creation_date,
    );
    v0.signatures.push(g1);
    v0.signatures.push(g2);

    let (v_bob, _) = v0
        .create_transaction(
            &std_def,
            &offender_identity.user_id,
            &offender_identity.signing_key,
            derive_holder_key(&v0, &offender_identity.signing_key),
            &ACTORS.bob.identity.user_id,
            "20",
            None,
        )
        .unwrap();
    let (v_rep, _) = v0
        .create_transaction(
            &std_def,
            &offender_identity.user_id,
            &offender_identity.signing_key,
            derive_holder_key(&v0, &offender_identity.signing_key),
            &reporter_identity.user_id,
            "30",
            None,
        )
        .unwrap();
    let tx_a = v_bob.transactions[1].clone();
    let tx_b = v_rep.transactions[1].clone();
    let fp_a = create_fingerprint_for_transaction(&tx_a, &v_bob).unwrap();
    let fp_b = create_fingerprint_for_transaction(&tx_b, &v_rep).unwrap();
    let mut proof = create_proof_of_double_spend(
        offender_identity.user_id.clone(),
        v0.transactions[0].t_id.clone(),
        fp_a.ds_tag.clone(),
        vec![tx_a, tx_b],
        v0.valid_until.clone(),
        reporter_identity,
        false,
    )
    .unwrap();
    proof.fingerprints = vec![fp_a, fp_b];
    resign_proof_of_double_spend(&mut proof, reporter_identity).unwrap();
    (proof, v_bob)
}

fn build_final_checkout_context(
    creator_wallet: &human_money_core::Wallet,
    v: &Voucher,
    manifest: &AnchorManifest,
    keys: &[SigningKey; 3],
    anchor_id: [u8; 32],
    nonce: [u8; 32],
) -> (Vec<ExpectedHopLock>, Vec<LockReceipt>) {
    let init_tid = v.transactions[0].t_id.clone();
    let init_mig_sig = creator_wallet
        .profile
        .l2_root_mig_sigs
        .get(&init_tid)
        .and_then(|h| human_money_core::humoco_proto::types::decode_hex_fixed::<64>(h).ok());
    let expected_hops = compute_voucher_expected_hop_locks(
        v,
        &creator_wallet.profile.l2_causal_outputs,
        init_mig_sig,
    )
    .unwrap();
    let mut receipts = Vec::new();
    for hop in &expected_hops {
        for sk in keys {
            receipts.push(sign_rcpt(
                sk,
                LockReceiptKind::FirstWrite,
                &anchor_id,
                manifest.retain_until_quarter,
                manifest.revision,
                hop.slot,
                hop.child_lock,
                hop.expected_entry_hash,
                nonce,
            ));
        }
    }
    (expected_hops, receipts)
}

fn build_rev2_with_servers(
    anchor_id: &[u8; 32],
    rev1: &AnchorManifest,
    rev1_keys: &[SigningKey; 3],
    cmig: &SigningKey,
    new_servers: Vec<human_money_core::humoco_proto::ServerEntry>,
    new_keys: &[&SigningKey],
    proposed_at: u64,
) -> AnchorManifest {
    let prop = build_creator_rotation_proposal(
        *anchor_id,
        rev1,
        rev1.threshold,
        new_servers,
        proposed_at,
        cmig,
    )
    .unwrap();
    let ph = prop.core_digest().unwrap();
    let sh = compute_import_union_state_hash(anchor_id, 2, None, &BTreeMap::new()).unwrap();
    let acks: Vec<_> = new_keys
        .iter()
        .map(|sk| {
            let mut a = ImportAck {
                anchor_id: *anchor_id,
                proposal_hash: ph,
                to_rev: 2,
                imported_state_hash: sh,
                retain_until_quarter: rev1.retain_until_quarter,
                lock_pub: sk.verifying_key().to_bytes(),
                acked_at: proposed_at + 10,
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
            committed_at: proposed_at + 20,
            sig: sk.sign(&cd).to_bytes(),
        })
        .collect();
    assemble_migrated_manifest(rev1, anchor_id, prop, sh, acks, csigs)
        .unwrap()
        .0
}

fn transfer_anchored_to_bob(
    alice_app: &mut AppService,
    recipient_id: &str,
    v0_lid: &str,
    amount: &str,
    pw: &str,
) -> Vec<u8> {
    alice_app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: recipient_id.to_string(),
                sources: vec![SourceTransfer {
                    local_instance_id: v0_lid.to_string(),
                    amount_to_send: amount.into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &stds_map(),
            None,
            Some(pw),
            0,
        )
        .unwrap()
        .bundle_bytes
}

struct BobQuarantinedFixture {
    alice_dir: TempDir,
    bob_dir: TempDir,
    alice_app: AppService,
    bob_app: AppService,
    manifest: AnchorManifest,
    keys: [SigningKey; 3],
    anchor_id: [u8; 32],
    bob_lid: String,
    bob_v: Voucher,
}

fn setup_bob_quarantined_anchored(pw: &str, seed: u8, tag: &[u8]) -> BobQuarantinedFixture {
    let alice_dir = TempDir::new().unwrap();
    let bob_dir = TempDir::new().unwrap();
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_app, _) =
        setup_service_with_profile(alice_dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_on_app(&mut alice_app, pw, tag, seed, retain_q);
    let (_v0, v0_lid) = mint_anchored_voucher(&mut alice_app, pw, anchor_id, "80", "P2Y");

    let (mut bob_app, _) = setup_service_with_profile(bob_dir.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    bob_app
        .update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();

    let bundle = transfer_anchored_to_bob(&mut alice_app, &bob_id, &v0_lid, "30", pw);
    bob_app
        .receive_bundle(&bundle, &stds_map(), None, Some(pw), true)
        .unwrap();
    let (bob_lid, bob_v) = bob_app
        .with_wallet(|w| {
            let (k, v) = w.voucher_store.vouchers.iter().next().unwrap();
            (k.clone(), v.voucher.clone())
        })
        .unwrap();
    bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&bob_lid)
        .unwrap()
        .status = VoucherStatus::Quarantined {
        reason: "Offline double-spend quarantine".into(),
        conflict_tx_id: Some(bob_v.transactions[1].t_id.clone()),
    };
    bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    BobQuarantinedFixture {
        alice_dir,
        bob_dir,
        alice_app,
        bob_app,
        manifest,
        keys,
        anchor_id,
        bob_lid,
        bob_v,
    }
}

fn confirm_bob_quarantined_chain(fx: &mut BobQuarantinedFixture, pw: &str) {
    let (_hops, receipts) = fx
        .alice_app
        .with_wallet(|aw| {
            build_final_checkout_context(
                aw,
                &fx.bob_v,
                &fx.manifest,
                &fx.keys,
                fx.anchor_id,
                [0x91; 32],
            )
        })
        .unwrap();
    let trusted_keys: Vec<[u8; 32]> = fx
        .keys
        .iter()
        .map(|k| k.verifying_key().to_bytes())
        .collect();
    let g_id = fx.bob_v.signatures[1].signer_id.clone();
    let out = fx
        .bob_app
        .confirm_voucher_chain_l2(
            &fx.bob_lid,
            &fx.manifest,
            &[0x91; 32],
            &receipts,
            &[],
            &trusted_keys,
            &trusted_keys,
            &[g_id],
            &[],
            Some(pw),
        )
        .unwrap();
    assert!(matches!(out, L2ProcessingOutcome::Confirmed { .. }));
}

// ---------------------------------------------------------------------------
// #1a: Finalized ancestor in `evaluate_voucher_chain_checkout` never skips
//      active-revision conflict checks or competing `LockEntry`
// ---------------------------------------------------------------------------
#[test]
fn w4_01a_finalized_ancestor_never_skips_active_conflict_or_competing_entry() {
    let alice_dir = TempDir::new().unwrap();
    let bob_dir = TempDir::new().unwrap();
    let pw = "pw-w4-01a";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_app, _) =
        setup_service_with_profile(alice_dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_on_app(&mut alice_app, pw, b"w4-01a-anchor", 11, retain_q);
    let (v0, v0_lid) = mint_anchored_voucher(&mut alice_app, pw, anchor_id, "100", "P2Y");
    let (mut bob_app, _) = setup_service_with_profile(bob_dir.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    let bundle_bytes = transfer_anchored_to_bob(&mut alice_app, &bob_id, &v0_lid, "40", pw);
    bob_app
        .update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();
    bob_app
        .receive_bundle(&bundle_bytes, &stds_map(), None, Some(pw), true)
        .unwrap();
    let (bob_lid, bob_v) = bob_app
        .with_wallet(|w| {
            let (k, v) = w.voucher_store.vouchers.iter().next().unwrap();
            (k.clone(), v.voucher.clone())
        })
        .unwrap();

    let bundle2_bytes = transfer_anchored_to_bob(
        &mut bob_app,
        &ACTORS.david.identity.user_id,
        &bob_lid,
        "40",
        pw,
    );
    let opened2 = open_and_verify_bundle(&ACTORS.david.identity, &bundle2_bytes).unwrap();
    let v_hop2 = opened2.vouchers[0].clone();
    let side2 = bob_app
        .with_wallet(|bw| {
            merge_verified_voucher_l2_sidecars(
                &v_hop2,
                &anchor_id,
                &manifest,
                &opened2,
                Some(&bw.profile),
            )
        })
        .unwrap();
    let hops2 =
        compute_voucher_expected_hop_locks(&v_hop2, &side2.causal_outputs, side2.init_mig_sig)
            .unwrap();

    let mut pre_fin = BTreeMap::new();
    for hop in &hops2[0..2] {
        pre_fin.insert(
            hex::encode(hop.slot),
            FinalizedHopEntry {
                child_lock: hex::encode(hop.child_lock),
                entry_hash: hex::encode(hop.expected_entry_hash),
            },
        );
    }
    let nonce = [0x55u8; 32];
    let clean_receipts: Vec<LockReceipt> = hops2
        .iter()
        .flat_map(|hop| {
            keys.iter().map(move |sk| {
                sign_rcpt(
                    sk,
                    LockReceiptKind::FirstWrite,
                    &anchor_id,
                    retain_q,
                    manifest.revision,
                    hop.slot,
                    hop.child_lock,
                    hop.expected_entry_hash,
                    nonce,
                )
            })
        })
        .collect();
    let trusted_pubs: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let g_id = bob_v.signatures[1].signer_id.clone();
    let policy = CheckoutTrustPolicy {
        merchant_id: "did:key:z6MkMerchantW401a",
        trusted_guarantor_ids: &[g_id],
        base_trusted_keys: &trusted_pubs,
        independently_pinned_creator_keys: &trusted_pubs,
    };

    assert!(matches!(
        evaluate_voucher_chain_checkout(
            &v_hop2,
            &manifest,
            &hops2,
            Some(&pre_fin),
            &nonce,
            &clean_receipts,
            &[],
            policy,
        ),
        L2ProcessingOutcome::Confirmed { .. }
    ));

    let (v_fork, _) = v0
        .create_transaction(
            &REGULAR_TEST_STANDARD.0,
            &ACTORS.alice.identity.user_id,
            &ACTORS.alice.identity.signing_key,
            derive_holder_key(&v0, &ACTORS.alice.identity.signing_key),
            &ACTORS.david.identity.user_id,
            "40",
            None,
        )
        .unwrap();
    let fork_sk = derive_holder_key(&v0, &ACTORS.alice.identity.signing_key);
    let fork_proof = create_output_proof(&v_fork, fork_sk).unwrap();
    let comp_entry = build_hop_lock_entry(
        &v_fork,
        1,
        &BTreeMap::from([(v_fork.transactions[1].t_id.clone(), fork_proof)]),
        None,
        0,
    )
    .unwrap();
    let comp_eh = comp_entry.entry_hash().unwrap();
    let mut mixed = clean_receipts;
    for sk in &keys[1..3] {
        mixed.push(sign_rcpt(
            sk,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            retain_q,
            manifest.revision,
            hops2[1].slot,
            comp_entry.child_lock,
            comp_eh,
            nonce,
        ));
    }
    let comp_out = evaluate_voucher_chain_checkout(
        &v_hop2,
        &manifest,
        &hops2,
        Some(&pre_fin),
        &nonce,
        &mixed,
        &[comp_entry],
        policy,
    );
    assert!(matches!(comp_out, L2ProcessingOutcome::Quarantined { .. }));
}

// ---------------------------------------------------------------------------
// #1b: Unsigned `reconcile_voucher_hop_entry` skips foreign hops,
//      while writing finality ONLY on own unfinalized split-change hop
// ---------------------------------------------------------------------------
#[test]
fn w4_01b_unsigned_reconcile_skips_foreign_hop_but_finalizes_own_split_change() {
    let alice_dir = TempDir::new().unwrap();
    let bob_dir = TempDir::new().unwrap();
    let restore_dir = TempDir::new().unwrap();
    let pw = "pw-w4-01b";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_app, _) =
        setup_service_with_profile(alice_dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, _, anchor_id, _) =
        setup_anchored_on_app(&mut alice_app, pw, b"w4-01b-anchor", 15, retain_q);
    let (_v0, v0_lid) = mint_anchored_voucher(&mut alice_app, pw, anchor_id, "100", "P2Y");

    let (mut bob_app, _) = setup_service_with_profile(bob_dir.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let bundle_bytes = transfer_anchored_to_bob(&mut alice_app, &bob_id, &v0_lid, "40", pw);
    let split_change_lid = alice_app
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
        .update_l2_anchor_manifest(manifest.clone(), Some(pw))
        .unwrap();
    bob_app
        .receive_bundle(&bundle_bytes, &stds_map(), None, Some(pw), true)
        .unwrap();
    let (bob_lid, bob_v) = bob_app
        .with_wallet(|w| {
            let (k, v) = w.voucher_store.vouchers.iter().next().unwrap();
            (k.clone(), v.voucher.clone())
        })
        .unwrap();
    let bob_identity = bob_app.get_unlocked_for_test().1.clone();
    let opened = open_and_verify_bundle(&bob_identity, &bundle_bytes).unwrap();
    let foreign_entry = alice_app
        .with_wallet(|aw| {
            let side = merge_verified_voucher_l2_sidecars(
                &bob_v,
                &anchor_id,
                &manifest,
                &opened,
                Some(&aw.profile),
            );
            build_hop_lock_entry(&bob_v, 1, &side.causal_outputs, None, 0).unwrap()
        })
        .unwrap();

    let foreign_res = bob_app
        .reconcile_voucher_hop_entry(
            &bob_lid,
            1,
            ObservedSlotState::ConfirmedEntry {
                entry: &foreign_entry,
                responded_matching: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert_eq!(foreign_res, VoucherReconciliationResult::UnspentSafe);
    assert!(
        bob_app
            .with_wallet(|w| !w
                .profile
                .l2_finalized_hops
                .contains_key(&bob_v.transactions[0].t_id))
            .unwrap()
    );

    let backup = alice_app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    let (mut restored, _) =
        setup_service_with_profile(restore_dir.path(), &ACTORS.charlie, "Tmp", pw);
    restored
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword(pw),
            "pw-r",
            "dev-r".into(),
        )
        .unwrap();
    let own_entry = alice_app
        .with_wallet(|w| {
            w.profile.l2_send_intents[&v0_lid]
                .entries
                .last()
                .cloned()
                .unwrap()
        })
        .unwrap();
    let own_res = restored
        .reconcile_voucher_hop_entry(
            &split_change_lid,
            1,
            ObservedSlotState::ConfirmedEntry {
                entry: &own_entry,
                responded_matching: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some("pw-r"),
        )
        .unwrap();
    assert_eq!(own_res, VoucherReconciliationResult::UnspentSafe);
    let init_tid = restored
        .with_wallet(|w| {
            w.voucher_store.vouchers[&split_change_lid]
                .voucher
                .transactions[0]
                .t_id
                .clone()
        })
        .unwrap();
    // #9: Unsigned static-GET reconcile must NEVER populate Pool-2 `l2_finalized_hops`.
    assert!(
        restored
            .with_wallet(|w| !w.profile.l2_finalized_hops.contains_key(&init_tid))
            .unwrap()
    );
}

#[test]
fn w4_01c_signed_confirm_finalizes_restored_split_change() {
    let (alice_dir, restore_dir) = (TempDir::new().unwrap(), TempDir::new().unwrap());
    let pw = "pw-w4-01c";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_app, _) =
        setup_service_with_profile(alice_dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_on_app(&mut alice_app, pw, b"w4-01c-anchor", 16, retain_q);
    let (_v0, v0_lid) = mint_anchored_voucher(&mut alice_app, pw, anchor_id, "100", "P2Y");
    let bundle = transfer_anchored_to_bob(
        &mut alice_app,
        &ACTORS.bob.identity.user_id,
        &v0_lid,
        "40",
        pw,
    );
    assert!(!bundle.is_empty());
    let split_change_lid = alice_app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .keys()
                .find(|k| *k != &v0_lid)
                .cloned()
                .unwrap()
        })
        .unwrap();
    let own_slot_hex = alice_app
        .with_wallet(|w| {
            hex::encode(
                w.profile.l2_send_intents[&v0_lid]
                    .entries
                    .last()
                    .unwrap()
                    .slot,
            )
        })
        .unwrap();
    let backup = alice_app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    let (mut restored, _) =
        setup_service_with_profile(restore_dir.path(), &ACTORS.charlie, "Tmp", pw);
    restored
        .restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            BackupRestoreCredentials::BackupPassword(pw),
            "pw-r",
            "dev-r".into(),
        )
        .unwrap();
    let (split_v, init_tid) = restored
        .with_wallet(|w| {
            let v = &w.voucher_store.vouchers[&split_change_lid].voucher;
            (v.clone(), v.transactions[0].t_id.clone())
        })
        .unwrap();
    let (_hops, signed_receipts) = restored
        .with_wallet(|rw| {
            build_final_checkout_context(rw, &split_v, &manifest, &keys, anchor_id, [0x91; 32])
        })
        .unwrap();
    let trusted_keys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let confirm_out = restored
        .confirm_voucher_chain_l2(
            &split_change_lid,
            &manifest,
            &[0x91; 32],
            &signed_receipts,
            &[],
            &trusted_keys,
            &trusted_keys,
            &[],
            &[],
            Some("pw-r"),
        )
        .unwrap();
    assert!(matches!(confirm_out, L2ProcessingOutcome::Confirmed { .. }));
    assert!(
        restored
            .with_wallet(|w| {
                w.profile
                    .l2_finalized_hops
                    .get(&init_tid)
                    .is_some_and(|m| m.contains_key(&own_slot_hex))
            })
            .unwrap()
    );
}

// ---------------------------------------------------------------------------
// #2 + #16b: `has_reduced_cosigner_protection()` downgrades Cosigner(_) seats;
//            `KnownSignatureRole::parse` accepts mixed-case "Guarantor"
// ---------------------------------------------------------------------------
#[test]
fn w4_02_reduced_cosigner_protection_downgrades_seats_and_case_insensitive_guarantor() {
    let retain_q = encode_quarter(2032, 1).unwrap();
    let cmig = SigningKey::from_bytes(&[0x21; 32]);
    let gmig = SigningKey::from_bytes(&[0x22; 32]);
    let (rev1, keys, anchor_id) = mk_committee_3(
        31,
        cmig.verifying_key().to_bytes(),
        gmig.verifying_key().to_bytes(),
        retain_q,
    );
    let mut v = Voucher {
        voucher_id: "w4-02-v".to_string(),
        creation_date: "2026-01-01T00:00:00Z".to_string(),
        creator_profile: PublicProfile {
            id: Some(ACTORS.alice.identity.user_id.clone()),
            ..Default::default()
        },
        transactions: vec![human_money_core::models::voucher::Transaction {
            t_id: "w4-02-init".to_string(),
            ..Default::default()
        }],
        ..Default::default()
    };
    let mut gsig = create_guarantor_signature_with_time(
        &v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        "2026-01-01T00:00:00Z",
    );
    gsig.role = "Guarantor".to_string();
    assert_eq!(
        KnownSignatureRole::parse(&gsig.role),
        Some(KnownSignatureRole::Guarantor)
    );
    v.signatures.push(gsig);

    let base_keys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let guarantor_id = v.signatures[0].signer_id.clone();

    assert_eq!(
        effective_trusted_servers_for_voucher(
            &v,
            &rev1,
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                trusted_guarantor_ids: std::slice::from_ref(&guarantor_id),
                base_trusted_keys: &base_keys,
                independently_pinned_creator_keys: &[],
            },
        )
        .len(),
        2
    );

    let reduced_servers = rev1.servers[0..2].to_vec();
    let rev2 = build_rev2_with_servers(
        &anchor_id,
        &rev1,
        &keys,
        &cmig,
        reduced_servers,
        &[&keys[0], &keys[1]],
        rev1.issued_at_ms / 1_000 + 1_000,
    );
    assert!(rev2.has_reduced_cosigner_protection().unwrap());

    assert!(
        effective_trusted_servers_for_voucher(
            &v,
            &rev2,
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                trusted_guarantor_ids: std::slice::from_ref(&guarantor_id),
                base_trusted_keys: &base_keys,
                independently_pinned_creator_keys: &[],
            },
        )
        .is_empty()
    );
    assert_eq!(
        effective_trusted_servers_for_voucher(
            &v,
            &rev2,
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                trusted_guarantor_ids: &[guarantor_id],
                base_trusted_keys: &base_keys,
                independently_pinned_creator_keys: &base_keys,
            },
        )
        .len(),
        2
    );
}

// ---------------------------------------------------------------------------
// #3a: Same-device `restore_backup` merges monotone sibling facts & auto-archives spent vouchers
// ---------------------------------------------------------------------------
#[test]
fn w4_03a_same_device_restore_merges_monotone_sibling_facts() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-03a";
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let stds = stds_map();
    let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
    let v_raw = app
        .create_new_voucher(
            &REGULAR_TEST_STANDARD_TOML,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(uid),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            Some(pw),
        )
        .unwrap();
    let gsig = create_guarantor_signature_with_time(
        &v_raw,
        &ACTORS.male_guarantor.identity,
        "M",
        "guarantor",
        "1",
        &v_raw.creation_date,
    );
    let gw = setup_in_memory_wallet(&ACTORS.male_guarantor.identity);
    let sig_bytes = gw
        .create_detached_signature_response(
            &ACTORS.male_guarantor.identity,
            &v_raw,
            DetachedSignature::new(gsig),
            None,
            human_money_core::ContainerConfig::Cleartext,
        )
        .unwrap();
    let lid_a = app
        .process_and_attach_signature(&sig_bytes, &stds, None, Some(pw))
        .unwrap();
    let alice_id = app.get_unlocked_for_test().1.clone();
    let (proof, _) = create_short_lived_victim_proof(&ACTORS.hacker.identity, &alice_id);
    let proof_id = proof.proof_id.clone();
    app.import_proof(proof, Some(pw)).unwrap();
    let backup = app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();

    app.create_transfer_bundle(
        MultiTransferRequest {
            recipient_id: ACTORS.bob.identity.user_id.clone(),
            sources: vec![SourceTransfer {
                local_instance_id: lid_a.clone(),
                amount_to_send: "50".into(),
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
    )
    .unwrap();
    let (_, _, _, aid, _) = setup_anchored_on_app(
        &mut app,
        pw,
        b"w4-03a-anchor",
        41,
        encode_quarter(2032, 1).unwrap(),
    );
    app.set_conflict_local_override(&proof_id, true, Some("reviewed".into()), Some(pw))
        .unwrap();
    let (witness_proof, _) =
        create_short_lived_victim_proof(&ACTORS.charlie.identity, &ACTORS.david.identity);
    let witness_pid = witness_proof.proof_id.clone();
    assert!(
        app.get_wallet_mut()
            .unwrap()
            .witness_proof_store
            .insert_live_witness(witness_proof)
    );
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    app.logout();

    let mut svc = AppService::new(dir.path()).unwrap();
    svc.restore_backup(
        &backup.encrypted_manifest_bytes,
        &backup.put_blobs,
        BackupRestoreCredentials::BackupPassword(pw),
        "pw-r",
        "dev-r".into(),
    )
    .unwrap();

    svc.with_wallet(|w| {
        assert_eq!(
            w.voucher_store.vouchers[&lid_a].status,
            VoucherStatus::Archived
        );
        assert!(!w.own_fingerprints.history.is_empty());
        assert_eq!(
            w.proof_store
                .proofs
                .get(&proof_id)
                .map(|e| (e.local_override, e.local_note.as_deref())),
            Some((true, Some("reviewed")))
        );
        assert!(
            w.witness_proof_store
                .entries
                .iter()
                .any(|e| e.proof_id == witness_pid),
            "sibling witness_proof_store entry must survive same-device restore"
        );
        assert!(
            w.profile
                .l2_anchor_manifests
                .contains_key(&hex::encode(aid))
        );
    })
    .unwrap();
}

#[test]
fn w4_03c_restore_backup_survives_unreconcilable_incomplete_voucher() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-03c";
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_, _, _, aid, _) = setup_anchored_on_app(
        &mut app,
        pw,
        b"w4-03c-anchor",
        43,
        encode_quarter(2032, 1).unwrap(),
    );
    let (v_good, good_lid) = mint_anchored_voucher(&mut app, pw, aid, "40", "P2Y");

    // Seed an un-reconcilable legacy/broken 2-tx Incomplete voucher missing receiver_commitment_hash
    let mut v_broken = v_good;
    v_broken.voucher_id = "legacy-broken-incomplete".to_string();
    let mut tx2 = v_broken.transactions[0].clone();
    tx2.t_id = bs58::encode([0x44u8; 32]).into_string();
    tx2.prev_hash = v_broken.transactions[0].t_id.clone();
    tx2.t_type = "transfer".to_string();
    tx2.sender_id = None;
    tx2.recipient_id = ACTORS.alice.identity.user_id.clone();
    tx2.amount = "10".to_string();
    tx2.sender_ephemeral_pub = Some(bs58::encode([0x45u8; 32]).into_string());
    tx2.receiver_commitment_hash = None;
    v_broken.transactions.push(tx2);
    let broken_lid = "broken-incomplete-lid".to_string();
    app.get_wallet_mut().unwrap().voucher_store.vouchers.insert(
        broken_lid.clone(),
        VoucherInstance {
            voucher: v_broken,
            status: VoucherStatus::Incomplete { reasons: vec![] },
            local_instance_id: broken_lid.clone(),
        },
    );
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let backup = app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    app.logout();

    let mut svc = AppService::new(dir.path()).unwrap();
    svc.restore_backup(
        &backup.encrypted_manifest_bytes,
        &backup.put_blobs,
        BackupRestoreCredentials::BackupPassword(pw),
        "pw-r",
        "dev-r".into(),
    )
    .expect("one un-reconcilable Incomplete voucher must not abort restore_backup");

    svc.with_wallet(|w| {
        assert!(matches!(
            w.voucher_store.vouchers[&good_lid].status,
            VoucherStatus::PendingReconciliation { .. }
        ));
        assert!(matches!(
            w.voucher_store.vouchers[&broken_lid].status,
            VoucherStatus::PendingReconciliation { .. }
        ));
    })
    .unwrap();
}

// ---------------------------------------------------------------------------
// #3b: Same-device `restore_backup` tolerates corrupt sibling `vouchers.enc` / `seal.enc`
// ---------------------------------------------------------------------------
#[test]
fn w4_03b_same_device_restore_tolerates_corrupt_sibling() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-03b";
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let backup = app
        .create_differential_backup(None, BackupProtection::CustomBackupPassword(pw), Some(pw))
        .unwrap();
    app.logout();

    std::fs::write(
        dir.path().join(&prof.folder_name).join("vouchers.enc"),
        b"corrupt-vouchers",
    )
    .unwrap();
    std::fs::write(
        dir.path().join(&prof.folder_name).join("seal.enc"),
        b"corrupt-seal",
    )
    .unwrap();

    let mut svc = AppService::new(dir.path()).unwrap();
    svc.restore_backup(
        &backup.encrypted_manifest_bytes,
        &backup.put_blobs,
        BackupRestoreCredentials::BackupPassword(pw),
        "pw-restored",
        "dev-restored".into(),
    )
    .expect("#3b: restore_backup must tolerate corrupt same-identity sibling");
    assert_eq!(
        svc.with_wallet(|w| w.get_user_id().to_string()).unwrap(),
        ACTORS.alice.identity.user_id
    );
}

// ---------------------------------------------------------------------------
// #4: `handover_to_this_device` sets PendingReconciliation & clears intents
// ---------------------------------------------------------------------------
#[test]
fn w4_04_handover_to_this_device_requires_reconciliation_and_clears_intents() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-04";
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_, _, _, aid, _) = setup_anchored_on_app(
        &mut app,
        pw,
        b"w4-04-anchor",
        51,
        encode_quarter(2032, 1).unwrap(),
    );
    let (_v0, v0_lid) = mint_anchored_voucher(&mut app, pw, aid, "100", "P2Y");
    transfer_anchored_to_bob(&mut app, &ACTORS.bob.identity.user_id, &v0_lid, "30", pw);
    assert!(!app.unresolved_l2_send_intents().unwrap().is_empty());
    app.logout();

    let mut svc = AppService::new(dir.path()).unwrap();
    svc.handover_to_this_device(&prof.folder_name, pw, "new-device-id".into())
        .unwrap();

    assert!(svc.unresolved_l2_send_intents().unwrap().is_empty());
    svc.with_wallet(|w| {
        assert!(
            w.voucher_store.vouchers.values().any(|v| {
                v.local_instance_id != v0_lid
                    && matches!(
                        v.status,
                        VoucherStatus::PendingReconciliation {
                            has_l2_anchor: true,
                            ..
                        }
                    )
            }),
            "split change voucher must move to PendingReconciliation {{ has_l2_anchor: true }}"
        );
        assert!(
            w.voucher_store
                .vouchers
                .values()
                .all(|v| !matches!(v.status, VoucherStatus::Active))
        );
    })
    .unwrap();
}

// ---------------------------------------------------------------------------
// #5 (+ Wave-7 #2): Cross-QC equivocation surfaces proof without confirming while direct dual-QC merge rolls back
// ---------------------------------------------------------------------------
#[test]
fn w4_05_record_intent_server_receipts_rolls_back_on_dual_qc_error() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-05";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, aid, _) =
        setup_anchored_on_app(&mut app, pw, b"w4-05-anchor", 61, retain_q);
    let (_v0, v0_lid) = mint_anchored_voucher(&mut app, pw, aid, "100", "P2Y");
    transfer_anchored_to_bob(&mut app, &ACTORS.bob.identity.user_id, &v0_lid, "40", pw);

    let change_lid = app
        .with_wallet(|w| {
            w.voucher_store
                .vouchers
                .keys()
                .find(|k| *k != &v0_lid)
                .cloned()
                .unwrap()
        })
        .unwrap();
    let intent = app
        .unresolved_l2_send_intents()
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    let target = intent.entries.last().unwrap().clone();
    let target_eh = target.entry_hash().unwrap();
    let init_t_id = app
        .with_wallet(|w| {
            w.voucher_store.vouchers[&change_lid].voucher.transactions[0]
                .t_id
                .clone()
        })
        .unwrap();

    let mk_fake_qc = || QuorumCertificate {
        slot: target.slot,
        child_lock: [0xAAu8; 32],
        receipts: vec![
            sign_rcpt(
                &keys[0],
                LockReceiptKind::FirstWrite,
                &aid,
                retain_q,
                1,
                target.slot,
                [0xAA; 32],
                [0xBB; 32],
                [0x12; 32],
            ),
            sign_rcpt(
                &keys[1],
                LockReceiptKind::FirstWrite,
                &aid,
                retain_q,
                1,
                target.slot,
                [0xAA; 32],
                [0xBB; 32],
                [0x13; 32],
            ),
        ],
    };
    app.record_l2_quorum_certificates(&init_t_id, vec![mk_fake_qc()], Some(pw))
        .unwrap();

    let nonce = [0x77u8; 32];
    let mk_incoming = || {
        vec![
            sign_rcpt(
                &keys[1],
                LockReceiptKind::FirstWrite,
                &aid,
                retain_q,
                manifest.revision,
                target.slot,
                target.child_lock,
                target_eh,
                nonce,
            ),
            sign_rcpt(
                &keys[2],
                LockReceiptKind::FirstWrite,
                &aid,
                retain_q,
                manifest.revision,
                target.slot,
                target.child_lock,
                target_eh,
                nonce,
            ),
        ]
    };
    // Wave-8 #12a: Cross-QC equivocation (`keys[1]`) forms a proven Dual-QC on `target.slot`
    // (`[keys[0], keys[1]]` on `[0xBB; 32]` vs `[keys[1], keys[2]]` on `target_eh`), so the
    // intent escalates directly to `Conflicted`, returns `keys[1]`'s `EquivocationProof`, and
    // quarantines/blocks change without ever confirming.
    let (term, proofs) = app
        .record_intent_server_receipts(
            &v0_lid,
            &nonce,
            &mk_incoming(),
            &[],
            1_760_000_000_000,
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(
            term,
            Some(human_money_core::models::l2_intent::IntentTerminalResolution::Conflicted { .. })
        ),
        "W8-#12a: proven Dual-QC must escalate intent to Conflicted, got {term:?}"
    );
    assert_eq!(proofs.len(), 1);
    assert_eq!(
        proofs[0].receipt_a.lock_pub,
        keys[1].verifying_key().to_bytes()
    );
    assert!(
        app.with_wallet(|w| matches!(
            w.profile.l2_send_intents[&v0_lid].terminal_resolution,
            Some(human_money_core::models::l2_intent::IntentTerminalResolution::Conflicted { .. })
        ))
        .unwrap()
    );
    let change_quarantined = app
        .with_wallet(|w| {
            matches!(
                w.voucher_store.vouchers[&change_lid].status,
                VoucherStatus::Quarantined { .. }
            )
        })
        .unwrap();
    assert!(
        change_quarantined,
        "W8-#12a: proven Dual-QC must quarantine change voucher"
    );
    // Direct dual-QC insertion without pre-filtering still rejects with SecurityViolation.
    let mut direct_qcs = vec![mk_fake_qc()];
    let dual_err = human_money_core::services::l2_gateway::merge_quorum_certificates(
        &mut direct_qcs,
        &mk_incoming(),
        &manifest,
        &aid,
        None,
        usize::MAX,
    )
    .unwrap_err();
    assert!(matches!(
        dual_err,
        VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
    ));
}

// ---------------------------------------------------------------------------
// #6: Future incoming manifest rejected; cached manifest survives backward clock jump
// ---------------------------------------------------------------------------
#[test]
fn w4_06_rejects_future_incoming_manifest_while_cached_survives_backward_clock() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-06";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let _guard = MockTimeGuard;
    let real_now = Utc::now();
    // Mint `v0` with timestamp 10h earlier so later -4h mock jump is still strictly after `v0.t_time`.
    set_mock_time(Some((real_now - Duration::hours(10)).to_rfc3339()));
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (rev1, _, keys, aid, cmig) =
        setup_anchored_on_app(&mut app, pw, b"w4-06-anchor", 71, retain_q);
    let (_v0, v0_lid) = mint_anchored_voucher(&mut app, pw, aid, "50", "P2Y");
    set_mock_time(Some(real_now.to_rfc3339()));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    app.get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&v0_lid)
        .unwrap()
        .status = VoucherStatus::Quarantined {
        reason: "test".into(),
        conflict_tx_id: Some("dummy".into()),
    };
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let far_future_secs = u64::try_from(now_utc().timestamp()).unwrap() + 10_800;
    let future_manifest = build_rev2_with_servers(
        &aid,
        &rev1,
        &keys,
        &cmig,
        rev1.servers.clone(),
        &[&keys[0], &keys[1], &keys[2]],
        far_future_secs,
    );

    let err = app
        .confirm_voucher_chain_l2(
            &v0_lid,
            &future_manifest,
            &[0x11; 32],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            Some(pw),
        )
        .unwrap_err();
    assert!(matches!(
        err,
        Error::Validation(ValidationError::SecurityViolation(ref m))
            if m.contains("too far in the future")
    ));
    let prop_err = app
        .update_l2_anchor_manifest(future_manifest.clone(), Some(pw))
        .unwrap_err();
    assert!(matches!(
        prop_err,
        Error::Validation(ValidationError::SecurityViolation(ref m))
            if m.contains("too far in the future")
    ));

    let now_s = u64::try_from(Utc::now().timestamp()).unwrap();
    let rev2_now = build_rev2_with_servers(
        &aid,
        &rev1,
        &keys,
        &cmig,
        rev1.servers.clone(),
        &[&keys[0], &keys[1], &keys[2]],
        now_s,
    );
    app.update_l2_anchor_manifest(rev2_now, Some(pw)).unwrap();
    app.get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&v0_lid)
        .unwrap()
        .status = VoucherStatus::Active;
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    set_mock_time(Some((real_now - Duration::hours(4)).to_rfc3339()));
    // Transfer intent preparation directly calls `resolve_and_verify_voucher_manifest(voucher, None, false)`
    // under the backward clock jump without triggering incoming-manifest future rejection.
    transfer_anchored_to_bob(&mut app, &ACTORS.bob.identity.user_id, &v0_lid, "10", pw);
    assert!(!app.unresolved_l2_send_intents().unwrap().is_empty());
}

// ---------------------------------------------------------------------------
// #7a: Authoritative L2 healing (`0..=k` signed + `N/N` empty) -> `Active` / `Expired`;
//      unfinalized hop or partial `< N` empty stays `Inconclusive`
// ---------------------------------------------------------------------------
#[test]
fn w4_07a_offline_quarantined_healing_requires_full_chain_and_nn_empty() {
    let pw = "pw-w4-07a";
    let mut fx = setup_bob_quarantined_anchored(pw, 81, b"w4-07a-anchor");
    let _dirs = (&fx.alice_dir, &fx.bob_dir);

    let unfin_res = fx
        .bob_app
        .reconcile_voucher_state(
            &fx.bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&fx.manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        unfin_res,
        VoucherReconciliationResult::Inconclusive { ref reason }
            if reason.contains("healing invariants")
    ));

    confirm_bob_quarantined_chain(&mut fx, pw);

    let partial_res = fx
        .bob_app
        .reconcile_voucher_state(
            &fx.bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 2,
                total_servers: 3,
                threshold: 2,
            },
            Some(&fx.manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(matches!(
        partial_res,
        VoucherReconciliationResult::Inconclusive { ref reason }
            if reason.contains("not all") || reason.contains("404")
    ));

    let healed = fx
        .bob_app
        .reconcile_voucher_state(
            &fx.bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&fx.manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert_eq!(healed, VoucherReconciliationResult::UnspentSafe);
    assert_eq!(
        fx.bob_app
            .with_wallet(|w| w.voucher_store.vouchers[&fx.bob_lid].status.clone())
            .unwrap(),
        VoucherStatus::Active
    );

    fx.bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&fx.bob_lid)
        .unwrap()
        .status = VoucherStatus::Quarantined {
        reason: "re-test".into(),
        conflict_tx_id: Some("x".into()),
    };
    fx.bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let _guard = MockTimeGuard;
    // Jump +3y (< 5y clock drift threshold, > P2Y voucher validity, < 2032-Q1 retention deadline).
    set_mock_time(Some((Utc::now() + Duration::days(365 * 3)).to_rfc3339()));
    let healed_exp = fx
        .bob_app
        .reconcile_voucher_state(
            &fx.bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&fx.manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert_eq!(healed_exp, VoucherReconciliationResult::UnspentSafe);
    assert_eq!(
        fx.bob_app
            .with_wallet(|w| w.voucher_store.vouchers[&fx.bob_lid].status.clone())
            .unwrap(),
        VoucherStatus::Expired
    );
}

// ---------------------------------------------------------------------------
// #7b: Negative guards on `can_heal_offline_quarantined_voucher`
// ---------------------------------------------------------------------------
#[test]
fn w4_07b_quarantine_healing_negative_guards_block_terminal_and_untrusted_cases() {
    let pw = "pw-w4-07b";
    let mut fx = setup_bob_quarantined_anchored(pw, 85, b"w4-07b-anchor");
    let _dirs = (&fx.alice_dir, &fx.bob_dir);
    confirm_bob_quarantined_chain(&mut fx, pw);

    for terminal_type in ["redeem", "claim"] {
        let orig_type = fx
            .bob_app
            .with_wallet(|w| {
                w.voucher_store.vouchers[&fx.bob_lid]
                    .voucher
                    .transactions
                    .last()
                    .unwrap()
                    .t_type
                    .clone()
            })
            .unwrap();
        fx.bob_app
            .get_wallet_mut()
            .unwrap()
            .voucher_store
            .vouchers
            .get_mut(&fx.bob_lid)
            .unwrap()
            .voucher
            .transactions
            .last_mut()
            .unwrap()
            .t_type = terminal_type.to_string();
        fx.bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
        let res = fx
            .bob_app
            .reconcile_voucher_state(
                &fx.bob_lid,
                ObservedSlotState::ConfirmedEmpty {
                    responded_404: 3,
                    total_servers: 3,
                    threshold: 2,
                },
                Some(&fx.manifest),
                0,
                Some(pw),
            )
            .unwrap();
        assert!(matches!(
            res,
            VoucherReconciliationResult::Inconclusive { ref reason }
                if reason.contains("healing invariants")
        ));
        fx.bob_app
            .get_wallet_mut()
            .unwrap()
            .voucher_store
            .vouchers
            .get_mut(&fx.bob_lid)
            .unwrap()
            .voucher
            .transactions
            .last_mut()
            .unwrap()
            .t_type = orig_type;
    }

    fx.bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&fx.bob_lid)
        .unwrap()
        .voucher
        .layer2_anchor = None;
    fx.bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    assert!(matches!(
        fx.bob_app
            .reconcile_voucher_state(
                &fx.bob_lid,
                ObservedSlotState::ConfirmedEmpty {
                    responded_404: 3,
                    total_servers: 3,
                    threshold: 2,
                },
                Some(&fx.manifest),
                0,
                Some(pw),
            )
            .unwrap(),
        VoucherReconciliationResult::Inconclusive { ref reason }
            if reason.contains("offline N=0")
    ));
    fx.bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&fx.bob_lid)
        .unwrap()
        .voucher
        .layer2_anchor = Some(fx.anchor_id);

    let orig_hash = fx
        .bob_app
        .with_wallet(|w| {
            w.voucher_store.vouchers[&fx.bob_lid]
                .voucher
                .transactions
                .last()
                .unwrap()
                .receiver_ephemeral_pub_hash
                .clone()
        })
        .unwrap();
    fx.bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&fx.bob_lid)
        .unwrap()
        .voucher
        .transactions
        .last_mut()
        .unwrap()
        .receiver_ephemeral_pub_hash = Some("wrong-key-hash".to_string());
    fx.bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let seed_err = fx
        .bob_app
        .reconcile_voucher_state(
            &fx.bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&fx.manifest),
            0,
            Some(pw),
        )
        .unwrap_err();
    assert!(matches!(
        seed_err,
        Error::Wallet(WalletError::SeedDerivationFailed { .. })
    ));

    fx.bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&fx.bob_lid)
        .unwrap()
        .voucher
        .transactions
        .last_mut()
        .unwrap()
        .receiver_ephemeral_pub_hash = orig_hash;
    fx.bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
}

#[test]
fn w4_07c_quarantine_healing_preserves_endorsed_status() {
    let pw = "pw-w4-07c";
    let mut fx = setup_bob_quarantined_anchored(pw, 87, b"w4-07c-anchor");
    let _dirs = (&fx.alice_dir, &fx.bob_dir);
    confirm_bob_quarantined_chain(&mut fx, pw);
    fx.bob_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&fx.bob_lid)
        .unwrap()
        .status = VoucherStatus::Endorsed {
        role: "guarantor".to_string(),
    };
    fx.bob_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    let endorsed_res = fx
        .bob_app
        .reconcile_voucher_state(
            &fx.bob_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&fx.manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert_eq!(endorsed_res, VoucherReconciliationResult::UnspentSafe);
    assert!(matches!(
        fx.bob_app
            .with_wallet(|w| w.voucher_store.vouchers[&fx.bob_lid].status.clone())
            .unwrap(),
        VoucherStatus::Endorsed { .. }
    ));
}

#[test]
fn w4_07d_quarantine_healing_rejects_single_tx_init_voucher() {
    let alice_dir = TempDir::new().unwrap();
    let pw = "pw-w4-07d";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_app, _) =
        setup_service_with_profile(alice_dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, anchor_id, _) =
        setup_anchored_on_app(&mut alice_app, pw, b"w4-07d-anchor", 89, retain_q);
    let (v0, v0_lid) = mint_anchored_voucher(&mut alice_app, pw, anchor_id, "80", "P2Y");

    alice_app
        .get_wallet_mut()
        .unwrap()
        .voucher_store
        .vouchers
        .get_mut(&v0_lid)
        .unwrap()
        .status = VoucherStatus::Quarantined {
        reason: "init-only test".into(),
        conflict_tx_id: Some(v0.transactions[0].t_id.clone()),
    };
    alice_app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let (_hops, receipts) = alice_app
        .with_wallet(|aw| {
            build_final_checkout_context(aw, &v0, &manifest, &keys, anchor_id, [0x92; 32])
        })
        .unwrap();
    let trusted_keys: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let g_id = v0.signatures[1].signer_id.clone();
    let out = alice_app
        .confirm_voucher_chain_l2(
            &v0_lid,
            &manifest,
            &[0x92; 32],
            &receipts,
            &[],
            &trusted_keys,
            &trusted_keys,
            &[g_id],
            &[],
            Some(pw),
        )
        .unwrap();
    assert!(matches!(out, L2ProcessingOutcome::Confirmed { .. }));

    let res = alice_app
        .reconcile_voucher_state(
            &v0_lid,
            ObservedSlotState::ConfirmedEmpty {
                responded_404: 3,
                total_servers: 3,
                threshold: 2,
            },
            Some(&manifest),
            0,
            Some(pw),
        )
        .unwrap();
    assert!(
        matches!(
            res,
            VoucherReconciliationResult::Inconclusive { ref reason }
                if reason.contains("healing invariants")
        ),
        "#7d: single-tx (init-only) quarantined voucher must NOT heal, got: {res:?}"
    );
}

// ---------------------------------------------------------------------------
// #8 + #12: 5-year victim floor, no sliding extension, preserved `local_override` /
//           Quarantined proofs, `monotonic_retention_now()`, and `set_mock_time`
// ---------------------------------------------------------------------------
#[test]
fn w4_08_12_monotonic_proof_retention_quarantine_guard_and_mock_clock_consistency() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-08-12";
    // Build proofs on live clock so `tx.t_time > init.t_time` strictly holds before freezing mock time.
    let (mut proof_q, v_loser) =
        create_short_lived_victim_proof(&ACTORS.alice.identity, &ACTORS.bob.identity);
    let (mut proof_ovr, _) =
        create_short_lived_victim_proof(&ACTORS.hacker.identity, &ACTORS.david.identity);

    let (mut proof_pruned, _) =
        create_short_lived_victim_proof(&ACTORS.charlie.identity, &ACTORS.david.identity);

    let past_seal = Utc::now();
    let _guard = MockTimeGuard;
    set_mock_time(Some(past_seal.to_rfc3339()));
    let (mut app, prof) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", pw);
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    // While mock clock is at `past_seal`, sign a proof with `report_timestamp = past_seal`.
    // Then jump the mock clock -3650d backward and assert `verify_reporter_signature` rejects it
    // as "too far in the future" (proving it honors `now_utc()` rather than real `Utc::now()`).
    let mut proof_future_under_mock = proof_q.clone();
    resign_proof_of_double_spend(&mut proof_future_under_mock, &ACTORS.bob.identity).unwrap();

    // Simulate backward RTC jump (10 years before seal) after seal was stamped at `past_seal`.
    set_mock_time(Some((past_seal - Duration::days(3650)).to_rfc3339()));

    let future_mock_err = verify_reporter_signature(&proof_future_under_mock).unwrap_err();
    assert!(
        matches!(
            future_mock_err,
            VoucherCoreError::ProofImport(ref msg) if msg.contains("too far in the future")
        ),
        "verify_reporter_signature must evaluate report_timestamp against mock clock, got: {future_mock_err:?}"
    );

    proof_q.report_timestamp = (past_seal - Duration::days(3650)).to_rfc3339();
    proof_q.deletable_at = "2020-06-01T00:00:00Z".to_string();
    resign_proof_of_double_spend(&mut proof_q, &ACTORS.bob.identity).unwrap();
    verify_reporter_signature(&proof_q)
        .expect("#12: verify_reporter_signature honors set_mock_time");

    app.get_wallet_mut().unwrap().voucher_store.vouchers.insert(
        "victim-q".to_string(),
        VoucherInstance {
            voucher: v_loser.clone(),
            status: VoucherStatus::Quarantined {
                reason: "victim fork".into(),
                conflict_tx_id: Some(v_loser.transactions[1].t_id.clone()),
            },
            local_instance_id: "victim-q".to_string(),
        },
    );
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let pid_q = proof_q.proof_id.clone();
    app.import_proof(proof_q.clone(), Some(pw)).unwrap();
    let stored_del = app
        .with_wallet(|w| {
            chrono::DateTime::parse_from_rfc3339(&w.proof_store.proofs[&pid_q].proof.deletable_at)
                .unwrap()
                .with_timezone(&Utc)
        })
        .unwrap();
    let expected_floor = past_seal + Duration::days(365 * 5);
    assert!(stored_del >= expected_floor - Duration::seconds(5));

    set_mock_time(Some((past_seal + Duration::days(100)).to_rfc3339()));
    app.import_proof(proof_q, Some(pw)).unwrap();
    let reimport_del = app
        .with_wallet(|w| {
            chrono::DateTime::parse_from_rfc3339(&w.proof_store.proofs[&pid_q].proof.deletable_at)
                .unwrap()
                .with_timezone(&Utc)
        })
        .unwrap();
    assert_eq!(reimport_del, stored_del);

    proof_ovr.report_timestamp = (past_seal + Duration::days(100)).to_rfc3339();
    resign_proof_of_double_spend(&mut proof_ovr, &ACTORS.david.identity).unwrap();
    let pid_ovr = proof_ovr.proof_id.clone();
    app.import_proof(proof_ovr, Some(pw)).unwrap();
    app.set_conflict_local_override(&pid_ovr, true, Some("manual".into()), Some(pw))
        .unwrap();

    // Positive cleanup control: unreferenced, non-overridden third-party witness/proof past expiry IS pruned.
    proof_pruned.report_timestamp = (past_seal + Duration::days(100)).to_rfc3339();
    proof_pruned.deletable_at = (past_seal + Duration::days(200)).to_rfc3339();
    resign_proof_of_double_spend(&mut proof_pruned, &ACTORS.david.identity).unwrap();
    let pid_pruned = proof_pruned.proof_id.clone();
    app.import_proof(proof_pruned, Some(pw)).unwrap();

    // Re-login at `+4y` (within < 5y of `past_seal`), wait out Law-4 `#7` 24h soak + confirm seal
    // timestamp advance to `+4y`, then advance to `+7y` (< 5y step) so `run_storage_cleanup` prunes.
    set_mock_time(Some((past_seal + Duration::days(365 * 4)).to_rfc3339()));
    app.logout();
    app.login(&prof.folder_name, pw, false, "test-id".to_string())
        .unwrap();
    app.unlock_session(pw, 600).unwrap();
    assert!(!app.with_wallet(|w| w.is_clock_drift_detected()).unwrap());
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    set_mock_time(Some(
        (past_seal + Duration::days(365 * 4) + Duration::hours(24) + Duration::seconds(10))
            .to_rfc3339(),
    ));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let far_future = past_seal + Duration::days(365 * 7);
    set_mock_time(Some(far_future.to_rfc3339()));
    app.logout();
    app.login(&prof.folder_name, pw, false, "test-id".to_string())
        .unwrap();
    app.unlock_session(pw, 600).unwrap();
    assert!(!app.with_wallet(|w| w.is_clock_drift_detected()).unwrap());
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    set_mock_time(Some(
        (far_future + Duration::hours(24) + Duration::seconds(10)).to_rfc3339(),
    ));
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();
    app.run_storage_cleanup(Some(pw)).unwrap();
    app.with_wallet(|w| {
        assert!(w.proof_store.proofs.contains_key(&pid_q));
        assert!(w.proof_store.proofs.contains_key(&pid_ovr));
        assert!(
            !w.proof_store.proofs.contains_key(&pid_pruned),
            "positive cleanup control: unprotected expired proof must be pruned by run_storage_cleanup"
        );
    })
    .unwrap();
}

// ---------------------------------------------------------------------------
// #9: Concurrent `begin_multi_checkout_purchase` anti-bloat & stale-rev guard
// ---------------------------------------------------------------------------
#[test]
fn w4_09_concurrent_begin_checkout_blocks_stale_rev_and_upgrades_in_place() {
    let dir_a = TempDir::new().unwrap();
    let dir_b = TempDir::new().unwrap();
    let dir_c = TempDir::new().unwrap();
    let pw = "pw-w4-09";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut alice_app, _) = setup_service_with_profile(dir_a.path(), &ACTORS.alice, "Alice", pw);
    let (rev1, _, keys, aid, cmig) =
        setup_anchored_on_app(&mut alice_app, pw, b"w4-09-anchor", 91, retain_q);
    let (_v0a, v0a_lid) = mint_anchored_voucher(&mut alice_app, pw, aid, "100", "P2Y");
    let (_v0b, v0b_lid) = mint_anchored_voucher(&mut alice_app, pw, aid, "100", "P2Y");

    let now_s = u64::try_from(Utc::now().timestamp()).unwrap();
    let rev2 = build_rev2_with_servers(
        &aid,
        &rev1,
        &keys,
        &cmig,
        rev1.servers.clone(),
        &[&keys[0], &keys[1], &keys[2]],
        now_s,
    );

    let (mut bob_app, _) = setup_service_with_profile(dir_b.path(), &ACTORS.bob, "Bob", pw);
    let bob_id = bob_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();
    let (mut charlie_app, _) =
        setup_service_with_profile(dir_c.path(), &ACTORS.charlie, "Charlie", pw);
    let charlie_id = charlie_app
        .with_wallet(|w| w.get_user_id().to_string())
        .unwrap();

    let b_rev1 = transfer_anchored_to_bob(&mut alice_app, &bob_id, &v0a_lid, "20", pw);
    let c_rev1 = transfer_anchored_to_bob(&mut alice_app, &charlie_id, &v0b_lid, "20", pw);
    alice_app.update_l2_anchor_manifest(rev2, Some(pw)).unwrap();
    let (_v1a, v1a_lid) = mint_anchored_voucher(&mut alice_app, pw, aid, "100", "P2Y");
    let (_v1b, v1b_lid) = mint_anchored_voucher(&mut alice_app, pw, aid, "100", "P2Y");
    let b_rev2 = transfer_anchored_to_bob(&mut alice_app, &bob_id, &v1a_lid, "20", pw);
    let c_rev2 = transfer_anchored_to_bob(&mut alice_app, &charlie_id, &v1b_lid, "20", pw);

    let now_ms = u64::try_from(Utc::now().timestamp_millis()).unwrap();
    bob_app
        .begin_multi_checkout_purchase("p-rev2", &b_rev2, now_ms, Some(pw))
        .unwrap();
    assert!(
        !bob_app
            .with_wallet(|w| w
                .profile
                .l2_anchor_manifests
                .contains_key(&hex::encode(aid)))
            .unwrap()
    );
    let upgraded_ctx = bob_app
        .begin_multi_checkout_purchase("p-rev1", &b_rev1, now_ms, Some(pw))
        .unwrap();
    assert_eq!(upgraded_ctx[0].manifest.revision, 2);

    charlie_app
        .begin_multi_checkout_purchase("c-rev1", &c_rev1, now_ms, Some(pw))
        .unwrap();
    charlie_app
        .begin_multi_checkout_purchase("c-rev2", &c_rev2, now_ms, Some(pw))
        .unwrap();
    let upgraded_rev = charlie_app
        .with_wallet(|w| {
            w.profile.l2_checkout_purchases["c-rev1"].contexts[0]
                .manifest
                .revision
        })
        .unwrap();
    assert_eq!(upgraded_rev, 2);
}

// ---------------------------------------------------------------------------
// #10: Equivocating server in L2SendIntent stays excluded across retries
// ---------------------------------------------------------------------------
#[test]
fn w4_10_equivocating_server_persists_in_intent_exclusion_across_retries() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-10";
    let retain_q = encode_quarter(2032, 1).unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (manifest, _, keys, aid, _) =
        setup_anchored_on_app(&mut app, pw, b"w4-10-anchor", 101, retain_q);
    let (_v0, v0_lid) = mint_anchored_voucher(&mut app, pw, aid, "100", "P2Y");
    transfer_anchored_to_bob(&mut app, &ACTORS.bob.identity.user_id, &v0_lid, "25", pw);

    let intent = app
        .unresolved_l2_send_intents()
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    let target = intent.entries.last().unwrap().clone();
    let eh = target.entry_hash().unwrap();
    let s0_pub = keys[0].verifying_key().to_bytes();

    let n1 = [0x11u8; 32];
    let r_good = sign_rcpt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        manifest.revision,
        target.slot,
        target.child_lock,
        eh,
        n1,
    );
    let r_evil = sign_rcpt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        manifest.revision,
        target.slot,
        [0xCC; 32],
        [0xDD; 32],
        n1,
    );
    let (res1, equiv1) = app
        .record_intent_server_receipts(
            &v0_lid,
            &n1,
            &[r_good, r_evil],
            &[],
            1_760_000_000_000,
            Some(pw),
        )
        .unwrap();
    assert!(res1.is_none());
    assert_eq!(
        equiv1.len(),
        1,
        "equivocating S0 must emit EquivocationProof"
    );
    assert_eq!(equiv1[0].receipt_a.lock_pub, s0_pub);

    let n2 = [0x12u8; 32];
    let r_retry = sign_rcpt(
        &keys[0],
        LockReceiptKind::FirstWrite,
        &aid,
        retain_q,
        manifest.revision,
        target.slot,
        target.child_lock,
        eh,
        n2,
    );
    app.record_intent_server_receipts(&v0_lid, &n2, &[r_retry], &[], 1_760_000_001_000, Some(pw))
        .unwrap();
    app.with_wallet(|w| {
        let i = &w.profile.l2_send_intents[&v0_lid];
        assert!(i.excluded_equivocating_pubs.contains(&s0_pub));
        assert!(!i.collected_receipts.iter().any(|r| r.lock_pub == s0_pub));
    })
    .unwrap();
}

// ---------------------------------------------------------------------------
// #11: Self-offender collision (`P1-OP-01`) pushes proven live pair into gossip cache
// ---------------------------------------------------------------------------
#[test]
fn w4_11_self_offender_proof_import_pushes_proven_live_pair_to_gossip_cache() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-11";
    let (mut alice_app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let alice_id = alice_app.get_unlocked_for_test().1.clone();
    let (proof, _) = create_short_lived_victim_proof(&alice_id, &ACTORS.bob.identity);

    alice_app.import_proof(proof, Some(pw)).unwrap();
    alice_app
        .with_wallet(|w| {
            assert!(!matches!(
                w.check_reputation(&alice_id.user_id),
                TrustStatus::KnownOffender(_)
            ));
            assert_eq!(w.gossip_cache.proven_live_pairs.len(), 1);
        })
        .unwrap();
}

// ---------------------------------------------------------------------------
// #13: `persist_non_sealed_tiers` saves `witness_proofs.enc` before `gossip_cache`
// ---------------------------------------------------------------------------
#[test]
fn w4_13_persist_non_sealed_tiers_saves_witness_proofs_even_when_cache_fails() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-13";
    let (bob_app, prof) = setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", pw);
    drop(bob_app);

    let cache_dir = dir.path().join(&prof.folder_name).join("cache");
    std::fs::create_dir_all(&cache_dir).unwrap();
    let sab_path: PathBuf = cache_dir.join("offline_gossip_cache.enc");
    std::fs::create_dir_all(&sab_path).unwrap();

    let mut storage = human_money_core::FileStorage::new(dir.path().join(&prof.folder_name));
    let auth = AuthMethod::Password(pw);

    let mut w = setup_in_memory_wallet(&ACTORS.bob.identity);
    let (proof, _) =
        create_short_lived_victim_proof(&ACTORS.alice.identity, &ACTORS.david.identity);
    let fp = proof.fingerprints[0].clone();
    let pid = proof.proof_id.clone();
    assert!(w.witness_proof_store.insert_live_witness(proof));
    assert_eq!(
        insert_foreign_gossip_trace(&mut w.gossip_cache, fp),
        ForeignGossipOutcome::Inserted
    );

    let err = storage.persist_non_sealed_tiers(&auth, &w).unwrap_err();
    assert!(matches!(err, StorageError::IntegrityViolation(_)));
    let loaded_witness = storage.load_witness_proofs(&auth).unwrap();
    assert!(loaded_witness.entries.iter().any(|p| p.proof_id == pid));
}

// ---------------------------------------------------------------------------
// #15: `build_ephemeral_l2_send_intent` verifies voucher L2 retention coverage
// ---------------------------------------------------------------------------
#[test]
fn w4_15_build_ephemeral_l2_send_intent_rejects_short_manifest_retention() {
    let dir = TempDir::new().unwrap();
    let pw = "pw-w4-15";
    let short_q = encode_quarter(2028, 1).unwrap();
    let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
    let (_m_short, _, _, aid, _) =
        setup_anchored_on_app(&mut app, pw, b"w4-15-anchor", 111, short_q);

    let alice_id = app.get_unlocked_for_test().1.clone();
    let mut creator_w = setup_in_memory_wallet(&alice_id);
    let mut v = creator_w
        .create_new_voucher(
            &alice_id,
            &REGULAR_TEST_STANDARD.0,
            &REGULAR_TEST_STANDARD.1,
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P5Y".into()),
                layer2_anchor: Some(aid),
                ..Default::default()
            },
        )
        .unwrap();
    let gsig = create_guarantor_signature_with_time(
        &v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    v.signatures.push(gsig);
    let lid = "v-short-retain".to_string();
    app.get_wallet_mut().unwrap().voucher_store.vouchers.insert(
        lid.clone(),
        VoucherInstance {
            voucher: v,
            status: VoucherStatus::Active,
            local_instance_id: lid.clone(),
        },
    );
    app.flush_wallet_and_seal_for_test(Some(pw)).unwrap();

    let err = app
        .create_transfer_bundle_with_l2_intents(
            MultiTransferRequest {
                recipient_id: ACTORS.bob.identity.user_id.clone(),
                sources: vec![SourceTransfer {
                    local_instance_id: lid,
                    amount_to_send: "10".into(),
                }],
                notes: None,
                sender_profile_name: None,
                use_privacy_mode: Some(false),
                wot_sync_json: None,
                contact_card_json: None,
            },
            &stds_map(),
            None,
            Some(pw),
            0,
        )
        .unwrap_err();
    assert!(matches!(
        err,
        Error::Validation(ValidationError::SecurityViolation(ref m))
            if m.contains("retain_until_quarter")
    ));
}

// ---------------------------------------------------------------------------
// #16a + #16c: Minuto standard signature + CEL `details: None` + canonical decimals
// ---------------------------------------------------------------------------
#[test]
fn w4_16_minuto_standard_details_none_and_canonical_decimal_rejection() {
    let (def, logic_hash) = VoucherStandardDefinition::from_toml(BUILTIN_MINUTO_V1_TOML)
        .expect("#16a: BUILTIN_MINUTO_V1_TOML must parse and verify");
    def.verify_signature().expect("#16a: signature must verify");

    let mut creator_w = setup_in_memory_wallet(&ACTORS.alice.identity);
    let mut v = creator_w
        .create_new_voucher(
            &ACTORS.alice.identity,
            &def,
            &logic_hash,
            NewVoucherData {
                nominal_value: ValueDefinition {
                    amount: "60".into(),
                    unit: "Minuto".into(),
                    abbreviation: Some("Minuto".into()),
                    ..Default::default()
                },
                validity_duration: Some("P5Y".into()),
                ..Default::default()
            },
        )
        .unwrap();
    let g_m = create_guarantor_signature_with_time(
        &v,
        &ACTORS.male_guarantor.identity,
        "Martin",
        "guarantor",
        "1",
        &v.creation_date,
    );
    let mut g_f_none = human_money_core::models::voucher::VoucherSignature {
        voucher_id: v.voucher_id.clone(),
        signature_id: String::new(),
        signer_id: ACTORS.female_guarantor.identity.user_id.clone(),
        signature_time: v.creation_date.clone(),
        role: "guarantor".to_string(),
        details: None,
        statement: None,
        signature: String::new(),
    };
    g_f_none.signature_id = g_f_none
        .calculate_signature_id(&v.transactions[0].t_id)
        .unwrap();
    let f_sig = human_money_core::services::crypto::sign_ed25519_domain(
        &ACTORS.female_guarantor.identity.signing_key,
        human_money_core::services::crypto::SIG_DOMAIN_VOUCHER_SIG,
        g_f_none.signature_id.as_bytes(),
    );
    g_f_none.signature = bs58::encode(f_sig.to_bytes()).into_string();
    v.signatures.push(g_m);
    v.signatures.push(g_f_none);

    let cel_err = validate_voucher_against_standard(&v, &def).unwrap_err();
    assert!(matches!(
        cel_err,
        VoucherCoreError::Validation(ValidationError::BusinessRuleViolated(_))
    ));

    for bad in ["+10.00", "1_000", " 10", "10."] {
        let parse_err = parse_canonical_decimal_amount(bad).unwrap_err();
        assert!(matches!(parse_err, VoucherCoreError::AmountConversion(_)));
    }
    let mut bad_def = def.clone();
    bad_def.immutable.features.min_transfer_amount = Some("+1.0".into());
    let def_err = bad_def.validate_draft_invariants().unwrap_err();
    assert!(matches!(
        def_err,
        VoucherCoreError::Standard(
            human_money_core::error::StandardDefinitionError::InvalidMinTransferAmount(ref msg)
        ) if msg.contains("+1.0")
    ));

    let create_err = creator_w
        .create_new_voucher(
            &ACTORS.alice.identity,
            &REGULAR_TEST_STANDARD.0,
            &REGULAR_TEST_STANDARD.1,
            NewVoucherData {
                nominal_value: ValueDefinition {
                    amount: "+10".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
        )
        .unwrap_err();
    assert!(matches!(create_err, VoucherCoreError::AmountConversion(_)));

    let mut base = creator_w
        .create_new_voucher(
            &ACTORS.alice.identity,
            &REGULAR_TEST_STANDARD.0,
            &REGULAR_TEST_STANDARD.1,
            NewVoucherData {
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
        )
        .unwrap();
    base.signatures.push(create_guarantor_signature_with_time(
        &base,
        &ACTORS.male_guarantor.identity,
        "M",
        "guarantor",
        "1",
        &base.creation_date,
    ));
    let (v_valid, _) = base
        .create_transaction(
            &REGULAR_TEST_STANDARD.0,
            &ACTORS.alice.identity.user_id,
            &ACTORS.alice.identity.signing_key,
            derive_holder_key(&base, &ACTORS.alice.identity.signing_key),
            &ACTORS.bob.identity.user_id,
            "50",
            None,
        )
        .unwrap();

    let tx_err = v_valid
        .create_transaction(
            &REGULAR_TEST_STANDARD.0,
            &ACTORS.bob.identity.user_id,
            &ACTORS.bob.identity.signing_key,
            derive_holder_key(&v_valid, &ACTORS.bob.identity.signing_key),
            &ACTORS.david.identity.user_id,
            "+10",
            None,
        )
        .unwrap_err();
    assert!(matches!(
        tx_err,
        VoucherCoreError::Wallet(WalletError::InvalidAmount { reason: _ })
    ));

    let claim_err = v_valid
        .create_claim_transaction(
            &REGULAR_TEST_STANDARD.0,
            &ACTORS.bob.identity.user_id,
            &ACTORS.bob.identity.signing_key,
            derive_holder_key(&v_valid, &ACTORS.bob.identity.signing_key),
            &ACTORS.male_guarantor.identity.user_id,
            "1_0",
            None,
        )
        .unwrap_err();
    assert!(matches!(
        claim_err,
        VoucherCoreError::Wallet(WalletError::InvalidAmount { reason: _ })
    ));
}
