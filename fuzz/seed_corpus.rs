#[path = "common.rs"]
mod common;

use ed25519_dalek::{Signer, SigningKey};
use human_money_core::app_service::AppService;
use human_money_core::models::backup::BackupProtection;
use human_money_core::models::conflict::{ProofOfDoubleSpend, TransactionFingerprint};
use human_money_core::models::layer2_api::{SyncLockBatchRequest, SyncLockBatchResponse};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::secure_container::{
    ContainerConfig, PayloadType, PrivacyMode, SecureContainer,
};
use human_money_core::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
use human_money_core::services::bundle_processor::create_and_encrypt_bundle;
use human_money_core::services::conflict_manager::create_fingerprint_for_transaction;
use human_money_core::services::{crypto, l2_causality, l2_gateway};
use human_money_core::{MnemonicLanguage, ProfileCreationOrigin};
use humoco_proto::crypto::{derive_bucket, format_lock_delegate_message};
use humoco_proto::retention::encode_quarter;
use humoco_proto::{
    AnchorAuthority, AnchorManifest, EquivocationProof, GenesisTicket, LockReceipt,
    LockReceiptKind, NominatedBy, QuorumCertificate, ServerEntry,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

struct ScratchDirGuard(PathBuf);

impl ScratchDirGuard {
    fn new(path: PathBuf) -> std::io::Result<Self> {
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sample_server(seed: u8, role: NominatedBy) -> (ServerEntry, SigningKey) {
    let admin_sk = SigningKey::from_bytes(&[seed; 32]);
    let admin_pub = admin_sk.verifying_key().to_bytes();
    let lock_sk = SigningKey::from_bytes(&[seed.wrapping_add(100); 32]);
    let lock_pub = lock_sk.verifying_key().to_bytes();
    let write_url = format!("https://s{seed}.example/sync.php");
    let read_url = format!("https://s{seed}.example/locks");
    let locator_issued_at = 1_794_916_800;
    let msg = format_lock_delegate_message(&admin_pub, &lock_pub, &write_url, &read_url, locator_issued_at);
    let locator_sig = admin_sk.sign(msg.as_bytes()).to_bytes();
    (
        ServerEntry {
            write_url,
            read_url,
            admin_pub,
            lock_pub,
            nominated_by: role,
            locator_issued_at,
            locator_sig,
        },
        lock_sk,
    )
}

fn sign_receipt(
    lock_sk: &SigningKey,
    kind: LockReceiptKind,
    bucket: [u8; 32],
    slot: [u8; 32],
    child_lock: [u8; 32],
    entry_hash: [u8; 32],
    retain_until_quarter: u16,
    recipient_nonce: [u8; 32],
) -> LockReceipt {
    let mut receipt = LockReceipt {
        kind,
        lock_pub: lock_sk.verifying_key().to_bytes(),
        bucket,
        slot,
        child_lock,
        entry_hash,
        retain_until_quarter,
        manifest_revision: 1,
        write_seq: 1,
        bucket_head: [0x55; 32],
        recipient_nonce,
        sig: [0u8; 64],
    };
    receipt.sig = lock_sk.sign(&receipt.digest()).to_bytes();
    receipt
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let core_dir = manifest_dir.parent().expect("fuzz dir must have parent");
    let base_dir = manifest_dir.join("corpus");

    let alice = common::alice();
    let bob = common::bob();
    let (standard, standard_hash) = common::freetaler_standard();

    // -------------------------------------------------------------------------
    // 1. Corpus for fuzz_secure_container
    // -------------------------------------------------------------------------
    let c1_dir = base_dir.join("fuzz_secure_container");
    fs::create_dir_all(&c1_dir)?;

    let c_asym = SecureContainer::seal(
        alice,
        &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
        b"{\"test\": \"payload_data\"}",
        PayloadType::Generic("test".into()),
    )?;
    fs::write(c1_dir.join("seed_asym_trial.json"), serde_json::to_vec_pretty(&c_asym)?)?;

    let c_hashed = SecureContainer::seal(
        alice,
        &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::HashedRouting),
        b"{\"test\": \"payload_hashed\"}",
        PayloadType::Generic("test".into()),
    )?;
    fs::write(c1_dir.join("seed_asym_hashed.json"), serde_json::to_vec_pretty(&c_hashed)?)?;

    let c_sym = SecureContainer::seal(
        alice,
        &ContainerConfig::Password("correct_or_wrong_password".into()),
        b"{\"test\": \"payload_sym\"}",
        PayloadType::Generic("test".into()),
    )?;
    fs::write(c1_dir.join("seed_sym.json"), serde_json::to_vec_pretty(&c_sym)?)?;

    let c_clear = SecureContainer::seal(
        alice,
        &ContainerConfig::Cleartext,
        b"{\"test\": \"payload_clear\"}",
        PayloadType::Generic("test".into()),
    )?;
    fs::write(c1_dir.join("seed_clear.json"), serde_json::to_vec_pretty(&c_clear)?)?;

    // -------------------------------------------------------------------------
    // Build a real L1 voucher + valid spend + conflicting spend (SST V5)
    // -------------------------------------------------------------------------
    let voucher_data = NewVoucherData {
        creator_profile: PublicProfile {
            id: Some(alice.user_id.clone()),
            ..Default::default()
        },
        non_redeemable_test_voucher: true,
        nominal_value: ValueDefinition {
            unit: standard.immutable.blueprint.unit.clone(),
            amount: "100.00".to_string(),
            ..Default::default()
        },
        validity_duration: Some("P4Y".to_string()),
        layer2_anchor: None,
        ..Default::default()
    };
    let initial_voucher =
        Voucher::create_with_key(voucher_data, standard, standard_hash, &alice.signing_key)?;
    let init_nonce = bs58::decode(&initial_voucher.voucher_nonce).into_vec()?;
    let holder_key = crypto::derive_holder_ephemeral_key(&alice.signing_key, &init_nonce)?;

    let (voucher_tx1, _secrets1) = initial_voucher.create_transaction(
        standard,
        &alice.user_id,
        &alice.signing_key,
        &holder_key,
        &bob.user_id,
        "40.00",
        None,
    )?;

    let (voucher_tx1_fork, _secrets2) = initial_voucher.create_transaction(
        standard,
        &alice.user_id,
        &alice.signing_key,
        &holder_key,
        &bob.user_id,
        "35.00",
        None,
    )?;

    let fp1 = create_fingerprint_for_transaction(&voucher_tx1.transactions[1], &voucher_tx1)?;
    let fp2 =
        create_fingerprint_for_transaction(&voucher_tx1_fork.transactions[1], &voucher_tx1_fork)?;

    // -------------------------------------------------------------------------
    // 2. Corpus for fuzz_bundle_ingress
    // -------------------------------------------------------------------------
    let c2_dir = base_dir.join("fuzz_bundle_ingress");
    fs::create_dir_all(&c2_dir)?;

    let (bundle_bytes, bundle_obj) = create_and_encrypt_bundle(
        alice,
        vec![voucher_tx1.clone()],
        &bob.user_id,
        Some("fuzzing seed transaction note".into()),
        vec![fp1.clone()],
        vec![],
        Some("Alice".into()),
    )?;
    fs::write(c2_dir.join("seed_sealed_bundle.bin"), &bundle_bytes)?;
    fs::write(c2_dir.join("seed_bundle_raw.json"), serde_json::to_vec_pretty(&bundle_obj)?)?;

    // -------------------------------------------------------------------------
    // 3. Corpus for fuzz_voucher_and_standard_parser
    // -------------------------------------------------------------------------
    let c3_dir = base_dir.join("fuzz_voucher_and_standard_parser");
    fs::create_dir_all(&c3_dir)?;

    for (name, rel) in [
        ("seed_freetaler.toml", "voucher_standards/freetaler_v1/standard.toml"),
        ("seed_minuto.toml", "voucher_standards/minuto_v1/standard.toml"),
        ("seed_template.toml", "voucher_standards/standard_template.toml"),
    ] {
        let p = core_dir.join(rel);
        if let Ok(content) = fs::read_to_string(&p) {
            fs::write(c3_dir.join(name), content)?;
        }
    }

    fs::write(c3_dir.join("seed_voucher.json"), serde_json::to_vec_pretty(&voucher_tx1)?)?;
    fs::write(c3_dir.join("seed_rfc3339.txt"), b"2026-09-19T19:00:00.000000Z")?;
    fs::write(c3_dir.join("seed_iso_duration.txt"), b"P3Y6M")?;

    // -------------------------------------------------------------------------
    // 4. Corpus for fuzz_conflict_proof_and_sst
    // -------------------------------------------------------------------------
    let c4_dir = base_dir.join("fuzz_conflict_proof_and_sst");
    fs::create_dir_all(&c4_dir)?;

    let proof = ProofOfDoubleSpend {
        fingerprints: vec![fp1.clone(), fp2.clone()],
        relay_evidence: None,
        proof_id: "test_proof_id_1234567890".into(),
        offender_id: alice.user_id.clone(),
        fork_point_prev_hash: voucher_tx1.transactions[1].prev_hash.clone(),
        ds_tag: fp1.ds_tag.clone(),
        conflicting_transactions: vec![
            voucher_tx1.transactions[1].clone(),
            voucher_tx1_fork.transactions[1].clone(),
        ],
        deletable_at: fp1.deletable_at.clone(),
        reporter_id: bob.user_id.clone(),
        report_timestamp: "2026-09-19T19:00:00Z".into(),
        reporter_signature: "placeholder_sig".into(),
        affected_voucher_name: Some("FreeTaler".into()),
        voucher_standard_uuid: Some(voucher_tx1.voucher_standard.uuid.clone()),
        resolutions: None,
        non_redeemable_test_voucher: true,
    };
    fs::write(c4_dir.join("seed_proof.json"), serde_json::to_vec_pretty(&proof)?)?;
    fs::write(c4_dir.join("seed_fingerprint.json"), serde_json::to_vec_pretty(&fp1)?)?;
    if let Some(trap) = &voucher_tx1.transactions[1].trap_data {
        fs::write(c4_dir.join("seed_trap_data.json"), serde_json::to_vec_pretty(trap)?)?;
    }
    let fp_pair: (&TransactionFingerprint, &TransactionFingerprint) = (&fp1, &fp2);
    fs::write(
        c4_dir.join("seed_conflicting_fps.json"),
        serde_json::to_vec_pretty(&fp_pair)?,
    )?;

    // -------------------------------------------------------------------------
    // 5. Corpus for fuzz_backup_and_l2_envelopes
    // -------------------------------------------------------------------------
    let c5_dir = base_dir.join("fuzz_backup_and_l2_envelopes");
    fs::create_dir_all(&c5_dir)?;

    let scratch = ScratchDirGuard::new(manifest_dir.join("target/seed_backup_scratch"))?;
    let mut app = AppService::new(scratch.path())?;
    app.create_profile(
        "FuzzSeedProfile",
        common::ALICE_MNEMONIC,
        None,
        "fuzz_local_pw",
        MnemonicLanguage::English,
        "seed-corpus-instance".into(),
        true,
        ProfileCreationOrigin::Fresh,
    )?;
    app.unlock_session("fuzz_local_pw", 3600)?;

    let diff_pw = app.create_differential_backup(
        None,
        BackupProtection::CustomBackupPassword("fuzz_password"),
        Some("fuzz_local_pw"),
    )?;
    fs::write(c5_dir.join("seed_backup_manifest_pw.json"), &diff_pw.encrypted_manifest_bytes)?;
    if let Some((_blob_name, blob_bytes)) = diff_pw.put_blobs.iter().next() {
        fs::write(c5_dir.join("seed_backup_blob.bin"), blob_bytes)?;
    }

    let diff_mn = app.create_differential_backup(
        None,
        BackupProtection::MnemonicOnly,
        Some("fuzz_local_pw"),
    )?;
    fs::write(
        c5_dir.join("seed_backup_manifest_mnemonic.json"),
        &diff_mn.encrypted_manifest_bytes,
    )?;
    drop(app);
    drop(scratch);

    // Sync-Lock committee & L2 voucher artifacts
    let (s1, sk1) = sample_server(1, NominatedBy::Creator);
    let (s2, sk2) = sample_server(2, NominatedBy::Creator);
    let (s3, _sk3) = sample_server(3, NominatedBy::Creator);
    let anchor_nonce = b"fuzz-seed-anchor-nonce";
    let creator_mig_sk = l2_gateway::derive_anchor_mig_signing_key(alice, anchor_nonce)?;
    let retain_until_quarter = encode_quarter(2031, 4).expect("valid quarter");
    let anchor_manifest = AnchorManifest {
        revision: 1,
        threshold: 2,
        servers: vec![s1.clone(), s2.clone(), s3],
        successors: Vec::new(),
        authority: AnchorAuthority {
            creator_mig_pub: creator_mig_sk.verifying_key().to_bytes(),
            cosigner_mig_pubs: Vec::new(),
        },
        migration_chain: Vec::new(),
        issued_at_ms: 1_794_916_800_000,
        retain_until_quarter,
    };
    let anchor_id = anchor_manifest.rev1_anchor_id()?;
    fs::write(
        c5_dir.join("seed_anchor_manifest.json"),
        serde_json::to_vec_pretty(&anchor_manifest)?,
    )?;

    let l2_voucher_data = NewVoucherData {
        creator_profile: PublicProfile {
            id: Some(alice.user_id.clone()),
            ..Default::default()
        },
        non_redeemable_test_voucher: true,
        nominal_value: ValueDefinition {
            unit: standard.immutable.blueprint.unit.clone(),
            amount: "100.00".to_string(),
            ..Default::default()
        },
        validity_duration: Some("P4Y".to_string()),
        layer2_anchor: Some(anchor_id),
        ..Default::default()
    };
    let l2_init =
        Voucher::create_with_key(l2_voucher_data, standard, standard_hash, &alice.signing_key)?;
    let l2_init_nonce = bs58::decode(&l2_init.voucher_nonce).into_vec()?;
    let (genesis_secret, _genesis_public) =
        crypto::derive_ephemeral_key_pair(&alice.signing_key, &l2_init_nonce, "genesis")?;

    let causal_init = l2_causality::create_output_proof(&l2_init, genesis_secret)?;
    fs::write(
        c5_dir.join("seed_causal_output_proof.json"),
        serde_json::to_vec_pretty(&causal_init)?,
    )?;

    let mut outputs = BTreeMap::new();
    outputs.insert(l2_init.transactions[0].t_id.clone(), causal_init.clone());
    let root_mig_sig = l2_gateway::sign_root_mig_auth(
        &creator_mig_sk,
        &anchor_id,
        &causal_init.slot,
        &causal_init.sender_pubkey,
    );
    let lock_entry = l2_gateway::build_hop_lock_entry(&l2_init, 0, &outputs, Some(root_mig_sig), 0)?;
    let wire_bytes = lock_entry.to_wire_bytes().expect("valid 701-byte wire LockEntry");
    fs::write(c5_dir.join("seed_lock_entry.bin"), &wire_bytes)?;

    let entry_hash = lock_entry.entry_hash().expect("valid entry_hash");

    let bucket1 = derive_bucket(&anchor_id, &s1.lock_pub);
    let bucket2 = derive_bucket(&anchor_id, &s2.lock_pub);
    let recipient_nonce = [0x33u8; 32];

    let mut ticket = GenesisTicket {
        anchor_id,
        retain_until_quarter,
        issued_at: 1_794_916_800,
        lock_pub: s1.lock_pub,
        bound_root_slot: Some(causal_init.slot),
        sig: [0u8; 64],
    };
    ticket.sig = sk1.sign(&ticket.digest()).to_bytes();
    fs::write(c5_dir.join("seed_genesis_ticket.json"), serde_json::to_vec_pretty(&ticket)?)?;

    let receipt1 = sign_receipt(
        &sk1,
        LockReceiptKind::FirstWrite,
        bucket1,
        lock_entry.slot,
        lock_entry.child_lock,
        entry_hash,
        retain_until_quarter,
        recipient_nonce,
    );
    let receipt2 = sign_receipt(
        &sk2,
        LockReceiptKind::FirstWrite,
        bucket2,
        lock_entry.slot,
        lock_entry.child_lock,
        entry_hash,
        retain_until_quarter,
        recipient_nonce,
    );
    fs::write(c5_dir.join("seed_lock_receipt.json"), serde_json::to_vec_pretty(&receipt1)?)?;

    let qc = QuorumCertificate {
        slot: lock_entry.slot,
        child_lock: lock_entry.child_lock,
        receipts: vec![receipt1.clone(), receipt2.clone()],
    };
    fs::write(c5_dir.join("seed_quorum_cert.json"), serde_json::to_vec_pretty(&qc)?)?;

    let conflicting_receipt1 = sign_receipt(
        &sk1,
        LockReceiptKind::FirstWrite,
        bucket1,
        lock_entry.slot,
        [0x99u8; 32],
        [0x88u8; 32],
        retain_until_quarter,
        recipient_nonce,
    );
    let equivocation = EquivocationProof {
        receipt_a: receipt1.clone(),
        receipt_b: conflicting_receipt1,
    };
    fs::write(
        c5_dir.join("seed_equivocation_proof.json"),
        serde_json::to_vec_pretty(&equivocation)?,
    )?;

    let req = SyncLockBatchRequest {
        anchor_id,
        bucket: bucket1,
        recipient_nonce,
        entries: vec![hex::encode(wire_bytes)],
        manifest: Some(anchor_manifest),
        genesis_ticket: Some(ticket),
        known_head_receipt: None,
        quorum_certificates: vec![qc],
    };
    fs::write(c5_dir.join("seed_sync_lock_req.json"), serde_json::to_vec_pretty(&req)?)?;

    let resp = SyncLockBatchResponse {
        status: "ok".into(),
        bucket: bucket1,
        retain_until_quarter,
        receipts: vec![receipt1],
        conflict: None,
    };
    fs::write(c5_dir.join("seed_sync_lock_resp.json"), serde_json::to_vec_pretty(&resp)?)?;

    println!("Corpus successfully seeded across all 5 targets!");
    Ok(())
}
