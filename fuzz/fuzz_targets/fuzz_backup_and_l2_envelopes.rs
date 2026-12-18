#![no_main]

use human_money_core::app_service::AppService;
use human_money_core::models::backup::{
    BackupManifestPayload, BackupRestoreCredentials, EncryptedBackupManifest,
};
use human_money_core::models::layer2_api::{SyncLockBatchRequest, SyncLockBatchResponse};
use human_money_core::services::l2_gateway;
use humoco_proto::causal::CausalOutputProof;
use humoco_proto::{
    AnchorManifest, EquivocationProof, GenesisTicket, LockEntry, LockReceipt, QuorumCertificate,
};
use libfuzzer_sys::fuzz_target;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::{Mutex, OnceLock};

static APP_BASE: OnceLock<PathBuf> = OnceLock::new();
static APP_SERVICE: OnceLock<Mutex<AppService>> = OnceLock::new();

fn scratch_dir() -> &'static PathBuf {
    APP_BASE.get_or_init(|| {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("target")
            .join("hmc_fuzz_backup_scratch");
        let _ = std::fs::remove_dir_all(&p);
        let _ = std::fs::create_dir_all(&p);
        p
    })
}

fn app_service() -> &'static Mutex<AppService> {
    APP_SERVICE.get_or_init(|| {
        Mutex::new(AppService::new(scratch_dir()).expect("AppService initialization"))
    })
}

fuzz_target!(|data: &[u8]| {
    let mut app = app_service().lock().expect("app mutex");

    // =========================================================================
    // Part A: Differential Backup Inspection & Archive Parsing Entrypoints
    // =========================================================================

    let _ = app.inspect_backup(
        data,
        &BackupRestoreCredentials::BackupPassword("fuzz_password"),
    );
    let _ = app.inspect_backup(data, &BackupRestoreCredentials::BackupPassword(""));
    let _ = app.inspect_backup(
        data,
        &BackupRestoreCredentials::Mnemonic {
            phrase: "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about",
            passphrase: None,
            language: human_money_core::MnemonicLanguage::English,
        },
    );

    if let Ok(manifest) = serde_json::from_slice::<EncryptedBackupManifest>(data) {
        let _ = manifest.format.len();
        let _ = manifest.protection_mode.len();
    }

    if let Ok(payload) = serde_json::from_slice::<BackupManifestPayload>(data) {
        for (blob, path) in &payload.blob_map {
            let _ = blob.len();
            let _ = path.len();
            let _ = path.contains("..");
        }
    }

    if data.len() <= 64 * 1024 {
        let mut blobs = HashMap::new();
        blobs.insert("blob_test.enc".to_string(), data.to_vec());
        let _ = app.restore_backup(
            data,
            &blobs,
            BackupRestoreCredentials::BackupPassword("fuzz_password"),
            "new_local_password",
            "fuzz_instance_id".into(),
        );
        if app.is_wallet_unlocked() {
            app.logout();
            let dir = scratch_dir();
            let _ = std::fs::remove_dir_all(dir);
            let _ = std::fs::create_dir_all(dir);
        }
    }
    drop(app);

    // =========================================================================
    // Part B: Sync Lock Wire Formats, Proofs & Checkout Verifiers
    // =========================================================================

    // 1. Fixed 701-byte wire LockEntry decoding, Pro-Hop AEAD, and proof verification
    if let Ok(entry) = LockEntry::from_wire_bytes(data) {
        let dummy_anchor = [0x11u8; 32];
        let dummy_secret = [0x33u8; 32];
        let dummy_ds_tag = [0x22u8; 32];
        let _ = l2_gateway::decrypt_hop_payload(&dummy_anchor, &dummy_secret, &dummy_ds_tag, &entry);
        let _ = l2_gateway::verify_lock_entry_proof(
            &entry,
            &dummy_anchor,
            &dummy_secret,
            &dummy_ds_tag,
            "fuzz_voucher_id",
            None,
            None,
            0,
            None,
            None,
            false,
        );
    }

    // 2. Sync Lock JSON envelopes & committee manifests
    if let Ok(manifest) = serde_json::from_slice::<AnchorManifest>(data) {
        let _ = manifest.validate();
        let _ = manifest.rev1_anchor_id();
    }
    if let Ok(ticket) = serde_json::from_slice::<GenesisTicket>(data) {
        let _ = ticket.verify();
    }
    if let Ok(receipt) = serde_json::from_slice::<LockReceipt>(data) {
        let _ = receipt.verify_signature();
        let _ = l2_gateway::detect_equivocation(&[receipt]);
    }
    if let Ok(qc) = serde_json::from_slice::<QuorumCertificate>(data) {
        let _ = l2_gateway::detect_equivocation(&qc.receipts);
    }
    if let Ok(eq) = serde_json::from_slice::<EquivocationProof>(data) {
        let _ = eq.verify();
    }
    if let Ok(req) = serde_json::from_slice::<SyncLockBatchRequest>(data) {
        let _ = req.entries.len();
    }
    if let Ok(resp) = serde_json::from_slice::<SyncLockBatchResponse>(data) {
        let _ = l2_gateway::detect_equivocation(&resp.receipts);
    }
    if let Ok(causal) = serde_json::from_slice::<CausalOutputProof>(data) {
        let _ = serde_json::to_vec(&causal);
    }
});
