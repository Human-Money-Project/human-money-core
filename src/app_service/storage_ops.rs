//! # src/app_service/storage_ops.rs
//!
//! Contains the `AppService` operations for storage-related concerns:
//! seals, storage integrity, standard-container import/export/delete,
//! and generic encrypted data storage.
//! Consolidates the former `seal_handler.rs`, `standard_container_handler.rs`
//! and `data_encryption.rs`.

use super::{AppService, AppState, TransactionOutcome};
use crate::Error;
use crate::app_service::orchestrator::TransactionOrchestrator;
use crate::models::seal::{SealSyncState, SyncStatus, WalletSeal};
use crate::models::secure_container::{ContainerConfig, PayloadType, SecureContainer};
use crate::models::storage_integrity::StorageIntegrityRecord;
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::storage::{
    AccessMode, AuthMethod, FileStorage, StorageBlobEntry, StorageTier, StorageUsageSummary,
    WalletLockGuard,
};
use std::fs;
use std::path::Path;

fn is_single_normal_path_component(s: &str) -> bool {
    if s.is_empty() || s.contains('/') || s.contains('\\') || s.contains('\0') {
        return false;
    }
    let mut comps = Path::new(s).components();
    matches!(comps.next(), Some(std::path::Component::Normal(_))) && comps.next().is_none()
}

fn write_standard_file_atomic(dest: &Path, data: &[u8]) -> Result<(), Error> {
    use rand_core::{OsRng, RngCore};
    use std::io::Write;
    let mut nonce_bytes = [0u8; 16];
    OsRng.fill_bytes(&mut nonce_bytes);
    let mut tmp_os = dest.as_os_str().to_os_string();
    tmp_os.push(".tmp.");
    tmp_os.push(hex::encode(nonce_bytes));
    let tmp = std::path::PathBuf::from(tmp_os);
    let write_res = (|| -> Result<(), Error> {
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let mut file = opts.open(&tmp)?;
        file.write_all(data)?;
        #[cfg(not(target_arch = "wasm32"))]
        file.sync_all()?;
        fs::rename(&tmp, dest)?;
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    write_res
}

fn find_installed_standard_by_uuid(
    target_dir: &Path,
    standard_uuid: &str,
) -> Result<Option<std::path::PathBuf>, Error> {
    match fs::symlink_metadata(target_dir) {
        Ok(meta) => {
            if !meta.is_dir() {
                return Err(Error::Storage(
                    crate::storage::StorageError::IntegrityViolation(format!(
                        "Standards target '{}' is a symlink or non-directory",
                        target_dir.display()
                    )),
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(Error::from(e)),
    }

    let mut children: Vec<std::path::PathBuf> = fs::read_dir(target_dir)?
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .collect();
    children.sort();

    let mut alias_match: Option<std::path::PathBuf> = None;

    for child_path in children {
        let is_exact_folder =
            child_path.file_name().and_then(|n| n.to_str()) == Some(standard_uuid);
        let child_meta = match fs::symlink_metadata(&child_path) {
            Ok(m) => m,
            Err(_) => continue,
        };
        if !child_meta.is_dir() {
            if is_exact_folder {
                return Err(Error::Storage(
                    crate::storage::StorageError::IntegrityViolation(format!(
                        "Standard folder '{}' is a symlink or non-directory",
                        child_path.display()
                    )),
                ));
            }
            continue;
        }

        let candidate = child_path.join("standard.toml");
        match fs::symlink_metadata(&candidate) {
            Ok(fmeta) => {
                if !fmeta.file_type().is_file() {
                    if is_exact_folder {
                        return Err(Error::Storage(
                            crate::storage::StorageError::IntegrityViolation(format!(
                                "Standard file '{}' is a symlink or non-regular file",
                                candidate.display()
                            )),
                        ));
                    }
                    continue;
                }
                if is_exact_folder {
                    return Ok(Some(candidate));
                }
                if alias_match.is_none()
                    && let Ok(content) = fs::read_to_string(&candidate)
                    && let Ok((def, _)) = VoucherStandardDefinition::from_toml(&content)
                    && def.immutable.identity.uuid == standard_uuid
                {
                    alias_match = Some(candidate);
                }
            }
            Err(_) => continue,
        }
    }

    Ok(alias_match)
}

impl AppService {
    // --- Seal & Integrity (from seal_handler) ---

    /// Checks the integrity of all storage items against the Storage Integrity Record.
    ///
    /// # Arguments
    /// * `password` - Optional, for authentication.
    pub fn check_integrity(
        &mut self,
        password: Option<&str>,
    ) -> Result<crate::models::storage_integrity::IntegrityReport, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth = Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                )?;

                let integrity_record = storage.load_integrity()?;
                let seal_record = storage.load_seal(&auth)?;

                match (integrity_record, seal_record) {
                    (Some(ir), Some(s)) => {
                        let actual_hashes = storage.get_all_item_hashes()?;
                        ir.verify(&s.seal, actual_hashes, &identity.user_id)
                    }
                    (None, Some(_)) => Ok(
                        crate::models::storage_integrity::IntegrityReport::MissingIntegrityRecord,
                    ),
                    (Some(_), None) => {
                        return Err(Error::Storage(crate::StorageError::IntegrityViolation(
                            "StorageIntegrityRecord exists without WalletSeal (seal.enc missing)"
                                .to_string(),
                        )));
                    }
                    (None, None) => {
                        return Err(Error::Storage(crate::StorageError::IntegrityViolation(
                            "Both storage_integrity.json and seal.enc are missing".to_string(),
                        )));
                    }
                }
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Repairs the Storage Integrity Record by accepting the current state of the files as "correct".
    ///
    /// This method should only be called if the user has explicitly confirmed the integrity
    /// warning (e.g., "OK, I accept these changes").
    /// Creates a new, signed Integrity Record for all currently existing records.
    ///
    /// # Arguments
    /// * `password` - Optional, for authentication.
    pub fn repair_integrity(&mut self, password: Option<&str>) -> Result<(), Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        match &mut self.state {
            AppState::Unlocked {
                storage,
                wallet,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth = Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                )?;
                let _guard = crate::storage::WalletLockGuard::new(storage)?;

                // 0. Settle any interrupted journal or orphaned .tmp.* files before signing hashes,
                //    then enforce an unlocked valid seal BEFORE loading/checking disk state so a locked
                //    seal always surfaces `WalletLockedDueToFork` cleanly even with dirty side files (#6A).
                let _ = storage.recover_wallet_transaction(&auth)?;
                let local_instance_id = wallet.local_instance_id.clone();

                // 1. Load current seal (base point for the integrity record) and enforce unlocked valid seal
                let record = storage.load_seal(&auth)?.ok_or_else(|| {
                    Error::App(crate::error::AppError::MissingSealForIntegrityRepair)
                })?;
                if record.is_locked() {
                    if let Some(reason) = &record.lock_reason {
                        return Err(reason.to_error());
                    }
                    return Err(Error::WalletLockedDueToFork);
                }
                match record.seal.verify_integrity(
                    &identity.user_id,
                    &identity.user_id,
                    &local_instance_id,
                )? {
                    crate::models::seal::SealValidationResult::Valid => {}
                    other => {
                        return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                            details: format!("{other:?}"),
                        }));
                    }
                }
                let (fresh_wallet, _) =
                    crate::wallet::Wallet::load(storage, &auth, local_instance_id.clone())?;
                crate::storage::seal_service::SealService::verify_raw_disk_state_matches_seal(
                    storage,
                    &auth,
                    &record.seal,
                )?;
                *wallet = fresh_wallet;

                // 2. Read current hashes from disk
                let hashes = storage.get_all_item_hashes()?;

                // 3. Create a new integrity record
                let integrity_record =
                    StorageIntegrityRecord::create_record(identity, &record.seal, hashes)?;

                // 4. Save
                storage.save_integrity(&integrity_record)?;

                Ok(())
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    // --- B) Local Sync Tracking (Upload Workflow for Client Apps) ---

    /// Returns the current sync status of the local seal.
    #[allow(unused_variables)]
    pub fn get_seal_sync_status(&self) -> Result<SyncStatus, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                ..
            } => {
                let auth = self.get_read_auth(session_cache)?;
                let record = storage.load_seal(&auth)?;

                match record {
                    Some(r) => Ok(r.sync_status),
                    None => Err(Error::App(crate::error::AppError::MissingSealForRecovery)),
                }
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Returns the raw `WalletSeal` (without metadata!) as a JSON byte array for upload.
    #[allow(unused_variables)]
    pub fn get_seal_for_upload(&self) -> Result<Option<Vec<u8>>, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                ..
            } => {
                let auth = self.get_read_auth(session_cache)?;
                let record = storage.load_seal(&auth)?;

                match record {
                    Some(r) => match r.sync_status {
                        SyncStatus::PendingUpload => {
                            let seal_bytes = serde_json::to_vec(&r.seal)?;
                            Ok(Some(seal_bytes))
                        }
                        SyncStatus::Synced => Ok(None),
                    },
                    None => Ok(None),
                }
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Returns the current local `WalletSeal` regardless of upload status.
    pub fn get_current_seal(&self) -> Result<Option<WalletSeal>, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                ..
            } => {
                let auth = match self.get_read_auth(session_cache) {
                    Ok(a) => a,
                    Err(Error::SessionNotActive(_)) => AuthMethod::RecoveryIdentity(identity),
                    Err(e) => return Err(e),
                };
                Ok(storage.load_seal(&auth)?.map(|r| r.seal))
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Acknowledges the successful upload of a seal to the server.
    ///
    /// Standardized via [`TransactionOrchestrator`]:
    /// only `storage.save_seal` is performed without a wallet generation bump,
    /// under the same fork-lock, file-lock and seal-gate discipline as all
    /// other mutating commands.
    pub fn acknowledge_seal_sync(
        &mut self,
        uploaded_seal_hash: &str,
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let uploaded = uploaded_seal_hash.to_string();
        TransactionOrchestrator::execute_seal_only(
            self,
            password,
            |storage, auth, _wallet, _identity| {
                let record_opt = storage.load_seal(auth)?;
                match record_opt {
                    Some(mut record) => {
                        let current_hash = record.seal.compute_hash()?;
                        if current_hash != uploaded {
                            return Err(Error::SealSyncRaceCondition);
                        }
                        record.pin_backup_hash(uploaded);
                        record.sync_status = SyncStatus::Synced;
                        storage.save_seal(auth, &record)?;
                        Ok(())
                    }
                    None => Err(Error::RequiresSealRecovery),
                }
            },
        )
    }

    /// Pins `seal_hash` in the local `LocalSealRecord` before uploading or writing a backup so
    /// lagging cloud mirrors or USB backups (> `MAX_RECENT_SEALS` behind) remain `LocalIsNewer`.
    pub fn pin_backup_seal_hash(
        &mut self,
        seal_hash: &str,
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let target = seal_hash.to_string();
        TransactionOrchestrator::execute_seal_only(
            self,
            password,
            |storage, auth, _wallet, _identity| {
                let mut record = storage
                    .load_seal(auth)?
                    .ok_or(Error::RequiresSealRecovery)?;
                let mut is_known = record.seal.compute_hash()? == target;
                if !is_known {
                    for s in &record.recent_seals {
                        if s.compute_hash()? == target {
                            is_known = true;
                            break;
                        }
                    }
                }
                if !is_known {
                    return Err(Error::ValidationFailed(
                        "Requested backup seal hash is not present in local seal history"
                            .to_string(),
                    ));
                }
                if record
                    .pinned_backup_hashes
                    .last()
                    .is_some_and(|h| h == &target)
                {
                    return Ok(());
                }
                record.pin_backup_hash(target);
                storage.save_seal(auth, &record)?;
                Ok(())
            },
        )
    }

    // --- C) Remote Sync Check & Hard Lock ---

    /// Compares a seal downloaded from the server with the local seal.
    pub fn compare_remote_seal(
        &mut self,
        remote_seal_bytes: &[u8],
        password: Option<&str>,
    ) -> Result<SealSyncState, Error> {
        let remote_seal = WalletSeal::from_json_bytes(remote_seal_bytes)?;
        self.compare_remote_seal_inner(&remote_seal, None, password)
    }

    /// Compares a verified remote seal and its signed linear seal chain against the local seal.
    pub fn compare_remote_seal_with_chain(
        &mut self,
        remote_seal: &WalletSeal,
        remote_chain: &[WalletSeal],
        password: Option<&str>,
    ) -> Result<SealSyncState, Error> {
        self.compare_remote_seal_inner(remote_seal, Some(remote_chain), password)
    }

    fn compare_remote_seal_inner(
        &mut self,
        remote_seal: &WalletSeal,
        remote_chain: Option<&[WalletSeal]>,
        password: Option<&str>,
    ) -> Result<SealSyncState, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        let remote_seal = remote_seal.clone();
        let remote_chain_owned = remote_chain.map(|c| c.to_vec());
        TransactionOrchestrator::execute_seal_lock_latch(
            self,
            password,
            |storage, auth, wallet, identity| {
                match remote_seal.verify_integrity(
                    &identity.user_id,
                    &identity.user_id,
                    &wallet.local_instance_id,
                ) {
                    Ok(crate::models::seal::SealValidationResult::Valid) => {}
                    Ok(crate::models::seal::SealValidationResult::DeviceMismatch { .. }) => {
                        // Remote seal from other device is OK for comparison (indicator for fork check)
                    }
                    Ok(other) => {
                        return Err(Error::App(
                            crate::error::AppError::RemoteSealIntegrityFailed {
                                details: format!("{:?}", other),
                            },
                        ));
                    }
                    Err(e) => return Err(e),
                }

                let record = match storage.load_seal(auth)? {
                    Some(r) => r,
                    None => return Err(Error::App(crate::error::AppError::MissingLocalSeal)),
                };

                let sync_state = record.compare_with_remote(
                    &remote_seal,
                    remote_chain_owned.as_deref().unwrap_or(&[]),
                );

                let wrote_lock = if sync_state == SealSyncState::ForkDetected {
                    let mut locked_record = record;
                    let next_reason = crate::models::seal::SealLockReason::escalate(
                        locked_record.lock_reason.clone(),
                        crate::models::seal::SealLockReason::ForkDetected,
                    );
                    if locked_record.lock_reason.as_ref() != Some(&next_reason) {
                        locked_record.lock_reason = Some(next_reason);
                        storage.save_seal(auth, &locked_record)?;
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };

                Ok((sync_state, wrote_lock))
            },
        )
    }

    /// Exports the local `(seal, recent_seals)` encrypted into a fixed `16 KiB`
    /// `SealSyncEnvelope` for the lightweight Postbox `seal` channel.
    ///
    /// **Invariant:** Never mutates `LocalSealRecord.sync_status` so full/delta backup
    /// upload tracking stays strictly independent.
    pub fn export_encrypted_seal_envelope(
        &self,
        password: Option<&str>,
    ) -> Result<(Vec<u8>, String, u32, u64), Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth = match Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                ) {
                    Ok(a) => a,
                    Err(Error::SessionNotActive(_)) => AuthMethod::RecoveryIdentity(identity),
                    Err(e) => return Err(e),
                };
                let record = storage
                    .load_seal(&auth)?
                    .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
                let hash = record.seal.compute_hash()?;
                let epoch = record.seal.payload.epoch;
                let tx_nonce = record.seal.payload.tx_nonce;
                let bytes = crate::models::seal::encrypt_seal_sync_envelope(
                    identity,
                    &record.seal,
                    &record.recent_seals,
                )?;
                Ok((bytes, hash, epoch, tx_nonce))
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Decrypts, verifies, and classifies a remote `16 KiB` `SealSyncEnvelope` read-only
    /// (without latching locks so callers can optionally cross-check `backup` on `ForkDetected`).
    pub fn inspect_encrypted_seal_envelope(
        &self,
        encrypted_bytes: &[u8],
        password: Option<&str>,
    ) -> Result<crate::models::seal::RemoteSealInspectionReport, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                let env =
                    crate::models::seal::decrypt_seal_sync_envelope(identity, encrypted_bytes)?;
                match env.seal.verify_integrity(
                    &identity.user_id,
                    &identity.user_id,
                    &env.seal.payload.instance_id,
                ) {
                    Ok(crate::models::seal::SealValidationResult::Valid) => {}
                    Ok(other) => {
                        return Err(Error::App(
                            crate::error::AppError::RemoteSealIntegrityFailed {
                                details: format!("{other:?}"),
                            },
                        ));
                    }
                    Err(e) => return Err(e),
                }
                let auth = match Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                ) {
                    Ok(a) => a,
                    Err(Error::SessionNotActive(_)) => AuthMethod::RecoveryIdentity(identity),
                    Err(e) => return Err(e),
                };
                let record = storage
                    .load_seal(&auth)?
                    .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
                let classification = record.classify_remote(&env.seal, &env.recent_seals);
                Ok(crate::models::seal::RemoteSealInspectionReport {
                    classification,
                    remote_seal: env.seal,
                    recent_seals_count: env.recent_seals.len(),
                })
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Returns `true` when the active wallet's current epoch originated from a seed-only
    /// recovery (`epoch > 0`, earliest verified seal has `tx_nonce == 0 && prev_seal_hash == get_hash("")`).
    pub fn is_current_epoch_seed_recovery(&self, password: Option<&str>) -> Result<bool, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth = match Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                ) {
                    Ok(a) => a,
                    Err(Error::SessionNotActive(_)) => AuthMethod::RecoveryIdentity(identity),
                    Err(e) => return Err(e),
                };
                let record = storage
                    .load_seal(&auth)?
                    .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
                Ok(record.is_current_epoch_seed_recovery())
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Verifies a remote `WalletSeal` and runs the unified 4-way classification against the
    /// local seal record and `remote_chain` (single source of truth for backup/seal callers).
    pub fn classify_remote_seal_chain(
        &self,
        remote_seal: &crate::models::seal::WalletSeal,
        remote_chain: &[crate::models::seal::WalletSeal],
        password: Option<&str>,
    ) -> Result<crate::models::seal::RemoteSealClassification, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                match remote_seal.verify_integrity(
                    &identity.user_id,
                    &identity.user_id,
                    &remote_seal.payload.instance_id,
                ) {
                    Ok(crate::models::seal::SealValidationResult::Valid) => {}
                    Ok(other) => {
                        return Err(Error::App(
                            crate::error::AppError::RemoteSealIntegrityFailed {
                                details: format!("{other:?}"),
                            },
                        ));
                    }
                    Err(e) => return Err(e),
                }
                let auth = match Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                ) {
                    Ok(a) => a,
                    Err(Error::SessionNotActive(_)) => AuthMethod::RecoveryIdentity(identity),
                    Err(e) => return Err(e),
                };
                let record = storage
                    .load_seal(&auth)?
                    .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
                Ok(record.classify_remote(remote_seal, remote_chain))
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Persists an explicit lock reason into the local seal record on disk (monotonic escalation,
    /// W8-#13a: hard locks can never be downgraded to `ForkDetected`).
    /// Also wipes any secondary Quick-PIN slot immediately on `SupersededByHandover` or
    /// `ConcurrentCloneDetected` so an old device cannot be reopened with Quick-PIN.
    pub fn persist_seal_lock_reason(
        &mut self,
        reason: crate::models::seal::SealLockReason,
        password: Option<&str>,
    ) -> Result<bool, Error> {
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        TransactionOrchestrator::execute_seal_lock_latch(
            self,
            password,
            |storage, auth, _wallet, _identity| {
                if let Some(mut record) = storage.load_seal(auth)? {
                    let next_reason = crate::models::seal::SealLockReason::escalate(
                        record.lock_reason.clone(),
                        reason,
                    );
                    let wipe_secondary = matches!(
                        next_reason,
                        crate::models::seal::SealLockReason::SupersededByHandover { .. }
                            | crate::models::seal::SealLockReason::ConcurrentCloneDetected { .. }
                            | crate::models::seal::SealLockReason::ForkDetected
                    );
                    let mut wrote = false;
                    if record.lock_reason.as_ref() != Some(&next_reason) {
                        record.lock_reason = Some(next_reason);
                        storage.save_seal(auth, &record)?;
                        wrote = true;
                    }
                    if wipe_secondary {
                        let _ = storage.wipe_secondary_auth_slot();
                    }
                    return Ok((true, wrote));
                }
                Ok((false, false))
            },
        )
    }

    /// Reads the active seal lock reason from storage, if any.
    pub fn get_seal_lock_reason(
        &self,
        password: Option<&str>,
    ) -> Result<Option<crate::models::seal::SealLockReason>, Error> {
        match &self.state {
            AppState::Unlocked {
                storage,
                session_cache,
                identity,
                base_access_mode,
                ..
            } => {
                let auth = match Self::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    *base_access_mode,
                    storage,
                ) {
                    Ok(a) => a,
                    Err(_) => crate::storage::AuthMethod::RecoveryIdentity(identity),
                };
                let r = storage.load_seal(&auth)?;
                Ok(r.and_then(|rec| rec.lock_reason))
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Explicitly archives an `Active` or `Expired` voucher under `BudgetMode::Recovery`.
    /// Fails closed on missing instances or protected statuses (`Quarantined`, `Endorsed`,
    /// `PendingReconciliation`, `Incomplete`), and is a no-op if already `Archived`.
    pub fn archive_voucher(
        &mut self,
        local_instance_id: &str,
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        let local_id = local_instance_id.to_string();
        super::orchestrator::TransactionOrchestrator::execute_with_policy_and_budget(
            self,
            password,
            super::orchestrator::ReloadPolicy::IfGenerationMismatch,
            crate::storage::wallet_transaction::BudgetMode::Recovery,
            |temp_wallet, _, _, _| {
                let Some(inst) = temp_wallet.voucher_store.vouchers.get(&local_id) else {
                    return TransactionOutcome::Rollback(Error::VoucherNotFound(local_id));
                };
                match &inst.status {
                    crate::wallet::instance::VoucherStatus::Archived => {
                        TransactionOutcome::Abort(())
                    }
                    crate::wallet::instance::VoucherStatus::Active
                    | crate::wallet::instance::VoucherStatus::Expired => {
                        temp_wallet.update_voucher_status(
                            &local_id,
                            crate::wallet::instance::VoucherStatus::Archived,
                        );
                        TransactionOutcome::Commit(())
                    }
                    other => TransactionOutcome::Rollback(Error::VoucherNotActive(other.clone())),
                }
            },
        )
    }

    /// Confirms an unspent restored/rollback-recovered voucher manually (escape hatch for
    /// offline `N=0` vouchers or unreachable L2 committees) and unlocks it (`Active`, or
    /// `Expired` if its validity period already elapsed). Requires full unlock credentials.
    pub fn confirm_restored_voucher_unspent(
        &mut self,
        local_instance_id: &str,
        password: Option<&str>,
    ) -> Result<crate::wallet::instance::VoucherStatus, Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        let local_id = local_instance_id.to_string();
        self.with_transactional_mut(password, |temp_wallet, identity, _, _| {
            let Some(inst) = temp_wallet.voucher_store.vouchers.get(&local_id).cloned() else {
                return TransactionOutcome::Rollback(Error::VoucherNotFound(local_id));
            };
            let crate::wallet::instance::VoucherStatus::PendingReconciliation {
                restore_status,
                ..
            } = inst.status
            else {
                return TransactionOutcome::Rollback(Error::VoucherNotActive(inst.status));
            };
            match temp_wallet.find_verified_own_spend_fingerprint(&inst.voucher, identity) {
                Ok(Some(_)) => {
                    super::transactions::reconcile_self_healing_instance(
                        temp_wallet,
                        identity,
                        &local_id,
                        "Verified own prior spend evidence detected on restored voucher.",
                    );
                    return TransactionOutcome::CommitAndReturnError(
                        Error::DoubleSpendAttemptBlocked {
                            local_instance_id: local_id,
                        },
                    );
                }
                Ok(None) => {}
                Err(e) => return TransactionOutcome::Rollback(e),
            }
            if temp_wallet
                .quarantine_on_upstream_conflict(
                    &local_id,
                    "Upstream double-spend conflict detected during restore unlock",
                    identity,
                )
                .is_some()
            {
                return TransactionOutcome::CommitAndReturnError(Error::VoucherInQuarantine);
            }
            let next_status = restore_status.resolve_for_voucher(&inst.voucher);
            temp_wallet.update_voucher_status(&local_id, next_status.clone());
            TransactionOutcome::Commit(next_status)
        })
    }

    /// Explicitly triggers a transaction rollback for testing failure paths and state merge.
    #[cfg(any(test, feature = "test-utils"))]
    #[doc(hidden)]
    pub fn rollback_transaction_for_test(&mut self, password: Option<&str>) -> Result<(), Error> {
        self.with_transactional_mut(password, |_temp_wallet, _, _, _| {
            TransactionOutcome::Rollback(Error::App(crate::error::AppError::ReloadFailed {
                reason: "Simulated test rollback".to_string(),
            }))
        })
    }

    /// Reconciles local wallet state with explicit diagnostics / spent voucher list and remote nonce.
    /// Any remaining active vouchers are locked in `PendingReconciliation` until verified unspent.
    pub fn reconcile_rollback_with_diagnostics(
        &mut self,
        spent_voucher_ids: &[String],
        remote_nonce: Option<u64>,
        password: Option<&str>,
    ) -> Result<crate::models::seal::RollbackReconciliationReport, Error> {
        self.require_access_mode(AccessMode::Full, password)?;
        let spent_ids = spent_voucher_ids.to_vec();
        TransactionOrchestrator::execute_reconciliation(
            self,
            password,
            move |temp_wallet, identity, storage, auth| {
                let mut archived = Vec::new();
                let mut retained = Vec::new();
                let mut quarantined = Vec::new();

                for (id, instance) in &mut temp_wallet.voucher_store.vouchers {
                    if matches!(
                        instance.status,
                        crate::wallet::instance::VoucherStatus::Quarantined { .. }
                    ) {
                        quarantined.push(id.clone());
                    } else if matches!(
                        instance.status,
                        crate::wallet::instance::VoucherStatus::Endorsed { .. }
                    ) {
                        // Preserve guarantor endorsement audit records across rollback reconciliation.
                    } else if spent_ids.contains(id)
                        || spent_ids.contains(&instance.voucher.voucher_id)
                    {
                        instance.status = crate::wallet::instance::VoucherStatus::Archived;
                        archived.push(id.clone());
                    } else if let Some(restore_status) =
                        crate::wallet::instance::PendingRestoreStatus::from_restorable_status(
                            &instance.status,
                        )
                    {
                        instance.status =
                            crate::wallet::instance::VoucherStatus::PendingReconciliation {
                                has_l2_anchor: instance.voucher.layer2_anchor.is_some(),
                                restore_status,
                            };
                        retained.push(id.clone());
                    }
                }
                temp_wallet.clear_pending_l2_recovery_state();

                // Load existing seal and initiate a fresh recovery epoch (`epoch + 1`) so
                // reconciled rollback states are unmistakably separated from normal epochs.
                let record_opt = storage.load_seal(auth)?;
                let next_nonce = remote_nonce.unwrap_or(0);
                let recent_seals = record_opt
                    .as_ref()
                    .map(|r| r.recent_seals.clone())
                    .unwrap_or_default();
                let pinned_backup_hashes = record_opt
                    .as_ref()
                    .map(|r| r.pinned_backup_hashes.clone())
                    .unwrap_or_default();
                let updated_seal =
                    crate::storage::seal_service::SealService::persist_recovered_epoch_seal(
                        storage,
                        identity,
                        auth,
                        temp_wallet,
                        crate::storage::seal_service::EpochRecoveryParams {
                            previous_seal: record_opt.as_ref().map(|r| &r.seal),
                            initial_tx_nonce: next_nonce,
                            recent_seals,
                            pinned_backup_hashes,
                            write_integrity: false,
                            min_next_epoch: None,
                            reset_chain_root: false,
                        },
                    )?;
                let report = crate::models::seal::RollbackReconciliationReport {
                    quarantined_voucher_ids: quarantined,
                    archived_voucher_ids: archived.clone(),
                    retained_voucher_ids: retained,
                    new_tx_nonce: next_nonce,
                    consolidated_state_hash: updated_seal.payload.state_hash.clone(),
                    message: format!(
                        "Backup successfully reconciled with network: {} spent voucher(s) archived, remaining balance secured.",
                        archived.len()
                    ),
                };

                Ok(report)
            },
        )
    }

    // --- Internal helper methods (Seal) ---

    fn get_read_auth(
        &self,
        session_cache: &Option<super::SessionCache>,
    ) -> Result<AuthMethod<'_>, Error> {
        match session_cache {
            Some(cache) => {
                if cache.is_expired() {
                    Err(Error::SessionExpired(
                        "Session timed out. Please provide password.".to_string(),
                    ))
                } else if cache.is_secondary() {
                    Ok(AuthMethod::SecondarySessionKey(cache.session_key))
                } else {
                    Ok(AuthMethod::SessionKey(cache.session_key))
                }
            }
            None => Err(Error::SessionNotActive(
                "Password required. Please use 'unlock_session'.".to_string(),
            )),
        }
    }

    pub(super) fn verify_seal_on_login_with_auth(
        storage: &FileStorage,
        auth: &AuthMethod<'_>,
        local_instance_id: &str,
        wallet: &crate::wallet::Wallet,
    ) -> Result<crate::models::seal::WalletSeal, Error> {
        let record = storage
            .load_seal(auth)?
            .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;

        // Check fork / handover / concurrent clone lock
        if record.is_locked() {
            if let Some(reason) = &record.lock_reason {
                return Err(reason.to_error());
            }
            return Err(Error::WalletLockedDueToFork);
        }

        // Check seal integrity and instance ID
        let validation = record.seal.verify_integrity(
            &wallet.profile.user_id,
            &wallet.profile.user_id,
            local_instance_id,
        )?;

        match validation {
            crate::models::seal::SealValidationResult::Valid => {}
            crate::models::seal::SealValidationResult::DeviceMismatch { expected, actual } => {
                let err_msg = format!(
                    "Device Mismatch: This wallet is bound to device '{}', but you are on '{}'. \
                    To prevent double-spending and permanent reputation loss, a wallet profile \
                    must only be active on ONE device at a time.\n\n\
                    - OPTION A (Move): Perform a 'Device Handover' to permanently move the wallet here. \
                    IMPORTANT: Once handed over, you MUST NOT use this profile on the old device anymore. Please delete the wallet folder on the old device to prevent accidental usage.\n\
                    - OPTION B (Concurrent): Create a NEW independent profile (separate seed phrase or distinct BIP-39 passphrase) on this device, then transfer vouchers between them.",
                    expected, actual
                );
                return Err(Error::App(crate::error::AppError::DeviceMismatch {
                    message: err_msg,
                }));
            }
            other => {
                return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                    details: format!("{:?}", other),
                }));
            }
        }

        crate::storage::seal_service::SealService::verify_raw_disk_state_matches_seal(
            storage,
            auth,
            &record.seal,
        )?;
        if !wallet.needs_lifecycle_persist {
            crate::storage::seal_service::SealService::verify_state_matches_seal(
                storage, auth, wallet,
            )?;
        }
        Ok(record.seal)
    }

    /// Test-only helper persisting direct in-memory `wallet` mutations alongside seal,
    /// integrity record, and generation advance without triggering the strict `prepare()` seal gate.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn flush_wallet_and_seal_for_test(&mut self, password: Option<&str>) -> Result<(), Error> {
        let old_state = std::mem::replace(&mut self.state, AppState::Locked);
        let AppState::Unlocked {
            mut storage,
            mut wallet,
            identity,
            session_cache,
            base_access_mode,
        } = old_state
        else {
            self.state = old_state;
            return Err(Error::WalletLocked);
        };
        let res = (|| -> Result<(), Error> {
            let _guard = WalletLockGuard::new(&storage)?;
            let auth = Self::resolve_auth_method_for_state(
                password,
                &session_cache,
                base_access_mode,
                &storage,
            )?;
            storage.commit_wallet_atomic(&mut wallet, &identity, &auth)?;
            let updated_seal =
                crate::storage::seal_service::SealService::persist_seal_for_wallet_state(
                    &mut storage,
                    &identity,
                    &auth,
                    &wallet,
                )?;
            storage.persist_non_sealed_tiers(&auth, &wallet)?;
            wallet.adopt_committed_seal(&updated_seal);
            Ok(())
        })();
        self.state = AppState::unlocked(storage, wallet, identity, session_cache, base_access_mode);
        res
    }

    pub fn update_seal_after_state_change(&mut self, password: Option<&str>) -> Result<(), Error> {
        self.require_access_mode(AccessMode::DailyPay, password)?;
        self.with_transactional_mut(password, |_, _, _, _| TransactionOutcome::Commit(()))
    }

    // --- Standard Container Handler (from standard_container_handler) ---

    /// Exports a `VoucherStandardDefinition` (TOML content) as a serialized `SecureContainer` (`.standard` file).
    pub fn export_voucher_standard(
        &self,
        standard_toml: &str,
        config: ContainerConfig,
        password: Option<&str>,
    ) -> Result<Vec<u8>, Error> {
        // 1. Require at least DailyPay access mode before signing/sealing containers.
        self.require_access_mode(AccessMode::DailyPay, password)?;

        // 2. Verify that the TOML content is a valid, signed standard definition.
        let _ = VoucherStandardDefinition::from_toml(standard_toml)?;

        // 3. Ensure wallet is unlocked to get sender identity.
        let identity = self.get_identity()?;

        // 4. Create the secure container with VoucherStandardDefinition payload type.
        let container = SecureContainer::seal(
            identity,
            &config,
            standard_toml.as_bytes(),
            PayloadType::VoucherStandardDefinition,
        )?;

        // 5. Serialize container to JSON bytes.
        serde_json::to_vec(&container).map_err(Error::from)
    }

    /// Inspects a `.standard` container file (`SecureContainer` JSON bytes) without saving it.
    pub fn inspect_voucher_standard_container(
        &self,
        container_bytes: &[u8],
        password: Option<&str>,
    ) -> Result<VoucherStandardDefinition, Error> {
        let toml_str = match SecureContainer::from_json_bytes(container_bytes) {
            Ok(container) => {
                if container.c != PayloadType::VoucherStandardDefinition {
                    return Err(Error::App(
                        crate::error::AppError::InvalidPayloadTypeVoucherStandardDefinition,
                    ));
                }

                container.verify_integrity()?;

                let identity = match &self.state {
                    AppState::Unlocked { identity, .. } => Some(identity),
                    AppState::Locked => None,
                };

                let payload_bytes = container.open(identity, password)?;

                String::from_utf8(payload_bytes).map_err(|e| {
                    Error::App(crate::error::AppError::InvalidUtf8InContainerPayload {
                        reason: e.to_string(),
                    })
                })?
            }
            Err(e @ Error::UnsupportedFutureFormat { .. })
            | Err(e @ Error::InvalidPayload(_))
            | Err(e @ Error::Validation(_)) => {
                return Err(e);
            }
            Err(_) => String::from_utf8(container_bytes.to_vec()).map_err(|e| {
                Error::App(crate::error::AppError::InvalidUtf8InStandardFile {
                    reason: e.to_string(),
                })
            })?,
        };

        let (verified_standard, _) = VoucherStandardDefinition::from_toml(&toml_str)?;
        Ok(verified_standard)
    }

    /// Imports a `.standard` container file or a raw `standard.toml` file into `voucher_standards/`.
    pub fn import_voucher_standard(
        &self,
        container_bytes: &[u8],
        password: Option<&str>,
        wallet_password: Option<&str>,
        target_dir: &Path,
    ) -> Result<String, Error> {
        if self.is_wallet_unlocked() {
            // `password` decrypts the standard container; `wallet_password` authorizes Full access.
            self.require_access_mode(AccessMode::Full, wallet_password)?;
        }
        // SECURITY (AUDIT-00-WILDCARD-39): Validate target_dir does not contain relative path traversal
        if target_dir
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(Error::Validation(
                crate::error::ValidationError::InvalidTransaction(
                    "target_dir contains relative path traversal (..)".to_string(),
                ),
            ));
        }
        let toml_str = match SecureContainer::from_json_bytes(container_bytes) {
            Ok(container) => {
                if container.c != PayloadType::VoucherStandardDefinition {
                    return Err(Error::App(
                        crate::error::AppError::InvalidPayloadTypeVoucherStandardDefinition,
                    ));
                }

                container.verify_integrity()?;

                let identity = match &self.state {
                    AppState::Unlocked { identity, .. } => Some(identity),
                    AppState::Locked => None,
                };

                let payload_bytes = container.open(identity, password)?;

                String::from_utf8(payload_bytes).map_err(|e| {
                    Error::App(crate::error::AppError::InvalidUtf8InContainerPayload {
                        reason: e.to_string(),
                    })
                })?
            }
            Err(e @ Error::UnsupportedFutureFormat { .. })
            | Err(e @ Error::InvalidPayload(_))
            | Err(e @ Error::Validation(_)) => {
                return Err(e);
            }
            Err(_) => String::from_utf8(container_bytes.to_vec()).map_err(|e| {
                Error::App(crate::error::AppError::InvalidUtf8InStandardFile {
                    reason: e.to_string(),
                })
            })?,
        };

        let (verified_standard, incoming_logic_hash) =
            VoucherStandardDefinition::from_toml(&toml_str)?;
        let standard_uuid = verified_standard.immutable.identity.uuid.clone();

        if !is_single_normal_path_component(&standard_uuid) {
            return Err(Error::App(crate::error::AppError::InvalidStandardUuid {
                uuid: standard_uuid,
            }));
        }

        let existing_file_path = find_installed_standard_by_uuid(target_dir, &standard_uuid)?;

        let target_file_path = if let Some(file_path) = existing_file_path {
            let existing_content = fs::read_to_string(&file_path).map_err(|e| {
                crate::storage::StorageError::Io(format!(
                    "Installed standard.toml for uuid '{}' exists but cannot be read: {}",
                    standard_uuid, e
                ))
            })?;
            let (installed_standard, installed_logic_hash) =
                VoucherStandardDefinition::from_toml(&existing_content)?;
            if installed_logic_hash != incoming_logic_hash {
                return Err(Error::App(
                    crate::error::AppError::StandardImmutableConflict {
                        uuid: standard_uuid,
                    },
                ));
            }
            if verified_standard.mutable.revision == installed_standard.mutable.revision {
                let is_identical = installed_standard.mutable == verified_standard.mutable
                    && installed_standard.signature == verified_standard.signature;
                if is_identical {
                    return Err(Error::App(
                        crate::error::AppError::StandardAlreadyInstalled {
                            uuid: standard_uuid,
                            revision: installed_standard.mutable.revision,
                        },
                    ));
                }
                return Err(Error::App(
                    crate::error::AppError::StandardRevisionDowngrade {
                        uuid: standard_uuid,
                        installed_revision: installed_standard.mutable.revision,
                        incoming_revision: verified_standard.mutable.revision,
                    },
                ));
            }
            if verified_standard.mutable.revision < installed_standard.mutable.revision {
                return Err(Error::App(
                    crate::error::AppError::StandardRevisionDowngrade {
                        uuid: standard_uuid,
                        installed_revision: installed_standard.mutable.revision,
                        incoming_revision: verified_standard.mutable.revision,
                    },
                ));
            }
            file_path
        } else {
            let standard_folder = target_dir.join(&standard_uuid);
            crate::storage::file_storage::create_dir_all_restricted(&standard_folder)?;
            standard_folder.join("standard.toml")
        };

        write_standard_file_atomic(&target_file_path, toml_str.as_bytes())?;

        Ok(standard_uuid)
    }

    /// Deletes a voucher standard directory if no vouchers referencing it exist in the wallet.
    pub fn delete_voucher_standard(
        &self,
        standard_id: &str,
        wallet_password: Option<&str>,
        target_dir: &Path,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::Full, wallet_password)?;
        // SECURITY (AUDIT-00-WILDCARD-39): Validate target_dir does not contain relative path traversal
        if target_dir
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(Error::Validation(
                crate::error::ValidationError::InvalidTransaction(
                    "target_dir contains relative path traversal (..)".to_string(),
                ),
            ));
        }

        // 1. Path-traversal validation
        if !is_single_normal_path_component(standard_id) {
            return Err(Error::App(
                crate::error::AppError::InvalidStandardIdForDeletion,
            ));
        }

        let standard_folder = target_dir.join(standard_id);
        match fs::symlink_metadata(&standard_folder) {
            Ok(meta) => {
                if !meta.is_dir() {
                    return Err(Error::Storage(
                        crate::storage::StorageError::IntegrityViolation(format!(
                            "Standard folder '{}' is a symlink or non-directory",
                            standard_folder.display()
                        )),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(Error::from(e)),
        }

        // 2. Enforce wallet unlock to verify active vouchers
        let wallet = self.get_wallet()?;
        let identity = self.get_identity()?;

        // 3. Determine standard UUIDs to check
        let mut uuid_to_check = vec![standard_id.to_string()];
        let toml_file = standard_folder.join("standard.toml");
        match fs::symlink_metadata(&toml_file) {
            Ok(meta) => {
                if !meta.file_type().is_file() {
                    return Err(Error::Storage(
                        crate::storage::StorageError::IntegrityViolation(format!(
                            "Standard file '{}' is a symlink or non-regular file",
                            toml_file.display()
                        )),
                    ));
                }
                if let Ok(toml_str) = fs::read_to_string(&toml_file)
                    && let Ok((def, _)) = VoucherStandardDefinition::from_toml(&toml_str)
                {
                    let parsed_uuid = def.immutable.identity.uuid;
                    if parsed_uuid != standard_id {
                        uuid_to_check.push(parsed_uuid);
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(Error::from(e)),
        }

        // 4. Query wallet vouchers matching resolved UUIDs
        let matching_vouchers = wallet.list_vouchers(identity, Some(&uuid_to_check), None, None);

        if !matching_vouchers.is_empty() {
            return Err(Error::App(crate::error::AppError::StandardInUse {
                count: matching_vouchers.len(),
            }));
        }

        // 5. Delete directory
        fs::remove_dir_all(&standard_folder).map_err(Error::from)?;

        Ok(())
    }

    // --- Tiered Encrypted Blob Storage ---

    /// Saves a single encrypted blob in the given [`StorageTier`].
    pub fn save_blob(
        &mut self,
        tier: StorageTier,
        name: &str,
        data: &[u8],
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.save_blobs(tier, &[(name, data)], password)
    }

    /// Saves multiple encrypted blobs in the given [`StorageTier`].
    ///
    /// For [`StorageTier::Sealed`], routes through [`Self::commit_sealed_changes`] (`CommitCompanionOnly`)
    /// with an undo-journaled transaction and `WalletSeal` update without re-encrypting L1 files.
    /// For [`StorageTier::DeviceState`] and [`StorageTier::Cache`], validates all entries before writing
    /// under `WalletLockGuard` without touching `WalletSeal` or `.wallet.generation`.
    pub fn save_blobs(
        &mut self,
        tier: StorageTier,
        items: &[(&str, &[u8])],
        password: Option<&str>,
    ) -> Result<(), Error> {
        // DESIGN INTENT (not a vulnerability): ReceiveOnly sessions must persist companion state for incoming
        // payments, inbox sync, WoT, and L2 probe caches; blob deletions strictly require AccessMode::DailyPay.
        self.require_access_mode(AccessMode::ReceiveOnly, password)?;
        if tier == StorageTier::Sealed {
            return self.commit_sealed_changes(items, &[], password);
        }
        if items.is_empty() {
            if password.is_none() {
                self.refresh_session_activity()?;
            }
            return Ok(());
        }
        for (name, data) in items {
            FileStorage::validate_data_block_name(name)?;
            if data
                .len()
                .checked_add(crate::storage::file_storage::AEAD_OVERHEAD_BYTES)
                .is_none_or(|n| n > crate::storage::file_storage::MAX_STORAGE_FILE_BYTES)
            {
                return Err(Error::Storage(crate::StorageError::InvalidFormat(format!(
                    "Encrypted blob '{}' exceeds {} byte limit",
                    name,
                    crate::storage::file_storage::MAX_STORAGE_FILE_BYTES
                ))));
            }
        }
        let mut session_auth_override: Option<AuthMethod<'static>> = None;
        if password.is_none() {
            session_auth_override = Some(self.get_session_auth_method()?);
        }
        match &mut self.state {
            AppState::Unlocked {
                storage,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth_method = match session_auth_override {
                    Some(a) => a,
                    None => Self::resolve_auth_method_for_state(
                        password,
                        session_cache,
                        *base_access_mode,
                        storage,
                    )?,
                };
                let _lock_guard = WalletLockGuard::new(storage)?;
                for (name, data) in items {
                    storage.save_blob(tier, &auth_method, name, data)?;
                }
                Ok(())
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Loads and decrypts a named blob from the specified [`StorageTier`].
    pub fn load_blob(
        &mut self,
        tier: StorageTier,
        name: &str,
        password: Option<&str>,
    ) -> Result<Vec<u8>, Error> {
        let mut session_auth_override: Option<AuthMethod<'static>> = None;
        if password.is_none() {
            session_auth_override = Some(self.get_session_auth_method()?);
        }
        match &self.state {
            AppState::Unlocked {
                storage,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth_method = match session_auth_override {
                    Some(a) => a,
                    None => Self::resolve_auth_method_for_state(
                        password,
                        session_cache,
                        *base_access_mode,
                        storage,
                    )?,
                };
                storage
                    .load_blob(tier, &auth_method, name)
                    .map_err(Error::from)
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Deletes a single named blob from the specified [`StorageTier`].
    /// Strictly requires `AccessMode::DailyPay`.
    pub fn delete_blob(
        &mut self,
        tier: StorageTier,
        name: &str,
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.delete_blobs(tier, &[name], password)
    }

    /// Deletes multiple named blobs from the specified [`StorageTier`].
    /// Strictly requires `AccessMode::DailyPay`.
    pub fn delete_blobs(
        &mut self,
        tier: StorageTier,
        names: &[&str],
        password: Option<&str>,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::DailyPay, password)?;
        if tier == StorageTier::Sealed {
            return self.commit_sealed_changes(&[], names, password);
        }
        if names.is_empty() {
            if password.is_none() {
                self.refresh_session_activity()?;
            }
            return Ok(());
        }
        for name in names {
            FileStorage::validate_data_block_name(name)?;
        }
        match &mut self.state {
            AppState::Unlocked { storage, .. } => {
                let _lock_guard = WalletLockGuard::new(storage)?;
                for name in names {
                    storage.delete_blob(tier, name)?;
                }
            }
            AppState::Locked => return Err(Error::WalletLocked),
        }
        if password.is_none() {
            self.refresh_session_activity()?;
        }
        Ok(())
    }

    /// Atomically applies sealed blob writes and deletes in one undo-journaled `CommitCompanionOnly`
    /// transaction without re-encrypting the 7 unchanged L1 wallet files.
    ///
    /// Requires `AccessMode::ReceiveOnly` when `deletes` is empty, and `AccessMode::DailyPay` when
    /// any deletion is requested.
    pub fn commit_sealed_changes(
        &mut self,
        writes: &[(&str, &[u8])],
        deletes: &[&str],
        password: Option<&str>,
    ) -> Result<(), Error> {
        // DESIGN INTENT (not a vulnerability): ReceiveOnly sessions must persist companion state for incoming
        // payments, inbox sync, WoT, and L2 probe caches; blob deletions strictly require AccessMode::DailyPay.
        let required = if deletes.is_empty() {
            AccessMode::ReceiveOnly
        } else {
            AccessMode::DailyPay
        };
        self.require_access_mode(required, password)?;
        if writes.is_empty() && deletes.is_empty() {
            if password.is_none() {
                self.refresh_session_activity()?;
            }
            return Ok(());
        }
        let owned_writes: Vec<(String, Vec<u8>)> = writes
            .iter()
            .map(|(name, data)| ((*name).to_string(), data.to_vec()))
            .collect();
        let owned_deletes: Vec<String> = deletes.iter().map(|name| (*name).to_string()).collect();
        self.with_transactional_mut(password, |_, _, _, _| {
            TransactionOutcome::CommitCompanionOnly {
                value: (),
                writes: owned_writes,
                deletes: owned_deletes,
            }
        })?;
        if password.is_none() {
            self.refresh_session_activity()?;
        }
        Ok(())
    }

    /// Lists all blobs currently stored in the specified [`StorageTier`].
    pub fn list_blobs(&self, tier: StorageTier) -> Result<Vec<StorageBlobEntry>, Error> {
        match &self.state {
            AppState::Unlocked { storage, .. } => storage.list_blobs(tier).map_err(Error::from),
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Removes all discardable cache files (`cache/*.enc`). Strictly requires `AccessMode::DailyPay`.
    pub fn clear_cache(&mut self, password: Option<&str>) -> Result<usize, Error> {
        self.require_access_mode(AccessMode::DailyPay, password)?;
        let removed = match &mut self.state {
            AppState::Unlocked {
                storage, wallet, ..
            } => {
                let _lock_guard = WalletLockGuard::new(storage)?;
                let n = storage.clear_cache_dir()?;
                wallet.gossip_cache = crate::models::conflict::OfflineGossipCache::default();
                n
            }
            AppState::Locked => return Err(Error::WalletLocked),
        };
        if password.is_none() {
            self.refresh_session_activity()?;
        }
        Ok(removed)
    }

    /// Computes aggregate disk footprint across `Sealed`, `DeviceState`, and `Cache` tiers.
    pub fn get_storage_usage_summary(&self) -> Result<StorageUsageSummary, Error> {
        match &self.state {
            AppState::Unlocked { storage, .. } => {
                storage.compute_storage_usage_summary().map_err(Error::from)
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    // --- Web-of-Trust Container Helpers ---

    /// Seals and signs a .wot trust container payload.
    /// Trust containers MUST be encrypted (TargetDid, TargetDids, or Password);
    /// Cleartext configuration is rejected (CWE-311/CWE-347 prevention).
    pub fn seal_trust_container(
        &self,
        payload: &[u8],
        config: ContainerConfig,
        password: Option<&str>,
    ) -> Result<Vec<u8>, Error> {
        self.require_access_mode(AccessMode::DailyPay, password)?;

        if matches!(config, ContainerConfig::Cleartext) {
            return Err(Error::PlaintextNotAllowedForFinancialPayload);
        }

        let identity = self.get_identity()?;
        let container =
            SecureContainer::seal(identity, &config, payload, PayloadType::TrustAssertion)?;

        serde_json::to_vec(&container).map_err(Error::from)
    }

    /// Opens, decrypts, and cryptographically authenticates a .wot trust container.
    ///
    /// CWE-347 Prevention: SecureContainer::open only decrypts the AEAD ciphertext;
    /// this function additionally verifies container integrity and validates
    /// the container's Ed25519 envelope signature against the extracted sender ID.
    pub fn open_trust_container<F>(
        &self,
        container_bytes: &[u8],
        password: Option<&str>,
        extract_sender_id: F,
    ) -> Result<Vec<u8>, Error>
    where
        F: FnOnce(&[u8]) -> Result<String, Error>,
    {
        if container_bytes.len() > crate::services::bundle_processor::MAX_CONTAINER_BYTES {
            return Err(Error::Validation(
                crate::error::ValidationError::InvalidTransaction(format!(
                    "Container exceeds maximum size ({} > {} bytes)",
                    container_bytes.len(),
                    crate::services::bundle_processor::MAX_CONTAINER_BYTES
                )),
            ));
        }

        let identity = self.get_identity()?;
        let container = SecureContainer::from_json_bytes(container_bytes)?;

        if container.c != PayloadType::TrustAssertion {
            return Err(Error::InvalidPayloadType);
        }

        if container.et == crate::models::secure_container::EncryptionType::None {
            return Err(Error::PlaintextNotAllowedForFinancialPayload);
        }

        container.verify_integrity()?;

        let plaintext = container.open(Some(identity), password)?;
        if plaintext.len() > crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES {
            return Err(Error::Validation(
                crate::error::ValidationError::InvalidTransaction(format!(
                    "Decrypted trust container exceeds maximum allowed size ({} > {} bytes)",
                    plaintext.len(),
                    crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
                )),
            ));
        }

        let sender_id = extract_sender_id(&plaintext)?;

        if container.signature.is_empty() {
            return Err(Error::Validation(
                crate::error::ValidationError::InvalidContainerSignature,
            ));
        }

        container.verify_container_signature(&sender_id)?;

        Ok(plaintext)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MnemonicLanguage;

    fn setup_test_app() -> (AppService, tempfile::TempDir) {
        let temp_dir = tempfile::tempdir().unwrap();

        let mut app = AppService::new(temp_dir.path()).unwrap();
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        app.create_profile(
            "Test Profile",
            mnemonic,
            None,
            "password123",
            MnemonicLanguage::English,
            "device-id".to_string(),
            true,
            crate::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
        app.unlock_session("password123", 3600).unwrap();

        (app, temp_dir)
    }

    fn signed_sample_toml() -> String {
        let base: VoucherStandardDefinition = toml::from_str(SAMPLE_TOML).unwrap();
        let (signed, _) = crate::test_utils::create_custom_standard(&base, |_| {});
        toml::to_string(&signed).unwrap()
    }

    const SAMPLE_TOML: &str = r#"
schema_version = 1

[immutable.identity]
uuid = "test-standard-uuid-12345"
name = "Test Currency Standard"
issuer_id = "did:key:z6Mki8QqVMb66hjtTwcceVXbZuSHTk61jqiprRvEhuotZmSA"

[immutable.blueprint]
unit = "TestUnit"
abbreviation = "TCS"
collateral_type = "personal_guarantee"

[immutable.features]
allow_partial_transfers = true
balances_are_summable = true
amount_decimal_places = 2
privacy_mode = "public"
allowed_t_types = ["init", "transfer"]

[immutable.issuance]
validity_duration_range = ["P1M", "P1Y"]
issuance_minimum_validity_duration = "P1M"
additional_signatures_range = [0, 1]
allowed_signature_roles = ["issuer"]

[mutable]
revision = 1

[mutable.metadata]
issuer_name = "Test Issuer"

[mutable.i18n.en]
description = "Test Currency Standard description"

[signature]
signature = "placeholder"
"#;

    #[test]
    fn test_export_inspect_import_standard_cleartext() {
        let signed_toml = signed_sample_toml();
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let container_bytes = app
            .export_voucher_standard(&signed_toml, ContainerConfig::Cleartext, None)
            .expect("Export cleartext standard failed");
        assert!(!container_bytes.is_empty());

        let def = app
            .inspect_voucher_standard_container(&container_bytes, None)
            .expect("Inspect standard failed");
        assert_eq!(def.immutable.identity.uuid, "test-standard-uuid-12345");
        assert_eq!(def.immutable.identity.name, "Test Currency Standard");

        let uuid = app
            .import_voucher_standard(&container_bytes, None, None, &target_standards_dir)
            .expect("Import standard failed");
        assert_eq!(uuid, "test-standard-uuid-12345");

        let saved_file = target_standards_dir
            .join("test-standard-uuid-12345")
            .join("standard.toml");
        assert!(saved_file.exists());
        let content = fs::read_to_string(&saved_file).unwrap();
        assert!(content.contains("test-standard-uuid-12345"));
    }

    #[test]
    fn test_export_inspect_import_standard_password() {
        let signed_toml = signed_sample_toml();
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let password = "SecretStandardPassword123";
        let container_bytes = app
            .export_voucher_standard(
                &signed_toml,
                ContainerConfig::Password(password.to_string()),
                None,
            )
            .expect("Export password standard failed");

        let wrong_inspect =
            app.inspect_voucher_standard_container(&container_bytes, Some("WrongPassword"));
        assert!(matches!(
            wrong_inspect,
            Err(Error::SymmetricEncryption(
                crate::services::crypto::SymmetricEncryptionError::DecryptionFailed
            ))
        ));

        let def = app
            .inspect_voucher_standard_container(&container_bytes, Some(password))
            .expect("Inspect with correct password failed");
        assert_eq!(def.immutable.identity.uuid, "test-standard-uuid-12345");

        let uuid = app
            .import_voucher_standard(
                &container_bytes,
                Some(password),
                None,
                &target_standards_dir,
            )
            .expect("Import with correct password failed");
        assert_eq!(uuid, "test-standard-uuid-12345");

        let saved_file = target_standards_dir
            .join("test-standard-uuid-12345")
            .join("standard.toml");
        assert!(saved_file.exists());
    }

    #[test]
    fn test_inspect_invalid_payload_type() {
        let signed_toml = signed_sample_toml();
        let (app, _temp_dir) = setup_test_app();
        let identity = app.get_identity().unwrap();

        let container = SecureContainer::seal(
            identity,
            &ContainerConfig::Cleartext,
            signed_toml.as_bytes(),
            PayloadType::VoucherForSigning,
        )
        .unwrap();
        let bytes = serde_json::to_vec(&container).unwrap();

        let inspect_err = app.inspect_voucher_standard_container(&bytes, None);
        assert!(matches!(
            inspect_err,
            Err(Error::App(
                crate::error::AppError::InvalidPayloadTypeVoucherStandardDefinition
            ))
        ));
    }

    #[test]
    fn test_inspect_import_raw_toml() {
        let signed_toml = signed_sample_toml();
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let raw_toml_bytes = signed_toml.as_bytes();

        let def = app
            .inspect_voucher_standard_container(raw_toml_bytes, None)
            .expect("Inspect raw TOML failed");
        assert_eq!(def.immutable.identity.uuid, "test-standard-uuid-12345");

        let uuid = app
            .import_voucher_standard(raw_toml_bytes, None, None, &target_standards_dir)
            .expect("Import raw TOML failed");
        assert_eq!(uuid, "test-standard-uuid-12345");

        let saved_file = target_standards_dir
            .join("test-standard-uuid-12345")
            .join("standard.toml");
        assert!(saved_file.exists());
    }

    #[test]
    fn test_delete_standard_success_when_no_vouchers() {
        let signed_toml = signed_sample_toml();
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let uuid = app
            .import_voucher_standard(signed_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("Import standard failed");
        let standard_folder = target_standards_dir.join(&uuid);
        assert!(standard_folder.exists());

        app.delete_voucher_standard(&uuid, None, &target_standards_dir)
            .expect("Delete unused standard must succeed");
        assert!(!standard_folder.exists());
    }

    #[test]
    fn test_delete_standard_fails_when_vouchers_exist() {
        let signed_toml = signed_sample_toml();
        let (mut app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let uuid = app
            .import_voucher_standard(signed_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("Import standard failed");
        assert!(target_standards_dir.join(&uuid).exists());

        let (def, def_hash) = VoucherStandardDefinition::from_toml(&signed_toml).unwrap();
        let identity = app.get_identity().unwrap();
        let creator_profile = crate::models::profile::PublicProfile {
            id: Some(identity.user_id.clone()),
            ..Default::default()
        };
        let voucher_data =
            crate::test_utils::voucher_setup::create_minuto_voucher_data(creator_profile);
        let voucher = crate::test_utils::voucher_setup::create_voucher_for_manipulation(
            voucher_data,
            &def,
            &def_hash,
            &identity.signing_key,
        );

        {
            let (wallet, _) = app.get_unlocked_mut_for_test();
            wallet.add_voucher_instance(
                "test_inst_1".to_string(),
                voucher,
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        let delete_err = app.delete_voucher_standard(&uuid, None, &target_standards_dir);
        assert!(matches!(
            delete_err,
            Err(Error::App(crate::error::AppError::StandardInUse {
                count: 1
            }))
        ));

        assert!(target_standards_dir.join(&uuid).exists());
    }

    #[test]
    fn test_delete_standard_fails_when_folder_name_differs_from_uuid() {
        let signed_toml = signed_sample_toml();
        let (mut app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let custom_folder = target_standards_dir.join("minuto_v1");
        fs::create_dir_all(&custom_folder).unwrap();
        fs::write(custom_folder.join("standard.toml"), &signed_toml).unwrap();

        let (def, def_hash) = VoucherStandardDefinition::from_toml(&signed_toml).unwrap();
        let identity = app.get_identity().unwrap();
        let creator_profile = crate::models::profile::PublicProfile {
            id: Some(identity.user_id.clone()),
            ..Default::default()
        };
        let voucher_data =
            crate::test_utils::voucher_setup::create_minuto_voucher_data(creator_profile);
        let voucher = crate::test_utils::voucher_setup::create_voucher_for_manipulation(
            voucher_data,
            &def,
            &def_hash,
            &identity.signing_key,
        );

        {
            let (wallet, _) = app.get_unlocked_mut_for_test();
            wallet.add_voucher_instance(
                "test_inst_2".to_string(),
                voucher,
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        let delete_err = app.delete_voucher_standard("minuto_v1", None, &target_standards_dir);
        assert!(matches!(
            delete_err,
            Err(Error::App(crate::error::AppError::StandardInUse {
                count: 1
            }))
        ));

        assert!(custom_folder.exists());
    }

    #[test]
    fn test_delete_standard_fails_when_wallet_locked() {
        let signed_toml = signed_sample_toml();
        let (mut app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let uuid = app
            .import_voucher_standard(signed_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("Import standard failed");

        app.logout();

        let lock_err = app.delete_voucher_standard(&uuid, None, &target_standards_dir);
        assert!(matches!(lock_err, Err(Error::WalletLocked)));
    }

    #[test]
    fn test_delete_standard_rejects_path_traversal() {
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let traversal_err =
            app.delete_voucher_standard("../other_dir", None, &target_standards_dir);
        assert!(matches!(
            traversal_err,
            Err(Error::App(
                crate::error::AppError::InvalidStandardIdForDeletion
            ))
        ));
    }

    #[test]
    fn test_delete_non_existent_standard() {
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");

        let result = app.delete_voucher_standard("non_existent_id", None, &target_standards_dir);
        assert!(result.is_ok());
    }

    #[test]
    fn test_seal_open_trust_container_target_did() {
        let (alice, _alice_dir) = setup_test_app();
        let dir_bob = tempfile::tempdir().unwrap();
        let mut bob = AppService::new(dir_bob.path()).unwrap();
        let bob_mnemonic =
            "legal winner thank year wave sausage worth useful legal winner thank yellow";
        bob.create_profile(
            "Bob Profile",
            bob_mnemonic,
            None,
            "password123",
            MnemonicLanguage::English,
            "device-bob".to_string(),
            true,
            crate::ProfileCreationOrigin::Fresh,
        )
        .unwrap();

        let alice_id = alice.get_identity().unwrap().user_id.clone();
        let bob_id = bob.get_identity().unwrap().user_id.clone();

        let payload = br#"{"version":1,"claims":[{"sub":"did:key:z123","level":2}]}"#;

        let container_bytes = alice
            .seal_trust_container(
                payload,
                ContainerConfig::TargetDid(
                    bob_id.clone(),
                    crate::models::secure_container::PrivacyMode::TrialDecryption,
                ),
                None,
            )
            .expect("Alice seal trust container must succeed");

        let decrypted = bob
            .open_trust_container(&container_bytes, None, |_| Ok(alice_id.clone()))
            .expect("Bob open trust container must succeed");

        assert_eq!(decrypted, payload);
    }

    #[test]
    fn test_seal_open_trust_container_password() {
        let (alice, _alice_dir) = setup_test_app();
        let dir_bob = tempfile::tempdir().unwrap();
        let mut bob = AppService::new(dir_bob.path()).unwrap();
        let bob_mnemonic =
            "legal winner thank year wave sausage worth useful legal winner thank yellow";
        bob.create_profile(
            "Bob Profile",
            bob_mnemonic,
            None,
            "password123",
            MnemonicLanguage::English,
            "device-bob".to_string(),
            true,
            crate::ProfileCreationOrigin::Fresh,
        )
        .unwrap();

        let alice_id = alice.get_identity().unwrap().user_id.clone();
        let payload = br#"{"symmetric_wot_sync":true}"#;
        let password = "WotContainerPassword999";

        let container_bytes = alice
            .seal_trust_container(
                payload,
                ContainerConfig::Password(password.to_string()),
                None,
            )
            .expect("Alice seal trust container with password must succeed");

        // Wrong password fails with exact DecryptionFailed error
        let wrong_open = bob.open_trust_container(&container_bytes, Some("WrongPassword"), |_| {
            Ok(alice_id.clone())
        });
        assert!(matches!(
            wrong_open,
            Err(Error::SymmetricEncryption(
                crate::services::crypto::SymmetricEncryptionError::DecryptionFailed
            ))
        ));

        // Correct password succeeds
        let decrypted = bob
            .open_trust_container(&container_bytes, Some(password), |_| Ok(alice_id.clone()))
            .expect("Bob open trust container with correct password must succeed");

        assert_eq!(decrypted, payload);
    }

    #[test]
    fn test_seal_open_trust_container_spoofed_sender_rejected() {
        let (alice, _alice_dir) = setup_test_app();
        let dir_bob = tempfile::tempdir().unwrap();
        let mut bob = AppService::new(dir_bob.path()).unwrap();
        let bob_mnemonic =
            "legal winner thank year wave sausage worth useful legal winner thank yellow";
        bob.create_profile(
            "Bob Profile",
            bob_mnemonic,
            None,
            "password123",
            MnemonicLanguage::English,
            "device-bob".to_string(),
            true,
            crate::ProfileCreationOrigin::Fresh,
        )
        .unwrap();

        let bob_id = bob.get_identity().unwrap().user_id.clone();
        let payload = br#"{"claimed_sender":"did:key:zBob","payload":"tampered"}"#;
        let password = "WotContainerPassword999";

        // Alice seals container
        let container_bytes = alice
            .seal_trust_container(
                payload,
                ContainerConfig::Password(password.to_string()),
                None,
            )
            .expect("Alice seal container must succeed");

        // Bob opens container, but extract_sender_id claims the sender was Bob!
        // Signature verification MUST fail because container was signed by Alice!
        let open_err =
            bob.open_trust_container(&container_bytes, Some(password), |_| Ok(bob_id.clone()));
        assert!(
            matches!(
                open_err,
                Err(Error::Validation(
                    crate::error::ValidationError::InvalidContainerSignature
                ))
            ),
            "Expected InvalidContainerSignature, got: {:?}",
            open_err
        );
    }

    #[test]
    fn test_seal_trust_container_rejects_cleartext() {
        let (alice, _alice_dir) = setup_test_app();
        let seal_err =
            alice.seal_trust_container(b"cleartext_data", ContainerConfig::Cleartext, None);
        assert!(matches!(
            seal_err,
            Err(Error::PlaintextNotAllowedForFinancialPayload)
        ));

        // open_trust_container must also reject wrong payload type and unencrypted containers
        let identity = alice.get_identity().unwrap();
        let wrong_payload_container = SecureContainer::seal(
            identity,
            &ContainerConfig::Password("pw123".to_string()),
            b"payload",
            PayloadType::VoucherForSigning,
        )
        .unwrap();
        let wrong_payload_bytes = serde_json::to_vec(&wrong_payload_container).unwrap();
        assert!(matches!(
            alice.open_trust_container(&wrong_payload_bytes, Some("pw123"), |_| Ok(identity
                .user_id
                .to_owned())),
            Err(Error::InvalidPayloadType)
        ));

        let cleartext_trust_container = SecureContainer::seal(
            identity,
            &ContainerConfig::Cleartext,
            b"payload",
            PayloadType::TrustAssertion,
        )
        .unwrap();
        let cleartext_bytes = serde_json::to_vec(&cleartext_trust_container).unwrap();
        assert!(matches!(
            alice.open_trust_container(&cleartext_bytes, None, |_| Ok(identity.user_id.to_owned())),
            Err(Error::PlaintextNotAllowedForFinancialPayload)
        ));
    }

    #[test]
    fn test_atomic_save_blobs_and_companion_rollback() {
        let (mut app, _temp_dir) = setup_test_app();

        // 1. Happy path batch commit + load roundtrip
        app.save_blobs(
            StorageTier::Sealed,
            &[("alpha", b"v1"), ("beta", b"v2")],
            None,
        )
        .unwrap();
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v1"
        );
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "beta", None).unwrap(),
            b"v2"
        );

        // 2. Partial batch failure (invalid key) must roll back 1st item AND new 3rd key
        let rollback_err = app
            .save_blobs(
                StorageTier::Sealed,
                &[
                    ("alpha", b"mutated"),
                    ("gamma", b"should-not-exist"),
                    ("../traversal", b"boom"),
                ],
                None,
            )
            .unwrap_err();
        assert!(matches!(rollback_err, Error::Storage(_)));
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v1"
        );
        assert!(matches!(
            app.load_blob(StorageTier::Sealed, "gamma", None),
            Err(Error::Storage(crate::StorageError::NotFound))
        ));

        // 3. Oversized companion batch (>16 MiB) rejects cleanly before mutating existing data
        let oversized = vec![0x55u8; 16 * 1024 * 1024 + 64];
        let cap_err = app
            .save_blobs(
                StorageTier::Sealed,
                &[("alpha", b"too-big"), ("huge", &oversized)],
                None,
            )
            .unwrap_err();
        assert!(matches!(cap_err, Error::Storage(_)));
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v1"
        );

        // 4. update_public_profile_with_companions rolls back both profile and earlier companions on failure
        let mut bad_profile = app.with_wallet(|w| w.profile.to_public_profile()).unwrap();
        let orig_name = bad_profile.first_name.clone();
        bad_profile.first_name = Some("ShouldRollback".to_string());
        let profile_err = app
            .update_public_profile_with_companions(
                bad_profile,
                vec![
                    ("alpha".to_string(), b"prof-mutated".to_vec()),
                    ("../bad_companion".to_string(), b"x".to_vec()),
                ],
                None,
            )
            .unwrap_err();
        assert!(matches!(profile_err, Error::Storage(_)));
        assert_eq!(
            app.with_wallet(|w| w.profile.first_name.clone()).unwrap(),
            orig_name
        );
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v1"
        );

        // 5. Happy-path update_public_profile_with_companions commits both atomically
        let mut ok_profile = app.with_wallet(|w| w.profile.to_public_profile()).unwrap();
        ok_profile.first_name = Some("AtomicUpdated".to_string());
        app.update_public_profile_with_companions(
            ok_profile,
            vec![("alpha".to_string(), b"v2".to_vec())],
            None,
        )
        .unwrap();
        assert_eq!(
            app.with_wallet(|w| w.profile.first_name.clone())
                .unwrap()
                .as_deref(),
            Some("AtomicUpdated")
        );
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v2"
        );
    }

    #[test]
    fn test_update_public_profile_enforces_iso_5218_gender() {
        let (mut app, _temp_dir) = setup_test_app();
        let base_profile = app.with_wallet(|w| w.profile.to_public_profile()).unwrap();

        // Valid ISO 5218 codes and whitespace-trimmed empty -> None are accepted
        for (input, expected) in [
            (Some("1".to_string()), Some("1")),
            (Some(" 2 ".to_string()), Some("2")),
            (Some("9".to_string()), Some("9")),
            (Some("0".to_string()), Some("0")),
            (Some("   ".to_string()), None),
            (None, None),
        ] {
            let mut p = base_profile.clone();
            p.gender = input;
            app.update_public_profile(p, None).unwrap();
            assert_eq!(
                app.with_wallet(|w| w.profile.gender.clone())
                    .unwrap()
                    .as_deref(),
                expected
            );
        }

        // Arbitrary text must be rejected with ValidationError::InvalidGender
        let mut invalid = base_profile;
        invalid.gender = Some("weiblich".to_string());
        let err = app.update_public_profile(invalid, None).unwrap_err();
        assert!(
            matches!(
                err,
                Error::Validation(crate::error::ValidationError::InvalidGender(ref v)) if v == "weiblich"
            ),
            "expected InvalidGender('weiblich'), got {err:?}"
        );
    }

    #[test]
    fn test_save_blob_rolls_back_on_seal_failure() {
        let (mut app, temp_dir) = setup_test_app();
        app.save_blob(StorageTier::Sealed, "alpha", b"v1", None)
            .unwrap();

        // F1 regression: orphaned legacy `.tmp` directory/file must NEVER block atomic writes.
        let profiles = app.list_profiles().unwrap();
        let legacy_seal_tmp = temp_dir
            .path()
            .join(&profiles[0].folder_name)
            .join("seal.enc.tmp");
        fs::create_dir_all(&legacy_seal_tmp).unwrap();
        app.save_blob(StorageTier::Sealed, "alpha", b"v1b", None)
            .unwrap();
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v1b"
        );
        fs::remove_dir(&legacy_seal_tmp)
            .unwrap_or_else(|e| assert_eq!(e.kind(), std::io::ErrorKind::NotFound));

        crate::storage::file_storage::inject_write_fault_once("seal.enc");

        let err = app
            .save_blob(StorageTier::Sealed, "alpha", b"mutated", None)
            .unwrap_err();
        assert!(matches!(err, Error::Storage(_)));

        assert_eq!(
            app.load_blob(StorageTier::Sealed, "alpha", None).unwrap(),
            b"v1b"
        );
    }

    #[test]
    fn test_delete_blob_sealed_rollback_and_16mib_budget_with_deletes() {
        let (mut app, temp_dir) = setup_test_app();
        let profile_dir = temp_dir
            .path()
            .join(&app.list_profiles().unwrap()[0].folder_name);

        // 1. Seed two large sealed blobs totaling ~11 MiB so replacing one with ~6 MiB
        //    only fits within the 16 MiB (64 MiB / 4) undo snapshot cap if deletes are
        //    subtracted BEFORE writes are added in `precheck_companion_changes`.
        let large_a = vec![0x11u8; 5 * 1024 * 1024];
        let large_b = vec![0x22u8; 6 * 1024 * 1024];
        let replacement_c = vec![0x33u8; 6 * 1024 * 1024];
        app.save_blobs(
            StorageTier::Sealed,
            &[("large_a", &large_a), ("large_b", &large_b)],
            None,
        )
        .unwrap();

        // 2. delete_blob(Sealed) rolls back completely when seal.enc write fails
        crate::storage::file_storage::inject_write_fault_once("seal.enc");
        let del_fault = app
            .delete_blob(StorageTier::Sealed, "large_a", None)
            .unwrap_err();
        assert!(matches!(
            del_fault,
            Error::Storage(crate::StorageError::Io(_))
        ));
        assert!(profile_dir.join("generic_large_a.enc").exists());
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "large_a", None)
                .unwrap()
                .len(),
            large_a.len()
        );
        assert_eq!(
            app.check_integrity(None).unwrap(),
            crate::models::storage_integrity::IntegrityReport::Valid
        );

        // 3. Atomic replacement via commit_sealed_changes(write C, delete B) succeeds near 16 MiB cap
        app.commit_sealed_changes(&[("large_c", &replacement_c)], &["large_b"], None)
            .unwrap();
        assert!(!profile_dir.join("generic_large_b.enc").exists());
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "large_c", None).unwrap(),
            replacement_c
        );
        assert_eq!(
            app.check_integrity(None).unwrap(),
            crate::models::storage_integrity::IntegrityReport::Valid
        );
    }

    #[test]
    fn test_clear_cache_preserves_device_state_and_sealed_with_usage_summary() {
        let (mut app, temp_dir) = setup_test_app();
        let profile_dir = temp_dir
            .path()
            .join(&app.list_profiles().unwrap()[0].folder_name);

        let sealed_secret = b"sealed-plaintext-sentinel-1234";
        let device_secret = b"device-plaintext-sentinel-5678";
        let cache_secret = b"cache-plaintext-sentinel-9012";

        app.save_blob(StorageTier::Sealed, "sealed_item", sealed_secret, None)
            .unwrap();
        app.save_blob(
            StorageTier::DeviceState,
            "known_lock_heads",
            device_secret,
            None,
        )
        .unwrap();
        app.save_blob(StorageTier::Cache, "media_abc", cache_secret, None)
            .unwrap();
        app.save_blob(StorageTier::Cache, "market_card_store", b"cards", None)
            .unwrap();

        // No plaintext leakage in any tier
        for path in [
            profile_dir.join("generic_sealed_item.enc"),
            profile_dir.join("device/known_lock_heads.enc"),
            profile_dir.join("cache/media_abc.enc"),
        ] {
            let raw = fs::read(&path).unwrap();
            assert!(!raw.windows(9).any(|w| w == b"plaintext"));
        }

        let summary_before = app.get_storage_usage_summary().unwrap();
        assert!(summary_before.sealed_bytes > 0);
        assert!(summary_before.device_state_bytes > 0);
        assert_eq!(summary_before.device_state_file_count, 1);
        assert!(summary_before.cache_bytes > 0);
        assert_eq!(summary_before.cache_file_count, 2);

        let removed = app.clear_cache(None).unwrap();
        assert_eq!(removed, 2);
        assert!(app.list_blobs(StorageTier::Cache).unwrap().is_empty());
        assert_eq!(
            app.load_blob(StorageTier::DeviceState, "known_lock_heads", None)
                .unwrap(),
            device_secret
        );
        assert_eq!(
            app.load_blob(StorageTier::Sealed, "sealed_item", None)
                .unwrap(),
            sealed_secret
        );

        let summary_after = app.get_storage_usage_summary().unwrap();
        assert_eq!(summary_after.cache_bytes, 0);
        assert_eq!(summary_after.cache_file_count, 0);
        assert_eq!(
            summary_after.device_state_bytes,
            summary_before.device_state_bytes
        );
        assert_eq!(summary_after.sealed_bytes, summary_before.sealed_bytes);
    }

    #[cfg(unix)]
    #[test]
    fn test_symlink_fail_closed_across_device_and_cache_tiers() {
        use std::os::unix::fs::symlink;

        let (mut app, temp_dir) = setup_test_app();
        let profile_dir = temp_dir
            .path()
            .join(&app.list_profiles().unwrap()[0].folder_name);
        let outside_dir = temp_dir.path().join("outside");
        fs::create_dir_all(&outside_dir).unwrap();
        let outside_file = outside_dir.join("victim.enc");
        fs::write(&outside_file, b"outside").unwrap();

        // 1. Symlinked cache/ directory fails closed on save, load, list, delete, clear, summary
        symlink(&outside_dir, profile_dir.join("cache")).unwrap();
        for err in [
            app.save_blob(StorageTier::Cache, "x", b"1", None)
                .unwrap_err(),
            app.load_blob(StorageTier::Cache, "x", None).unwrap_err(),
            app.list_blobs(StorageTier::Cache).unwrap_err(),
            app.delete_blob(StorageTier::Cache, "x", None).unwrap_err(),
            app.clear_cache(None).unwrap_err(),
            app.get_storage_usage_summary().unwrap_err(),
        ] {
            assert!(
                matches!(
                    err,
                    Error::Storage(crate::StorageError::IntegrityViolation(_))
                ),
                "symlinked cache/ dir must fail closed with IntegrityViolation, got: {err:?}"
            );
        }
        fs::remove_file(profile_dir.join("cache")).unwrap();

        // 2. Symlinked file inside device/ fails closed on save, load, list, delete
        fs::create_dir_all(profile_dir.join("device")).unwrap();
        symlink(&outside_file, profile_dir.join("device/evil.enc")).unwrap();
        for err in [
            app.save_blob(StorageTier::DeviceState, "evil", b"1", None)
                .unwrap_err(),
            app.load_blob(StorageTier::DeviceState, "evil", None)
                .unwrap_err(),
            app.list_blobs(StorageTier::DeviceState).unwrap_err(),
            app.delete_blob(StorageTier::DeviceState, "evil", None)
                .unwrap_err(),
        ] {
            assert!(
                matches!(
                    err,
                    Error::Storage(crate::StorageError::IntegrityViolation(_))
                ),
                "symlinked file in device/ must fail closed with IntegrityViolation, got: {err:?}"
            );
        }
        assert_eq!(fs::read(&outside_file).unwrap(), b"outside");
    }

    #[test]
    fn test_import_standard_revision_update_same_logic_hash_preserves_existing_vouchers() {
        let base: VoucherStandardDefinition = toml::from_str(SAMPLE_TOML).unwrap();
        let (rev1_def, rev1_hash) = crate::test_utils::create_custom_standard(&base, |_| {});
        let rev1_toml = toml::to_string(&rev1_def).unwrap();

        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");
        let uuid = app
            .import_voucher_standard(rev1_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("rev 1 import must succeed");

        let identity = app.get_identity().unwrap();
        let mut creator_profile = crate::models::profile::PublicProfile::default();
        creator_profile.id = Some(identity.user_id.clone());
        let voucher = crate::models::voucher::Voucher::create(
            identity,
            &rev1_def,
            &rev1_hash,
            crate::models::voucher::NewVoucherData {
                creator_profile,
                non_redeemable_test_voucher: true,
                nominal_value: crate::models::voucher::ValueDefinition {
                    unit: rev1_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".to_string(),
                    ..Default::default()
                },
                validity_duration: Some("P6M".to_string()),
                ..Default::default()
            },
        )
        .expect("rev-1 voucher creation must succeed");

        let (rev2_def, rev2_hash) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 2;
            s.mutable.metadata.issuer_name = "Updated Test Issuer".to_string();
            s.mutable.i18n.get_mut("en").expect("en block").description =
                "Updated description v2".to_string();
        });
        assert_eq!(rev1_hash, rev2_hash);
        let rev2_toml = toml::to_string(&rev2_def).unwrap();

        let updated_uuid = app
            .import_voucher_standard(rev2_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("rev 2 in-place update must succeed");
        assert_eq!(updated_uuid, uuid);

        let on_disk = fs::read_to_string(target_standards_dir.join(&uuid).join("standard.toml"))
            .expect("updated file readable");
        let (parsed_disk, _) = VoucherStandardDefinition::from_toml(&on_disk).unwrap();
        assert_eq!(parsed_disk.mutable.revision, 2);
        assert_eq!(
            parsed_disk.mutable.i18n["en"].description,
            "Updated description v2"
        );
        crate::services::voucher_validation::validate_voucher_against_standard(
            &voucher,
            &parsed_disk,
        )
        .expect("existing rev-1 voucher must remain valid under rev-2 standard");
    }

    #[test]
    fn test_import_standard_rejects_revision_downgrade_and_immutable_conflict() {
        let base: VoucherStandardDefinition = toml::from_str(SAMPLE_TOML).unwrap();
        let (rev1_def, _) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 1;
        });
        let (rev2_def, _) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 2;
            s.mutable.metadata.issuer_name = "Issuer v2".to_string();
        });
        let (rev2_modified_same_rev, _) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 2;
            s.mutable.metadata.issuer_name = "Different mutable at same rev 2".to_string();
        });
        let (immutable_conflict_def, _) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 3;
            s.immutable.blueprint.unit = "HijackedUnit".to_string();
        });

        let rev2_toml = toml::to_string(&rev2_def).unwrap();
        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");
        let uuid = app
            .import_voucher_standard(rev2_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("rev 2 install must succeed");

        // Equal revision (2 <= 2) with changed mutable content -> StandardRevisionDowngrade
        let same_rev_err = app
            .import_voucher_standard(
                toml::to_string(&rev2_modified_same_rev).unwrap().as_bytes(),
                None,
                None,
                &target_standards_dir,
            )
            .unwrap_err();
        assert!(
            matches!(
                same_rev_err,
                Error::App(crate::error::AppError::StandardRevisionDowngrade {
                    uuid: ref u,
                    installed_revision: 2,
                    incoming_revision: 2,
                }) if u == &uuid
            ),
            "expected StandardRevisionDowngrade(2, 2), got: {same_rev_err:?}"
        );

        // Lower revision (1 < 2) -> StandardRevisionDowngrade
        let downgrade_err = app
            .import_voucher_standard(
                toml::to_string(&rev1_def).unwrap().as_bytes(),
                None,
                None,
                &target_standards_dir,
            )
            .unwrap_err();
        assert!(
            matches!(
                downgrade_err,
                Error::App(crate::error::AppError::StandardRevisionDowngrade {
                    uuid: ref u,
                    installed_revision: 2,
                    incoming_revision: 1,
                }) if u == &uuid
            ),
            "expected StandardRevisionDowngrade(2, 1), got: {downgrade_err:?}"
        );

        // Differing logic_hash -> StandardImmutableConflict
        let conflict_err = app
            .import_voucher_standard(
                toml::to_string(&immutable_conflict_def).unwrap().as_bytes(),
                None,
                None,
                &target_standards_dir,
            )
            .unwrap_err();
        assert!(
            matches!(
                conflict_err,
                Error::App(crate::error::AppError::StandardImmutableConflict { uuid: ref u })
                    if u == &uuid
            ),
            "expected StandardImmutableConflict, got: {conflict_err:?}"
        );

        let persisted =
            fs::read_to_string(target_standards_dir.join(&uuid).join("standard.toml")).unwrap();
        assert_eq!(persisted, rev2_toml);
    }

    #[test]
    fn test_import_standard_rejects_identical_reimport_including_non_uuid_builtin_folder() {
        let base: VoucherStandardDefinition = toml::from_str(SAMPLE_TOML).unwrap();
        let (rev1_def, _) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 1;
        });
        let rev1_toml = toml::to_string(&rev1_def).unwrap();
        let uuid = rev1_def.immutable.identity.uuid.clone();

        let (app, temp_dir) = setup_test_app();
        let target_standards_dir = temp_dir.path().join("voucher_standards");
        let builtin_dir = target_standards_dir.join("freetaler_v1");
        fs::create_dir_all(&builtin_dir).unwrap();
        fs::write(builtin_dir.join("standard.toml"), &rev1_toml).unwrap();

        // Identical re-import when standard lives in a non-UUID folder (e.g. `freetaler_v1/`)
        // must fail with StandardAlreadyInstalled and must NOT create a duplicate UUID folder.
        let dup_err = app
            .import_voucher_standard(rev1_toml.as_bytes(), None, None, &target_standards_dir)
            .unwrap_err();
        assert!(
            matches!(
                dup_err,
                Error::App(crate::error::AppError::StandardAlreadyInstalled {
                    uuid: ref u,
                    revision: 1,
                }) if u == &uuid
            ),
            "expected StandardAlreadyInstalled, got: {dup_err:?}"
        );
        assert!(
            !target_standards_dir.join(&uuid).exists(),
            "duplicate UUID folder must not be created when built-in folder already holds the UUID"
        );

        // Positive control: newer revision (rev 2) updates the existing `freetaler_v1/standard.toml` in place.
        let (rev2_def, _) = crate::test_utils::create_custom_standard(&base, |s| {
            s.mutable.revision = 2;
            s.mutable.metadata.issuer_name = "Updated Builtin Issuer".to_string();
        });
        let rev2_toml = toml::to_string(&rev2_def).unwrap();
        let updated_uuid = app
            .import_voucher_standard(rev2_toml.as_bytes(), None, None, &target_standards_dir)
            .expect("rev 2 upgrade on existing non-UUID folder must succeed");
        assert_eq!(updated_uuid, uuid);
        assert!(!target_standards_dir.join(&uuid).exists());
        let updated_disk = fs::read_to_string(builtin_dir.join("standard.toml")).unwrap();
        assert_eq!(updated_disk, rev2_toml);
    }

    #[test]
    fn open_trust_container_rejects_bad_schema_version_and_oversized_plaintext() {
        use crate::PrivacyMode;
        use crate::test_utils::ACTORS;
        use tempfile::tempdir;
        let dir_a = tempdir().unwrap();
        let dir_b = tempdir().unwrap();
        let (alice, _) = crate::test_utils::setup_service_with_profile(
            dir_a.path(),
            &ACTORS.alice,
            "Alice",
            "pw",
        );
        let (bob, _) =
            crate::test_utils::setup_service_with_profile(dir_b.path(), &ACTORS.bob, "Bob", "pw");
        let alice_id = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();

        let sealed = alice
            .seal_trust_container(
                b"hello",
                ContainerConfig::TargetDid(
                    bob.with_wallet(|w| w.get_user_id().to_string()).unwrap(),
                    PrivacyMode::TrialDecryption,
                ),
                Some("pw"),
            )
            .unwrap();
        let mut val_zero: serde_json::Value = serde_json::from_slice(&sealed).unwrap();
        val_zero["schema_version"] = serde_json::json!(0);
        let err_zero = bob
            .open_trust_container(&serde_json::to_vec(&val_zero).unwrap(), None, |_| {
                Ok(alice_id.clone())
            })
            .unwrap_err();
        assert!(
            matches!(err_zero, Error::InvalidPayload(ref m) if m.contains("schema_version 0")),
            "open_trust_container must reject schema_version 0 via InvalidPayload, got: {err_zero:?}"
        );

        let mut val_future: serde_json::Value = serde_json::from_slice(&sealed).unwrap();
        val_future["schema_version"] = serde_json::json!(2);
        let err_future = bob
            .open_trust_container(&serde_json::to_vec(&val_future).unwrap(), None, |_| {
                Ok(alice_id.clone())
            })
            .unwrap_err();
        assert!(
            matches!(err_future, Error::UnsupportedFutureFormat { .. }),
            "open_trust_container must reject schema_version 2 via UnsupportedFutureFormat, got: {err_future:?}"
        );

        // Exact plaintext boundary MAX_DECRYPTED_BUNDLE_BYTES succeeds, +1 fails.
        let exact_plain = vec![b'y'; crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES];
        let exact_plain_container = alice
            .seal_trust_container(
                &exact_plain,
                ContainerConfig::Password("pw-exact".into()),
                Some("pw"),
            )
            .unwrap();
        assert_eq!(
            bob.open_trust_container(&exact_plain_container, Some("pw-exact"), |_| Ok(
                alice_id.clone()
            ))
            .unwrap()
            .len(),
            crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
        );

        // Exact outer container boundary MAX_CONTAINER_BYTES succeeds, +1 fails before decryption.
        let mut padded_ok = sealed.clone();
        padded_ok.resize(crate::services::bundle_processor::MAX_CONTAINER_BYTES, b' ');
        assert_eq!(
            bob.open_trust_container(&padded_ok, None, |_| Ok(alice_id.clone()))
                .unwrap(),
            b"hello"
        );
        let mut padded_too_big = padded_ok;
        padded_too_big.push(b' ');
        let container_cap_err = bob
            .open_trust_container(&padded_too_big, None, |_| Ok(alice_id.clone()))
            .unwrap_err();
        assert!(matches!(
            container_cap_err,
            Error::Validation(crate::error::ValidationError::InvalidTransaction(_))
        ));

        // Plaintext > MAX_DECRYPTED_BUNDLE_BYTES (2 MiB) whose encrypted JSON container is still < MAX_CONTAINER_BYTES (3 MiB)
        let oversized_plain =
            vec![b'x'; crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES + 1];
        let oversized_container = alice
            .seal_trust_container(
                &oversized_plain,
                ContainerConfig::Password("pw-cap".into()),
                Some("pw"),
            )
            .unwrap();
        assert!(
            oversized_container.len() <= crate::services::bundle_processor::MAX_CONTAINER_BYTES
        );
        let mut invoked_extractor = false;
        let size_err = bob
            .open_trust_container(&oversized_container, Some("pw-cap"), |_| {
                invoked_extractor = true;
                Ok(alice_id.clone())
            })
            .unwrap_err();
        assert!(
            !invoked_extractor,
            "extract_sender_id must not run on oversized plaintext"
        );
        assert!(
            matches!(
                size_err,
                Error::Validation(crate::error::ValidationError::InvalidTransaction(_))
            ),
            "oversized decrypted trust payload must fail InvalidTransaction, got: {size_err:?}"
        );
    }

    #[test]
    fn test_repair_integrity_runs_recovery_cleans_temps_and_reloads_wallet() {
        let (mut app, temp_dir) = setup_test_app();
        let folder = app.active_profile_folder_name().unwrap();
        let profile_dir = temp_dir.path().join(&folder);
        let auth = crate::storage::AuthMethod::Password("password123");

        // Record baseline folder-free wallet state via an uncommitted journal + leftover temp file.
        let storage = FileStorage::new(profile_dir.clone());
        let tx = storage.begin_wallet_transaction(&auth).unwrap();
        assert!(profile_dir.join(".wallet.undo.enc").exists());
        drop(tx);
        let orphan_tmp = profile_dir.join("vouchers.enc.tmp.0123456789abcdef0123456789abcdef");
        std::fs::write(&orphan_tmp, b"partial-write").unwrap();
        std::fs::write(profile_dir.join("vouchers.enc"), b"corrupt-partial").unwrap();

        // repair_integrity must run recover_wallet_transaction BEFORE hashing disk items:
        // that cleans vouchers.enc.tmp.* AND restores valid vouchers.enc instead of signing corrupt bytes.
        app.repair_integrity(Some("password123")).unwrap();
        assert!(
            !orphan_tmp.exists(),
            "repair_integrity must clean up orphaned .tmp.* files via recover_wallet_transaction"
        );
        assert!(
            !profile_dir.join(".wallet.undo.enc").exists(),
            "repair_integrity must settle pending undo journal"
        );
        assert_eq!(
            app.check_integrity(Some("password123")).unwrap(),
            crate::models::storage_integrity::IntegrityReport::Valid
        );
        app.logout();
        app.login(&folder, "password123", false, "device-id".to_string())
            .expect("recovered & repaired wallet must still unlock cleanly");
    }

    fn setup_active_l2_voucher_and_spend_fp(
        owner: &crate::models::profile::UserIdentity,
        recipient: &crate::models::profile::UserIdentity,
    ) -> (
        crate::models::voucher_standard_definition::VoucherStandardDefinition,
        std::collections::HashMap<String, String>,
        crate::models::voucher::Voucher,
        String,
        crate::models::conflict::TransactionFingerprint,
    ) {
        let (custom_std, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let std_toml = toml::to_string(&custom_std).unwrap();
        let mut standards = std::collections::HashMap::new();
        standards.insert(custom_std.immutable.identity.uuid.clone(), std_toml);

        let voucher = crate::test_utils::create_voucher_for_manipulation(
            crate::NewVoucherData {
                validity_duration: Some("P2Y".to_string()),
                layer2_anchor: Some([0x77u8; 32]),
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(owner.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "50".to_string(),
                    ..Default::default()
                },
                ..Default::default()
            },
            &custom_std,
            &std_hash,
            &owner.signing_key,
        );
        let local_id =
            crate::wallet::Wallet::calculate_local_instance_id(&voucher, &owner.user_id).unwrap();

        let mut shadow = crate::test_utils::setup_in_memory_wallet(owner);
        shadow.voucher_store.vouchers.insert(
            local_id.clone(),
            crate::wallet::instance::VoucherInstance {
                voucher: voucher.clone(),
                status: crate::wallet::instance::VoucherStatus::Active,
                local_instance_id: local_id.clone(),
            },
        );
        let _spent = shadow
            ._execute_single_transfer(
                owner,
                &custom_std,
                &local_id,
                &recipient.user_id,
                "50",
                Some(false),
                None,
                None,
            )
            .unwrap();
        let real_fp = shadow
            .own_fingerprints
            .history
            .values()
            .flatten()
            .next()
            .expect("shadow transfer must emit own spend fingerprint")
            .clone();
        assert!(crate::services::conflict_manager::verify_fingerprint_signature(&real_fp));
        (custom_std, standards, voucher, local_id, real_fp)
    }

    #[test]
    fn test_13c_foreign_spend_evidence_blocks_spend_confirm_and_reconcile_while_fake_key_does_not()
    {
        let dir = tempfile::tempdir().unwrap();
        let alice = &crate::test_utils::ACTORS.alice.identity;
        let bob = &crate::test_utils::ACTORS.bob.identity;
        let pw = "pw-13c";
        let (custom_std, standards, voucher, local_id, real_fp) =
            setup_active_l2_voucher_and_spend_fp(alice, bob);

        let (mut restored, _) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Restored13c",
            pw,
        );
        restored
            .with_transactional_mut(Some(pw), |w, _, _, _| {
                w.voucher_store.vouchers.insert(
                    local_id.clone(),
                    crate::wallet::instance::VoucherInstance {
                        voucher: voucher.clone(),
                        status: crate::wallet::instance::VoucherStatus::Active,
                        local_instance_id: local_id.clone(),
                    },
                );
                w.gossip_cache.foreign_traces.push(real_fp.clone());
                TransactionOutcome::Commit(())
            })
            .unwrap();

        // 1. Offline transfer must fail closed with DoubleSpendAttemptBlocked.
        let tx_err = restored
            .create_transfer_bundle(
                crate::wallet::MultiTransferRequest {
                    recipient_id: bob.user_id.clone(),
                    sources: vec![crate::wallet::SourceTransfer {
                        local_instance_id: local_id.clone(),
                        amount_to_send: "50".to_string(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                    allow_known_offender_recipient: false,
                },
                &standards,
                None,
                Some(pw),
            )
            .unwrap_err();
        assert!(
            matches!(tx_err, Error::DoubleSpendAttemptBlocked { .. }),
            "verified own spend in gossip_cache.foreign_traces must block transfer, got: {tx_err:?}"
        );

        // 2. ConfirmedEmpty reconciliation must detect verified own spend -> AlreadySpent.
        restored
            .with_transactional_mut(Some(pw), |w, id, _, _| {
                w.voucher_store.vouchers.insert(
                    local_id.clone(),
                    crate::wallet::instance::VoucherInstance {
                        voucher: voucher.clone(),
                        status: crate::wallet::instance::VoucherStatus::PendingReconciliation {
                            has_l2_anchor: true,
                            restore_status: crate::wallet::instance::PendingRestoreStatus::Active,
                        },
                        local_instance_id: local_id.clone(),
                    },
                );
                let rec = w
                    .reconcile_voucher_state(
                        id,
                        &local_id,
                        crate::ObservedSlotState::ConfirmedEmpty,
                        None,
                        0,
                    )
                    .unwrap();
                assert!(
                    matches!(rec, crate::VoucherReconciliationResult::AlreadySpent { ref successor_t_id } if successor_t_id == &real_fp.t_id),
                    "ConfirmedEmpty must resolve to AlreadySpent on verified own spend evidence, got: {rec:?}"
                );
                TransactionOutcome::Commit(())
            })
            .unwrap();

        // 3. confirm_restored_voucher_unspent must block with DoubleSpendAttemptBlocked.
        restored
            .with_transactional_mut(Some(pw), |w, _, _, _| {
                w.voucher_store.vouchers.insert(
                    local_id.clone(),
                    crate::wallet::instance::VoucherInstance {
                        voucher: voucher.clone(),
                        status: crate::wallet::instance::VoucherStatus::PendingReconciliation {
                            has_l2_anchor: false,
                            restore_status: crate::wallet::instance::PendingRestoreStatus::Active,
                        },
                        local_instance_id: local_id.clone(),
                    },
                );
                TransactionOutcome::Commit(())
            })
            .unwrap();
        let confirm_err = restored
            .confirm_restored_voucher_unspent(&local_id, Some(pw))
            .unwrap_err();
        assert!(
            matches!(confirm_err, Error::DoubleSpendAttemptBlocked { .. }),
            "confirm_restored_voucher_unspent must fail closed on verified own spend evidence, got: {confirm_err:?}"
        );

        // 4. Negative control: forged fingerprint with wrong signature/key MUST NOT falsely block spend!
        let mut forged = crate::test_utils::setup_in_memory_wallet(alice);
        forged.voucher_store.vouchers.insert(
            local_id.clone(),
            crate::wallet::instance::VoucherInstance {
                voucher: voucher.clone(),
                status: crate::wallet::instance::VoucherStatus::Active,
                local_instance_id: local_id.clone(),
            },
        );
        let mut fake_fp = real_fp;
        fake_fp.layer2_signature = bs58::encode([0xAAu8; 64]).into_string();
        forged.gossip_cache.foreign_traces.push(fake_fp);
        forged
            ._execute_single_transfer(
                alice,
                &custom_std,
                &local_id,
                &bob.user_id,
                "50",
                Some(false),
                None,
                None,
            )
            .expect("forged foreign fingerprint must not block honest owner");
    }

    #[test]
    fn test_p1_op_01_self_offender_proof_quarantines_without_self_incriminating_proof_entry() {
        let alice = &crate::test_utils::ACTORS.alice.identity;
        let bob = &crate::test_utils::ACTORS.bob.identity;
        let charlie = &crate::test_utils::ACTORS.charlie.identity;
        let (custom_std, _standards, voucher, local_id, _) =
            setup_active_l2_voucher_and_spend_fp(alice, bob);

        let mut w1 = crate::test_utils::setup_in_memory_wallet(alice);
        w1.voucher_store.vouchers.insert(
            local_id.clone(),
            crate::wallet::instance::VoucherInstance {
                voucher: voucher.clone(),
                status: crate::wallet::instance::VoucherStatus::Active,
                local_instance_id: local_id.clone(),
            },
        );
        let v_bob = w1
            ._execute_single_transfer(
                alice,
                &custom_std,
                &local_id,
                &bob.user_id,
                "50",
                Some(false),
                None,
                None,
            )
            .unwrap();
        let fp_bob = w1
            .own_fingerprints
            .history
            .values()
            .flatten()
            .next()
            .unwrap()
            .clone();
        let tx_bob = v_bob.transactions.last().unwrap().clone();

        let mut w2 = crate::test_utils::setup_in_memory_wallet(alice);
        w2.voucher_store.vouchers.insert(
            local_id.clone(),
            crate::wallet::instance::VoucherInstance {
                voucher: voucher.clone(),
                status: crate::wallet::instance::VoucherStatus::Active,
                local_instance_id: local_id.clone(),
            },
        );
        let v_charlie = w2
            ._execute_single_transfer(
                alice,
                &custom_std,
                &local_id,
                &charlie.user_id,
                "50",
                Some(false),
                None,
                None,
            )
            .unwrap();
        let fp_charlie = w2
            .own_fingerprints
            .history
            .values()
            .flatten()
            .next()
            .unwrap()
            .clone();
        let tx_charlie = v_charlie.transactions.last().unwrap().clone();

        let proof = crate::services::conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx_bob.prev_hash.clone(),
            tx_bob.trap_data.as_ref().unwrap().ds_tag.clone(),
            vec![tx_bob.clone(), tx_charlie],
            "2030-01-01T00:00:00Z".to_string(),
            charlie,
            false,
        )
        .unwrap();
        let mut proof_with_fps = proof;
        proof_with_fps.fingerprints = vec![fp_bob.clone(), fp_charlie];
        crate::services::conflict_manager::resign_proof_of_double_spend(
            &mut proof_with_fps,
            charlie,
        )
        .unwrap();

        let mut alice_wallet = crate::test_utils::setup_in_memory_wallet(alice);
        alice_wallet.voucher_store.vouchers.insert(
            local_id.clone(),
            crate::wallet::instance::VoucherInstance {
                voucher: v_bob,
                status: crate::wallet::instance::VoucherStatus::Active,
                local_instance_id: local_id,
            },
        );
        alice_wallet
            .import_proof_with_priority(proof_with_fps, |_| false, alice)
            .unwrap();
        assert!(
            alice_wallet.proof_store.proofs.is_empty(),
            "P1-OP-01: self-offender proof must NOT create a self-incriminating ProofStoreEntry"
        );
        assert!(
            alice_wallet
                .gossip_cache
                .foreign_traces
                .iter()
                .any(|f| f.ds_tag == fp_bob.ds_tag),
            "P1-OP-01: verified fingerprints from self-offender proof must still be retained in gossip_cache"
        );
    }

    #[test]
    fn export_seal_envelope_preserves_pending_upload_and_handover_lock_wipes_quick_pin() {
        let dir = tempfile::TempDir::new().unwrap();
        let mut app = AppService::new(dir.path()).unwrap();
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        let pw = "StrongTestPass!123";
        app.create_profile(
            "seal-test",
            mnemonic,
            None,
            pw,
            crate::services::mnemonic::MnemonicLanguage::English,
            "dev-a".to_string(),
            true,
            crate::models::seal::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
        let folder_name = app.list_profiles().unwrap()[0].folder_name.clone();
        app.unlock_session(pw, 3600).unwrap();
        app.enable_secondary_auth(pw, "654321", crate::storage::SecondaryScope::DailyPay)
            .unwrap();
        assert!(app.has_secondary_auth(&folder_name).unwrap());
        assert_eq!(
            app.get_seal_sync_status().unwrap(),
            SyncStatus::PendingUpload
        );

        let (env_bytes, _hash, epoch, nonce) =
            app.export_encrypted_seal_envelope(Some(pw)).unwrap();
        assert_eq!(
            env_bytes.len(),
            crate::models::seal::SEAL_CHANNEL_PADDED_BYTES
        );
        assert_eq!((epoch, nonce), (0, 0));
        assert_eq!(
            app.get_seal_sync_status().unwrap(),
            SyncStatus::PendingUpload,
            "exporting lightweight seal envelope MUST NOT mark backup sync_status as Synced"
        );

        let wrote = app
            .persist_seal_lock_reason(
                crate::models::seal::SealLockReason::SupersededByHandover {
                    target_epoch: 1,
                    is_seed_recovery: false,
                    detected_at: "2026-12-19T00:00:00Z".to_string(),
                },
                Some(pw),
            )
            .unwrap();
        assert!(wrote);
        assert!(
            !app.has_secondary_auth(&folder_name).unwrap(),
            "SupersededByHandover must immediately wipe secondary Quick-PIN slot"
        );
    }

    #[test]
    fn persist_seal_lock_reason_fork_detected_wipes_secondary_auth_slot() {
        let temp_dir = tempfile::TempDir::new().unwrap();
        let mut app = AppService::new(temp_dir.path()).unwrap();
        let pw = "pw-fork-wipe-1";
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        app.create_profile(
            "ForkWipe",
            mnemonic,
            None,
            pw,
            crate::services::mnemonic::MnemonicLanguage::English,
            "dev-a".to_string(),
            true,
            crate::models::seal::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
        let folder_name = app.list_profiles().unwrap()[0].folder_name.clone();
        app.unlock_session(pw, 3600).unwrap();
        app.enable_secondary_auth(pw, "654321", crate::storage::SecondaryScope::DailyPay)
            .unwrap();
        assert!(app.has_secondary_auth(&folder_name).unwrap());

        let wrote = app
            .persist_seal_lock_reason(crate::models::seal::SealLockReason::ForkDetected, Some(pw))
            .unwrap();
        assert!(wrote);
        assert!(
            !app.has_secondary_auth(&folder_name).unwrap(),
            "ForkDetected must immediately wipe secondary auth slot symmetrically with app lockdown"
        );
    }
}
