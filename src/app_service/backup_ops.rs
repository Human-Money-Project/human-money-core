//! Authenticated differential backup export, inspection and staged restore.
use super::{AppService, AppState, ProfileInfo};
use crate::storage::key_manager::*;
use crate::{
    Error,
    models::{
        backup::*,
        profile::UserIdentity,
        seal::{SealValidationResult, WalletSeal},
        storage_integrity::{IntegrityReport, StorageIntegrityRecord},
    },
    services::crypto,
    storage::{AccessMode, AuthMethod, FileStorage, StorageError, WalletLockGuard},
    wallet::Wallet,
};
use base64::{Engine, engine::general_purpose::STANDARD as B64};
use hmac::{Hmac, Mac};
use rand_core::{OsRng, RngCore};
use std::{
    collections::{HashMap, HashSet},
    fs,
};

fn invalid(message: &str) -> Error {
    StorageError::IntegrityViolation(message.into()).into()
}

struct TempStagingDir(std::path::PathBuf);

impl TempStagingDir {
    fn create(path: std::path::PathBuf) -> Result<Self, Error> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(&path)?;
        }
        #[cfg(not(unix))]
        fs::create_dir(&path)?;
        Ok(Self(path))
    }

    fn path(&self) -> &std::path::PathBuf {
        &self.0
    }
}

impl Drop for TempStagingDir {
    fn drop(&mut self) {
        if self.0.exists() {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}
fn verify_raw_state(
    storage: &FileStorage,
    auth: &AuthMethod<'_>,
    seal: &WalletSeal,
) -> Result<(), Error> {
    crate::storage::seal_service::SealService::verify_raw_disk_state_matches_seal(
        storage, auth, seal,
    )
    .map_err(|_| invalid("Backup state does not match seal"))
}
fn blob_name(key: &[u8; 32], path: &str) -> String {
    let mut mac = Hmac::<sha3::Sha3_256>::new_from_slice(key).expect("HMAC accepts any key length");
    mac.update(path.as_bytes());
    format!(
        "blob_{}.enc",
        hex::encode(&mac.finalize().into_bytes()[..16])
    )
}
fn decode(s: &str) -> Result<Vec<u8>, Error> {
    B64.decode(s)
        .map_err(|_| invalid("Invalid backup encoding"))
}
fn decrypt(key: &[u8; 32], bytes: &[u8]) -> Result<zeroize::Zeroizing<Vec<u8>>, Error> {
    crypto::decrypt_data(key, bytes)
        .map(zeroize::Zeroizing::new)
        .map_err(|_| StorageError::AuthenticationFailed.into())
}
fn encrypt(key: &[u8; 32], bytes: &[u8]) -> Result<Vec<u8>, Error> {
    crypto::encrypt_data(key, bytes).map_err(|e| Error::Crypto(e.to_string()))
}
fn validate_manifest_envelope_format(format: &str) -> Result<(), Error> {
    if format == "hmc-backup-manifest-v1" {
        return Ok(());
    }
    if let Some(ver_str) = format.strip_prefix("hmc-backup-manifest-v")
        && let Ok(ver) = ver_str.parse::<u32>()
        && ver > crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION
    {
        return Err(Error::UnsupportedFutureFormat {
            component: "backup".to_string(),
            found: ver,
            max_supported: crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION,
        });
    }
    Err(invalid("Unsupported backup format"))
}

fn validate(payload: &BackupManifestPayload, key: &[u8; 32]) -> Result<(), Error> {
    if payload.blob_map.len() > 4096 {
        return Err(invalid("Backup inventory exceeds file limit"));
    }
    if payload.format_version > crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION {
        return Err(Error::UnsupportedFutureFormat {
            component: "backup".to_string(),
            found: payload.format_version,
            max_supported: crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION,
        });
    }
    if payload.integrity.payload.version
        > crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION
    {
        return Err(Error::UnsupportedFutureFormat {
            component: "storage_integrity".to_string(),
            found: payload.integrity.payload.version,
            max_supported: crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION,
        });
    }
    if payload.source_integrity.payload.version
        > crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION
    {
        return Err(Error::UnsupportedFutureFormat {
            component: "storage_integrity".to_string(),
            found: payload.source_integrity.payload.version,
            max_supported: crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION,
        });
    }
    if payload.format_version != crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION
        || payload.integrity.payload.version
            != crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION
        || payload.source_integrity.payload.version
            != crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION
    {
        return Err(invalid("Unsupported backup version"));
    }
    let name = &payload.profile_name;
    if name.is_empty() || name.len() > 128 || name.chars().any(|c| c.is_control()) {
        return Err(invalid("Invalid backup profile name"));
    }
    let folder = &payload.folder_name;
    if folder.is_empty()
        || !folder
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(invalid("Invalid backup folder"));
    }
    let seal = &payload.seal;
    if !matches!(
        seal.verify_integrity(
            &seal.payload.user_id,
            &seal.payload.user_id,
            &seal.payload.instance_id
        )?,
        SealValidationResult::Valid
    ) {
        return Err(invalid("Invalid backup seal"));
    }
    if payload.integrity.verify(
        seal,
        payload.integrity.payload.item_hashes.clone(),
        &seal.payload.user_id,
    )? != IntegrityReport::Valid
    {
        return Err(invalid("Invalid backup integrity signature"));
    }
    if payload.source_integrity.verify(
        seal,
        payload.source_integrity.payload.item_hashes.clone(),
        &seal.payload.user_id,
    )? != IntegrityReport::Valid
        || payload
            .source_integrity
            .payload
            .item_hashes
            .keys()
            .collect::<HashSet<_>>()
            != payload
                .integrity
                .payload
                .item_hashes
                .keys()
                .collect::<HashSet<_>>()
    {
        return Err(invalid("Invalid backup source integrity"));
    }
    let mut paths = HashSet::new();
    for (blob, path) in &payload.blob_map {
        crate::storage::integrity::validate_item_name(path)
            .map_err(|_| invalid("Invalid backup path"))?;
        // Restrict restore to canonical encrypted wallet files; never restore locks or journals.
        if path.is_empty()
            || path
                .split('/')
                .any(|p| p.is_empty() || p == "." || p.starts_with('.'))
            || !path.ends_with(".enc")
            || (path.contains('/')
                && !(path.starts_with("events/")
                    && path.matches('/').count() == 1
                    && path.ends_with(".json.enc")))
            || blob != &blob_name(key, path)
            || !paths.insert(path.clone())
        {
            return Err(invalid("Invalid backup inventory"));
        }
    }
    if paths
        != payload
            .integrity
            .payload
            .item_hashes
            .keys()
            .cloned()
            .collect()
        || !paths.contains("profile.enc")
        || !paths.contains("vouchers.enc")
        || !paths.contains("seal.enc")
    {
        return Err(invalid("Incomplete backup inventory"));
    }
    if payload.seal_chain.len() > crate::models::seal::MAX_RECENT_SEALS
        || !WalletSeal::verify_linear_seal_chain(&payload.seal_chain, &payload.seal.payload.user_id)
        || (!payload.seal_chain.is_empty()
            && payload
                .seal_chain
                .last()
                .map(|s| (&s.payload, &s.signature))
                != Some((&payload.seal.payload, &payload.seal.signature)))
    {
        return Err(invalid("Invalid backup seal chain"));
    }
    Ok(())
}
fn probe_future_backup_payload_versions(plaintext: &[u8]) -> Result<(), Error> {
    #[derive(serde::Deserialize)]
    struct VersionOnly {
        version: Option<u32>,
    }
    #[derive(serde::Deserialize)]
    struct SealWrap {
        payload: Option<VersionOnly>,
    }
    #[derive(serde::Deserialize)]
    struct BackupPayloadVersionProbe {
        format_version: Option<u32>,
        seal: Option<SealWrap>,
        integrity: Option<SealWrap>,
        source_integrity: Option<SealWrap>,
    }
    let Ok(probe) = serde_json::from_slice::<BackupPayloadVersionProbe>(plaintext) else {
        return Ok(());
    };
    if let Some(v) = probe.format_version
        && v > crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION
    {
        return Err(Error::UnsupportedFutureFormat {
            component: "backup".to_string(),
            found: v,
            max_supported: crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION,
        });
    }
    if let Some(v) = probe.seal.and_then(|s| s.payload).and_then(|p| p.version)
        && v > crate::models::seal::CURRENT_SEAL_VERSION
    {
        return Err(Error::UnsupportedFutureFormat {
            component: "seal".to_string(),
            found: v,
            max_supported: crate::models::seal::CURRENT_SEAL_VERSION,
        });
    }
    for integ in [probe.integrity, probe.source_integrity]
        .into_iter()
        .flatten()
    {
        if let Some(v) = integ.payload.and_then(|p| p.version)
            && v > crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION
        {
            return Err(Error::UnsupportedFutureFormat {
                component: "storage_integrity".to_string(),
                found: v,
                max_supported: crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION,
            });
        }
    }
    Ok(())
}

fn open_with_key(bytes: &[u8], key: &[u8; 32]) -> Result<BackupManifestPayload, Error> {
    if bytes.len() > 4 * 1024 * 1024 {
        return Err(invalid("Backup manifest exceeds size limit"));
    }
    let header: EncryptedBackupManifest = serde_json::from_slice(bytes)?;
    validate_manifest_envelope_format(&header.format)?;
    let plaintext = zeroize::Zeroizing::new(decrypt(key, &decode(&header.ciphertext)?)?);
    let payload: BackupManifestPayload = match serde_json::from_slice(&plaintext) {
        Ok(p) => p,
        Err(orig_err) => {
            probe_future_backup_payload_versions(&plaintext)?;
            return Err(orig_err.into());
        }
    };
    validate(&payload, key)?;
    Ok(payload)
}
fn unwrap_key_with_identity(
    header: &EncryptedBackupManifest,
    recovery: &[u8; 32],
) -> Result<zeroize::Zeroizing<[u8; 32]>, Error> {
    match header.protection_mode.as_str() {
        "mnemonic"
            if header.kdf_salt.is_none() && header.mnemonic_wrapped_envelope_key.is_none() =>
        {
            Ok(zeroize::Zeroizing::new(*recovery))
        }
        "backup_password" => {
            let unwrapped = decrypt(
                recovery,
                &decode(
                    header
                        .mnemonic_wrapped_envelope_key
                        .as_deref()
                        .ok_or_else(|| invalid("Missing recovery slot"))?,
                )?,
            )?;
            let arr: [u8; 32] = unwrapped
                .as_slice()
                .try_into()
                .map_err(|_| invalid("Invalid envelope key"))?;
            Ok(zeroize::Zeroizing::new(arr))
        }
        _ => Err(invalid("Invalid protection mode")),
    }
}
fn credentials_key(
    bytes: &[u8],
    credentials: &BackupRestoreCredentials<'_>,
) -> Result<zeroize::Zeroizing<[u8; 32]>, Error> {
    if bytes.len() > 4 * 1024 * 1024 {
        return Err(invalid("Backup manifest exceeds size limit"));
    }
    let header: EncryptedBackupManifest = serde_json::from_slice(bytes)?;
    validate_manifest_envelope_format(&header.format)?;
    match credentials {
        BackupRestoreCredentials::BackupPassword(password)
            if header.protection_mode == "backup_password" =>
        {
            let salt: [u8; 16] = decode(
                header
                    .kdf_salt
                    .as_deref()
                    .ok_or_else(|| invalid("Missing salt"))?,
            )?
            .try_into()
            .map_err(|_| invalid("Invalid salt"))?;
            Ok(zeroize::Zeroizing::new(derive_key_from_password(
                password, &salt,
            )?))
        }
        BackupRestoreCredentials::Mnemonic {
            phrase,
            passphrase,
            language,
        } => {
            let (_, identity) =
                Wallet::new_from_mnemonic(phrase, *passphrase, *language, String::new(), false)?;
            let recovery =
                zeroize::Zeroizing::new(derive_backup_envelope_key_from_identity(&identity));
            unwrap_key_with_identity(&header, &recovery)
        }
        _ => Err(StorageError::AuthenticationFailed.into()),
    }
}
impl AppService {
    /// Exports opaque blobs without changing the local profile. Previous manifests must belong to this account and protection mode.
    pub fn create_differential_backup(
        &mut self,
        previous_manifest_bytes: Option<&[u8]>,
        protection: BackupProtection<'_>,
        password: Option<&str>,
    ) -> Result<BackupDiff, Error> {
        match protection {
            BackupProtection::CustomBackupPassword(_) => {
                self.require_access_mode(AccessMode::Full, password)?;
            }
            BackupProtection::MnemonicOnly => {
                self.require_access_mode(AccessMode::DailyPay, password)?;
            }
        }
        let profiles = self.list_profiles()?;
        let AppState::Unlocked {
            storage,
            wallet,
            identity,
            session_cache,
            base_access_mode,
        } = &mut self.state
        else {
            return Err(Error::WalletLocked);
        };
        let _guard = WalletLockGuard::new(storage)?;
        let auth = Self::resolve_auth_method_for_state(
            password,
            session_cache,
            *base_access_mode,
            storage,
        )?;
        if storage.recover_wallet_transaction(&auth)? {
            let local_instance_id = wallet.local_instance_id.clone();
            let (fresh_wallet, _) = Wallet::load(storage, &auth, local_instance_id)?;
            *wallet = fresh_wallet;
        }
        let secondary_slot = if matches!(
            auth,
            AuthMethod::Secondary(_) | AuthMethod::SecondarySessionKey(_)
        ) {
            storage.load_secondary_slot()?
        } else {
            None
        };
        let record = storage
            .load_integrity()?
            .ok_or_else(|| invalid("Missing local integrity record"))?;
        let seal_record = storage
            .load_seal(&auth)?
            .ok_or_else(|| invalid("Missing local seal"))?;
        if let Some(reason) = &seal_record.lock_reason {
            return Err(reason.to_error());
        }
        let seal = &seal_record.seal;
        verify_raw_state(storage, &auth, seal)?;
        let source_hashes = storage.get_all_item_hashes()?;
        if record.verify(seal, source_hashes.clone(), &identity.user_id)? != IntegrityReport::Valid
        {
            return Err(invalid("Local integrity check failed"));
        }
        let recovery = zeroize::Zeroizing::new(derive_backup_envelope_key_from_identity(identity));
        let mode = match protection {
            BackupProtection::MnemonicOnly => "mnemonic",
            _ => "backup_password",
        };
        let mut salt = [0; 16];
        OsRng.fill_bytes(&mut salt);
        if let Some(bytes) = previous_manifest_bytes {
            if bytes.len() > 4 * 1024 * 1024 {
                return Err(invalid("Manifest too large"));
            }
            let old: EncryptedBackupManifest = serde_json::from_slice(bytes)?;
            validate_manifest_envelope_format(&old.format)?;
            if old.protection_mode != mode {
                return Err(invalid("Protection mode changed; start a full backup"));
            }
            if mode == "backup_password" {
                salt = decode(
                    old.kdf_salt
                        .as_deref()
                        .ok_or_else(|| invalid("Missing salt"))?,
                )?
                .try_into()
                .map_err(|_| invalid("Invalid salt"))?;
            }
        }
        let key = zeroize::Zeroizing::new(match protection {
            BackupProtection::MnemonicOnly => *recovery,
            BackupProtection::CustomBackupPassword(p) => {
                if p.is_empty() {
                    return Err(StorageError::EmptyPassword.into());
                }
                derive_key_from_password(p, &salt)?
            }
        });
        let previous = previous_manifest_bytes
            .map(|b| open_with_key(b, &key))
            .transpose()?;
        if let Some(ref prev) = previous {
            if prev.seal.payload.user_id != identity.user_id {
                return Err(invalid("Backup account mismatch"));
            }
            match seal_record.compare_with_remote(&prev.seal, &prev.seal_chain) {
                crate::models::seal::SealSyncState::Synchronized
                | crate::models::seal::SealSyncState::LocalIsNewer => {}
                crate::models::seal::SealSyncState::RemoteIsNewer
                | crate::models::seal::SealSyncState::ForkDetected => {
                    return Err(invalid(
                        "Backup monotonicity check failed against previous manifest",
                    ));
                }
            }
        }
        let folder_name = storage
            .user_storage_path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| invalid("Invalid local folder"))?
            .to_string();
        let profile_name = profiles
            .into_iter()
            .find(|p| p.folder_name == folder_name)
            .ok_or_else(|| invalid("Profile not indexed"))?
            .profile_name;
        let mut hashes = HashMap::new();
        let mut blob_map = HashMap::new();
        let mut put_blobs = HashMap::new();
        let mut sources = source_hashes.clone();
        sources.insert("seal.enc".into(), storage.get_item_hash("seal.enc")?);
        for (path, source_hash) in &sources {
            let name = blob_name(&key, path);
            blob_map.insert(name.clone(), path.clone());
            let reuse = previous.as_ref().filter(|p| {
                p.source_integrity.payload.item_hashes.get(path) == Some(source_hash)
                    && p.blob_map.get(&name) == Some(path)
            });
            if let Some(old) = reuse {
                hashes.insert(
                    path.clone(),
                    old.integrity.payload.item_hashes[path].clone(),
                );
                continue;
            }
            let item_path = storage.user_storage_path.join(path);
            let mut bytes = crate::storage::file_storage::read_file_bounded_if_exists(
                &item_path,
                crate::storage::file_storage::MAX_STORAGE_FILE_BYTES,
            )?
            .ok_or(StorageError::NotFound)?;
            if crypto::get_hash(&bytes) != *source_hash {
                return Err(invalid("Storage changed during backup"));
            }
            if path == "profile.enc" {
                bytes = repackage_profile_for_backup_with_slot(
                    &bytes,
                    &auth,
                    &protection,
                    secondary_slot.as_ref(),
                )?;
            }
            hashes.insert(path.clone(), crypto::get_hash(&bytes));
            put_blobs.insert(name, bytes);
        }
        let integrity = StorageIntegrityRecord::create_record(identity, seal, hashes)?;
        let payload = BackupManifestPayload {
            format_version: crate::models::backup::CURRENT_BACKUP_FORMAT_VERSION,
            profile_name,
            folder_name,
            seal: seal.clone(),
            seal_chain: seal_record.recent_seals,
            integrity,
            blob_map,
            source_integrity: StorageIntegrityRecord::create_record(identity, seal, sources)?,
        };
        validate(&payload, &key)?;
        let delete_blobs: Vec<_> = previous
            .iter()
            .flat_map(|p| p.blob_map.keys())
            .filter(|n| !payload.blob_map.contains_key(*n))
            .cloned()
            .collect();
        let header = EncryptedBackupManifest {
            format: "hmc-backup-manifest-v1".into(),
            protection_mode: mode.into(),
            kdf_salt: (mode == "backup_password").then(|| B64.encode(salt)),
            mnemonic_wrapped_envelope_key: if mode == "backup_password" {
                Some(B64.encode(encrypt(&recovery, &*key)?))
            } else {
                None
            },
            ciphertext: B64.encode(encrypt(&key, &serde_json::to_vec(&payload)?)?),
        };
        let encrypted_manifest_bytes = serde_json::to_vec(&header)?;
        let summary = BackupSummary {
            total_blobs: payload.blob_map.len(),
            changed_blobs: put_blobs.len(),
            deleted_blobs: delete_blobs.len(),
            upload_bytes: encrypted_manifest_bytes.len()
                + put_blobs.values().map(Vec::len).sum::<usize>(),
        };
        Ok(BackupDiff {
            encrypted_manifest_bytes,
            put_blobs,
            delete_blobs,
            summary,
        })
    }
    fn compare_manifest_against_unlocked_seal(
        &self,
        manifest: &BackupManifestPayload,
    ) -> Result<Option<crate::models::seal::SealSyncState>, Error> {
        if let AppState::Unlocked {
            storage, identity, ..
        } = &self.state
        {
            if identity.user_id == manifest.seal.payload.user_id {
                return Ok(storage
                    .load_seal(&AuthMethod::RecoveryIdentity(identity))?
                    .map(|s| s.compare_with_remote(&manifest.seal, &manifest.seal_chain)));
            }
        }
        Ok(None)
    }

    /// Decrypts and authenticates metadata before requesting blobs from the backup provider.
    pub fn inspect_backup(
        &self,
        bytes: &[u8],
        credentials: &BackupRestoreCredentials<'_>,
    ) -> Result<BackupInspectionReport, Error> {
        let key = credentials_key(bytes, credentials)?;
        let manifest = open_with_key(bytes, &key)?;
        let sync_state = self.compare_manifest_against_unlocked_seal(&manifest)?;
        Ok(BackupInspectionReport {
            manifest,
            sync_state,
        })
    }

    /// Decrypts a backup manifest (`MnemonicOnly` or mnemonic-wrapped `CustomBackupPassword`)
    /// using the currently unlocked wallet identity and compares its seal & linear seal chain
    /// against the local seal.
    pub fn inspect_mnemonic_backup_with_unlocked_identity(
        &self,
        bytes: &[u8],
        password: Option<&str>,
    ) -> Result<BackupInspectionReport, Error> {
        self.require_access_mode(AccessMode::DailyPay, password)?;
        let AppState::Unlocked { identity, .. } = &self.state else {
            return Err(Error::WalletLocked);
        };
        if bytes.len() > 4 * 1024 * 1024 {
            return Err(invalid("Backup manifest exceeds size limit"));
        }
        let header: EncryptedBackupManifest = serde_json::from_slice(bytes)?;
        validate_manifest_envelope_format(&header.format)?;
        let recovery = zeroize::Zeroizing::new(derive_backup_envelope_key_from_identity(identity));
        let key = unwrap_key_with_identity(&header, &recovery)?;
        let manifest = open_with_key(bytes, &key)?;
        if manifest.seal.payload.user_id != identity.user_id {
            return Err(invalid("Backup account mismatch"));
        }
        let sync_state = self.compare_manifest_against_unlocked_seal(&manifest)?;
        Ok(BackupInspectionReport {
            manifest,
            sync_state,
        })
    }
    fn verify_backup_payload_and_blobs(
        bytes: &[u8],
        blobs: &HashMap<String, Vec<u8>>,
        credentials: &BackupRestoreCredentials<'_>,
    ) -> Result<BackupManifestPayload, Error> {
        let key = credentials_key(bytes, credentials)?;
        let payload = open_with_key(bytes, &key)?;
        if blobs.len() != payload.blob_map.len() {
            return Err(invalid("Backup blob set does not match manifest"));
        }
        for (name, path) in &payload.blob_map {
            let data = blobs
                .get(name)
                .ok_or_else(|| invalid("Missing backup blob"))?;
            if data.len() > crate::storage::file_storage::MAX_STORAGE_FILE_BYTES {
                return Err(invalid("Backup blob exceeds maximum file size limit"));
            }
            if crypto::get_hash(data) != payload.integrity.payload.item_hashes[path] {
                return Err(invalid("Backup blob hash mismatch"));
            }
        }
        Ok(payload)
    }

    fn backup_stage_auth<'a>(credentials: &'a BackupRestoreCredentials<'a>) -> AuthMethod<'a> {
        match credentials {
            BackupRestoreCredentials::BackupPassword(p) => AuthMethod::Password(p),
            BackupRestoreCredentials::Mnemonic {
                phrase,
                passphrase,
                language,
                ..
            } => AuthMethod::Mnemonic(phrase, *passphrase, *language),
        }
    }

    fn is_same_identity_sibling_candidate(
        known: &FileStorage,
        identity: &UserIdentity,
    ) -> Result<bool, Error> {
        if !known.user_storage_path.exists() {
            return Ok(false);
        }
        match known.load_seal(&AuthMethod::RecoveryIdentity(identity)) {
            Ok(Some(record)) => Ok(record.seal.payload.user_id == identity.user_id),
            Ok(None) => Ok(true),
            Err(StorageError::AuthenticationFailed) => Ok(false),
            Err(_) => {
                if let Ok(Some(integrity)) = known.load_integrity()
                    && let Ok(canon) = crate::services::utils::to_canonical_json(&integrity.payload)
                    && let Ok(sig_bytes) = crate::services::crypto::decode_bs58_fixed::<64>(
                        &integrity.signature,
                        "integrity.signature",
                    )
                    && let Ok(sig) = ed25519_dalek::Signature::from_slice(&sig_bytes)
                {
                    let h = crypto::get_hash(canon.as_bytes());
                    return Ok(crypto::verify_ed25519_domain(
                        &identity.public_key,
                        crypto::SIG_DOMAIN_INTEGRITY,
                        h.as_bytes(),
                        &sig,
                    ));
                }
                Ok(false)
            }
        }
    }

    /// Scans all indexed profiles (including `restore_<uuid>`) for the same cryptographic
    /// identity AND cleans up unindexed, unlocked orphaned `restore_*` directories left behind
    /// by interrupted restores (`#9` / Law 4).
    ///
    /// Callers MUST invoke this under `.profiles.lock` (or re-verify under `.profiles.lock`
    /// before committing `profiles.json`) so orphan cleanup never races with an active restore.
    pub(super) fn find_same_identity_profiles_and_cleanup_orphans(
        &self,
        identity: &UserIdentity,
        exclude_folder: Option<&str>,
    ) -> Result<Vec<String>, Error> {
        let profiles = self.list_profiles()?;
        let indexed_folders: std::collections::HashSet<&str> =
            profiles.iter().map(|p| p.folder_name.as_str()).collect();

        // Clean up unindexed, unlocked orphaned `restore_*` directories (crashed post-rename
        // restores never committed to `profiles.json`), leaving active `*.restore_tmp` staging
        // directories and locked folders untouched.
        if let Ok(entries) = fs::read_dir(&self.base_storage_path) {
            for entry in entries.flatten() {
                let Ok(file_type) = entry.file_type() else {
                    continue;
                };
                if !file_type.is_dir() {
                    continue;
                }
                let name = entry.file_name();
                let Some(name_str) = name.to_str() else {
                    continue;
                };
                if exclude_folder == Some(name_str)
                    || indexed_folders.contains(name_str)
                    || !name_str.starts_with("restore_")
                    || name_str.ends_with(".restore_tmp")
                {
                    continue;
                }
                let orphan_path = entry.path();
                let orphan_storage = FileStorage::new(orphan_path.clone());
                if let Ok(guard) = WalletLockGuard::new(&orphan_storage) {
                    drop(guard);
                    let _ = fs::remove_dir_all(&orphan_path);
                }
            }
        }

        let mut matches = Vec::new();
        for p in &profiles {
            if p.folder_name.is_empty()
                || exclude_folder == Some(p.folder_name.as_str())
                || !p
                    .folder_name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
            {
                continue;
            }
            let sib_storage = FileStorage::new(self.base_storage_path.join(&p.folder_name));
            if Self::is_same_identity_sibling_candidate(&sib_storage, identity)? {
                matches.push(p.folder_name.clone());
            }
        }
        matches.sort();
        matches.dedup();
        Ok(matches)
    }

    /// Fail-closed login guard (`#10` / Law 4): rejects unlocking an older profile if another
    /// indexed profile for the same cryptographic identity already holds a valid, unlocked seal
    /// with strictly newer `(epoch, tx_nonce)` (closes any crash window between committing
    /// `profiles.json` and writing `SupersededByHandover` to sibling profiles).
    pub(super) fn assert_no_newer_same_identity_sibling(
        &self,
        current_folder: &str,
        identity: &UserIdentity,
        own_seal: &WalletSeal,
    ) -> Result<(), Error> {
        let profiles = self.list_profiles()?;
        let rec_auth = AuthMethod::RecoveryIdentity(identity);
        for p in profiles {
            if p.folder_name.is_empty()
                || p.folder_name == current_folder
                || !p
                    .folder_name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
            {
                continue;
            }
            let sib_storage = FileStorage::new(self.base_storage_path.join(&p.folder_name));
            if !sib_storage.user_storage_path.exists() {
                continue;
            }
            if let Ok(Some(sib_record)) = sib_storage.load_seal(&rec_auth)
                && sib_record.seal.payload.user_id == identity.user_id
                && (
                    sib_record.seal.payload.epoch,
                    sib_record.seal.payload.tx_nonce,
                ) > (own_seal.payload.epoch, own_seal.payload.tx_nonce)
                && matches!(
                    sib_record.seal.verify_integrity(
                        &identity.user_id,
                        &identity.user_id,
                        &sib_record.seal.payload.instance_id,
                    ),
                    Ok(SealValidationResult::Valid)
                )
            {
                return Err(Error::WalletSupersededByHandover {
                    target_epoch: sib_record.seal.payload.epoch,
                    is_seed_recovery: false,
                });
            }
        }
        Ok(())
    }

    /// Resets the local profile password using verified backup credentials (e.g. backup password
    /// when mnemonic retention is disabled), routing strictly through Core's `SameDeviceIntact`
    /// disk-state & seal-lock-preserving transaction (`M3`, `#5`, `#11`).
    #[allow(clippy::too_many_arguments)]
    pub fn reset_local_password_with_backup(
        &mut self,
        folder_name: &str,
        manifest_bytes: &[u8],
        blobs: &HashMap<String, Vec<u8>>,
        credentials: &BackupRestoreCredentials<'_>,
        new_password: &str,
        local_instance_id: String,
        expected_user_id: Option<&str>,
    ) -> Result<Option<crate::models::seal::SealLockReason>, Error> {
        let payload = Self::verify_backup_payload_and_blobs(manifest_bytes, blobs, credentials)?;
        let stage_path = self
            .base_storage_path
            .join(format!(".pw_reset_tmp_{}", uuid::Uuid::new_v4().simple()));
        let stage_dir = TempStagingDir::create(stage_path)?;
        let stage_storage = FileStorage::new(stage_dir.path().clone());
        for (name, path) in &payload.blob_map {
            stage_storage.write_atomic(path, &blobs[name])?;
        }
        let auth = Self::backup_stage_auth(credentials);
        verify_raw_state(&stage_storage, &auth, &payload.seal)?;
        let (_, mut recovery_identity) = Wallet::load(&stage_storage, &auth, String::new())?;
        if recovery_identity.user_id != payload.seal.payload.user_id {
            recovery_identity.clear_mnemonic_cache();
            return Err(invalid("Restored backup identity mismatch"));
        }
        drop(stage_dir);

        let res = self.recover_wallet_and_set_new_password_with_auth_inner(
            folder_name,
            &AuthMethod::RecoveryIdentity(&recovery_identity),
            new_password,
            local_instance_id,
            true,
            expected_user_id,
        );
        recovery_identity.clear_mnemonic_cache();
        res
    }

    /// Verifies all bytes before staging, binds a new epoch, and activates a fresh local profile.
    /// Existing profiles are preserved; restored copies receive a fresh anonymous folder.
    pub fn restore_backup(
        &mut self,
        bytes: &[u8],
        blobs: &HashMap<String, Vec<u8>>,
        credentials: BackupRestoreCredentials<'_>,
        new_local_password: &str,
        local_instance_id: String,
    ) -> Result<RestoreOutcome, Error> {
        self.restore_backup_inner(
            bytes,
            blobs,
            credentials,
            new_local_password,
            local_instance_id,
            None,
        )
    }

    /// Restores a verified backup with explicit device takeover semantics when
    /// `takeover_remote_epoch` is `Some(remote_epoch)`: starts a genesis-rooted takeover epoch
    /// strictly above `max(last_known_seal.epoch, remote_epoch)` so remote Postbox/HMNN servers
    /// supersede any older or forked device state.
    pub fn restore_backup_with_takeover(
        &mut self,
        bytes: &[u8],
        blobs: &HashMap<String, Vec<u8>>,
        credentials: BackupRestoreCredentials<'_>,
        new_local_password: &str,
        local_instance_id: String,
        takeover_remote_epoch: Option<u32>,
    ) -> Result<RestoreOutcome, Error> {
        self.restore_backup_inner(
            bytes,
            blobs,
            credentials,
            new_local_password,
            local_instance_id,
            takeover_remote_epoch,
        )
    }

    fn restore_backup_inner(
        &mut self,
        bytes: &[u8],
        blobs: &HashMap<String, Vec<u8>>,
        credentials: BackupRestoreCredentials<'_>,
        new_local_password: &str,
        local_instance_id: String,
        takeover_remote_epoch: Option<u32>,
    ) -> Result<RestoreOutcome, Error> {
        if new_local_password.is_empty() {
            return Err(StorageError::EmptyPassword.into());
        }
        if local_instance_id.is_empty() {
            return Err(invalid("A device instance ID is required"));
        }
        let payload = Self::verify_backup_payload_and_blobs(bytes, blobs, &credentials)?;
        let folder_name = format!("restore_{}", uuid::Uuid::new_v4().simple());
        let staging_path = self
            .base_storage_path
            .join(format!("{}.restore_tmp", folder_name));
        let _staging_guard = TempStagingDir::create(staging_path.clone())?;
        let stage_storage = FileStorage::new(staging_path.clone());

        let mut staged_pre_bytes = 0usize;
        for (name, path) in &payload.blob_map {
            let blob_data = &blobs[name];
            staged_pre_bytes = staged_pre_bytes.saturating_add(blob_data.len());
            stage_storage.write_atomic(path, blob_data)?;
        }
        let mut storage = FileStorage::new(staging_path.clone());
        let auth = Self::backup_stage_auth(&credentials);
        verify_raw_state(&storage, &auth, &payload.seal)?;
        let (mut wallet, identity): (Wallet, UserIdentity) =
            Wallet::load(&storage, &auth, local_instance_id.clone())?;
        if identity.user_id != payload.seal.payload.user_id {
            return Err(invalid("Restored identity mismatch"));
        }
        let stored = storage
            .load_seal(&auth)?
            .ok_or_else(|| invalid("Missing restored seal"))?;
        if stored.seal != payload.seal {
            return Err(invalid("Restored seal mismatch"));
        }

        // Acquire sorted WalletLockGuards on all same-identity sibling profiles BEFORE scanning
        // max epochs/nonces or staging final seals so no sibling can commit in parallel.
        let sibling_folders = self.with_profiles_index_lock(|| {
            self.find_same_identity_profiles_and_cleanup_orphans(&identity, Some(&folder_name))
        })?;
        let locked_sibling_names: std::collections::HashSet<String> =
            sibling_folders.iter().cloned().collect();

        let rec_auth = AuthMethod::RecoveryIdentity(&identity);
        let mut locked_siblings = Vec::with_capacity(sibling_folders.len());
        for sib_folder in sibling_folders {
            let sib_storage = FileStorage::new(self.base_storage_path.join(&sib_folder));
            let sib_guard = WalletLockGuard::new(&sib_storage)?;
            if let Err(err) = sib_storage.recover_wallet_transaction(&rec_auth) {
                if matches!(err, StorageError::AuthenticationFailed) {
                    return Err(err.into());
                }
                log::warn!(
                    "[BackupRestore] Tolerating corrupt transaction journal in same-identity sibling '{}': {err}",
                    sib_folder
                );
            }
            locked_siblings.push((sib_storage, sib_guard));
        }

        // #3: Read newer monotone facts (seal epochs, own_fingerprints, proof_store, witness_proof_store,
        // l2_anchor_manifests) from same-identity siblings BEFORE prepare_for_recovery_restore / save / seal.
        let mut last_known_seal = payload.seal.clone();
        let mut last_known_chain = payload.seal_chain.clone();
        for (sib_storage, _) in &locked_siblings {
            let mut sib_is_newer = false;
            match sib_storage.load_seal(&rec_auth) {
                Ok(Some(record)) => {
                    if record.seal.payload.user_id == identity.user_id
                        && (record.seal.payload.epoch, record.seal.payload.tx_nonce)
                            > (payload.seal.payload.epoch, payload.seal.payload.tx_nonce)
                    {
                        match record.seal.verify_integrity(
                            &identity.user_id,
                            &identity.user_id,
                            &record.seal.payload.instance_id,
                        ) {
                            Ok(SealValidationResult::Valid) => {
                                sib_is_newer = true;
                                if (record.seal.payload.epoch, record.seal.payload.tx_nonce)
                                    > (
                                        last_known_seal.payload.epoch,
                                        last_known_seal.payload.tx_nonce,
                                    )
                                {
                                    last_known_seal = record.seal;
                                    last_known_chain = record.recent_seals;
                                }
                            }
                            Ok(other) => {
                                log::warn!(
                                    "[BackupRestore] Ignoring non-valid seal ({other:?}) in same-identity sibling"
                                );
                            }
                            Err(err) => {
                                log::warn!(
                                    "[BackupRestore] Tolerating unverifiable seal in same-identity sibling: {err}"
                                );
                            }
                        }
                    }
                }
                Ok(None) => {}
                Err(StorageError::AuthenticationFailed) => {
                    return Err(StorageError::AuthenticationFailed.into());
                }
                Err(err) => {
                    log::warn!(
                        "[BackupRestore] Tolerating corrupt seal in same-identity sibling: {err}"
                    );
                }
            }

            match sib_storage.load_own_fingerprints(&rec_auth) {
                Ok(sib_fps) => {
                    for (tag, fps) in sib_fps.history {
                        let entry = wallet.own_fingerprints.history.entry(tag).or_default();
                        for fp in fps {
                            if crate::services::conflict_manager::verify_fingerprint_signature(&fp)
                                && !entry.iter().any(|e| {
                                    crate::services::conflict_manager::same_spend_evidence(e, &fp)
                                })
                            {
                                entry.push(fp);
                            }
                        }
                        crate::services::conflict_manager::sort_and_dedup_fingerprints(entry);
                    }
                }
                Err(StorageError::AuthenticationFailed) | Err(StorageError::NotFound) => {}
                Err(err) => {
                    log::warn!(
                        "[BackupRestore] Tolerating corrupt own_fingerprints in sibling: {err}"
                    );
                }
            }

            match sib_storage.load_proofs(&rec_auth) {
                Ok(sib_proofs) => {
                    for (_, sib_entry) in sib_proofs.proofs {
                        let proof_id = sib_entry.proof.proof_id.clone();
                        let sib_override = sib_entry.local_override;
                        let sib_note = sib_entry.local_note.clone();
                        if let Err(err) =
                            wallet.insert_or_merge_local_proof(sib_entry, Some(&identity))
                        {
                            log::warn!(
                                "[BackupRestore] Tolerating unmergeable proof '{}' in sibling: {:?}",
                                proof_id,
                                err
                            );
                            continue;
                        }
                        if sib_is_newer
                            && sib_override
                            && let Some(merged_entry) = wallet.proof_store.proofs.get_mut(&proof_id)
                        {
                            merged_entry.local_override = true;
                            if sib_note.is_some() {
                                merged_entry.local_note = sib_note;
                            }
                        }
                    }
                }
                Err(StorageError::AuthenticationFailed) | Err(StorageError::NotFound) => {}
                Err(err) => {
                    log::warn!("[BackupRestore] Tolerating corrupt proof_store in sibling: {err}");
                }
            }

            match sib_storage.load_witness_proofs(&rec_auth) {
                Ok(sib_witness) => {
                    for proof in sib_witness.entries {
                        let _ = wallet.witness_proof_store.insert_live_witness(proof);
                    }
                }
                Err(StorageError::AuthenticationFailed) | Err(StorageError::NotFound) => {}
                Err(err) => {
                    log::warn!(
                        "[BackupRestore] Tolerating corrupt witness_proof_store in sibling: {err}"
                    );
                }
            }

            match sib_storage.load_profile_only(&rec_auth) {
                Ok(sib_profile) if sib_profile.user_id == identity.user_id => {
                    for (anchor_hex, sib_manifest) in sib_profile.l2_anchor_manifests {
                        if let Ok(anchor_id) =
                            humoco_proto::types::decode_hex_fixed::<32>(&anchor_hex)
                        {
                            let existing = wallet.profile.l2_anchor_manifests.get(&anchor_hex);
                            match humoco_proto::AnchorManifest::merge_verified_locators(
                                &anchor_id,
                                existing,
                                Some(&sib_manifest),
                            ) {
                                Ok(Some(merged)) => {
                                    wallet
                                        .profile
                                        .l2_anchor_manifests
                                        .insert(anchor_hex, merged);
                                }
                                Ok(None) => {}
                                Err(err) => {
                                    log::warn!(
                                        "[BackupRestore] Ignoring incompatible manifest '{}' in sibling: {err}",
                                        anchor_hex
                                    );
                                }
                            }
                        }
                    }
                }
                Ok(_) | Err(StorageError::AuthenticationFailed) | Err(StorageError::NotFound) => {}
                Err(err) => {
                    log::warn!("[BackupRestore] Tolerating corrupt profile in sibling: {err}");
                }
            }
        }

        let mut voucher_ids_to_check = wallet.prepare_for_recovery_restore();
        let pending_ids: Vec<String> = wallet
            .voucher_store
            .vouchers
            .iter()
            .filter_map(|(id, inst)| {
                matches!(
                    inst.status,
                    crate::wallet::instance::VoucherStatus::PendingReconciliation { .. }
                )
                .then_some(id.clone())
            })
            .collect();
        let mut locally_reconciled_spent_count = 0usize;
        for id in pending_ids {
            let spent_found = {
                let voucher = &wallet.voucher_store.vouchers[&id].voucher;
                match wallet.find_verified_own_spend_fingerprint(voucher, &identity) {
                    Ok(ev) => ev.map(|(_, fp)| (fp, voucher.valid_until.clone())),
                    Err(err) => {
                        log::warn!(
                            "restore_backup: skipping own-spend seed check for voucher {id}: {err}"
                        );
                        None
                    }
                }
            };
            if let Some((fp, valid_until)) = spent_found {
                wallet.record_promoted_own_spend(fp, Some(&valid_until));
                wallet.update_voucher_status(&id, crate::wallet::instance::VoucherStatus::Archived);
                voucher_ids_to_check.retain(|v_id| v_id != &id);
                locally_reconciled_spent_count += 1;
            } else if wallet
                .quarantine_on_upstream_conflict(
                    &id,
                    "Upstream double-spend conflict during backup restore",
                    &identity,
                )
                .is_some()
            {
                voucher_ids_to_check.retain(|v_id| v_id != &id);
                locally_reconciled_spent_count += 1;
            }
        }
        wallet.save(&mut storage, &identity, &auth)?;
        storage.reset_password(&identity, new_local_password)?;
        let last_known_hash = last_known_seal.compute_hash()?;
        let takeover_min_next_epoch = match takeover_remote_epoch {
            Some(remote_ep) => {
                let next_ep = last_known_seal
                    .payload
                    .epoch
                    .max(remote_ep)
                    .checked_add(1)
                    .ok_or_else(|| {
                        Error::Storage(StorageError::IntegrityViolation(
                            "WalletSeal epoch overflow during restore takeover".to_string(),
                        ))
                    })?;
                Some(next_ep)
            }
            None => None,
        };
        let recovered_seal =
            crate::storage::seal_service::SealService::persist_recovered_epoch_seal(
                &mut storage,
                &identity,
                &AuthMethod::Password(new_local_password),
                &wallet,
                crate::storage::seal_service::EpochRecoveryParams {
                    previous_seal: Some(&last_known_seal),
                    initial_tx_nonce: 0,
                    recent_seals: last_known_chain,
                    pinned_backup_hashes: vec![payload.seal.compute_hash()?, last_known_hash],
                    write_integrity: true,
                    min_next_epoch: takeover_min_next_epoch,
                    reset_chain_root: takeover_remote_epoch.is_some(),
                },
            )?;
        storage.verify_scope_snapshot_budget(
            &crate::storage::wallet_transaction::TransactionScope::FullWallet {
                event_months: std::collections::BTreeSet::new(),
                companion_writes: Vec::new(),
                companion_deletes: Vec::new(),
            },
            crate::storage::wallet_transaction::BudgetMode::Recovery,
            (staged_pre_bytes, staged_pre_bytes),
        )?;

        // Validate the staged wallet with the same checks as normal login before activation.
        let mut probe = AppService::new(&self.base_storage_path)?;
        probe.login(
            staging_path.file_name().unwrap().to_str().unwrap(),
            new_local_password,
            false,
            local_instance_id.clone(),
        )?;
        probe.logout();
        let target = self.base_storage_path.join(&folder_name);
        stage_storage.sync_directory(&staging_path)?;
        // #10 + #12 (Law 4): Single Commit Point — move staged folder into final target, validate
        // candidate via login, and atomically commit `profiles.json` together under `.profiles.lock`
        // so concurrent orphan cleanup cannot delete `target` before it is indexed.
        let candidate = match self.with_profiles_index_lock(|| -> Result<AppService, Error> {
            let current_same_id = self
                .find_same_identity_profiles_and_cleanup_orphans(&identity, Some(&folder_name))?;
            if current_same_id
                .iter()
                .any(|f| !locked_sibling_names.contains(f))
            {
                return Err(Error::Storage(StorageError::StateConflict(
                    "Concurrent same-identity profile appeared during restore commit".to_string(),
                )));
            }

            fs::rename(&staging_path, &target)?;
            stage_storage.sync_directory(&self.base_storage_path)?;
            let mut candidate = AppService::new(&self.base_storage_path)?;
            let activation_res = (|| -> Result<(), Error> {
                candidate.login(&folder_name, new_local_password, false, local_instance_id)?;
                let mut profiles = self.list_profiles()?;
                let mut target_name = payload.profile_name.clone();
                if profiles.iter().any(|p| p.profile_name == target_name) {
                    let mut disambiguated = format!("{} (Restored)", payload.profile_name);
                    let mut counter = 2;
                    while profiles.iter().any(|p| p.profile_name == disambiguated) {
                        disambiguated = format!("{} (Restored {})", payload.profile_name, counter);
                        counter += 1;
                    }
                    target_name = disambiguated;
                }
                profiles.push(ProfileInfo {
                    profile_name: target_name,
                    folder_name: folder_name.clone(),
                });
                let index_storage = FileStorage::new(self.base_storage_path.clone());
                index_storage
                    .write_atomic("profiles.json", &serde_json::to_vec_pretty(&profiles)?)?;
                Ok(())
            })();
            if let Err(err) = activation_res {
                candidate.logout();
                let _ = fs::remove_dir_all(&target);
                return Err(err);
            }
            Ok(candidate)
        }) {
            Ok(candidate) => candidate,
            Err(err) => {
                if staging_path.exists() {
                    let _ = fs::remove_dir_all(&staging_path);
                }
                return Err(err);
            }
        };
        let mut candidate = candidate;

        // Post-commit sibling handover lockdown: `profiles.json` has already durably committed
        // the higher-epoch restored profile (and `AppService::login` independently enforces
        // fail-closed `assert_no_newer_same_identity_sibling` even if a crash interrupts here).
        let detected_at = crate::services::utils::get_current_timestamp();
        for (sib_storage, _) in &mut locked_siblings {
            if let Ok(Some(mut sib_record)) = sib_storage.load_seal(&rec_auth)
                && sib_record.seal.payload.user_id == identity.user_id
            {
                let next_reason = crate::models::seal::SealLockReason::escalate(
                    sib_record.lock_reason.clone(),
                    crate::models::seal::SealLockReason::SupersededByHandover {
                        target_epoch: recovered_seal.payload.epoch,
                        is_seed_recovery: false,
                        detected_at: detected_at.clone(),
                    },
                );
                if sib_record.lock_reason.as_ref() != Some(&next_reason) {
                    sib_record.lock_reason = Some(next_reason);
                    if sib_storage.save_seal(&rec_auth, &sib_record).is_ok() {
                        let _ = sib_storage.wipe_secondary_auth_slot();
                        if let Ok(sib_gen) = sib_storage.read_generation() {
                            let _ = sib_storage.advance_generation(sib_gen);
                        }
                    }
                } else {
                    let _ = sib_storage.wipe_secondary_auth_slot();
                }
            }
        }

        // Post-commit activation is infallible (never delete `target` after `profiles.json` commits).
        self.logout();
        self.state = std::mem::replace(&mut candidate.state, AppState::Locked);
        drop(locked_siblings);
        Ok(RestoreOutcome {
            folder_name,
            voucher_ids_to_check,
            locally_reconciled_spent_count,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::seal::SealSyncState;
    const PHRASE: &str = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
    fn setup() -> (tempfile::TempDir, AppService) {
        let dir = tempfile::tempdir().unwrap();
        let mut app = AppService::new(dir.path()).unwrap();
        app.create_profile(
            "Backup test",
            PHRASE,
            None,
            "1234",
            crate::MnemonicLanguage::English,
            "device-a".into(),
            true,
            crate::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
        (dir, app)
    }
    fn mnemonic() -> BackupRestoreCredentials<'static> {
        BackupRestoreCredentials::Mnemonic {
            phrase: PHRASE,
            passphrase: None,
            language: crate::MnemonicLanguage::English,
        }
    }
    #[test]
    fn mnemonic_backup_excludes_local_password_and_restores() {
        let (_dir, mut app) = setup();
        let folder = app.list_profiles().unwrap()[0].folder_name.clone();
        let local_profile =
            fs::read(app.base_storage_path.join(&folder).join("profile.enc")).unwrap();
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        // Invariant: MnemonicOnly backup rejects backup-password credentials via AuthenticationFailed.
        assert!(matches!(
            app.inspect_backup(
                &backup.encrypted_manifest_bytes,
                &BackupRestoreCredentials::BackupPassword("1234")
            ),
            Err(Error::Storage(StorageError::AuthenticationFailed))
        ));
        let inspection = app
            .inspect_backup(&backup.encrypted_manifest_bytes, &mnemonic())
            .unwrap();
        let profile_blob = inspection
            .manifest
            .blob_map
            .iter()
            .find(|(_, p)| *p == "profile.enc")
            .unwrap()
            .0;
        let container = serde_json::from_slice(&backup.put_blobs[profile_blob]).unwrap();
        assert!(matches!(
            get_file_key(&AuthMethod::Password("1234"), &container),
            Err(StorageError::AuthenticationFailed)
        ));
        assert_eq!(
            local_profile,
            fs::read(app.base_storage_path.join(folder).join("profile.enc")).unwrap()
        );
        let target = tempfile::tempdir().unwrap();
        let mut restored = AppService::new(target.path()).unwrap();
        let result = restored
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "new-password",
                "device-b".into(),
            )
            .unwrap();
        assert!(result.voucher_ids_to_check.is_empty());
        assert_eq!(
            restored.check_integrity(Some("new-password")).unwrap(),
            IntegrityReport::Valid
        );
        restored.logout();
        restored
            .login(
                &result.folder_name,
                "new-password",
                false,
                "device-b".into(),
            )
            .unwrap();
    }
    #[test]
    fn custom_password_supports_both_recovery_routes_and_noop_diff() {
        let (_dir, mut app) = setup();
        let backup = app
            .create_differential_backup(
                None,
                BackupProtection::CustomBackupPassword("Strong cloud password!99"),
                Some("1234"),
            )
            .unwrap();
        for credentials in [
            mnemonic(),
            BackupRestoreCredentials::BackupPassword("Strong cloud password!99"),
        ] {
            app.inspect_backup(&backup.encrypted_manifest_bytes, &credentials)
                .unwrap();
            let target = tempfile::tempdir().unwrap();
            AppService::new(target.path())
                .unwrap()
                .restore_backup(
                    &backup.encrypted_manifest_bytes,
                    &backup.put_blobs,
                    credentials,
                    "new-local",
                    "device-c".into(),
                )
                .unwrap();
        }
        // Invariant: Wrong backup password fails authentication (never opens manifest).
        assert!(matches!(
            app.inspect_backup(
                &backup.encrypted_manifest_bytes,
                &BackupRestoreCredentials::BackupPassword("1234")
            ),
            Err(Error::Storage(StorageError::AuthenticationFailed))
        ));
        let next = app
            .create_differential_backup(
                Some(&backup.encrypted_manifest_bytes),
                BackupProtection::CustomBackupPassword("Strong cloud password!99"),
                Some("1234"),
            )
            .unwrap();
        assert!(next.put_blobs.is_empty());
        assert!(next.delete_blobs.is_empty());
    }
    #[test]
    fn tampered_blob_and_authenticated_traversal_are_rejected_before_staging() {
        let (_dir, mut app) = setup();
        let mut backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let target = tempfile::tempdir().unwrap();
        let mut restored = AppService::new(target.path()).unwrap();
        // Invariant: Tampered blob and path-traversal inventory must fail IntegrityViolation before staging.
        backup.put_blobs.values_mut().next().unwrap()[0] ^= 1;
        assert!(matches!(
            restored.restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "new",
                "device-b".into()
            ),
            Err(Error::Storage(StorageError::IntegrityViolation(ref msg)))
                if msg.contains("Backup blob hash mismatch")
        ));
        assert_eq!(fs::read_dir(target.path()).unwrap().count(), 0);
        let key = credentials_key(&backup.encrypted_manifest_bytes, &mnemonic()).unwrap();
        let mut payload = open_with_key(&backup.encrypted_manifest_bytes, &key).unwrap();
        payload
            .blob_map
            .insert(blob_name(&key, "../outside.enc"), "../outside.enc".into());
        let mut header: EncryptedBackupManifest =
            serde_json::from_slice(&backup.encrypted_manifest_bytes).unwrap();
        header.ciphertext =
            B64.encode(encrypt(&key, &serde_json::to_vec(&payload).unwrap()).unwrap());
        assert!(matches!(
            restored.inspect_backup(&serde_json::to_vec(&header).unwrap(), &mnemonic()),
            Err(Error::Storage(StorageError::IntegrityViolation(ref msg)))
                if msg.contains("Invalid backup path")
        ));
        assert_eq!(fs::read_dir(target.path()).unwrap().count(), 0);
    }
    #[test]
    fn differential_inventory_reuses_unchanged_files_and_deletes_removed_blobs() {
        let (_dir, mut app) = setup();
        app.save_blob(
            crate::StorageTier::Sealed,
            "backup-test",
            b"one",
            Some("1234"),
        )
        .unwrap();
        let first = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let old = app
            .inspect_backup(&first.encrypted_manifest_bytes, &mnemonic())
            .unwrap()
            .manifest;
        app.delete_blob(crate::StorageTier::Sealed, "backup-test", Some("1234"))
            .unwrap();
        let next = app
            .create_differential_backup(
                Some(&first.encrypted_manifest_bytes),
                BackupProtection::MnemonicOnly,
                Some("1234"),
            )
            .unwrap();
        // Only seal.enc changed after delete_blob(Sealed); all 7 L1 core files stayed byte-identical.
        assert_eq!(next.put_blobs.len(), 1);
        let seal_blob_id = next.put_blobs.keys().next().unwrap().clone();
        assert_eq!(next.summary.changed_blobs, 1);
        assert_eq!(
            next.delete_blobs,
            vec![
                old.blob_map
                    .iter()
                    .find(|(_, p)| *p == "generic_backup-test.enc")
                    .unwrap()
                    .0
                    .clone()
            ]
        );
        // Verify the only uploaded blob is indeed seal.enc
        let next_manifest = app
            .inspect_backup(&next.encrypted_manifest_bytes, &mnemonic())
            .unwrap()
            .manifest;
        assert_eq!(
            next_manifest
                .blob_map
                .get(&seal_blob_id)
                .map(String::as_str),
            Some("seal.enc")
        );
    }
    #[test]
    fn old_backup_restores_queries_and_reconciles_spent_voucher() {
        let (_dir, mut app) = setup();
        let owner_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let standard_str = crate::test_utils::generate_signed_standard_toml(
            "voucher_standards/freetaler_v1/standard.toml",
        );
        app.create_new_voucher(
            &standard_str,
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(owner_id),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "100".into(),
                    ..Default::default()
                },
                non_redeemable_test_voucher: true,
                layer2_anchor: Some([0xAB; 32]),
                ..Default::default()
            },
            Some("1234"),
        )
        .unwrap();
        let id = app
            .with_wallet_and_identity(|w, ident| w.list_vouchers(ident, None, None, None))
            .unwrap()[0]
            .local_instance_id
            .clone();
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        app.reconcile_rollback_with_diagnostics(std::slice::from_ref(&id), Some(42), Some("1234"))
            .unwrap();
        let target = tempfile::tempdir().unwrap();
        let mut restored = AppService::new(target.path()).unwrap();
        let outcome = restored
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "new",
                "device-b".into(),
            )
            .unwrap();
        assert!(outcome.voucher_ids_to_check.contains(&id));
        assert_eq!(outcome.locally_reconciled_spent_count, 0);
        let report = restored
            .reconcile_rollback_with_diagnostics(std::slice::from_ref(&id), Some(42), Some("new"))
            .unwrap();
        assert!(report.archived_voucher_ids.contains(&id));
        assert_eq!(report.new_tx_nonce, 42);
        assert_eq!(
            restored
                .with_wallet(|w| w.voucher_store.vouchers[&id].status.clone())
                .unwrap(),
            crate::wallet::instance::VoucherStatus::Archived
        );
        assert_eq!(
            restored.check_integrity(Some("new")).unwrap(),
            IntegrityReport::Valid
        );
    }

    #[test]
    fn device_state_and_cache_are_isolated_from_seal_integrity_and_backups() {
        let (_dir, mut app) = setup();
        let before_nonce = match &app.state {
            AppState::Unlocked { storage, .. } => {
                storage
                    .load_seal(&AuthMethod::Password("1234"))
                    .unwrap()
                    .unwrap()
                    .seal
                    .payload
                    .tx_nonce
            }
            _ => panic!("expected unlocked"),
        };

        app.save_blob(
            crate::StorageTier::DeviceState,
            "sync_meta",
            br#"{"seq":7}"#,
            Some("1234"),
        )
        .unwrap();
        app.save_blob(
            crate::StorageTier::Cache,
            "market_card_store",
            br#"{"cards":{}}"#,
            Some("1234"),
        )
        .unwrap();
        let loaded = app
            .load_blob(crate::StorageTier::DeviceState, "sync_meta", Some("1234"))
            .unwrap();
        assert_eq!(loaded, br#"{"seq":7}"#);

        let after_nonce = match &app.state {
            AppState::Unlocked { storage, .. } => {
                storage
                    .load_seal(&AuthMethod::Password("1234"))
                    .unwrap()
                    .unwrap()
                    .seal
                    .payload
                    .tx_nonce
            }
            _ => panic!("expected unlocked"),
        };
        assert_eq!(
            before_nonce, after_nonce,
            "DeviceState/Cache writes must not increment WalletSeal tx_nonce"
        );
        assert_eq!(
            app.check_integrity(Some("1234")).unwrap(),
            IntegrityReport::Valid
        );

        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let report = app
            .inspect_mnemonic_backup_with_unlocked_identity(
                &backup.encrypted_manifest_bytes,
                Some("1234"),
            )
            .unwrap();
        assert_eq!(
            report.sync_state,
            Some(crate::models::seal::SealSyncState::Synchronized)
        );
        assert!(
            !report
                .manifest
                .blob_map
                .values()
                .any(|p| p.contains("sync_meta") || p.contains("market_card_store")),
            "DeviceState and Cache must never be exported inside backups"
        );
    }

    #[test]
    fn commit_companion_only_preserves_l1_core_hashes_and_minimizes_differential_backup() {
        let (_dir, mut app) = setup();
        let folder = app.list_profiles().unwrap()[0].folder_name.clone();
        let base_backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();

        let l1_files = [
            "profile.enc",
            "vouchers.enc",
            "bundles.meta.enc",
            "known_fingerprints.enc",
            "own_fingerprints.enc",
            "proofs.enc",
        ];
        let hash_l1 = |folder_path: &std::path::Path| -> Vec<Option<String>> {
            l1_files
                .iter()
                .map(|name| {
                    let p = folder_path.join(name);
                    fs::read(p).ok().map(|bytes| crypto::get_hash(&bytes))
                })
                .collect()
        };
        let profile_dir = app.base_storage_path.join(&folder);
        let hashes_before = hash_l1(&profile_dir);

        app.save_blob(
            crate::StorageTier::Sealed,
            "address_book",
            br#"{"contacts":{"a":"b"}}"#,
            Some("1234"),
        )
        .unwrap();

        let hashes_after = hash_l1(&profile_dir);
        assert_eq!(
            hashes_before, hashes_after,
            "CommitCompanionOnly must keep all 7 L1 core files byte-identical"
        );

        let diff = app
            .create_differential_backup(
                Some(&base_backup.encrypted_manifest_bytes),
                BackupProtection::MnemonicOnly,
                Some("1234"),
            )
            .unwrap();
        let manifest = app
            .inspect_backup(&diff.encrypted_manifest_bytes, &mnemonic())
            .unwrap()
            .manifest;
        let uploaded_paths: std::collections::BTreeSet<&str> = diff
            .put_blobs
            .keys()
            .map(|blob| manifest.blob_map[blob].as_str())
            .collect();
        assert_eq!(
            uploaded_paths,
            std::collections::BTreeSet::from(["generic_address_book.enc", "seal.enc"]),
            "differential backup after CommitCompanionOnly must upload only changed companion + seal.enc"
        );
    }

    fn copy_dir_recursive(src: &std::path::Path, dst: &std::path::Path) {
        fs::create_dir_all(dst).unwrap();
        for entry in fs::read_dir(src).unwrap() {
            let entry = entry.unwrap();
            let ty = entry.file_type().unwrap();
            let to = dst.join(entry.file_name());
            if ty.is_dir() {
                copy_dir_recursive(&entry.path(), &to);
            } else {
                fs::copy(entry.path(), to).unwrap();
            }
        }
    }

    #[test]
    fn inspect_mnemonic_backup_with_unlocked_identity_detects_multistep_progress() {
        let (dir, mut app) = setup();
        let folder = app.list_profiles().unwrap()[0].folder_name.clone();
        let initial_backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();

        // Snapshot disk state before advancing `app`
        let stale_copy_dir = tempfile::tempdir().unwrap();
        copy_dir_recursive(dir.path(), stale_copy_dir.path());

        // Advance `app` by 4 steps -> gap > 1
        for i in 0..4 {
            app.save_blob(
                crate::StorageTier::Sealed,
                &format!("step_{i}"),
                b"v",
                Some("1234"),
            )
            .unwrap();
        }
        let newer_backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        assert_eq!(
            app.inspect_mnemonic_backup_with_unlocked_identity(
                &initial_backup.encrypted_manifest_bytes,
                Some("1234"),
            )
            .unwrap()
            .sync_state,
            Some(crate::models::seal::SealSyncState::LocalIsNewer)
        );

        // Stale copy (same chain, 4 steps behind) inspects newer_backup -> RemoteIsNewer
        let mut stale_app = AppService::new(stale_copy_dir.path()).unwrap();
        stale_app
            .login(&folder, "1234", false, "device-a".into())
            .unwrap();
        assert_eq!(
            stale_app
                .inspect_mnemonic_backup_with_unlocked_identity(
                    &newer_backup.encrypted_manifest_bytes,
                    Some("1234"),
                )
                .unwrap()
                .sync_state,
            Some(crate::models::seal::SealSyncState::RemoteIsNewer)
        );

        // Divergent mutation on stale copy -> ForkDetected
        stale_app
            .save_blob(
                crate::StorageTier::Sealed,
                "fork_step",
                b"diverge",
                Some("1234"),
            )
            .unwrap();
        assert_eq!(
            stale_app
                .inspect_mnemonic_backup_with_unlocked_identity(
                    &newer_backup.encrypted_manifest_bytes,
                    Some("1234"),
                )
                .unwrap()
                .sync_state,
            Some(crate::models::seal::SealSyncState::ForkDetected)
        );
    }

    #[test]
    fn backup_validate_rejects_future_format_version_with_typed_error() {
        // Invariant: backups or integrity payloads produced by a newer schema version fail with
        // `Error::UnsupportedFutureFormat` instead of generic corruption errors, while version 0
        // remains rejected as invalid format and version 1 passes.
        let (_dir, mut app) = setup();
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let key = credentials_key(&backup.encrypted_manifest_bytes, &mnemonic()).unwrap();
        let valid_payload = open_with_key(&backup.encrypted_manifest_bytes, &key).unwrap();
        assert!(validate(&valid_payload, &key).is_ok());

        let mut future_backup = valid_payload.clone();
        future_backup.format_version = 2;
        assert!(matches!(
            validate(&future_backup, &key),
            Err(Error::UnsupportedFutureFormat {
                ref component,
                found: 2,
                max_supported: 1,
            }) if component == "backup"
        ));

        let mut future_integrity = valid_payload.clone();
        future_integrity.integrity.payload.version = 2;
        assert!(matches!(
            validate(&future_integrity, &key),
            Err(Error::UnsupportedFutureFormat {
                ref component,
                found: 2,
                max_supported: 1,
            }) if component == "storage_integrity"
        ));

        let mut zero_backup = valid_payload;
        zero_backup.format_version = 0;
        assert!(matches!(
            validate(&zero_backup, &key),
            Err(Error::Storage(StorageError::IntegrityViolation(_)))
        ));
    }

    #[test]
    fn restore_backup_cleans_up_orphan_dir_when_profiles_index_update_fails() {
        let (dir, mut app) = setup();
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let profiles_before: Vec<(String, String)> = app
            .list_profiles()
            .unwrap()
            .into_iter()
            .map(|p| (p.profile_name, p.folder_name))
            .collect();
        let entries_before: std::collections::HashSet<_> = fs::read_dir(dir.path())
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();

        crate::storage::file_storage::inject_write_fault_once("profiles.json");
        let err = app
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "newpw123",
                "device-b".into(),
            )
            .expect_err("injected profiles.json write failure must fail restore_backup");
        assert!(matches!(err, Error::Storage(StorageError::Io(_))));

        // Ensure profiles.json was untouched and no orphan restore_<uuid> directory remains.
        let profiles_after: Vec<(String, String)> = app
            .list_profiles()
            .unwrap()
            .into_iter()
            .map(|p| (p.profile_name, p.folder_name))
            .collect();
        assert_eq!(profiles_after, profiles_before);
        let leftover_restores: Vec<_> = fs::read_dir(dir.path())
            .unwrap()
            .filter_map(|e| {
                let name = e.ok()?.file_name();
                let s = name.to_string_lossy().to_string();
                if s.starts_with("restore_") && !entries_before.contains(&name) {
                    Some(s)
                } else {
                    None
                }
            })
            .collect();
        assert!(
            leftover_restores.is_empty(),
            "failed restore_backup must clean up orphan dirs, found: {:?}",
            leftover_restores
        );
    }
    proptest::proptest! {
        #[test]
        fn blob_names_are_opaque_and_path_specific(path in "[a-zA-Z0-9_/.-]{1,120}", key in proptest::array::uniform32(proptest::num::u8::ANY)) {
            let name = blob_name(&key, &path);
            proptest::prop_assert_eq!(name.len(), 41);
            proptest::prop_assert!(name.starts_with("blob_") && name.ends_with(".enc"));
            proptest::prop_assert_ne!(name, blob_name(&key, &(path + "x")));
        }
        #[test]
        fn aead_detects_every_single_byte_mutation(data in proptest::collection::vec(proptest::num::u8::ANY, 0..1024), index in proptest::num::usize::ANY) {
            let key = [17;32];
            let mut encrypted = encrypt(&key, &data).unwrap();
            let offset = index % encrypted.len();
            encrypted[offset] ^= 1;
            proptest::prop_assert!(matches!(
                decrypt(&key, &encrypted),
                Err(Error::Storage(StorageError::AuthenticationFailed))
            ));
        }
    }

    #[test]
    fn test_s3_13_1_backup_future_versions_return_unsupported_future_format() {
        let (_dir, mut app) = setup();
        let diff = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let mut header: EncryptedBackupManifest =
            serde_json::from_slice(&diff.encrypted_manifest_bytes).unwrap();
        header.format = "hmc-backup-manifest-v2".to_string();
        let v2_bytes = serde_json::to_vec(&header).unwrap();
        let err = app.inspect_backup(&v2_bytes, &mnemonic()).unwrap_err();
        assert!(
            matches!(
                err,
                Error::UnsupportedFutureFormat {
                    ref component,
                    found: 2,
                    max_supported: 1
                } if component == "backup"
            ),
            "v2 manifest envelope must return UnsupportedFutureFormat, got: {err:?}"
        );

        let key = credentials_key(&diff.encrypted_manifest_bytes, &mnemonic()).unwrap();
        let mut payload = open_with_key(&diff.encrypted_manifest_bytes, &key).unwrap();
        payload.source_integrity.payload.version =
            crate::models::storage_integrity::CURRENT_STORAGE_INTEGRITY_VERSION + 1;
        let src_err = validate(&payload, &key).unwrap_err();
        assert!(
            matches!(
                src_err,
                Error::UnsupportedFutureFormat {
                    ref component,
                    found: 2,
                    max_supported: 1
                } if component == "storage_integrity"
            ),
            "v2 source_integrity must return UnsupportedFutureFormat before signature check, got: {src_err:?}"
        );
    }

    #[test]
    fn test_13d_inspect_mnemonic_backup_opens_password_protected_and_blocks_monotonicity_regression()
     {
        let (_dir, mut app) = setup();
        // 1. Export backup protected by custom backup password (wraps envelope key with mnemonic).
        let pw_backup = app
            .create_differential_backup(
                None,
                BackupProtection::CustomBackupPassword("backup-pw-1"),
                Some("1234"),
            )
            .unwrap();
        let report_pw = app
            .inspect_mnemonic_backup_with_unlocked_identity(
                &pw_backup.encrypted_manifest_bytes,
                Some("1234"),
            )
            .expect("inspect_mnemonic_backup_with_unlocked_identity must also open backup_password manifests via mnemonic wrap");
        assert_eq!(report_pw.sync_state, Some(SealSyncState::Synchronized));

        // 2. Monotonicity check: advance local seal so a newer backup manifest exists, then ensure
        //    comparing an older state against a newer prev_manifest fails closed on RemoteIsNewer!
        app.save_blob(crate::StorageTier::Sealed, "bump", b"val", Some("1234"))
            .unwrap();
        let folder = app.active_profile_folder_name().unwrap();
        let storage_dir = app.base_storage_path.join(&folder);

        // Capture older sealed disk snapshot BEFORE advancing, then try to export against newer manifest.
        let snapshot: Vec<(String, Vec<u8>)> = fs::read_dir(&storage_dir)
            .unwrap()
            .filter_map(|e| {
                let e = e.ok()?;
                if e.file_type().ok()?.is_file() {
                    let name = e.file_name().to_string_lossy().to_string();
                    Some((name, fs::read(e.path()).ok()?))
                } else {
                    None
                }
            })
            .collect();
        app.save_blob(crate::StorageTier::Sealed, "bump2", b"val2", Some("1234"))
            .unwrap();
        let newer_backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        // Simulate rollback of disk state to older nonce before passing `newer_backup` as previous.
        app.logout();
        fs::remove_file(storage_dir.join("generic_bump2.enc")).unwrap();
        for (name, bytes) in snapshot {
            fs::write(storage_dir.join(name), bytes).unwrap();
        }
        app.login(&folder, "1234", false, "device-a".into())
            .unwrap();
        let reg_err = app
            .create_differential_backup(
                Some(&newer_backup.encrypted_manifest_bytes),
                BackupProtection::MnemonicOnly,
                Some("1234"),
            )
            .unwrap_err();
        assert!(
            matches!(reg_err, Error::Storage(StorageError::IntegrityViolation(_))),
            "create_differential_backup must reject RemoteIsNewer/ForkDetected against previous manifest, got: {reg_err:?}"
        );
    }

    #[test]
    fn test_13b_restore_backup_clears_stale_l2_send_intents_and_locks_sibling_profiles() {
        let (dir, mut app) = setup();
        let old_folder = app.active_profile_folder_name().unwrap();

        // Seed a stale l2_send_intent in Profile A before taking backup.
        let dummy_sk = ed25519_dalek::SigningKey::from_bytes(&[0x44; 32]);
        app.with_transactional_mut(Some("1234"), |wallet, _, _, _| {
            wallet.profile.l2_send_intents.insert(
                "intent-old".to_string(),
                crate::models::l2_intent::L2SendIntent {
                    local_instance_id: "lid-old".to_string(),
                    anchor_id: [0x11; 32],
                    manifest: humoco_proto::AnchorManifest {
                        server: humoco_proto::ServerEntry {
                            write_url: "https://s0.example/sync.php".into(),
                            read_url: "https://s0.example/d".into(),
                            admin_pub: [0u8; 32],
                            lock_pub: dummy_sk.verifying_key().to_bytes(),
                            locator_issued_at: 0,
                            locator_sig: [0u8; 64],
                        },
                        creator_root_pub: dummy_sk.verifying_key().to_bytes(),
                        issued_at_ms: 1_760_000_000_000,
                        retain_until_quarter: humoco_proto::encode_quarter(2030, 1).unwrap(),
                    },
                    entries: vec![],
                    genesis_tickets: vec![],
                    transaction_bytes: vec![],
                    created_at_ms: 1000,
                    root_valid_until_ms: 2000,
                    collected_receipts: vec![],
                    mismatched_first_write_receipts: vec![],
                    created_change_local_id: None,
                    excluded_equivocating_pubs: vec![],
                    conflict_seen_receipts: vec![],
                    terminal_resolution: None,
                },
            );
            crate::app_service::TransactionOutcome::Commit(())
        })
        .unwrap();

        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let outcome = app
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "restored-pw",
                "device-b".into(),
            )
            .unwrap();
        assert_ne!(outcome.folder_name, old_folder);

        // 1. Restored wallet must not preserve stale pre-restore l2_send_intents.
        let intents_len = app
            .with_wallet(|w| w.profile.l2_send_intents.len())
            .unwrap();
        assert_eq!(
            intents_len, 0,
            "restore_backup must clear stale l2_send_intents to avoid unintended replay"
        );

        // 2. Sibling profile on same device must now be locked with SupersededByHandover.
        app.logout();
        let sibling_err = app
            .login(&old_folder, "1234", false, "device-a".into())
            .unwrap_err();
        assert!(
            matches!(
                sibling_err,
                Error::WalletSupersededByHandover {
                    target_epoch: 1,
                    is_seed_recovery: false
                }
            ),
            "existing sibling profile of same identity must be locked SupersededByHandover after restore_backup, got: {sibling_err:?}"
        );
        let _ = dir;
    }

    #[test]
    fn test_e3_create_differential_backup_blocks_all_lock_reasons_with_and_without_previous_manifest()
     {
        let (dir, mut app) = setup();

        // Positive control: unlocked wallet exports cleanly with None (both modes) and Some(&prev).
        let base_backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .expect("unlocked baseline MnemonicOnly backup must succeed");
        let _custom_backup = app
            .create_differential_backup(
                None,
                BackupProtection::CustomBackupPassword("bkp-pw"),
                Some("1234"),
            )
            .expect("unlocked baseline CustomBackupPassword backup must succeed");
        let _delta_backup = app
            .create_differential_backup(
                Some(&base_backup.encrypted_manifest_bytes),
                BackupProtection::MnemonicOnly,
                Some("1234"),
            )
            .expect("unlocked baseline delta backup must succeed");

        // Invariant 1: ForkDetected blocks both None (base) and Some(&prev) (delta).
        app.persist_seal_lock_reason(
            crate::models::seal::SealLockReason::ForkDetected,
            Some("1234"),
        )
        .unwrap();
        for (label, prev, prot) in [
            ("none-mnemonic", None, BackupProtection::MnemonicOnly),
            (
                "none-password",
                None,
                BackupProtection::CustomBackupPassword("bkp-pw"),
            ),
            (
                "delta-mnemonic",
                Some(base_backup.encrypted_manifest_bytes.as_slice()),
                BackupProtection::MnemonicOnly,
            ),
        ] {
            let err = app
                .create_differential_backup(prev, prot, Some("1234"))
                .unwrap_err();
            assert!(
                matches!(err, Error::WalletLockedDueToFork),
                "E3 ({label}): ForkDetected must block create_differential_backup with WalletLockedDueToFork, got: {err:?}"
            );
        }

        // Invariant 2: SupersededByHandover blocks both None and Some(&prev).
        let (_dir2, mut app2) = setup();
        let base_backup2 = app2
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        app2.persist_seal_lock_reason(
            crate::models::seal::SealLockReason::SupersededByHandover {
                target_epoch: 2,
                is_seed_recovery: true,
                detected_at: "2026-06-01T00:00:00Z".into(),
            },
            Some("1234"),
        )
        .unwrap();
        for prev in [None, Some(base_backup2.encrypted_manifest_bytes.as_slice())] {
            let err = app2
                .create_differential_backup(prev, BackupProtection::MnemonicOnly, Some("1234"))
                .unwrap_err();
            assert!(
                matches!(
                    err,
                    Error::WalletSupersededByHandover {
                        target_epoch: 2,
                        is_seed_recovery: true
                    }
                ),
                "E3: SupersededByHandover must fail closed on backup export, got: {err:?}"
            );
        }

        // Invariant 3: ConcurrentCloneDetected blocks both None and Some(&prev).
        let (_dir3, mut app3) = setup();
        let base_backup3 = app3
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        app3.persist_seal_lock_reason(
            crate::models::seal::SealLockReason::ConcurrentCloneDetected {
                detected_at: "2026-06-01T00:00:00Z".into(),
            },
            Some("1234"),
        )
        .unwrap();
        for prev in [None, Some(base_backup3.encrypted_manifest_bytes.as_slice())] {
            let err = app3
                .create_differential_backup(prev, BackupProtection::MnemonicOnly, Some("1234"))
                .unwrap_err();
            assert!(
                matches!(err, Error::WalletConcurrentCloneDetected),
                "E3: ConcurrentCloneDetected must fail closed on backup export, got: {err:?}"
            );
        }
        let _ = dir;
    }

    fn setup_e4_anchored_restored_app() -> (
        tempfile::TempDir,
        AppService,
        humoco_proto::AnchorManifest,
        String,
    ) {
        use crate::wallet::instance::{VoucherInstance, VoucherStatus};
        use ed25519_dalek::SigningKey;
        use humoco_proto::AnchorManifest;

        let (dir, mut app) = setup();
        let (std_def, std_hash) = (
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            &crate::test_utils::REGULAR_TEST_STANDARD.1,
        );
        let creator_sk = SigningKey::from_bytes(&[0x51; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x52; 32]);
        let manifest = AnchorManifest {
            server: crate::test_utils::signed_server_entry(
                "https://s1.example/sync.php",
                "https://s1.example/d",
                &s1_sk,
                s1_sk.verifying_key().to_bytes(),
            ),
            creator_root_pub: creator_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: humoco_proto::encode_quarter(2028, 4).unwrap(),
        };
        let aid = manifest.anchor_id().unwrap();
        let lid = "lid-e4-post-gc".to_string();
        let alice = &crate::test_utils::ACTORS.alice.identity;
        let voucher = crate::models::voucher::Voucher::create_with_key(
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
        .unwrap();

        app.with_transactional_mut(Some("1234"), |w, _, _, _| {
            w.profile
                .l2_anchor_manifests
                .insert(hex::encode(aid), manifest.clone());
            w.voucher_store.vouchers.insert(
                lid.clone(),
                VoucherInstance {
                    voucher: voucher.clone(),
                    status: VoucherStatus::Active,
                    local_instance_id: lid.clone(),
                },
            );
            crate::app_service::TransactionOutcome::Commit(())
        })
        .unwrap();

        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let restore_dir = dir.path().join("restored");
        std::fs::create_dir_all(&restore_dir).unwrap();
        let mut restored_app = AppService::new(&restore_dir).unwrap();
        restored_app
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "restored-pw",
                "device-e4".into(),
            )
            .unwrap();
        (dir, restored_app, manifest, lid)
    }

    #[test]
    fn e4_2c_restored_post_gc_pending_reconciliation_never_auto_archives_and_requires_manual_confirm()
     {
        use crate::models::layer2_api::{ObservedSlotState, VoucherReconciliationResult};
        use crate::wallet::instance::{PendingRestoreStatus, VoucherStatus};

        let (_dir, mut restored_app, manifest, lid) = setup_e4_anchored_restored_app();

        // 1. After restore, anchored voucher must be PendingReconciliation (never auto-Archived).
        let status_after_restore = restored_app
            .with_wallet(|w| w.voucher_store.vouchers[&lid].status.clone())
            .unwrap();
        assert_eq!(
            status_after_restore,
            VoucherStatus::PendingReconciliation {
                has_l2_anchor: true,
                restore_status: PendingRestoreStatus::Active,
            }
        );

        // 2. Post-GC (e.g., 2035-06-01, past 2028-Q4 + 30d) ConfirmedEmpty returns Inconclusive
        //    and MUST keep status PendingReconciliation (fail-closed, no auto-archive).
        struct ResetMockTime;
        impl Drop for ResetMockTime {
            fn drop(&mut self) {
                crate::services::utils::set_mock_time(None);
            }
        }
        let _mock_guard = ResetMockTime;
        crate::services::utils::set_mock_time(Some("2035-06-01T00:00:00Z".into()));
        let rec_res = restored_app
            .with_transactional_mut(Some("restored-pw"), |w, id, _, _| {
                let res = w
                    .reconcile_voucher_state(
                        id,
                        &lid,
                        ObservedSlotState::ConfirmedEmpty,
                        Some(&manifest),
                        0,
                    )
                    .unwrap();
                crate::app_service::TransactionOutcome::Commit(res)
            })
            .unwrap();
        assert!(
            matches!(rec_res, VoucherReconciliationResult::Inconclusive { .. }),
            "E4: post-GC ConfirmedEmpty must return Inconclusive fail-closed, got: {rec_res:?}"
        );
        let status_after_gc_probe = restored_app
            .with_wallet(|w| w.voucher_store.vouchers[&lid].status.clone())
            .unwrap();
        assert!(
            matches!(
                status_after_gc_probe,
                VoucherStatus::PendingReconciliation {
                    has_l2_anchor: true,
                    ..
                }
            ),
            "E4: post-GC probe must leave PendingReconciliation intact, got: {status_after_gc_probe:?}"
        );

        // 3. Explicit manual user confirmation resolves cleanly without archiving.
        let confirmed_status = restored_app
            .confirm_restored_voucher_unspent(&lid, Some("restored-pw"))
            .unwrap();
        assert_eq!(
            restored_app
                .with_wallet(|w| w.voucher_store.vouchers[&lid].status.clone())
                .unwrap(),
            confirmed_status
        );
        assert!(!matches!(
            confirmed_status,
            VoucherStatus::Archived | VoucherStatus::PendingReconciliation { .. }
        ));
    }

    #[test]
    fn m4_locked_higher_epoch_sibling_still_blocks_stale_profile_login() {
        let (dir, mut app) = setup();
        let old_folder = app.active_profile_folder_name().unwrap();
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let outcome = app
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "restored-pw",
                "device-b".into(),
            )
            .unwrap();
        assert_ne!(outcome.folder_name, old_folder);

        // Simulate crash window: clear lock on old profile AND mark the newer epoch-1 sibling as ForkDetected/locked!
        let auth_rec = crate::storage::AuthMethod::RecoveryIdentity(
            app.get_identity().expect("restored unlocked"),
        );
        let mut new_fs = crate::storage::FileStorage::new(dir.path().join(&outcome.folder_name));
        let mut new_rec = new_fs.load_seal(&auth_rec).unwrap().unwrap();
        new_rec.lock_reason = Some(crate::models::seal::SealLockReason::ForkDetected);
        new_fs.save_seal(&auth_rec, &new_rec).unwrap();

        let mut old_fs = crate::storage::FileStorage::new(dir.path().join(&old_folder));
        let mut old_rec = old_fs.load_seal(&auth_rec).unwrap().unwrap();
        old_rec.lock_reason = None;
        old_fs.save_seal(&auth_rec, &old_rec).unwrap();

        app.logout();
        let err = app
            .login(&old_folder, "1234", false, "device-a".into())
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::WalletSupersededByHandover {
                    target_epoch: 1,
                    is_seed_recovery: false
                }
            ),
            "M4: even when newer epoch-1 sibling is locked, older epoch-0 sibling must stay blocked, got: {err:?}"
        );
    }

    #[test]
    fn restore_backup_counts_locally_reconciled_spent_voucher_from_sibling() {
        let (_dir, mut app) = setup();
        let owner_id = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let standard_str = crate::test_utils::generate_signed_standard_toml(
            "voucher_standards/freetaler_v1/standard.toml",
        );
        let parsed_std: crate::models::voucher_standard_definition::VoucherStandardDefinition =
            toml::from_str(&standard_str).unwrap();
        let standards = std::collections::HashMap::from([(
            parsed_std.immutable.identity.uuid.clone(),
            standard_str.clone(),
        )]);
        app.create_new_voucher(
            &standard_str,
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(owner_id),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "100".into(),
                    ..Default::default()
                },
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            Some("1234"),
        )
        .unwrap();
        let id = app
            .with_wallet_and_identity(|w, ident| w.list_vouchers(ident, None, None, None))
            .unwrap()[0]
            .local_instance_id
            .clone();
        // Backup taken BEFORE spending the voucher.
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        // Spend the entire voucher in the current sibling profile on the same base_storage_path.
        app.create_transfer_bundle(
            crate::wallet::MultiTransferRequest {
                recipient_id: crate::test_utils::ACTORS.bob.identity.user_id.clone(),
                sources: vec![crate::wallet::SourceTransfer {
                    local_instance_id: id.clone(),
                    amount_to_send: "100.00".into(),
                }],
                use_privacy_mode: Some(false),
                ..Default::default()
            },
            &standards,
            None,
            Some("1234"),
        )
        .unwrap();
        let outcome = app
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                mnemonic(),
                "new-pw",
                "device-b".into(),
            )
            .unwrap();
        assert_eq!(outcome.locally_reconciled_spent_count, 1);
        assert!(outcome.voucher_ids_to_check.is_empty());
        assert_eq!(
            app.with_wallet(|w| w.voucher_store.vouchers[&id].status.clone())
                .unwrap(),
            crate::wallet::instance::VoucherStatus::Archived
        );
    }

    #[test]
    fn restore_backup_with_takeover_supersedes_newer_unchained_remote_seal() {
        use crate::models::seal::RemoteSealClassification;

        let (_dir, mut app) = setup();
        let backup = app
            .create_differential_backup(None, BackupProtection::MnemonicOnly, Some("1234"))
            .unwrap();
        let base_seal = app.get_current_seal().unwrap().unwrap();
        let id = app.with_wallet_and_identity(|_, id| id.clone()).unwrap();
        // Simulate old device advancing past the backup snapshot before uninstall.
        let unbacked_remote = base_seal
            .update(
                &id,
                &crate::services::crypto::get_hash("tx-after-backup-1"),
                "old-phone",
            )
            .unwrap()
            .update(
                &id,
                &crate::services::crypto::get_hash("tx-after-backup-2"),
                "old-phone",
            )
            .unwrap();

        // Plain restore chains from base_seal -> classifies unbacked_remote as ForkDetected.
        app.restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            mnemonic(),
            "plain-pw",
            "new-phone-plain".into(),
        )
        .unwrap();
        assert_eq!(
            app.classify_remote_seal_chain(
                &unbacked_remote,
                std::slice::from_ref(&unbacked_remote),
                Some("plain-pw"),
            )
            .unwrap(),
            RemoteSealClassification::ForkDetected,
            "baseline: plain restore without takeover must detect fork against unbacked-up remote seal"
        );

        // Takeover restore over remote epoch 3 starts at epoch 4 with genesis root -> LocalIsNewer.
        app.restore_backup_with_takeover(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            mnemonic(),
            "takeover-pw",
            "new-phone-takeover".into(),
            Some(3),
        )
        .unwrap();
        let takeover_seal = app.get_current_seal().unwrap().unwrap();
        assert_eq!(takeover_seal.payload.epoch, 4);
        assert_eq!(takeover_seal.payload.tx_nonce, 0);
        assert!(
            app.is_current_epoch_seed_recovery(Some("takeover-pw"))
                .unwrap()
        );
        assert_eq!(
            app.classify_remote_seal_chain(
                &unbacked_remote,
                std::slice::from_ref(&unbacked_remote),
                Some("takeover-pw"),
            )
            .unwrap(),
            RemoteSealClassification::LocalIsNewer,
            "takeover restore must supersede older unchained remote seal as LocalIsNewer"
        );

        // Same instance_id as the unbacked remote seal (e.g. Windows reinstall on same PC).
        app.restore_backup_with_takeover(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            mnemonic(),
            "takeover-same-pw",
            "old-phone".into(),
            Some(3),
        )
        .unwrap();
        assert_eq!(
            app.classify_remote_seal_chain(
                &unbacked_remote,
                std::slice::from_ref(&unbacked_remote),
                Some("takeover-same-pw"),
            )
            .unwrap(),
            RemoteSealClassification::LocalIsNewer,
            "same-device takeover restore must also supersede older unchained remote seal"
        );
    }
}
