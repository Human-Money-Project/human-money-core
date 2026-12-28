//! # src/storage/file_storage.rs
//!
//! Concrete `FileStorage` facade — slim wrapper delegating to modular sub-stores.
//!
//! Streamline Phase-2 splits the former 1 500-line `FileStorage` into
//! `key_manager`, `encrypted_store`, `event_store`, `lock` and `integrity`
//! submodules. This file retains the public `FileStorage` API, the on-disk
//! container schemas (`ProfileStorageContainer`, `EncryptedStorageContainer`)
//! and the atomic-write / profile-container helpers. All behavioural code is
//! delegated to the submodules, preserving 100 % binary compatibility and the
//! exact `save_wallet` store-binding serialization order:
//! `vouchers.enc` bytes → `HMAC-SHA3` → embedded in `profile.enc` → atomic writes.

use super::{AuthMethod, SecondaryScope, StorageError};
use crate::models::conflict::{
    KnownFingerprints, OfflineGossipCache, OwnFingerprints, ProofStore, WitnessProofStore,
};
use crate::models::profile::{BundleMetadataStore, UserIdentity, UserProfile, VoucherStore};
use crate::services::crypto;
use crate::services::mnemonic::{MnemonicLanguage, MnemonicProcessor};
use crate::storage::key_manager::{
    KEY_SIZE, SALT_SIZE, SECONDARY_KDF_M_KIB_DEFAULT, SECONDARY_KDF_P_COST_DEFAULT,
    SECONDARY_KDF_T_COST_DEFAULT,
};
use base64::{Engine as _, engine::general_purpose};
use ed25519_dalek::SigningKey;
use rand_core::{OsRng, RngCore};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
};
use zeroize::{Zeroize, Zeroizing};

// Re-export key-manager helpers for internal crate use (keeps import paths stable)
use crate::storage::key_manager::{
    derive_file_subkey, derive_key_from_entropy, derive_key_from_password,
    derive_key_from_signing_key, derive_scope_auth_key, derive_secondary_key,
    derive_store_binding_hash, get_file_key_with_secondary,
};

// --- Internal Constants and Structures ---

pub(crate) const LOCK_FILE_NAME: &str = ".wallet.lock";
pub(crate) const PROFILE_FILE_NAME: &str = "profile.enc";
pub(crate) const SECONDARY_AUTH_FILE_NAME: &str = ".secondary_auth.json";
pub(crate) const VOUCHER_STORE_FILE_NAME: &str = "vouchers.enc";
pub(crate) const BUNDLE_META_FILE_NAME: &str = "bundles.meta.enc";
pub(crate) const KNOWN_FINGERPRINTS_FILE_NAME: &str = "known_fingerprints.enc";
pub(crate) const PROOF_STORE_FILE_NAME: &str = "proofs.enc";
pub(crate) const OWN_FINGERPRINTS_FILE_NAME: &str = "own_fingerprints.enc";
pub(crate) const GOSSIP_CACHE_BLOB_NAME: &str = "offline_gossip_cache";
pub(crate) const WITNESS_PROOFS_BLOB_NAME: &str = "witness_proofs";
pub(crate) const SEAL_FILE_NAME: &str = "seal.enc";
pub(crate) const EVENTS_DIR_NAME: &str = "events";
pub(crate) const DEVICE_DIR_NAME: &str = "device";
pub(crate) const CACHE_DIR_NAME: &str = "cache";
pub(crate) const MAX_STORAGE_FILE_BYTES: usize = 16 * 1024 * 1024;
pub(crate) const AEAD_OVERHEAD_BYTES: usize = 28;
const MAX_GENERATION_FILE_BYTES: usize = 64;
const MAX_SECONDARY_AUTH_FILE_BYTES: usize = 64 * 1024;

/// Explicit storage tier governing encryption domain, seal/backup inclusion, and clearability.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StorageTier {
    /// Sealed (`generic_<name>.enc`): covered by `WalletSeal`, `StorageIntegrityRecord`,
    /// undo journal (16 MiB budget), and 3-way backups.
    Sealed,
    /// Device-local protected operational state (`device/<name>.enc`):
    /// AEAD-encrypted, excluded from seal/backup, NEVER deleted by cache clearing.
    DeviceState,
    /// Device-local, discardable cache (`cache/<name>.enc`):
    /// AEAD-encrypted, excluded from seal/backup, 100% safe to wipe.
    Cache,
}

/// Metadata entry returned by `list_blobs` for a single tier file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StorageBlobEntry {
    pub name: String,
    pub size_bytes: u64,
    pub modified_at_secs: u64,
}

/// Aggregate disk footprint per storage tier for a profile directory.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct StorageUsageSummary {
    pub sealed_bytes: u64,
    pub sealed_file_count: usize,
    pub device_state_bytes: u64,
    pub device_state_file_count: usize,
    pub cache_bytes: u64,
    pub cache_file_count: usize,
}

#[cfg(any(test, feature = "test-utils"))]
thread_local! {
    static WRITE_FAULT_ONCE: std::cell::RefCell<Option<String>> =
        const { std::cell::RefCell::new(None) };
}

/// Test-only fault injection hook: causes the next `FileStorage::write_atomic` call on the
/// current thread matching `relative_path` to fail once with `StorageError::Io`.
#[cfg(any(test, feature = "test-utils"))]
pub fn inject_write_fault_once(relative_path: &str) {
    WRITE_FAULT_ONCE.with(|cell| {
        *cell.borrow_mut() = Some(relative_path.to_string());
    });
}

pub(crate) fn create_dir_all_restricted(path: &Path) -> Result<(), StorageError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(path)?;
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(path)?;
    }
    Ok(())
}

pub(crate) fn read_file_bounded_if_exists(
    path: &Path,
    max_bytes: usize,
) -> Result<Option<Vec<u8>>, StorageError> {
    use std::io::Read;
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(StorageError::from(err)),
    };
    if !meta.file_type().is_file() {
        return Err(StorageError::IntegrityViolation(format!(
            "Refusing non-regular file or symlink at {}",
            path.display()
        )));
    }
    let file = match fs::File::open(path) {
        Ok(f) => f,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(StorageError::from(err)),
    };
    let mut bytes = Vec::new();
    file.take(max_bytes as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > max_bytes {
        return Err(StorageError::InvalidFormat(format!(
            "File {} exceeds maximum size limit ({} bytes)",
            path.display(),
            max_bytes
        )));
    }
    Ok(Some(bytes))
}

pub(crate) fn read_file_if_exists(path: &Path) -> Result<Option<Vec<u8>>, StorageError> {
    read_file_bounded_if_exists(path, MAX_STORAGE_FILE_BYTES)
}

/// Private module to encapsulate Serde logic for Base64 encoding of vectors.
pub(crate) mod base64_serde {
    use super::*;
    use serde::{Deserializer, Serializer};

    /// Serializes a `&[u8]` slice as a Base64 string.
    pub fn serialize<S>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&general_purpose::STANDARD.encode(bytes))
    }

    /// Deserializes a Base64 string into a `Vec<u8>`.
    pub fn deserialize<'de, D>(deserializer: D) -> Result<Vec<u8>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        general_purpose::STANDARD
            .decode(s)
            .map_err(serde::de::Error::custom)
    }
}

/// Private module to encapsulate Serde logic for Base64 encoding of fixed arrays.
mod base64_array_serde {
    use super::*;
    use serde::{Deserializer, Serializer};
    use std::convert::TryInto;

    /// Serializes a `&[u8; N]` array as a Base64 string.
    pub fn serialize<S, const N: usize>(array: &[u8; N], serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&general_purpose::STANDARD.encode(array))
    }

    /// Deserializes a Base64 string into a `[u8; N]` array.
    pub fn deserialize<'de, D, const N: usize>(deserializer: D) -> Result<[u8; N], D::Error>
    where
        D: Deserializer<'de>,
    {
        let s = String::deserialize(deserializer)?;
        let bytes = general_purpose::STANDARD
            .decode(s)
            .map_err(serde::de::Error::custom)?;
        bytes
            .try_into()
            .map_err(|_| serde::de::Error::custom(format!("Expected a byte array of length {}", N)))
    }
}

/// Container for the encrypted user profile, including key-wrapping information.
#[derive(Serialize, Deserialize)]
pub(crate) struct ProfileStorageContainer {
    #[serde(with = "base64_array_serde")]
    pub(crate) password_kdf_salt: [u8; SALT_SIZE],
    #[serde(with = "base64_serde")]
    pub(crate) password_wrapped_key_with_nonce: Vec<u8>,
    #[serde(with = "base64_array_serde")]
    pub(crate) mnemonic_kdf_salt: [u8; SALT_SIZE],
    #[serde(with = "base64_serde")]
    pub(crate) mnemonic_wrapped_key_with_nonce: Vec<u8>,
    #[serde(with = "base64_serde")]
    pub(crate) encrypted_profile_payload: Vec<u8>,
    /// Vault key wrapping the isolated mnemonic entropy payload, encrypted ONLY under `password_key`.
    #[serde(with = "base64_serde")]
    pub(crate) password_wrapped_vault_key_with_nonce: Vec<u8>,
    /// Vault key wrapped under HKDF(mnemonic_entropy) for mnemonic-based recovery (or random noise if unretained).
    #[serde(with = "base64_serde")]
    pub(crate) entropy_wrapped_vault_key_with_nonce: Vec<u8>,
    /// Cryptographically isolated BIP-39 mnemonic payload encrypted under `vault_key`.
    #[serde(with = "base64_serde")]
    pub(crate) encrypted_mnemonic_vault: Vec<u8>,
    /// Crash-consistency binding (HMSEC-SA05-04/-07): keyed SHA3-256
    /// commitment over the exact serialized bytes of the
    /// `VoucherStorageContainer` written in the same `save_wallet` cycle,
    /// mixed with the secret file key (`derive_store_binding_hash`).
    #[serde(default)]
    pub(crate) store_binding_hash: Option<String>,
}

/// Bundles the profile and the operational signing key for storage under `file_key`.
/// Deliberately excludes BIP-39 mnemonic entropy so secondary auth credentials can never decrypt it.
#[derive(Serialize, Deserialize, Clone)]
pub(crate) struct ProfilePayload {
    pub(crate) profile: UserProfile,
    pub(crate) signing_key_bytes: Vec<u8>,
    // TEMP-COMPAT(v0.13.1): remove before v1.0
    // `v0.13.1` profiles predate `mnemonic_retained`; accept missing field on deserialize
    // and infer it from the unwrapped mnemonic vault on load.
    #[serde(default)]
    pub(crate) mnemonic_retained: Option<bool>,
}

impl Drop for ProfilePayload {
    fn drop(&mut self) {
        self.signing_key_bytes.zeroize();
    }
}

impl zeroize::ZeroizeOnDrop for ProfilePayload {}

/// Isolated mnemonic retention payload encrypted exclusively under `vault_key`.
#[derive(Serialize, Deserialize, Clone, Default)]
pub(crate) struct MnemonicVaultPayload {
    pub(crate) mnemonic_entropy: Option<Vec<u8>>,
    pub(crate) mnemonic_language: Option<MnemonicLanguage>,
    pub(crate) has_bip39_passphrase: bool,
}

impl Drop for MnemonicVaultPayload {
    fn drop(&mut self) {
        if let Some(ref mut entropy) = self.mnemonic_entropy {
            entropy.zeroize();
        }
    }
}

impl zeroize::ZeroizeOnDrop for MnemonicVaultPayload {}

/// Local-only hidden sidecar slot (`.secondary_auth.json`) storing secondary credential wrapping.
/// Skipped by `integrity::get_all_item_hashes` and excluded from backups/sync.
#[derive(Serialize, Deserialize, Clone)]
pub(crate) struct SecondaryKeySlot {
    #[serde(with = "base64_array_serde")]
    pub(crate) kdf_salt: [u8; SALT_SIZE],
    pub(crate) m_kib: u32,
    pub(crate) t_cost: u32,
    pub(crate) p_cost: u32,
    #[serde(with = "base64_serde")]
    pub(crate) wrapped_file_key_with_nonce: Vec<u8>,
    #[serde(with = "base64_serde")]
    pub(crate) encrypted_scope_payload: Vec<u8>,
}

#[derive(Serialize, Deserialize, Clone)]
pub(crate) struct SecondaryScopeBinding {
    pub(crate) scope: SecondaryScope,
    pub(crate) user_id: String,
}

/// Generic container for any encrypted store payload (consolidated from 8 identical containers).
#[derive(Serialize, Deserialize)]
pub(crate) struct EncryptedStorageContainer {
    #[serde(with = "base64_serde")]
    pub(crate) encrypted_store_payload: Vec<u8>,
}

// Type alias for readability at call sites (all identical to the generic container).
pub(crate) type VoucherStorageContainer = EncryptedStorageContainer;

// --- FileStorage Implementation ---

/// Freshly re-wrapped key material returned by [`FileStorage::rekey_profile_password_container`].
pub(crate) struct RekeyedPasswordMaterial {
    pub(crate) password_key: Zeroizing<[u8; KEY_SIZE]>,
    pub(crate) password_salt: [u8; SALT_SIZE],
    pub(crate) file_key: Zeroizing<Vec<u8>>,
}

/// An implementation of the `Storage` trait that stores data in encrypted files.
pub struct FileStorage {
    /// The path to the user's specific, anonymous subdirectory.
    pub user_storage_path: PathBuf,
    /// The path to the lock file for this wallet.
    lock_file_path: PathBuf,
    /// Canonical lock path if this `FileStorage` owns a reference-counted session lock.
    owned_lock_key: std::sync::Mutex<Option<PathBuf>>,
}

impl FileStorage {
    /// Creates a new `FileStorage` instance for a specific user directory.
    pub fn new(user_storage_path: impl Into<PathBuf>) -> Self {
        let path_buf = user_storage_path.into();
        FileStorage {
            lock_file_path: path_buf.join(LOCK_FILE_NAME),
            user_storage_path: path_buf,
            owned_lock_key: std::sync::Mutex::new(None),
        }
    }

    /// Loads the `ProfileStorageContainer` to access the key metadata.
    pub(crate) fn load_profile_container(&self) -> Result<ProfileStorageContainer, StorageError> {
        let profile_path = self.user_storage_path.join(PROFILE_FILE_NAME);
        let container_bytes = read_file_if_exists(&profile_path)?.ok_or(StorageError::NotFound)?;
        serde_json::from_slice(&container_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))
    }

    /// Loads the optional `.secondary_auth.json` sidecar if present on disk.
    pub(crate) fn load_secondary_slot(&self) -> Result<Option<SecondaryKeySlot>, StorageError> {
        let slot_path = self.user_storage_path.join(SECONDARY_AUTH_FILE_NAME);
        let Some(bytes) = read_file_bounded_if_exists(&slot_path, MAX_SECONDARY_AUTH_FILE_BYTES)?
        else {
            return Ok(None);
        };
        let slot: SecondaryKeySlot = serde_json::from_slice(&bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        Ok(Some(slot))
    }

    /// Returns true if `.secondary_auth.json` exists and parses cleanly.
    pub fn has_secondary_slot(&self) -> bool {
        matches!(self.load_secondary_slot(), Ok(Some(_)))
    }

    /// Fetches the authenticated user's `user_id` strictly from `profile.enc` without loading
    /// `voucher_store.enc`, `seal.enc`, or non-sealed stores (#5: allows deleting profiles with
    /// corrupted store blobs while staying fail-closed on authentication and secondary binding).
    pub(crate) fn load_profile_user_id(&self, auth: &AuthMethod) -> Result<String, StorageError> {
        let profile_container = self.load_profile_container()?;
        let secondary_slot = if matches!(
            auth,
            AuthMethod::Secondary(_) | AuthMethod::SecondarySessionKey(_)
        ) {
            self.load_secondary_slot()?
        } else {
            None
        };
        let file_key_bytes =
            get_file_key_with_secondary(auth, &profile_container, secondary_slot.as_ref())?;
        let file_key = Zeroizing::new(
            <[u8; KEY_SIZE]>::try_from(file_key_bytes.as_slice())
                .map_err(|_| StorageError::InvalidFormat("Invalid file key length".to_string()))?,
        );
        let profile_subkey = derive_file_subkey(&file_key, PROFILE_FILE_NAME);
        let payload_bytes = Zeroizing::new(
            crypto::decrypt_data(
                &profile_subkey,
                &profile_container.encrypted_profile_payload,
            )
            .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let payload: ProfilePayload = serde_json::from_slice(&payload_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        if let Some(ref slot) = secondary_slot {
            let scope_key = Zeroizing::new(derive_scope_auth_key(&file_key));
            let scope_plain = Zeroizing::new(
                crypto::decrypt_data(&scope_key, &slot.encrypted_scope_payload)
                    .map_err(|_| StorageError::AuthenticationFailed)?,
            );
            let binding: SecondaryScopeBinding = serde_json::from_slice(&scope_plain)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
            if binding.user_id != payload.profile.user_id {
                return Err(StorageError::AuthenticationFailed);
            }
        }
        Ok(payload.profile.user_id.clone())
    }

    /// Fetches the master file key using any `AuthMethod`.
    pub(crate) fn get_master_key_from_auth(
        &self,
        auth: &AuthMethod,
    ) -> Result<Zeroizing<[u8; KEY_SIZE]>, StorageError> {
        let profile_container = self.load_profile_container()?;
        let secondary_slot = if matches!(
            auth,
            AuthMethod::Secondary(_) | AuthMethod::SecondarySessionKey(_)
        ) {
            self.load_secondary_slot()?
        } else {
            None
        };
        let file_key_bytes =
            get_file_key_with_secondary(auth, &profile_container, secondary_slot.as_ref())?;

        let arr: [u8; KEY_SIZE] = file_key_bytes
            .as_slice()
            .try_into()
            .map_err(|_| StorageError::InvalidFormat("Invalid file key length".to_string()))?;
        Ok(Zeroizing::new(arr))
    }

    /// Atomic write helper: writes `data` to `relative_path` via tmp-file + rename.
    ///
    /// Durability: on native targets the tmp file is synchronized before rename.
    /// Unix additionally synchronizes parent directories and propagates failures.
    /// Full crash-recoverable transactions are supported only on Unix.
    ///
    /// SECURITY (AUDIT-00-WILDCARD-07): the tmp path carries a random nonce
    /// and is opened with `create_new(true)` (`O_EXCL|O_CREAT`) so a
    /// deterministic `*.tmp` race or symlink following cannot be exploited.
    pub(crate) fn write_atomic(
        &self,
        relative_path: impl AsRef<Path>,
        data: &[u8],
    ) -> Result<(), StorageError> {
        if data.len() > MAX_STORAGE_FILE_BYTES {
            return Err(StorageError::InvalidFormat(format!(
                "Payload for {} exceeds maximum storage file size ({} > {} bytes)",
                relative_path.as_ref().display(),
                data.len(),
                MAX_STORAGE_FILE_BYTES
            )));
        }
        let dest = self.user_storage_path.join(relative_path.as_ref());
        if let Some(parent) = dest.parent() {
            create_dir_all_restricted(parent)?;
        }
        #[cfg(any(test, feature = "test-utils"))]
        {
            let rel_str = relative_path.as_ref().to_string_lossy();
            let hit = WRITE_FAULT_ONCE.with(|cell| {
                let mut borrow = cell.borrow_mut();
                if borrow.as_deref() == Some(rel_str.as_ref()) {
                    *borrow = None;
                    true
                } else {
                    false
                }
            });
            if hit {
                return Err(StorageError::Io(format!(
                    "Injected write fault for {} (test-utils)",
                    rel_str
                )));
            }
        }
        // Random nonce for tmp file to prevent deterministic races (AUDIT-00-WILDCARD-07)
        let mut nonce_bytes = [0u8; 16];
        OsRng.fill_bytes(&mut nonce_bytes);
        let nonce = hex::encode(nonce_bytes);
        let mut tmp_os = dest.as_os_str().to_os_string();
        tmp_os.push(".tmp.");
        tmp_os.push(&nonce);
        let tmp = PathBuf::from(tmp_os);
        let write_res = (|| -> Result<(), StorageError> {
            use std::fs::OpenOptions;
            use std::io::Write;
            let mut opts = OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            let mut tmp_file = opts.open(&tmp)?;
            tmp_file.write_all(data)?;
            #[cfg(not(target_arch = "wasm32"))]
            tmp_file.sync_all()?;
            crate::storage::wallet_transaction::checkpoint(&format!(
                "staged:{}",
                relative_path.as_ref().display()
            ));
            fs::rename(&tmp, &dest)?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = fs::remove_file(&tmp);
            return Err(err);
        }
        if let Some(parent) = dest.parent() {
            self.sync_directory(parent)?;
            // Also persist newly created subdirectory entries (for example events/).
            if parent != self.user_storage_path {
                self.sync_directory(&self.user_storage_path)?;
            }
        }
        crate::storage::wallet_transaction::checkpoint(&format!(
            "write:{}",
            relative_path.as_ref().display()
        ));
        Ok(())
    }

    pub(crate) fn sync_directory(&self, directory: &Path) -> Result<(), StorageError> {
        #[cfg(unix)]
        fs::File::open(directory)?.sync_all()?;
        #[cfg(not(unix))]
        let _ = directory;
        Ok(())
    }

    pub(crate) fn remove_durable(&self, relative: &str) -> Result<(), StorageError> {
        let path = self.user_storage_path.join(relative);
        match fs::remove_file(&path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(StorageError::from(e)),
        }
        if let Some(parent) = path.parent() {
            self.sync_directory(parent)?;
        }
        crate::storage::wallet_transaction::checkpoint(&format!("delete:{relative}"));
        Ok(())
    }

    /// Generic helper: loads, decrypts and deserializes an encrypted payload.
    /// Delegates to `encrypted_store::load_encrypted_payload`.
    fn load_encrypted_payload<T>(
        &self,
        relative_path: impl AsRef<Path>,
        auth: &AuthMethod,
    ) -> Result<Option<T>, StorageError>
    where
        T: for<'de> Deserialize<'de>,
    {
        crate::storage::encrypted_store::load_encrypted_payload(self, relative_path, auth)
    }

    /// Generic helper: encrypts and atomically persists a payload.
    /// Delegates to `encrypted_store::save_encrypted_payload`.
    fn save_encrypted_payload<T>(
        &mut self,
        relative_path: impl AsRef<Path>,
        auth: &AuthMethod,
        value: &T,
    ) -> Result<(), StorageError>
    where
        T: Serialize,
    {
        crate::storage::encrypted_store::save_encrypted_payload(self, relative_path, auth, value)
    }

    pub fn derive_key_for_session(&self, password: &str) -> Result<[u8; 32], StorageError> {
        if password.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let profile_container = self.load_profile_container()?;
        derive_key_from_password(password, &profile_container.password_kdf_salt)
    }

    /// Verifies the given master password against the on-disk profile container.
    pub fn verify_password(&self, password: &str) -> Result<(), StorageError> {
        if password.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let _key = self.get_master_key_from_auth(&AuthMethod::Password(password))?;
        Ok(())
    }

    fn decrypt_mnemonic_vault(
        profile_container: &ProfileStorageContainer,
        vault_key_bytes: &[u8],
    ) -> Result<MnemonicVaultPayload, StorageError> {
        let vault_key: [u8; KEY_SIZE] = vault_key_bytes
            .try_into()
            .map_err(|_| StorageError::InvalidFormat("Invalid vault key length".to_string()))?;
        let vault_plain = Zeroizing::new(
            crypto::decrypt_data(&vault_key, &profile_container.encrypted_mnemonic_vault)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        serde_json::from_slice(&vault_plain).map_err(|e| StorageError::InvalidFormat(e.to_string()))
    }

    /// Decrypts the isolated `MnemonicVaultPayload` using ONLY the master password.
    pub(crate) fn load_mnemonic_vault_with_password(
        &self,
        password: &str,
    ) -> Result<MnemonicVaultPayload, StorageError> {
        if password.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let profile_container = self.load_profile_container()?;
        let password_key = Zeroizing::new(derive_key_from_password(
            password,
            &profile_container.password_kdf_salt,
        )?);
        let vault_key_bytes = Zeroizing::new(
            crypto::decrypt_data(
                &password_key,
                &profile_container.password_wrapped_vault_key_with_nonce,
            )
            .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        Self::decrypt_mnemonic_vault(&profile_container, &vault_key_bytes)
    }

    /// Permanently purges any retained BIP-39 mnemonic entropy from `profile.enc` after freshly
    /// verifying `master_password` against the on-disk container.
    ///
    /// Replaces the encrypted mnemonic vault with `MnemonicVaultPayload::default()`, rotates its
    /// vault key, overwrites `entropy_wrapped_vault_key_with_nonce` with random noise, and sets
    /// `ProfilePayload.mnemonic_retained = false` atomically. Returns `Ok(true)` if data was
    /// purged, or `Ok(false)` if already purged (idempotent).
    pub(crate) fn purge_mnemonic_vault_with_password(
        &mut self,
        master_password: &str,
    ) -> Result<bool, StorageError> {
        if master_password.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let mut container = self.load_profile_container()?;
        let password_key = Zeroizing::new(derive_key_from_password(
            master_password,
            &container.password_kdf_salt,
        )?);
        let file_key_bytes = Zeroizing::new(
            crypto::decrypt_data(&password_key, &container.password_wrapped_key_with_nonce)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let file_key = Zeroizing::new(
            <[u8; KEY_SIZE]>::try_from(file_key_bytes.as_slice())
                .map_err(|_| StorageError::InvalidFormat("Invalid file key length".to_string()))?,
        );
        let vault_key_bytes = Zeroizing::new(
            crypto::decrypt_data(
                &password_key,
                &container.password_wrapped_vault_key_with_nonce,
            )
            .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let vault = Self::decrypt_mnemonic_vault(&container, &vault_key_bytes)?;

        let profile_subkey = derive_file_subkey(&file_key, PROFILE_FILE_NAME);
        let payload_bytes = Zeroizing::new(
            crypto::decrypt_data(&profile_subkey, &container.encrypted_profile_payload)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let mut payload: ProfilePayload = serde_json::from_slice(&payload_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        if payload.mnemonic_retained == Some(false) && vault.mnemonic_entropy.is_none() {
            return Ok(false);
        }

        let mut fresh_vault_key = Zeroizing::new([0u8; KEY_SIZE]);
        OsRng.fill_bytes(fresh_vault_key.as_mut_slice());
        let empty_vault = Zeroizing::new(
            serde_json::to_vec(&MnemonicVaultPayload::default())
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        );
        container.encrypted_mnemonic_vault = crypto::encrypt_data(&fresh_vault_key, &empty_vault)
            .map_err(|e| StorageError::EncryptionFailed {
            reason: e.to_string(),
        })?;
        container.password_wrapped_vault_key_with_nonce =
            crypto::encrypt_data(&password_key, fresh_vault_key.as_slice()).map_err(|e| {
                StorageError::EncryptionFailed {
                    reason: e.to_string(),
                }
            })?;
        let mut noise = vec![0u8; 60];
        OsRng.fill_bytes(&mut noise);
        container.entropy_wrapped_vault_key_with_nonce = noise;

        payload.mnemonic_retained = Some(false);
        let updated_plain = Zeroizing::new(
            serde_json::to_vec(&payload).map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        );
        container.encrypted_profile_payload = crypto::encrypt_data(&profile_subkey, &updated_plain)
            .map_err(|e| StorageError::EncryptionFailed {
                reason: e.to_string(),
            })?;

        self.write_atomic(
            PROFILE_FILE_NAME,
            &serde_json::to_vec(&container)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;

        Ok(true)
    }

    /// Writes `.secondary_auth.json` using an already-decrypted `file_key` and the active
    /// `password_kdf_salt` (avoids redundant Argon2id derivation during transactional salt rekey).
    pub(crate) fn write_secondary_auth_slot_with_key(
        &mut self,
        file_key: &[u8],
        password_kdf_salt: &[u8; SALT_SIZE],
        secondary_secret: &str,
        scope: SecondaryScope,
        expected_user_id: &str,
    ) -> Result<(), StorageError> {
        if secondary_secret.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let mut sec_salt = [0u8; SALT_SIZE];
        OsRng.fill_bytes(&mut sec_salt);
        let sec_key = Zeroizing::new(derive_secondary_key(
            secondary_secret,
            &sec_salt,
            SECONDARY_KDF_M_KIB_DEFAULT,
            SECONDARY_KDF_T_COST_DEFAULT,
            SECONDARY_KDF_P_COST_DEFAULT,
        )?);
        let wrap_key = Zeroizing::new(super::key_manager::derive_secondary_wrap_key(
            &sec_key,
            password_kdf_salt,
        )?);
        let wrapped_file_key_with_nonce =
            crypto::encrypt_data(&wrap_key, file_key).map_err(|e| {
                StorageError::EncryptionFailed {
                    reason: e.to_string(),
                }
            })?;
        // DESIGN INTENT (not a vulnerability): CORE-017 cryptographically isolates ONLY MnemonicVaultPayload under
        // master_password. DailyPay and ReceiveOnly both require file_key/signing_key for bundle decryption and
        // WalletSeal signing; encrypted_scope_payload blocks blind/cross-profile tampering, not a PIN+disk attacker.
        let file_key_arr: [u8; KEY_SIZE] = file_key.try_into().map_err(|_| {
            StorageError::InvalidFormat("Invalid decrypted file_key length".to_string())
        })?;
        let scope_key = Zeroizing::new(derive_scope_auth_key(&file_key_arr));
        let binding = SecondaryScopeBinding {
            scope,
            user_id: expected_user_id.to_string(),
        };
        let scope_bytes = Zeroizing::new(
            serde_json::to_vec(&binding).map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        );
        let encrypted_scope_payload =
            crypto::encrypt_data(&scope_key, &scope_bytes).map_err(|e| {
                StorageError::EncryptionFailed {
                    reason: e.to_string(),
                }
            })?;
        let slot = SecondaryKeySlot {
            kdf_salt: sec_salt,
            m_kib: SECONDARY_KDF_M_KIB_DEFAULT,
            t_cost: SECONDARY_KDF_T_COST_DEFAULT,
            p_cost: SECONDARY_KDF_P_COST_DEFAULT,
            wrapped_file_key_with_nonce,
            encrypted_scope_payload,
        };
        let slot_bytes =
            serde_json::to_vec(&slot).map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        self.write_atomic(SECONDARY_AUTH_FILE_NAME, &slot_bytes)
    }

    /// Removes `.secondary_auth.json` unconditionally (e.g. after exceeding failed PIN strikes).
    /// Returns `true` if a secondary slot existed and was removed.
    pub fn wipe_secondary_auth_slot(&mut self) -> Result<bool, StorageError> {
        let slot_path = self.user_storage_path.join(SECONDARY_AUTH_FILE_NAME);
        if slot_path.try_exists()? {
            self.remove_durable(SECONDARY_AUTH_FILE_NAME)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// Decrypts and verifies the authentic `SecondaryScope` bound to `expected_user_id`.
    pub(crate) fn load_secondary_scope(
        &self,
        auth: &AuthMethod,
        expected_user_id: &str,
    ) -> Result<SecondaryScope, StorageError> {
        let slot = self
            .load_secondary_slot()?
            .ok_or(StorageError::AuthenticationFailed)?;
        let file_key = self.get_master_key_from_auth(auth)?;
        let scope_key = Zeroizing::new(derive_scope_auth_key(&file_key));
        let plain = Zeroizing::new(
            crypto::decrypt_data(&scope_key, &slot.encrypted_scope_payload)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let binding: SecondaryScopeBinding = serde_json::from_slice(&plain)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        if binding.user_id != expected_user_id {
            return Err(StorageError::AuthenticationFailed);
        }
        Ok(binding.scope)
    }

    pub(crate) fn derive_secondary_key_for_session(
        &self,
        secondary_secret: &str,
    ) -> Result<[u8; KEY_SIZE], StorageError> {
        if secondary_secret.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let slot = self
            .load_secondary_slot()?
            .ok_or(StorageError::AuthenticationFailed)?;
        derive_secondary_key(
            secondary_secret,
            &slot.kdf_salt,
            slot.m_kib,
            slot.t_cost,
            slot.p_cost,
        )
    }

    pub(crate) fn test_secondary_session_key(
        &self,
        session_key: &[u8; KEY_SIZE],
    ) -> Result<(), StorageError> {
        let profile_container = self.load_profile_container()?;
        let slot = self
            .load_secondary_slot()?
            .ok_or(StorageError::AuthenticationFailed)?;
        let wrap_key = Zeroizing::new(super::key_manager::derive_secondary_wrap_key(
            session_key,
            &profile_container.password_kdf_salt,
        )?);
        let _decrypted = Zeroizing::new(
            crypto::decrypt_data(&wrap_key, &slot.wrapped_file_key_with_nonce)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        Ok(())
    }

    pub(crate) fn verify_secondary_secret(
        &self,
        secret: &str,
        expected_user_id: &str,
    ) -> Result<SecondaryScope, StorageError> {
        let sk = Zeroizing::new(self.derive_secondary_key_for_session(secret)?);
        self.test_secondary_session_key(&sk)?;
        self.load_secondary_scope(&AuthMethod::SecondarySessionKey(*sk), expected_user_id)
    }

    pub fn profile_exists(&self) -> bool {
        self.user_storage_path.join(PROFILE_FILE_NAME).exists()
    }

    fn load_profile_payload_and_key(
        &self,
        auth: &AuthMethod,
    ) -> Result<
        (
            ProfilePayload,
            Zeroizing<[u8; KEY_SIZE]>,
            ProfileStorageContainer,
        ),
        StorageError,
    > {
        let profile_path = self.user_storage_path.join(PROFILE_FILE_NAME);
        let profile_container_bytes =
            read_file_if_exists(&profile_path)?.ok_or(StorageError::NotFound)?;
        let profile_container: ProfileStorageContainer =
            serde_json::from_slice(&profile_container_bytes)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        // Decrypt the master file key based on the authentication method.
        let secondary_slot = if matches!(
            auth,
            AuthMethod::Secondary(_) | AuthMethod::SecondarySessionKey(_)
        ) {
            self.load_secondary_slot()?
        } else {
            None
        };
        let file_key_bytes =
            get_file_key_with_secondary(auth, &profile_container, secondary_slot.as_ref())?;
        let file_key = Zeroizing::new(
            <[u8; KEY_SIZE]>::try_from(file_key_bytes.as_slice())
                .map_err(|_| StorageError::InvalidFormat("Invalid file key length".to_string()))?,
        );

        // Decrypt the payload containing the profile and private key.
        let profile_subkey = derive_file_subkey(&file_key, PROFILE_FILE_NAME);
        let payload_bytes = Zeroizing::new(
            crypto::decrypt_data(
                &profile_subkey,
                &profile_container.encrypted_profile_payload,
            )
            .map_err(|e| {
                StorageError::InvalidFormat(format!("Failed to decrypt profile payload: {}", e))
            })?,
        );
        let payload: ProfilePayload = serde_json::from_slice(&payload_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        // Enforce authentic secondary scope binding if unlocking via secondary credentials.
        if let Some(ref slot) = secondary_slot {
            let scope_key = Zeroizing::new(derive_scope_auth_key(&file_key));
            let scope_plain = Zeroizing::new(
                crypto::decrypt_data(&scope_key, &slot.encrypted_scope_payload)
                    .map_err(|_| StorageError::AuthenticationFailed)?,
            );
            let binding: SecondaryScopeBinding = serde_json::from_slice(&scope_plain)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
            if binding.user_id != payload.profile.user_id {
                return Err(StorageError::AuthenticationFailed);
            }
        }
        Ok((payload, file_key, profile_container))
    }

    /// Loads only `UserProfile` from `profile.enc`, tolerating corrupt `vouchers.enc` in sibling recovery (#3).
    pub(crate) fn load_profile_only(&self, auth: &AuthMethod) -> Result<UserProfile, StorageError> {
        self.read_generation()?;
        let (mut payload, _, _) = self.load_profile_payload_and_key(auth)?;
        Ok(std::mem::take(&mut payload.profile))
    }

    pub fn load_wallet(
        &self,
        auth: &AuthMethod,
    ) -> Result<(UserProfile, VoucherStore, UserIdentity), StorageError> {
        // Recovery is performed by the guarded AppService entry points before loading.
        // Reject malformed counters here as well; the counter does not select file versions.
        self.read_generation()?;

        let store_path = self.user_storage_path.join(VOUCHER_STORE_FILE_NAME);
        let (mut payload, file_key, profile_container) = self.load_profile_payload_and_key(auth)?;

        // Unwrap the cryptographically isolated mnemonic vault ONLY for primary/mnemonic auth.
        let mut mnemonic_vault: MnemonicVaultPayload = match auth {
            AuthMethod::Password(pw) => {
                let pw_key = Zeroizing::new(derive_key_from_password(
                    pw,
                    &profile_container.password_kdf_salt,
                )?);
                let vault_key_bytes = Zeroizing::new(
                    crypto::decrypt_data(
                        &pw_key,
                        &profile_container.password_wrapped_vault_key_with_nonce,
                    )
                    .map_err(|_| StorageError::AuthenticationFailed)?,
                );
                Self::decrypt_mnemonic_vault(&profile_container, &vault_key_bytes)?
            }
            AuthMethod::SessionKey(_) => MnemonicVaultPayload::default(),
            AuthMethod::Mnemonic(phrase, _, lang) => {
                if let Ok(entropy) = MnemonicProcessor::to_entropy(phrase, *lang) {
                    let entropy = Zeroizing::new(entropy);
                    let ent_key = Zeroizing::new(derive_key_from_entropy(
                        &entropy,
                        &profile_container.mnemonic_kdf_salt,
                    ));
                    if let Ok(vault_key_bytes) = crypto::decrypt_data(
                        &ent_key,
                        &profile_container.entropy_wrapped_vault_key_with_nonce,
                    ) {
                        let vault_key_bytes = Zeroizing::new(vault_key_bytes);
                        Self::decrypt_mnemonic_vault(&profile_container, &vault_key_bytes)?
                    } else {
                        MnemonicVaultPayload::default()
                    }
                } else {
                    MnemonicVaultPayload::default()
                }
            }
            AuthMethod::Secondary(_) | AuthMethod::SecondarySessionKey(_) => {
                MnemonicVaultPayload::default()
            }
            AuthMethod::RecoveryIdentity(rec_id) => {
                if let Some(ref entropy) = rec_id.mnemonic_entropy {
                    let ent_key = Zeroizing::new(derive_key_from_entropy(
                        entropy,
                        &profile_container.mnemonic_kdf_salt,
                    ));
                    if let Ok(vault_key_bytes) = crypto::decrypt_data(
                        &ent_key,
                        &profile_container.entropy_wrapped_vault_key_with_nonce,
                    ) {
                        let vault_key_bytes = Zeroizing::new(vault_key_bytes);
                        Self::decrypt_mnemonic_vault(&profile_container, &vault_key_bytes)?
                    } else {
                        MnemonicVaultPayload {
                            mnemonic_entropy: Some(entropy.clone()),
                            mnemonic_language: rec_id.mnemonic_language,
                            has_bip39_passphrase: rec_id.has_bip39_passphrase,
                        }
                    }
                } else {
                    MnemonicVaultPayload::default()
                }
            }
        };

        // Load the VoucherStore.
        let store = if let Some(store_container_bytes) = read_file_if_exists(&store_path)? {
            let expected_hash = profile_container
                .store_binding_hash
                .as_ref()
                .ok_or_else(|| {
                    StorageError::StateConflict(
                        "profile.enc does not carry an authenticated store_binding_hash \
                     (field stripped or pre-hardening container); refusing to load \
                     possibly rolled-back wallet state"
                            .to_string(),
                    )
                })?;
            let actual_hash = derive_store_binding_hash(&file_key, &store_container_bytes);
            if actual_hash != *expected_hash {
                return Err(StorageError::StateConflict(
                    "vouchers.enc does not match the store generation bound in \
                     profile.enc (possible rollback or torn write); refusing to \
                     load stale wallet state"
                        .to_string(),
                ));
            }

            let store_container: VoucherStorageContainer =
                serde_json::from_slice(&store_container_bytes)
                    .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
            let store_subkey = derive_file_subkey(&file_key, VOUCHER_STORE_FILE_NAME);
            let store_bytes = Zeroizing::new(
                crypto::decrypt_data(&store_subkey, &store_container.encrypted_store_payload)
                    .map_err(|e| {
                        StorageError::InvalidFormat(format!("Failed to decrypt store: {}", e))
                    })?,
            );

            serde_json::from_slice(&store_bytes)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?
        } else {
            // ARCHITECTURAL DESIGN REQUIREMENT (HMSEC-SA05-04 / tests/persistence/file_storage.rs):
            // Tolerant load when `vouchers.enc` is missing is an intentional, documented
            // design requirement (recovery-friendly empty-store default). Deletion/loss of
            // files is detected and reported by the signed Storage Integrity layer
            // (IntegrityReport::MissingItems) rather than bricking load_wallet.
            VoucherStore::default()
        };

        // Reconstruct the UserIdentity.
        let signing_key_bytes: &[u8; 32] = payload
            .signing_key_bytes
            .as_slice()
            .try_into()
            .map_err(|_| {
                StorageError::InvalidFormat("Invalid signing key length in storage".to_string())
            })?;
        let signing_key = SigningKey::from_bytes(signing_key_bytes);
        let public_key = signing_key.verifying_key();

        // TEMP-COMPAT(v0.13.1): remove before v1.0
        // Infer `mnemonic_retained` from the unwrapped vault when loading a v0.13.1 profile.
        let mnemonic_retained = payload
            .mnemonic_retained
            .unwrap_or_else(|| mnemonic_vault.mnemonic_entropy.is_some());

        let identity = UserIdentity {
            signing_key,
            public_key,
            user_id: payload.profile.user_id.clone(),
            mnemonic_entropy: mnemonic_vault.mnemonic_entropy.take(),
            mnemonic_language: mnemonic_vault.mnemonic_language,
            has_bip39_passphrase: mnemonic_vault.has_bip39_passphrase,
            mnemonic_retained,
        };

        Ok((std::mem::take(&mut payload.profile), store, identity))
    }

    fn write_profile_and_voucher_store_containers(
        &self,
        profile: &UserProfile,
        store: &VoucherStore,
        identity: &UserIdentity,
        auth: &AuthMethod,
    ) -> Result<Zeroizing<[u8; KEY_SIZE]>, StorageError> {
        create_dir_all_restricted(&self.user_storage_path)?;
        let profile_path = self.user_storage_path.join(PROFILE_FILE_NAME);

        let file_key: Zeroizing<[u8; KEY_SIZE]>;
        let mut profile_container: ProfileStorageContainer;

        let payload = ProfilePayload {
            profile: profile.clone(),
            signing_key_bytes: identity.signing_key.to_bytes().to_vec(),
            mnemonic_retained: Some(identity.mnemonic_retained),
        };

        match read_file_if_exists(&profile_path)? {
            None => {
                // Initial save: Generate all keys and salts.
                let mut new_file_key = Zeroizing::new([0u8; KEY_SIZE]);
                OsRng.fill_bytes(new_file_key.as_mut_slice());
                file_key = new_file_key;

                let mut pw_salt = [0u8; SALT_SIZE];
                OsRng.fill_bytes(&mut pw_salt);
                let password_key = Zeroizing::new(match auth {
                    AuthMethod::Password(p) => {
                        if p.is_empty() {
                            return Err(StorageError::EmptyPassword);
                        }
                        derive_key_from_password(p, &pw_salt)?
                    }
                    _ => {
                        return Err(StorageError::InvalidAuthMethod {
                            reason: "Only Password auth supported for initial save".to_string(),
                        });
                    }
                });
                let pw_wrapped_key = crypto::encrypt_data(&password_key, file_key.as_slice())
                    .map_err(|e| StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    })?;

                let mut mn_salt = [0u8; SALT_SIZE];
                OsRng.fill_bytes(&mut mn_salt);
                let mnemonic_key = Zeroizing::new(derive_key_from_signing_key(
                    &identity.signing_key,
                    &mn_salt,
                )?);
                let mn_wrapped_key = crypto::encrypt_data(&mnemonic_key, file_key.as_slice())
                    .map_err(|e| StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    })?;

                // Cryptographically isolated mnemonic vault (inaccessible to Secondary credentials)
                let mut vault_key = Zeroizing::new([0u8; KEY_SIZE]);
                OsRng.fill_bytes(vault_key.as_mut_slice());
                let vault_payload = MnemonicVaultPayload {
                    mnemonic_entropy: identity.mnemonic_entropy.clone(),
                    mnemonic_language: identity.mnemonic_language,
                    has_bip39_passphrase: identity.has_bip39_passphrase,
                };
                let vault_plain = Zeroizing::new(
                    serde_json::to_vec(&vault_payload)
                        .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
                );
                let encrypted_mnemonic_vault = crypto::encrypt_data(&vault_key, &vault_plain)
                    .map_err(|e| StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    })?;
                let password_wrapped_vault_key_with_nonce =
                    crypto::encrypt_data(&password_key, vault_key.as_slice()).map_err(|e| {
                        StorageError::EncryptionFailed {
                            reason: e.to_string(),
                        }
                    })?;
                let entropy_wrapped_vault_key_with_nonce =
                    if let Some(ref entropy) = identity.mnemonic_entropy {
                        let ent_key = Zeroizing::new(derive_key_from_entropy(entropy, &mn_salt));
                        crypto::encrypt_data(&ent_key, vault_key.as_slice()).map_err(|e| {
                            StorageError::EncryptionFailed {
                                reason: e.to_string(),
                            }
                        })?
                    } else {
                        // Fixed-length random noise (12-byte nonce + 32-byte key + 16-byte tag = 60 bytes)
                        let mut noise = vec![0u8; 60];
                        OsRng.fill_bytes(&mut noise);
                        noise
                    };

                let profile_plain = Zeroizing::new(
                    serde_json::to_vec(&payload)
                        .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
                );
                let profile_subkey = derive_file_subkey(&file_key, PROFILE_FILE_NAME);
                let profile_payload = crypto::encrypt_data(&profile_subkey, &profile_plain)
                    .map_err(|e| StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    })?;

                profile_container = ProfileStorageContainer {
                    password_kdf_salt: pw_salt,
                    password_wrapped_key_with_nonce: pw_wrapped_key,
                    mnemonic_kdf_salt: mn_salt,
                    mnemonic_wrapped_key_with_nonce: mn_wrapped_key,
                    encrypted_profile_payload: profile_payload,
                    password_wrapped_vault_key_with_nonce,
                    entropy_wrapped_vault_key_with_nonce,
                    encrypted_mnemonic_vault,
                    // Bound to the store generation below (HMSEC-SA05-04).
                    store_binding_hash: None,
                };
            }
            Some(existing_container_bytes) => {
                // Update an existing wallet: Load container, decrypt key, and encrypt new payload.
                // Mnemonic vault fields remain untouched on disk so Secondary sessions never overwrite them.
                let mut existing_container: ProfileStorageContainer =
                    serde_json::from_slice(&existing_container_bytes)
                        .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

                let secondary_slot = if matches!(
                    auth,
                    AuthMethod::Secondary(_) | AuthMethod::SecondarySessionKey(_)
                ) {
                    self.load_secondary_slot()?
                } else {
                    None
                };
                let decrypted_file_key = get_file_key_with_secondary(
                    auth,
                    &existing_container,
                    secondary_slot.as_ref(),
                )?;

                file_key = Zeroizing::new(
                    <[u8; KEY_SIZE]>::try_from(decrypted_file_key.as_slice())
                        .map_err(|_| StorageError::InvalidFormat("Invalid file key".to_string()))?,
                );

                let profile_plain = Zeroizing::new(
                    serde_json::to_vec(&payload)
                        .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
                );
                let profile_subkey = derive_file_subkey(&file_key, PROFILE_FILE_NAME);
                existing_container.encrypted_profile_payload =
                    crypto::encrypt_data(&profile_subkey, &profile_plain).map_err(|e| {
                        StorageError::EncryptionFailed {
                            reason: e.to_string(),
                        }
                    })?;
                profile_container = existing_container;
            }
        }

        // Save the VoucherStore.
        let store_plain = Zeroizing::new(
            serde_json::to_vec(store).map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        );
        let store_subkey = derive_file_subkey(&file_key, VOUCHER_STORE_FILE_NAME);
        let store_payload = crypto::encrypt_data(&store_subkey, &store_plain).map_err(|e| {
            StorageError::EncryptionFailed {
                reason: e.to_string(),
            }
        })?;
        let store_container = VoucherStorageContainer {
            encrypted_store_payload: store_payload,
        };

        // Bind the exact serialized store generation to this profile
        // generation (HMSEC-SA05-04/-07): the commitment is keyed under the
        // secret file key so a local attacker cannot recompute it over stale
        // bytes; a rolled-back or torn-written vouchers.enc is rejected on load.
        // IMPORTANT: preserve exact serialization order (vouchers.enc bytes →
        // HMAC → embed in profile.enc → atomic writes) for wire compatibility.
        let store_container_bytes = serde_json::to_vec(&store_container)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        profile_container.store_binding_hash =
            Some(derive_store_binding_hash(&file_key, &store_container_bytes));

        // Preserve the historical vouchers-before-profile replacement order.
        // The binding detects a torn pair; the generation counter cannot repair
        // one. Full AppService mutations recover it through the undo journal.
        self.write_atomic(VOUCHER_STORE_FILE_NAME, &store_container_bytes)?;
        self.write_atomic(
            PROFILE_FILE_NAME,
            &serde_json::to_vec(&profile_container)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;

        Ok(file_key)
    }

    pub fn save_wallet(
        &mut self,
        profile: &UserProfile,
        store: &VoucherStore,
        identity: &UserIdentity,
        auth: &AuthMethod,
    ) -> Result<(), StorageError> {
        self.write_profile_and_voucher_store_containers(profile, store, identity, auth)?;
        Ok(())
    }

    fn sync_profile_payload_mnemonic_retained(
        file_key: &[u8],
        container: &mut ProfileStorageContainer,
        retained: bool,
    ) -> Result<(), StorageError> {
        let file_key_arr: [u8; KEY_SIZE] = file_key
            .try_into()
            .map_err(|_| StorageError::InvalidFormat("Invalid file key length".to_string()))?;
        let profile_subkey = derive_file_subkey(&file_key_arr, PROFILE_FILE_NAME);
        let payload_bytes = Zeroizing::new(
            crypto::decrypt_data(&profile_subkey, &container.encrypted_profile_payload)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let mut payload: ProfilePayload = serde_json::from_slice(&payload_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        if payload.mnemonic_retained != Some(retained) {
            payload.mnemonic_retained = Some(retained);
            let updated_plain = Zeroizing::new(
                serde_json::to_vec(&payload)
                    .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
            );
            container.encrypted_profile_payload =
                crypto::encrypt_data(&profile_subkey, &updated_plain).map_err(|e| {
                    StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    }
                })?;
        }
        Ok(())
    }

    /// Re-wraps `file_key` and `vault_key` in `profile.enc` from `identity` to `new_password`
    /// and writes `profile.enc` atomically without touching `.secondary_auth.json` (`#13c`).
    pub(crate) fn reset_profile_password_container(
        &mut self,
        identity: &UserIdentity,
        new_password: &str,
    ) -> Result<(), StorageError> {
        if new_password.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let profile_path = self.user_storage_path.join(PROFILE_FILE_NAME);
        let container_bytes = read_file_if_exists(&profile_path)?.ok_or(StorageError::NotFound)?;
        let mut container: ProfileStorageContainer = serde_json::from_slice(&container_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        let mnemonic_key = Zeroizing::new(derive_key_from_signing_key(
            &identity.signing_key,
            &container.mnemonic_kdf_salt,
        )?);
        let file_key = Zeroizing::new(
            crypto::decrypt_data(&mnemonic_key, &container.mnemonic_wrapped_key_with_nonce)
                .map_err(|_| StorageError::AuthenticationFailed)?,
        );

        let mut new_pw_salt = [0u8; SALT_SIZE];
        OsRng.fill_bytes(&mut new_pw_salt);
        let new_password_key =
            Zeroizing::new(derive_key_from_password(new_password, &new_pw_salt)?);
        let new_pw_wrapped_key =
            crypto::encrypt_data(&new_password_key, &file_key).map_err(|e| {
                StorageError::EncryptionFailed {
                    reason: e.to_string(),
                }
            })?;

        // Re-wrap the isolated mnemonic vault under the new master password.
        if let Some(ref entropy) = identity.mnemonic_entropy {
            let ent_key = Zeroizing::new(derive_key_from_entropy(
                entropy,
                &container.mnemonic_kdf_salt,
            ));
            if let Ok(vault_key) =
                crypto::decrypt_data(&ent_key, &container.entropy_wrapped_vault_key_with_nonce)
            {
                let vault_key = Zeroizing::new(vault_key);
                container.password_wrapped_vault_key_with_nonce =
                    crypto::encrypt_data(&new_password_key, &vault_key).map_err(|e| {
                        StorageError::EncryptionFailed {
                            reason: e.to_string(),
                        }
                    })?;
            } else {
                let mut fresh_vault_key = Zeroizing::new([0u8; KEY_SIZE]);
                OsRng.fill_bytes(fresh_vault_key.as_mut_slice());
                let vault_payload = MnemonicVaultPayload {
                    mnemonic_entropy: Some(entropy.clone()),
                    mnemonic_language: identity.mnemonic_language,
                    has_bip39_passphrase: identity.has_bip39_passphrase,
                };
                let vault_plain = Zeroizing::new(
                    serde_json::to_vec(&vault_payload)
                        .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
                );
                container.encrypted_mnemonic_vault =
                    crypto::encrypt_data(&fresh_vault_key, &vault_plain).map_err(|e| {
                        StorageError::EncryptionFailed {
                            reason: e.to_string(),
                        }
                    })?;
                container.password_wrapped_vault_key_with_nonce =
                    crypto::encrypt_data(&new_password_key, fresh_vault_key.as_slice()).map_err(
                        |e| StorageError::EncryptionFailed {
                            reason: e.to_string(),
                        },
                    )?;
                container.entropy_wrapped_vault_key_with_nonce =
                    crypto::encrypt_data(&ent_key, fresh_vault_key.as_slice()).map_err(|e| {
                        StorageError::EncryptionFailed {
                            reason: e.to_string(),
                        }
                    })?;
            }
            Self::sync_profile_payload_mnemonic_retained(&file_key, &mut container, true)?;
        } else {
            let mut fresh_vault_key = Zeroizing::new([0u8; KEY_SIZE]);
            OsRng.fill_bytes(fresh_vault_key.as_mut_slice());
            let empty_vault = Zeroizing::new(
                serde_json::to_vec(&MnemonicVaultPayload::default())
                    .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
            );
            container.encrypted_mnemonic_vault =
                crypto::encrypt_data(&fresh_vault_key, &empty_vault).map_err(|e| {
                    StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    }
                })?;
            container.password_wrapped_vault_key_with_nonce =
                crypto::encrypt_data(&new_password_key, fresh_vault_key.as_slice()).map_err(
                    |e| StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    },
                )?;
            let mut noise = vec![0u8; 60];
            OsRng.fill_bytes(&mut noise);
            container.entropy_wrapped_vault_key_with_nonce = noise;

            // Keep encrypted ProfilePayload.mnemonic_retained consistent with the wiped vault.
            Self::sync_profile_payload_mnemonic_retained(&file_key, &mut container, false)?;
        }

        container.password_kdf_salt = new_pw_salt;
        container.password_wrapped_key_with_nonce = new_pw_wrapped_key;

        // Write updated profile WITHOUT removing prior secondary auth slot so
        // callers inside a `WalletTransaction` can defer the wipe until after commit (`#13c`).
        self.write_atomic(
            PROFILE_FILE_NAME,
            &serde_json::to_vec(&container)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;

        Ok(())
    }

    pub(crate) fn reset_password(
        &mut self,
        identity: &UserIdentity,
        new_password: &str,
    ) -> Result<(), StorageError> {
        self.reset_profile_password_container(identity, new_password)?;
        self.remove_durable(SECONDARY_AUTH_FILE_NAME)?;
        Ok(())
    }

    /// Re-wraps `file_key` and `vault_key` in `profile.enc` from `old_password` to
    /// `new_password` with a fresh `password_kdf_salt` and writes `profile.enc` atomically
    /// without touching `.secondary_auth.json`.
    ///
    /// Returns `(new_password_key, new_pw_salt, file_key)` so callers (e.g. `enable_secondary_auth`)
    /// can bind a new secondary slot to the fresh salt without a redundant Argon2id derivation.
    /// Keeping `.secondary_auth.json` untouched until transaction commit allows
    /// `WalletTransaction::abort` to roll back cleanly on intermediate failures.
    pub(crate) fn rekey_profile_password_container(
        &mut self,
        old_password: &str,
        new_password: &str,
    ) -> Result<RekeyedPasswordMaterial, StorageError> {
        if old_password.is_empty() || new_password.is_empty() {
            return Err(StorageError::EmptyPassword);
        }
        let profile_path = self.user_storage_path.join(PROFILE_FILE_NAME);
        let container_bytes = read_file_if_exists(&profile_path)?.ok_or(StorageError::NotFound)?;
        let mut container: ProfileStorageContainer = serde_json::from_slice(&container_bytes)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        let old_password_key = Zeroizing::new(derive_key_from_password(
            old_password,
            &container.password_kdf_salt,
        )?);
        let file_key = Zeroizing::new(
            crypto::decrypt_data(
                &old_password_key,
                &container.password_wrapped_key_with_nonce,
            )
            .map_err(|_| StorageError::AuthenticationFailed)?,
        );
        let vault_key = Zeroizing::new(
            crypto::decrypt_data(
                &old_password_key,
                &container.password_wrapped_vault_key_with_nonce,
            )
            .map_err(|_| StorageError::AuthenticationFailed)?,
        );

        let mut new_pw_salt = [0u8; SALT_SIZE];
        OsRng.fill_bytes(&mut new_pw_salt);
        let new_password_key =
            Zeroizing::new(derive_key_from_password(new_password, &new_pw_salt)?);
        let new_pw_wrapped_key =
            crypto::encrypt_data(&new_password_key, &file_key).map_err(|e| {
                StorageError::EncryptionFailed {
                    reason: e.to_string(),
                }
            })?;
        let new_pw_wrapped_vault_key = crypto::encrypt_data(&new_password_key, &vault_key)
            .map_err(|e| StorageError::EncryptionFailed {
                reason: e.to_string(),
            })?;

        container.password_kdf_salt = new_pw_salt;
        container.password_wrapped_key_with_nonce = new_pw_wrapped_key;
        container.password_wrapped_vault_key_with_nonce = new_pw_wrapped_vault_key;

        self.write_atomic(
            PROFILE_FILE_NAME,
            &serde_json::to_vec(&container)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;

        Ok(RekeyedPasswordMaterial {
            password_key: new_password_key,
            password_salt: new_pw_salt,
            file_key,
        })
    }

    pub fn load_known_fingerprints(
        &self,
        auth: &AuthMethod,
    ) -> Result<KnownFingerprints, StorageError> {
        Ok(self
            .load_encrypted_payload::<KnownFingerprints>(KNOWN_FINGERPRINTS_FILE_NAME, auth)?
            .unwrap_or_default())
    }

    pub fn save_known_fingerprints(
        &mut self,
        auth: &AuthMethod,
        fingerprints: &KnownFingerprints,
    ) -> Result<(), StorageError> {
        self.save_encrypted_payload(KNOWN_FINGERPRINTS_FILE_NAME, auth, fingerprints)
    }

    pub fn load_own_fingerprints(
        &self,
        auth: &AuthMethod,
    ) -> Result<OwnFingerprints, StorageError> {
        Ok(self
            .load_encrypted_payload::<OwnFingerprints>(OWN_FINGERPRINTS_FILE_NAME, auth)?
            .unwrap_or_default())
    }

    pub fn save_own_fingerprints(
        &mut self,
        auth: &AuthMethod,
        fingerprints: &OwnFingerprints,
    ) -> Result<(), StorageError> {
        self.save_encrypted_payload(OWN_FINGERPRINTS_FILE_NAME, auth, fingerprints)
    }

    pub fn load_bundle_metadata(
        &self,
        auth: &AuthMethod,
    ) -> Result<BundleMetadataStore, StorageError> {
        Ok(self
            .load_encrypted_payload::<BundleMetadataStore>(BUNDLE_META_FILE_NAME, auth)?
            .unwrap_or_default())
    }

    pub fn save_bundle_metadata(
        &mut self,
        auth: &AuthMethod,
        metadata: &BundleMetadataStore,
    ) -> Result<(), StorageError> {
        self.save_encrypted_payload(BUNDLE_META_FILE_NAME, auth, metadata)
    }

    pub fn load_proofs(&self, auth: &AuthMethod) -> Result<ProofStore, StorageError> {
        Ok(self
            .load_encrypted_payload::<ProofStore>(PROOF_STORE_FILE_NAME, auth)?
            .unwrap_or_default())
    }

    pub fn save_proofs(
        &mut self,
        auth: &AuthMethod,
        proof_store: &ProofStore,
    ) -> Result<(), StorageError> {
        if proof_store.proofs.is_empty() {
            self.get_master_key_from_auth(auth)?;
            let proof_path = self.user_storage_path.join(PROOF_STORE_FILE_NAME);
            if proof_path.try_exists()? {
                self.remove_durable(PROOF_STORE_FILE_NAME)?;
            }
            return Ok(());
        }
        self.save_encrypted_payload(PROOF_STORE_FILE_NAME, auth, proof_store)
    }

    fn load_non_sealed_json_or_reset<T: serde::de::DeserializeOwned + Default>(
        &self,
        tier: StorageTier,
        auth: &AuthMethod,
        name: &str,
    ) -> Result<T, StorageError> {
        // Authenticate against `profile.enc` first so wrong credentials always fail closed,
        // while corrupt non-sealed `Cache`/`DeviceState` blobs reset cleanly instead of blocking login (#5).
        let _ = self.get_master_key_from_auth(auth)?;
        match self.load_blob(tier, auth, name) {
            Ok(bytes) => match serde_json::from_slice(&bytes) {
                Ok(parsed) => Ok(parsed),
                Err(err) => {
                    log::warn!(
                        "[FileStorage] Resetting corrupt JSON in {:?}/{}: {}",
                        tier,
                        name,
                        err
                    );
                    Ok(T::default())
                }
            },
            Err(StorageError::NotFound) => Ok(T::default()),
            Err(
                err @ (StorageError::IntegrityViolation(_)
                | StorageError::InvalidDataBlockName { .. }),
            ) => Err(err),
            Err(err @ StorageError::Io(_)) if tier == StorageTier::DeviceState => Err(err),
            Err(err) => {
                log::warn!(
                    "[FileStorage] Resetting unreadable {:?}/{} blob: {}",
                    tier,
                    name,
                    err
                );
                Ok(T::default())
            }
        }
    }

    /// Loads the single-pot offline gossip cache from `StorageTier::Cache`.
    /// Missing or corrupt cache blobs reset cleanly to an empty cache (never fail-closed).
    pub fn load_gossip_cache(&self, auth: &AuthMethod) -> Result<OfflineGossipCache, StorageError> {
        self.load_non_sealed_json_or_reset(StorageTier::Cache, auth, GOSSIP_CACHE_BLOB_NAME)
    }

    /// Persists Law-1 non-sealed wallet state (`gossip_cache`, `witness_proof_store`)
    /// strictly after sealed state and `WalletSeal` have durably committed.
    pub fn persist_non_sealed_tiers(
        &mut self,
        auth: &AuthMethod,
        wallet: &crate::wallet::Wallet,
    ) -> Result<(), StorageError> {
        let witness_res = self.save_witness_proofs(auth, &wallet.witness_proof_store);
        let gossip_res = self.save_gossip_cache(auth, &wallet.gossip_cache);
        witness_res.and(gossip_res)
    }

    fn reject_reserved_internal_blob_name(
        tier: StorageTier,
        name: &str,
    ) -> Result<(), StorageError> {
        let reserved = matches!(
            (tier, name),
            (StorageTier::DeviceState, n) if n.eq_ignore_ascii_case(WITNESS_PROOFS_BLOB_NAME)
        ) || matches!(
            (tier, name),
            (StorageTier::Cache, n) if n.eq_ignore_ascii_case(GOSSIP_CACHE_BLOB_NAME)
        );
        if reserved {
            return Err(StorageError::InvalidFormat(format!(
                "Blob name '{}' in {:?} tier is reserved for internal core state",
                name, tier
            )));
        }
        Ok(())
    }

    /// Saves the single-pot offline gossip cache to `StorageTier::Cache` (never touches `WalletSeal` or backups).
    pub fn save_gossip_cache(
        &mut self,
        auth: &AuthMethod,
        gossip: &OfflineGossipCache,
    ) -> Result<(), StorageError> {
        if gossip.is_empty() {
            let _ = self.delete_blob_internal(StorageTier::Cache, GOSSIP_CACHE_BLOB_NAME)?;
            return Ok(());
        }
        let bytes =
            serde_json::to_vec(gossip).map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        self.save_blob_internal(StorageTier::Cache, auth, GOSSIP_CACHE_BLOB_NAME, &bytes)
    }

    /// Loads the separated foreign witness proof store from `StorageTier::DeviceState`.
    /// Missing or corrupt blobs reset cleanly after password authentication instead of locking login (#5).
    pub fn load_witness_proofs(
        &self,
        auth: &AuthMethod,
    ) -> Result<WitnessProofStore, StorageError> {
        self.load_non_sealed_json_or_reset(StorageTier::DeviceState, auth, WITNESS_PROOFS_BLOB_NAME)
    }

    /// Saves the separated foreign witness proof store to `StorageTier::DeviceState`
    /// (survives cache clear, never enters `WalletSeal` or `Sealed` backups).
    pub fn save_witness_proofs(
        &mut self,
        auth: &AuthMethod,
        witness_store: &WitnessProofStore,
    ) -> Result<(), StorageError> {
        if witness_store.is_empty() {
            let _ =
                self.delete_blob_internal(StorageTier::DeviceState, WITNESS_PROOFS_BLOB_NAME)?;
            return Ok(());
        }
        let bytes = serde_json::to_vec(witness_store)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        self.save_blob_internal(
            StorageTier::DeviceState,
            auth,
            WITNESS_PROOFS_BLOB_NAME,
            &bytes,
        )
    }

    pub(crate) fn validate_data_block_name(name: &str) -> Result<(), StorageError> {
        if name.is_empty()
            || name.len() > 200
            || name.starts_with('.')
            || name.contains('/')
            || name.contains('\\')
            || name.contains("..")
            || name.contains('\0')
            || name.chars().any(|c| c.is_control())
        {
            return Err(StorageError::InvalidDataBlockName {
                name: name.to_string(),
            });
        }
        Ok(())
    }

    fn save_encrypted_blob_at(
        &self,
        auth: &AuthMethod,
        filename: &str,
        data: &[u8],
    ) -> Result<(), StorageError> {
        if data
            .len()
            .checked_add(AEAD_OVERHEAD_BYTES)
            .is_none_or(|n| n > MAX_STORAGE_FILE_BYTES)
        {
            return Err(StorageError::InvalidFormat(format!(
                "Encrypted blob '{}' exceeds {} byte limit",
                filename, MAX_STORAGE_FILE_BYTES
            )));
        }
        let master_key = self.get_master_key_from_auth(auth)?;
        let subkey = derive_file_subkey(&master_key, filename);
        let ciphertext =
            crypto::encrypt_data(&subkey, data).map_err(|e| StorageError::EncryptionFailed {
                reason: e.to_string(),
            })?;
        self.write_atomic(filename, &ciphertext)?;
        Ok(())
    }

    fn load_encrypted_blob_at(
        &self,
        auth: &AuthMethod,
        filename: &str,
    ) -> Result<Vec<u8>, StorageError> {
        let master_key = self.get_master_key_from_auth(auth)?;
        let subkey = derive_file_subkey(&master_key, filename);
        let path = self.user_storage_path.join(filename);
        let ciphertext = read_file_if_exists(&path)?.ok_or(StorageError::NotFound)?;
        crypto::decrypt_data(&subkey, &ciphertext).map_err(|_| StorageError::AuthenticationFailed)
    }

    pub(crate) fn tier_relative_path(
        tier: StorageTier,
        name: &str,
    ) -> Result<String, StorageError> {
        Self::validate_data_block_name(name)?;
        Ok(match tier {
            StorageTier::Sealed => format!("generic_{name}.enc"),
            StorageTier::DeviceState => format!("{DEVICE_DIR_NAME}/{name}.enc"),
            StorageTier::Cache => format!("{CACHE_DIR_NAME}/{name}.enc"),
        })
    }

    pub(crate) fn ensure_safe_tier_dir(&self, tier: StorageTier) -> Result<(), StorageError> {
        match fs::symlink_metadata(&self.user_storage_path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Profile directory {} is a symlink or non-directory",
                        self.user_storage_path.display()
                    )));
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => return Err(StorageError::from(err)),
        }
        let sub_dir = match tier {
            StorageTier::Sealed => return Ok(()),
            StorageTier::DeviceState => self.user_storage_path.join(DEVICE_DIR_NAME),
            StorageTier::Cache => self.user_storage_path.join(CACHE_DIR_NAME),
        };
        match fs::symlink_metadata(&sub_dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Storage tier path {} is a symlink or non-directory",
                        sub_dir.display()
                    )));
                }
                Ok(())
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(err) => Err(StorageError::from(err)),
        }
    }

    /// Stores an encrypted named blob in the specified [`StorageTier`].
    pub fn save_blob(
        &mut self,
        tier: StorageTier,
        auth: &AuthMethod,
        name: &str,
        data: &[u8],
    ) -> Result<(), StorageError> {
        Self::reject_reserved_internal_blob_name(tier, name)?;
        self.save_blob_internal(tier, auth, name, data)
    }

    fn save_blob_internal(
        &mut self,
        tier: StorageTier,
        auth: &AuthMethod,
        name: &str,
        data: &[u8],
    ) -> Result<(), StorageError> {
        let rel_path = Self::tier_relative_path(tier, name)?;
        self.ensure_safe_tier_dir(tier)?;
        let dest = self.user_storage_path.join(&rel_path);
        match fs::symlink_metadata(&dest) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Refusing non-regular file or symlink at {}",
                        dest.display()
                    )));
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => return Err(StorageError::from(err)),
        }
        self.save_encrypted_blob_at(auth, &rel_path, data)
    }

    /// Loads and decrypts a named blob from the specified [`StorageTier`].
    pub fn load_blob(
        &self,
        tier: StorageTier,
        auth: &AuthMethod,
        name: &str,
    ) -> Result<Vec<u8>, StorageError> {
        let rel_path = Self::tier_relative_path(tier, name)?;
        self.ensure_safe_tier_dir(tier)?;
        self.load_encrypted_blob_at(auth, &rel_path)
    }

    /// Deletes a named blob from the specified [`StorageTier`], returning `true` if it existed.
    pub fn delete_blob(&mut self, tier: StorageTier, name: &str) -> Result<bool, StorageError> {
        Self::reject_reserved_internal_blob_name(tier, name)?;
        self.delete_blob_internal(tier, name)
    }

    fn delete_blob_internal(
        &mut self,
        tier: StorageTier,
        name: &str,
    ) -> Result<bool, StorageError> {
        let rel_path = Self::tier_relative_path(tier, name)?;
        self.ensure_safe_tier_dir(tier)?;
        let path = self.user_storage_path.join(&rel_path);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Refusing non-regular file or symlink at {}",
                        path.display()
                    )));
                }
                self.remove_durable(&rel_path)?;
                Ok(true)
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(err) => Err(StorageError::from(err)),
        }
    }

    /// Lists all named blobs stored in the specified [`StorageTier`], sorted by logical name.
    pub fn list_blobs(&self, tier: StorageTier) -> Result<Vec<StorageBlobEntry>, StorageError> {
        self.ensure_safe_tier_dir(tier)?;
        let dir = match tier {
            StorageTier::Sealed => self.user_storage_path.clone(),
            StorageTier::DeviceState => self.user_storage_path.join(DEVICE_DIR_NAME),
            StorageTier::Cache => self.user_storage_path.join(CACHE_DIR_NAME),
        };
        let entries = match fs::read_dir(&dir) {
            Ok(e) => e,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
            Err(err) => return Err(StorageError::from(err)),
        };

        let mut out = Vec::new();
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink() {
                return Err(StorageError::IntegrityViolation(format!(
                    "Refusing symlink inside storage tier at {}",
                    path.display()
                )));
            }
            if !meta.file_type().is_file() {
                if tier == StorageTier::Sealed {
                    continue;
                }
                return Err(StorageError::IntegrityViolation(format!(
                    "Refusing non-regular entry inside storage tier at {}",
                    path.display()
                )));
            }
            let Some(fname) = entry.file_name().to_str().map(str::to_owned) else {
                continue;
            };
            if fname.starts_with('.')
                || crate::storage::wallet_transaction::is_recognized_temp_file(&fname)
                || fname.contains(".tmp.")
            {
                continue;
            }
            let logical_opt = match tier {
                StorageTier::Sealed => fname
                    .strip_prefix("generic_")
                    .and_then(|s| s.strip_suffix(".enc")),
                StorageTier::DeviceState | StorageTier::Cache => fname.strip_suffix(".enc"),
            };
            let Some(logical) = logical_opt else {
                continue;
            };
            if Self::validate_data_block_name(logical).is_err() {
                continue;
            }
            let modified_at_secs = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| d.as_secs())
                .unwrap_or(0);
            out.push(StorageBlobEntry {
                name: logical.to_string(),
                size_bytes: meta.len(),
                modified_at_secs,
            });
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    /// Removes all files inside `<profile>/cache/`, leaving `device/` and `Sealed` files untouched.
    pub fn clear_cache_dir(&mut self) -> Result<usize, StorageError> {
        self.ensure_safe_tier_dir(StorageTier::Cache)?;
        let cache_dir = self.user_storage_path.join(CACHE_DIR_NAME);
        let entries = match fs::read_dir(&cache_dir) {
            Ok(e) => e,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(0),
            Err(err) => return Err(StorageError::from(err)),
        };

        let mut removed = 0usize;
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)?;
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(StorageError::IntegrityViolation(format!(
                    "Refusing symlink or non-regular entry in cache at {}",
                    path.display()
                )));
            }
            fs::remove_file(&path)?;
            removed += 1;
        }
        self.sync_directory(&cache_dir)?;
        Ok(removed)
    }

    /// Computes disk footprint across `Sealed` (including L1 files, `events/`, `seal.enc`,
    /// `storage_integrity.json`, and `generic_*.enc`), `DeviceState` (`device/`), and `Cache` (`cache/`).
    pub fn compute_storage_usage_summary(&self) -> Result<StorageUsageSummary, StorageError> {
        self.ensure_safe_tier_dir(StorageTier::Sealed)?;
        let mut summary = StorageUsageSummary::default();

        match fs::read_dir(&self.user_storage_path) {
            Ok(entries) => {
                for entry in entries {
                    let entry = entry?;
                    let path = entry.path();
                    let meta = fs::symlink_metadata(&path)?;
                    if meta.file_type().is_symlink() {
                        return Err(StorageError::IntegrityViolation(format!(
                            "Refusing symlink inside profile directory at {}",
                            path.display()
                        )));
                    }
                    if !meta.file_type().is_file() {
                        continue;
                    }
                    let name = entry.file_name();
                    let name_str = name.to_string_lossy();
                    if !(crate::storage::integrity::is_integrity_tracked_root_file(&name_str)
                        || name_str == crate::models::storage_integrity::INTEGRITY_FILE_NAME
                        || name_str == SEAL_FILE_NAME)
                    {
                        continue;
                    }
                    summary.sealed_bytes = summary.sealed_bytes.saturating_add(meta.len());
                    summary.sealed_file_count = summary.sealed_file_count.saturating_add(1);
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(summary),
            Err(err) => return Err(StorageError::from(err)),
        }

        let events_dir = self.user_storage_path.join(EVENTS_DIR_NAME);
        match fs::symlink_metadata(&events_dir) {
            Ok(dir_meta) => {
                if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
                    return Err(StorageError::IntegrityViolation(
                        "events path must be a regular directory".to_string(),
                    ));
                }
                for entry in fs::read_dir(&events_dir)? {
                    let entry = entry?;
                    let path = entry.path();
                    let meta = fs::symlink_metadata(&path)?;
                    if meta.file_type().is_symlink() {
                        return Err(StorageError::IntegrityViolation(format!(
                            "Refusing symlink inside events directory at {}",
                            path.display()
                        )));
                    }
                    if meta.file_type().is_file()
                        && crate::storage::integrity::is_integrity_tracked_event_file(
                            &entry.file_name().to_string_lossy(),
                        )
                    {
                        summary.sealed_bytes = summary.sealed_bytes.saturating_add(meta.len());
                        summary.sealed_file_count = summary.sealed_file_count.saturating_add(1);
                    }
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => return Err(StorageError::from(err)),
        }

        for entry in self.list_blobs(StorageTier::DeviceState)? {
            summary.device_state_bytes =
                summary.device_state_bytes.saturating_add(entry.size_bytes);
            summary.device_state_file_count = summary.device_state_file_count.saturating_add(1);
        }
        for entry in self.list_blobs(StorageTier::Cache)? {
            summary.cache_bytes = summary.cache_bytes.saturating_add(entry.size_bytes);
            summary.cache_file_count = summary.cache_file_count.saturating_add(1);
        }

        Ok(summary)
    }

    /// Measures the current byte size of `Sealed` core storage files against the 16 MiB budget.
    pub(crate) fn measure_hot_scope_bytes(&self) -> usize {
        self.compute_storage_usage_summary()
            .map(|s| usize::try_from(s.sealed_bytes).unwrap_or(usize::MAX))
            .unwrap_or(0)
    }

    pub fn test_session_key(&self, session_key: &[u8; 32]) -> Result<(), StorageError> {
        let profile_container = self.load_profile_container()?;

        let _decrypted = Zeroizing::new(
            crypto::decrypt_data(
                session_key,
                &profile_container.password_wrapped_key_with_nonce,
            )
            .map_err(|_| StorageError::AuthenticationFailed)?,
        );

        Ok(())
    }

    // --- Lock Logic (delegated) ---

    pub fn lock(&self) -> Result<bool, StorageError> {
        let newly_locked = crate::storage::lock::acquire_lock(self)?;
        if newly_locked {
            self.adopt_session_lock();
        }
        Ok(newly_locked)
    }

    pub(crate) fn adopt_session_lock(&self) {
        let mut owned = self
            .owned_lock_key
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if owned.is_none() {
            *owned = Some(crate::storage::lock::register_session_lock(self));
        }
    }

    pub fn unlock(&self) -> Result<(), StorageError> {
        let owned = self
            .owned_lock_key
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
        if let Some(canonical) = owned {
            crate::storage::lock::release_session_lock(self, canonical)
        } else {
            crate::storage::lock::release_lock(self)
        }
    }

    pub fn get_lock_file_path(&self) -> &std::path::PathBuf {
        &self.lock_file_path
    }

    pub fn read_generation(&self) -> Result<u64, StorageError> {
        let path = self.user_storage_path.join(".wallet.generation");
        let Some(bytes) = read_file_bounded_if_exists(&path, MAX_GENERATION_FILE_BYTES)? else {
            return Ok(0);
        };
        let content = String::from_utf8(bytes).map_err(|e| {
            StorageError::InvalidFormat(format!("Invalid UTF-8 in generation counter: {}", e))
        })?;
        let gen_count = content.trim().parse::<u64>().map_err(|e| {
            StorageError::InvalidFormat(format!("Failed to parse generation counter: {}", e))
        })?;
        Ok(gen_count)
    }

    pub fn write_generation(&mut self, expected: u64, new: u64) -> Result<(), StorageError> {
        create_dir_all_restricted(&self.user_storage_path)?;
        let current = self.read_generation()?;
        if current != expected {
            return Err(StorageError::StateConflict(format!(
                "Generation counter mismatch: expected {}, found {}",
                expected, current
            )));
        }
        self.write_atomic(".wallet.generation", new.to_string().as_bytes())
    }

    pub fn advance_generation(&mut self, expected: u64) -> Result<u64, StorageError> {
        let next = expected
            .checked_add(1)
            .ok_or_else(|| StorageError::StateConflict("Generation exhausted".to_string()))?;
        self.write_generation(expected, next)?;
        Ok(next)
    }

    /// Writes wallet containers and advances the optimistic concurrency generation.
    ///
    /// Individual files use durable replacement. This low-level API alone does
    /// not provide crash atomicity across files or include seal/integrity updates.
    /// `TransactionOrchestrator` wraps full wallet mutations in an authenticated
    /// undo transaction covering the closure, these writes, and seal/integrity.
    /// The generation counter is a concurrency token, not a recovery manifest.
    /// Container serialization and the profile/voucher store binding remain stable.
    pub fn commit_wallet_atomic(
        &mut self,
        wallet: &mut crate::wallet::Wallet,
        identity: &crate::models::profile::UserIdentity,
        auth: &AuthMethod,
    ) -> Result<(), StorageError> {
        // --- Generation check (optimistic concurrency) ---
        let current_generation = self.read_generation()?;
        if current_generation != wallet.loaded_generation {
            return Err(StorageError::StateConflict(
                "State was modified externally!".to_string(),
            ));
        }
        let new_generation = current_generation.checked_add(1).ok_or_else(|| {
            StorageError::StateConflict("Wallet generation exhausted".to_string())
        })?;

        let file_key = self.write_profile_and_voucher_store_containers(
            &wallet.profile,
            &wallet.voucher_store,
            identity,
            auth,
        )?;

        // --- 2. Staging: write all remaining containers atomically via tmp+rename ---

        // Helper to stage an encrypted store with its per-file derived subkey
        let stage_store =
            |this: &Self, rel: &str, plain_bytes: Vec<u8>| -> Result<(), StorageError> {
                let plain_bytes = Zeroizing::new(plain_bytes);
                let subkey = derive_file_subkey(&file_key, rel);
                let enc = crypto::encrypt_data(&subkey, &plain_bytes).map_err(|e| {
                    StorageError::EncryptionFailed {
                        reason: e.to_string(),
                    }
                })?;
                let container = EncryptedStorageContainer {
                    encrypted_store_payload: enc,
                };
                let data = serde_json::to_vec(&container)
                    .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
                this.write_atomic(rel, &data)
            };

        // Bundle metadata
        stage_store(
            self,
            BUNDLE_META_FILE_NAME,
            serde_json::to_vec(&wallet.bundle_meta_store)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;
        // Known fingerprints
        stage_store(
            self,
            KNOWN_FINGERPRINTS_FILE_NAME,
            serde_json::to_vec(&wallet.known_fingerprints)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;
        // Own fingerprints
        stage_store(
            self,
            OWN_FINGERPRINTS_FILE_NAME,
            serde_json::to_vec(&wallet.own_fingerprints)
                .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
        )?;
        // Proofs (may be empty → delete file if present, matching save_proofs semantics)
        if wallet.proof_store.proofs.is_empty() {
            let proof_path = self.user_storage_path.join(PROOF_STORE_FILE_NAME);
            if proof_path.try_exists()? {
                self.remove_durable(PROOF_STORE_FILE_NAME)?;
            }
        } else {
            stage_store(
                self,
                PROOF_STORE_FILE_NAME,
                serde_json::to_vec(&wallet.proof_store)
                    .map_err(|e| StorageError::InvalidFormat(e.to_string()))?,
            )?;
        }
        // Events: staging via append_events (uses same file_key now on disk)
        if !wallet.pending_events.is_empty() {
            self.append_events(auth, &wallet.pending_events)?;
        }

        // --- 3. Commit-Punkt: generation bump as atomic commit (Sealed L1 only) ---
        self.write_generation(current_generation, new_generation)?;
        wallet.loaded_generation = new_generation;

        // --- 4. Clear pending_events after durable commit ---
        if !wallet.pending_events.is_empty() {
            wallet.pending_events.clear();
        }

        Ok(())
    }

    pub fn save_seal(
        &mut self,
        auth: &AuthMethod,
        record: &crate::models::seal::LocalSealRecord,
    ) -> Result<(), StorageError> {
        self.save_encrypted_payload(SEAL_FILE_NAME, auth, record)
    }

    pub fn load_seal(
        &self,
        auth: &AuthMethod,
    ) -> Result<Option<crate::models::seal::LocalSealRecord>, StorageError> {
        let Some(plain) = super::encrypted_store::load_encrypted_bytes(self, SEAL_FILE_NAME, auth)?
        else {
            return Ok(None);
        };
        crate::models::seal::LocalSealRecord::from_json_bytes(&plain).map(Some)
    }

    pub fn get_item_hash(&self, name: &str) -> Result<String, StorageError> {
        crate::storage::integrity::get_item_hash(self, name)
    }

    pub fn save_integrity(
        &mut self,
        record: &crate::models::storage_integrity::LocalIntegrityRecord,
    ) -> Result<(), StorageError> {
        let json = serde_json::to_vec_pretty(record)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;
        self.write_atomic(crate::models::storage_integrity::INTEGRITY_FILE_NAME, &json)
    }

    pub fn load_integrity(
        &self,
    ) -> Result<Option<crate::models::storage_integrity::LocalIntegrityRecord>, StorageError> {
        let path = self
            .user_storage_path
            .join(crate::models::storage_integrity::INTEGRITY_FILE_NAME);
        let Some(json) = read_file_if_exists(&path)? else {
            return Ok(None);
        };
        let record = serde_json::from_slice(&json)
            .map_err(|e| StorageError::InvalidFormat(e.to_string()))?;

        Ok(Some(record))
    }

    pub fn get_all_item_hashes(
        &self,
    ) -> Result<std::collections::HashMap<String, String>, StorageError> {
        crate::storage::integrity::get_all_item_hashes(self)
    }

    pub fn append_events(
        &mut self,
        auth: &AuthMethod,
        events: &[crate::models::wallet_event::WalletEvent],
    ) -> Result<(), StorageError> {
        crate::storage::event_store::append_events(self, auth, events)
    }

    pub fn load_events(
        &self,
        auth: &AuthMethod,
        offset: usize,
        limit: usize,
    ) -> Result<Vec<crate::models::wallet_event::WalletEvent>, StorageError> {
        crate::storage::event_store::load_events(self, auth, offset, limit)
    }
}

impl Drop for FileStorage {
    fn drop(&mut self) {
        if self
            .owned_lock_key
            .get_mut()
            .unwrap_or_else(|e| e.into_inner())
            .is_some()
        {
            let _ = self.unlock();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_zeroize_on_drop<T: zeroize::ZeroizeOnDrop>() {}

    #[test]
    fn s06_f5_profile_and_mnemonic_payloads_zeroize_on_drop() {
        assert_zeroize_on_drop::<ProfilePayload>();
        assert_zeroize_on_drop::<MnemonicVaultPayload>();
        assert!(std::mem::needs_drop::<ProfilePayload>());
        assert!(std::mem::needs_drop::<MnemonicVaultPayload>());
    }

    #[test]
    fn law4_17_cached_raw_secondary_session_key_invalidated_on_password_change() {
        let dir = tempfile::tempdir().unwrap();
        let pw1 = "master-pw-1";
        let pw2 = "master-pw-2";
        let pin = "246810";
        let (mut app, folder) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Alice",
            pw1,
        );
        app.enable_secondary_auth(pw1, pin, SecondaryScope::DailyPay)
            .unwrap();
        let profile_dir = dir.path().join(&folder.folder_name);
        let stolen_sec_file = std::fs::read(profile_dir.join(".secondary_auth.json")).unwrap();
        let cached_raw_sec_key = FileStorage::new(&profile_dir)
            .derive_secondary_key_for_session(pin)
            .unwrap();

        // Positive baseline: cached raw secondary session key decrypts before password change.
        FileStorage::new(&profile_dir)
            .test_secondary_session_key(&cached_raw_sec_key)
            .expect(
                "positive control: cached raw SecondarySessionKey works before password change",
            );

        app.change_password(pw1, pw2).unwrap();
        app.logout();

        // Attacker restores `.secondary_auth.json` AND replays cached raw `sec_key`.
        std::fs::write(profile_dir.join(".secondary_auth.json"), &stolen_sec_file).unwrap();
        let err = FileStorage::new(&profile_dir)
            .test_secondary_session_key(&cached_raw_sec_key)
            .expect_err("cached raw SecondarySessionKey must fail after change_password");
        assert!(
            matches!(err, StorageError::AuthenticationFailed),
            "expected StorageError::AuthenticationFailed, got: {err:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn w6_13d_device_state_io_fails_closed_while_cache_resets() {
        use std::os::unix::fs::PermissionsExt;
        struct PermRestore(std::path::PathBuf, u32);
        impl Drop for PermRestore {
            fn drop(&mut self) {
                std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(self.1))
                    .expect("restore permissions");
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let pw = "pw-w6-13d";
        let (_app, folder) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Alice",
            pw,
        );
        let profile_dir = dir.path().join(&folder.folder_name);
        let storage = FileStorage::new(&profile_dir);
        let auth = AuthMethod::Password(pw);

        assert!(storage.load_witness_proofs(&auth).is_ok());
        assert!(storage.load_gossip_cache(&auth).is_ok());

        let witness_path = profile_dir.join(
            FileStorage::tier_relative_path(StorageTier::DeviceState, WITNESS_PROOFS_BLOB_NAME)
                .unwrap(),
        );
        let gossip_path = profile_dir.join(
            FileStorage::tier_relative_path(StorageTier::Cache, GOSSIP_CACHE_BLOB_NAME).unwrap(),
        );
        std::fs::create_dir_all(witness_path.parent().unwrap()).unwrap();
        std::fs::create_dir_all(gossip_path.parent().unwrap()).unwrap();
        std::fs::write(&witness_path, b"corrupt-or-unreadable").unwrap();
        std::fs::write(&gossip_path, b"corrupt-or-unreadable").unwrap();
        let perm_w = PermRestore(witness_path.clone(), 0o600);
        let perm_g = PermRestore(gossip_path.clone(), 0o600);
        std::fs::set_permissions(&witness_path, std::fs::Permissions::from_mode(0o000)).unwrap();
        std::fs::set_permissions(&gossip_path, std::fs::Permissions::from_mode(0o000)).unwrap();

        let err = storage
            .load_witness_proofs(&auth)
            .expect_err("DeviceState I/O failure must fail closed");
        assert!(
            matches!(err, StorageError::Io(_)),
            "expected StorageError::Io for DeviceState, got: {err:?}"
        );
        assert!(
            storage.load_gossip_cache(&auth).is_ok(),
            "Cache tier I/O failure resets to default per Law 1"
        );
        drop(perm_g);
        drop(perm_w);
    }

    #[test]
    fn temp_compat_v0_13_1_profile_payload_without_mnemonic_retained_loads_and_upgrades() {
        let dir = tempfile::tempdir().unwrap();
        let pw = "pw-compat-131";
        let (_app, folder) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Alice",
            pw,
        );
        let profile_dir = dir.path().join(&folder.folder_name);
        let storage = FileStorage::new(&profile_dir);
        let auth = AuthMethod::Password(pw);

        // Positive baseline: newly created profile has mnemonic_retained == true.
        let (_, _, baseline_id) = storage.load_wallet(&auth).expect("baseline load");
        assert!(baseline_id.mnemonic_retained);

        // Rewrite encrypted_profile_payload without the `mnemonic_retained` JSON key (v0.13.1 layout).
        let profile_path = profile_dir.join(PROFILE_FILE_NAME);
        let mut container: ProfileStorageContainer =
            serde_json::from_slice(&std::fs::read(&profile_path).unwrap()).unwrap();
        let file_key = storage.get_master_key_from_auth(&auth).unwrap();
        let subkey = derive_file_subkey(&file_key, PROFILE_FILE_NAME);
        let plain = crypto::decrypt_data(&subkey, &container.encrypted_profile_payload).unwrap();
        let mut json_val: serde_json::Value = serde_json::from_slice(&plain).unwrap();
        assert_eq!(
            json_val
                .as_object_mut()
                .unwrap()
                .remove("mnemonic_retained"),
            Some(serde_json::Value::Bool(true)),
            "baseline payload must serialize mnemonic_retained"
        );
        let legacy_plain = serde_json::to_vec(&json_val).unwrap();
        container.encrypted_profile_payload = crypto::encrypt_data(&subkey, &legacy_plain).unwrap();
        std::fs::write(&profile_path, serde_json::to_vec(&container).unwrap()).unwrap();

        // Loading v0.13.1 payload succeeds across all ProfilePayload readers and infers retained=true.
        assert_eq!(
            storage.load_profile_user_id(&auth).unwrap(),
            baseline_id.user_id
        );
        assert_eq!(
            storage.load_profile_only(&auth).unwrap().user_id,
            baseline_id.user_id
        );
        let (profile, store, legacy_loaded_id) = storage.load_wallet(&auth).expect("v0.13.1 load");
        assert!(
            legacy_loaded_id.mnemonic_retained,
            "v0.13.1 profile with retained vault must infer mnemonic_retained == true"
        );
        assert_eq!(
            legacy_loaded_id.mnemonic_entropy.as_deref(),
            baseline_id.mnemonic_entropy.as_deref()
        );

        // Saving re-persists `mnemonic_retained` cleanly.
        let mut storage_mut = FileStorage::new(&profile_dir);
        storage_mut
            .save_wallet(&profile, &store, &legacy_loaded_id, &auth)
            .unwrap();
        let upgraded_container: ProfileStorageContainer =
            serde_json::from_slice(&std::fs::read(&profile_path).unwrap()).unwrap();
        let upgraded_plain =
            crypto::decrypt_data(&subkey, &upgraded_container.encrypted_profile_payload).unwrap();
        let upgraded_json: serde_json::Value = serde_json::from_slice(&upgraded_plain).unwrap();
        assert_eq!(
            upgraded_json.get("mnemonic_retained"),
            Some(&serde_json::Value::Bool(true))
        );
    }
}
