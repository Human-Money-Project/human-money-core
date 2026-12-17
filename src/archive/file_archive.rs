//! # src/archive/file_archive.rs
//!
//! An implementation of the `VoucherArchive` trait that stores each voucher state
//! as an encrypted, integrity-checked record in a structured directory hierarchy.
//!
//! ## Encryption-at-rest & Path Obfuscation design (HMSEC-SA05-01 / B6)
//!
//! Every archived state is written as a JSON *envelope* of the shape
//!
//! ```text
//! {"format":"hmc-archive-v1","kdf":"raw","kdf_salt":null,"ciphertext":"<base64>"}
//! ```
//!
//! where `ciphertext` is the ChaCha20-Poly1305 AEAD encryption of the canonical
//! voucher JSON under an HKDF-SHA256 `record_key` derived from the caller's
//! 32-byte master key. Directory and file names are obfuscated via truncated
//! `HMAC-SHA3-256` (`<dir_hex>/<rec_hex>.enc`) under a separate HKDF `path_key`
//! so zero cleartext `voucher_id` or `t_id` metadata leaks onto disk.
//!
//! Threat model: a local attacker with read access to the disk (stolen laptop,
//! malware, cloud-synced backup folders) must not learn any voucher material
//! (IDs, amounts, identities, signatures) from the archive files or paths.
//!
//! Legacy records written by unencrypted archive versions are NOT readable:
//! unsealed records are strictly rejected as integrity violations so the
//! sealed format can never be downgraded away (HMSEC-SA05-05).
//!
//! ## Whole-record detection design (remediation of HMSEC-SA05-09)
//!
//! An AEAD seal authenticates CONTENT, never CONTEXT. Two whole-record
//! attacks therefore require additional binding:
//!
//! * **Location binding:** every decrypted record must match both the expected
//!   HMAC directory name (`dir:<voucher_id>`) and expected HMAC record stem
//!   (`rec:<last_t_id>`); relocated/smuggled envelopes are rejected as
//!   integrity violations before they can poison attribution.
//! * **Per-voucher manifest:** each voucher directory contains a sealed
//!   `archive_manifest.sealed` envelope listing the exact set of archived
//!   record IDs and envelope SHA-3 hashes. Readers verify set equality against
//!   the files actually on disk, so deleting (or injecting) whole records is
//!   detected instead of silently serving a rolled-back history.
use crate::models::voucher::Transaction;
use crate::models::voucher::Voucher;
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::crypto::symmetric::{decrypt_data, encrypt_data};
use crate::services::utils::to_canonical_json;
use crate::storage::StorageError;
use crate::storage::file_storage::{MAX_STORAGE_FILE_BYTES, create_dir_all_restricted};
use base64::{Engine as _, engine::general_purpose};
use chrono::{DateTime, Duration as ChronoDuration, Utc};
use hkdf::Hkdf;
use hmac::{Hmac, Mac};
use rand_core::{OsRng, RngCore};
use sha2::Sha256;
use sha3::Sha3_256;
use std::ffi::OsString;
use std::io::{self, Read};
use std::{fs, path::Path, path::PathBuf};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

/// Format identifier stored in every sealed archive envelope.
const FORMAT_ID: &str = "hmc-archive-v1";
/// KDF identifier for records keyed with an HKDF-derived 32-byte key.
const KDF_RAW: &str = "raw";
/// File name of the sealed per-voucher manifest (extension deliberately not
/// `.enc` so record scanners never mistake it for a state record).
const MANIFEST_FILE_NAME: &str = "archive_manifest.sealed";
/// Record file extension for encrypted voucher states.
const RECORD_FILE_EXT: &str = "enc";
/// HKDF info label for AEAD record encryption key.
const ARCHIVE_RECORD_HKDF_INFO: &[u8] = b"HMC_ARCHIVE_RECORD_KEY_V1";
/// HKDF info label for HMAC path obfuscation key.
const ARCHIVE_PATH_HKDF_INFO: &[u8] = b"HMC_ARCHIVE_PATH_KEY_V1";
/// Manifest format v2 (AUDIT-W4-STO-001): entries carry the SHA-3 hash of
/// each record's envelope bytes so whole-record content substitution is
/// detectable.
const MANIFEST_FORMAT_ID_V2: &str = "hmc-archive-manifest-v2";
/// Maximum archive file size read into memory (matches storage file limit).
const MAX_ARCHIVE_FILE_BYTES: usize = MAX_STORAGE_FILE_BYTES;

/// Prefix for temporary staging directories used during atomic first-record
/// publication in [`FileVoucherArchive::archive_voucher`].
const STAGING_DIR_PREFIX: &str = ".staging-";
const PENDING_RECORD_PREFIX: &str = ".pending-";
const PENDING_RECORD_SUFFIX: &str = ".sealed";

fn pending_record_id(name: &std::ffi::OsStr) -> Option<&str> {
    name.to_str()
        .and_then(|s| {
            s.strip_prefix(PENDING_RECORD_PREFIX)?
                .strip_suffix(PENDING_RECORD_SUFFIX)
        })
        .filter(|id| !id.is_empty())
}

fn pending_record_path(voucher_dir: &Path, t_id: &str) -> PathBuf {
    voucher_dir.join(format!(
        "{PENDING_RECORD_PREFIX}{t_id}{PENDING_RECORD_SUFFIX}"
    ))
}

fn is_staging_dir_name(name: &std::ffi::OsStr) -> bool {
    name.to_str()
        .is_some_and(|s| s.starts_with(STAGING_DIR_PREFIX))
}

#[cfg(all(not(target_arch = "wasm32"), unix))]
fn fsync_dir(dir: &Path) -> Result<(), StorageError> {
    fs::File::open(dir)?.sync_all()?;
    Ok(())
}

#[cfg(not(all(not(target_arch = "wasm32"), unix)))]
fn fsync_dir(_dir: &Path) -> Result<(), StorageError> {
    Ok(())
}

static ARCHIVE_PROCESS_MUTEX: std::sync::Mutex<()> = std::sync::Mutex::new(());
#[cfg(not(target_arch = "wasm32"))]
const ARCHIVE_LOCK_FILE_NAME: &str = ".archive.lock";

struct ArchiveOpGuard<'a> {
    _proc_guard: std::sync::MutexGuard<'a, ()>,
    #[cfg(not(target_arch = "wasm32"))]
    lock_file: Option<fs::File>,
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for ArchiveOpGuard<'_> {
    fn drop(&mut self) {
        if let Some(file) = self.lock_file.take() {
            let _ = file.unlock();
        }
    }
}

/// Reads an archive file strictly from a non-symlink regular file with an
/// explicit upper size bound so symlinks or oversized files cannot exhaust memory.
fn read_archive_file_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, StorageError> {
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(StorageError::IntegrityViolation(format!(
            "Refusing non-regular file or symlink in archive at {}",
            path.display()
        )));
    }
    if meta.len() > max_bytes as u64 {
        return Err(StorageError::IntegrityViolation(format!(
            "Archive file {} exceeds maximum allowed size ({} bytes).",
            path.display(),
            max_bytes
        )));
    }
    let file = fs::File::open(path)?;
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    file.take((max_bytes as u64).saturating_add(1))
        .read_to_end(&mut bytes)?;
    if bytes.len() > max_bytes {
        return Err(StorageError::IntegrityViolation(format!(
            "Archive file {} exceeds maximum allowed size ({} bytes).",
            path.display(),
            max_bytes
        )));
    }
    Ok(bytes)
}

/// SECURITY (AUDIT-00-WILDCARD-07): atomic write helper with random nonce,
/// `O_EXCL` (`create_new(true)`), `0o600` file permissions on Unix, `sync_all`,
/// temporary-file cleanup on failure, and parent-directory `sync_all`.
fn write_atomic_archive(dest: &Path, data: &[u8]) -> Result<(), StorageError> {
    match fs::symlink_metadata(dest) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(StorageError::IntegrityViolation(format!(
                "Refusing to overwrite symlink in archive at {}",
                dest.display()
            )));
        }
        Ok(_) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }

    let file_name = dest.file_name().ok_or_else(|| {
        StorageError::InvalidFormat("Archive destination path has no file name.".into())
    })?;
    let mut nonce_bytes = [0u8; 16];
    OsRng.fill_bytes(&mut nonce_bytes);
    let nonce = hex::encode(nonce_bytes);
    let mut tmp_name = OsString::from(file_name);
    tmp_name.push(".tmp.");
    tmp_name.push(&nonce);
    let tmp = dest.with_file_name(tmp_name);

    let write_and_rename = || -> Result<(), StorageError> {
        use std::fs::OpenOptions;
        use std::io::Write;
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let mut f = opts.open(&tmp)?;
        f.write_all(data)?;
        #[cfg(not(target_arch = "wasm32"))]
        f.sync_all()?;
        fs::rename(&tmp, dest)?;
        Ok(())
    };

    if let Err(err) = write_and_rename() {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }

    #[cfg(all(not(target_arch = "wasm32"), unix))]
    if let Some(parent) = dest.parent() {
        fs::File::open(parent)?.sync_all()?;
    }
    Ok(())
}

/// A single record entry of a sealed archive manifest.
#[derive(Debug, Clone)]
struct ManifestEntry {
    /// Basename (without `.json`) of the archived state.
    id: String,
    /// SHA-3 hash of the envelope bytes on disk.
    sha3: String,
}

/// Derived subkeys used to protect archive records and obfuscate disk paths.
#[derive(Zeroize, ZeroizeOnDrop)]
struct ArchiveKeys {
    record_key: [u8; 32],
    path_key: [u8; 32],
    is_degenerate_zero: bool,
}

impl ArchiveKeys {
    fn from_master_key(master_key: [u8; 32]) -> Self {
        let is_degenerate_zero = master_key.iter().all(|&b| b == 0);
        let hk = Hkdf::<Sha256>::new(None, &master_key);
        let mut record_key = [0u8; 32];
        let mut path_key = [0u8; 32];
        hk.expand(ARCHIVE_RECORD_HKDF_INFO, &mut record_key)
            .expect("32-byte HKDF expand cannot fail");
        hk.expand(ARCHIVE_PATH_HKDF_INFO, &mut path_key)
            .expect("32-byte HKDF expand cannot fail");
        Self {
            record_key,
            path_key,
            is_degenerate_zero,
        }
    }
}

/// File-system backed encrypted voucher archive storing obfuscated `<dir_hex>/<rec_hex>.enc`
/// records with AEAD confidentiality and sealed per-voucher manifests.
pub struct FileVoucherArchive {
    archive_directory: PathBuf,
    keys: ArchiveKeys,
}

impl FileVoucherArchive {
    /// Creates a new encrypted `FileVoucherArchive` instance using an already-derived 32-byte
    /// master key to derive separate AEAD record and HMAC path-obfuscation subkeys.
    pub fn with_key(path: impl Into<PathBuf>, key: [u8; 32]) -> Self {
        FileVoucherArchive {
            archive_directory: path.into(),
            keys: ArchiveKeys::from_master_key(key),
        }
    }

    fn obfuscated_component(&self, prefix: &str, raw_id: &str) -> String {
        let mut mac = Hmac::<Sha3_256>::new_from_slice(&self.keys.path_key)
            .expect("HMAC accepts any key length");
        mac.update(prefix.as_bytes());
        mac.update(raw_id.as_bytes());
        hex::encode(&mac.finalize().into_bytes()[..16])
    }

    fn obfuscated_dir_name(&self, voucher_id: &str) -> String {
        self.obfuscated_component("dir:", voucher_id)
    }

    fn obfuscated_record_id(&self, t_id: &str) -> String {
        self.obfuscated_component("rec:", t_id)
    }

    /// Test-only helper returning the HMAC-obfuscated per-voucher archive directory (`B6`).
    #[cfg(any(test, feature = "test-utils"))]
    pub fn test_obfuscated_voucher_dir(&self, voucher_id: &str) -> PathBuf {
        self.archive_directory
            .join(self.obfuscated_dir_name(voucher_id))
    }

    /// Test-only helper returning the HMAC-obfuscated record file stem (`<rec_hex>`, `B6`).
    #[cfg(any(test, feature = "test-utils"))]
    pub fn test_obfuscated_record_stem(&self, t_id: &str) -> String {
        self.obfuscated_record_id(t_id)
    }

    /// Test-only helper returning the HMAC-obfuscated record path (`<dir_hex>/<rec_hex>.enc`, `B6`).
    #[cfg(any(test, feature = "test-utils"))]
    pub fn test_obfuscated_record_path(&self, voucher_id: &str, t_id: &str) -> PathBuf {
        self.test_obfuscated_voucher_dir(voucher_id).join(format!(
            "{}.{}",
            self.obfuscated_record_id(t_id),
            RECORD_FILE_EXT
        ))
    }

    fn validate_key_source(&self) -> Result<(), StorageError> {
        if self.keys.is_degenerate_zero {
            return Err(StorageError::InvariantViolation {
                message: "Refusing to seal archive records under a degenerate all-zero key."
                    .to_string(),
            });
        }
        Ok(())
    }

    /// Encrypts `plaintext` (canonical voucher JSON) into a sealed JSON envelope.
    fn seal_record(&self, plaintext: &[u8]) -> Result<serde_json::Value, StorageError> {
        self.validate_key_source()?;
        let ciphertext = encrypt_data(&self.keys.record_key, plaintext).map_err(|e| {
            StorageError::EncryptionFailed {
                reason: format!("Archive encryption failed: {}", e),
            }
        })?;
        Ok(serde_json::json!({
            "format": FORMAT_ID,
            "kdf": KDF_RAW,
            "kdf_salt": serde_json::Value::Null,
            "ciphertext": general_purpose::STANDARD.encode(ciphertext),
        }))
    }

    /// Reads, verifies and decrypts the sealed envelope stored in `bytes`.
    ///
    /// Sealed envelopes are authenticated (AEAD tag verification) BEFORE the
    /// decrypted plaintext is returned; any failure in this chain yields
    /// [`StorageError::IntegrityViolation`] and tampered data is never
    /// returned. Records without sealed-envelope markers (e.g. plaintext
    /// files written by pre-encryption archive versions, or attacker
    /// supplied downgraded records) are likewise rejected with
    /// [`StorageError::IntegrityViolation`] — accepting unauthenticated
    /// plaintext would bypass the AEAD integrity check entirely
    /// (HMSEC-SA05-05).
    fn open_envelope(&self, bytes: &[u8], path: &Path) -> Result<Zeroizing<Vec<u8>>, StorageError> {
        let value: serde_json::Value = serde_json::from_slice(bytes).map_err(|_| {
            StorageError::IntegrityViolation(format!(
                "Archive record {} is not valid JSON and may have been tampered with.",
                path.display()
            ))
        })?;

        if !looks_like_envelope(&value) {
            // Security hardening (HMSEC-SA05-05): records without sealed-envelope
            // markers are REJECTED instead of being parsed as "legacy plaintext".
            // The former read-only compatibility fallback turned at-rest
            // encryption into an opt-in integrity mechanism: an attacker could
            // bypass the AEAD verification entirely by replacing a record with
            // canonical plaintext voucher JSON. Since the HMSEC-SA05-01
            // remediation every writer seals records, so unsealed content can
            // only be attacker-supplied or tampered; it must never reach
            // deserialization.
            //
            // Documented compatibility decision: archives written by
            // pre-encryption versions are no longer readable here. Re-import
            // such states via the public API instead of accepting
            // unauthenticated forensic data.
            return Err(StorageError::IntegrityViolation(format!(
                "Archive record {} is not a sealed envelope; unauthenticated \
                 plaintext records are rejected to prevent the legacy downgrade \
                 bypass.",
                path.display()
            )));
        }

        let ciphertext_b64 = value
            .get("ciphertext")
            .and_then(|v| v.as_str())
            .ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive record {} is missing a valid ciphertext field.",
                    path.display()
                ))
            })?;
        let ciphertext = general_purpose::STANDARD
            .decode(ciphertext_b64)
            .map_err(|_| {
                StorageError::IntegrityViolation(format!(
                    "Archive record {} contains corrupt ciphertext material.",
                    path.display()
                ))
            })?;

        let kdf = value
            .get("kdf")
            .and_then(|v| v.as_str())
            .unwrap_or_default();

        match kdf {
            KDF_RAW => decrypt_data(&self.keys.record_key, &ciphertext)
                .map(Zeroizing::new)
                .map_err(|e| {
                    StorageError::IntegrityViolation(format!(
                        "AEAD verification failed for {}: {}",
                        path.display(),
                        e
                    ))
                }),
            other => Err(StorageError::IntegrityViolation(format!(
                "Archive record {} uses an unsupported KDF identifier '{}'.",
                path.display(),
                other
            ))),
        }
    }

    /// Decodes and verifies a single archived voucher from raw envelope bytes.
    ///
    /// Beyond AEAD verification (via [`Self::open_envelope`]) this enforces
    /// both directory location binding (`voucher_id`) and transaction ID binding
    /// (`expected_t_id`), so relocated or substituted envelopes can never
    /// be misattributed.
    fn decode_record(
        &self,
        bytes: &[u8],
        path: &Path,
        expected_rec_id: &str,
    ) -> Result<Voucher, StorageError> {
        let plaintext = self.open_envelope(bytes, path)?;

        // The AEAD tag already authenticates this plaintext; deserialization
        // failures therefore indicate a corrupted writer, not attacker-controlled
        // content, and are surfaced as integrity violations as well.
        let voucher: Voucher = serde_json::from_slice(&plaintext).map_err(|e| {
            StorageError::IntegrityViolation(format!(
                "Decrypted archive record {} does not contain a valid voucher: {}",
                path.display(),
                e
            ))
        })?;

        // Location/context binding (HMSEC-SA05-09): verify the obfuscated HMAC
        // directory name matches `dir:<voucher_id>` and record stem matches `rec:<last_t_id>`.
        let context_dir_name = path
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
            .ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive record {} has no resolvable voucher directory context.",
                    path.display()
                ))
            })?;
        let expected_dir_name = self.obfuscated_dir_name(&voucher.voucher_id);
        if context_dir_name != expected_dir_name {
            return Err(StorageError::IntegrityViolation(format!(
                "Archive record {} was relocated: directory context '{}' does \
                 not match sealed voucher directory binding.",
                path.display(),
                context_dir_name,
            )));
        }

        let last_t_id = voucher
            .transactions
            .last()
            .map(|t| t.t_id.as_str())
            .ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive record {} contains no transactions.",
                    path.display()
                ))
            })?;
        let expected_rec_for_tx = self.obfuscated_record_id(last_t_id);
        if expected_rec_id != expected_rec_for_tx {
            return Err(StorageError::IntegrityViolation(format!(
                "Archive record {} filename '{}' does not match sealed transaction binding.",
                path.display(),
                expected_rec_id,
            )));
        }

        Ok(voucher)
    }

    /// Returns the record entries from the sealed per-voucher manifest.
    ///
    /// SECURITY (AUDIT-W4-STO-001): manifest format v2 (`hmc-archive-manifest-v2`)
    /// is strictly required and every entry carries the SHA-3 hash of the record's
    /// ENVELOPE BYTES as written, so whole-record content substitution and
    /// duplicate/legacy manifest entries are rejected deterministically.
    fn read_manifest(&self, voucher_dir: &Path) -> Result<Vec<ManifestEntry>, StorageError> {
        let path = voucher_dir.join(MANIFEST_FILE_NAME);
        let bytes = read_archive_file_bounded(&path, MAX_ARCHIVE_FILE_BYTES)?;
        let plaintext = self.open_envelope(&bytes, &path)?;

        // The AEAD tag authenticates the manifest payload; malformed content
        // after successful decryption indicates a corrupted writer.
        let value: serde_json::Value = serde_json::from_slice(&plaintext).map_err(|e| {
            StorageError::IntegrityViolation(format!(
                "Archive manifest {} contains invalid JSON after decryption: {}",
                path.display(),
                e
            ))
        })?;
        if value.get("format").and_then(|v| v.as_str()) != Some(MANIFEST_FORMAT_ID_V2) {
            return Err(StorageError::IntegrityViolation(format!(
                "Archive manifest {} does not specify format '{}'.",
                path.display(),
                MANIFEST_FORMAT_ID_V2
            )));
        }

        let entries_raw = value
            .get("records")
            .and_then(|r| r.as_array())
            .ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive manifest {} is missing its records list.",
                    path.display()
                ))
            })?;

        let mut seen_ids = std::collections::HashSet::with_capacity(entries_raw.len());
        let mut records = Vec::with_capacity(entries_raw.len());
        for entry in entries_raw {
            let obj = entry.as_object().ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive manifest {} contains an invalid record entry.",
                    path.display()
                ))
            })?;
            let id = obj.get("id").and_then(|v| v.as_str()).ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive manifest {} contains a record entry without id.",
                    path.display()
                ))
            })?;
            if !seen_ids.insert(id) {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive manifest {} contains duplicate record id '{}'.",
                    path.display(),
                    id
                )));
            }
            let sha3 = obj.get("sha3").and_then(|v| v.as_str()).ok_or_else(|| {
                StorageError::IntegrityViolation(format!(
                    "Archive manifest {} contains a record entry without sha3.",
                    path.display()
                ))
            })?;
            records.push(ManifestEntry {
                id: id.to_string(),
                sha3: sha3.to_string(),
            });
        }
        Ok(records)
    }

    /// Seals and atomically writes the per-voucher manifest.
    ///
    /// `entries` maps each record id to the SHA-3 hash of its envelope bytes
    /// on disk (manifest format v2).
    fn write_manifest(
        &self,
        voucher_dir: &Path,
        mut entries: Vec<(String, String)>,
    ) -> Result<(), StorageError> {
        entries.sort();
        entries.dedup();
        let records: Vec<serde_json::Value> = entries
            .into_iter()
            .map(|(id, sha3)| serde_json::json!({ "id": id, "sha3": sha3 }))
            .collect();
        let payload = serde_json::json!({
            "format": MANIFEST_FORMAT_ID_V2,
            "records": records,
        });
        let payload_bytes = Zeroizing::new(payload.to_string().into_bytes());
        let envelope = self.seal_record(&payload_bytes)?;

        let path = voucher_dir.join(MANIFEST_FILE_NAME);
        write_atomic_archive(&path, &serde_json::to_vec(&envelope)?)?;
        Ok(())
    }

    /// Computes the current manifest entries from disk contents: each record
    /// id with the SHA-3 hash of its envelope bytes.
    fn collect_manifest_entries(voucher_dir: &Path) -> Result<Vec<(String, String)>, StorageError> {
        let mut entries = Vec::new();
        for id in Self::collect_record_ids(voucher_dir)? {
            let path = voucher_dir.join(format!("{id}.{RECORD_FILE_EXT}"));
            let bytes = read_archive_file_bounded(&path, MAX_ARCHIVE_FILE_BYTES)?;
            entries.push((id, crate::services::crypto::get_hash(&bytes)));
        }
        Ok(entries)
    }

    /// Collects the sorted IDs of the state records currently on disk in a
    /// voucher directory (basenames of all regular `*.enc` files, rejecting symlinks).
    fn collect_record_ids(voucher_dir: &Path) -> Result<Vec<String>, StorageError> {
        let dir_meta = fs::symlink_metadata(voucher_dir)?;
        if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
            return Err(StorageError::IntegrityViolation(format!(
                "Archive directory {} is a symlink or not a regular directory.",
                voucher_dir.display()
            )));
        }
        let mut ids = Vec::new();
        for entry in fs::read_dir(voucher_dir)? {
            let entry = entry?;
            let ft = entry.file_type()?;
            let path = entry.path();
            if ft.is_symlink() {
                return Err(StorageError::IntegrityViolation(format!(
                    "Refusing symlink inside archive voucher directory at {}.",
                    path.display()
                )));
            }
            if ft.is_file() && path.extension().is_some_and(|s| s == RECORD_FILE_EXT) {
                let stem = path.file_stem().and_then(|s| s.to_str()).ok_or_else(|| {
                    StorageError::IntegrityViolation(format!(
                        "Archive record {} has an unusable file name.",
                        path.display()
                    ))
                })?;
                ids.push(stem.to_string());
            }
        }
        ids.sort();
        Ok(ids)
    }

    /// Synchronizes the per-voucher manifest with the records actually on
    /// disk after an archive write (HMSEC-SA05-09 bookkeeping side).
    ///
    /// * Missing manifest over a directory with AT MOST ONE record (fresh
    ///   archive, or a single crash between record and manifest write):
    ///   verifies any existing record and bootstraps the manifest from disk.
    /// * Missing manifest over a MULTI-record directory: refused — the
    ///   baseline needed to rule out whole-record deletion is gone
    ///   (AUDIT-W4-STO-002b); silent bootstrap would launder it.
    /// * In-sync manifest: verifies existing SHA-3 hashes against disk without
    ///   rewriting (no redundant KDF work, no silent substitution laundering).
    /// * Grow-only divergence (intact manifest + existing hashes verified +
    ///   unknown extra files): each extra file must authenticate as a genuine
    ///   record of this voucher (crash residue) before adoption.
    /// * Shrunken or mixed divergence (records vanished while the manifest
    ///   was intact): refuses to rewrite.
    fn sync_manifest(&self, voucher_dir: &Path) -> Result<(), StorageError> {
        let manifest_path = voucher_dir.join(MANIFEST_FILE_NAME);

        let manifest_exists = match fs::symlink_metadata(&manifest_path) {
            Ok(meta) if meta.file_type().is_file() => true,
            Ok(_) => {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive manifest {} is a symlink or non-regular file.",
                    manifest_path.display()
                )));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.into()),
        };

        if !manifest_exists {
            return Err(StorageError::IntegrityViolation(format!(
                "Refusing to update archive manifest for {}: sealed manifest is missing; \
                 deletion of records and manifest cannot be ruled out.",
                voucher_dir.display()
            )));
        }

        let expected = self.read_manifest(voucher_dir)?;
        let expected_map: std::collections::HashMap<&str, &str> = expected
            .iter()
            .map(|e| (e.id.as_str(), e.sha3.as_str()))
            .collect();

        // Promote manifest-pinned crash-pending envelopes before collecting `*.json`,
        // and clean up any unmanifested `.pending-*.sealed` orphans (rejecting symlinks).
        for entry in fs::read_dir(voucher_dir)? {
            let entry = entry?;
            let ft = entry.file_type()?;
            let entry_path = entry.path();
            if ft.is_symlink() {
                return Err(StorageError::IntegrityViolation(format!(
                    "Refusing symlink inside archive voucher directory at {}.",
                    entry_path.display()
                )));
            }
            if ft.is_file()
                && let Some(pending_id) = pending_record_id(&entry.file_name())
            {
                if let Some(&expected_sha3) = expected_map.get(pending_id) {
                    let final_path = voucher_dir.join(format!("{pending_id}.{RECORD_FILE_EXT}"));
                    match fs::symlink_metadata(&final_path) {
                        Ok(meta) if meta.file_type().is_file() => {
                            let bytes =
                                read_archive_file_bounded(&final_path, MAX_ARCHIVE_FILE_BYTES)?;
                            if crate::services::crypto::get_hash(&bytes) != expected_sha3 {
                                return Err(StorageError::IntegrityViolation(format!(
                                    "Archive record {} does not match its sealed manifest entry.",
                                    final_path.display()
                                )));
                            }
                            let _ = fs::remove_file(&entry_path);
                        }
                        Ok(_) => {
                            return Err(StorageError::IntegrityViolation(format!(
                                "Archive record path {} is a symlink or non-regular file.",
                                final_path.display()
                            )));
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => {
                            let bytes =
                                read_archive_file_bounded(&entry_path, MAX_ARCHIVE_FILE_BYTES)?;
                            if crate::services::crypto::get_hash(&bytes) != expected_sha3 {
                                return Err(StorageError::IntegrityViolation(format!(
                                    "Pending archive record {} does not match its sealed manifest entry.",
                                    entry_path.display()
                                )));
                            }
                            fs::rename(&entry_path, &final_path)?;
                            fsync_dir(voucher_dir)?;
                        }
                        Err(e) => return Err(e.into()),
                    }
                } else {
                    fs::remove_file(&entry_path)?;
                    fsync_dir(voucher_dir)?;
                }
            }
        }

        let actual = Self::collect_record_ids(voucher_dir)?;
        let expected_ids: std::collections::HashSet<&str> =
            expected.iter().map(|e| e.id.as_str()).collect();
        let actual_set: std::collections::HashSet<&str> =
            actual.iter().map(String::as_str).collect();

        if actual_set != expected_ids {
            return Err(StorageError::IntegrityViolation(format!(
                "Refusing to update archive manifest for {}: record set diverged \
                 from the sealed manifest (deletion and/or substitution); possible \
                 tampering or rollback of archive records.",
                voucher_dir.display()
            )));
        }

        // Verify every manifest-pinned record's SHA-3 hash before accepting disk state.
        for entry in &expected {
            let path = voucher_dir.join(format!("{}.{RECORD_FILE_EXT}", entry.id));
            let bytes = read_archive_file_bounded(&path, MAX_ARCHIVE_FILE_BYTES)?;
            let actual_hash = crate::services::crypto::get_hash(&bytes);
            if actual_hash != entry.sha3 {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive record {} does not match its sealed manifest entry \
                     (content substituted or rolled back).",
                    path.display()
                )));
            }
        }

        Ok(())
    }
}

/// Returns `true` if the JSON value carries the markers of a sealed archive
/// envelope. Values without these markers are unauthenticated content and are
/// rejected by `read_record`; the distinction is deterministic.
fn looks_like_envelope(value: &serde_json::Value) -> bool {
    value.get("format").and_then(|f| f.as_str()) == Some(FORMAT_ID)
        || value.get("ciphertext").is_some()
        || value.get("kdf_salt").is_some()
}

/// Validates that an archive component (voucher_id, t_id) is a safe alphanumeric identifier
/// free of directory traversal (`..`, `/`, `\`, null bytes, control characters).
/// Validates that an archive component (`voucher_id`, `t_id`) is a safe alphanumeric
/// identifier free of directory traversal (`..`, `/`, `\`, control chars) and bounded
/// in length for filesystem portability.
fn validate_archive_id(id: &str, field_name: &str) -> Result<(), StorageError> {
    if id.is_empty() {
        return Err(StorageError::InvalidItemName {
            name: id.to_string(),
            reason: format!("{field_name} must not be empty"),
        });
    }
    if id.len() > 180 {
        return Err(StorageError::InvalidItemName {
            name: id.to_string(),
            reason: format!("{field_name} exceeds maximum length of 180 characters"),
        });
    }
    if id.contains('/') || id.contains('\\') || id.contains("..") {
        return Err(StorageError::InvalidItemName {
            name: id.to_string(),
            reason: format!("{field_name} contains path traversal characters"),
        });
    }
    if !id
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    {
        return Err(StorageError::InvalidItemName {
            name: id.to_string(),
            reason: format!("{field_name} contains invalid non-alphanumeric characters"),
        });
    }
    Ok(())
}

impl FileVoucherArchive {
    /// Atomically publishes a voucher's first archived state together with its
    /// initial sealed manifest so no unmanifested voucher directory can ever be
    /// observed on disk, even across a crash.
    fn publish_first_record_atomically(
        &self,
        voucher_dir: &Path,
        rec_id: &str,
        envelope_bytes: &[u8],
    ) -> Result<(), StorageError> {
        create_dir_all_restricted(&self.archive_directory)?;

        let mut nonce = [0u8; 16];
        OsRng.fill_bytes(&mut nonce);
        let staging_name = format!(
            "{}{}",
            STAGING_DIR_PREFIX,
            nonce
                .iter()
                .map(|b| format!("{:02x}", b))
                .collect::<String>()
        );
        let staging_dir = self.archive_directory.join(staging_name);
        create_dir_all_restricted(&staging_dir)?;

        let publish = (|| -> Result<(), StorageError> {
            let staged_file = staging_dir.join(format!("{rec_id}.{RECORD_FILE_EXT}"));
            write_atomic_archive(&staged_file, envelope_bytes)?;
            self.write_manifest(&staging_dir, Self::collect_manifest_entries(&staging_dir)?)?;
            fsync_dir(&staging_dir)?;
            fs::rename(&staging_dir, voucher_dir)?;
            fsync_dir(&self.archive_directory)?;
            Ok(())
        })();

        if publish.is_err() {
            let _ = fs::remove_dir_all(&staging_dir);
        }
        publish
    }

    #[cfg_attr(target_arch = "wasm32", allow(unused_variables))]
    fn acquire_archive_lock(
        &self,
        create_if_missing: bool,
    ) -> Result<ArchiveOpGuard<'_>, StorageError> {
        let proc_guard = ARCHIVE_PROCESS_MUTEX
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        #[cfg(not(target_arch = "wasm32"))]
        let lock_file = {
            if create_if_missing {
                create_dir_all_restricted(&self.archive_directory)?;
            } else {
                match fs::symlink_metadata(&self.archive_directory) {
                    Ok(meta) if meta.file_type().is_symlink() || !meta.file_type().is_dir() => {
                        return Err(StorageError::IntegrityViolation(format!(
                            "Archive root {} is a symlink or not a regular directory.",
                            self.archive_directory.display()
                        )));
                    }
                    Ok(_) => {}
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        return Ok(ArchiveOpGuard {
                            _proc_guard: proc_guard,
                            lock_file: None,
                        });
                    }
                    Err(e) => return Err(e.into()),
                }
            }
            let lock_path = self.archive_directory.join(ARCHIVE_LOCK_FILE_NAME);
            match fs::symlink_metadata(&lock_path) {
                Ok(meta) if !meta.file_type().is_file() => {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Refusing non-regular archive lock file or symlink at {}",
                        lock_path.display()
                    )));
                }
                Ok(_) => {}
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(e.into()),
            }
            let mut opts = fs::OpenOptions::new();
            opts.read(true).write(true).create(true).truncate(false);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            let file = opts.open(&lock_path)?;
            match file.lock() {
                Ok(()) => Some(file),
                Err(e) if cfg!(target_os = "android") && e.kind() == io::ErrorKind::Unsupported => {
                    None
                }
                Err(e) => return Err(e.into()),
            }
        };
        Ok(ArchiveOpGuard {
            _proc_guard: proc_guard,
            #[cfg(not(target_arch = "wasm32"))]
            lock_file,
        })
    }

    pub fn archive_voucher(
        &self,
        voucher: &Voucher,
        _owner_id: &str,
        _standard: &VoucherStandardDefinition,
    ) -> Result<(), StorageError> {
        self.archive_voucher_state(voucher)
    }

    /// Archives a voucher state using the archive's HMAC-obfuscated `<dir_hex>/<rec_hex>.enc` layout.
    pub fn archive_voucher_state(&self, voucher: &Voucher) -> Result<(), StorageError> {
        self.validate_key_source()?;
        let _archive_guard = self.acquire_archive_lock(true)?;
        validate_archive_id(&voucher.voucher_id, "voucher_id")?;

        let last_tx =
            voucher
                .transactions
                .last()
                .ok_or_else(|| StorageError::InvariantViolation {
                    message: "Cannot archive voucher with no transactions.".to_string(),
                })?;

        validate_archive_id(&last_tx.t_id, "t_id")?;

        let dir_name = self.obfuscated_dir_name(&voucher.voucher_id);
        let rec_id = self.obfuscated_record_id(&last_tx.t_id);
        let voucher_dir = self.archive_directory.join(&dir_name);
        let dir_existed = match fs::symlink_metadata(&voucher_dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Archive directory {} is a symlink or not a regular directory.",
                        voucher_dir.display()
                    )));
                }
                true
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.into()),
        };

        if dir_existed {
            let manifest_path = voucher_dir.join(MANIFEST_FILE_NAME);
            match fs::symlink_metadata(&manifest_path) {
                Ok(_) => self.sync_manifest(&voucher_dir)?,
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Refusing to archive into {}: directory already contains records without a sealed manifest; deletion of records and manifest cannot be ruled out.",
                        voucher_dir.display()
                    )));
                }
                Err(e) => return Err(e.into()),
            }

            let file_path = voucher_dir.join(format!("{rec_id}.{RECORD_FILE_EXT}"));
            match fs::symlink_metadata(&file_path) {
                Ok(meta) if meta.file_type().is_file() => {
                    return Ok(());
                }
                Ok(_) => {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Archive record path {} is a symlink or non-regular file.",
                        file_path.display()
                    )));
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(e.into()),
            }
        }

        let json_content = Zeroizing::new(to_canonical_json(voucher)?);
        let envelope = self.seal_record(json_content.as_bytes())?;
        let envelope_bytes = serde_json::to_vec(&envelope)?;

        if !dir_existed {
            return self.publish_first_record_atomically(&voucher_dir, &rec_id, &envelope_bytes);
        }

        let pending_path = pending_record_path(&voucher_dir, &rec_id);
        let file_path = voucher_dir.join(format!("{rec_id}.{RECORD_FILE_EXT}"));
        let new_hash = crate::services::crypto::get_hash(&envelope_bytes);

        write_atomic_archive(&pending_path, &envelope_bytes)?;
        fsync_dir(&voucher_dir)?;

        let mut entries: Vec<(String, String)> = self
            .read_manifest(&voucher_dir)?
            .into_iter()
            .map(|e| (e.id, e.sha3))
            .collect();
        entries.push((rec_id, new_hash));
        self.write_manifest(&voucher_dir, entries)?;
        fsync_dir(&voucher_dir)?;

        fs::rename(&pending_path, &file_path)?;
        fsync_dir(&voucher_dir)?;

        Ok(())
    }

    /// Loads, verifies, and deterministically sorts every archived state in `voucher_dir`.
    ///
    /// Enforces directory/manifest symlink rejection, manifest v2 format + duplicate check,
    /// exact sorted set equality against disk records, per-record bounded read + SHA-3
    /// verification, AEAD decryption, `voucher_id` directory binding, and `<t_id>.json`
    /// filename binding.
    fn load_verified_voucher_states(
        &self,
        voucher_dir: &Path,
    ) -> Result<Vec<Voucher>, StorageError> {
        let dir_meta = fs::symlink_metadata(voucher_dir)?;
        if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
            return Err(StorageError::IntegrityViolation(format!(
                "Archive directory {} is a symlink or not a regular directory.",
                voucher_dir.display()
            )));
        }

        // Whole-record loss detection (HMSEC-SA05-09): the sealed manifest
        // pins the exact set of archived records. A missing manifest means
        // deletion cannot be ruled out; any divergence between the manifest
        // and the files actually on disk is a whole-record deletion/injection.
        let manifest_path = voucher_dir.join(MANIFEST_FILE_NAME);
        match fs::symlink_metadata(&manifest_path) {
            Ok(meta) if meta.file_type().is_file() => {}
            Ok(_) => {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive manifest {} is a symlink or non-regular file.",
                    manifest_path.display()
                )));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive record manifest missing for {}; whole-record deletion \
                     cannot be ruled out.",
                    voucher_dir.display()
                )));
            }
            Err(e) => return Err(e.into()),
        }

        let expected_entries = self.read_manifest(voucher_dir)?;
        let expected_ids: std::collections::HashSet<&str> =
            expected_entries.iter().map(|e| e.id.as_str()).collect();
        let actual = Self::collect_record_ids(voucher_dir)?;
        if actual.iter().any(|id| !expected_ids.contains(id.as_str())) {
            return Err(StorageError::IntegrityViolation(format!(
                "Archive record set mismatch for {}: unexpected unmanifested record on disk; \
                 injection or tampering detected.",
                voucher_dir.display(),
            )));
        }

        let mut states = Vec::with_capacity(expected_entries.len());
        for entry in &expected_entries {
            let final_path = voucher_dir.join(format!("{}.{RECORD_FILE_EXT}", entry.id));
            let load_path = match fs::symlink_metadata(&final_path) {
                Ok(meta) if meta.file_type().is_file() => final_path,
                Ok(_) => {
                    return Err(StorageError::IntegrityViolation(format!(
                        "Archive record path {} is a symlink or non-regular file.",
                        final_path.display()
                    )));
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    let pending = pending_record_path(voucher_dir, &entry.id);
                    match fs::symlink_metadata(&pending) {
                        Ok(meta) if meta.file_type().is_file() => pending,
                        Ok(_) => {
                            return Err(StorageError::IntegrityViolation(format!(
                                "Pending archive record path {} is a symlink or non-regular file.",
                                pending.display()
                            )));
                        }
                        Err(pe) if pe.kind() == io::ErrorKind::NotFound => {
                            return Err(StorageError::IntegrityViolation(format!(
                                "Archive record set mismatch for {}: manifest record {} is missing on disk; whole-record deletion detected.",
                                voucher_dir.display(),
                                entry.id
                            )));
                        }
                        Err(pe) => return Err(pe.into()),
                    }
                }
                Err(e) => return Err(e.into()),
            };
            let bytes = read_archive_file_bounded(&load_path, MAX_ARCHIVE_FILE_BYTES)?;
            let actual_hash = crate::services::crypto::get_hash(&bytes);
            if actual_hash != entry.sha3 {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive record {} does not match its sealed \
                     manifest entry (content substituted or rolled \
                     back).",
                    load_path.display()
                )));
            }
            states.push(self.decode_record(&bytes, &load_path, &entry.id)?);
        }

        // The newest state is the one with the longest transaction chain;
        // ties are broken deterministically by the last transaction ID.
        states.sort_by(|a, b| {
            a.transactions
                .len()
                .cmp(&b.transactions.len())
                .then_with(|| {
                    let last_a = a.transactions.last().map(|t| t.t_id.as_str()).unwrap_or("");
                    let last_b = b.transactions.last().map(|t| t.t_id.as_str()).unwrap_or("");
                    last_a.cmp(last_b)
                })
        });

        Ok(states)
    }

    pub fn get_archived_voucher(&self, voucher_id: &str) -> Result<Voucher, StorageError> {
        let _archive_guard = self.acquire_archive_lock(false)?;
        validate_archive_id(voucher_id, "voucher_id")?;
        let dir_name = self.obfuscated_dir_name(voucher_id);
        let voucher_dir = self.archive_directory.join(dir_name);
        match fs::symlink_metadata(&voucher_dir) {
            Ok(meta) if meta.file_type().is_symlink() => {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive directory {} is a symlink.",
                    voucher_dir.display()
                )));
            }
            Ok(meta) if !meta.file_type().is_dir() => return Err(StorageError::NotFound),
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(StorageError::NotFound),
            Err(e) => return Err(e.into()),
        }

        let mut states = self.load_verified_voucher_states(&voucher_dir)?;
        states.pop().ok_or(StorageError::NotFound)
    }

    fn list_archive_voucher_dirs(&self) -> Result<Option<Vec<PathBuf>>, StorageError> {
        // Non-existent archive directory simply holds no archived transactions.
        match fs::symlink_metadata(&self.archive_directory) {
            Ok(meta) if meta.file_type().is_symlink() || !meta.file_type().is_dir() => {
                return Err(StorageError::IntegrityViolation(format!(
                    "Archive root {} is a symlink or not a regular directory.",
                    self.archive_directory.display()
                )));
            }
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        }

        let mut voucher_dir_paths = Vec::new();
        for entry in fs::read_dir(&self.archive_directory)? {
            let entry = entry?;
            if is_staging_dir_name(&entry.file_name()) {
                continue;
            }
            let ft = entry.file_type()?;
            let path = entry.path();
            if ft.is_symlink() {
                return Err(StorageError::IntegrityViolation(format!(
                    "Refusing symlink inside archive root directory at {}.",
                    path.display()
                )));
            }
            if ft.is_dir() {
                voucher_dir_paths.push(path);
            }
        }
        voucher_dir_paths.sort();
        Ok(Some(voucher_dir_paths))
    }

    pub fn find_transaction_by_id(
        &self,
        t_id: &str,
    ) -> Result<Option<(Voucher, Transaction)>, StorageError> {
        let _archive_guard = self.acquire_archive_lock(false)?;
        let Some(voucher_dir_paths) = self.list_archive_voucher_dirs()? else {
            return Ok(None);
        };

        // Verify every voucher directory through the same manifest + SHA-3 +
        // envelope + location + stem checks as `get_archived_voucher`.
        for voucher_dir_path in voucher_dir_paths {
            let states = self.load_verified_voucher_states(&voucher_dir_path)?;
            for voucher in states.into_iter().rev() {
                if let Some(tx) = voucher.transactions.iter().find(|t| t.t_id == t_id) {
                    return Ok(Some((voucher.clone(), tx.clone())));
                }
            }
        }
        Ok(None)
    }

    /// Single-pass batch lookup across archived voucher records for a set of transaction IDs.
    pub fn find_transactions_by_ids(
        &self,
        t_ids: &[&str],
    ) -> Result<std::collections::HashMap<String, (Voucher, Transaction)>, StorageError> {
        let _archive_guard = self.acquire_archive_lock(false)?;
        let mut found = std::collections::HashMap::new();
        let targets: std::collections::HashSet<&str> = t_ids.iter().copied().collect();
        if targets.is_empty() {
            return Ok(found);
        }
        let Some(voucher_dir_paths) = self.list_archive_voucher_dirs()? else {
            return Ok(found);
        };

        for voucher_dir_path in voucher_dir_paths {
            let states = self.load_verified_voucher_states(&voucher_dir_path)?;
            for voucher in states.into_iter().rev() {
                for tx in &voucher.transactions {
                    if targets.contains(tx.t_id.as_str()) {
                        found
                            .entry(tx.t_id.clone())
                            .or_insert_with(|| (voucher.clone(), tx.clone()));
                    }
                }
                if found.len() == targets.len() {
                    return Ok(found);
                }
            }
        }
        Ok(found)
    }

    pub fn find_voucher_by_tx_id(&self, t_id: &str) -> Result<Option<Voucher>, StorageError> {
        // Use the existing logic of `find_transaction_by_id`.
        if let Some((voucher, _)) = self.find_transaction_by_id(t_id)? {
            Ok(Some(voucher))
        } else {
            Ok(None)
        }
    }

    /// Removes entire verified voucher archive directories whose states have all passed
    /// `end_of_month(valid_until) + grace_period <= conservative_cutoff_utc`.
    /// Returns the number of expired voucher state records removed.
    pub fn purge_expired(
        &self,
        conservative_cutoff_utc: DateTime<Utc>,
        grace_period: ChronoDuration,
    ) -> Result<usize, StorageError> {
        self.validate_key_source()?;
        let _archive_guard = self.acquire_archive_lock(false)?;
        let Some(voucher_dir_paths) = self.list_archive_voucher_dirs()? else {
            return Ok(0);
        };

        let mut removed_records = 0usize;
        let mut removed_dirs = false;
        for voucher_dir_path in voucher_dir_paths {
            let states = self.load_verified_voucher_states(&voucher_dir_path)?;
            if states.is_empty() {
                continue;
            }
            let all_expired = states.iter().all(|v| {
                let Ok(eom) =
                    crate::services::conflict_manager::end_of_month_rfc3339(&v.valid_until)
                else {
                    return false;
                };
                let Ok(vu) = DateTime::parse_from_rfc3339(&eom) else {
                    return false;
                };
                vu.with_timezone(&Utc)
                    .checked_add_signed(grace_period)
                    .is_some_and(|purge_date| purge_date <= conservative_cutoff_utc)
            });
            if all_expired {
                fs::remove_dir_all(&voucher_dir_path)?;
                removed_records += states.len();
                removed_dirs = true;
            }
        }
        if removed_dirs {
            fsync_dir(&self.archive_directory)?;
        }
        Ok(removed_records)
    }
}

#[cfg(test)]
mod tests {
    use super::ArchiveKeys;
    use zeroize::{Zeroize, ZeroizeOnDrop};

    fn assert_zeroize_on_drop<T: ZeroizeOnDrop>() {}

    #[test]
    fn s06_f5_archive_keys_drop_zeroizes_secrets() {
        assert_zeroize_on_drop::<ArchiveKeys>();

        let mut keys = ArchiveKeys::from_master_key([0xA5u8; 32]);
        assert!(!keys.is_degenerate_zero);
        keys.zeroize();
        assert!(keys.record_key.iter().all(|&b| b == 0));
        assert!(keys.path_key.iter().all(|&b| b == 0));
    }

    #[test]
    fn empty_voucher_dir_without_manifest_is_rejected_and_staging_dirs_are_ignored() {
        use crate::models::profile::PublicProfile;
        use crate::models::voucher::{NewVoucherData, ValueDefinition, Voucher};
        use crate::test_utils::{ACTORS, REGULAR_TEST_STANDARD};

        let dir = tempfile::tempdir().unwrap();
        let archive = super::FileVoucherArchive::with_key(dir.path(), [0x42u8; 32]);
        let voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10".into(),
                    unit: REGULAR_TEST_STANDARD.0.immutable.blueprint.unit.clone(),
                    ..Default::default()
                },
                validity_duration: Some("P3Y".into()),
                ..Default::default()
            },
            &REGULAR_TEST_STANDARD.0,
            &REGULAR_TEST_STANDARD.1,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();

        let obf_dir = archive.obfuscated_dir_name(&voucher.voucher_id);
        assert_ne!(obf_dir, voucher.voucher_id);

        // Pre-create an empty obfuscated voucher_dir with NO manifest -> must fail closed!
        let voucher_dir = dir.path().join(&obf_dir);
        std::fs::create_dir_all(&voucher_dir).unwrap();
        let err = archive
            .archive_voucher(
                &voucher,
                &ACTORS.alice.identity.user_id,
                &REGULAR_TEST_STANDARD.0,
            )
            .unwrap_err();
        assert!(
            matches!(err, crate::storage::StorageError::IntegrityViolation(ref m) if m.contains("directory already contains records without a sealed manifest")),
            "empty pre-existing voucher_dir without manifest must fail closed, got: {err:?}"
        );

        // Remove the tampered empty dir, then archive legitimately -> atomic publish creates dir + record + manifest.
        std::fs::remove_dir(&voucher_dir).unwrap();
        archive
            .archive_voucher(
                &voucher,
                &ACTORS.alice.identity.user_id,
                &REGULAR_TEST_STANDARD.0,
            )
            .unwrap();
        assert!(voucher_dir.join(super::MANIFEST_FILE_NAME).exists());
        assert!(!dir.path().join(&voucher.voucher_id).exists());

        // Leftover `.staging-*` dir inside archive root must be ignored by find_transaction_by_id.
        let leftover_staging = dir.path().join(".staging-abandoned-123");
        std::fs::create_dir_all(&leftover_staging).unwrap();
        let (found_v, found_tx) = archive
            .find_transaction_by_id(&voucher.transactions.last().unwrap().t_id)
            .expect("leftover staging dir must not break find_transaction_by_id")
            .expect("archived voucher transaction must still be found");
        assert_eq!(found_v.voucher_id, voucher.voucher_id);
        assert_eq!(found_tx.t_id, voucher.transactions.last().unwrap().t_id);

        // Single-pass batch lookup finds present t_ids and ignores missing ones.
        let last_tid = voucher.transactions.last().unwrap().t_id.as_str();
        let batch = archive
            .find_transactions_by_ids(&[last_tid, "nonexistent-tx-id"])
            .expect("find_transactions_by_ids must succeed");
        assert_eq!(batch.len(), 1);
        assert_eq!(batch[last_tid].0.voucher_id, voucher.voucher_id);
        assert_eq!(batch[last_tid].1.t_id, last_tid);
    }
}
