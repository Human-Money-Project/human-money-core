//! # src/app_service/lifecycle.rs
//!
//! Contains all functions controlling the lifecycle of `AppService`,
//! such as initialization, login/logout, and recovery.
//! Also bundles profile management (public profile updates).

use super::{AppFacadeError, AppService, AppState, ProfileInfo, TransactionOutcome};
use crate::Error;
use crate::models::profile::PublicProfile;
use crate::models::storage_integrity::StorageIntegrityRecord;
use crate::services::mnemonic::MnemonicLanguage;
use crate::storage::{AccessMode, AuthMethod, FileStorage, SecondaryScope, WalletLockGuard};
use crate::wallet::Wallet;
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

const PROFILES_INDEX_FILE: &str = "profiles.json";
#[cfg(not(target_arch = "wasm32"))]
const PROFILES_INDEX_LOCK_FILE: &str = ".profiles.lock";
const MAX_PROFILE_NAME_CHARS: usize = 80;

#[cfg(not(target_arch = "wasm32"))]
static PROFILES_INDEX_PROCESS_MUTEX: std::sync::Mutex<()> = std::sync::Mutex::new(());

impl AppService {
    /// Serializes read-modify-write operations on `profiles.json` across threads and processes.
    pub(crate) fn with_profiles_index_lock<T>(
        &self,
        f: impl FnOnce() -> Result<T, Error>,
    ) -> Result<T, Error> {
        #[cfg(not(target_arch = "wasm32"))]
        {
            use std::io::ErrorKind;
            let _proc_guard = PROFILES_INDEX_PROCESS_MUTEX
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());

            crate::storage::file_storage::create_dir_all_restricted(&self.base_storage_path)
                .map_err(Error::from)?;
            let lock_path = self.base_storage_path.join(PROFILES_INDEX_LOCK_FILE);
            match fs::symlink_metadata(&lock_path) {
                Ok(meta) if !meta.file_type().is_file() => {
                    return Err(crate::storage::StorageError::IntegrityViolation(format!(
                        "Refusing non-regular profiles lock file or symlink at {}",
                        lock_path.display()
                    ))
                    .into());
                }
                Ok(_) => {}
                Err(err) if err.kind() == ErrorKind::NotFound => {}
                Err(err) => return Err(Error::from(err)),
            }

            let mut opts = fs::OpenOptions::new();
            opts.read(true).write(true).create(true).truncate(false);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            let lock_file = opts.open(&lock_path).map_err(Error::from)?;
            #[cfg(target_os = "android")]
            if let Err(err) = lock_file.lock() {
                if err.kind() != ErrorKind::Unsupported {
                    return Err(Error::from(err));
                }
            }
            #[cfg(not(target_os = "android"))]
            lock_file.lock().map_err(Error::from)?;
            // Hold `lock_file` and `_proc_guard` until `f()` completes.
            let res = f();
            drop(lock_file);
            res
        }
        #[cfg(target_arch = "wasm32")]
        {
            f()
        }
    }
    fn is_storage_integrity_valid(
        storage: &FileStorage,
        auth: &AuthMethod<'_>,
        user_id: &str,
    ) -> bool {
        match (
            storage.load_integrity(),
            storage.load_seal(auth),
            storage.get_all_item_hashes(),
        ) {
            (Ok(Some(ir)), Ok(Some(ref s)), Ok(hashes)) => matches!(
                ir.verify(&s.seal, hashes, user_id),
                Ok(crate::models::storage_integrity::IntegrityReport::Valid)
            ),
            _ => false,
        }
    }

    fn flush_pending_events_and_cleanup_if_intact(
        storage: &mut FileStorage,
        wallet: &mut Wallet,
        identity: &crate::models::profile::UserIdentity,
        auth: &AuthMethod<'_>,
        cleanup_on_login: bool,
    ) -> Result<(), Error> {
        if !Self::is_storage_integrity_valid(storage, auth, &identity.user_id) {
            log::warn!(
                "Skipping login event flush and storage cleanup because storage integrity is compromised."
            );
            return Ok(());
        }

        let mut cleanup_report = None;
        if cleanup_on_login && !wallet.clock_drift_detected {
            cleanup_report =
                Some(wallet.run_storage_cleanup(None, super::DEFAULT_ARCHIVE_GRACE_PERIOD_YEARS)?);
        }

        let sealed_cleanup = cleanup_report
            .as_ref()
            .is_some_and(|r| r.has_sealed_changes());
        let non_sealed_cleanup = cleanup_report
            .as_ref()
            .is_some_and(|r| r.has_non_sealed_changes());

        if !wallet.pending_events.is_empty() || wallet.needs_lifecycle_persist || sealed_cleanup {
            Self::persist_lifecycle_wallet_and_seal(storage, wallet, identity, auth)?;
        } else if non_sealed_cleanup {
            if let Err(e) = storage.persist_non_sealed_tiers(auth, wallet) {
                log::warn!(
                    "Non-sealed tier persistence failed after login cleanup: {}",
                    e
                );
            }
        }
        Ok(())
    }

    fn finish_lifecycle_tx(
        tx: crate::storage::wallet_transaction::WalletTransaction,
        storage: &FileStorage,
        wallet: &mut Wallet,
    ) -> Result<(), Error> {
        match tx.commit(storage) {
            Ok(()) => Ok(()),
            Err(crate::StorageError::UncertainCommit {
                reason,
                transaction_id,
                generation,
            }) => {
                let _ = tx.abort(storage);
                wallet.loaded_generation = generation;
                Err(Error::UncertainOutcome {
                    reason,
                    transaction_id,
                    recovered_generation: generation,
                })
            }
            Err(err) => {
                let _ = tx.abort(storage);
                Err(err.into())
            }
        }
    }

    fn persist_lifecycle_wallet_and_seal(
        storage: &mut FileStorage,
        wallet: &mut Wallet,
        identity: &crate::models::profile::UserIdentity,
        auth: &AuthMethod<'_>,
    ) -> Result<(), Error> {
        let event_months: std::collections::BTreeSet<String> = wallet
            .pending_events
            .iter()
            .map(|ev| ev.timestamp.format("%Y_%m").to_string())
            .collect();
        let scope = crate::storage::wallet_transaction::TransactionScope::FullWallet {
            event_months,
            companion_writes: Vec::new(),
            companion_deletes: Vec::new(),
        };
        let budget = crate::storage::wallet_transaction::BudgetMode::Recovery;
        let tx = storage.begin_wallet_transaction_scoped(auth, &scope, budget)?;
        let pre_budget = tx.pre_budget_snapshot();
        let updated_seal = match (|| -> Result<crate::models::seal::WalletSeal, Error> {
            storage.commit_wallet_atomic(wallet, identity, auth)?;
            let updated_seal = crate::storage::seal_service::SealService::persist_seal_for_wallet_state_with_policy(
                storage,
                identity,
                auth,
                wallet,
                crate::storage::seal_service::SealTimestampPolicy::AlwaysPreserve,
            )?;
            storage.verify_scope_snapshot_budget(&scope, budget, pre_budget)?;
            Ok(updated_seal)
        })() {
            Ok(seal) => seal,
            Err(err) => {
                let _ = tx.abort(storage);
                return Err(err);
            }
        };
        Self::finish_lifecycle_tx(tx, storage, wallet)?;
        wallet.needs_lifecycle_persist = false;
        wallet.adopt_committed_seal(&updated_seal);
        if let Err(e) = storage.persist_non_sealed_tiers(auth, wallet) {
            log::warn!(
                "Non-sealed tier persistence failed after lifecycle commit: {}",
                e
            );
        }
        Ok(())
    }

    // --- Lifecycle Management ---

    /// Initializes a new `AppService` in the `Locked` state.
    ///
    /// # Arguments
    /// * `base_storage_path` - The path to the base directory where all
    ///   profile subdirectories and `profiles.json` are stored.
    pub fn new(base_storage_path: &Path) -> Result<Self, Error> {
        crate::storage::file_storage::create_dir_all_restricted(base_storage_path)
            .map_err(Error::from)?;
        Ok(AppService {
            base_storage_path: base_storage_path.to_path_buf(),
            state: AppState::Locked,
        })
    }

    /// Returns `true` when the currently unlocked wallet detected system clock drift
    /// against its last verified `WalletSeal` (causing conservative cleanup / expiration skips).
    pub fn is_clock_drift_detected(&self) -> bool {
        match &self.state {
            AppState::Unlocked { wallet, .. } => wallet.is_clock_drift_detected(),
            AppState::Locked => false,
        }
    }

    /// Returns `true` when the currently unlocked wallet sees a forward system-clock jump
    /// beyond `MAX_FORWARD_CLOCK_DRIFT_DAYS` relative to its verified `WalletSeal`.
    pub fn is_forward_clock_drift(&self) -> bool {
        match &self.state {
            AppState::Unlocked { wallet, .. } => wallet.is_forward_clock_drift(),
            AppState::Locked => false,
        }
    }

    /// Returns Core's conservative Law-4 cleanup timestamp (`min(now_utc, last_seal_timestamp)`)
    /// as a UTC `DateTime`, or `None` if locked or if clock drift has been detected (`F19`).
    pub fn conservative_cleanup_now_utc(&mut self) -> Option<chrono::DateTime<chrono::Utc>> {
        match &mut self.state {
            AppState::Unlocked { wallet, .. } => wallet.conservative_cleanup_now(),
            AppState::Locked => None,
        }
    }

    /// Returns Core's conservative Law-4 cleanup timestamp (`min(now_utc, last_seal_timestamp)`)
    /// in Unix seconds, or `None` if locked or if clock drift has been detected (`#4` systemic guard).
    pub fn conservative_cleanup_now_secs(&mut self) -> Option<u64> {
        self.conservative_cleanup_now_utc()
            .map(|dt| dt.timestamp().max(0) as u64)
    }

    /// Explicitly confirms a forward system-clock advance (e.g. wallet dormant >5 years or >90d
    /// soak lag, `#7b`), advancing `WalletSeal.payload.timestamp` to `now_utc()`, running the
    /// voucher expiration sweep, and clearing `clock_drift_detected`.
    /// Rejects if `now_utc() < last_seal_timestamp` or if no verified local seal timestamp exists.
    pub fn confirm_forward_clock_advance(
        &mut self,
        wallet_password: Option<&str>,
    ) -> Result<(), Error> {
        self.require_access_mode(AccessMode::Full, wallet_password)?;
        crate::app_service::orchestrator::TransactionOrchestrator::execute_with_policy_and_budget(
            self,
            wallet_password,
            crate::app_service::orchestrator::ReloadPolicy::IfGenerationMismatch,
            crate::storage::wallet_transaction::BudgetMode::Recovery,
            |temp_wallet, identity, _, _| {
                let now = crate::services::utils::now_utc();
                let Some(seal_ts) = temp_wallet.last_seal_timestamp else {
                    return TransactionOutcome::Rollback(Error::App(
                        crate::error::AppError::MissingLocalSeal,
                    ));
                };
                if now < seal_ts {
                    return TransactionOutcome::Rollback(Error::InvalidTimestamp(format!(
                        "Cannot confirm forward clock advance while current clock ({}) is behind seal timestamp ({})",
                        now.to_rfc3339(),
                        seal_ts.to_rfc3339()
                    )));
                }
                temp_wallet.run_expiration_sweep(identity, now);
                temp_wallet.clock_drift_detected = false;
                TransactionOutcome::CommitWithSealPolicy {
                    value: (),
                    policy:
                        crate::storage::seal_service::SealTimestampPolicy::ConfirmForwardAdvance,
                }
            },
        )
    }

    /// Returns true if the service is in the `Unlocked` state.
    pub fn is_wallet_unlocked(&self) -> bool {
        matches!(self.state, AppState::Unlocked { .. })
    }

    /// Returns true if the currently unlocked session belongs to `folder_name`.
    pub fn is_active_profile(&self, folder_name: &str) -> bool {
        let target = self.base_storage_path.join(folder_name);
        match &self.state {
            AppState::Unlocked { storage, .. } => {
                if storage.user_storage_path == target {
                    return true;
                }
                match (
                    storage.user_storage_path.canonicalize(),
                    target.canonicalize(),
                ) {
                    (Ok(a), Ok(b)) => a == b,
                    _ => false,
                }
            }
            AppState::Locked => false,
        }
    }

    /// Lists all available profiles configured in the base directory.
    ///
    /// Reads the central `profiles.json` file and returns a list of `ProfileInfo`
    /// objects suitable for display in a login screen.
    ///
    /// # Returns
    /// A `Result` containing a vector of `ProfileInfo` or an error message
    /// if the index file cannot be read or parsed.
    pub fn list_profiles(&self) -> Result<Vec<ProfileInfo>, Error> {
        let index_path = self.base_storage_path.join(PROFILES_INDEX_FILE);
        if !index_path.exists() {
            return Ok(Vec::new()); // No profiles exist, not an error.
        }

        let content = fs::read_to_string(index_path).map_err(Error::from)?;
        if content.trim().is_empty() {
            return Ok(Vec::new());
        }

        serde_json::from_str(&content).map_err(Error::from)
    }

    /// Generates a new BIP-39 mnemonic phrase (seed words).
    ///
    /// This method is static and can be called without a loaded wallet.
    pub fn generate_mnemonic(word_count: u32, language: MnemonicLanguage) -> Result<String, Error> {
        crate::services::mnemonic::MnemonicProcessor::generate(word_count as usize, language)
    }

    /// Returns the word list for a specific language.
    pub fn get_mnemonic_wordlist(language: MnemonicLanguage) -> Vec<&'static str> {
        crate::services::mnemonic::MnemonicProcessor::get_wordlist(language)
    }

    /// Validates a BIP-39 mnemonic phrase entered by the user.
    ///
    /// This method is static and can be called without a loaded wallet.
    pub fn validate_mnemonic(mnemonic: &str, language: MnemonicLanguage) -> Result<(), Error> {
        crate::services::mnemonic::MnemonicProcessor::validate(mnemonic, language)
    }

    /// Creates a completely new user profile and wallet and stores it encrypted.
    ///
    /// This function derives an anonymous folder name from secrets, stores
    /// the wallet in this folder, and adds an entry to the central `profiles.json`.
    /// On success, the service transitions to the `Unlocked` state.
    ///
    /// # Arguments
    /// * `profile_name` - The human-readable name for the new profile. Must be unique.
    /// * `mnemonic` - The BIP-39 mnemonic phrase for generating master keys.
    /// * `passphrase` - An optional additional passphrase for the mnemonic.
    /// * `password` - The password used to encrypt the new wallet.
    #[allow(clippy::too_many_arguments)]
    pub fn create_profile(
        &mut self,
        profile_name: &str,
        mnemonic: &str,
        passphrase: Option<&str>,
        password: &str,
        language: MnemonicLanguage,
        local_instance_id: String,
        retain_mnemonic: bool,
        origin: crate::models::seal::ProfileCreationOrigin,
    ) -> Result<(), Error> {
        if password.is_empty() {
            return Err(crate::storage::StorageError::EmptyPassword.into());
        }
        if local_instance_id.trim().is_empty() {
            return Err(Error::App(crate::error::AppError::InvariantViolation {
                message: "local_instance_id must not be empty".to_string(),
            }));
        }

        let profiles = self.list_profiles()?;
        if profiles.iter().any(|p| p.profile_name == profile_name) {
            return Err(Error::ProfileAlreadyExists(format!(
                "A profile with the name '{}' already exists.",
                profile_name
            )));
        }

        let folder_name = Self::derive_folder_name(mnemonic, passphrase);
        let profile_path = self.base_storage_path.join(&folder_name);

        // --- SECURITY GUARD: Detect bad instance_id storage ---
        self.check_instance_id_trap(&profile_path)?;

        let has_creating_sentinel = fs::symlink_metadata(profile_path.join(".creating"))
            .is_ok_and(|m| m.file_type().is_file());
        if profile_path.exists() && !has_creating_sentinel {
            return Err(Error::ProfileAlreadyExists(
                "A profile with these secrets already exists (folder collision).".to_string(),
            ));
        }

        let (mut wallet, identity) = Wallet::new_from_mnemonic(
            mnemonic,
            passphrase,
            language,
            local_instance_id.clone(),
            retain_mnemonic,
        )?;

        let staging_path = self.base_storage_path.join(format!(
            ".{}.create_tmp.{}",
            folder_name,
            uuid::Uuid::new_v4().simple()
        ));
        crate::storage::file_storage::create_dir_all_restricted(&staging_path)?;
        let mut storage = FileStorage::new(staging_path.clone());

        let persist_res = (|| -> Result<FileStorage, Error> {
            storage.write_atomic(".creating", b"creating")?;
            wallet.save(&mut storage, &identity, &AuthMethod::Password(password))?;

            // --- WALLET SEAL: Create initial seal (Epoch 0 for Fresh, Epoch 1 for SeedOnlyRecovery) ---
            let initial_seal = crate::storage::seal_service::SealService::create_initial_seal(
                &mut storage,
                &identity,
                &AuthMethod::Password(password),
                &wallet,
                origin,
            )?;
            wallet.adopt_committed_seal(&initial_seal);
            storage.sync_directory(&staging_path)?;
            // --- WALLET SEAL END ---

            // Atomically promote staging folder & commit profiles.json under index lock.
            self.with_profiles_index_lock(|| {
                let mut current_profiles = self.list_profiles()?;
                if current_profiles
                    .iter()
                    .any(|p| p.profile_name == profile_name)
                {
                    return Err(Error::ProfileAlreadyExists(format!(
                        "A profile with the name '{}' already exists.",
                        profile_name
                    )));
                }
                // #9 (Law 4): Scan ALL indexed profiles (including `restore_<uuid>`) for the same
                // cryptographic identity and clean up any unindexed orphaned `restore_*` folders.
                let same_id_profiles =
                    self.find_same_identity_profiles_and_cleanup_orphans(&identity, None)?;
                if !same_id_profiles.is_empty() {
                    return Err(Error::ProfileAlreadyExists(
                        "A profile for this identity already exists on this device.".to_string(),
                    ));
                }
                if profile_path.exists() {
                    let can_cleanup_orphan = !current_profiles
                        .iter()
                        .any(|p| p.folder_name == folder_name)
                        && fs::symlink_metadata(profile_path.join(".creating"))
                            .is_ok_and(|m| m.file_type().is_file());
                    if can_cleanup_orphan {
                        fs::remove_dir_all(&profile_path)?;
                    } else {
                        return Err(Error::ProfileAlreadyExists(
                            "A profile with these secrets already exists (folder collision)."
                                .to_string(),
                        ));
                    }
                }

                fs::rename(&staging_path, &profile_path)?;
                let mut committed_to_index = false;
                let commit_result = (|| -> Result<FileStorage, Error> {
                    let committed_storage = FileStorage::new(profile_path.clone());
                    committed_storage.sync_directory(&self.base_storage_path)?;
                    committed_storage.lock()?;

                    current_profiles.push(ProfileInfo {
                        profile_name: profile_name.to_string(),
                        folder_name,
                    });
                    let updated_index = serde_json::to_string_pretty(&current_profiles)?;
                    FileStorage::new(self.base_storage_path.clone())
                        .write_atomic(PROFILES_INDEX_FILE, updated_index.as_bytes())?;
                    committed_to_index = true;

                    committed_storage.remove_durable(".creating")?;
                    Ok(committed_storage)
                })();
                match commit_result {
                    Ok(committed_storage) => Ok(committed_storage),
                    Err(err) => {
                        if !committed_to_index {
                            let _ = fs::remove_dir_all(&profile_path);
                        }
                        Err(err)
                    }
                }
            })
        })();

        let committed_storage = match persist_res {
            Ok(s) => s,
            Err(err) => {
                drop(storage);
                let _ = fs::remove_dir_all(&staging_path);
                return Err(err);
            }
        };

        self.state =
            AppState::unlocked(committed_storage, wallet, identity, None, AccessMode::Full);

        Ok(())
    }

    /// Unlocks an existing wallet and loads it into memory.
    ///
    /// # Arguments
    /// * `folder_name` - The anonymous folder name of the profile to load.
    /// * `password` - The password to decrypt the wallet.
    ///
    /// # Errors
    /// Fails if the profile does not exist, password is incorrect, or
    /// wallet files cannot be read.
    fn validate_profile_folder_name(folder_name: &str) -> Result<(), Error> {
        if folder_name.is_empty()
            || folder_name == "."
            || folder_name.contains('/')
            || folder_name.contains('\\')
            || folder_name.contains("..")
            || folder_name.contains('\0')
        {
            return Err(Error::ProfileNotFound(
                "Invalid profile folder name.".to_string(),
            ));
        }
        Ok(())
    }

    pub fn login(
        &mut self,
        folder_name: &str,
        password: &str,
        cleanup_on_login: bool,
        local_instance_id: String,
    ) -> Result<(), Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        // --- SECURITY GUARD: Detect bad instance_id storage ---
        self.check_instance_id_trap(&profile_path)?;

        let mut storage = FileStorage::new(profile_path);

        // Lock before recovery, authentication gates, or wallet reads.
        let mut login_guard = crate::storage::WalletLockGuard::new(&storage)?;
        // Recover interrupted wallet transactions (including password-rotation journals)
        // BEFORE deriving the session key from on-disk `profile.enc`.
        storage.recover_wallet_transaction(&AuthMethod::Password(password))?;
        let derived_pk = zeroize::Zeroizing::new(storage.derive_key_for_session(password)?);
        let auth = AuthMethod::SessionKey(*derived_pk);

        let (mut wallet, identity) = Wallet::load(&storage, &auth, local_instance_id.clone())?;

        // --- WALLET SEAL: Load seal and verify RAW state hash & loaded wallet state ---
        let own_seal =
            Self::verify_seal_on_login_with_auth(&storage, &auth, &local_instance_id, &wallet)?;
        self.assert_no_newer_same_identity_sibling(folder_name, &identity, &own_seal)?;
        // --- WALLET SEAL: Pre-Check END ---

        Self::flush_pending_events_and_cleanup_if_intact(
            &mut storage,
            &mut wallet,
            &identity,
            &auth,
            cleanup_on_login,
        )?;

        // Acquire lock
        storage.lock()?;
        if fs::symlink_metadata(storage.user_storage_path.join(".creating"))
            .is_ok_and(|m| m.file_type().is_file())
        {
            let _ = storage.remove_durable(".creating");
        }
        login_guard.keep_session_lock();
        storage.adopt_session_lock();
        drop(login_guard);

        self.state = AppState::unlocked(storage, wallet, identity, None, AccessMode::Full);

        Ok(())
    }

    /// Recovers a wallet using the mnemonic phrase and sets a new password, lifting `ForkDetected`
    /// (or recovering a missing/unlocked seal) and advancing the seal epoch.
    /// Hard-locks (`SupersededByHandover`, `ConcurrentCloneDetected`) fail closed and require
    /// backup restore / full seed recovery.
    ///
    /// # Arguments
    /// * `folder_name` - The anonymous folder name of the profile to recover.
    /// * `mnemonic` - The mnemonic phrase for wallet recovery.
    /// * `passphrase` - Optional passphrase used during creation.
    /// * `new_password` - The new password with which to encrypt the wallet.
    /// * `expected_user_id` - Optional canonical user ID verifying the recovered profile identity.
    #[allow(clippy::too_many_arguments)]
    pub fn recover_wallet_and_set_new_password(
        &mut self,
        folder_name: &str,
        mnemonic: &str,
        passphrase: Option<&str>,
        new_password: &str,
        language: MnemonicLanguage,
        local_instance_id: String,
        expected_user_id: Option<&str>,
    ) -> Result<(), Error> {
        let recovery_auth = AuthMethod::Mnemonic(mnemonic, passphrase, language);
        self.recover_wallet_and_set_new_password_with_auth_inner(
            folder_name,
            &recovery_auth,
            new_password,
            local_instance_id,
            false,
            expected_user_id,
        )
        .map(|_| ())
    }

    /// Resets the local profile password using mnemonic credentials inside an atomic wallet
    /// transaction while preserving any pre-existing `SealLockReason` (such as `ForkDetected` or
    /// `SupersededByHandover`) and its seal epoch without unlocking the wallet into memory.
    ///
    /// Returns `Ok(Some(lock_reason))` if a pre-existing seal lock was preserved on disk, or
    /// `Ok(None)` if no lock existed (in which case the profile is recovered and unlocked).
    #[allow(clippy::too_many_arguments)]
    pub fn reset_local_password_with_mnemonic(
        &mut self,
        folder_name: &str,
        mnemonic: &str,
        passphrase: Option<&str>,
        new_password: &str,
        language: MnemonicLanguage,
        local_instance_id: String,
        expected_user_id: Option<&str>,
    ) -> Result<Option<crate::models::seal::SealLockReason>, Error> {
        let recovery_auth = AuthMethod::Mnemonic(mnemonic, passphrase, language);
        self.recover_wallet_and_set_new_password_with_auth_inner(
            folder_name,
            &recovery_auth,
            new_password,
            local_instance_id,
            true,
            expected_user_id,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn recover_wallet_and_set_new_password_with_auth_inner(
        &mut self,
        folder_name: &str,
        auth_method: &AuthMethod<'_>,
        new_password: &str,
        local_instance_id: String,
        preserve_lock_reason: bool,
        expected_user_id: Option<&str>,
    ) -> Result<Option<crate::models::seal::SealLockReason>, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        // --- SECURITY GUARD: Detect bad instance_id storage ---
        self.check_instance_id_trap(&profile_path)?;

        let mut storage = FileStorage::new(profile_path);

        let mut recovery_guard = crate::storage::WalletLockGuard::new(&storage)?;
        storage.recover_wallet_transaction(auth_method)?;

        // 1. Load the wallet with the recovery credential (opens the "second lock").
        let (mut wallet, identity) =
            Wallet::load(&storage, auth_method, local_instance_id.clone())?;

        if let Some(exp) = expected_user_id
            && identity.user_id != exp
        {
            return Err(Error::ValidationFailed(
                "Target profile identity does not match recovery user ID".to_string(),
            ));
        }

        // 2. Load the pre-existing seal and integrity record fail-closed BEFORE mutating disk state.
        let existing_record = storage
            .load_seal(auth_method)?
            .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
        self.assert_no_newer_same_identity_sibling(folder_name, &identity, &existing_record.seal)?;

        if preserve_lock_reason {
            match existing_record.seal.verify_integrity(
                &identity.user_id,
                &identity.user_id,
                &local_instance_id,
            )? {
                crate::models::seal::SealValidationResult::Valid => {}
                crate::models::seal::SealValidationResult::DeviceMismatch { expected, actual } => {
                    return Err(Error::App(crate::error::AppError::DeviceMismatch {
                        message: format!(
                            "Device Mismatch: wallet is bound to '{}', cannot reset local password from '{}'.",
                            expected, actual
                        ),
                    }));
                }
                other => {
                    return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                        details: format!("{:?}", other),
                    }));
                }
            }
        } else {
            if let Some(reason) = &existing_record.lock_reason
                && !matches!(reason, crate::models::seal::SealLockReason::ForkDetected)
            {
                return Err(reason.to_error());
            }
            match existing_record.seal.verify_integrity(
                &identity.user_id,
                &identity.user_id,
                &existing_record.seal.payload.instance_id,
            )? {
                crate::models::seal::SealValidationResult::Valid => {}
                other => {
                    return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                        details: format!("{:?}", other),
                    }));
                }
            }
        }

        // #6B: Unify raw-state/seal/integrity verification across both password-reset and recovery paths
        // BEFORE mutating wallet status via `prepare_for_recovery_restore`.
        crate::storage::seal_service::SealService::verify_raw_disk_state_matches_seal(
            &storage,
            auth_method,
            &existing_record.seal,
        )?;
        if !wallet.needs_lifecycle_persist {
            crate::storage::seal_service::SealService::verify_state_matches_seal(
                &storage,
                auth_method,
                &wallet,
            )?;
        }
        super::orchestrator::verify_storage_integrity_for_storage(
            &storage,
            Some(&existing_record.seal),
            &identity.user_id,
        )?;
        if !preserve_lock_reason {
            let _ = wallet.prepare_for_recovery_restore();
        }

        let preserved_lock_reason = if preserve_lock_reason {
            existing_record.lock_reason.clone()
        } else {
            None
        };
        let is_locked_reset = preserve_lock_reason && existing_record.is_locked();

        // 3. Wrap conditional wallet save, password reset, seal update, and integrity update in a
        // scoped undo-journaled WalletTransaction.
        let initial_gen = storage.read_generation()?;
        let needs_wallet_save = !preserve_lock_reason
            || (!is_locked_reset
                && (!wallet.pending_events.is_empty() || wallet.needs_lifecycle_persist));
        let scope = if needs_wallet_save {
            let event_months: std::collections::BTreeSet<String> = wallet
                .pending_events
                .iter()
                .map(|ev| ev.timestamp.format("%Y_%m").to_string())
                .collect();
            crate::storage::wallet_transaction::TransactionScope::FullWallet {
                event_months,
                companion_writes: Vec::new(),
                companion_deletes: Vec::new(),
            }
        } else {
            crate::storage::wallet_transaction::TransactionScope::CompanionOnly {
                writes: Vec::new(),
                deletes: Vec::new(),
            }
        };
        let budget = crate::storage::wallet_transaction::BudgetMode::Recovery;
        let tx = storage.begin_wallet_transaction_scoped(auth_method, &scope, budget)?;
        let pre_budget = tx.pre_budget_snapshot();
        let sealed_record = match (|| -> Result<crate::models::seal::WalletSeal, Error> {
            if needs_wallet_save {
                storage.commit_wallet_atomic(&mut wallet, &identity, auth_method)?;
            }

            storage.reset_profile_password_container(&identity, new_password)?;

            let auth_for_seal = AuthMethod::Password(new_password);
            let sealed_record = if is_locked_reset {
                // Keep the locked seal, epoch, recent_seals, pinned_backup_hashes, and lock_reason
                // intact, re-encrypted under the new password within the same atomic transaction.
                storage.save_seal(&auth_for_seal, &existing_record)?;
                existing_record.seal.clone()
            } else if preserve_lock_reason {
                if needs_wallet_save {
                    crate::storage::seal_service::SealService::persist_seal_for_wallet_state_with_policy(
                        &mut storage,
                        &identity,
                        &auth_for_seal,
                        &wallet,
                        crate::storage::seal_service::SealTimestampPolicy::AlwaysPreserve,
                    )?
                } else {
                    storage.save_seal(&auth_for_seal, &existing_record)?;
                    existing_record.seal.clone()
                }
            } else {
                crate::storage::seal_service::SealService::persist_recovered_epoch_seal(
                    &mut storage,
                    &identity,
                    &auth_for_seal,
                    &wallet,
                    crate::storage::seal_service::EpochRecoveryParams {
                        previous_seal: Some(&existing_record.seal),
                        initial_tx_nonce: 0,
                        recent_seals: existing_record.recent_seals.clone(),
                        pinned_backup_hashes: existing_record.pinned_backup_hashes.clone(),
                        write_integrity: false,
                        min_next_epoch: None,
                        reset_chain_root: false,
                    },
                )?
            };

            // --- INTEGRITY UPDATE ---
            let item_hashes = storage.get_all_item_hashes()?;
            let integrity_record =
                StorageIntegrityRecord::create_record(&identity, &sealed_record, item_hashes)?;
            storage.save_integrity(&integrity_record)?;

            if storage.read_generation()? == initial_gen {
                let new_gen = storage.advance_generation(initial_gen)?;
                wallet.loaded_generation = new_gen;
            }
            storage.verify_scope_snapshot_budget(&scope, budget, pre_budget)?;
            Ok(sealed_record)
        })() {
            Ok(seal) => seal,
            Err(err) => {
                let _ = tx.abort(&storage);
                return Err(err);
            }
        };
        if let Err(err) = Self::finish_lifecycle_tx(tx, &storage, &mut wallet) {
            if err.is_uncertain_outcome() {
                let _ = storage.wipe_secondary_auth_slot();
            }
            return Err(err);
        }
        if let Err(err) = storage.wipe_secondary_auth_slot() {
            log::warn!(
                "Failed to remove secondary auth slot after recovery password reset: {}",
                err
            );
        }
        if needs_wallet_save {
            wallet.needs_lifecycle_persist = false;
            if let Err(e) =
                storage.persist_non_sealed_tiers(&AuthMethod::Password(new_password), &wallet)
            {
                log::warn!(
                    "Non-sealed tier persistence failed after recovery commit: {}",
                    e
                );
            }
        }
        wallet.adopt_committed_seal(&sealed_record);

        if let Some(lock_reason) = preserved_lock_reason {
            drop(recovery_guard);
            self.logout();
            return Ok(Some(lock_reason));
        }

        // Acquire lock (ensure any previously unlocked AppState is cleanly released first, #17c.2).
        self.logout();
        storage.lock()?;
        recovery_guard.keep_session_lock();
        storage.adopt_session_lock();
        drop(recovery_guard);

        self.state = AppState::unlocked(storage, wallet, identity, None, AccessMode::Full);

        Ok(None)
    }

    /// Locks the wallet and removes sensitive data (private key, session key) from memory.
    ///
    /// Resets state back to `Locked`. This operation cannot fail.
    pub fn logout(&mut self) {
        if let AppState::Unlocked { storage, .. } = &self.state {
            let _ = storage.unlock(); // Ignore errors during unlock
        }
        self.state = AppState::Locked;
    }

    /// Activates the "remember password" feature for a specified duration (in seconds).
    ///
    /// Verifies the password, derives the storage key, and keeps it in memory.
    /// This is the prerequisite for performing actions without re-entering password.
    ///
    /// # Arguments
    /// * `password` - Password for verification and key derivation.
    /// * `duration_seconds` - Session duration in seconds.
    pub fn unlock_session(&mut self, password: &str, duration_seconds: u64) -> Result<(), Error> {
        match &mut self.state {
            AppState::Unlocked {
                storage,
                wallet: _,
                identity: _,
                session_cache,
                base_access_mode,
            } => {
                if *base_access_mode != AccessMode::Full {
                    return Err(Error::App(crate::error::AppError::InsufficientAccessMode {
                        required: AccessMode::Full.as_str().to_string(),
                        current: base_access_mode.as_str().to_string(),
                    }));
                }
                // Verify the password by trying to derive the session key
                let session_key = storage.derive_key_for_session(password)?;

                // Test whether the derived key is valid by using it
                // to decrypt the encrypted file key.
                // This validates that the password was correct.
                storage.test_session_key(&session_key)?;

                if duration_seconds == 0 {
                    *session_cache = None;
                } else {
                    *session_cache = Some(super::SessionCache {
                        session_key,
                        granted_mode: AccessMode::Full,
                        session_duration: Duration::from_secs(duration_seconds),
                        last_activity: Instant::now(),
                    });
                }

                Ok(())
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Unlocks a secondary session cache (e.g. for PIN-authenticated `DailyPay` or `ReceiveOnly` sessions).
    pub fn unlock_secondary_session(
        &mut self,
        secondary_secret: &str,
        duration_seconds: u64,
    ) -> Result<(), Error> {
        match &mut self.state {
            AppState::Unlocked {
                storage,
                identity,
                session_cache,
                base_access_mode,
                ..
            } => {
                if *base_access_mode == AccessMode::Full {
                    return Err(Error::App(crate::error::AppError::InsufficientAccessMode {
                        required: AccessMode::Full.as_str().to_string(),
                        current: AccessMode::DailyPay.as_str().to_string(),
                    }));
                }
                let session_key = storage.derive_secondary_key_for_session(secondary_secret)?;
                storage.test_secondary_session_key(&session_key)?;
                let scope = storage.load_secondary_scope(
                    &AuthMethod::SecondarySessionKey(session_key),
                    &identity.user_id,
                )?;
                let granted_mode = AccessMode::from(scope);
                if duration_seconds == 0 {
                    *session_cache = None;
                } else {
                    *session_cache = Some(super::SessionCache {
                        session_key,
                        granted_mode,
                        session_duration: Duration::from_secs(duration_seconds),
                        last_activity: Instant::now(),
                    });
                }
                Ok(())
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Returns `true` if a secondary auth slot (`.secondary_auth.json`) exists for `folder_name`.
    pub fn has_secondary_auth(&self, folder_name: &str) -> Result<bool, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }
        Ok(FileStorage::new(profile_path).has_secondary_slot())
    }

    /// Configures or replaces the secondary authentication secret and permission scope (W8-#6).
    ///
    /// Transactionally rekeys `profile.enc` with a fresh `password_kdf_salt` (cryptographically
    /// invalidating any stolen copy of an older `.secondary_auth.json`) BEFORE writing the new
    /// `.secondary_auth.json` after commit. Preserves `base_access_mode` (never escalates to `Full`).
    pub fn enable_secondary_auth(
        &mut self,
        master_password: &str,
        secondary_secret: &str,
        scope: SecondaryScope,
    ) -> Result<(), Error> {
        if master_password.is_empty() || secondary_secret.is_empty() {
            return Err(crate::storage::StorageError::EmptyPassword.into());
        }
        self.rekey_profile_password_transactional(
            master_password,
            master_password,
            false,
            false,
            |storage,
             identity,
             new_pw_key,
             new_pw_salt,
             file_key,
             session_cache,
             base_access_mode| {
                // Rotate session_cache immediately after `tx.commit()` committed the new salt so
                // an I/O failure on `.secondary_auth.json` never leaves a stale `session_key`.
                *session_cache = match session_cache.take() {
                    Some(prev) if !prev.is_expired() && !prev.is_secondary() => {
                        Some(super::SessionCache {
                            session_key: **new_pw_key,
                            granted_mode: AccessMode::Full,
                            session_duration: prev.session_duration,
                            last_activity: Instant::now(),
                        })
                    }
                    _ => None,
                };
                storage.write_secondary_auth_slot_with_key(
                    file_key,
                    new_pw_salt,
                    secondary_secret,
                    scope,
                    &identity.user_id,
                )?;
                if *base_access_mode != AccessMode::Full {
                    *base_access_mode = AccessMode::from(scope);
                }
                Ok(())
            },
        )
    }

    /// Removes the local secondary authentication slot after freshly verifying `master_password`
    /// and transactionally rotating `profile.enc`'s `password_kdf_salt` (W8-#6) so any offline
    /// backup of `.secondary_auth.json` can no longer unwrap `file_key`.
    pub fn disable_secondary_auth(&mut self, master_password: &str) -> Result<(), Error> {
        self.rekey_profile_password_transactional(
            master_password,
            master_password,
            false,
            true,
            |storage,
             _identity,
             new_pw_key,
             _new_pw_salt,
             _file_key,
             session_cache,
             base_access_mode| {
                *session_cache = match session_cache.take() {
                    Some(prev) if !prev.is_expired() && !prev.is_secondary() => {
                        Some(super::SessionCache {
                            session_key: **new_pw_key,
                            granted_mode: AccessMode::Full,
                            session_duration: prev.session_duration,
                            last_activity: Instant::now(),
                        })
                    }
                    _ => None,
                };
                storage.wipe_secondary_auth_slot()?;
                *base_access_mode = AccessMode::Full;
                Ok(())
            },
        )
    }

    /// Unconditionally wipes the local secondary authentication slot (`.secondary_auth.json`)
    /// for `folder_name` (e.g. after 5 failed PIN attempts while locked).
    pub fn wipe_secondary_auth_slot(&mut self, folder_name: &str) -> Result<bool, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }
        let is_active = self.is_active_profile(folder_name);
        let wiped = {
            let mut storage = FileStorage::new(profile_path);
            let _guard = crate::storage::WalletLockGuard::new(&storage)?;
            storage.wipe_secondary_auth_slot().map_err(Error::from)?
        };
        if wiped && is_active {
            let should_logout = match &mut self.state {
                AppState::Unlocked {
                    session_cache,
                    base_access_mode,
                    ..
                } => {
                    if session_cache.as_ref().is_some_and(|c| c.is_secondary()) {
                        *session_cache = None;
                    }
                    *base_access_mode != AccessMode::Full
                }
                AppState::Locked => false,
            };
            if should_logout {
                self.logout();
            }
        }
        Ok(wiped)
    }

    /// Unlocks an existing wallet using the secondary authentication credential (e.g. PIN secret).
    /// Returns the granted [`AccessMode`] (`DailyPay` or `ReceiveOnly`). Mnemonic entropy stays
    /// cryptographically inaccessible on disk (`identity.mnemonic_entropy == None`).
    pub fn login_with_secondary(
        &mut self,
        folder_name: &str,
        secondary_secret: &str,
        cleanup_on_login: bool,
        local_instance_id: String,
    ) -> Result<AccessMode, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        self.check_instance_id_trap(&profile_path)?;

        let mut storage = FileStorage::new(profile_path);
        let mut login_guard = crate::storage::WalletLockGuard::new(&storage)?;
        let derived_sk =
            zeroize::Zeroizing::new(storage.derive_secondary_key_for_session(secondary_secret)?);
        let auth = AuthMethod::SecondarySessionKey(*derived_sk);
        storage.recover_wallet_transaction(&auth)?;

        let (mut wallet, identity) = Wallet::load(&storage, &auth, local_instance_id.clone())?;

        let own_seal =
            Self::verify_seal_on_login_with_auth(&storage, &auth, &local_instance_id, &wallet)?;
        self.assert_no_newer_same_identity_sibling(folder_name, &identity, &own_seal)?;

        let scope = storage.load_secondary_scope(&auth, &identity.user_id)?;
        let granted_mode = AccessMode::from(scope);

        Self::flush_pending_events_and_cleanup_if_intact(
            &mut storage,
            &mut wallet,
            &identity,
            &auth,
            cleanup_on_login,
        )?;

        storage.lock()?;
        if fs::symlink_metadata(storage.user_storage_path.join(".creating"))
            .is_ok_and(|m| m.file_type().is_file())
        {
            let _ = storage.remove_durable(".creating");
        }
        login_guard.keep_session_lock();
        storage.adopt_session_lock();
        drop(login_guard);

        self.state = AppState::unlocked(storage, wallet, identity, None, granted_mode);

        Ok(granted_mode)
    }

    /// Validates `master_password` freshly against `profile.enc` and optionally grants a timed
    /// `AccessMode::Full` session cache (`duration_seconds > 0`).
    ///
    /// Never overwrites `base_access_mode` and never keeps `mnemonic_entropy` cached in RAM for
    /// secondary sessions (`export_mnemonic` loads freshly from disk). When `duration_seconds == 0`,
    /// any existing session cache is cleared (`None`) so privileged actions must pass `Some(password)`.
    pub fn elevate_session(
        &mut self,
        master_password: &str,
        duration_seconds: u64,
    ) -> Result<(), Error> {
        match &mut self.state {
            AppState::Unlocked {
                storage,
                session_cache,
                ..
            } => {
                storage.verify_password(master_password)?;

                if duration_seconds > 0 {
                    let session_key = storage.derive_key_for_session(master_password)?;
                    storage.test_session_key(&session_key)?;
                    *session_cache = Some(super::SessionCache {
                        session_key,
                        granted_mode: AccessMode::Full,
                        session_duration: Duration::from_secs(duration_seconds),
                        last_activity: Instant::now(),
                    });
                } else {
                    *session_cache = None;
                }
                Ok(())
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Shared crash-atomic `profile.enc` password/salt rekey driver (`change_password`,
    /// `enable_secondary_auth`, `disable_secondary_auth`, W8-#6).
    ///
    /// Re-wraps `file_key` and `vault_key` under a fresh `password_kdf_salt` inside a
    /// `WalletTransaction`, updates `storage_integrity.json` and `.wallet.generation`,
    /// and invokes `post_commit` strictly AFTER `tx.commit(&storage)` succeeds.
    fn rekey_profile_password_transactional<F>(
        &mut self,
        old_password: &str,
        new_password: &str,
        require_different: bool,
        promote_full_on_uncertain: bool,
        post_commit: F,
    ) -> Result<(), Error>
    where
        F: FnOnce(
            &mut FileStorage,
            &crate::models::profile::UserIdentity,
            &zeroize::Zeroizing<[u8; 32]>,
            &[u8; 16],
            &[u8],
            &mut Option<super::SessionCache>,
            &mut AccessMode,
        ) -> Result<(), Error>,
    {
        if old_password.is_empty() || new_password.is_empty() {
            return Err(crate::storage::StorageError::EmptyPassword.into());
        }

        let old_state = std::mem::replace(&mut self.state, AppState::Locked);
        let AppState::Unlocked { .. } = old_state else {
            return Err(Error::WalletLocked);
        };
        let mut restore = super::orchestrator::StateRestoreGuard {
            slot: &mut self.state,
            saved: Some(old_state),
        };

        let old_auth = AuthMethod::Password(old_password);
        let (_lock_guard, existing_record, reloaded_wallet, tx, pre_budget, scope, initial_gen) = {
            let (storage, wallet, identity) = match restore.saved.as_ref() {
                Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    ..
                }) => (storage, wallet, identity),
                _ => unreachable!(),
            };

            let lock_guard = WalletLockGuard::new(storage)?;
            let recovered = storage.recover_wallet_transaction(&old_auth)?;
            storage.verify_password(old_password)?;

            if require_different && old_password == new_password {
                return Err(Error::ValidationFailed(
                    "New password must differ from current password.".to_string(),
                ));
            }

            let existing_record = storage
                .load_seal(&old_auth)?
                .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
            if let Some(ref reason) = existing_record.lock_reason {
                return Err(reason.to_error());
            }

            match existing_record.seal.verify_integrity(
                &identity.user_id,
                &identity.user_id,
                &wallet.local_instance_id,
            )? {
                crate::models::seal::SealValidationResult::Valid => {}
                crate::models::seal::SealValidationResult::DeviceMismatch { expected, actual } => {
                    return Err(Error::App(crate::error::AppError::DeviceMismatch {
                        message: format!(
                            "Device Mismatch: wallet is bound to '{}', cannot change password from '{}'.",
                            expected, actual
                        ),
                    }));
                }
                other => {
                    return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                        details: format!("{:?}", other),
                    }));
                }
            }

            let initial_gen = storage.read_generation()?;
            let should_reload = recovered || initial_gen != wallet.loaded_generation;
            let reloaded_wallet = if should_reload {
                let local_instance_id = wallet.local_instance_id.clone();
                let (mut fresh_wallet, _) = Wallet::load(storage, &old_auth, local_instance_id)
                    .map_err(|e| {
                        Error::App(crate::error::AppError::ReloadFailed {
                            reason: e.to_string(),
                        })
                    })?;
                super::orchestrator::verify_loaded_or_raw_seal(storage, &old_auth, &fresh_wallet)?;
                super::orchestrator::StateMergeHook::apply(wallet, &mut fresh_wallet);
                Some(fresh_wallet)
            } else {
                super::orchestrator::verify_loaded_or_raw_seal(storage, &old_auth, wallet)?;
                None
            };

            super::orchestrator::verify_storage_integrity_for_storage(
                storage,
                Some(&existing_record.seal),
                &identity.user_id,
            )?;

            let scope = crate::storage::wallet_transaction::TransactionScope::CompanionOnly {
                writes: Vec::new(),
                deletes: Vec::new(),
            };
            let tx = storage.begin_wallet_transaction_scoped(
                &old_auth,
                &scope,
                crate::storage::wallet_transaction::BudgetMode::Recovery,
            )?;
            let pre_budget = tx.pre_budget_snapshot();

            (
                lock_guard,
                existing_record,
                reloaded_wallet,
                tx,
                pre_budget,
                scope,
                initial_gen,
            )
        };

        let Some(AppState::Unlocked {
            mut storage,
            mut wallet,
            identity,
            mut session_cache,
            mut base_access_mode,
        }) = restore.saved.take()
        else {
            unreachable!()
        };
        if let Some(fresh_wallet) = reloaded_wallet {
            wallet = fresh_wallet;
        }

        let budget = crate::storage::wallet_transaction::BudgetMode::Recovery;
        let persistence =
            (|| -> Result<(crate::storage::file_storage::RekeyedPasswordMaterial, u64), Error> {
                let rekeyed =
                    storage.rekey_profile_password_container(old_password, new_password)?;
                let item_hashes = storage.get_all_item_hashes()?;
                let integrity_record = StorageIntegrityRecord::create_record(
                    &identity,
                    &existing_record.seal,
                    item_hashes,
                )?;
                storage.save_integrity(&integrity_record)?;
                let new_gen = storage.advance_generation(initial_gen)?;
                storage.verify_scope_snapshot_budget(&scope, budget, pre_budget)?;
                tx.commit(&storage)?;
                Ok((rekeyed, new_gen))
            })();

        match persistence {
            Ok((rekeyed, new_gen)) => {
                wallet.loaded_generation = new_gen;
                let post_res = post_commit(
                    &mut storage,
                    &identity,
                    &rekeyed.password_key,
                    &rekeyed.password_salt,
                    &rekeyed.file_key,
                    &mut session_cache,
                    &mut base_access_mode,
                );
                restore.saved = Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                });
                post_res
            }
            Err(Error::Storage(crate::StorageError::UncertainCommit {
                reason,
                transaction_id,
                generation,
            })) => {
                let _ = tx.abort(&storage);
                let _ = storage.wipe_secondary_auth_slot();
                wallet.loaded_generation = generation;
                session_cache = None;
                if promote_full_on_uncertain {
                    base_access_mode = AccessMode::Full;
                }
                restore.saved = Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                });
                Err(Error::UncertainOutcome {
                    reason,
                    transaction_id,
                    recovered_generation: generation,
                })
            }
            Err(err) => {
                let abort_res = tx.abort(&storage);
                restore.saved = Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                });
                abort_res?;
                Err(err)
            }
        }
    }

    /// Changes the local profile password after freshly verifying `old_password` against
    /// `profile.enc`, re-wrapping both file and mnemonic-vault keys inside a crash-atomic
    /// `WalletTransaction`, updating `storage_integrity.json` and `.wallet.generation`,
    /// wiping any secondary auth slot, and rotating any active in-memory session cache.
    pub fn change_password(&mut self, old_password: &str, new_password: &str) -> Result<(), Error> {
        self.rekey_profile_password_transactional(
            old_password,
            new_password,
            true,
            true,
            |storage,
             _identity,
             new_pw_key,
             _new_pw_salt,
             _file_key,
             session_cache,
             base_access_mode| {
                if let Err(err) = storage.wipe_secondary_auth_slot() {
                    log::warn!(
                        "Failed to remove secondary auth slot after password change: {}",
                        err
                    );
                }
                *base_access_mode = AccessMode::Full;
                *session_cache = match session_cache.take() {
                    Some(prev) if !prev.is_expired() => Some(super::SessionCache {
                        session_key: **new_pw_key,
                        granted_mode: AccessMode::Full,
                        session_duration: prev.session_duration,
                        last_activity: Instant::now(),
                    }),
                    _ => None,
                };
                Ok(())
            },
        )
    }

    /// Deactivates the "remember password" feature immediately and clears the cached storage key from RAM.
    ///
    /// `AppService` remains `Unlocked` (read access works), demotes any temporary `Full` step-up back to
    /// `base_access_mode`, and clears any cached mnemonic entropy on secondary sessions.
    pub fn lock_session(&mut self) {
        if let AppState::Unlocked { session_cache, .. } = &mut self.state {
            *session_cache = None;
        }
    }

    /// Resets the inactivity timer of the "remember password" session.
    ///
    /// Ideal to call on UI activity (clicks, mouse movement) so the session does not expire while the user is active.
    ///
    /// # Returns
    /// * `Ok(())` - If the session was active and was successfully extended.
    /// * `Err(...)` - If the session was already expired (will be locked), no session is active, or wallet is locked.
    pub fn refresh_session_activity(&mut self) -> Result<(), Error> {
        if let AppState::Unlocked { session_cache, .. } = &mut self.state {
            // Check if a session exists at all
            if let Some(cache) = session_cache {
                // BUGFIX: Validate if the session is physically expired
                if cache.is_expired() {
                    // Session expired: Clear cache and return error
                    *session_cache = None;
                    return Err(Error::SessionExpired("Session expired.".to_string()));
                } else {
                    // Session valid: Renew timer.
                    cache.last_activity = Instant::now();
                    return Ok(());
                }
            }
            return Err(Error::SessionNotActive(
                "No active session to refresh.".to_string(),
            ));
        }
        Err(Error::WalletLocked)
    }

    /// Forces binding of the wallet to the current device (handover).
    /// Called when login fails due to `DeviceMismatch`.
    pub fn handover_to_this_device(
        &mut self,
        folder_name: &str,
        password: &str,
        local_instance_id: String,
    ) -> Result<(), Error> {
        self.handover_to_this_device_inner(folder_name, password, local_instance_id, false, None)
            .map(|_| ())
    }

    /// Explicitly takes over a wallet profile onto this device — including from a persisted
    /// lockdown state (`SupersededByHandover`, `ConcurrentCloneDetected`, `ForkDetected`) —
    /// advancing to a genesis-rooted takeover epoch strictly above local, lock-target, and
    /// optional `min_remote_epoch` so remote Postbox/HMNN servers supersede any older device.
    ///
    /// Returns the newly committed seal epoch.
    pub fn takeover_to_this_device(
        &mut self,
        folder_name: &str,
        password: &str,
        local_instance_id: String,
        min_remote_epoch: Option<u32>,
    ) -> Result<u32, Error> {
        self.handover_to_this_device_inner(
            folder_name,
            password,
            local_instance_id,
            true,
            min_remote_epoch,
        )
    }

    fn handover_to_this_device_inner(
        &mut self,
        folder_name: &str,
        password: &str,
        local_instance_id: String,
        allow_from_lock: bool,
        min_remote_epoch: Option<u32>,
    ) -> Result<u32, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        self.check_instance_id_trap(&profile_path)?;

        let mut storage = FileStorage::new(profile_path);
        let mut handover_guard = crate::storage::WalletLockGuard::new(&storage)?;
        let auth = AuthMethod::Password(password);
        storage.recover_wallet_transaction(&auth)?;

        // 1. Load and verify wallet & existing seal fail-closed BEFORE any mutations.
        let (mut wallet, identity) = Wallet::load(&storage, &auth, local_instance_id.clone())?;

        let old_record = storage
            .load_seal(&auth)?
            .ok_or(Error::RequiresSealRecovery)?;
        self.assert_no_newer_same_identity_sibling(folder_name, &identity, &old_record.seal)?;
        if !allow_from_lock && old_record.is_locked() {
            if let Some(reason) = &old_record.lock_reason {
                return Err(reason.to_error());
            }
            return Err(Error::WalletLockedDueToFork);
        }
        let takeover_min_next_epoch = if allow_from_lock {
            let lock_target_epoch = match &old_record.lock_reason {
                Some(crate::models::seal::SealLockReason::SupersededByHandover {
                    target_epoch,
                    ..
                }) => *target_epoch,
                _ => 0,
            };
            let highest_base = old_record
                .seal
                .payload
                .epoch
                .max(lock_target_epoch)
                .max(min_remote_epoch.unwrap_or(0));
            let next_epoch = highest_base.checked_add(1).ok_or_else(|| {
                Error::Storage(crate::StorageError::IntegrityViolation(
                    "WalletSeal epoch overflow during device takeover".to_string(),
                ))
            })?;
            Some(next_epoch)
        } else {
            None
        };
        match old_record.seal.verify_integrity(
            &identity.user_id,
            &identity.user_id,
            &old_record.seal.payload.instance_id,
        )? {
            crate::models::seal::SealValidationResult::Valid => {}
            other => {
                return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                    details: format!("{:?}", other),
                }));
            }
        }
        crate::storage::seal_service::SealService::verify_raw_disk_state_matches_seal(
            &storage,
            &auth,
            &old_record.seal,
        )?;
        if !wallet.needs_lifecycle_persist {
            crate::storage::seal_service::SealService::verify_state_matches_seal(
                &storage, &auth, &wallet,
            )?;
        }
        super::orchestrator::verify_storage_integrity_for_storage(
            &storage,
            Some(&old_record.seal),
            &identity.user_id,
        )?;

        // #4: Move active/expired/endorsed vouchers into PendingReconciliation and clear
        // uncompleted L2 intents/checkouts on device handover, identically to restore/fork recovery.
        let _ = wallet.prepare_for_recovery_restore();

        // 2. Wrap wallet save, handover seal, and integrity update in a scoped
        // undo-journaled WalletTransaction.
        let initial_gen = storage.read_generation()?;
        let needs_wallet_save = true;
        let scope = if needs_wallet_save {
            let event_months: std::collections::BTreeSet<String> = wallet
                .pending_events
                .iter()
                .map(|ev| ev.timestamp.format("%Y_%m").to_string())
                .collect();
            crate::storage::wallet_transaction::TransactionScope::FullWallet {
                event_months,
                companion_writes: Vec::new(),
                companion_deletes: Vec::new(),
            }
        } else {
            crate::storage::wallet_transaction::TransactionScope::CompanionOnly {
                writes: Vec::new(),
                deletes: Vec::new(),
            }
        };
        let budget = crate::storage::wallet_transaction::BudgetMode::Recovery;
        let tx = storage.begin_wallet_transaction_scoped(&auth, &scope, budget)?;
        let pre_budget = tx.pre_budget_snapshot();
        let new_seal = match (|| -> Result<crate::models::seal::WalletSeal, Error> {
            if needs_wallet_save {
                storage.commit_wallet_atomic(&mut wallet, &identity, &auth)?;
            }

            // #7: Rotate `profile.enc` KDF salt (`password_kdf_salt`) on device handover so
            // HKDF-derived quick-PIN keys on any prior state/backup are cryptographically invalidated.
            storage.rekey_profile_password_container(password, password)?;

            let new_seal = crate::storage::seal_service::SealService::persist_recovered_epoch_seal(
                &mut storage,
                &identity,
                &auth,
                &wallet,
                crate::storage::seal_service::EpochRecoveryParams {
                    previous_seal: Some(&old_record.seal),
                    initial_tx_nonce: 0,
                    recent_seals: old_record.recent_seals.clone(),
                    pinned_backup_hashes: old_record.pinned_backup_hashes.clone(),
                    write_integrity: true,
                    min_next_epoch: takeover_min_next_epoch,
                    reset_chain_root: allow_from_lock,
                },
            )?;

            if storage.read_generation()? == initial_gen {
                let new_gen = storage.advance_generation(initial_gen)?;
                wallet.loaded_generation = new_gen;
            }
            storage.verify_scope_snapshot_budget(&scope, budget, pre_budget)?;
            Ok(new_seal)
        })() {
            Ok(seal) => seal,
            Err(err) => {
                let _ = tx.abort(&storage);
                return Err(err);
            }
        };
        if let Err(err) = Self::finish_lifecycle_tx(tx, &storage, &mut wallet) {
            if err.is_uncertain_outcome() {
                let _ = storage.wipe_secondary_auth_slot();
            }
            return Err(err);
        }
        if let Err(err) = storage.wipe_secondary_auth_slot() {
            log::warn!(
                "Failed to remove secondary auth slot after handover commit: {}",
                err
            );
        }
        if needs_wallet_save {
            wallet.needs_lifecycle_persist = false;
            if let Err(e) = storage.persist_non_sealed_tiers(&auth, &wallet) {
                log::warn!(
                    "Non-sealed tier persistence failed after handover commit: {}",
                    e
                );
            }
        }
        let committed_epoch = new_seal.payload.epoch;
        wallet.adopt_committed_seal(&new_seal);

        // 3. Perform login (release any prior unlocked session before re-locking, #17c.2).
        self.logout();
        storage.lock()?;
        handover_guard.keep_session_lock();
        storage.adopt_session_lock();
        drop(handover_guard);

        self.state = AppState::unlocked(storage, wallet, identity, None, AccessMode::Full);

        Ok(committed_epoch)
    }

    /// Checks whether the app developer stored `instance_id` insecurely as a file.
    /// Also check the parent directory to catch typical Tauri/Electron AppData folders.
    fn check_instance_id_trap(&self, profile_path: &Path) -> Result<(), Error> {
        let mut bad_paths = vec![
            self.base_storage_path.join("instance_id"),
            profile_path.join("instance_id"),
        ];

        // Also check the parent directory
        if let Some(parent) = self.base_storage_path.parent() {
            bad_paths.push(parent.join("instance_id"));
        }

        for path in bad_paths {
            if path.exists() {
                return Err(crate::Error::App(
                    crate::error::AppError::SecurityViolation {
                        reason: "CRITICAL SECURITY VIOLATION: instance_id stored in wallet dir"
                            .to_string(),
                    },
                ));
            }
        }
        Ok(())
    }

    /// Permanently deletes a user profile from the device.
    /// Requires password confirmation and holds `WalletLockGuard` across the entire operation.
    pub fn delete_profile(&mut self, folder_name: &str, password: &str) -> Result<(), Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        let was_active = self.is_active_profile(folder_name);

        // 1. Acquire exclusive wallet lock before password verification, index update, or deletion.
        let storage = FileStorage::new(profile_path.clone());
        let wallet_lock = WalletLockGuard::new(&storage)?;
        let auth = AuthMethod::Password(password);

        // 2. Verify password against encrypted profile container only (#5: allow deleting a
        // profile whose non-profile wallet files are corrupt while remaining fail-closed on auth).
        let _ = storage.load_profile_user_id(&auth)?;

        // 3. Remove profile from the index (profiles.json) atomically under the index lock.
        self.with_profiles_index_lock(|| {
            let mut profiles = self.list_profiles()?;
            let original_len = profiles.len();
            profiles.retain(|p| p.folder_name != folder_name);

            if profiles.len() == original_len {
                return Err(Error::ProfileNotFound(
                    "Profile not found in index.".to_string(),
                ));
            }

            let updated_index = serde_json::to_string_pretty(&profiles)?;
            FileStorage::new(self.base_storage_path.clone())
                .write_atomic(PROFILES_INDEX_FILE, updated_index.as_bytes())?;
            Ok(())
        })?;

        // 4. Physically delete directory while holding lock (Windows drops handle before dir removal).
        Self::remove_profile_directory(&profile_path, wallet_lock)?;

        if was_active {
            self.state = AppState::Locked;
        }

        Ok(())
    }

    fn remove_profile_directory(
        profile_path: &Path,
        wallet_lock: WalletLockGuard,
    ) -> Result<(), Error> {
        #[cfg(not(windows))]
        {
            fs::remove_dir_all(profile_path).map_err(Error::from)?;
            drop(wallet_lock);
        }
        #[cfg(windows)]
        {
            for entry in fs::read_dir(profile_path).map_err(Error::from)? {
                let entry = entry.map_err(Error::from)?;
                if entry.file_name() == ".wallet.transaction.lock" {
                    continue;
                }
                let path = entry.path();
                if path.is_dir() {
                    fs::remove_dir_all(&path).map_err(Error::from)?;
                } else {
                    fs::remove_file(&path).map_err(Error::from)?;
                }
            }
            drop(wallet_lock);
            fs::remove_dir_all(profile_path).map_err(Error::from)?;
        }
        Ok(())
    }

    /// Replaces `old_folder` in `profiles.json` with the currently active `Full` profile after
    /// acquiring `WalletLockGuard` on `old_folder` and cryptographically verifying ownership via its
    /// `WalletSeal` or `StorageIntegrityRecord` signature (`F24`). Adopts `old_folder`'s display
    /// name when not taken by another profile and deletes `old_folder` from disk.
    pub fn replace_profile_with_active(&self, old_folder: &str) -> Result<String, Error> {
        Self::validate_profile_folder_name(old_folder)?;
        let (storage, identity, base_access_mode) = match &self.state {
            AppState::Unlocked {
                storage,
                identity,
                base_access_mode,
                ..
            } => (storage, identity, *base_access_mode),
            AppState::Locked => return Err(Error::WalletLocked),
        };
        if base_access_mode != AccessMode::Full {
            return Err(Error::App(crate::error::AppError::InsufficientAccessMode {
                required: AccessMode::Full.as_str().to_string(),
                current: base_access_mode.as_str().to_string(),
            }));
        }
        let active_seal_opt = storage
            .load_seal(&AuthMethod::RecoveryIdentity(identity))
            .ok()
            .flatten();
        let new_folder = self.active_profile_folder_name()?;

        if old_folder == new_folder {
            let name = self
                .list_profiles()?
                .into_iter()
                .find(|p| p.folder_name == new_folder)
                .map(|p| p.profile_name)
                .unwrap_or(new_folder);
            return Ok(name);
        }

        let old_dir = self.base_storage_path.join(old_folder);
        if !old_dir.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        let old_storage = FileStorage::new(old_dir.clone());
        let old_wallet_lock = WalletLockGuard::new(&old_storage)?;
        let old_seal_opt = old_storage
            .load_seal(&AuthMethod::RecoveryIdentity(identity))
            .ok()
            .flatten();
        if old_seal_opt
            .as_ref()
            .is_some_and(|rec| rec.seal.payload.user_id != identity.user_id)
        {
            return Err(Error::ValidationFailed(format!(
                "Refusing to replace folder '{}': sealed user_id belongs to a different profile.",
                old_folder
            )));
        }
        if let Some(active_rec) = &active_seal_opt
            && let Some(reason) = &active_rec.lock_reason
        {
            return Err(reason.to_error());
        }
        if let Some(old_rec) = &old_seal_opt {
            if let Some(active_rec) = &active_seal_opt
                && old_rec.seal.payload.epoch > active_rec.seal.payload.epoch
            {
                return Err(Error::ValidationFailed(format!(
                    "Refusing to replace folder '{}': old profile holds newer seal epoch {} than active profile epoch {}.",
                    old_folder, old_rec.seal.payload.epoch, active_rec.seal.payload.epoch
                )));
            }
            if let Some(reason) = &old_rec.lock_reason {
                let allowed_superseded = matches!(
                    reason,
                    crate::models::seal::SealLockReason::SupersededByHandover { target_epoch, .. }
                        if active_seal_opt
                            .as_ref()
                            .is_some_and(|a| a.seal.payload.epoch >= *target_epoch)
                );
                if !allowed_superseded {
                    return Err(reason.to_error());
                }
            }
        }
        let seal_matches =
            old_seal_opt.is_some_and(|rec| rec.seal.payload.user_id == identity.user_id);
        let integrity_matches = old_storage
            .load_integrity()
            .ok()
            .flatten()
            .is_some_and(|ir| ir.verify_signature(&identity.user_id).unwrap_or(false));
        if !(seal_matches || integrity_matches) {
            return Err(Error::ValidationFailed(format!(
                "Refusing to replace folder '{}': cryptographic ownership could not be verified.",
                old_folder
            )));
        }

        let final_name = self.with_profiles_index_lock(|| {
            let mut profiles = self.list_profiles()?;
            let clean_old_name = profiles
                .iter()
                .find(|p| p.folder_name == old_folder)
                .map(|p| p.profile_name.clone());
            let old_len = profiles.len();
            profiles.retain(|p| p.folder_name != old_folder);
            if profiles.len() == old_len {
                return Err(Error::ProfileNotFound(
                    "Profile not found in index.".to_string(),
                ));
            }
            let mut final_name = profiles
                .iter()
                .find(|p| p.folder_name == new_folder)
                .map(|p| p.profile_name.clone())
                .unwrap_or_else(|| new_folder.clone());
            if let Some(old_name) = clean_old_name {
                let name_taken_by_other = profiles
                    .iter()
                    .any(|p| p.folder_name != new_folder && p.profile_name == old_name);
                if !name_taken_by_other
                    && let Some(new_entry) =
                        profiles.iter_mut().find(|p| p.folder_name == new_folder)
                {
                    new_entry.profile_name = old_name.clone();
                    final_name = old_name;
                }
            }
            let updated_index = serde_json::to_string_pretty(&profiles)?;
            FileStorage::new(self.base_storage_path.clone())
                .write_atomic(PROFILES_INDEX_FILE, updated_index.as_bytes())?;
            Ok(final_name)
        })?;

        Self::remove_profile_directory(&old_dir, old_wallet_lock)?;
        Ok(final_name)
    }

    /// Renames a local profile display name in `profiles.json` without changing its
    /// anonymous folder or touching encrypted wallet files.
    pub fn rename_profile(
        &self,
        folder_name: &str,
        new_profile_name: &str,
    ) -> Result<ProfileInfo, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let trimmed = new_profile_name.trim();
        if trimmed.is_empty() {
            return Err(Error::ValidationFailed(
                "Profile name must not be empty.".to_string(),
            ));
        }
        if trimmed.chars().count() > MAX_PROFILE_NAME_CHARS {
            return Err(Error::ValidationFailed(format!(
                "Profile name must not exceed {} characters.",
                MAX_PROFILE_NAME_CHARS
            )));
        }
        if trimmed.chars().any(char::is_control) {
            return Err(Error::ValidationFailed(
                "Profile name must not contain control characters.".to_string(),
            ));
        }

        self.with_profiles_index_lock(|| {
            let mut profiles = self.list_profiles()?;
            if profiles
                .iter()
                .any(|p| p.folder_name != folder_name && p.profile_name == trimmed)
            {
                return Err(Error::ProfileAlreadyExists(format!(
                    "A profile with the name '{}' already exists.",
                    trimmed
                )));
            }

            let entry = profiles
                .iter_mut()
                .find(|p| p.folder_name == folder_name)
                .ok_or_else(|| Error::ProfileNotFound("Profile not found in index.".to_string()))?;
            entry.profile_name = trimmed.to_string();
            let updated = entry.clone();

            let updated_index = serde_json::to_string_pretty(&profiles)?;
            FileStorage::new(self.base_storage_path.clone())
                .write_atomic(PROFILES_INDEX_FILE, updated_index.as_bytes())?;
            Ok(updated)
        })
    }

    /// Verifies profile password and returns the user ID (DID).
    /// Useful for security confirmations before critical actions (such as deletion).
    pub fn get_profile_id_with_password(
        &self,
        folder_name: &str,
        password: &str,
    ) -> Result<String, Error> {
        Self::validate_profile_folder_name(folder_name)?;
        let profile_path = self.base_storage_path.join(folder_name);
        if !profile_path.exists() {
            return Err(Error::ProfileNotFound(
                "Profile directory not found.".to_string(),
            ));
        }

        let storage = FileStorage::new(profile_path);
        let auth = AuthMethod::Password(password);

        // Decrypt only `profile.enc` to verify credentials and obtain the identity ID (#5).
        storage.load_profile_user_id(&auth).map_err(Into::into)
    }

    /// Loads the event history of the wallet (BFF query).
    ///
    /// **Note Architecture/API:** Since this query updates the session timer (sliding window),
    /// it requires a mutable reference (`&mut self`). If the `AppService`
    /// is behind an `RwLock`, a write lock must be requested for this query!
    pub fn get_event_history(
        &mut self,
        offset: usize,
        limit: usize,
        password: Option<&str>,
    ) -> Result<Vec<crate::models::wallet_event::WalletEvent>, Error> {
        let session_auth = if password.is_none() {
            Some(self.get_session_auth_method()?)
        } else {
            None
        };

        match &self.state {
            AppState::Unlocked {
                storage,
                wallet,
                session_cache,
                base_access_mode,
                ..
            } => {
                let auth = match session_auth {
                    Some(a) => a,
                    None => Self::resolve_auth_method_for_state(
                        password,
                        session_cache,
                        *base_access_mode,
                        storage,
                    )?,
                };
                wallet.get_event_history(storage, &auth, offset, limit)
            }
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    // --- Profile Management (from app_profile_handler) ---

    /// Updates the public profile of the wallet owner.
    ///
    /// The update is followed by an automatic save. To allow this, either an active
    /// session must be present, or a password must be provided.
    pub fn update_public_profile(
        &mut self,
        profile: PublicProfile,
        password: Option<&str>,
    ) -> Result<(), AppFacadeError> {
        self.update_public_profile_with_companions(profile, Vec::new(), password)
    }

    /// Atomically updates the wallet's `PublicProfile` together with companion encrypted blobs
    /// inside a single undo-journaled transaction and seal update.
    pub fn update_public_profile_with_companions(
        &mut self,
        mut profile: PublicProfile,
        companion_blobs: Vec<(String, Vec<u8>)>,
        password: Option<&str>,
    ) -> Result<(), AppFacadeError> {
        profile.gender = profile
            .gender
            .map(|g| g.trim().to_string())
            .filter(|g| !g.is_empty());
        profile.validate_geo().map_err(crate::Error::Validation)?;
        profile
            .validate_gender()
            .map_err(crate::Error::Validation)?;
        self.require_access_mode(AccessMode::Full, password)?;
        self.with_transactional_mut(password, |temp_wallet, _, _, _| {
            temp_wallet.profile.first_name = profile.first_name;
            temp_wallet.profile.last_name = profile.last_name;
            temp_wallet.profile.organization = profile.organization;
            temp_wallet.profile.community = profile.community;
            temp_wallet.profile.address = profile.address;
            temp_wallet.profile.gender = profile.gender;
            temp_wallet.profile.email = profile.email;
            temp_wallet.profile.phone = profile.phone;
            temp_wallet.profile.geo = profile.geo;
            temp_wallet.profile.url = profile.url;
            temp_wallet.profile.service_offer = profile.service_offer;
            temp_wallet.profile.needs = profile.needs;
            temp_wallet.profile.picture_url = profile.picture_url;

            if companion_blobs.is_empty() {
                TransactionOutcome::Commit(())
            } else {
                TransactionOutcome::CommitWithCompanionChanges {
                    value: (),
                    writes: companion_blobs,
                    deletes: Vec::new(),
                }
            }
        })
    }

    /// Atomically updates the wallet's `PublicProfile`, comfort-layer `coordinates`, and companion
    /// encrypted blobs inside a single undo-journaled transaction and seal update.
    pub fn update_profile_with_coordinates_and_companions(
        &mut self,
        mut profile: PublicProfile,
        coordinates: Option<String>,
        companion_blobs: Vec<(String, Vec<u8>)>,
        password: Option<&str>,
    ) -> Result<(), AppFacadeError> {
        profile.gender = profile
            .gender
            .map(|g| g.trim().to_string())
            .filter(|g| !g.is_empty());
        profile.validate_geo().map_err(crate::Error::Validation)?;
        profile
            .validate_gender()
            .map_err(crate::Error::Validation)?;
        self.require_access_mode(AccessMode::Full, password)?;
        self.with_transactional_mut(password, |temp_wallet, _, _, _| {
            temp_wallet.profile.first_name = profile.first_name;
            temp_wallet.profile.last_name = profile.last_name;
            temp_wallet.profile.organization = profile.organization;
            temp_wallet.profile.community = profile.community;
            temp_wallet.profile.address = profile.address;
            temp_wallet.profile.gender = profile.gender;
            temp_wallet.profile.email = profile.email;
            temp_wallet.profile.phone = profile.phone;
            temp_wallet.profile.coordinates = coordinates;
            temp_wallet.profile.geo = profile.geo;
            temp_wallet.profile.url = profile.url;
            temp_wallet.profile.service_offer = profile.service_offer;
            temp_wallet.profile.needs = profile.needs;
            temp_wallet.profile.picture_url = profile.picture_url;

            if companion_blobs.is_empty() {
                TransactionOutcome::Commit(())
            } else {
                TransactionOutcome::CommitWithCompanionChanges {
                    value: (),
                    writes: companion_blobs,
                    deletes: Vec::new(),
                }
            }
        })
    }

    /// Exports the retained mnemonic phrase after freshly validating the supplied password
    /// against the on-disk encrypted profile container.
    ///
    /// # Security Invariant
    /// Verifies `password` freshly against `profile.enc` on disk rather than trusting
    /// cached session state alone.
    ///
    /// # Returns
    /// - `Ok(Some((phrase, language, has_bip39_passphrase)))` if mnemonic entropy was retained.
    /// - `Ok(None)` if `retain_mnemonic` was set to false during profile creation.
    /// - `Err(Error::WalletLocked)` if wallet is not currently unlocked.
    /// - `Err(Error::Storage(StorageError::AuthenticationFailed))` if password verification fails.
    pub fn export_mnemonic(
        &self,
        password: &str,
    ) -> Result<Option<(String, MnemonicLanguage, bool)>, Error> {
        let storage = match &self.state {
            AppState::Unlocked { storage, .. } => storage,
            AppState::Locked => return Err(Error::WalletLocked),
        };

        // Freshly verify master password against profile.enc and decrypt isolated vault.
        // Secondary credentials (PINs) can never decrypt this vault.
        let vault = storage.load_mnemonic_vault_with_password(password)?;

        match (&vault.mnemonic_entropy, vault.mnemonic_language) {
            (Some(entropy), Some(lang)) => {
                let phrase =
                    crate::services::mnemonic::MnemonicProcessor::from_entropy(entropy, lang)?;
                Ok(Some((phrase, lang, vault.has_bip39_passphrase)))
            }
            _ => Ok(None),
        }
    }

    /// Returns whether the on-disk isolated mnemonic vault still retains recovery words.
    ///
    /// Reads the encrypted `mnemonic_retained` metadata flag cached on `UserIdentity` so both
    /// `DailyPay` and `Full` sessions can report status truthfully without decrypting the vault.
    pub fn has_retained_mnemonic(&self) -> Result<bool, Error> {
        match &self.state {
            AppState::Unlocked { identity, .. } => Ok(identity.mnemonic_retained),
            AppState::Locked => Err(Error::WalletLocked),
        }
    }

    /// Permanently removes any retained BIP-39 mnemonic entropy from the local device after
    /// freshly verifying `master_password` against `profile.enc` inside a crash-atomic
    /// `WalletTransaction`.
    ///
    /// Updates `storage_integrity.json` and `.wallet.generation`, overwrites the vault and its
    /// entropy-wrapped key with random noise, clears `ProfilePayload.mnemonic_retained`, and
    /// wipes any cached mnemonic fields from RAM so later saves can never resurrect them.
    /// Returns `Ok(true)` if words were purged, or `Ok(false)` if already removed (idempotent).
    pub fn purge_retained_mnemonic(&mut self, master_password: &str) -> Result<bool, Error> {
        self.require_access_mode(AccessMode::Full, Some(master_password))?;

        let old_state = std::mem::replace(&mut self.state, AppState::Locked);
        let AppState::Unlocked { .. } = old_state else {
            return Err(Error::WalletLocked);
        };
        let mut restore = super::orchestrator::StateRestoreGuard {
            slot: &mut self.state,
            saved: Some(old_state),
        };

        let auth = AuthMethod::Password(master_password);
        let (_lock_guard, existing_record, reloaded_wallet, tx, pre_budget, scope, initial_gen) = {
            let (storage, wallet, identity) = match restore.saved.as_ref() {
                Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    ..
                }) => (storage, wallet, identity),
                _ => unreachable!(),
            };

            let lock_guard = WalletLockGuard::new(storage)?;
            let recovered = storage.recover_wallet_transaction(&auth)?;
            storage.verify_password(master_password)?;

            let existing_record = storage
                .load_seal(&auth)?
                .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;
            if let Some(ref reason) = existing_record.lock_reason {
                return Err(reason.to_error());
            }

            match existing_record.seal.verify_integrity(
                &identity.user_id,
                &identity.user_id,
                &wallet.local_instance_id,
            )? {
                crate::models::seal::SealValidationResult::Valid => {}
                crate::models::seal::SealValidationResult::DeviceMismatch { expected, actual } => {
                    return Err(Error::App(crate::error::AppError::DeviceMismatch {
                        message: format!(
                            "Device Mismatch: wallet is bound to '{}', cannot purge recovery words from '{}'.",
                            expected, actual
                        ),
                    }));
                }
                other => {
                    return Err(Error::App(crate::error::AppError::SealIntegrityFailed {
                        details: format!("{:?}", other),
                    }));
                }
            }

            let initial_gen = storage.read_generation()?;
            let should_reload = recovered || initial_gen != wallet.loaded_generation;
            let reloaded_wallet = if should_reload {
                let local_instance_id = wallet.local_instance_id.clone();
                let (mut fresh_wallet, _) = Wallet::load(storage, &auth, local_instance_id)
                    .map_err(|e| {
                        Error::App(crate::error::AppError::ReloadFailed {
                            reason: e.to_string(),
                        })
                    })?;
                super::orchestrator::verify_loaded_or_raw_seal(storage, &auth, &fresh_wallet)?;
                super::orchestrator::StateMergeHook::apply(wallet, &mut fresh_wallet);
                Some(fresh_wallet)
            } else {
                super::orchestrator::verify_loaded_or_raw_seal(storage, &auth, wallet)?;
                None
            };

            super::orchestrator::verify_storage_integrity_for_storage(
                storage,
                Some(&existing_record.seal),
                &identity.user_id,
            )?;

            let scope = crate::storage::wallet_transaction::TransactionScope::CompanionOnly {
                writes: Vec::new(),
                deletes: Vec::new(),
            };
            let tx = storage.begin_wallet_transaction_scoped(
                &auth,
                &scope,
                crate::storage::wallet_transaction::BudgetMode::Recovery,
            )?;
            let pre_budget = tx.pre_budget_snapshot();

            (
                lock_guard,
                existing_record,
                reloaded_wallet,
                tx,
                pre_budget,
                scope,
                initial_gen,
            )
        };

        let Some(AppState::Unlocked {
            mut storage,
            mut wallet,
            mut identity,
            session_cache,
            base_access_mode,
        }) = restore.saved.take()
        else {
            unreachable!()
        };
        if let Some(fresh_wallet) = reloaded_wallet {
            wallet = fresh_wallet;
        }

        let budget = crate::storage::wallet_transaction::BudgetMode::Recovery;
        let persistence = (|| -> Result<(bool, u64), Error> {
            let purged = storage.purge_mnemonic_vault_with_password(master_password)?;
            if !purged {
                return Ok((false, initial_gen));
            }
            let item_hashes = storage.get_all_item_hashes()?;
            let integrity_record = StorageIntegrityRecord::create_record(
                &identity,
                &existing_record.seal,
                item_hashes,
            )?;
            storage.save_integrity(&integrity_record)?;
            let new_gen = storage.advance_generation(initial_gen)?;
            storage.verify_scope_snapshot_budget(&scope, budget, pre_budget)?;
            tx.commit(&storage)?;
            Ok((true, new_gen))
        })();

        match persistence {
            Ok((purged, new_gen)) => {
                if !purged {
                    let _ = tx.abort(&storage);
                } else {
                    wallet.loaded_generation = new_gen;
                }
                identity.mnemonic_retained = false;
                identity.clear_mnemonic_cache();
                restore.saved = Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                });
                Ok(purged)
            }
            Err(Error::Storage(crate::StorageError::UncertainCommit {
                reason,
                transaction_id,
                generation,
            })) => {
                let _ = tx.abort(&storage);
                wallet.loaded_generation = generation;
                restore.saved = Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                });
                Err(Error::UncertainOutcome {
                    reason,
                    transaction_id,
                    recovered_generation: generation,
                })
            }
            Err(err) => {
                let abort_res = tx.abort(&storage);
                restore.saved = Some(AppState::Unlocked {
                    storage,
                    wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                });
                abort_res?;
                Err(err)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_utils::{ACTORS, setup_service_with_profile};
    use std::fs::OpenOptions;
    use tempfile::tempdir;

    fn backdate_session(app: &mut AppService, by: Duration) {
        match &mut app.state {
            AppState::Unlocked {
                session_cache: Some(cache),
                ..
            } => {
                cache.last_activity = cache
                    .last_activity
                    .checked_sub(by)
                    .expect("monotonic clock uptime sufficient to backdate session");
            }
            _ => panic!("expected active unlocked session cache"),
        }
    }

    fn current_session_activity(app: &AppService) -> Instant {
        match &app.state {
            AppState::Unlocked {
                session_cache: Some(cache),
                ..
            } => cache.last_activity,
            _ => panic!("expected active unlocked session cache"),
        }
    }

    #[test]
    fn test_k2_and_h2_delete_profile_locks_and_resets_active_session() {
        let dir = tempdir().unwrap();
        let (mut app, profile) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "DelActive", "pw123");
        assert!(app.is_wallet_unlocked());
        assert!(app.is_active_profile(&profile.folder_name));

        // 1. K2: Contended transaction lock on target folder blocks delete_profile.
        let tx_lock_path = dir
            .path()
            .join(&profile.folder_name)
            .join(".wallet.transaction.lock");
        let held_file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&tx_lock_path)
            .unwrap();
        held_file.try_lock().unwrap();

        let lock_err = app
            .delete_profile(&profile.folder_name, "pw123")
            .unwrap_err();
        assert!(matches!(lock_err, Error::Storage(_)));
        assert!(dir.path().join(&profile.folder_name).exists());
        assert!(app.is_wallet_unlocked());
        drop(held_file);

        // 2. H2: Deleting the active profile removes dir/index and transitions Core to Locked.
        app.delete_profile(&profile.folder_name, "pw123").unwrap();
        assert!(!dir.path().join(&profile.folder_name).exists());
        assert!(app.list_profiles().unwrap().is_empty());
        assert!(!app.is_wallet_unlocked());
        assert!(!app.is_active_profile(&profile.folder_name));
    }

    #[test]
    fn test_refresh_session_activity_advances_sliding_window() {
        let dir = tempdir().unwrap();
        let (mut app, _) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "RefreshWin", "pw123");
        app.unlock_session("pw123", 3).unwrap();

        backdate_session(&mut app, Duration::from_secs(2));
        let backdated_1 = current_session_activity(&app);
        assert!(app.is_session_active());
        app.refresh_session_activity()
            .expect("refresh within 3s window must succeed");
        assert!(current_session_activity(&app) > backdated_1);
        assert!(app.is_session_active());

        // Another 2s elapsed (4s total > 3s) still succeeds because window slid forward
        backdate_session(&mut app, Duration::from_secs(2));
        assert!(app.is_session_active());
        assert!(matches!(
            app.load_blob(crate::StorageTier::Sealed, "missing_key", None),
            Err(Error::Storage(crate::storage::StorageError::NotFound))
        ));

        // Past 3s window: refresh fails with SessionExpired and clears cache
        backdate_session(&mut app, Duration::from_secs(4));
        assert!(!app.is_session_active());
        assert!(matches!(
            app.refresh_session_activity(),
            Err(Error::SessionExpired(ref msg)) if msg == "Session expired."
        ));
        assert!(matches!(
            app.load_blob(crate::StorageTier::Sealed, "missing_key", None),
            Err(Error::SessionNotActive(_))
        ));
    }

    #[test]
    fn test_session_action_advances_sliding_window() {
        let dir = tempdir().unwrap();
        let (mut app, _) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "ActionWin", "pw123");
        app.unlock_session("pw123", 3).unwrap();

        backdate_session(&mut app, Duration::from_secs(2));
        let backdated_1 = current_session_activity(&app);
        app.save_blob(crate::StorageTier::Sealed, "k", b"v", None)
            .expect("save within 3s window must succeed");
        assert!(current_session_activity(&app) > backdated_1);
        assert!(app.is_session_active());

        // Advancing another 2s (4s total) stays valid thanks to save sliding the window
        backdate_session(&mut app, Duration::from_secs(2));
        assert!(app.is_session_active());
        assert_eq!(
            app.load_blob(crate::StorageTier::Sealed, "k", None)
                .unwrap(),
            b"v"
        );
    }

    #[test]
    fn test_validate_mnemonic_german_no_double_crypto_prefix() {
        let valid = AppService::generate_mnemonic(12, MnemonicLanguage::German)
            .expect("German 12-word mnemonic generation must succeed");
        AppService::validate_mnemonic(&valid, MnemonicLanguage::German)
            .expect("Freshly generated German mnemonic must validate");

        let mut words: Vec<&str> = valid.split_whitespace().collect();
        words[0] = "ungueltig";
        let broken = words.join(" ");

        let err = AppService::validate_mnemonic(&broken, MnemonicLanguage::German)
            .expect_err("Invalid German word must fail validation");
        assert!(
            matches!(&err, Error::Crypto(msg) if msg == "Ungültiges Wort Nummer 1"),
            "Expected exact single-wrapped Error::Crypto, got: {err:?}"
        );
        assert_eq!(
            err.to_string(),
            "Cryptography error: Ungültiges Wort Nummer 1",
            "Formatted error must not duplicate 'Cryptography error:' prefix"
        );
    }

    #[test]
    fn test_login_with_secondary_accepts_valid_and_rejects_wrong_secret() {
        let dir = tempdir().unwrap();
        let (mut app, _) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "SecLogin", "pw123");
        let folder = app.list_profiles().unwrap()[0].folder_name.clone();
        let device_id = "test-id".to_string();

        app.enable_secondary_auth(
            "pw123",
            "sec-pin-ok",
            crate::storage::SecondaryScope::DailyPay,
        )
        .expect("enabling secondary auth must succeed");
        app.logout();

        let granted = app
            .login_with_secondary(&folder, "sec-pin-ok", true, device_id.clone())
            .expect("valid secondary credential must unlock DailyPay");
        assert_eq!(granted, AccessMode::DailyPay);
        assert_eq!(app.get_access_mode().unwrap(), AccessMode::DailyPay);

        app.logout();
        let err = app
            .login_with_secondary(&folder, "sec-pin-wrong", true, device_id)
            .expect_err("wrong secondary credential must fail closed");
        assert!(
            matches!(
                &err,
                Error::Storage(crate::StorageError::AuthenticationFailed)
            ),
            "Expected typed AuthenticationFailed storage error, got: {err:?}"
        );
        assert!(matches!(app.state, AppState::Locked));
    }

    #[test]
    fn test_rename_profile_validation_and_persistence() {
        let dir = tempdir().unwrap();
        let (app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", "pw123");
        let mut bob_app = AppService::new(dir.path()).unwrap();
        bob_app
            .create_profile(
                "Bob",
                &ACTORS.bob.mnemonic,
                None,
                "pw456",
                MnemonicLanguage::English,
                "test-id".to_string(),
                true,
                crate::ProfileCreationOrigin::Fresh,
            )
            .unwrap();
        drop(bob_app);

        let profiles_before = app.list_profiles().unwrap();
        let alice_folder = profiles_before
            .iter()
            .find(|p| p.profile_name == "Alice")
            .unwrap()
            .folder_name
            .clone();

        // Happy path + trimming
        let renamed = app
            .rename_profile(&alice_folder, "  Alice Renamed  ")
            .expect("valid rename must succeed");
        assert_eq!(renamed.profile_name, "Alice Renamed");
        assert_eq!(renamed.folder_name, alice_folder);

        // Persists across reload and leaves folder/wallet intact
        let mut reloaded = AppService::new(dir.path()).unwrap();
        let listed = reloaded.list_profiles().unwrap();
        assert!(
            listed
                .iter()
                .any(|p| p.folder_name == alice_folder && p.profile_name == "Alice Renamed")
        );
        reloaded
            .login(&alice_folder, "pw123", false, "test-id".to_string())
            .expect("wallet login still works after profile rename");
        reloaded.logout();

        // Exact max boundary (80 chars) must succeed
        let exact_max = "a".repeat(80);
        let renamed_max = app
            .rename_profile(&alice_folder, &exact_max)
            .expect("exact 80-char profile name must succeed");
        assert_eq!(renamed_max.profile_name, exact_max);

        // Reject empty / whitespace / overlong / control chars / duplicate / missing
        assert!(matches!(
            app.rename_profile(&alice_folder, "   "),
            Err(Error::ValidationFailed(_))
        ));
        let overlong = "a".repeat(81);
        assert!(matches!(
            app.rename_profile(&alice_folder, &overlong),
            Err(Error::ValidationFailed(_))
        ));
        assert!(matches!(
            app.rename_profile(&alice_folder, "Alice\nBad"),
            Err(Error::ValidationFailed(_))
        ));
        assert!(matches!(
            app.rename_profile(&alice_folder, "Bob"),
            Err(Error::ProfileAlreadyExists(_))
        ));
        assert!(matches!(
            app.rename_profile("nonexistent_folder", "NewName"),
            Err(Error::ProfileNotFound(_))
        ));

        #[cfg(unix)]
        {
            let lock_path = dir.path().join(PROFILES_INDEX_LOCK_FILE);
            fs::remove_file(&lock_path).expect("remove profiles lock before symlink test");
            std::os::unix::fs::symlink(dir.path().join("profiles.json"), &lock_path).unwrap();
            assert!(matches!(
                app.rename_profile(&alice_folder, "AfterSymlink"),
                Err(Error::Storage(
                    crate::storage::StorageError::IntegrityViolation(_)
                ))
            ));
        }
    }

    #[test]
    fn test_profiles_index_lock_concurrent_updates() {
        let dir = tempdir().unwrap();
        let (app_a, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Alpha", "pw123");
        let mut app_b = AppService::new(dir.path()).unwrap();
        app_b
            .create_profile(
                "Beta",
                &ACTORS.bob.mnemonic,
                None,
                "pw456",
                MnemonicLanguage::English,
                "test-id".to_string(),
                true,
                crate::ProfileCreationOrigin::Fresh,
            )
            .unwrap();

        let profiles = app_a.list_profiles().unwrap();
        let folder_a = profiles
            .iter()
            .find(|p| p.profile_name == "Alpha")
            .unwrap()
            .folder_name
            .clone();
        let folder_b = profiles
            .iter()
            .find(|p| p.profile_name == "Beta")
            .unwrap()
            .folder_name
            .clone();
        drop(app_a);
        drop(app_b);

        let path_a = dir.path().to_path_buf();
        let path_b = dir.path().to_path_buf();
        let fa = folder_a.clone();
        let fb = folder_b.clone();

        let t1 = std::thread::spawn(move || {
            let svc = AppService::new(&path_a).unwrap();
            for i in 0..10 {
                svc.rename_profile(&fa, &format!("Alpha-{i}")).unwrap();
            }
        });
        let t2 = std::thread::spawn(move || {
            let svc = AppService::new(&path_b).unwrap();
            for i in 0..10 {
                svc.rename_profile(&fb, &format!("Beta-{i}")).unwrap();
            }
        });

        t1.join().unwrap();
        t2.join().unwrap();

        let checker = AppService::new(dir.path()).unwrap();
        let final_profiles = checker.list_profiles().unwrap();
        assert_eq!(final_profiles.len(), 2);
        assert!(
            final_profiles
                .iter()
                .any(|p| p.folder_name == folder_a && p.profile_name == "Alpha-9")
        );
        assert!(
            final_profiles
                .iter()
                .any(|p| p.folder_name == folder_b && p.profile_name == "Beta-9")
        );
    }

    #[test]
    fn test_derive_folder_name_canonicalizes_mnemonic_whitespace() {
        let dir = tempdir().unwrap();
        let mut app = AppService::new(dir.path()).unwrap();
        let canonical = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        let spaced = "  abandon   abandon\tabandon\nabandon abandon abandon abandon abandon abandon abandon abandon about  ";

        app.create_profile(
            "NormOne",
            canonical,
            None,
            "pw123",
            MnemonicLanguage::English,
            "dev-1".to_string(),
            false,
            crate::ProfileCreationOrigin::Fresh,
        )
        .unwrap();
        app.logout();

        let err = app
            .create_profile(
                "NormTwo",
                spaced,
                None,
                "pw123",
                MnemonicLanguage::English,
                "dev-1".to_string(),
                false,
                crate::ProfileCreationOrigin::Fresh,
            )
            .unwrap_err();
        assert!(
            matches!(err, Error::ProfileAlreadyExists(ref m) if m.contains("folder collision")),
            "whitespace-equivalent mnemonic must map to same folder and fail with folder collision, got: {err:?}"
        );
    }

    #[test]
    fn test_create_profile_recovers_from_abandoned_creating_sentinel() {
        let dir = tempdir().unwrap();
        let mut app = AppService::new(dir.path()).unwrap();
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        let folder = AppService::derive_folder_name(mnemonic, None);
        let orphan_dir = dir.path().join(&folder);
        fs::create_dir_all(&orphan_dir).unwrap();
        fs::write(orphan_dir.join("profile.enc"), b"partial").unwrap();
        fs::write(orphan_dir.join(".creating"), b"").unwrap();

        app.create_profile(
            "RecoveredCreate",
            mnemonic,
            None,
            "pw123",
            MnemonicLanguage::English,
            "dev-1".to_string(),
            false,
            crate::ProfileCreationOrigin::Fresh,
        )
        .expect("create_profile must clean up abandoned .creating staging remnant");
        assert!(
            !orphan_dir.join(".creating").exists(),
            ".creating sentinel must be removed once profile is committed"
        );
        assert_eq!(app.list_profiles().unwrap().len(), 1);
    }

    #[cfg(feature = "test-utils")]
    #[test]
    fn test_change_password_uncertain_commit_clears_session_and_wipes_secondary() {
        let dir = tempdir().unwrap();
        let old_pw = "Uncertain-Pw-1!";
        let new_pw = "Uncertain-Pw-2!";
        let pin = "uncertain-pin-01";
        let (mut app, profile) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "UncertainPw", old_pw);
        let exported_before = app
            .export_mnemonic(old_pw)
            .expect("export_mnemonic before must succeed")
            .expect("retained mnemonic tuple must be present");

        app.enable_secondary_auth(old_pw, pin, crate::SecondaryScope::DailyPay)
            .unwrap();
        app.unlock_session(old_pw, 300).unwrap();
        assert!(app.is_session_active());

        let res = {
            let dir_str = dir.path().to_string_lossy().to_string();
            let guard = crate::storage::wallet_transaction::inject_commit_dir_fsync_fault(&dir_str);
            let outcome = app.change_password(old_pw, new_pw);
            drop(guard);
            outcome
        };

        match res {
            Err(Error::UncertainOutcome {
                reason,
                recovered_generation,
                ..
            }) => {
                assert!(reason.contains("directory fsync"));
                assert!(recovered_generation > 0);
            }
            other => panic!("Expected Error::UncertainOutcome, got {other:?}"),
        }
        assert!(
            !app.is_session_active(),
            "UncertainOutcome must clear cached session"
        );
        assert_eq!(app.get_base_access_mode().unwrap(), AccessMode::Full);
        assert!(
            !app.has_secondary_auth(&profile.folder_name).unwrap(),
            "UncertainOutcome must wipe secondary auth slot after commit rename succeeded"
        );
        assert_eq!(app.export_mnemonic(new_pw).unwrap(), Some(exported_before));
        assert_eq!(
            app.check_integrity(Some(new_pw)).unwrap(),
            crate::models::storage_integrity::IntegrityReport::Valid
        );
    }

    #[test]
    fn m1_persist_lifecycle_wallet_and_seal_keeps_non_sealed_witness_untouched_on_precommit_fault()
    {
        let dir = tempdir().unwrap();
        let pw = "pw-m1";
        let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.alice, "M1Test", pw);
        let wp = crate::services::conflict_manager::create_proof_of_double_spend(
            ACTORS.bob.user_id.clone(),
            bs58::encode([0x21; 32]).into_string(),
            bs58::encode([0x22; 32]).into_string(),
            vec![],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.alice.identity,
            false,
        )
        .unwrap();
        let wp_id = wp.proof_id.clone();

        // Seed witness proof durably to disk via standard transaction.
        app.with_transactional_mut(Some(pw), |wallet, _, _, _| {
            assert!(wallet.witness_proof_store.insert_live_witness(wp.clone()));
            TransactionOutcome::Commit(())
        })
        .unwrap();

        // Mutate in-memory witness store (simulating cleanup drop) and move seal.enc aside so
        // SealService fails before tx.commit().
        let folder = app.active_profile_folder_name().unwrap();
        let seal_path = dir.path().join(&folder).join("seal.enc");
        let seal_bak = dir.path().join(&folder).join("seal.enc.bak");
        fs::rename(&seal_path, &seal_bak).unwrap();
        let auth = crate::storage::AuthMethod::Password(pw);
        let err = match &mut app.state {
            AppState::Unlocked {
                storage,
                wallet,
                identity,
                ..
            } => {
                wallet.witness_proof_store.entries.clear();
                AppService::persist_lifecycle_wallet_and_seal(storage, wallet, identity, &auth)
                    .unwrap_err()
            }
            AppState::Locked => panic!("wallet must be unlocked"),
        };
        assert!(matches!(
            err,
            Error::App(crate::error::AppError::MissingLocalSeal)
        ));
        fs::rename(&seal_bak, &seal_path).unwrap();

        // Disk witness_proofs.enc must remain completely untouched because commit never succeeded!
        let disk_witness_count = match &app.state {
            AppState::Unlocked { storage, .. } => storage
                .load_witness_proofs(&auth)
                .unwrap()
                .entries
                .into_iter()
                .filter(|e| e.proof_id == wp_id)
                .count(),
            AppState::Locked => unreachable!(),
        };
        assert_eq!(
            disk_witness_count, 1,
            "M1: non-sealed witness_proofs on disk must NOT be modified when lifecycle tx aborts before commit"
        );
    }

    #[test]
    fn replace_profile_with_active_replaces_same_identity_and_adopts_display_name() {
        let dir = tempdir().unwrap();
        let old_pw = "pw-replace-old";
        let new_pw = "pw-replace-new";
        let (mut old_app, _) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice Original", old_pw);
        let old_folder = old_app.active_profile_folder_name().unwrap();
        let backup = old_app
            .create_differential_backup(
                None,
                crate::models::backup::BackupProtection::MnemonicOnly,
                Some(old_pw),
            )
            .unwrap();
        drop(old_app);

        // Restore into a second folder for the same identity with a different local password.
        let mut new_app = AppService::new(dir.path()).unwrap();
        let outcome = new_app
            .restore_backup(
                &backup.encrypted_manifest_bytes,
                &backup.put_blobs,
                crate::models::backup::BackupRestoreCredentials::Mnemonic {
                    phrase: &ACTORS.alice.mnemonic,
                    passphrase: None,
                    language: crate::MnemonicLanguage::English,
                },
                new_pw,
                "device-replace-test".to_string(),
            )
            .unwrap();
        let new_folder = outcome.folder_name;
        assert_ne!(old_folder, new_folder);
        assert!(dir.path().join(&old_folder).exists());

        let adopted_name = new_app.replace_profile_with_active(&old_folder).unwrap();
        assert_eq!(adopted_name, "Alice Original");
        assert!(
            !dir.path().join(&old_folder).exists(),
            "old folder must be deleted from disk"
        );
        assert!(
            dir.path().join(&new_folder).exists(),
            "new folder must remain intact"
        );
        let profiles = new_app.list_profiles().unwrap();
        assert_eq!(profiles.len(), 1);
        assert_eq!(profiles[0].folder_name, new_folder);
        assert_eq!(profiles[0].profile_name, "Alice Original");
    }

    #[test]
    fn replace_profile_with_active_rejects_foreign_profile_even_without_metadata() {
        let dir = tempdir().unwrap();
        let alice_pw = "pw-alice";
        let bob_pw = "pw-bob";
        let (alice_app, _) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice Primary", alice_pw);

        let (bob_app, _) =
            setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob Foreign", bob_pw);
        let bob_folder = bob_app.active_profile_folder_name().unwrap();
        drop(bob_app);

        // Remove plaintext metadata so only cryptographic seal / integrity protects Bob's folder.
        let meta_path = dir.path().join(&bob_folder).join("profile_metadata.json");
        if meta_path.exists() {
            fs::remove_file(&meta_path).unwrap();
        }

        let err = alice_app
            .replace_profile_with_active(&bob_folder)
            .expect_err("foreign profile folder must be rejected");
        assert!(
            matches!(err, Error::ValidationFailed(_)),
            "expected ValidationFailed, got {err:?}"
        );
        assert!(
            dir.path().join(&bob_folder).exists(),
            "foreign folder must not be deleted"
        );
        let profiles = alice_app.list_profiles().unwrap();
        assert!(
            profiles.iter().any(|p| p.folder_name == bob_folder),
            "foreign profile must remain in profiles.json"
        );
    }

    #[test]
    fn f19_conservative_cleanup_now_utc_clamps_to_seal_and_blocks_drift() {
        let dir = tempdir().unwrap();
        let pw = "pw-f19";
        let t0 = crate::services::utils::now_utc();
        let (mut app, folder) = setup_service_with_profile(dir.path(), &ACTORS.alice, "F19", pw);
        let seal_ts = app.with_wallet(|w| w.last_seal_timestamp).unwrap().unwrap();
        let cleanup_dt = app
            .conservative_cleanup_now_utc()
            .expect("unlocked clean wallet must yield conservative cleanup utc");
        assert!(cleanup_dt >= seal_ts.min(t0));

        app.with_transactional_mut(Some(pw), |w, _, _, _| {
            w.clock_drift_detected = true;
            crate::app_service::TransactionOutcome::Commit(())
        })
        .unwrap();
        assert!(
            app.conservative_cleanup_now_utc().is_none(),
            "F19: clock drift must suppress conservative_cleanup_now_utc"
        );
        let _ = folder;
    }

    #[test]
    fn purge_retained_mnemonic_enforces_auth_is_idempotent_and_survives_save_and_reload() {
        let dir = tempdir().unwrap();
        let pw = "Strong-Purge-Pw-1";
        let pin_secret = "secondary-secret-hex-0123456789abcdef";
        let (mut app, folder) = setup_service_with_profile(dir.path(), &ACTORS.alice, "Purge", pw);

        // Positive baseline: mnemonic is retained and exportable.
        assert!(app.has_retained_mnemonic().unwrap());
        let exported_before = app
            .export_mnemonic(pw)
            .unwrap()
            .expect("retained mnemonic must export before purge");
        assert_eq!(exported_before.0, ACTORS.alice.mnemonic);

        // Wrong master password in Full session must fail with AuthenticationFailed and keep vault.
        let wrong_err = app
            .purge_retained_mnemonic("wrong-password")
            .expect_err("wrong password must be rejected");
        assert!(
            matches!(
                wrong_err,
                Error::Storage(crate::storage::StorageError::AuthenticationFailed)
            ),
            "expected AuthenticationFailed, got {wrong_err:?}"
        );
        assert!(app.has_retained_mnemonic().unwrap());
        assert!(app.export_mnemonic(pw).unwrap().is_some());

        // DailyPay session with secondary secret must fail with InsufficientAccessMode and keep vault.
        app.enable_secondary_auth(pw, pin_secret, crate::SecondaryScope::DailyPay)
            .unwrap();
        let instance_id = app.with_wallet(|w| w.local_instance_id.clone()).unwrap();
        app.logout();
        app.login_with_secondary(&folder.folder_name, pin_secret, false, instance_id.clone())
            .unwrap();
        assert!(
            app.has_retained_mnemonic().unwrap(),
            "DailyPay session must still read encrypted mnemonic_retained == true"
        );
        let sec_err = app
            .purge_retained_mnemonic(pin_secret)
            .expect_err("secondary secret must not purge mnemonic vault");
        assert!(
            matches!(
                sec_err,
                Error::App(crate::error::AppError::InsufficientAccessMode { .. })
            ),
            "expected InsufficientAccessMode, got {sec_err:?}"
        );

        // Re-login with Full access and purge cleanly.
        app.logout();
        app.login(&folder.folder_name, pw, false, instance_id.clone())
            .unwrap();
        assert!(app.purge_retained_mnemonic(pw).unwrap());
        assert!(!app.has_retained_mnemonic().unwrap());
        assert_eq!(app.export_mnemonic(pw).unwrap(), None);

        // Idempotent second call returns Ok(false).
        assert!(!app.purge_retained_mnemonic(pw).unwrap());
        assert!(!app.has_retained_mnemonic().unwrap());

        // Subsequent save_wallet and password rotation must never resurrect mnemonic from RAM.
        app.with_transactional_mut(Some(pw), |_w, _, _, _| {
            crate::app_service::TransactionOutcome::Commit(())
        })
        .unwrap();
        let new_pw = "Strong-Purge-Pw-2";
        app.change_password(pw, new_pw).unwrap();

        app.logout();
        app.login(&folder.folder_name, new_pw, false, instance_id.clone())
            .unwrap();
        assert!(!app.has_retained_mnemonic().unwrap());
        assert_eq!(app.export_mnemonic(new_pw).unwrap(), None);

        // Re-enable secondary auth and confirm DailyPay reload also reports false accurately.
        app.enable_secondary_auth(new_pw, pin_secret, crate::SecondaryScope::DailyPay)
            .unwrap();
        app.logout();
        app.login_with_secondary(&folder.folder_name, pin_secret, false, instance_id)
            .unwrap();
        assert!(!app.has_retained_mnemonic().unwrap());

        // Storage integrity manifest must stay completely valid after transactional purge.
        let report = app.check_integrity(Some(new_pw)).unwrap();
        assert!(
            matches!(
                report,
                crate::models::storage_integrity::IntegrityReport::Valid
            ),
            "expected IntegrityReport::Valid after purge, got {report:?}"
        );
    }

    #[test]
    fn recover_after_purge_keeps_mnemonic_retained_consistent_with_vault() {
        let dir = tempdir().unwrap();
        let pw = "Strong-Recover-Pw-1";
        let (mut app, folder) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "RecoverPurge", pw);
        let instance_id = app.with_wallet(|w| w.local_instance_id.clone()).unwrap();

        assert!(app.purge_retained_mnemonic(pw).unwrap());
        assert!(!app.has_retained_mnemonic().unwrap());
        assert_eq!(app.export_mnemonic(pw).unwrap(), None);

        // 1. Recovering a purged wallet via AuthMethod::Mnemonic keeps the vault purged (no silent
        // re-persistence of 12 words onto disk) and keeps mnemonic_retained == false in lockstep.
        let recovered_pw = "Strong-Recover-Pw-2";
        app.logout();
        app.recover_wallet_and_set_new_password(
            &folder.folder_name,
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            recovered_pw,
            crate::services::mnemonic::MnemonicLanguage::English,
            instance_id.clone(),
            None,
        )
        .unwrap();
        assert!(
            !app.has_retained_mnemonic().unwrap(),
            "recovering a purged wallet via mnemonic must not silently re-enable local word storage"
        );
        assert_eq!(app.export_mnemonic(recovered_pw).unwrap(), None);

        // 2. When reset_profile_password_container receives Some(entropy) (re-populating the vault),
        // sync_profile_payload_mnemonic_retained flips the encrypted flag back to true.
        let mut storage = crate::storage::FileStorage::new(dir.path().join(&folder.folder_name));
        let mut id = ACTORS.alice.identity.clone();
        id.mnemonic_retained = false;
        let recovered_pw2 = "Strong-Recover-Pw-3";
        storage
            .reset_profile_password_container(&id, recovered_pw2)
            .unwrap();
        app.logout();
        app.login(&folder.folder_name, recovered_pw2, false, instance_id)
            .unwrap();
        assert!(
            app.has_retained_mnemonic().unwrap(),
            "re-populating the mnemonic vault must flip mnemonic_retained back to true"
        );
        assert!(app.export_mnemonic(recovered_pw2).unwrap().is_some());
    }

    #[test]
    fn takeover_to_this_device_unlocks_all_lock_reasons_and_supersedes_unchained_remote() {
        use crate::models::seal::{RemoteSealClassification, SealLockReason, WalletSeal};
        use crate::wallet::instance::VoucherStatus;

        let dir = tempdir().unwrap();
        let pw = "Strong-Takeover-Pw-1";

        let cases = vec![
            (
                "superseded",
                SealLockReason::SupersededByHandover {
                    target_epoch: 5,
                    is_seed_recovery: true,
                    detected_at: "2026-12-28T00:00:00Z".to_string(),
                },
                Some(3u32),
                6u32,
            ),
            (
                "superseded_remote_higher",
                SealLockReason::SupersededByHandover {
                    target_epoch: 2,
                    is_seed_recovery: false,
                    detected_at: "2026-12-28T00:00:00Z".to_string(),
                },
                Some(7u32),
                8u32,
            ),
            (
                "clone",
                SealLockReason::ConcurrentCloneDetected {
                    detected_at: "2026-12-28T00:00:00Z".to_string(),
                },
                Some(4u32),
                5u32,
            ),
            ("fork", SealLockReason::ForkDetected, None, 1u32),
        ];

        for (label, reason, min_remote, expected_epoch) in cases {
            let sub = dir.path().join(label);
            let (mut app, folder) =
                setup_service_with_profile(&sub, &ACTORS.alice, "TakeoverAlice", pw);
            let uid = app.with_wallet(|w| w.get_user_id().to_string()).unwrap();
            let std_toml = crate::models::voucher_standard_definition::BUILTIN_MINUTO_V1_TOML;
            app.create_new_voucher(
                std_toml,
                crate::NewVoucherData {
                    creator_profile: crate::models::profile::PublicProfile {
                        id: Some(uid),
                        ..Default::default()
                    },
                    nominal_value: crate::models::voucher::ValueDefinition {
                        amount: "10.00".into(),
                        ..Default::default()
                    },
                    layer2_anchor: Some([0x22u8; 32]),
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();
            app.enable_secondary_auth(pw, "123456", crate::SecondaryScope::DailyPay)
                .unwrap();
            let old_profile_bytes =
                fs::read(sub.join(&folder.folder_name).join("profile.enc")).unwrap();

            // Create an unchained remote seal in epoch 0 with a higher tx_nonce (simulating unbacked-up txs).
            let orig_seal = app.get_current_seal().unwrap().unwrap();
            let forked_remote = orig_seal
                .update(
                    &ACTORS.alice.identity,
                    &crate::services::crypto::get_hash("remote-step-1"),
                    "old-phone",
                )
                .unwrap()
                .update(
                    &ACTORS.alice.identity,
                    &crate::services::crypto::get_hash("remote-step-2"),
                    "old-phone",
                )
                .unwrap();

            app.persist_seal_lock_reason(reason.clone(), Some(pw))
                .unwrap();
            app.logout();

            // Plain handover_to_this_device (without takeover) must stay locked.
            let plain_err = app
                .handover_to_this_device(&folder.folder_name, pw, format!("new-{label}"))
                .unwrap_err();
            assert_eq!(
                std::mem::discriminant(&plain_err),
                std::mem::discriminant(&reason.to_error()),
                "{label}: plain handover_to_this_device must still reject locked profile, got {plain_err:?}"
            );

            // Wrong password must fail closed.
            let pw_err = app
                .takeover_to_this_device(
                    &folder.folder_name,
                    "wrong-password",
                    format!("new-{label}"),
                    min_remote,
                )
                .unwrap_err();
            assert!(
                matches!(
                    pw_err,
                    Error::Storage(crate::StorageError::AuthenticationFailed)
                ),
                "{label}: wrong password must fail with AuthenticationFailed, got {pw_err:?}"
            );

            // Explicit takeover must unlock at expected_epoch, clear lock, wipe PIN, rotate KDF salt,
            // move anchored vouchers to PendingReconciliation, and supersede the unchained remote seal.
            let new_epoch = app
                .takeover_to_this_device(
                    &folder.folder_name,
                    pw,
                    format!("new-{label}"),
                    min_remote,
                )
                .unwrap();
            assert_eq!(
                new_epoch, expected_epoch,
                "{label}: unexpected takeover epoch"
            );
            assert!(
                app.is_wallet_unlocked(),
                "{label}: wallet must be unlocked after takeover"
            );
            assert!(
                app.get_seal_lock_reason(Some(pw)).unwrap().is_none(),
                "{label}: lock_reason must be cleared"
            );
            assert!(
                app.is_current_epoch_seed_recovery(Some(pw)).unwrap(),
                "{label}: takeover epoch must be genesis-rooted so older forked epochs classify LocalIsNewer"
            );
            assert!(
                !app.has_secondary_auth(&folder.folder_name).unwrap(),
                "{label}: Quick-PIN slot must be wiped on takeover"
            );
            let new_profile_bytes =
                fs::read(sub.join(&folder.folder_name).join("profile.enc")).unwrap();
            assert_ne!(
                old_profile_bytes, new_profile_bytes,
                "{label}: profile.enc KDF salt must rotate on takeover"
            );
            let all_pending = app
                .with_wallet(|w| {
                    !w.voucher_store.vouchers.is_empty()
                        && w.voucher_store.vouchers.values().all(|v| {
                            matches!(
                                v.status,
                                VoucherStatus::PendingReconciliation {
                                    has_l2_anchor: true,
                                    ..
                                }
                            )
                        })
                })
                .unwrap();
            assert!(
                all_pending,
                "{label}: anchored vouchers must enter PendingReconciliation"
            );

            let cls = app
                .classify_remote_seal_chain(
                    &forked_remote,
                    std::slice::from_ref(&forked_remote),
                    Some(pw),
                )
                .unwrap();
            assert_eq!(
                cls,
                RemoteSealClassification::LocalIsNewer,
                "{label}: takeover epoch must supersede older unchained remote seal without ForkDetected"
            );

            // Compile-time check that WalletSeal stays intact for test expectations.
            let _ = std::mem::size_of::<WalletSeal>();
        }
    }

    #[test]
    fn takeover_to_this_device_rejects_epoch_overflow() {
        let dir = tempdir().unwrap();
        let pw = "Strong-Overflow-Pw-1";
        let (mut app, folder) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "OverflowAlice", pw);
        app.logout();

        let err = app
            .takeover_to_this_device(
                &folder.folder_name,
                pw,
                "new-dev".to_string(),
                Some(u32::MAX),
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::Storage(crate::StorageError::IntegrityViolation(_))
            ),
            "u32::MAX takeover epoch must fail with IntegrityViolation, got {err:?}"
        );
    }

    #[test]
    fn takeover_to_this_device_still_blocks_when_newer_same_identity_sibling_exists() {
        let dir = tempdir().unwrap();
        let pw = "Strong-Sib-Pw-1";
        let (mut app, old_folder) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "SibOld", pw);
        let backup = app
            .create_differential_backup(
                None,
                crate::models::backup::BackupProtection::MnemonicOnly,
                Some(pw),
            )
            .unwrap();
        app.restore_backup(
            &backup.encrypted_manifest_bytes,
            &backup.put_blobs,
            crate::models::backup::BackupRestoreCredentials::Mnemonic {
                phrase: &ACTORS.alice.mnemonic,
                passphrase: ACTORS.alice.passphrase,
                language: crate::MnemonicLanguage::English,
            },
            pw,
            "new-sibling-dev".to_string(),
        )
        .unwrap();
        app.logout();

        let err = app
            .takeover_to_this_device(&old_folder.folder_name, pw, "old-dev".to_string(), None)
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::WalletSupersededByHandover {
                    target_epoch: 1,
                    ..
                }
            ),
            "newer same-identity local sibling must still block takeover, got {err:?}"
        );
    }

    #[test]
    fn seed_recovery_takeover_origin_initializes_at_requested_epoch() {
        let dir = tempdir().unwrap();
        let pw = "Strong-SeedTO-Pw-1";
        let mut app = AppService::new(dir.path()).unwrap();
        app.create_profile(
            "SeedTakeoverAlice",
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            pw,
            crate::MnemonicLanguage::English,
            "dev-seed-to".to_string(),
            true,
            crate::ProfileCreationOrigin::SeedRecoveryTakeover { min_epoch: 4 },
        )
        .unwrap();
        let seal = app.get_current_seal().unwrap().unwrap();
        assert_eq!(seal.payload.epoch, 4);
        assert_eq!(seal.payload.tx_nonce, 0);
        assert!(app.is_current_epoch_seed_recovery(Some(pw)).unwrap());
    }

    #[test]
    fn takeover_to_this_device_same_instance_id_supersedes_unchained_remote_seal() {
        use crate::models::seal::{RemoteSealClassification, SealLockReason};

        let dir = tempdir().unwrap();
        let pw = "Strong-SameDev-Pw-1";
        let (mut app, folder) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "SameDevAlice", pw);
        let orig_seal = app.get_current_seal().unwrap().unwrap();
        let same_instance_id = orig_seal.payload.instance_id.clone();
        let forked_remote = orig_seal
            .update(
                &ACTORS.alice.identity,
                &crate::services::crypto::get_hash("same-dev-remote-1"),
                &same_instance_id,
            )
            .unwrap();

        app.persist_seal_lock_reason(SealLockReason::ForkDetected, Some(pw))
            .unwrap();
        app.logout();

        let new_epoch = app
            .takeover_to_this_device(&folder.folder_name, pw, same_instance_id, None)
            .unwrap();
        assert_eq!(new_epoch, 1);

        let cls = app
            .classify_remote_seal_chain(
                &forked_remote,
                std::slice::from_ref(&forked_remote),
                Some(pw),
            )
            .unwrap();
        assert_eq!(cls, RemoteSealClassification::LocalIsNewer);
    }
}
