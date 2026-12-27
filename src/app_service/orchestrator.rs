//! # src/app_service/orchestrator.rs
//!
//! Transactional orchestration for `AppService` state mutations.
//!
//! Extracts the 7-stage transaction lifecycle that was previously inlined
//! in `AppService::with_transactional_mut`. The orchestrator is stateless
//! and delegates seal-related operations to `crate::storage::seal_service::SealService`.

use super::{AppService, AppState, TransactionOutcome};
use crate::storage::WalletLockGuard;
use crate::storage::seal_service::SealService;
use crate::wallet::Wallet;

/// Policy controlling when a Reload-Before-Write is performed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ReloadPolicy {
    /// Only reload if the on-disk generation differs from `Wallet.loaded_generation`.
    #[default]
    IfGenerationMismatch,
    /// Unconditionally reload for voucher L2 reconciliation (allows `ForkDetected`
    /// while strictly enforcing `SealService::verify_state_matches_seal`).
    VoucherReconcile,
    /// Unconditionally reload from disk for explicit rollback recovery (allows
    /// `ForkDetected` and bypasses `verify_state_matches_seal` because the seal is
    /// being intentionally re-anchored to the recovered state).
    RollbackRecovery,
    /// Irreversible seal lock-latch mode (W8-#13a): permits monotonic lock escalation
    /// regardless of existing `lock_reason` and skips `Wallet::load` + seal-state verification
    /// so locks always latch even when disk state is dirty, rolled back, or already fork-locked.
    LockLatch,
}

pub(crate) struct TxPreamble<'a> {
    pub storage: crate::storage::FileStorage,
    pub wallet: Wallet,
    pub identity: crate::models::profile::UserIdentity,
    pub auth: crate::storage::AuthMethod<'a>,
    pub _guard: WalletLockGuard,
    pub session_cache: Option<super::SessionCache>,
    pub base_access_mode: crate::storage::AccessMode,
}

/// Hook that merges live-session state into a freshly reloaded wallet.
///
/// When a Reload-Before-Write occurs, unsaved UI events in `ram_wallet.pending_events`
/// are prepended before the fresh wallet's own sweeps.
pub struct StateMergeHook;

impl StateMergeHook {
    /// Merges live-session properties from `ram_wallet` into `fresh_wallet`.
    pub fn apply(ram_wallet: &Wallet, fresh_wallet: &mut Wallet) {
        // Carry unsaved UI events from the live session into the adopted
        // state so a reload cannot silently drop pending history; events
        // emitted by the load's own sweeps are appended after them,
        // deduplicated by event_id and per-instance VoucherExpired.
        if !ram_wallet.pending_events.is_empty() {
            let mut seen_ids = std::collections::HashSet::new();
            let mut seen_expired = std::collections::HashSet::new();
            let mut merged = Vec::with_capacity(
                ram_wallet.pending_events.len() + fresh_wallet.pending_events.len(),
            );
            for ev in ram_wallet
                .pending_events
                .iter()
                .chain(fresh_wallet.pending_events.iter())
            {
                if !seen_ids.insert(ev.event_id.clone()) {
                    continue;
                }
                if matches!(
                    ev.event_type,
                    crate::models::wallet_event::WalletEventType::VoucherExpired
                ) && !seen_expired.insert(ev.local_instance_id.clone())
                {
                    continue;
                }
                merged.push(ev.clone());
            }
            fresh_wallet.pending_events = merged;
        }
        fresh_wallet.clock_drift_detected |= ram_wallet.clock_drift_detected;
    }
}

/// RAII guard restoring `AppState::Unlocked` if a pre-mutation preamble exits via `?` or early error.
pub(super) struct StateRestoreGuard<'a> {
    pub(super) slot: &'a mut AppState,
    pub(super) saved: Option<AppState>,
}

impl Drop for StateRestoreGuard<'_> {
    fn drop(&mut self) {
        if let Some(state) = self.saved.take() {
            *self.slot = state;
        }
    }
}

/// Stateless orchestrator for the 7-stage transactional lifecycle.
///
/// The orchestrator enforces the following invariants 1:1 as the original
/// `with_transactional_mut` implementation:
///
/// 1. Fork-Lock Check
/// 2. WalletLockGuard RAII (via `AppState::Locked` swap)
/// 3. Generation-CAS Reload-Before-Write with `SealService::verify_state_matches_seal`
/// 4. 3-Wege `TransactionOutcome`: Commit, CommitAndReturnError (Proof-Persistenz), Rollback
/// 5. Authenticated undo recovery covering closure writes, wallet files and seal/integrity.
pub(super) fn verify_loaded_or_raw_seal(
    storage: &crate::storage::FileStorage,
    auth: &crate::storage::AuthMethod,
    wallet: &Wallet,
) -> Result<(), crate::Error> {
    if wallet.needs_lifecycle_persist {
        let record = storage
            .load_seal(auth)?
            .ok_or(crate::Error::App(crate::error::AppError::MissingLocalSeal))?;
        SealService::verify_raw_disk_state_matches_seal(storage, auth, &record.seal)
    } else {
        SealService::verify_state_matches_seal(storage, auth, wallet)
    }
}

/// Verified `StorageIntegrityRecord` check matching disk hashes and signed seal.
pub(super) fn verify_storage_integrity_for_storage(
    storage: &crate::storage::FileStorage,
    seal: Option<&crate::models::seal::WalletSeal>,
    user_id: &str,
) -> Result<(), crate::Error> {
    let seal = seal.ok_or(crate::Error::App(crate::error::AppError::MissingLocalSeal))?;
    let integrity_record = storage.load_integrity()?.ok_or_else(|| {
        crate::Error::Storage(crate::StorageError::IntegrityViolation(
            "Missing storage_integrity.json record".to_string(),
        ))
    })?;
    let actual_hashes = storage.get_all_item_hashes()?;
    let report = integrity_record.verify(seal, actual_hashes, user_id)?;
    if report != crate::models::storage_integrity::IntegrityReport::Valid {
        return Err(crate::Error::Storage(
            crate::StorageError::IntegrityViolation(format!(
                "Storage integrity check failed before write: {:?}",
                report
            )),
        ));
    }
    Ok(())
}

pub struct TransactionOrchestrator;

impl TransactionOrchestrator {
    fn prepare<'a>(
        service: &mut AppService,
        password: Option<&'a str>,
        policy: ReloadPolicy,
        enforce_integrity: bool,
    ) -> Result<TxPreamble<'a>, crate::Error> {
        // 2. State Isolation (Unpacking)
        let old_state = std::mem::replace(&mut service.state, AppState::Locked);

        match old_state {
            AppState::Unlocked { .. } => {
                let mut restore = StateRestoreGuard {
                    slot: &mut service.state,
                    saved: Some(old_state),
                };
                let (storage, wallet, identity, session_cache, base_access_mode) =
                    match restore.saved.as_ref() {
                        Some(AppState::Unlocked {
                            storage,
                            wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        }) => (storage, wallet, identity, session_cache, *base_access_mode),
                        _ => unreachable!(),
                    };

                // 3. Physical File Locking (RAII)
                let _guard = WalletLockGuard::new(storage)?;

                // 4. Authentication
                let auth = AppService::resolve_auth_method_for_state(
                    password,
                    session_cache,
                    base_access_mode,
                    storage,
                )?;

                // Recovery precedes every disk gate while the OS lock is held.
                let recovered = storage.recover_wallet_transaction(&auth)?;
                let seal_record = storage.load_seal(&auth)?;
                if policy != ReloadPolicy::LockLatch
                    && let Some(ref record) = seal_record
                    && let Some(ref reason) = record.lock_reason
                {
                    let allow_fork = matches!(
                        policy,
                        ReloadPolicy::VoucherReconcile | ReloadPolicy::RollbackRecovery
                    );
                    if !(matches!(reason, crate::models::seal::SealLockReason::ForkDetected)
                        && allow_fork)
                    {
                        return Err(reason.to_error());
                    }
                }

                // Reload-Before-Write with policy
                let should_reload = if policy == ReloadPolicy::LockLatch {
                    false
                } else {
                    recovered
                        || match policy {
                            ReloadPolicy::IfGenerationMismatch => {
                                let disk_gen = storage.read_generation()?;
                                disk_gen != wallet.loaded_generation
                            }
                            ReloadPolicy::VoucherReconcile | ReloadPolicy::RollbackRecovery => true,
                            ReloadPolicy::LockLatch => false,
                        }
                };

                let reloaded_wallet = if should_reload {
                    let local_instance_id = wallet.local_instance_id.clone();
                    match Wallet::load(storage, &auth, local_instance_id) {
                        Ok((mut fresh_wallet, _)) => {
                            if policy != ReloadPolicy::RollbackRecovery {
                                verify_loaded_or_raw_seal(storage, &auth, &fresh_wallet)?;
                            }
                            StateMergeHook::apply(wallet, &mut fresh_wallet);
                            Some(fresh_wallet)
                        }
                        Err(e) => {
                            return Err(match policy {
                                ReloadPolicy::VoucherReconcile | ReloadPolicy::RollbackRecovery => {
                                    crate::Error::App(
                                        crate::error::AppError::ReloadFailedBeforeL2Write {
                                            reason: e.to_string(),
                                        },
                                    )
                                }
                                ReloadPolicy::IfGenerationMismatch | ReloadPolicy::LockLatch => {
                                    crate::Error::App(crate::error::AppError::ReloadFailed {
                                        reason: e.to_string(),
                                    })
                                }
                            });
                        }
                    }
                } else {
                    if !matches!(
                        policy,
                        ReloadPolicy::RollbackRecovery | ReloadPolicy::LockLatch
                    ) {
                        verify_loaded_or_raw_seal(storage, &auth, wallet)?;
                    }
                    None
                };

                if enforce_integrity {
                    verify_storage_integrity_for_storage(
                        storage,
                        seal_record.as_ref().map(|r| &r.seal),
                        &identity.user_id,
                    )?;
                }

                let Some(AppState::Unlocked {
                    storage,
                    mut wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                }) = restore.saved.take()
                else {
                    unreachable!()
                };
                if let Some(fresh_wallet) = reloaded_wallet {
                    wallet = fresh_wallet;
                }

                Ok(TxPreamble {
                    storage,
                    wallet,
                    identity,
                    auth,
                    _guard,
                    session_cache,
                    base_access_mode,
                })
            }
            AppState::Locked => Err(crate::Error::WalletLocked),
        }
    }

    /// Executes the full 7-stage transaction lifecycle with default policy
    /// (`IfGenerationMismatch`) and `FullWallet` scope.
    ///
    /// Backward-compatible entry point for existing `with_transactional_mut` call sites.
    pub(crate) fn execute<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut Wallet,
            &crate::models::profile::UserIdentity,
            &crate::storage::FileStorage,
            &crate::storage::AuthMethod,
        ) -> TransactionOutcome<R, crate::Error>,
    {
        Self::execute_with_policy_and_budget(
            service,
            password,
            ReloadPolicy::IfGenerationMismatch,
            crate::storage::wallet_transaction::BudgetMode::Normal,
            f,
        )
    }

    /// Executes the 7-stage transaction lifecycle with explicit [`ReloadPolicy`]
    /// and [`BudgetMode::Normal`].
    pub(crate) fn execute_with_policy<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        policy: ReloadPolicy,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut Wallet,
            &crate::models::profile::UserIdentity,
            &crate::storage::FileStorage,
            &crate::storage::AuthMethod,
        ) -> TransactionOutcome<R, crate::Error>,
    {
        Self::execute_with_policy_and_budget(
            service,
            password,
            policy,
            crate::storage::wallet_transaction::BudgetMode::Normal,
            f,
        )
    }

    /// Executes the full 7-stage transaction lifecycle with an explicit
    /// [`ReloadPolicy`] and [`BudgetMode`].
    ///
    /// Note: The pure/read-only closure `f` executes BEFORE `begin_wallet_transaction_scoped`
    /// so `Abort`/`Rollback` perform zero journal I/O and `Commit*` captures ONLY the exact
    /// touched file scope.
    pub(crate) fn execute_with_policy_and_budget<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        policy: ReloadPolicy,
        budget_mode: crate::storage::wallet_transaction::BudgetMode,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut Wallet,
            &crate::models::profile::UserIdentity,
            &crate::storage::FileStorage,
            &crate::storage::AuthMethod,
        ) -> TransactionOutcome<R, crate::Error>,
    {
        let TxPreamble {
            mut storage,
            wallet: mut current_wallet,
            identity,
            auth,
            _guard,
            session_cache,
            base_access_mode,
        } = Self::prepare(
            service,
            password,
            policy,
            policy != ReloadPolicy::RollbackRecovery,
        )?;

        let mut temp_wallet = current_wallet.clone();
        let outcome = f(&mut temp_wallet, &identity, &storage, &auth);
        enum CommitMode {
            FullWallet(crate::storage::seal_service::SealTimestampPolicy),
            CompanionOnly,
            NonSealedOnly,
        }
        let (result, commit_mode, companion_writes, companion_deletes) = match outcome {
            TransactionOutcome::Commit(value) => (
                Ok(value),
                Some(CommitMode::FullWallet(
                    crate::storage::seal_service::SealTimestampPolicy::Normal,
                )),
                Vec::new(),
                Vec::new(),
            ),
            TransactionOutcome::CommitWithCompanionChanges {
                value,
                writes,
                deletes,
            } => (
                Ok(value),
                Some(CommitMode::FullWallet(
                    crate::storage::seal_service::SealTimestampPolicy::Normal,
                )),
                writes,
                deletes,
            ),
            TransactionOutcome::CommitWithSealPolicy { value, policy } => (
                Ok(value),
                Some(CommitMode::FullWallet(policy)),
                Vec::new(),
                Vec::new(),
            ),
            TransactionOutcome::CommitNonSealedOnly(value) => (
                Ok(value),
                Some(CommitMode::NonSealedOnly),
                Vec::new(),
                Vec::new(),
            ),
            TransactionOutcome::CommitCompanionOnly {
                value,
                writes,
                deletes,
            } => {
                // W8-#2: Under Seal V2 (voucher statuses are sealed), never seal a RAM-swept
                // `current_wallet` (`needs_lifecycle_persist == true`) without also flushing
                // `voucher_store.enc` to disk — promote atomically to `FullWallet(Normal)`.
                let mode = if current_wallet.needs_lifecycle_persist {
                    CommitMode::FullWallet(
                        crate::storage::seal_service::SealTimestampPolicy::Normal,
                    )
                } else {
                    CommitMode::CompanionOnly
                };
                (Ok(value), Some(mode), writes, deletes)
            }
            TransactionOutcome::CommitAndReturnError(error) => (
                Err(error),
                Some(CommitMode::FullWallet(
                    crate::storage::seal_service::SealTimestampPolicy::Normal,
                )),
                Vec::new(),
                Vec::new(),
            ),
            TransactionOutcome::Abort(value) => (Ok(value), None, Vec::new(), Vec::new()),
            TransactionOutcome::Rollback(error) => (Err(error), None, Vec::new(), Vec::new()),
        };
        let Some(commit_mode) = commit_mode else {
            service.state = AppState::Unlocked {
                storage,
                wallet: current_wallet,
                identity,
                session_cache,
                base_access_mode,
            };
            return result;
        };

        if matches!(commit_mode, CommitMode::NonSealedOnly) {
            if let Err(e) = storage.persist_non_sealed_tiers(&auth, &temp_wallet) {
                log::warn!("Non-sealed tier persistence failed: {}", e);
            }
            service.state = AppState::Unlocked {
                storage,
                wallet: temp_wallet,
                identity,
                session_cache,
                base_access_mode,
            };
            return result;
        }

        let write_names: Vec<String> = companion_writes.iter().map(|(n, _)| n.clone()).collect();
        let scope = match commit_mode {
            CommitMode::FullWallet(_) => {
                let event_months: std::collections::BTreeSet<String> = temp_wallet
                    .pending_events
                    .iter()
                    .map(|ev| ev.timestamp.format("%Y_%m").to_string())
                    .collect();
                crate::storage::wallet_transaction::TransactionScope::FullWallet {
                    event_months,
                    companion_writes: write_names,
                    companion_deletes: companion_deletes.clone(),
                }
            }
            CommitMode::CompanionOnly => {
                crate::storage::wallet_transaction::TransactionScope::CompanionOnly {
                    writes: write_names,
                    deletes: companion_deletes.clone(),
                }
            }
            CommitMode::NonSealedOnly => unreachable!(),
        };
        let effective_budget =
            if matches!(commit_mode, CommitMode::CompanionOnly) && !companion_deletes.is_empty() {
                crate::storage::wallet_transaction::BudgetMode::Shrinking
            } else {
                budget_mode
            };

        let transaction =
            match storage.begin_wallet_transaction_scoped(&auth, &scope, effective_budget) {
                Ok(transaction) => transaction,
                Err(error) => {
                    service.state = AppState::Unlocked {
                        storage,
                        wallet: current_wallet,
                        identity,
                        session_cache,
                        base_access_mode,
                    };
                    return Err(error.into());
                }
            };
        let pre_budget = transaction.pre_budget_snapshot();

        let persistence = (|| -> Result<crate::models::seal::WalletSeal, crate::Error> {
            storage.precheck_companion_changes_scoped(
                &scope,
                effective_budget,
                pre_budget,
                &companion_writes,
                &companion_deletes,
            )?;
            match commit_mode {
                CommitMode::FullWallet(_) => {
                    storage.commit_wallet_atomic(&mut temp_wallet, &identity, &auth)?;
                }
                CommitMode::CompanionOnly => {
                    let next_gen = storage.advance_generation(current_wallet.loaded_generation)?;
                    current_wallet.loaded_generation = next_gen;
                }
                CommitMode::NonSealedOnly => unreachable!(),
            }
            for name in &companion_deletes {
                storage.delete_blob(crate::storage::StorageTier::Sealed, name)?;
            }
            for (name, bytes) in &companion_writes {
                storage.save_blob(crate::storage::StorageTier::Sealed, &auth, name, bytes)?;
            }
            let seal_wallet = match commit_mode {
                CommitMode::FullWallet(_) => &temp_wallet,
                CommitMode::CompanionOnly => &current_wallet,
                CommitMode::NonSealedOnly => unreachable!(),
            };
            let seal_policy = match commit_mode {
                CommitMode::FullWallet(policy) => policy,
                CommitMode::CompanionOnly => {
                    crate::storage::seal_service::SealTimestampPolicy::Normal
                }
                CommitMode::NonSealedOnly => unreachable!(),
            };
            let updated_seal = SealService::persist_seal_for_wallet_state_with_policy(
                &mut storage,
                &identity,
                &auth,
                seal_wallet,
                seal_policy,
            )?;
            storage.verify_scope_snapshot_budget(&scope, effective_budget, pre_budget)?;
            transaction.commit(&storage)?;
            Ok(updated_seal)
        })();
        match persistence {
            Ok(updated_seal) => {
                let is_full_wallet = matches!(commit_mode, CommitMode::FullWallet(_));
                let mut committed_wallet = match commit_mode {
                    CommitMode::FullWallet(_) => temp_wallet,
                    CommitMode::CompanionOnly => current_wallet,
                    CommitMode::NonSealedOnly => unreachable!(),
                };
                if is_full_wallet {
                    // #14b: Sealed wallet file has just been committed, clear login-persist flag.
                    committed_wallet.needs_lifecycle_persist = false;
                    if let Err(e) = storage.persist_non_sealed_tiers(&auth, &committed_wallet) {
                        log::warn!(
                            "Non-sealed tier persistence failed after durable commit: {}",
                            e
                        );
                    }
                }
                if matches!(
                    commit_mode,
                    CommitMode::FullWallet(
                        crate::storage::seal_service::SealTimestampPolicy::ConfirmForwardAdvance
                    )
                ) {
                    committed_wallet.adopt_confirmed_clock_seal(&updated_seal);
                } else {
                    committed_wallet.adopt_committed_seal(&updated_seal);
                }
                service.state = AppState::Unlocked {
                    storage,
                    wallet: committed_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                result
            }
            Err(crate::Error::Storage(crate::error::storage::StorageError::UncertainCommit {
                reason,
                transaction_id,
                generation,
            })) => {
                // Commit marker rename succeeded: new state remains installed on disk.
                // Complete journal cleanup if possible, and adopt ONLY the installed disk state.
                let _ = transaction.abort(&storage);
                let (recovered_wallet, _) =
                    Wallet::load(&storage, &auth, current_wallet.local_instance_id.clone())?;
                verify_loaded_or_raw_seal(&storage, &auth, &recovered_wallet)?;
                service.state = AppState::Unlocked {
                    storage,
                    wallet: recovered_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                Err(crate::Error::UncertainOutcome {
                    reason,
                    transaction_id,
                    recovered_generation: generation,
                })
            }
            Err(error) => {
                transaction.abort(&storage)?;
                let (mut recovered_wallet, _) =
                    Wallet::load(&storage, &auth, current_wallet.local_instance_id.clone())?;
                verify_loaded_or_raw_seal(&storage, &auth, &recovered_wallet)?;
                StateMergeHook::apply(&current_wallet, &mut recovered_wallet);
                service.state = AppState::Unlocked {
                    storage,
                    wallet: recovered_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                Err(error)
            }
        }
    }

    /// Executes an undo-journaled seal-metadata-only transaction (with generation bump).
    ///
    /// This covers operations like `acknowledge_seal_sync` and remote seal comparison
    /// where `storage.save_seal` is performed without `Wallet::save` or
    /// `persist_seal_for_wallet_state`. The same fork-lock, isolation, file-lock,
    /// reload-before-write, seal-gate, merge hook, and authenticated undo journal
    /// discipline is enforced; partial disk writes are rolled back if the closure fails.
    pub(crate) fn execute_seal_only<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut crate::storage::FileStorage,
            &crate::storage::AuthMethod,
            &Wallet,
            &crate::models::profile::UserIdentity,
        ) -> Result<R, crate::Error>,
    {
        Self::execute_seal_with_policy(service, password, ReloadPolicy::IfGenerationMismatch, f)
    }

    /// Seal-metadata-only execution with explicit [`ReloadPolicy`].
    pub(crate) fn execute_seal_with_policy<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        policy: ReloadPolicy,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut crate::storage::FileStorage,
            &crate::storage::AuthMethod,
            &Wallet,
            &crate::models::profile::UserIdentity,
        ) -> Result<R, crate::Error>,
    {
        let TxPreamble {
            mut storage,
            wallet: mut current_wallet,
            identity,
            auth,
            _guard,
            session_cache,
            base_access_mode,
        } = Self::prepare(
            service,
            password,
            policy,
            policy != ReloadPolicy::RollbackRecovery,
        )?;

        let transaction = match storage.begin_wallet_transaction_scoped(
            &auth,
            &crate::storage::wallet_transaction::TransactionScope::SealOnly,
            crate::storage::wallet_transaction::BudgetMode::Recovery,
        ) {
            Ok(transaction) => transaction,
            Err(error) => {
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                return Err(error.into());
            }
        };

        let initial_gen = match storage.read_generation() {
            Ok(g) => g,
            Err(e) => {
                let _ = transaction.abort(&storage);
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                return Err(e.into());
            }
        };
        let res = f(&mut storage, &auth, &current_wallet, &identity);

        match res {
            Ok(val) => {
                let commit_res = storage
                    .advance_generation(initial_gen)
                    .and_then(|new_gen| transaction.commit(&storage).map(|()| new_gen));
                match commit_res {
                    Ok(new_gen) => {
                        current_wallet.loaded_generation = new_gen;
                        service.state = AppState::Unlocked {
                            storage,
                            wallet: current_wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        };
                        Ok(val)
                    }
                    Err(crate::error::storage::StorageError::UncertainCommit {
                        reason,
                        transaction_id,
                        generation,
                    }) => {
                        let _ = transaction.abort(&storage);
                        current_wallet.loaded_generation = generation;
                        service.state = AppState::Unlocked {
                            storage,
                            wallet: current_wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        };
                        Err(crate::Error::UncertainOutcome {
                            reason,
                            transaction_id,
                            recovered_generation: generation,
                        })
                    }
                    Err(error) => {
                        transaction.abort(&storage)?;
                        service.state = AppState::Unlocked {
                            storage,
                            wallet: current_wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        };
                        Err(error.into())
                    }
                }
            }
            Err(e) => {
                transaction.abort(&storage)?;
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                Err(e)
            }
        }
    }

    /// Executes a seal-inspection / irreversible fork-lock latch without creating
    /// an unlocked-seal undo journal.
    ///
    /// Locking `seal.enc` is a single-file atomic safety latch (`write_atomic`) that
    /// `WalletTransaction::recover` intentionally refuses to roll back; omitting the
    /// undo journal prevents wedging the wallet if generation bump fails after `save_seal`.
    pub(crate) fn execute_seal_lock_latch<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut crate::storage::FileStorage,
            &crate::storage::AuthMethod,
            &Wallet,
            &crate::models::profile::UserIdentity,
        ) -> Result<(R, bool), crate::Error>,
    {
        let TxPreamble {
            mut storage,
            wallet: mut current_wallet,
            identity,
            auth,
            _guard,
            session_cache,
            base_access_mode,
        } = Self::prepare(service, password, ReloadPolicy::LockLatch, false)?;

        let initial_gen = match storage.read_generation() {
            Ok(g) => g,
            Err(e) => {
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                return Err(e.into());
            }
        };

        let res = f(&mut storage, &auth, &current_wallet, &identity);

        match res {
            Ok((val, true)) => match storage.advance_generation(initial_gen) {
                Ok(new_gen) => {
                    current_wallet.loaded_generation = new_gen;
                    service.state = AppState::Unlocked {
                        storage,
                        wallet: current_wallet,
                        identity,
                        session_cache,
                        base_access_mode,
                    };
                    Ok(val)
                }
                Err(e) => {
                    service.state = AppState::Unlocked {
                        storage,
                        wallet: current_wallet,
                        identity,
                        session_cache,
                        base_access_mode,
                    };
                    Err(e.into())
                }
            },
            Ok((val, false)) => {
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                Ok(val)
            }
            Err(e) => {
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                Err(e)
            }
        }
    }

    /// Executes a reconciliation transaction where the closure updates both the
    /// wallet state and the cryptographic seal explicitly to match network reality.
    pub(crate) fn execute_reconciliation<F, R>(
        service: &mut AppService,
        password: Option<&str>,
        f: F,
    ) -> Result<R, crate::Error>
    where
        F: FnOnce(
            &mut Wallet,
            &crate::models::profile::UserIdentity,
            &mut crate::storage::FileStorage,
            &crate::storage::AuthMethod,
        ) -> Result<R, crate::Error>,
    {
        let TxPreamble {
            mut storage,
            wallet: current_wallet,
            identity,
            auth,
            _guard,
            session_cache,
            base_access_mode,
        } = Self::prepare(service, password, ReloadPolicy::RollbackRecovery, false)?;

        let mut event_months: std::collections::BTreeSet<String> = current_wallet
            .pending_events
            .iter()
            .map(|ev| ev.timestamp.format("%Y_%m").to_string())
            .collect();
        event_months.insert(
            crate::services::utils::now_utc()
                .format("%Y_%m")
                .to_string(),
        );
        if let Ok(ts_dt) =
            chrono::DateTime::parse_from_rfc3339(&crate::services::utils::get_current_timestamp())
        {
            event_months.insert(
                ts_dt
                    .with_timezone(&chrono::Utc)
                    .format("%Y_%m")
                    .to_string(),
            );
        }
        let scope = crate::storage::wallet_transaction::TransactionScope::FullWallet {
            event_months,
            companion_writes: Vec::new(),
            companion_deletes: Vec::new(),
        };
        let budget = crate::storage::wallet_transaction::BudgetMode::Recovery;
        let transaction = match storage.begin_wallet_transaction_scoped(&auth, &scope, budget) {
            Ok(value) => value,
            Err(error) => {
                service.state = AppState::Unlocked {
                    storage,
                    wallet: current_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                return Err(error.into());
            }
        };
        let pre_budget = transaction.pre_budget_snapshot();
        let mut temp_wallet = current_wallet.clone();
        let result = f(&mut temp_wallet, &identity, &mut storage, &auth);
        match result {
            Ok(value) => {
                let commit_res = storage
                    .commit_wallet_atomic(&mut temp_wallet, &identity, &auth)
                    .and_then(|()| {
                        // Reconciliation signs its chosen seal inside the closure, but
                        // wallet persistence replaces encrypted bytes afterwards.
                        let seal = storage.load_seal(&auth)?.ok_or_else(|| {
                            crate::storage::StorageError::IntegrityViolation(
                                "Missing reconciliation seal".into(),
                            )
                        })?;
                        let record =
                            crate::models::storage_integrity::StorageIntegrityRecord::create_record(
                                &identity,
                                &seal.seal,
                                storage.get_all_item_hashes()?,
                            )
                            .map_err(|e| {
                                crate::storage::StorageError::IntegrityViolation(e.to_string())
                            })?;
                        storage.save_integrity(&record)?;
                        storage.verify_scope_snapshot_budget(&scope, budget, pre_budget)?;
                        Ok(seal.seal)
                    })
                    .and_then(|committed_seal| {
                        transaction.commit(&storage)?;
                        Ok(committed_seal)
                    });
                match commit_res {
                    Ok(committed_seal) => {
                        temp_wallet.adopt_committed_seal(&committed_seal);
                        if let Err(e) = storage.persist_non_sealed_tiers(&auth, &temp_wallet) {
                            log::warn!(
                                "Non-sealed tier persistence failed after reconciliation commit: {}",
                                e
                            );
                        }
                        service.state = AppState::Unlocked {
                            storage,
                            wallet: temp_wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        };
                        Ok(value)
                    }
                    Err(crate::error::storage::StorageError::UncertainCommit {
                        reason,
                        transaction_id,
                        generation,
                    }) => {
                        let _ = transaction.abort(&storage);
                        let (recovered_wallet, _) = Wallet::load(
                            &storage,
                            &auth,
                            current_wallet.local_instance_id.clone(),
                        )?;
                        service.state = AppState::Unlocked {
                            storage,
                            wallet: recovered_wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        };
                        Err(crate::Error::UncertainOutcome {
                            reason,
                            transaction_id,
                            recovered_generation: generation,
                        })
                    }
                    Err(error) => {
                        transaction.abort(&storage)?;
                        let (mut restored_wallet, _) = Wallet::load(
                            &storage,
                            &auth,
                            current_wallet.local_instance_id.clone(),
                        )?;
                        StateMergeHook::apply(&current_wallet, &mut restored_wallet);
                        service.state = AppState::Unlocked {
                            storage,
                            wallet: restored_wallet,
                            identity,
                            session_cache,
                            base_access_mode,
                        };
                        Err(error.into())
                    }
                }
            }
            Err(error) => {
                transaction.abort(&storage)?;
                let (mut restored_wallet, _) =
                    Wallet::load(&storage, &auth, current_wallet.local_instance_id.clone())?;
                StateMergeHook::apply(&current_wallet, &mut restored_wallet);
                service.state = AppState::Unlocked {
                    storage,
                    wallet: restored_wallet,
                    identity,
                    session_cache,
                    base_access_mode,
                };
                Err(error)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::test_utils::{ACTORS, setup_service_with_profile};
    use tempfile::tempdir;

    #[test]
    fn test_h9_prepare_restores_unlocked_state_on_seal_load_error() {
        let dir = tempdir().unwrap();
        let pw = "pw-orchestrator-h9";
        let (mut service, profile) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "OrchH9", pw);
        assert!(service.is_wallet_unlocked());

        // Corrupt seal.enc so load_seal(&auth)? returns Err at the previously unguarded `?`.
        let seal_path = dir.path().join(&profile.folder_name).join("seal.enc");
        let original_seal = std::fs::read(&seal_path).unwrap();
        std::fs::write(&seal_path, b"corrupted-seal-bytes").unwrap();

        let err = service
            .save_blob(
                crate::StorageTier::Sealed,
                "h9_test_key",
                b"value",
                Some(pw),
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                crate::Error::Storage(crate::StorageError::InvalidFormat(ref msg))
                    if !msg.is_empty()
            ),
            "expected StorageError::InvalidFormat on corrupt seal, got: {err:?}"
        );
        // H9 invariant: pre-mutation prepare() failure MUST restore AppState::Unlocked.
        assert!(service.is_wallet_unlocked());

        // Restore valid seal bytes and confirm session remains usable without re-login.
        std::fs::write(&seal_path, &original_seal).unwrap();
        service
            .save_blob(
                crate::StorageTier::Sealed,
                "h9_test_key",
                b"value",
                Some(pw),
            )
            .unwrap();
        assert_eq!(
            service
                .load_blob(crate::StorageTier::Sealed, "h9_test_key", Some(pw))
                .unwrap(),
            b"value"
        );
    }

    #[test]
    fn s05_f8_execute_seal_only_rolls_back_partial_writes_on_closure_error() {
        let dir = tempdir().unwrap();
        let pw = "pw-orchestrator-s05-f8";
        let (mut service, profile) =
            setup_service_with_profile(dir.path(), &ACTORS.alice, "OrchF8", pw);
        let seal_path = dir.path().join(&profile.folder_name).join("seal.enc");
        let original_seal = std::fs::read(&seal_path).unwrap();
        let original_gen = service
            .with_wallet(|w| w.loaded_generation)
            .expect("wallet unlocked");

        let err = super::TransactionOrchestrator::execute_seal_only(
            &mut service,
            Some(pw),
            |storage, auth, _wallet, _identity| {
                let mut record = storage.load_seal(auth)?.expect("seal record");
                record.sync_status = crate::models::seal::SyncStatus::Synced;
                storage.save_seal(auth, &record)?;
                Err::<(), _>(crate::Error::SealSyncRaceCondition)
            },
        )
        .unwrap_err();
        assert!(matches!(err, crate::Error::SealSyncRaceCondition));
        assert!(
            service.is_wallet_unlocked(),
            "Unlocked state must be restored"
        );
        assert_eq!(
            std::fs::read(&seal_path).unwrap(),
            original_seal,
            "partial seal write before closure error must be rolled back"
        );
        assert_eq!(
            service.with_wallet(|w| w.loaded_generation).unwrap(),
            original_gen,
            "generation must not advance on aborted seal transaction"
        );
    }

    #[test]
    fn s05_f9_state_merge_hook_deduplicates_event_ids_and_voucher_expired() {
        use crate::models::wallet_event::{EventBffData, WalletEvent, WalletEventType};

        let (pk, sk) = crate::services::crypto::generate_ed25519_keypair_for_tests(Some("f9"));
        let uid = crate::services::crypto::create_user_id(&pk).unwrap();
        let identity = crate::models::profile::UserIdentity {
            user_id: uid,
            signing_key: sk,
            public_key: pk,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let mut ram_wallet = crate::test_utils::setup_in_memory_wallet(&identity);
        let mut fresh_wallet = ram_wallet.clone();

        let shared_ev = WalletEvent::new(
            "inst-1".into(),
            "v-1".into(),
            WalletEventType::VoucherCreated,
            EventBffData::default(),
        );
        let exp_ram = WalletEvent::new(
            "inst-2".into(),
            "v-2".into(),
            WalletEventType::VoucherExpired,
            EventBffData::default(),
        );
        let exp_fresh_dup = WalletEvent::new(
            "inst-2".into(),
            "v-2".into(),
            WalletEventType::VoucherExpired,
            EventBffData::default(),
        );
        ram_wallet.pending_events = vec![shared_ev.clone(), exp_ram];
        fresh_wallet.pending_events = vec![shared_ev, exp_fresh_dup];

        super::StateMergeHook::apply(&ram_wallet, &mut fresh_wallet);
        assert_eq!(
            fresh_wallet.pending_events.len(),
            2,
            "StateMergeHook::apply must deduplicate identical event_id and per-instance VoucherExpired"
        );
    }

    #[test]
    fn test_7b_orchestrator_blocks_tampered_integrity_before_write_while_latch_and_repair_work() {
        let dir = tempfile::tempdir().unwrap();
        let pw = "orch-7b-pw";
        let (mut service, profile) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &crate::test_utils::ACTORS.alice,
            "Orch7b",
            pw,
        );
        let profile_dir = dir.path().join(&profile.folder_name);

        // Step 1: Unsealed extra `.enc` file blocks TransactionOrchestrator, while explicit repair_integrity
        // still succeeds when disk state and seal remain valid & unlocked (#6A, W8-#13d).
        let extra_path = profile_dir.join("manual_extra_item.enc");
        std::fs::write(&extra_path, b"extra").unwrap();
        let mut closure_ran = false;
        let tx_err =
            super::TransactionOrchestrator::execute(&mut service, Some(pw), |_w, _, _, _| {
                closure_ran = true;
                crate::app_service::TransactionOutcome::Commit(())
            })
            .unwrap_err();
        assert!(!closure_ran);
        assert!(matches!(
            tx_err,
            crate::Error::Storage(crate::StorageError::IntegrityViolation(_))
        ));
        service
            .repair_integrity(Some(pw))
            .expect("explicit repair_integrity must succeed on valid unlocked seal-matching state");

        // Step 2: Corrupt known_fingerprints.enc directly on disk -> both TransactionOrchestrator
        // AND repair_integrity fail closed, while persist_seal_lock_reason latch stays operational.
        let kf_path = profile_dir.join("known_fingerprints.enc");
        assert!(kf_path.exists());
        std::fs::write(&kf_path, b"corrupted-kf-bytes").unwrap();

        let mut closure_ran_2 = false;
        let tx_err_2 =
            super::TransactionOrchestrator::execute(&mut service, Some(pw), |_w, _, _, _| {
                closure_ran_2 = true;
                crate::app_service::TransactionOutcome::Commit(())
            })
            .unwrap_err();
        assert!(
            !closure_ran_2,
            "closure must never execute when disk integrity fails"
        );
        assert!(
            matches!(
                tx_err_2,
                crate::Error::Storage(crate::StorageError::IntegrityViolation(_))
            ),
            "orchestrator must fail closed with IntegrityViolation, got: {tx_err_2:?}"
        );
        let repair_err = service.repair_integrity(Some(pw)).unwrap_err();
        assert!(
            matches!(
                repair_err,
                crate::Error::Storage(
                    crate::StorageError::InvalidFormat(_)
                        | crate::StorageError::EncryptionFailed { .. }
                )
            ),
            "#6A: repair_integrity must refuse corrupted encrypted wallet files, got: {repair_err:?}"
        );

        service
            .persist_seal_lock_reason(crate::models::seal::SealLockReason::ForkDetected, Some(pw))
            .expect("persist_seal_lock_reason must remain functional even when another storage file is dirty");
        let locked_repair_err = service.repair_integrity(Some(pw)).unwrap_err();
        assert!(
            matches!(locked_repair_err, crate::Error::WalletLockedDueToFork),
            "#6A: repair_integrity must refuse locked seal even if disk files exist, got: {locked_repair_err:?}"
        );
    }
}
