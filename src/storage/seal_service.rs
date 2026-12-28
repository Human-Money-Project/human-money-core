//! # src/storage/seal_service.rs
//!
//! Single canonical gateway for cryptographic wallet seals (`CREATE`, `UPDATE`, `RECOVER_EPOCH`).
//!
//! Enforces Law-4 clock & monotonic timestamp invariants across every seal writer in the
//! crate: direct `WalletSeal` minting methods are test-gated so no production path can bypass
//! two-step moderate forward-jump confirmation or epoch-recovery clock bounds.

use crate::Error;
use crate::models::profile::UserIdentity;
use crate::models::seal::{LocalSealRecord, ProfileCreationOrigin, SyncStatus, WalletSeal};
use crate::models::storage_integrity::StorageIntegrityRecord;
use crate::services::crypto::get_hash;
use crate::services::utils::{now_utc, parse_rfc3339_utc, to_canonical_json};
use crate::storage::{AuthMethod, FileStorage};
use crate::wallet::Wallet;
use chrono::{DateTime, Duration, SecondsFormat, Utc};

const IMMEDIATE_SEAL_ADVANCE_SECS: i64 = 3600; // 1 hour
const SEAL_ADVANCE_CONFIRM_SOAK_SECS: i64 = 86_400; // 24 hours

/// Stateless service for cryptographic wallet seals.
pub struct SealService;

/// Policy controlling whether `WalletSeal` timestamp may advance on persistence (`#4`, `#7`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SealTimestampPolicy {
    Normal,
    AlwaysPreserve,
    /// Explicit user-confirmed forward clock advance (`confirm_forward_clock_advance`),
    /// advancing `WalletSeal.payload.timestamp` to `now` whenever `now >= prev_utc`.
    ConfirmForwardAdvance,
}

/// Parameters for creating an epoch-incremented recovery/handover/rollback seal.
pub(crate) struct EpochRecoveryParams<'a> {
    pub previous_seal: Option<&'a WalletSeal>,
    pub initial_tx_nonce: u64,
    pub recent_seals: Vec<WalletSeal>,
    pub pinned_backup_hashes: Vec<String>,
    pub write_integrity: bool,
    /// Optional floor for the new epoch when superseding a known higher remote epoch.
    pub min_next_epoch: Option<u32>,
    /// When `true`, starts a new genesis-rooted takeover epoch (`prev_seal_hash = get_hash("")`)
    /// with monotonic timestamps derived from `previous_seal`.
    pub reset_chain_root: bool,
}

fn format_utc(dt: DateTime<Utc>) -> String {
    dt.to_rfc3339_opts(SecondsFormat::Micros, true)
}

/// Monotonic seal-timestamp decision shared by sequential commits and epoch recovery.
/// Keeps the 24h soak / 90d max-lag confirmation window (`#7b`), 60s backward NTP tolerance,
/// and 5y forward drift guard in one place.
fn advance_monotonic_seal_timestamp(
    prev_ts_str: &str,
    pending_clock_advance: Option<&str>,
    wallet_drift: bool,
    policy: SealTimestampPolicy,
    now: DateTime<Utc>,
) -> Result<(String, Option<String>, bool), Error> {
    let prev_utc = parse_rfc3339_utc(prev_ts_str)?;
    let backward_floor = prev_utc - Duration::seconds(crate::wallet::MAX_BACKWARD_NTP_DRIFT_SECS);
    let max_forward = Duration::days(crate::wallet::MAX_FORWARD_CLOCK_DRIFT_DAYS);
    let immediate = Duration::seconds(IMMEDIATE_SEAL_ADVANCE_SECS);

    if now < prev_utc {
        if policy == SealTimestampPolicy::ConfirmForwardAdvance || now < backward_floor {
            return Ok((prev_ts_str.to_string(), None, true));
        }
        // Within 60s backward NTP jitter: preserve timestamp monotonically without clearing soak state.
        return Ok((
            prev_ts_str.to_string(),
            pending_clock_advance.map(str::to_string),
            false,
        ));
    }

    if policy == SealTimestampPolicy::ConfirmForwardAdvance {
        return Ok((format_utc(now), None, false));
    }

    if policy == SealTimestampPolicy::AlwaysPreserve || wallet_drift || now > prev_utc + max_forward
    {
        let drift = wallet_drift || now > prev_utc + max_forward;
        let next_pending = if now > prev_utc + max_forward {
            None
        } else {
            pending_clock_advance.map(str::to_string)
        };
        return Ok((prev_ts_str.to_string(), next_pending, drift));
    }

    if now <= prev_utc + immediate {
        return Ok((format_utc(now), None, false));
    }

    // Moderate forward jump (`1h < delta <= 5y`): require a second commit >= 24h later
    // before advancing `seal.payload.timestamp` (no arbitrary max lag expiry, `A11`).
    let soak_min = Duration::seconds(SEAL_ADVANCE_CONFIRM_SOAK_SECS);
    if let Some(pending_str) = pending_clock_advance
        && let Ok(pending_utc) = parse_rfc3339_utc(pending_str)
        && pending_utc > prev_utc
    {
        if now >= pending_utc + soak_min {
            return Ok((format_utc(now), None, false));
        }
        if now >= pending_utc && now < pending_utc + soak_min {
            // Keep the original observation timestamp so rapid same-day commits don't reset 24h.
            return Ok((
                prev_ts_str.to_string(),
                Some(pending_str.to_string()),
                false,
            ));
        }
    }

    Ok((prev_ts_str.to_string(), Some(format_utc(now)), false))
}

fn resolve_sequential_seal_timestamp(
    record: &LocalSealRecord,
    wallet_drift: bool,
    policy: SealTimestampPolicy,
    now: DateTime<Utc>,
) -> (Option<String>, Option<String>) {
    let prev_ts = record.seal.payload.timestamp.as_str();
    match advance_monotonic_seal_timestamp(
        prev_ts,
        record.pending_clock_advance.as_deref(),
        wallet_drift,
        policy,
        now,
    ) {
        Ok((ts, pending, _)) => (Some(ts), pending),
        Err(_) => (Some(prev_ts.to_string()), None),
    }
}

fn resolve_recovered_epoch_timestamps(
    last_known_seal: Option<&WalletSeal>,
    wallet_drift: bool,
    now: DateTime<Utc>,
) -> Result<(String, String, Option<String>), Error> {
    let now_str = format_utc(now);
    let Some(prev) = last_known_seal else {
        return Ok((now_str.clone(), now_str, None));
    };

    // #7a: Anchor epoch recovery strictly to `prev.payload.timestamp` (never `prev.epoch_start_time`)
    // so an immediate post-restore reconciliation under moderate clock skew cannot bypass the 24h soak.
    let (seal_ts_str, pending, is_drift) = advance_monotonic_seal_timestamp(
        &prev.payload.timestamp,
        None,
        wallet_drift,
        SealTimestampPolicy::Normal,
        now,
    )?;
    let prev_utc = parse_rfc3339_utc(&prev.payload.timestamp)?;
    if is_drift || now < prev_utc {
        return Ok((seal_ts_str.clone(), seal_ts_str, None));
    }

    // Within 5y non-drift window: `epoch_start_time = now` protects against pre-recovery replay
    // while `seal_timestamp` stays pinned at `prev.payload.timestamp` until 24h soak confirms.
    Ok((now_str, seal_ts_str, pending))
}

#[derive(serde::Serialize)]
struct SealedL2ProfileState<'a> {
    l2_send_intents: &'a std::collections::HashMap<String, crate::models::l2_intent::L2SendIntent>,
    l2_checkout_purchases:
        &'a std::collections::HashMap<String, crate::app_service::checkout::CheckoutPurchase>,
    l2_causal_outputs:
        &'a std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
    l2_anchor_manifests: &'a std::collections::BTreeMap<String, humoco_proto::AnchorManifest>,
    l2_anchor_nonces: &'a std::collections::BTreeMap<String, String>,
    l2_genesis_tickets: &'a std::collections::BTreeMap<String, Vec<humoco_proto::GenesisTicket>>,
    l2_root_mig_sigs: &'a std::collections::BTreeMap<String, String>,
    l2_lock_receipts: &'a std::collections::BTreeMap<String, Vec<humoco_proto::LockReceipt>>,
    l2_finalized_hops: &'a std::collections::BTreeMap<
        String,
        std::collections::BTreeMap<String, crate::models::profile::FinalizedHopEntry>,
    >,
}

impl SealService {
    /// Calculates the SHA3-256 state hash over the canonical JSON representation
    /// of `own_fingerprints`.
    pub fn calculate_state_hash(
        own_fingerprints: &crate::models::conflict::OwnFingerprints,
    ) -> Result<String, Error> {
        let canonical = to_canonical_json(own_fingerprints)?;
        Ok(get_hash(canonical.as_bytes()))
    }

    /// Calculates the SHA3-256 hash over canonical JSON of `known_fingerprints` (W8-#2).
    pub fn calculate_known_fingerprints_hash(
        known_fingerprints: &crate::models::conflict::KnownFingerprints,
    ) -> Result<String, Error> {
        let canonical = to_canonical_json(known_fingerprints)?;
        Ok(get_hash(canonical.as_bytes()))
    }

    /// Calculates the SHA3-256 hash over canonical JSON of sealed `proof_store` (W8-#2).
    pub fn calculate_proof_store_hash(
        proof_store: &crate::models::conflict::ProofStore,
    ) -> Result<String, Error> {
        let canonical = to_canonical_json(proof_store)?;
        Ok(get_hash(canonical.as_bytes()))
    }

    /// Calculates the SHA3-256 hash over canonical JSON of all 9 sealed `profile.l2_*` fields
    /// (W8-#2; strictly excludes non-sealed `gossip_cache` and `witness_proof_store` per Law 1).
    pub fn calculate_l2_profile_hash(
        profile: &crate::models::profile::UserProfile,
    ) -> Result<String, Error> {
        let view = SealedL2ProfileState {
            l2_send_intents: &profile.l2_send_intents,
            l2_checkout_purchases: &profile.l2_checkout_purchases,
            l2_causal_outputs: &profile.l2_causal_outputs,
            l2_anchor_manifests: &profile.l2_anchor_manifests,
            l2_anchor_nonces: &profile.l2_anchor_nonces,
            l2_genesis_tickets: &profile.l2_genesis_tickets,
            l2_root_mig_sigs: &profile.l2_root_mig_sigs,
            l2_lock_receipts: &profile.l2_lock_receipts,
            l2_finalized_hops: &profile.l2_finalized_hops,
        };
        let canonical = to_canonical_json(&view)?;
        Ok(get_hash(canonical.as_bytes()))
    }

    /// Calculates the comprehensive V2 Blake3 state hash (W8-#2) binding:
    /// `(epoch, tx_nonce, voucher_merkle_root_v2, own_fingerprints_hash,
    ///   known_fingerprints_hash, proof_store_hash, l2_profile_hash)`.
    pub fn calculate_comprehensive_state_hash(
        epoch: u64,
        tx_nonce: u64,
        voucher_merkle_root: &str,
        own_fingerprints_hash: &str,
        known_fingerprints_hash: &str,
        proof_store_hash: &str,
        l2_profile_hash: &str,
    ) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"HMC_WALLET_STATE_V2");
        hasher.update(&epoch.to_le_bytes());
        hasher.update(&tx_nonce.to_le_bytes());
        for part in [
            voucher_merkle_root,
            own_fingerprints_hash,
            known_fingerprints_hash,
            proof_store_hash,
            l2_profile_hash,
        ] {
            hasher.update(&(part.len() as u32).to_le_bytes());
            hasher.update(part.as_bytes());
        }
        hex::encode(hasher.finalize().as_bytes())
    }

    /// Computes the full V2 comprehensive state hash directly from an in-memory `Wallet`.
    pub fn calculate_wallet_state_hash(
        wallet: &Wallet,
        epoch: u64,
        tx_nonce: u64,
    ) -> Result<String, Error> {
        let merkle_root =
            crate::models::seal::calculate_voucher_merkle_root(&wallet.voucher_store.vouchers);
        let own_fp_hash = Self::calculate_state_hash(&wallet.own_fingerprints)?;
        let known_fp_hash = Self::calculate_known_fingerprints_hash(&wallet.known_fingerprints)?;
        let proof_store_hash = Self::calculate_proof_store_hash(&wallet.proof_store)?;
        let l2_profile_hash = Self::calculate_l2_profile_hash(&wallet.profile)?;
        Ok(Self::calculate_comprehensive_state_hash(
            epoch,
            tx_nonce,
            &merkle_root,
            &own_fp_hash,
            &known_fp_hash,
            &proof_store_hash,
            &l2_profile_hash,
        ))
    }

    fn wallet_comprehensive_state_hash(
        wallet: &Wallet,
        epoch: u64,
        tx_nonce: u64,
    ) -> Result<String, Error> {
        Self::calculate_wallet_state_hash(wallet, epoch, tx_nonce)
    }

    /// Single canonical raw-disk state verifier (W8-#2): loads sealed wallet files directly from
    /// disk (without running RAM expiration/protocol sweeps) and verifies their V2 comprehensive
    /// hash matches `seal.payload.state_hash`.
    pub(crate) fn verify_raw_disk_state_matches_seal(
        storage: &FileStorage,
        auth: &AuthMethod<'_>,
        seal: &WalletSeal,
    ) -> Result<(), Error> {
        let (profile, voucher_store, _) = storage.load_wallet(auth)?;
        let own_fingerprints = storage.load_own_fingerprints(auth)?;
        let known_fingerprints = storage.load_known_fingerprints(auth)?;
        let proof_store = storage.load_proofs(auth)?;
        let merkle_root =
            crate::models::seal::calculate_voucher_merkle_root(&voucher_store.vouchers);
        let own_fp_hash = Self::calculate_state_hash(&own_fingerprints)?;
        let known_fp_hash = Self::calculate_known_fingerprints_hash(&known_fingerprints)?;
        let proof_store_hash = Self::calculate_proof_store_hash(&proof_store)?;
        let l2_profile_hash = Self::calculate_l2_profile_hash(&profile)?;
        let comp_hash = Self::calculate_comprehensive_state_hash(
            seal.payload.epoch as u64,
            seal.payload.tx_nonce,
            &merkle_root,
            &own_fp_hash,
            &known_fp_hash,
            &proof_store_hash,
            &l2_profile_hash,
        );
        if seal.payload.state_hash != comp_hash {
            return Err(Error::StateRollbackDetected);
        }
        Ok(())
    }

    fn save_seal_and_optional_integrity(
        storage: &mut FileStorage,
        identity: &UserIdentity,
        auth: &AuthMethod<'_>,
        record: &LocalSealRecord,
        write_integrity: bool,
    ) -> Result<(), Error> {
        storage.save_seal(auth, record)?;
        if write_integrity {
            let item_hashes = storage.get_all_item_hashes()?;
            let integrity_record =
                StorageIntegrityRecord::create_record(identity, &record.seal, item_hashes)?;
            storage.save_integrity(&integrity_record)?;
        }
        Ok(())
    }

    /// Verifies that a freshly loaded wallet state is covered by the current
    /// cryptographic seal before it may be operated on.
    pub fn verify_state_matches_seal(
        storage: &FileStorage,
        auth: &AuthMethod<'_>,
        wallet: &Wallet,
    ) -> Result<(), Error> {
        let record = storage
            .load_seal(auth)?
            .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;

        let comp_hash = Self::wallet_comprehensive_state_hash(
            wallet,
            record.seal.payload.epoch as u64,
            record.seal.payload.tx_nonce,
        )?;

        if record.seal.payload.state_hash == comp_hash {
            return Ok(());
        }

        Err(Error::StateRollbackDetected)
    }

    /// Creates and persists the genesis `WalletSeal`, `LocalSealRecord`, and
    /// `StorageIntegrityRecord` for a newly initialized profile (`Fresh` or `SeedOnlyRecovery`).
    pub(crate) fn create_initial_seal(
        storage: &mut FileStorage,
        identity: &UserIdentity,
        auth: &AuthMethod<'_>,
        wallet: &Wallet,
        origin: ProfileCreationOrigin,
    ) -> Result<WalletSeal, Error> {
        let initial_epoch = match origin {
            ProfileCreationOrigin::Fresh => 0,
            ProfileCreationOrigin::SeedOnlyRecovery => 1,
            ProfileCreationOrigin::SeedRecoveryTakeover { min_epoch } => min_epoch.max(1),
        };
        let genesis_hash = Self::wallet_comprehensive_state_hash(wallet, initial_epoch as u64, 0)?;
        let initial_seal = WalletSeal::create_with_epoch_internal(
            &identity.user_id,
            identity,
            &genesis_hash,
            &wallet.local_instance_id,
            initial_epoch,
        )?;
        let record = LocalSealRecord {
            seal: initial_seal.clone(),
            sync_status: SyncStatus::PendingUpload,
            lock_reason: None,
            recent_seals: vec![initial_seal.clone()],
            pinned_backup_hashes: Vec::new(),
            pending_clock_advance: None,
        };
        Self::save_seal_and_optional_integrity(storage, identity, auth, &record, true)?;
        Ok(initial_seal)
    }

    /// Persists the `WalletSeal` and the `StorageIntegrityRecord` for the given wallet state.
    pub fn persist_seal_for_wallet_state(
        storage: &mut FileStorage,
        identity: &UserIdentity,
        auth: &AuthMethod<'_>,
        wallet: &Wallet,
    ) -> Result<WalletSeal, Error> {
        Self::persist_seal_for_wallet_state_with_policy(
            storage,
            identity,
            auth,
            wallet,
            SealTimestampPolicy::Normal,
        )
    }

    pub fn persist_seal_for_wallet_state_with_policy(
        storage: &mut FileStorage,
        identity: &UserIdentity,
        auth: &AuthMethod<'_>,
        wallet: &Wallet,
        policy: SealTimestampPolicy,
    ) -> Result<WalletSeal, Error> {
        let mut record = storage
            .load_seal(auth)?
            .ok_or(Error::App(crate::error::AppError::MissingLocalSeal))?;

        let next_epoch = record.seal.payload.epoch as u64;
        let next_nonce = record.seal.payload.tx_nonce.checked_add(1).ok_or_else(|| {
            crate::error::VoucherCoreError::Validation(
                crate::error::ValidationError::InvalidTransaction(
                    "Seal tx_nonce overflow: counter at u64::MAX, wallet requires recovery"
                        .to_string(),
                ),
            )
        })?;
        let comp_hash = Self::wallet_comprehensive_state_hash(wallet, next_epoch, next_nonce)?;

        let (timestamp_override, next_pending) = resolve_sequential_seal_timestamp(
            &record,
            wallet.is_clock_drift_detected(),
            policy,
            now_utc(),
        );
        let updated_seal = record.seal.update_with_timestamp_internal(
            identity,
            &comp_hash,
            &wallet.local_instance_id,
            timestamp_override.as_deref(),
        )?;

        if record.recent_seals.is_empty() {
            record.push_seal(record.seal.clone());
        }
        record.push_seal(updated_seal.clone());
        record.seal = updated_seal.clone();
        record.sync_status = SyncStatus::PendingUpload;
        record.pending_clock_advance = next_pending;

        Self::save_seal_and_optional_integrity(storage, identity, auth, &record, true)?;
        Ok(updated_seal)
    }

    /// Persists an epoch-incremented recovery/handover/rollback seal using Law-4 bounds (#6).
    pub(crate) fn persist_recovered_epoch_seal(
        storage: &mut FileStorage,
        identity: &UserIdentity,
        auth: &AuthMethod<'_>,
        wallet: &Wallet,
        params: EpochRecoveryParams<'_>,
    ) -> Result<WalletSeal, Error> {
        let base_epoch: u32 = match params.previous_seal {
            Some(prev) => prev.payload.epoch.checked_add(1).ok_or_else(|| {
                Error::Storage(crate::StorageError::IntegrityViolation(
                    "WalletSeal epoch overflow during recovery".to_string(),
                ))
            })?,
            None => 1,
        };
        let next_epoch_u32 = match params.min_next_epoch {
            Some(min_ep) => base_epoch.max(min_ep),
            None => base_epoch,
        };
        let next_epoch = u64::from(next_epoch_u32);
        let comp_hash =
            Self::wallet_comprehensive_state_hash(wallet, next_epoch, params.initial_tx_nonce)?;
        let (epoch_start_time, seal_timestamp, pending_clock_advance) =
            resolve_recovered_epoch_timestamps(
                params.previous_seal,
                wallet.is_clock_drift_detected(),
                now_utc(),
            )?;

        let recovered_seal = if params.reset_chain_root {
            WalletSeal::create_takeover_epoch_with_timestamps_internal(
                next_epoch_u32,
                &identity.user_id,
                identity,
                &comp_hash,
                &wallet.local_instance_id,
                params.initial_tx_nonce,
                &epoch_start_time,
                &seal_timestamp,
            )?
        } else {
            WalletSeal::recover_epoch_with_timestamps_internal(
                params.previous_seal,
                &identity.user_id,
                identity,
                &comp_hash,
                &wallet.local_instance_id,
                params.initial_tx_nonce,
                &epoch_start_time,
                &seal_timestamp,
            )?
        };

        let mut new_record = LocalSealRecord {
            seal: recovered_seal.clone(),
            sync_status: SyncStatus::PendingUpload,
            lock_reason: None,
            recent_seals: if params.reset_chain_root {
                vec![recovered_seal.clone()]
            } else {
                params.recent_seals
            },
            pinned_backup_hashes: Vec::new(),
            pending_clock_advance,
        };
        for hash in params.pinned_backup_hashes {
            new_record.pin_backup_hash(hash);
        }
        if !params.reset_chain_root
            && new_record.recent_seals.is_empty()
            && let Some(prev) = params.previous_seal
        {
            new_record.push_seal(prev.clone());
        }
        new_record.push_seal(recovered_seal.clone());

        Self::save_seal_and_optional_integrity(
            storage,
            identity,
            auth,
            &new_record,
            params.write_integrity,
        )?;
        Ok(recovered_seal)
    }
}
