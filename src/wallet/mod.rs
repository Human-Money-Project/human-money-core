//! # src/wallet/mod.rs
//!
//! Defines the `Wallet` facade, the central management structure for a
//! user profile. It encapsulates the in-memory state (`UserProfile`, `VoucherStore`)
//! and orchestrates interactions with a `Storage` backend and the
//! cryptographic operations of the `UserIdentity`.

// Declares the `instance` module as a public part of the `wallet` module.
pub mod coin_selection;
mod conflicts;
pub mod instance;
mod lifecycle;
mod queries;
pub mod reconciliation;
pub(crate) mod transactions;
pub mod types;

// in src/wallet/mod.rs
// ...
#[cfg(test)]
mod reputation_tests;
#[cfg(test)]
mod tests;

// NEW: Export all public types from the types module
pub use lifecycle::MAX_PENDING_EVENTS;
pub use types::*;

pub(crate) use crate::wallet::types::format_bff_name;
pub use queries::SpendabilityEvaluation;

/// Maximum forward jump relative to `WalletSeal.payload.timestamp` treated as normal elapsed time
/// rather than a system clock jump (5 years).
pub(crate) const MAX_FORWARD_CLOCK_DRIFT_DAYS: i64 = 365 * 5;
pub use transactions::{L2TransferMode, SignatureAttachPolicy};

use crate::models::conflict::{
    KnownFingerprints, OfflineGossipCache, OwnFingerprints, ProofStore, WitnessProofStore,
};
use crate::models::profile::{BundleMetadataStore, UserProfile, VoucherStore};

// ALL STRUCT DEFINITIONS WERE MOVED TO src/wallet/types.rs.

/// The central management structure for a user wallet.
/// Holds the in-memory state and interacts with the storage system.
#[derive(Clone)]
pub struct Wallet {
    /// Public profile data and transaction history.
    pub profile: UserProfile,
    /// The user's voucher holdings.
    pub voucher_store: VoucherStore,
    /// History of transaction metadata.
    pub bundle_meta_store: BundleMetadataStore,
    /// Storage for locally witnessed voucher transaction fingerprints (Sealed).
    pub known_fingerprints: KnownFingerprints,
    /// The critical, persistent history of own **sent** transactions (Sealed).
    pub own_fingerprints: OwnFingerprints,
    /// Sealed storage for own Victim proofs, user-imported proofs, and manual `local_override` decisions.
    pub proof_store: ProofStore,
    /// Single-pot offline gossip cache (`StorageTier::Cache` — never Sealed or backed up).
    pub gossip_cache: OfflineGossipCache,
    /// Strictly separated foreign SST-V5 witness proof store (`StorageTier::DeviceState`, max 100, 1/offender).
    pub witness_proof_store: WitnessProofStore,
    /// Unique ID of the local device for clone protection.
    pub local_instance_id: String,
    /// In-RAM events that have not yet been persistently flushed to disk.
    /// Saved atomically and cleared during `Wallet::save`.
    pub pending_events: Vec<crate::models::wallet_event::WalletEvent>,
    /// The generation counter read during loading.
    /// Checked against disk during save().
    pub(crate) loaded_generation: u64,
    /// True when an expiration or protocol-epoch sweep during `Wallet::load`
    /// mutated in-memory voucher statuses that still need persisting to disk.
    pub(crate) needs_lifecycle_persist: bool,
    /// True when `Wallet::load` detected plausible system clock drift against `WalletSeal`.
    pub(crate) clock_drift_detected: bool,
    /// UTC timestamp of the last verified `WalletSeal` loaded or persisted for this wallet.
    /// Used as conservative upper bound (`min(now, last_seal_timestamp)`) during storage cleanup
    /// so arbitrary forward clock jumps can never prematurely purge histories or proofs (`#11`).
    pub(crate) last_seal_timestamp: Option<chrono::DateTime<chrono::Utc>>,
}

impl Wallet {
    /// Returns `true` when plausible system clock drift against the local `WalletSeal` was detected
    /// (including a live mid-session backward jump behind `last_seal_timestamp` or a forward jump
    /// exceeding `MAX_FORWARD_CLOCK_DRIFT_DAYS`).
    pub fn is_clock_drift_detected(&self) -> bool {
        self.clock_drift_detected
            || self.last_seal_timestamp.is_some_and(|seal_ts| {
                let now = crate::services::utils::now_utc();
                now < seal_ts
                    || now
                        > seal_ts + chrono::Duration::days(MAX_FORWARD_CLOCK_DRIFT_DAYS)
            })
    }
    // Wallet methods are organized across focused submodules:
    // - `lifecycle`: wallet creation, loading, persistence, password changes, voucher creation
    // - `transactions`: transfer execution, bundle processing, guarantor claims, detached signatures
    // - `reconciliation`: Tier-2 Sync Lock state and historical hop reconciliation
    // - `conflicts`: double-spend proof storage, offline conflict resolution, 30/70 gossip
    // - `queries`: read-only balance, summary, and search helpers

    /// Purges uncompleted local L2 intents/purchases during recovery or rollback
    /// reconciliation so superseded outbound intents cannot replay.
    pub(crate) fn clear_pending_l2_recovery_state(&mut self) {
        self.profile.l2_send_intents.clear();
        self.profile
            .l2_checkout_purchases
            .retain(|_, p| p.completed);
    }

    /// Moves restorable vouchers to `PendingReconciliation` and purges uncompleted local L2
    /// intents/purchases during recovery/restore so superseded outbound intents cannot replay.
    pub(crate) fn prepare_for_recovery_restore(&mut self) -> Vec<String> {
        let mut voucher_ids_to_check = Vec::new();
        for (id, instance) in &mut self.voucher_store.vouchers {
            if let Some(restore_status) =
                crate::wallet::instance::PendingRestoreStatus::from_restorable_status(
                    &instance.status,
                )
            {
                let has_l2_anchor = instance.voucher.layer2_anchor.is_some();
                instance.status = crate::wallet::instance::VoucherStatus::PendingReconciliation {
                    has_l2_anchor,
                    restore_status,
                };
                if has_l2_anchor {
                    voucher_ids_to_check.push(id.clone());
                }
            } else if matches!(
                instance.status,
                crate::wallet::instance::VoucherStatus::PendingReconciliation {
                    has_l2_anchor: true,
                    ..
                }
            ) {
                voucher_ids_to_check.push(id.clone());
            }
        }
        self.clear_pending_l2_recovery_state();
        voucher_ids_to_check
    }

    /// Checks whether `own_fingerprints`, `local_history`, or `gossip_cache.foreign_traces` contain
    /// cryptographically verified own-ephemeral spend evidence (`t_type != "init"`, matching `is_test`)
    /// for `voucher`'s current outgoing tip. Returns `Some((ds_tag, successor_t_id))` if found.
    pub(crate) fn find_verified_own_spend_evidence(
        &self,
        voucher: &crate::models::voucher::Voucher,
        identity: &crate::models::profile::UserIdentity,
    ) -> Result<Option<(String, String)>, crate::error::VoucherCoreError> {
        let last_tx = voucher.transactions.last().ok_or(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ))?;
        let ephem_key = self.rederive_secret_seed(voucher, identity)?;
        let ephem_pub_str = bs58::encode(ephem_key.verifying_key().to_bytes()).into_string();
        let ds_tag = crate::services::crypto::get_ds_tag(&last_tx.t_id, &ephem_pub_str)?;
        let is_test = voucher.non_redeemable_test_voucher;
        if let Some(own_fp) = self
            .own_fingerprints
            .history
            .get(&ds_tag)
            .and_then(|v| {
                v.iter().find(|fp| {
                    fp.non_redeemable_test_voucher == is_test
                        && fp.sender_ephemeral_pub == ephem_pub_str
                })
            })
        {
            return Ok(Some((ds_tag, own_fp.t_id.clone())));
        }
        let matching = self
            .known_fingerprints
            .local_history
            .get(&ds_tag)
            .into_iter()
            .flatten()
            .chain(self.gossip_cache.foreign_traces.iter())
            .find(|fp| {
                !crate::services::conflict_manager::is_init_fingerprint(fp)
                    && fp.non_redeemable_test_voucher == is_test
                    && fp.ds_tag == ds_tag
                    && fp.sender_ephemeral_pub == ephem_pub_str
                    && crate::services::conflict_manager::verify_fingerprint_signature(fp)
            });
        Ok(matching.map(|fp| (ds_tag, fp.t_id.clone())))
    }
}

mod l2_intents;
