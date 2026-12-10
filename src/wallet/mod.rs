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
                    || now > seal_ts + chrono::Duration::days(MAX_FORWARD_CLOCK_DRIFT_DAYS)
            })
    }

    pub(crate) fn adopt_committed_seal(&mut self, seal: &crate::models::seal::WalletSeal) {
        if self.is_clock_drift_detected() {
            self.clock_drift_detected = true;
        } else {
            self.last_seal_timestamp =
                chrono::DateTime::parse_from_rfc3339(&seal.payload.timestamp)
                    .ok()
                    .map(|dt| dt.with_timezone(&chrono::Utc));
        }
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

    /// Checks whether any of the 6 Law-1/proof stores (`own_fingerprints`, `local_history`,
    /// `gossip_cache.foreign_traces`, `gossip_cache.proven_live_pairs`, `proof_store`,
    /// `witness_proof_store`) contain cryptographically verified own-ephemeral spend evidence
    /// (`t_type != "init"`, matching `is_test`) for `voucher`'s current outgoing tip.
    pub(crate) fn find_verified_own_spend_fingerprint(
        &self,
        voucher: &crate::models::voucher::Voucher,
        identity: &crate::models::profile::UserIdentity,
    ) -> Result<
        Option<(String, crate::models::conflict::TransactionFingerprint)>,
        crate::error::VoucherCoreError,
    > {
        let last_tx = voucher.transactions.last().ok_or(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ))?;
        let ephem_key = self.rederive_secret_seed(voucher, identity)?;
        let ephem_pub_str = bs58::encode(ephem_key.verifying_key().to_bytes()).into_string();
        let ds_tag = crate::services::crypto::get_ds_tag(&last_tx.t_id, &ephem_pub_str)?;
        let is_test = voucher.non_redeemable_test_voucher;
        if let Some(own_fp) = self.own_fingerprints.history.get(&ds_tag).and_then(|v| {
            v.iter().find(|fp| {
                !crate::services::conflict_manager::is_init_fingerprint(fp)
                    && fp.non_redeemable_test_voucher == is_test
                    && fp.sender_ephemeral_pub == ephem_pub_str
            })
        }) {
            return Ok(Some((ds_tag, own_fp.clone())));
        }
        let matching = self
            .known_fingerprints
            .local_history
            .get(&ds_tag)
            .into_iter()
            .flatten()
            .chain(self.gossip_cache.foreign_traces.iter())
            .chain(
                self.gossip_cache
                    .proven_live_pairs
                    .iter()
                    .flat_map(|pair| pair.iter()),
            )
            .chain(
                self.proof_store
                    .proofs
                    .values()
                    .flat_map(|entry| entry.proof.fingerprints.iter()),
            )
            .chain(
                self.witness_proof_store
                    .entries
                    .iter()
                    .flat_map(|proof| proof.fingerprints.iter()),
            )
            .find(|fp| {
                !crate::services::conflict_manager::is_init_fingerprint(fp)
                    && fp.non_redeemable_test_voucher == is_test
                    && fp.ds_tag == ds_tag
                    && fp.sender_ephemeral_pub == ephem_pub_str
                    && crate::services::conflict_manager::verify_fingerprint_signature(fp)
            });
        Ok(matching.cloned().map(|fp| (ds_tag, fp)))
    }

    /// Convenience wrapper over [`Self::find_verified_own_spend_fingerprint`] returning `(ds_tag, t_id)`.
    pub(crate) fn find_verified_own_spend_evidence(
        &self,
        voucher: &crate::models::voucher::Voucher,
        identity: &crate::models::profile::UserIdentity,
    ) -> Result<Option<(String, String)>, crate::error::VoucherCoreError> {
        Ok(self
            .find_verified_own_spend_fingerprint(voucher, identity)?
            .map(|(ds_tag, fp)| (ds_tag, fp.t_id)))
    }

    /// Promotes a verified own-spend fingerprint into sealed `own_fingerprints.history` and
    /// `known_fingerprints.local_history`, clamping `deletable_at >= min_valid_until` (#3/#5).
    pub(crate) fn record_promoted_own_spend(
        &mut self,
        mut fp: crate::models::conflict::TransactionFingerprint,
        min_valid_until: Option<&str>,
    ) {
        if let Some(min_vu) = min_valid_until
            && let Some(min_ms) = crate::services::utils::parse_timestamp_ms(min_vu).ok()
        {
            let fp_ms = crate::services::utils::parse_timestamp_ms(&fp.deletable_at).ok();
            if fp_ms.is_none_or(|ms| ms < min_ms) {
                fp.deletable_at = min_vu.to_string();
            }
        }
        let known_entry = self
            .known_fingerprints
            .local_history
            .entry(fp.ds_tag.clone())
            .or_default();
        if !known_entry
            .iter()
            .any(|e| crate::services::conflict_manager::same_spend_evidence(e, &fp))
        {
            known_entry.push(fp.clone());
        }
        crate::services::conflict_manager::sort_and_dedup_fingerprints(known_entry);

        let own_entry = self
            .own_fingerprints
            .history
            .entry(fp.ds_tag.clone())
            .or_default();
        if !own_entry
            .iter()
            .any(|e| crate::services::conflict_manager::same_spend_evidence(e, &fp))
        {
            own_entry.push(fp);
        }
        crate::services::conflict_manager::sort_and_dedup_fingerprints(own_entry);
    }

    /// Scans local vouchers against all 6 evidence stores, promoting verified own spends into
    /// sealed `own_fingerprints` and archiving stale `Active`/`PendingReconciliation` vouchers
    /// while preserving `Quarantined` status (#3/#5).
    pub(crate) fn promote_verified_own_spends_from_caches(
        &mut self,
        identity: &crate::models::profile::UserIdentity,
    ) {
        let candidates: Vec<(
            String,
            crate::models::conflict::TransactionFingerprint,
            String,
            bool,
        )> = self
            .voucher_store
            .vouchers
            .iter()
            .filter(|(_, inst)| {
                !matches!(
                    inst.status,
                    crate::wallet::instance::VoucherStatus::Endorsed { .. }
                )
            })
            .filter_map(|(local_id, inst)| {
                let (_, fp) = self
                    .find_verified_own_spend_fingerprint(&inst.voucher, identity)
                    .ok()
                    .flatten()?;
                let should_archive = matches!(
                    inst.status,
                    crate::wallet::instance::VoucherStatus::Active
                        | crate::wallet::instance::VoucherStatus::PendingReconciliation { .. }
                );
                Some((
                    local_id.clone(),
                    fp,
                    inst.voucher.valid_until.clone(),
                    should_archive,
                ))
            })
            .collect();

        for (local_id, fp, valid_until, should_archive) in candidates {
            self.record_promoted_own_spend(fp, Some(&valid_until));
            if should_archive {
                self.update_voucher_status(
                    &local_id,
                    crate::wallet::instance::VoucherStatus::Archived,
                );
            }
        }
    }

    /// Identity-less Law-1 self-spend promotion used when `import_proof_with_priority_inner`
    /// receives a self-offender proof with `local_identity == None` whose SST-V5 trap extraction
    /// cryptographically proved ownership under `self.profile.user_id`.
    pub(crate) fn promote_verified_own_spends_without_identity(
        &mut self,
        verified_own_fps: &[crate::models::conflict::TransactionFingerprint],
    ) {
        for fp in verified_own_fps {
            let mut max_valid_until: Option<(u64, String)> = None;
            let mut to_archive: Vec<String> = Vec::new();
            for (local_id, inst) in &self.voucher_store.vouchers {
                if matches!(
                    inst.status,
                    crate::wallet::instance::VoucherStatus::Endorsed { .. }
                ) || inst.voucher.non_redeemable_test_voucher != fp.non_redeemable_test_voucher
                {
                    continue;
                }
                let Some(last_tx) = inst.voucher.transactions.last() else {
                    continue;
                };
                if crate::services::crypto::get_ds_tag(&last_tx.t_id, &fp.sender_ephemeral_pub)
                    .is_ok_and(|ds| ds == fp.ds_tag)
                {
                    if let Ok(vu_ms) =
                        crate::services::utils::parse_timestamp_ms(&inst.voucher.valid_until)
                        && max_valid_until
                            .as_ref()
                            .is_none_or(|(curr_ms, _)| vu_ms > *curr_ms)
                    {
                        max_valid_until = Some((vu_ms, inst.voucher.valid_until.clone()));
                    }
                    if matches!(
                        inst.status,
                        crate::wallet::instance::VoucherStatus::Active
                            | crate::wallet::instance::VoucherStatus::PendingReconciliation { .. }
                    ) {
                        to_archive.push(local_id.clone());
                    }
                }
            }
            self.record_promoted_own_spend(
                fp.clone(),
                max_valid_until.as_ref().map(|(_, s)| s.as_str()),
            );
            for local_id in to_archive {
                self.update_voucher_status(
                    &local_id,
                    crate::wallet::instance::VoucherStatus::Archived,
                );
            }
        }
    }
}

pub(crate) mod l2_intents;
