//! # src/wallet/conflicts/maintenance.rs
//!
//! Storage maintenance, cleanup and helper utilities for fingerprint management.

use super::super::Wallet;
use super::super::types::CleanupReport;
use crate::archive::FileVoucherArchive;
use crate::error::VoucherCoreError;
use crate::models::conflict::TransactionFingerprint;
use crate::models::profile::TransactionDirection;
use crate::services::conflict_manager;
use crate::wallet::instance::VoucherStatus;
use chrono::{DateTime, Duration, Utc};

/// Age after which completed (`Archived`) vouchers are offloaded from the hot wallet into cold storage.
pub const HOT_ARCHIVE_RETENTION_DAYS: i64 = 30;
/// 75% of the 16 MiB sealed budget; triggers immediate offload of `Archived` vouchers.
pub const HOT_SCOPE_HIGH_WATERMARK_BYTES: usize = 12 * 1024 * 1024;

impl Wallet {
    pub(crate) fn collect_protected_local_history_tids(&self) -> std::collections::HashSet<String> {
        let mut protected = std::collections::HashSet::new();
        for inst in self.voucher_store.vouchers.values() {
            if matches!(
                inst.status,
                VoucherStatus::Quarantined { .. } | VoucherStatus::PendingReconciliation { .. }
            ) {
                for tx in &inst.voucher.transactions {
                    protected.insert(tx.t_id.clone());
                }
            } else {
                if let Some(init) = inst.voucher.transactions.first() {
                    protected.insert(init.t_id.clone());
                }
                if let Some(tip) = inst.voucher.transactions.last() {
                    protected.insert(tip.t_id.clone());
                }
            }
        }
        for intent in self
            .profile
            .l2_send_intents
            .values()
            .filter(|i| i.terminal_resolution.is_none())
        {
            for entry in &intent.entries {
                protected.insert(bs58::encode(entry.child_lock).into_string());
            }
        }
        protected
    }
    /// Returns the conservative UTC timestamp for storage/cache purging (`#11`).
    ///
    /// Returns `None` (fail-closed, zero deletions) whenever clock drift was already detected
    /// or the system clock moved backward behind `last_seal_timestamp`. Otherwise returns
    /// `min(now, last_seal_timestamp)` so an arbitrary forward clock jump before a regular
    /// wallet commit can never prematurely purge histories, proofs, or manifests.
    pub(crate) fn conservative_cleanup_now(&mut self) -> Option<DateTime<Utc>> {
        if self.is_clock_drift_detected() {
            self.clock_drift_detected = true;
            log::warn!(
                "System clock drift detected during cleanup (seal ts: {:?}, current ts: {}); skipping purge",
                self.last_seal_timestamp.map(|dt| dt.to_rfc3339()),
                crate::services::utils::now_utc().to_rfc3339()
            );
            return None;
        }
        let now = crate::services::utils::now_utc();
        if let Some(seal_ts) = self.last_seal_timestamp {
            return Some(now.min(seal_ts));
        }
        Some(now)
    }

    pub(crate) fn conservative_cleanup_now_ms(&mut self) -> Option<u64> {
        self.conservative_cleanup_now()
            .and_then(|dt| u64::try_from(dt.timestamp_millis()).ok())
    }

    /// Monotonic UTC floor (`max(now_utc(), last_seal_timestamp)`) for assigning
    /// retention deadlines and 404 retention cutoffs so a temporary backward RTC jump
    /// cannot backdate proofs or spoof server GC cutoffs (#11, #12).
    pub(crate) fn monotonic_guard_now(&self) -> DateTime<Utc> {
        let now = crate::services::utils::now_utc();
        self.last_seal_timestamp.map_or(now, |seal| now.max(seal))
    }

    pub(crate) fn monotonic_guard_now_ms(&self) -> u64 {
        let now = self.monotonic_guard_now();
        u64::try_from(now.timestamp_millis()).unwrap_or(0)
    }

    /// Removes expired/invalid traces from the discardable offline gossip cache.
    pub fn cleanup_expired_fingerprints(&mut self) -> usize {
        let Some(now) = self.conservative_cleanup_now() else {
            return 0;
        };
        conflict_manager::cleanup_gossip_cache(&mut self.gossip_cache, &now)
    }

    /// Performs complete storage cleanup for gossip cache, histories, archive data, and L2 sidecars.
    pub fn run_storage_cleanup(
        &mut self,
        max_fingerprints_override: Option<usize>,
        archive_grace_period_years: i64,
    ) -> Result<CleanupReport, VoucherCoreError> {
        self.run_storage_cleanup_with_archive(
            max_fingerprints_override,
            archive_grace_period_years,
            None,
            None,
        )
    }

    /// Performs storage cleanup including optional hot-to-cold `FileVoucherArchive` offloading.
    pub fn run_storage_cleanup_with_archive(
        &mut self,
        _max_fingerprints_override: Option<usize>,
        archive_grace_period_years: i64,
        archive: Option<&FileVoucherArchive>,
        hot_scope_bytes: Option<usize>,
    ) -> Result<CleanupReport, VoucherCoreError> {
        let mut report = CleanupReport::default();
        let Some(now) = self.conservative_cleanup_now() else {
            return Ok(report);
        };

        // --- Phase 1: Prune expired/invalid entries in discardable OfflineGossipCache ---
        report.expired_fingerprints_removed =
            conflict_manager::cleanup_gossip_cache(&mut self.gossip_cache, &now);

        // (Legacy Phase 2 limit-based foreign_fingerprints eviction removed under Law 1.)
        // --- Phase 3: Archive cleanup ---
        let grace_days = archive_grace_period_years.max(0).saturating_mul(365);
        let grace_period = Duration::try_days(grace_days).unwrap_or(Duration::MAX);
        let mut archived_removed = 0;

        // 1. Clean up expired sealed histories
        archived_removed += conflict_manager::cleanup_expired_histories(
            &mut self.own_fingerprints,
            &mut self.known_fingerprints,
            &now,
            &grace_period,
        );

        let protected_tids = self.collect_protected_local_history_tids();
        report.limit_based_fingerprints_removed += conflict_manager::enforce_local_history_cap(
            &mut self.known_fingerprints,
            &self.own_fingerprints,
            &protected_tids,
            conflict_manager::MAX_LOCAL_HISTORY_FINGERPRINTS,
        );

        // 2. Clean up voucher instances in archive (preserving Archived parents/change referenced by
        // unresolved L2 send intents, #15b).
        let unresolved_intent_lids: std::collections::HashSet<String> = self
            .profile
            .l2_send_intents
            .values()
            .filter(|intent| intent.terminal_resolution.is_none())
            .flat_map(|intent| {
                std::iter::once(intent.local_instance_id.as_str())
                    .chain(intent.created_change_local_id.as_deref())
            })
            .map(str::to_string)
            .collect();
        let unresolved_intent_tids: std::collections::HashSet<String> = self
            .profile
            .l2_send_intents
            .values()
            .filter(|intent| intent.terminal_resolution.is_none())
            .flat_map(|intent| {
                intent
                    .entries
                    .iter()
                    .map(|e| bs58::encode(e.child_lock).into_string())
            })
            .collect();
        let over_hot_watermark =
            hot_scope_bytes.is_some_and(|bytes| bytes > HOT_SCOPE_HIGH_WATERMARK_BYTES);
        let hot_archive_cutoff = now - Duration::days(HOT_ARCHIVE_RETENTION_DAYS);
        let before_vouchers = self.voucher_store.vouchers.len();
        self.voucher_store.vouchers.retain(|_, instance| {
            if !matches!(instance.status, VoucherStatus::Archived) {
                return true;
            }
            if unresolved_intent_lids.contains(instance.local_instance_id.as_str())
                || instance
                    .voucher
                    .transactions
                    .iter()
                    .any(|tx| unresolved_intent_tids.contains(&tx.t_id))
            {
                return true;
            }
            let expired_past_grace =
                if let Ok(rounded_eom) = crate::services::conflict_manager::end_of_month_rfc3339(
                    &instance.voucher.valid_until,
                ) && let Ok(valid_until) = DateTime::parse_from_rfc3339(&rounded_eom)
                {
                    valid_until
                        .with_timezone(&Utc)
                        .checked_add_signed(grace_period)
                        .is_some_and(|purge_date| now >= purge_date)
                } else {
                    false
                };
            if expired_past_grace {
                return false;
            }
            if let Some(arch) = archive {
                let older_than_hot_retention = instance
                    .voucher
                    .transactions
                    .last()
                    .and_then(|tx| DateTime::parse_from_rfc3339(&tx.t_time).ok())
                    .is_some_and(|dt| dt.with_timezone(&Utc) <= hot_archive_cutoff);
                if (over_hot_watermark || older_than_hot_retention)
                    && arch.archive_voucher_state(&instance.voucher).is_ok()
                {
                    return false;
                }
            }
            true
        });
        archived_removed += before_vouchers - self.voucher_store.vouchers.len();
        if let Some(arch) = archive
            && let Err(err) = arch.purge_expired(now, grace_period)
        {
            log::warn!("Cold archive expired-voucher purge failed: {}", err);
        }

        // 2b. Prune Sent bundle headers after 30 days and Received headers after max_valid_until + grace.
        let before_bundle_meta = self.bundle_meta_store.history.len();
        self.bundle_meta_store
            .history
            .retain(|_, header| match header.direction {
                TransactionDirection::Sent => DateTime::parse_from_rfc3339(&header.timestamp)
                    .ok()
                    .map(|dt| dt.with_timezone(&Utc))
                    .is_none_or(|ts| ts > hot_archive_cutoff),
                TransactionDirection::Received => header
                    .max_valid_until
                    .as_deref()
                    .and_then(|vu| conflict_manager::end_of_month_rfc3339(vu).ok())
                    .and_then(|eom| DateTime::parse_from_rfc3339(&eom).ok())
                    .and_then(|dt| dt.with_timezone(&Utc).checked_add_signed(grace_period))
                    .is_none_or(|purge_date| now < purge_date),
            });
        archived_removed += before_bundle_meta - self.bundle_meta_store.history.len();

        // 3. Clean up old double-spend proofs (preserving manual `local_override` and proofs
        // still referenced by any unpruned `Quarantined` voucher in `voucher_store`).
        let quarantined: Vec<(&crate::models::voucher::Voucher, Option<&str>)> = self
            .voucher_store
            .vouchers
            .values()
            .filter_map(|inst| match &inst.status {
                VoucherStatus::Quarantined { conflict_tx_id, .. } => {
                    Some((&inst.voucher, conflict_tx_id.as_deref()))
                }
                _ => None,
            })
            .collect();
        let before_proofs = self.proof_store.proofs.len();
        self.proof_store.proofs.retain(|_, entry| {
            if entry.local_override {
                return true;
            }
            if quarantined.iter().any(|(v, ctx_id)| {
                ctx_id.is_some_and(|tid| {
                    entry
                        .proof
                        .conflicting_transactions
                        .iter()
                        .any(|t| t.t_id == tid)
                }) || v.transactions.iter().any(|tx| {
                    conflict_manager::tx_matches_proof_fork(
                        tx,
                        v.non_redeemable_test_voucher,
                        &entry.proof,
                    )
                })
            }) {
                return true;
            }
            let retention_ts = DateTime::parse_from_rfc3339(&entry.proof.deletable_at)
                .map(|dt| dt.with_timezone(&Utc))
                .ok()
                .or_else(|| {
                    DateTime::parse_from_rfc3339(&entry.proof.report_timestamp)
                        .ok()
                        .and_then(|dt| {
                            dt.with_timezone(&Utc)
                                .checked_add_signed(chrono::Duration::days(
                                    crate::services::conflict_manager::proof_retention_floor_days(
                                        &entry.proof.offender_id,
                                    ),
                                ))
                        })
                });
            match retention_ts {
                None => false,
                Some(ts) => match ts.checked_add_signed(grace_period) {
                    Some(purge_date) => now < purge_date,
                    None => true,
                },
            }
        });
        archived_removed += before_proofs - self.proof_store.proofs.len();

        // 3b. Clean up expired foreign witness proofs in DeviceState store (non-sealed tier)
        let before_witness = self.witness_proof_store.entries.len();
        self.witness_proof_store.entries.retain(|proof| {
            DateTime::parse_from_rfc3339(&proof.deletable_at)
                .map(|dt| dt.with_timezone(&Utc))
                .ok()
                .and_then(|ts| ts.checked_add_signed(grace_period))
                .is_none_or(|purge_date| now < purge_date)
        });
        report.expired_witness_proofs_removed =
            before_witness - self.witness_proof_store.entries.len();

        // --- Phase 4: Prune expired/unreferenced L2 profile sidecars (#7) ---
        const MAX_CACHED_ANCHOR_MANIFESTS: usize = 256;
        let now_ms = u64::try_from(now.timestamp_millis().max(0)).unwrap_or(0);
        let now_secs = now_ms / 1000;

        let before_purchases = self.profile.l2_checkout_purchases.len();
        self.profile.prune_expired_checkout_purchases(now_ms);
        self.profile.l2_checkout_purchases.retain(|_, purchase| {
            !purchase.completed
                || purchase
                    .imported_local_instance_ids
                    .iter()
                    .any(|lid| self.voucher_store.vouchers.contains_key(lid))
        });
        archived_removed += before_purchases - self.profile.l2_checkout_purchases.len();

        let mut live_anchors: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut live_init_t_ids: std::collections::HashSet<String> =
            std::collections::HashSet::new();
        let mut live_t_ids: std::collections::HashSet<String> = std::collections::HashSet::new();

        for inst in self.voucher_store.vouchers.values() {
            if matches!(inst.status, VoucherStatus::Archived)
                && !unresolved_intent_lids.contains(inst.local_instance_id.as_str())
                && !inst
                    .voucher
                    .transactions
                    .iter()
                    .any(|tx| unresolved_intent_tids.contains(&tx.t_id))
            {
                continue;
            }
            if let Some(a) = &inst.voucher.layer2_anchor {
                live_anchors.insert(hex::encode(a));
            }
            if let Some(init) = inst.voucher.transactions.first() {
                live_init_t_ids.insert(init.t_id.clone());
            }
            for tx in &inst.voucher.transactions {
                live_t_ids.insert(tx.t_id.clone());
            }
        }
        for intent in self.profile.l2_send_intents.values() {
            live_anchors.insert(hex::encode(intent.anchor_id));
            for entry in &intent.entries {
                let tid = bs58::encode(entry.child_lock).into_string();
                if entry.depth == 0 {
                    live_init_t_ids.insert(tid.clone());
                }
                live_t_ids.insert(tid);
            }
        }
        for purchase in self.profile.l2_checkout_purchases.values() {
            for ctx in purchase.contexts.iter().flatten() {
                live_anchors.insert(hex::encode(ctx.anchor_id));
            }
        }

        let before_manifests = self.profile.l2_anchor_manifests.len();
        self.profile
            .l2_anchor_manifests
            .retain(|anchor_hex, manifest| {
                live_anchors.contains(anchor_hex)
                    || !humoco_proto::bucket_purge_after_secs(manifest.retain_until_quarter)
                        .is_ok_and(|purge_secs| now_secs >= purge_secs)
            });
        while self.profile.l2_anchor_manifests.len() > MAX_CACHED_ANCHOR_MANIFESTS {
            let Some(evict_key) = self
                .profile
                .l2_anchor_manifests
                .iter()
                .filter(|(k, _)| !live_anchors.contains(*k))
                .min_by(|(ka, ma), (kb, mb)| {
                    ma.issued_at_ms
                        .min(now_ms)
                        .cmp(&mb.issued_at_ms.min(now_ms))
                        .then_with(|| ka.cmp(kb))
                })
                .map(|(k, _)| k.clone())
            else {
                break;
            };
            self.profile.l2_anchor_manifests.remove(&evict_key);
        }
        archived_removed += before_manifests - self.profile.l2_anchor_manifests.len();

        let before_nonces = self.profile.l2_anchor_nonces.len();
        self.profile.l2_anchor_nonces.retain(|anchor_hex, _| {
            live_anchors.contains(anchor_hex)
                || self.profile.l2_anchor_manifests.contains_key(anchor_hex)
        });
        archived_removed += before_nonces - self.profile.l2_anchor_nonces.len();

        let before_tickets = self.profile.l2_genesis_tickets.len();
        self.profile.l2_genesis_tickets.retain(|anchor_hex, _| {
            live_anchors.contains(anchor_hex)
                || self.profile.l2_anchor_manifests.contains_key(anchor_hex)
        });
        archived_removed += before_tickets - self.profile.l2_genesis_tickets.len();

        let before_sigs = self.profile.l2_root_mig_sigs.len();
        self.profile
            .l2_root_mig_sigs
            .retain(|init_tid, _| live_init_t_ids.contains(init_tid));
        archived_removed += before_sigs - self.profile.l2_root_mig_sigs.len();

        let before_receipts = self.profile.l2_lock_receipts.len();
        self.profile
            .l2_lock_receipts
            .retain(|init_tid, _| live_init_t_ids.contains(init_tid));
        archived_removed += before_receipts - self.profile.l2_lock_receipts.len();

        let before_causal = self.profile.l2_causal_outputs.len();
        self.profile
            .l2_causal_outputs
            .retain(|tid, _| live_t_ids.contains(tid));
        archived_removed += before_causal - self.profile.l2_causal_outputs.len();

        let before_fin = self.profile.l2_finalized_hops.len();
        self.profile
            .l2_finalized_hops
            .retain(|init_tid, _| live_init_t_ids.contains(init_tid));
        archived_removed += before_fin - self.profile.l2_finalized_hops.len();

        report.archived_items_removed = archived_removed;

        Ok(report)
    }
}

impl Wallet {
    /// Iterator over fingerprints for a single `ds_tag` across local wallet histories
    /// (`own_fingerprints.history` and `known_fingerprints.local_history`), excluding
    /// passive gossip (`OfflineGossipCache` / `gossip_cache.foreign_traces`).
    pub(crate) fn local_fingerprints_for_tag(
        &self,
        ds_tag: &str,
    ) -> impl Iterator<Item = &TransactionFingerprint> + '_ {
        self.own_fingerprints
            .history
            .get(ds_tag)
            .into_iter()
            .flatten()
            .chain(
                self.known_fingerprints
                    .local_history
                    .get(ds_tag)
                    .into_iter()
                    .flatten(),
            )
    }
}
