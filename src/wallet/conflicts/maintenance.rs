//! # src/wallet/conflicts/maintenance.rs
//!
//! Storage maintenance, cleanup and helper utilities for fingerprint management.

use super::super::Wallet;
use super::super::types::CleanupReport;
use crate::error::VoucherCoreError;
use crate::models::conflict::TransactionFingerprint;
use crate::services::conflict_manager;
use crate::wallet::instance::VoucherStatus;
use chrono::{DateTime, Duration, Utc};

impl Wallet {
    /// Removes all expired fingerprints from storage.
    /// Returns the number of removed entries.
    pub fn cleanup_expired_fingerprints(&mut self) -> usize {
        conflict_manager::cleanup_known_fingerprints(&mut self.known_fingerprints)
    }

    /// Performs complete storage cleanup for fingerprints and archive data.
    ///
    /// This function implements a multi-stage cleanup process:
    ///
    /// **Phase 1: Deletion of expired entries**
    /// First, all fingerprints from histories whose `valid_until` date lies in the past are removed.
    ///
    /// **Phase 2: Selective, limit-based cleanup**
    /// If the total number of fingerprints exceeds a hard limit (`MAX_FINGERPRINTS`),
    /// a percentage-based reduction (`CLEANUP_PERCENTAGE`) is performed.
    ///
    /// **Phase 3: Archive cleanup**
    /// Removes outdated voucher instances and double-spend proofs from the archive
    /// once they have exceeded a configurable grace period (`archive_grace_period_years`).
    ///
    /// # Arguments
    /// * `max_fingerprints_override` - Optional value to override the fingerprint limit (for tests).
    /// * `archive_grace_period_years` - Retention period for archive data in years.
    ///
    /// # Returns
    /// A `CleanupReport` summarizing the number of removed entries across all phases.
    pub fn run_storage_cleanup(
        &mut self,
        max_fingerprints_override: Option<usize>,
        archive_grace_period_years: i64,
    ) -> Result<CleanupReport, VoucherCoreError> {
        const MAX_FINGERPRINTS_CONST: usize =
            crate::services::conflict_manager::MAX_TOTAL_FOREIGN_FINGERPRINTS;
        const CLEANUP_PERCENTAGE: f32 = 0.10;

        let mut report = CleanupReport::default();
        let now = Utc::now();

        // --- Phase 1: Deletion of expired volatile/known entries (per-entry, never cross-store bucket wipe) ---
        // Note: `own_fingerprints.history` is preserved until Phase 3 (`cleanup_expired_histories`)
        // so expired own-spend fingerprints remain verifiable throughout `archive_grace_period_years`.
        let is_expired = |deletable_at: &str| {
            DateTime::parse_from_rfc3339(deletable_at)
                .is_ok_and(|valid_until| valid_until.with_timezone(&Utc) < now)
        };

        // Phase 1 prunes ONLY volatile `foreign_fingerprints` (plus `active_gossip` queues).
        // `known_fingerprints.local_history` stays protected alongside `own_fingerprints.history`
        // until Phase 3 (`cleanup_expired_histories`) enforces `archive_grace_period_years`.
        let mut foreign_expired_removed = 0usize;
        self.known_fingerprints
            .foreign_fingerprints
            .retain(|_, fps| {
                let before = fps.len();
                fps.retain(|fp| !is_expired(&fp.deletable_at));
                foreign_expired_removed += before - fps.len();
                !fps.is_empty()
            });
        report.expired_fingerprints_removed = foreign_expired_removed;

        self.active_gossip
            .direct_queue
            .retain(|d| !is_expired(&d.fingerprint.deletable_at));
        self.active_gossip
            .fresh_gossip_pool
            .retain(|fp| !is_expired(&fp.deletable_at));
        self.active_gossip.quarantine_direct_queue.retain(|q| {
            !(is_expired(&q.pair[0].deletable_at) && is_expired(&q.pair[1].deletable_at))
        });
        self.active_gossip.quarantine_relay_pool.retain(|pair| {
            !(is_expired(&pair[0].deletable_at) && is_expired(&pair[1].deletable_at))
        });

        // --- Phase 2: Selective deletion by recency (decoupled foreign cap + 256 local reserve) ---
        let foreign_count: usize = self
            .known_fingerprints
            .foreign_fingerprints
            .values()
            .map(|v| v.len())
            .sum();

        let max_foreign = max_fingerprints_override.unwrap_or(MAX_FINGERPRINTS_CONST);
        if foreign_count > max_foreign {
            let mut local_keys: std::collections::HashSet<(String, bool)> = self
                .own_fingerprints
                .history
                .iter()
                .chain(self.known_fingerprints.local_history.iter())
                .flat_map(|(tag, fps)| {
                    fps.iter()
                        .map(move |fp| (tag.clone(), fp.non_redeemable_test_voucher))
                })
                .collect();
            for inst in self.voucher_store.vouchers.values() {
                for tx in &inst.voucher.transactions {
                    if let Some(td) = &tx.trap_data {
                        local_keys
                            .insert((td.ds_tag.clone(), inst.voucher.non_redeemable_test_voucher));
                    }
                }
            }
            let pct_target = (foreign_count as f32 * CLEANUP_PERCENTAGE).ceil() as usize;
            report.limit_based_fingerprints_removed = conflict_manager::trim_foreign_fingerprints(
                &mut self.known_fingerprints,
                &local_keys,
                max_foreign,
                Some(pct_target),
            );
        }

        // --- Phase 3: Archive cleanup ---
        let grace_days = archive_grace_period_years.max(0).saturating_mul(365);
        let grace_period = Duration::try_days(grace_days).unwrap_or(Duration::MAX);
        let mut archived_removed = 0;

        // 1. Clean up volatile stores via ConflictManager (uses internal grace period)
        archived_removed +=
            conflict_manager::cleanup_known_fingerprints(&mut self.known_fingerprints);
        archived_removed += conflict_manager::cleanup_expired_histories(
            &mut self.own_fingerprints,
            &mut self.known_fingerprints,
            &now,
            &grace_period,
        );

        // 2. Clean up voucher instances in archive
        let before_vouchers = self.voucher_store.vouchers.len();
        self.voucher_store.vouchers.retain(|_, instance| {
            if !matches!(instance.status, VoucherStatus::Archived) {
                return true;
            }
            if let Ok(rounded_eom) = crate::services::conflict_manager::end_of_month_rfc3339(
                &instance.voucher.valid_until,
            ) && let Ok(valid_until) = DateTime::parse_from_rfc3339(&rounded_eom)
            {
                return match valid_until
                    .with_timezone(&Utc)
                    .checked_add_signed(grace_period)
                {
                    Some(purge_date) => now < purge_date,
                    None => true,
                };
            }
            true
        });
        archived_removed += before_vouchers - self.voucher_store.vouchers.len();
        let active_init_ids: std::collections::HashSet<&str> = self
            .voucher_store
            .vouchers
            .values()
            .filter_map(|inst| inst.voucher.transactions.first().map(|t| t.t_id.as_str()))
            .collect();
        self.profile
            .l2_finalized_hops
            .retain(|init_tid, _| active_init_ids.contains(init_tid.as_str()));

        // 3. Clean up old double-spend proofs
        let before_proofs = self.proof_store.proofs.len();
        self.proof_store.proofs.retain(|_, entry| {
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

        report.archived_items_removed = archived_removed;

        Ok(report)
    }

    /// Rebuilds derived stores from the `VoucherStore`.
    ///
    /// Ensures that the state of own and known local fingerprints is consistent
    /// with the stored vouchers and purges unauthenticated foreign entries.
    pub fn rebuild_derived_stores(&mut self) -> Result<(), VoucherCoreError> {
        let mut preserved_foreign_fingerprints =
            std::mem::take(&mut self.known_fingerprints.foreign_fingerprints);
        conflict_manager::purge_unauthenticated_foreign_fingerprints(
            &mut preserved_foreign_fingerprints,
        );

        let (own, mut known) = conflict_manager::scan_and_rebuild_fingerprints(
            &self.voucher_store,
            &self.profile.user_id,
        )?;
        known.foreign_fingerprints = preserved_foreign_fingerprints;

        self.own_fingerprints = own;
        self.known_fingerprints = known;
        Ok(())
    }
}

impl Wallet {
    /// Iterator over fingerprints for a single `ds_tag` across local wallet histories
    /// (`own_fingerprints.history` and `known_fingerprints.local_history`), excluding
    /// passive gossip (`known_fingerprints.foreign_fingerprints`).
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
