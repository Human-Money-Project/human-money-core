//! # src/wallet/conflicts/ingress.rs
//!
//! Ingress-related Wallet methods for fingerprint and proof handling.
//! Contains scanning, double-spend checks, foreign fingerprint import,
//! proof import with all security gates, and conflict resolution helpers.

use crate::archive::FileVoucherArchive;
use crate::error::{ValidationError, VoucherCoreError};
use crate::models::conflict::{ProofOfDoubleSpend, TransactionFingerprint};
use crate::models::profile::{TransactionBundleHeader, UserIdentity, VoucherStore};
use crate::models::voucher::Voucher;
use crate::services::conflict_manager;
use crate::wallet::conflicts::proofs::{EndorsementInsertOutcome, insert_verified_endorsement};
use crate::wallet::instance::VoucherStatus;
use crate::wallet::{DoubleSpendCheckResult, ProofImportOutcome, Wallet};

/// Summary of newly introduced `(ds_tag, is_test)` keys in the current bundle (#4).
pub(crate) struct ReceivedFingerprintDelta {
    pub(crate) newly_added_keys: std::collections::HashSet<(String, bool)>,
    pub(crate) voucher_keys: std::collections::HashSet<(String, bool)>,
    pub(crate) sender_id: String,
}

fn is_placeholder_proof(proof: &ProofOfDoubleSpend) -> bool {
    proof
        .conflicting_transactions
        .iter()
        .any(|tx| tx.t_type == "gossip_soft_placeholder")
}

fn merge_verified_endorsements<F>(
    target: &mut Option<Vec<crate::models::conflict::ResolutionEndorsement>>,
    verified: Vec<(
        crate::models::conflict::ResolutionEndorsement,
        ed25519_dalek::VerifyingKey,
    )>,
    own_pk: Option<ed25519_dalek::VerifyingKey>,
    is_trusted: &F,
) -> usize
where
    F: Fn(&str) -> bool,
{
    let resolutions = target.get_or_insert_with(Vec::new);
    let mut added_endorsements = 0usize;
    for (endorsement, endorser_pk) in verified {
        if matches!(
            insert_verified_endorsement(resolutions, endorsement, endorser_pk, own_pk, is_trusted),
            EndorsementInsertOutcome::Added | EndorsementInsertOutcome::ReplacedLowerPriority
        ) {
            added_endorsements += 1;
        }
    }
    if target.as_ref().is_some_and(Vec::is_empty) {
        *target = None;
    }
    added_endorsements
}

impl Wallet {
    pub(crate) fn has_local_conflict_touch(&self, ds_tag: &str, is_test: bool) -> bool {
        self.voucher_store.vouchers.values().any(|inst| {
            inst.voucher.non_redeemable_test_voucher == is_test
                && inst
                    .voucher
                    .transactions
                    .iter()
                    .any(|tx| tx.trap_data.as_ref().is_some_and(|td| td.ds_tag == ds_tag))
        }) || self
            .own_fingerprints
            .history
            .get(ds_tag)
            .is_some_and(|fps| {
                fps.iter()
                    .any(|fp| fp.non_redeemable_test_voucher == is_test)
            })
            || self
                .known_fingerprints
                .local_history
                .get(ds_tag)
                .is_some_and(|fps| {
                    fps.iter()
                        .any(|fp| fp.non_redeemable_test_voucher == is_test)
                })
    }

    pub(crate) fn causal_floor_for_fork(
        &self,
        ds_tag: &str,
        eph: &str,
        commitment_c: &str,
        is_test: bool,
    ) -> Option<(u128, bool)> {
        let mut floor: Option<(u128, bool)> = None;
        for inst in self.voucher_store.vouchers.values() {
            if inst.voucher.non_redeemable_test_voucher != is_test {
                continue;
            }
            if let Some(pos) = inst.voucher.transactions.iter().position(|tx| {
                tx.sender_ephemeral_pub.as_deref() == Some(eph)
                    && tx.trap_data.as_ref().is_some_and(|td| {
                        td.commitment_c == commitment_c
                            && (td.ds_tag == ds_tag
                                || crate::services::crypto::get_ds_tag(&tx.prev_hash, eph)
                                    .is_ok_and(|t| t == ds_tag))
                    })
            }) {
                if let Some(c_nanos) =
                    conflict_manager::parse_rfc3339_nanos(&inst.voucher.creation_date)
                {
                    floor = conflict_manager::strict_max_floor(floor, c_nanos, false);
                }
                if pos > 0
                    && let Some(p_nanos) = conflict_manager::parse_rfc3339_nanos(
                        &inst.voucher.transactions[pos - 1].t_time,
                    )
                {
                    floor = conflict_manager::strict_max_floor(floor, p_nanos, true);
                }
            }
        }
        floor
    }

    pub(crate) fn collect_local_input_bindings(&self) -> conflict_manager::LocalInputBindings {
        let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
        let mut bindings = conflict_manager::LocalInputBindings::default();
        fn record_tag_binding(
            bindings: &mut conflict_manager::LocalInputBindings,
            none: &str,
            tag: &str,
            eph_pub: &str,
            commitment_c: &str,
            is_test: bool,
        ) {
            if !eph_pub.is_empty() {
                bindings
                    .ephs_by_ds_tag
                    .entry((tag.to_string(), is_test))
                    .or_default()
                    .insert(eph_pub.to_string());
            }
            if !commitment_c.is_empty() && commitment_c != none {
                bindings
                    .by_ds_tag
                    .entry((tag.to_string(), is_test))
                    .or_default()
                    .insert((eph_pub.to_string(), commitment_c.to_string()));
                if let (Ok(eph_bytes), Ok(c_bytes)) = (
                    crate::services::crypto::decode_bs58_fixed::<32>(
                        eph_pub,
                        "sender_ephemeral_pub",
                    ),
                    crate::services::crypto::decode_bs58_fixed::<32>(commitment_c, "commitment_c"),
                ) {
                    bindings
                        .by_eph_hash
                        .entry((crate::services::crypto::get_hash(eph_bytes), is_test))
                        .or_default()
                        .insert(crate::services::crypto::get_hash(c_bytes));
                }
            }
        }
        fn record_output_anchor(
            bindings: &mut conflict_manager::LocalInputBindings,
            eph_hash_opt: &Option<String>,
            c_hash_opt: &Option<String>,
            is_test: bool,
        ) {
            if let (Some(eh), Some(ch)) = (eph_hash_opt, c_hash_opt)
                && !eh.is_empty()
                && !ch.is_empty()
            {
                bindings
                    .by_eph_hash
                    .entry((eh.clone(), is_test))
                    .or_default()
                    .insert(ch.clone());
            }
        }
        for instance in self.voucher_store.vouchers.values() {
            let is_test = instance.voucher.non_redeemable_test_voucher;
            for tx in &instance.voucher.transactions {
                if let Some(trap) = &tx.trap_data
                    && let Some(eph) = &tx.sender_ephemeral_pub
                {
                    record_tag_binding(
                        &mut bindings,
                        none,
                        &trap.ds_tag,
                        eph,
                        &trap.commitment_c,
                        is_test,
                    );
                }
                record_output_anchor(
                    &mut bindings,
                    &tx.receiver_ephemeral_pub_hash,
                    &tx.receiver_commitment_hash,
                    is_test,
                );
                record_output_anchor(
                    &mut bindings,
                    &tx.change_ephemeral_pub_hash,
                    &tx.change_commitment_hash,
                    is_test,
                );
            }
        }
        for source in [
            &self.own_fingerprints.history,
            &self.known_fingerprints.local_history,
        ] {
            for (tag, fps) in source.iter() {
                for fp in fps {
                    record_tag_binding(
                        &mut bindings,
                        none,
                        tag,
                        &fp.sender_ephemeral_pub,
                        &fp.commitment_c,
                        fp.non_redeemable_test_voucher,
                    );
                }
            }
        }
        bindings
    }

    /// Admits a verified foreign fingerprint under local-key + commitment_c + realm binding,
    /// global/per-bucket caps, rolling eviction with local reserve, and `same_spend_evidence` dedup.
    pub(crate) fn admit_foreign_fingerprint(&mut self, fp: TransactionFingerprint) -> bool {
        let local_bindings = self.collect_local_input_bindings();
        if !local_bindings.allows(
            &fp.ds_tag,
            &fp.sender_ephemeral_pub,
            &fp.commitment_c,
            fp.non_redeemable_test_voucher,
        ) {
            return false;
        }
        let mut local_keys: std::collections::HashSet<(String, bool)> = self
            .own_fingerprints
            .history
            .iter()
            .chain(self.known_fingerprints.local_history.iter())
            .flat_map(|(tag, fps)| {
                fps.iter()
                    .map(move |f| (tag.clone(), f.non_redeemable_test_voucher))
            })
            .collect();
        for (tag, is_test) in local_bindings.ephs_by_ds_tag.keys() {
            local_keys.insert((tag.clone(), *is_test));
        }
        conflict_manager::insert_foreign_fingerprint_with_rolling_eviction(
            &mut self.known_fingerprints,
            &local_keys,
            fp,
        )
    }

    /// Inserts or merges a locally derived `ProofStoreEntry`, enforcing `MAX_PROOFS` eviction
    /// while keeping existing `local_override`, `local_note`, `ConflictRole::Victim`, and prior
    /// conflicting branches/resolutions intact.
    pub(crate) fn insert_or_merge_local_proof(
        &mut self,
        entry: crate::models::conflict::ProofStoreEntry,
        local_identity: Option<&UserIdentity>,
    ) -> Result<(), VoucherCoreError> {
        if self.proof_store.proofs.contains_key(&entry.proof.proof_id) {
            let local_t_ids: std::collections::HashSet<String> = self
                .voucher_store
                .vouchers
                .values()
                .flat_map(|inst| inst.voucher.transactions.iter().map(|tx| tx.t_id.clone()))
                .collect();
            let floor = conflict_manager::proof_fork_key(&entry.proof).and_then(|(ds, eph, c)| {
                self.causal_floor_for_fork(ds, eph, c, entry.proof.non_redeemable_test_voucher)
            });
            if let Some(existing) = self.proof_store.proofs.get_mut(&entry.proof.proof_id) {
                conflict_manager::merge_proof_of_double_spend(
                    &mut existing.proof,
                    entry.proof,
                    &local_t_ids,
                    local_identity,
                    floor,
                )
                .map_err(|err| {
                    log::warn!(
                        "Failed to merge local double-spend proof '{}': {:?}",
                        existing.proof.proof_id,
                        err
                    );
                    err
                })?;
                if matches!(
                    entry.conflict_role,
                    crate::models::conflict::ConflictRole::Victim
                ) {
                    existing.conflict_role = crate::models::conflict::ConflictRole::Victim;
                }
                if matches!(
                    entry.origin,
                    crate::models::conflict::ProofOrigin::Local
                        | crate::models::conflict::ProofOrigin::Imported
                ) && matches!(
                    existing.origin,
                    crate::models::conflict::ProofOrigin::GossipWitness { .. }
                ) {
                    existing.origin = entry.origin;
                }
            }
            return Ok(());
        }
        self.insert_proof_entry_with_cap(entry);
        Ok(())
    }

    /// Inserts a `ProofStoreEntry` while enforcing `MAX_PROOFS`, Sybil-proof `GossipWitness`
    /// pool/per-sender/per-offender bounds, live-over-test priority, and tiered eviction (#3a, #4).
    pub(crate) fn insert_proof_entry_with_cap(
        &mut self,
        entry: crate::models::conflict::ProofStoreEntry,
    ) {
        const MAX_PROOFS: usize = 1000;
        const MAX_GOSSIP_WITNESS_PROOFS: usize = 500;
        const MAX_GOSSIP_WITNESS_PER_OFFENDER: usize = 2;
        const MAX_GOSSIP_WITNESS_PER_SENDER: usize = 16;

        let base_tier = |e: &crate::models::conflict::ProofStoreEntry| -> u8 {
            if e.conflict_role != crate::models::conflict::ConflictRole::Witness {
                return 4;
            }
            if crate::services::crypto::get_pubkey_from_user_id(&e.proof.offender_id).is_err() {
                return 0; // Ephemeral / non-DID soft proof
            }
            if e.local_override {
                return 1;
            }
            match e.origin {
                crate::models::conflict::ProofOrigin::GossipWitness { .. } => 2,
                crate::models::conflict::ProofOrigin::Local
                | crate::models::conflict::ProofOrigin::Imported => 3,
            }
        };
        let live_rank = |e: &crate::models::conflict::ProofStoreEntry| -> u8 {
            u8::from(!e.proof.non_redeemable_test_voucher)
        };
        let full_tier = |e: &crate::models::conflict::ProofStoreEntry| -> (u8, u8) {
            (live_rank(e), base_tier(e))
        };
        let ts_key = |ts: &str| -> (i64, u32) {
            chrono::DateTime::parse_from_rfc3339(ts)
                .map(|dt| (dt.timestamp(), dt.timestamp_subsec_nanos()))
                .unwrap_or((i64::MIN, 0))
        };

        let is_gossip_witness = |e: &crate::models::conflict::ProofStoreEntry| {
            matches!(
                e.origin,
                crate::models::conflict::ProofOrigin::GossipWitness { .. }
            )
        };

        if !self.proof_store.proofs.contains_key(&entry.proof.proof_id) {
            let new_base = base_tier(&entry);
            let new_live = live_rank(&entry);
            let new_tier = full_tier(&entry);
            let new_ts = ts_key(&entry.proof.report_timestamp);
            let mut to_evict: Vec<String> = Vec::new();

            if is_gossip_witness(&entry) {
                type EvictionKey = (u8, u8, (i64, u32));
                type EvictionCandidate = (String, EvictionKey);
                let find_oldest =
                    |to_evict: &[String],
                     pred: &dyn Fn(&crate::models::conflict::ProofStoreEntry) -> bool|
                     -> (usize, Option<EvictionCandidate>) {
                        let mut count = 0usize;
                        let mut oldest: Option<EvictionCandidate> = None;
                        for (id, e) in &self.proof_store.proofs {
                            if to_evict.iter().any(|x| x == id) || !pred(e) {
                                continue;
                            }
                            count += 1;
                            let k = (
                                live_rank(e),
                                base_tier(e),
                                ts_key(&e.proof.report_timestamp),
                            );
                            if oldest
                                .as_ref()
                                .is_none_or(|(oid, ok)| (&k, id.as_str()) < (ok, oid.as_str()))
                            {
                                oldest = Some((id.clone(), k));
                            }
                        }
                        (count, oldest)
                    };

                let check_cap =
                    |cap: usize,
                     to_evict: &mut Vec<String>,
                     pred: &dyn Fn(&crate::models::conflict::ProofStoreEntry) -> bool|
                     -> bool {
                        let (count, oldest) = find_oldest(to_evict, pred);
                        if count >= cap
                            && let Some((oid, ov_key)) = oldest
                        {
                            if (new_live, new_base, new_ts) <= ov_key {
                                return false;
                            }
                            to_evict.push(oid);
                        }
                        true
                    };

                // 1. Per-sender Sybil sandbox (`MAX_GOSSIP_WITNESS_PER_SENDER = 16`)
                if let crate::models::conflict::ProofOrigin::GossipWitness {
                    via_sender: Some(sender),
                } = &entry.origin
                    && !check_cap(MAX_GOSSIP_WITNESS_PER_SENDER, &mut to_evict, &|e| {
                        is_gossip_witness(e)
                            && matches!(
                                &e.origin,
                                crate::models::conflict::ProofOrigin::GossipWitness {
                                    via_sender: Some(s)
                                } if s == sender
                            )
                    })
                {
                    return;
                }

                // 2. Per-offender witness cap (`MAX_GOSSIP_WITNESS_PER_OFFENDER = 2`)
                if !check_cap(MAX_GOSSIP_WITNESS_PER_OFFENDER, &mut to_evict, &|e| {
                    is_gossip_witness(e) && e.proof.offender_id == entry.proof.offender_id
                }) {
                    return;
                }

                // 3. Dedicated witness pool ceiling (`MAX_GOSSIP_WITNESS_PROOFS = 500`)
                if !check_cap(MAX_GOSSIP_WITNESS_PROOFS, &mut to_evict, &|e| {
                    is_gossip_witness(e)
                }) {
                    return;
                }
            }

            if self.proof_store.proofs.len().saturating_sub(to_evict.len()) >= MAX_PROOFS {
                let new_key = (new_tier, new_ts);
                let oldest_victim = self
                    .proof_store
                    .proofs
                    .iter()
                    .filter(|(id, _)| !to_evict.iter().any(|x| x == *id))
                    .min_by(|(id_a, a), (id_b, b)| {
                        (
                            full_tier(a),
                            ts_key(&a.proof.report_timestamp),
                            id_a.as_str(),
                        )
                            .cmp(&(
                                full_tier(b),
                                ts_key(&b.proof.report_timestamp),
                                id_b.as_str(),
                            ))
                    })
                    .map(|(k, v)| (k.clone(), (full_tier(v), ts_key(&v.proof.report_timestamp))));
                if let Some((id, victim_key)) = oldest_victim {
                    if new_key <= victim_key {
                        return;
                    }
                    to_evict.push(id);
                }
            }

            for id in to_evict {
                self.proof_store.proofs.remove(&id);
            }
        }

        let proof_id = entry.proof.proof_id.clone();
        self.proof_store.proofs.insert(proof_id, entry);
    }

    /// Scans all own vouchers and updates the `own_fingerprints` store.
    /// IMPORTANT: This function preserves already imported `foreign_fingerprints`.
    ///
    /// # Load-Time Purge
    /// Persisted foreign fingerprints that fail the V5 signature gate (invalid
    /// or tampered data) are dropped during the scan so they can never
    /// participate in instant-proof conflict resolution.
    pub fn scan_and_rebuild_fingerprints(&mut self) -> Result<(), VoucherCoreError> {
        let (mut own, mut known) = conflict_manager::scan_and_rebuild_fingerprints(
            &self.voucher_store,
            &self.profile.user_id,
        )?;
        // Preserve existing histories, as these cannot be (fully) reconstructed from the
        // local `voucher_store` (e.g. after archiving).
        let mut preserved_foreign =
            std::mem::take(&mut self.known_fingerprints.foreign_fingerprints);
        conflict_manager::purge_unauthenticated_foreign_fingerprints(&mut preserved_foreign);
        known.foreign_fingerprints = preserved_foreign;

        let old_own_history = std::mem::take(&mut self.own_fingerprints.history);
        for (hash, fps) in old_own_history {
            let entry = own.history.entry(hash).or_default();
            for fp in fps {
                if !entry
                    .iter()
                    .any(|e| conflict_manager::same_spend_evidence(e, &fp))
                {
                    entry.push(fp);
                }
            }
        }

        // NEW: Also preserve/merge local_history
        let old_local_history = std::mem::take(&mut self.known_fingerprints.local_history);
        for (hash, fps) in old_local_history {
            let entry = known.local_history.entry(hash).or_default();
            for fp in fps {
                if !entry
                    .iter()
                    .any(|e| conflict_manager::same_spend_evidence(e, &fp))
                {
                    entry.push(fp);
                }
            }
        }

        for fps in own.history.values_mut() {
            conflict_manager::sort_and_dedup_fingerprints(fps);
        }
        for fps in known.local_history.values_mut() {
            conflict_manager::sort_and_dedup_fingerprints(fps);
        }

        self.own_fingerprints = own;
        self.known_fingerprints = known;
        Ok(())
    }

    /// Performs a full double-spend check.
    pub fn check_for_double_spend(&self) -> DoubleSpendCheckResult {
        conflict_manager::check_for_double_spend(
            &self.own_fingerprints,
            &self.known_fingerprints,
            &self.proof_store,
        )
    }

    /// Imports and merges foreign fingerprints into storage.
    pub fn import_foreign_fingerprints(&mut self, data: &[u8]) -> Result<usize, VoucherCoreError> {
        let local_input_bindings = self.collect_local_input_bindings();
        conflict_manager::import_foreign_fingerprints_with_local_keys(
            &mut self.known_fingerprints,
            data,
            Some(&local_input_bindings),
        )
    }

    /// Imports an external proof into the ProofStore.
    ///
    /// # Security (authenticated import)
    /// Every import passes strict verification gates BEFORE any state change:
    /// 1. **Structural collision check** — at least two transactions sharing the
    ///    fork point, distinct t_ids and one identical recomputed ds_tag.
    /// 2. **Reporter signature** — must verify over `proof_id` with the key of
    ///    `reporter_id`.
    /// 3. **Proof-ID consistency** — `proof_id` is re-derived from
    ///    `(offender_id, fork_point_prev_hash)`.
    /// 4. **Attribution consistency (AUDIT-01-F05)** — if `offender_id` is a
    ///    did:key identity, the stored SST trap shards must verify against
    ///    it. Prevents forged attribution claims (framing).
    /// 5. **Canonical transaction verification** — complete transaction bodies
    ///    with local voucher context must pass integrity and signature checks.
    ///    Fingerprint-only evidence never authorizes transaction-state changes.
    ///
    /// If no local voucher context allows full cryptographic verification,
    /// the proof is stored as an *unverified witness note* WITHOUT any
    /// status mutation (no quarantine, no activation).
    ///
    /// # Immunity & Endorsement Merging:
    /// If `proof_id` already exists locally, core proof data (`offender_id`,
    /// `fork_point_prev_hash`, `conflicting_transactions`, `fingerprints`, `relay_evidence`)
    /// and local decisions (`local_override`, `local_note`, `conflict_role`) stay completely
    /// immune, while new cryptographically verified resolution endorsements are atomically
    /// verified against `existing.proof` and merged up to `MAX_RESOLUTION_ENDORSEMENTS`.
    pub fn import_proof(&mut self, proof: ProofOfDoubleSpend) -> Result<(), VoucherCoreError> {
        self.import_proof_with_priority(proof, |_| false)
            .map(|_| ())
    }

    /// Imports an external proof (or merges new endorsements into an existing proof) using
    /// `is_trusted` for WoT-prioritized endorsement eviction when `MAX_RESOLUTION_ENDORSEMENTS`
    /// is reached.
    pub fn import_proof_with_priority<F>(
        &mut self,
        proof: ProofOfDoubleSpend,
        is_trusted: F,
    ) -> Result<ProofImportOutcome, VoucherCoreError>
    where
        F: Fn(&str) -> bool,
    {
        self.import_proof_with_priority_inner(proof, is_trusted, None)
    }

    pub(crate) fn import_proof_with_priority_and_identity<F>(
        &mut self,
        proof: ProofOfDoubleSpend,
        is_trusted: F,
        local_identity: &UserIdentity,
    ) -> Result<ProofImportOutcome, VoucherCoreError>
    where
        F: Fn(&str) -> bool,
    {
        self.import_proof_with_priority_inner(proof, is_trusted, Some(local_identity))
    }

    fn import_proof_with_priority_inner<F>(
        &mut self,
        mut proof: ProofOfDoubleSpend,
        is_trusted: F,
        local_identity: Option<&UserIdentity>,
    ) -> Result<ProofImportOutcome, VoucherCoreError>
    where
        F: Fn(&str) -> bool,
    {
        let now_utc = chrono::Utc::now();
        if chrono::DateTime::parse_from_rfc3339(&proof.deletable_at).is_ok() {
            let local_valid_until = self
                .voucher_store
                .vouchers
                .values()
                .filter(|inst| {
                    inst.voucher.transactions.iter().any(|local_tx| {
                        conflict_manager::tx_matches_proof_fork(
                            local_tx,
                            inst.voucher.non_redeemable_test_voucher,
                            &proof,
                        )
                    })
                })
                .filter_map(|inst| {
                    chrono::DateTime::parse_from_rfc3339(&inst.voucher.valid_until)
                        .ok()
                        .map(|dt| dt.with_timezone(&chrono::Utc))
                })
                .max();
            proof.deletable_at = if let Some(vu) = local_valid_until {
                vu.to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
            } else {
                let min_del = now_utc
                    + chrono::Duration::days(conflict_manager::proof_retention_floor_days(
                        &proof.offender_id,
                    ));
                let max_del = now_utc + chrono::Duration::days(3650);
                let clamped = chrono::DateTime::parse_from_rfc3339(&proof.deletable_at)
                    .map(|dt| dt.with_timezone(&chrono::Utc).clamp(min_del, max_del))
                    .unwrap_or(min_del);
                let bounded = if let Some(existing) = self.proof_store.proofs.get(&proof.proof_id)
                    && let Ok(ex_dt) =
                        chrono::DateTime::parse_from_rfc3339(&existing.proof.deletable_at)
                {
                    let ex_utc = ex_dt.with_timezone(&chrono::Utc);
                    if is_placeholder_proof(&existing.proof) && !is_placeholder_proof(&proof) {
                        ex_utc.max(clamped)
                    } else {
                        clamped.min(ex_utc)
                    }
                } else {
                    clamped
                };
                bounded.to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
            };
        }

        let existing_entry_opt = self.proof_store.proofs.get(&proof.proof_id);
        let is_existing_entry = existing_entry_opt.is_some();
        let needs_proof_merge = if let Some(existing) = existing_entry_opt {
            let has_upgrade =
                is_placeholder_proof(&existing.proof) && !is_placeholder_proof(&proof);
            let has_new_branch =
                proof.conflicting_transactions.iter().any(|in_tx| {
                    match existing
                        .proof
                        .conflicting_transactions
                        .iter()
                        .find(|ex| ex.t_id == in_tx.t_id)
                    {
                        None => true,
                        Some(ex) => {
                            ex.t_type == "gossip_soft_placeholder"
                                && in_tx.t_type != "gossip_soft_placeholder"
                        }
                    }
                });
            let has_new_fp = proof.fingerprints.iter().any(|fp| {
                !existing
                    .proof
                    .fingerprints
                    .iter()
                    .any(|ex| conflict_manager::same_spend_evidence(ex, fp))
            });
            let has_newer_deletable = chrono::DateTime::parse_from_rfc3339(&proof.deletable_at)
                .is_ok_and(|in_dt| {
                    chrono::DateTime::parse_from_rfc3339(&existing.proof.deletable_at)
                        .map_or(true, |ex_dt| in_dt > ex_dt)
                });
            has_upgrade || has_new_branch || has_new_fp || has_newer_deletable
        } else {
            false
        };

        if is_existing_entry && !needs_proof_merge {
            let proof_id = proof.proof_id.clone();
            let incoming = proof.resolutions.take().unwrap_or_default();
            if incoming.is_empty() {
                return Ok(ProofImportOutcome {
                    proof_id,
                    already_known: true,
                    added_endorsements: 0,
                });
            }
            if incoming.len() > conflict_manager::MAX_RESOLUTION_ENDORSEMENTS {
                return Err(VoucherCoreError::ProofImport(
                    "Proof evidence exceeds the admission limit".into(),
                ));
            }

            // Atomically verify ALL incoming endorsements against the already-verified local
            // `existing.proof` (never against untrusted incoming core fields) before mutating state.
            let verified: Vec<_> = {
                let existing = &self.proof_store.proofs[&proof_id];
                let mut out = Vec::with_capacity(incoming.len());
                for endorsement in incoming {
                    let endorser_pk =
                        conflict_manager::verify_resolution_endorsement_for_proof_key(
                            &existing.proof,
                            &endorsement,
                        )?;
                    out.push((endorsement, endorser_pk));
                }
                out
            };

            let own_pk =
                crate::services::crypto::get_pubkey_from_user_id(&self.profile.user_id).ok();
            let existing = self
                .proof_store
                .proofs
                .get_mut(&proof_id)
                .expect("checked contains_key above");
            let added_endorsements = merge_verified_endorsements(
                &mut existing.proof.resolutions,
                verified,
                own_pk,
                &is_trusted,
            );

            return Ok(ProofImportOutcome {
                proof_id,
                already_known: true,
                added_endorsements,
            });
        }

        if proof.fingerprints.len() > conflict_manager::MAX_CONFLICT_BRANCHES
            || proof.conflicting_transactions.len() > conflict_manager::MAX_CONFLICT_BRANCHES
            || proof
                .resolutions
                .as_ref()
                .is_some_and(|r| r.len() > conflict_manager::MAX_RESOLUTION_ENDORSEMENTS)
        {
            return Err(VoucherCoreError::ProofImport(
                "Proof evidence exceeds the admission limit".into(),
            ));
        }

        // --- SECURITY GATE 1-3: structure, reporter signature, proof id ---
        conflict_manager::verify_proof_structure(&proof)?;
        conflict_manager::verify_reporter_signature(&proof)?;
        let expected_proof_id = conflict_manager::derive_proof_id(
            &proof.offender_id,
            &proof.ds_tag,
            proof.non_redeemable_test_voucher,
        )?;
        if expected_proof_id != proof.proof_id {
            return Err(crate::Error::Wallet(crate::error::WalletError::InvariantViolation { message:
                "Cannot import proof: proof_id is inconsistent with offender/fork-point data."
                    .to_string(),
             }));
        }

        let sanitized_offender: String = proof
            .offender_id
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect();
        if sanitized_offender.starts_with("ephemeral:") && proof.offender_id != sanitized_offender {
            return Err(crate::Error::Wallet(
                crate::error::WalletError::InvariantViolation {
                    message:
                        "Cannot import proof: ephemeral offender_id must not contain whitespace."
                            .to_string(),
                },
            ));
        }

        // --- SECURITY GATE 3a (S01-F1 / S01-Q1): verify & collect embedded endorsements ---
        // Always enforce endorsement integrity, bounds, proof binding, non-self-forgiveness,
        // and 1-per-endorser_pk deduplication regardless of signature-bypass flags.
        let own_pk = crate::services::crypto::get_pubkey_from_user_id(&self.profile.user_id).ok();
        let mut verified_incoming = Vec::new();
        if let Some(resolutions) = proof.resolutions.take() {
            verified_incoming.reserve(resolutions.len());
            for endorsement in resolutions {
                let endorser_pk = conflict_manager::verify_resolution_endorsement_for_proof_key(
                    &proof,
                    &endorsement,
                )?;
                if let Some(existing) = self.proof_store.proofs.get(&proof.proof_id) {
                    let _ = conflict_manager::verify_resolution_endorsement_for_proof_key(
                        &existing.proof,
                        &endorsement,
                    )?;
                }
                verified_incoming.push((endorsement, endorser_pk));
            }
        }

        // --- SECURITY GATE 3b (SST V5): autonomous attribution-consistency check ---
        //
        // Definitive did:key claims require two colliding non-init fingerprints matching
        // `proof.conflicting_transactions` whose publicly verifiable SST V5 extraction
        // uniquely recovers `offender_id`'s permanent curve point X.
        #[cfg(feature = "test-utils")]
        let bypass_active = crate::is_signature_bypass_active();
        #[cfg(not(feature = "test-utils"))]
        let bypass_active = false;

        if !bypass_active {
            if let Ok(validated) =
                crate::services::crypto::ValidatedUserId::parse_exact(&proof.offender_id)
            {
                let offender_pk = validated.public_key();
                let claimed_point =
                    crate::services::crypto::ed25519_pk_to_curve_point(offender_pk).map_err(
                        |_| {
                            crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
                                message:
                                    "Cannot import proof: offender identity point is not a valid curve point."
                                        .to_string(),
                            })
                        },
                    )?;
                // Autonomously verify permanent identity via SST V5 extraction over colliding
                // fingerprints backed by `proof.conflicting_transactions`.
                let mut verified = false;
                'ext: for i in 0..proof.fingerprints.len() {
                    let fp_i = &proof.fingerprints[i];
                    if !proof
                        .conflicting_transactions
                        .iter()
                        .any(|tx| conflict_manager::fingerprint_matches_transaction(fp_i, tx))
                    {
                        continue;
                    }
                    for j in (i + 1)..proof.fingerprints.len() {
                        let fp_j = &proof.fingerprints[j];
                        if !proof
                            .conflicting_transactions
                            .iter()
                            .any(|tx| conflict_manager::fingerprint_matches_transaction(fp_j, tx))
                        {
                            continue;
                        }
                        if let Ok(point) =
                            crate::services::trap_manager::extract_sst_v5_identity(fp_i, fp_j)
                            && point == claimed_point
                        {
                            verified = true;
                            break 'ext;
                        }
                    }
                }
                if !verified {
                    return Err(crate::Error::Wallet(
                        crate::error::WalletError::InvariantViolation {
                            message: "Cannot import proof: did:key offender claim failed autonomous SST V5 trap extraction."
                                .into(),
                        },
                    ));
                }
            } else if let Some(claimed_eph) = proof.offender_id.strip_prefix("ephemeral:") {
                if claimed_eph.chars().any(char::is_whitespace) {
                    return Err(crate::Error::Wallet(
                        crate::error::WalletError::InvariantViolation {
                            message: "Cannot import proof: ephemeral offender_id must not contain whitespace."
                                .to_string(),
                        },
                    ));
                }
                // SECURITY GATE 3c (AUDIT-W4-TRAP-201): ephemeral attribution gate.
                // When a proof claims an ephemeral key as offender, all conflicting
                // transactions under that claim must carry valid V5 layer2_signatures
                // under the claimed ephemeral public key. Unverified claims must never
                // gain persistent offender linkage.
                let eph_pub_bytes =
                    crate::services::crypto::decode_bs58_fixed::<32>(claimed_eph, "claimed_eph")
                        .map_err(|_| {
                            crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
                        message:
                            "Cannot import proof: invalid ephemeral pubkey encoding in offender_id."
                                .to_string(),
                    })
                        })?;
                let ephem_key =
                    ed25519_dalek::VerifyingKey::from_bytes(&eph_pub_bytes).map_err(|_| {
                        crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
                            message:
                                "Cannot import proof: invalid ephemeral pubkey in offender_id."
                                    .to_string(),
                        })
                    })?;

                for tx in &proof.conflicting_transactions {
                    if !proof.fingerprints.is_empty()
                        && proof.fingerprints.iter().any(|fp| {
                            fp.sender_ephemeral_pub == claimed_eph
                                && !conflict_manager::is_init_fingerprint(fp)
                                && conflict_manager::fingerprint_matches_transaction(fp, tx)
                                && conflict_manager::verify_fingerprint_signature(fp)
                        })
                    {
                        continue;
                    }
                    if tx.sender_ephemeral_pub.as_deref() != Some(claimed_eph) {
                        return Err(crate::Error::Wallet(crate::error::WalletError::InvariantViolation { message:
                        "Cannot import proof: conflicting transaction sender_ephemeral_pub does not match claimed ephemeral offender.".to_string(),
                     }));
                    }
                    let sig_str = tx.layer2_signature.as_ref().ok_or_else(|| {
                        crate::Error::Wallet(crate::error::WalletError::MissingLayer2Signature)
                    })?;
                    let sig_bytes = crate::services::crypto::decode_bs58_fixed::<64>(
                        sig_str,
                        "layer2_signature",
                    )
                    .map_err(|_| {
                        crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
                            message: "Cannot import proof: invalid layer2_signature encoding."
                                .to_string(),
                        })
                    })?;
                    let signature = ed25519_dalek::Signature::from_bytes(&sig_bytes);
                    let t_id_32 =
                        crate::services::crypto::decode_bs58_fixed::<32>(&tx.t_id, "t_id")
                            .map_err(|_| {
                                crate::Error::Wallet(
                                    crate::error::WalletError::InvariantViolation {
                                        message: "Cannot import proof: invalid t_id encoding."
                                            .to_string(),
                                    },
                                )
                            })?;
                    let ephem_pub_32: [u8; 32] = eph_pub_bytes;

                    let challenge_ds_tag = if tx.t_type == "init" {
                        tx.t_id.clone()
                    } else if let Some(td) = &tx.trap_data {
                        td.ds_tag.clone()
                    } else {
                        tx.prev_hash.clone()
                    };
                    let (c_str, p_str, sc_str, zx_str, zh_str) = match &tx.trap_data {
                        Some(td) => (
                            td.commitment_c.as_str(),
                            td.trap_p.as_str(),
                            td.sigma_c.as_str(),
                            td.sigma_z_x.as_str(),
                            td.sigma_z_h.as_str(),
                        ),
                        None => (
                            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER,
                            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER,
                            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER,
                            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER,
                            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER,
                        ),
                    };
                    let encrypted_timestamp = if let Ok(raw_ts) = tx.t_time.parse::<u128>() {
                        raw_ts
                    } else {
                        crate::services::conflict_manager::encrypt_transaction_timestamp(tx)?
                    };
                    let deletable_at = if tx.t_type == "init" {
                        tx.deletable_at.as_deref()
                    } else {
                        None
                    };
                    let guard_commitment = crate::services::l2_gateway::privacy_guard_commitment(
                        tx.privacy_guard.as_deref(),
                    );
                    let created_at_ms =
                        crate::services::utils::parse_timestamp_ms(&tx.t_time).unwrap_or(0);

                    if let Some(trap) = &tx.trap_data {
                        crate::services::trap_manager::verify_sst_v5_proof(
                            trap,
                            &ephem_pub_32,
                            &trap.ds_tag,
                            &tx.t_id,
                            &guard_commitment,
                        )
                        .map_err(|e| {
                            crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
                                message: format!(
                                    "Cannot import proof: conflicting transaction failed SST V5 Sigma verification: {e}"
                                ),
                            })
                        })?;
                    }

                    let candidates = ["", "none"];
                    let valid = candidates.iter().any(|&vid| {
                        let payload_hash =
                            crate::services::l2_gateway::calculate_l2_payload_hash_raw(
                                if tx.t_type == "init" { "none" } else { vid },
                                &challenge_ds_tag,
                                &t_id_32,
                                &ephem_pub_32,
                                c_str,
                                p_str,
                                sc_str,
                                zx_str,
                                zh_str,
                                encrypted_timestamp,
                                created_at_ms,
                                deletable_at,
                                &guard_commitment,
                                proof.non_redeemable_test_voucher,
                            );
                        crate::services::crypto::verify_ed25519(
                            &ephem_key,
                            &payload_hash,
                            &signature,
                        )
                    });

                    if !valid {
                        return Err(crate::Error::Wallet(crate::error::WalletError::InvariantViolation { message:
                        "Cannot import proof: conflicting transaction failed layer2_signature verification under claimed ephemeral offender.".to_string(),
                     }));
                    }
                }
                // Gate 3c (#10): Reject extractable SST-V5 double-spends disguised as `ephemeral:`.
                if conflict_manager::extract_sst_v5_did_from_proof_traps(&proof).is_some() {
                    return Err(crate::Error::Wallet(
                        crate::error::WalletError::InvariantViolation {
                            message: "Cannot import proof: SST V5 evidence deterministically extracts a permanent did:key offender; ephemeral:<pubkey> attribution is not allowed."
                                .to_string(),
                        },
                    ));
                }
            } else {
                return Err(crate::Error::Wallet(
                    crate::error::WalletError::InvariantViolation {
                        message: "Cannot import proof: offender_id must be a canonical did:key or ephemeral:<base58-pubkey>."
                            .to_string(),
                    },
                ));
            }
        }

        if let Some((p_ds, p_eph, p_c)) = conflict_manager::proof_fork_key(&proof)
            && !self.collect_local_input_bindings().allows(
                p_ds,
                p_eph,
                p_c,
                proof.non_redeemable_test_voucher,
            )
        {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: commitment_c mismatch against local voucher input/output context."
                    .to_string(),
            ));
        }

        let matches_local_tx_or_fork =
            |local_tx: &crate::models::voucher::Transaction, voucher_is_test: bool| -> bool {
                conflict_manager::tx_matches_proof_fork(local_tx, voucher_is_test, &proof)
            };

        if !proof.fingerprints.is_empty() {
            let requires_full_fp_coverage = !proof.offender_id.starts_with("ephemeral:");
            if (requires_full_fp_coverage
                && proof.fingerprints.len() < proof.conflicting_transactions.len())
                || proof.fingerprints.iter().any(|fp| {
                    conflict_manager::is_init_fingerprint(fp)
                        || !conflict_manager::verify_fingerprint_signature(fp)
                })
                || proof.fingerprints.iter().any(|fp| {
                    !proof
                        .conflicting_transactions
                        .iter()
                        .any(|tx| conflict_manager::fingerprint_matches_transaction(fp, tx))
                })
            {
                return Err(VoucherCoreError::ProofImport(
                    "Invalid or mismatched original fingerprint evidence".into(),
                ));
            }
        }

        // --- SECURITY GATE 4: cryptographically verify conflicting transactions ---
        let mut layer2_voucher_id: Option<String> = None;
        for instance in self.voucher_store.vouchers.values() {
            let v_test = instance.voucher.non_redeemable_test_voucher;
            let matches_ds_or_fork = instance.voucher.transactions.iter().any(|tx| {
                matches_local_tx_or_fork(tx, true)
                    || matches_local_tx_or_fork(tx, false)
                    || tx
                        .trap_data
                        .as_ref()
                        .is_some_and(|td| td.ds_tag == proof.ds_tag)
            });
            if matches_ds_or_fork && v_test != proof.non_redeemable_test_voucher {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: non_redeemable_test_voucher Test/Live realm mismatches local voucher."
                        .to_string(),
                ));
            }
            if v_test == proof.non_redeemable_test_voucher
                && instance
                    .voucher
                    .transactions
                    .iter()
                    .any(|tx| matches_local_tx_or_fork(tx, v_test))
                && layer2_voucher_id.is_none()
                && let Ok(vid) =
                    crate::services::l2_gateway::extract_layer2_voucher_id(&instance.voucher)
            {
                layer2_voucher_id = Some(vid);
            }
        }

        enum VerificationOutcome {
            FullyVerified,
            NoLocalContext,
            FingerprintOnly,
        }
        let mut has_placeholder = false;
        for tx in &proof.conflicting_transactions {
            if conflict_manager::is_gossip_placeholder_tx(tx) {
                has_placeholder = true;
                continue;
            }
            if let Some(vid) = layer2_voucher_id.as_deref() {
                if crate::services::voucher_validation::verify_transaction_integrity_and_signature(
                    tx,
                    vid,
                    proof.non_redeemable_test_voucher,
                )
                .is_err()
                {
                    // A locally verifiable transaction that fails its
                    // integrity/L2 checks proves tampering -> hard reject.
                    return Err(crate::Error::Wallet(crate::error::WalletError::InvariantViolation { message:
                        "Cannot import proof: conflicting transaction failed integrity/L2-signature verification.".to_string(),
                     }));
                }
            } else if crate::services::voucher_validation::verify_transaction_core_integrity(tx)
                .is_err()
            {
                return Err(crate::Error::Wallet(
                    crate::error::WalletError::InvariantViolation {
                        message: "Cannot import proof: conflicting transaction failed core integrity verification.".to_string(),
                    },
                ));
            }
        }
        let outcome = match &layer2_voucher_id {
            Some(_) if has_placeholder => VerificationOutcome::FingerprintOnly,
            Some(_) => VerificationOutcome::FullyVerified,
            None => {
                if proof.fingerprints.is_empty()
                    && crate::services::crypto::get_pubkey_from_user_id(&proof.offender_id).is_ok()
                {
                    return Err(VoucherCoreError::ProofImport("Identity attribution requires authenticated fingerprint evidence without local voucher context".into()));
                }
                log::warn!(
                    "Imported proof '{}': no local voucher context for cryptographic verification; storing as unverified witness note (no status mutation).",
                    proof.proof_id
                );
                VerificationOutcome::NoLocalContext
            }
        };

        // --- Conflict resolution (determine offline winner and quarantine losers) ---
        let tx_ids: std::collections::HashSet<_> = proof
            .conflicting_transactions
            .iter()
            .map(|tx| &tx.t_id)
            .collect();

        // SECURITY (AUDIT-01-V051-03, #18f-1b): Determine strictest causal predecessor floor across
        // local vouchers sharing this fork (`strict_after = pos > 0` for `tx[pos - 1].t_time`)
        // and capture any local instances whose matched hop is already L2-QC-confirmed (#3b).
        let mut predecessor_floor: Option<(chrono::DateTime<chrono::FixedOffset>, bool)> = None;
        let mut qc_protected_lids: std::collections::HashSet<String> =
            std::collections::HashSet::new();
        for (lid, instance) in &self.voucher_store.vouchers {
            let v_test = instance.voucher.non_redeemable_test_voucher;
            if let Some(pos) = instance
                .voucher
                .transactions
                .iter()
                .position(|tx| matches_local_tx_or_fork(tx, v_test))
            {
                if self.is_hop_locally_final(&instance.voucher, pos) {
                    qc_protected_lids.insert(lid.clone());
                }
                let mut consider_floor = |dt: chrono::DateTime<chrono::FixedOffset>,
                                          strict: bool| {
                    predecessor_floor = Some(match predecessor_floor {
                        None => (dt, strict),
                        Some((curr_dt, curr_strict)) => {
                            if dt > curr_dt || (dt == curr_dt && strict && !curr_strict) {
                                (dt, strict)
                            } else {
                                (curr_dt, curr_strict)
                            }
                        }
                    });
                };
                if let Ok(c_dt) =
                    chrono::DateTime::parse_from_rfc3339(&instance.voucher.creation_date)
                {
                    consider_floor(c_dt, false);
                }
                if pos > 0
                    && let Ok(p_dt) = chrono::DateTime::parse_from_rfc3339(
                        &instance.voucher.transactions[pos - 1].t_time,
                    )
                {
                    consider_floor(p_dt, true);
                }
            }
        }

        let mut quarantined_events = Vec::new();

        match outcome {
            VerificationOutcome::FullyVerified => {
                let mut winner_tx_id: Option<String> = None;
                let mut earliest_dt: Option<chrono::DateTime<chrono::FixedOffset>> = None;

                let mut candidate_txs: Vec<&crate::models::voucher::Transaction> =
                    proof.conflicting_transactions.iter().collect();
                for instance in self.voucher_store.vouchers.values() {
                    let v_test = instance.voucher.non_redeemable_test_voucher;
                    for local_tx in &instance.voucher.transactions {
                        if matches_local_tx_or_fork(local_tx, v_test)
                            && !tx_ids.contains(&local_tx.t_id)
                        {
                            candidate_txs.push(local_tx);
                        }
                    }
                }

                for tx in candidate_txs {
                    if let Ok(dt) = chrono::DateTime::parse_from_rfc3339(&tx.t_time) {
                        if let Some((floor_dt, strict_after)) = predecessor_floor
                            && ((strict_after && dt <= floor_dt)
                                || (!strict_after && dt < floor_dt))
                        {
                            continue;
                        }
                        match earliest_dt {
                            None => {
                                earliest_dt = Some(dt);
                                winner_tx_id = Some(tx.t_id.clone());
                            }
                            Some(e_dt)
                                if dt < e_dt
                                    || (dt == e_dt
                                        && winner_tx_id
                                            .as_ref()
                                            .is_some_and(|curr| tx.t_id < *curr)) =>
                            {
                                earliest_dt = Some(dt);
                                winner_tx_id = Some(tx.t_id.clone());
                            }
                            _ => {}
                        }
                    }
                }

                let finalized_tx_ids: std::collections::HashSet<String> = self
                    .voucher_store
                    .vouchers
                    .values()
                    .filter(|instance| {
                        let v_test = instance.voucher.non_redeemable_test_voucher;
                        qc_protected_lids.contains(&instance.local_instance_id)
                            && instance
                                .voucher
                                .transactions
                                .iter()
                                .any(|tx| matches_local_tx_or_fork(tx, v_test))
                    })
                    .filter_map(|instance| {
                        let v_test = instance.voucher.non_redeemable_test_voucher;
                        instance
                            .voucher
                            .transactions
                            .iter()
                            .find(|tx| matches_local_tx_or_fork(tx, v_test))
                            .map(|tx| tx.t_id.clone())
                    })
                    .collect();
                let equivocated_finality = finalized_tx_ids.len() >= 2;
                if finalized_tx_ids.len() == 1 {
                    winner_tx_id = finalized_tx_ids.into_iter().next();
                }
                let lose_reason = if equivocated_finality {
                    "Conflicting L2-finalized branches (server equivocation)"
                } else if winner_tx_id.as_ref().is_some_and(|_| {
                    self.voucher_store.vouchers.values().any(|inst| {
                        qc_protected_lids.contains(&inst.local_instance_id)
                            && inst
                                .voucher
                                .transactions
                                .iter()
                                .any(|tx| Some(&tx.t_id) == winner_tx_id.as_ref())
                    })
                }) {
                    "Lost race to L2-finalized branch"
                } else {
                    "Lost race in imported proof"
                };

                if equivocated_finality {
                    for instance in self.voucher_store.vouchers.values() {
                        let v_test = instance.voucher.non_redeemable_test_voucher;
                        if qc_protected_lids.contains(&instance.local_instance_id)
                            && let Some(pos) = instance
                                .voucher
                                .transactions
                                .iter()
                                .position(|tx| matches_local_tx_or_fork(tx, v_test))
                            && let Some(anchor_id) = instance.voucher.layer2_anchor
                            && let Some(init) = instance.voucher.transactions.first()
                            && let Ok(ds_tag) =
                                crate::services::l2_gateway::derive_challenge_tag_bytes(
                                    &instance.voucher.transactions[pos],
                                )
                        {
                            let slot_hex =
                                hex::encode(humoco_proto::derive_slot(&anchor_id, &ds_tag));
                            if let Some(map) = self.profile.l2_finalized_hops.get_mut(&init.t_id) {
                                map.remove(&slot_hex);
                            }
                        }
                    }
                }

                if equivocated_finality || winner_tx_id.is_some() {
                    for instance in self.voucher_store.vouchers.values_mut() {
                        let v_test = instance.voucher.non_redeemable_test_voucher;
                        if let Some(tx) = instance
                            .voucher
                            .transactions
                            .iter()
                            .find(|tx| matches_local_tx_or_fork(tx, v_test))
                        {
                            let prev_status = instance.status.clone();
                            let is_winner = !equivocated_finality
                                && winner_tx_id.as_deref().is_some_and(|w| tx.t_id == w);
                            let protected = !equivocated_finality
                                && qc_protected_lids.contains(&instance.local_instance_id);

                            if !is_winner
                                && !protected
                                && (matches!(
                                    prev_status,
                                    VoucherStatus::Active
                                        | VoucherStatus::Expired
                                        | VoucherStatus::Endorsed { .. }
                                        | VoucherStatus::PendingReconciliation { .. }
                                ) || (matches!(prev_status, VoucherStatus::Archived)
                                    && is_terminal_settlement(&instance.voucher)))
                            {
                                instance.status = VoucherStatus::Quarantined {
                                    reason: lose_reason.to_string(),
                                    conflict_tx_id: Some(tx.t_id.clone()),
                                };
                            }
                            if !matches!(prev_status, VoucherStatus::Quarantined { .. })
                                && matches!(instance.status, VoucherStatus::Quarantined { .. })
                            {
                                let bff_data = crate::models::wallet_event::EventBffData {
                                    display_currency: super::super::format_bff_name(
                                        instance
                                            .voucher
                                            .nominal_value
                                            .abbreviation
                                            .as_deref()
                                            .unwrap_or(&instance.voucher.nominal_value.unit),
                                        instance.voucher.non_redeemable_test_voucher,
                                    ),
                                    amount: instance.voucher.nominal_value.amount.clone(),
                                    is_test_voucher: instance.voucher.non_redeemable_test_voucher,
                                    counterparty_id: None,
                                    counterparty_name: None,
                                };
                                quarantined_events.push((
                                    instance.local_instance_id.clone(),
                                    instance.voucher.voucher_id.clone(),
                                    bff_data,
                                ));
                            }
                        }
                    }
                }
            }
            VerificationOutcome::FingerprintOnly => {
                let mut fp_candidates = proof.fingerprints.clone();
                if fp_candidates.is_empty() {
                    let resolved_vid = layer2_voucher_id.clone().unwrap_or_else(|| {
                        crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER.to_string()
                    });
                    for tx in &proof.conflicting_transactions {
                        if let Some(fp) = conflict_manager::synthesize_fingerprint_from_tx(
                            tx,
                            resolved_vid.clone(),
                            proof.deletable_at.clone(),
                            proof.non_redeemable_test_voucher,
                        ) {
                            fp_candidates.push(fp);
                        }
                    }
                }
                for instance in self.voucher_store.vouchers.values() {
                    let v_test = instance.voucher.non_redeemable_test_voucher;
                    for local_tx in &instance.voucher.transactions {
                        if matches_local_tx_or_fork(local_tx, v_test)
                            && let Ok(local_fp) =
                                conflict_manager::create_fingerprint_for_transaction(
                                    local_tx,
                                    &instance.voucher,
                                )
                            && !fp_candidates.iter().any(|existing| {
                                conflict_manager::same_spend_evidence(existing, &local_fp)
                            })
                        {
                            fp_candidates.push(local_fp);
                        }
                    }
                }
                Self::apply_offline_resolution_and_collect(
                    &mut self.voucher_store,
                    &fp_candidates,
                    &qc_protected_lids,
                    &mut quarantined_events,
                );
            }
            VerificationOutcome::NoLocalContext => {}
        }

        // Record emitted VoucherQuarantined events into pending_events.
        for (local_id, voucher_id, bff_data) in quarantined_events {
            self.emit_event(
                crate::models::wallet_event::WalletEventType::VoucherQuarantined,
                &local_id,
                &voucher_id,
                bff_data,
            );
        }

        // SECURITY (P1-OP-01): Retain verified fingerprints & local losing-branch quarantine,
        // but never store a self-incriminating ProofStoreEntry targeting this wallet's own identity.
        if proof.offender_id == self.profile.user_id {
            for fp in &proof.fingerprints {
                if !conflict_manager::is_init_fingerprint(fp)
                    && conflict_manager::verify_fingerprint_signature(fp)
                {
                    let _ = self.admit_foreign_fingerprint(fp.clone());
                }
            }
            return Ok(ProofImportOutcome {
                proof_id: proof.proof_id,
                already_known: false,
                added_endorsements: 0,
            });
        }

        // --- Role determination (victim vs. witness) ---
        let mut has_quarantined = false;

        for instance in self.voucher_store.vouchers.values() {
            let v_test = instance.voucher.non_redeemable_test_voucher;
            if matches!(instance.status, VoucherStatus::Quarantined { .. })
                && instance
                    .voucher
                    .transactions
                    .iter()
                    .any(|tx| matches_local_tx_or_fork(tx, v_test))
            {
                has_quarantined = true;
                break;
            }
        }

        let conflict_role = if has_quarantined {
            crate::models::conflict::ConflictRole::Victim
        } else {
            crate::models::conflict::ConflictRole::Witness
        };

        let proof_id = proof.proof_id.clone();
        if is_existing_entry {
            let local_t_ids: std::collections::HashSet<String> = self
                .voucher_store
                .vouchers
                .values()
                .flat_map(|inst| inst.voucher.transactions.iter().map(|tx| tx.t_id.clone()))
                .collect();
            let causal_floor = conflict_manager::proof_fork_key(&proof).and_then(|(ds, eph, c)| {
                self.causal_floor_for_fork(ds, eph, c, proof.non_redeemable_test_voucher)
            });
            let existing = self
                .proof_store
                .proofs
                .get_mut(&proof_id)
                .expect("checked contains_key above");
            let _ = conflict_manager::merge_proof_of_double_spend(
                &mut existing.proof,
                proof,
                &local_t_ids,
                local_identity,
                causal_floor,
            )?;
            if matches!(conflict_role, crate::models::conflict::ConflictRole::Victim) {
                existing.conflict_role = crate::models::conflict::ConflictRole::Victim;
            }
            if matches!(
                existing.origin,
                crate::models::conflict::ProofOrigin::GossipWitness { .. }
            ) {
                existing.origin = crate::models::conflict::ProofOrigin::Imported;
            }
            let added_endorsements = merge_verified_endorsements(
                &mut existing.proof.resolutions,
                verified_incoming,
                own_pk,
                &is_trusted,
            );
            return Ok(ProofImportOutcome {
                proof_id,
                already_known: true,
                added_endorsements,
            });
        }

        let added_endorsements = merge_verified_endorsements(
            &mut proof.resolutions,
            verified_incoming,
            own_pk,
            &is_trusted,
        );
        let entry = crate::models::conflict::ProofStoreEntry {
            proof,
            local_override: false,
            local_note: None,
            conflict_role,
            origin: crate::models::conflict::ProofOrigin::Imported,
        };

        self.insert_proof_entry_with_cap(entry);
        Ok(ProofImportOutcome {
            proof_id,
            already_known: false,
            added_endorsements,
        })
    }

    /// Test-only public wrapper around `verify_and_create_proof`.
    #[doc(hidden)]
    pub fn verify_and_create_proof_for_test(
        &self,
        identity: &UserIdentity,
        fingerprints: &[TransactionFingerprint],
        archive: Option<&FileVoucherArchive>,
    ) -> Result<Option<crate::models::conflict::ProofOfDoubleSpend>, VoucherCoreError> {
        self.verify_and_create_proof(identity, fingerprints, archive)
    }

    /// Verifies a conflict and creates a proof. Internal method.
    pub(crate) fn verify_and_create_proof(
        &self,
        identity: &UserIdentity,
        fingerprints: &[TransactionFingerprint],
        archive: Option<&FileVoucherArchive>,
    ) -> Result<Option<crate::models::conflict::ProofOfDoubleSpend>, VoucherCoreError> {
        let mut selected: Vec<TransactionFingerprint> = fingerprints
            .iter()
            .filter(|fp| {
                !conflict_manager::is_init_fingerprint(fp)
                    && conflict_manager::verify_fingerprint_signature(fp)
            })
            .cloned()
            .collect();
        conflict_manager::sort_and_dedup_fingerprints(&mut selected);
        if selected.is_empty() {
            return Ok(None);
        }

        let target_tids: std::collections::HashSet<&str> =
            selected.iter().map(|fp| fp.t_id.as_str()).collect();
        let target_ds_tags: std::collections::HashSet<&str> =
            selected.iter().map(|fp| fp.ds_tag.as_str()).collect();
        let mut local_matches: std::collections::HashMap<
            String,
            (
                crate::models::voucher::Voucher,
                crate::models::voucher::Transaction,
            ),
        > = std::collections::HashMap::new();
        let mut store_knows_ds = false;
        for instance in self.voucher_store.vouchers.values() {
            for tx in &instance.voucher.transactions {
                if target_tids.contains(tx.t_id.as_str()) {
                    local_matches
                        .entry(tx.t_id.clone())
                        .or_insert_with(|| (instance.voucher.clone(), tx.clone()));
                }
                if tx
                    .trap_data
                    .as_ref()
                    .is_some_and(|td| target_ds_tags.contains(td.ds_tag.as_str()))
                {
                    store_knows_ds = true;
                }
            }
        }
        let ds_known_locally = !local_matches.is_empty()
            || store_knows_ds
            || target_ds_tags.iter().any(|tag| {
                self.own_fingerprints.history.contains_key(*tag)
                    || self.known_fingerprints.local_history.contains_key(*tag)
            });
        if ds_known_locally && let Some(archive) = archive {
            let missing_ids: Vec<&str> = selected
                .iter()
                .map(|fp| fp.t_id.as_str())
                .filter(|tid| !local_matches.contains_key(*tid))
                .collect();
            if !missing_ids.is_empty() {
                match archive.find_transactions_by_ids(&missing_ids) {
                    Ok(archived) => {
                        for (tid, pair) in archived {
                            local_matches.entry(tid).or_insert(pair);
                        }
                    }
                    Err(e) => {
                        return Err(e.into());
                    }
                }
            }
        }

        let mut local_anchor = None;
        for fp in &selected {
            if let Some((_, tx)) = local_matches.get(&fp.t_id)
                && conflict_manager::fingerprint_matches_transaction(fp, tx)
            {
                local_anchor = Some(fp.clone());
                break;
            }
        }
        let context = local_anchor.as_ref().or_else(|| {
            selected.iter().find(|a| {
                selected
                    .iter()
                    .any(|b| crate::services::trap_manager::fingerprints_conflict(a, b))
            })
        });
        let Some(context) = context else {
            return Ok(None);
        };
        let context = (
            context.ds_tag.clone(),
            context.sender_ephemeral_pub.clone(),
            context.commitment_c.clone(),
            context.non_redeemable_test_voucher,
        );
        selected.retain(|fp| {
            fp.ds_tag == context.0
                && fp.sender_ephemeral_pub == context.1
                && fp.commitment_c == context.2
                && fp.non_redeemable_test_voucher == context.3
        });
        if selected.len() > conflict_manager::MAX_CONFLICT_BRANCHES {
            let now_nanos = chrono::Utc::now()
                .timestamp_nanos_opt()
                .and_then(|n| u128::try_from(n).ok())
                .unwrap_or_default();
            let mut local_prev_hash: Option<String> = None;
            let mut predecessor_floor: Option<(u128, bool)> = None;
            let mut earliest_local_tx_nanos: Option<u128> = None;
            let mut earliest_local_creation_nanos: Option<u128> = None;
            let mut local_tids: std::collections::HashSet<String> =
                std::collections::HashSet::new();
            for fp in &selected {
                if let Some((v, tx)) = local_matches.get(&fp.t_id)
                    && conflict_manager::fingerprint_matches_transaction(fp, tx)
                {
                    local_tids.insert(fp.t_id.clone());
                    if local_prev_hash.is_none() {
                        local_prev_hash = Some(tx.prev_hash.clone());
                    }
                    if let Some(t_ns) = conflict_manager::parse_rfc3339_nanos(&tx.t_time) {
                        earliest_local_tx_nanos =
                            Some(earliest_local_tx_nanos.map_or(t_ns, |m| m.min(t_ns)));
                    }
                    if let Some(c_ns) = conflict_manager::parse_rfc3339_nanos(&v.creation_date) {
                        earliest_local_creation_nanos =
                            Some(earliest_local_creation_nanos.map_or(c_ns, |m| m.min(c_ns)));
                        predecessor_floor =
                            conflict_manager::strict_max_floor(predecessor_floor, c_ns, false);
                    }
                    if let Some(pos) = v.transactions.iter().position(|t| t.t_id == tx.t_id)
                        && pos > 0
                        && let Some(p_ns) =
                            conflict_manager::parse_rfc3339_nanos(&v.transactions[pos - 1].t_time)
                    {
                        predecessor_floor =
                            conflict_manager::strict_max_floor(predecessor_floor, p_ns, true);
                    }
                }
            }
            let dynamic_baseline_nanos = earliest_local_tx_nanos
                .or(earliest_local_creation_nanos)
                .map(|t| t.min(now_nanos))
                .unwrap_or(now_nanos);
            let branch_ts = |fp: &TransactionFingerprint| -> Option<u128> {
                if let Some((_, tx)) = local_matches.get(&fp.t_id)
                    && conflict_manager::fingerprint_matches_transaction(fp, tx)
                {
                    conflict_manager::parse_rfc3339_nanos(&tx.t_time)
                } else if let Some(prev_hash) = local_prev_hash.as_ref() {
                    let synth = crate::models::voucher::Transaction {
                        t_id: fp.t_id.clone(),
                        prev_hash: prev_hash.clone(),
                        ..Default::default()
                    };
                    conflict_manager::decrypt_transaction_timestamp(&synth, fp.encrypted_timestamp)
                        .ok()
                } else {
                    (fp.created_at_ms > 0).then(|| u128::from(fp.created_at_ms) * 1_000_000)
                }
            };
            selected.sort_by(|a, b| {
                let ts_a = branch_ts(a);
                let ts_b = branch_ts(b);
                let plausible_a = ts_a.is_some_and(|ns| {
                    conflict_manager::is_plausible_conflict_timestamp(
                        ns,
                        predecessor_floor,
                        dynamic_baseline_nanos,
                        now_nanos,
                    )
                });
                let plausible_b = ts_b.is_some_and(|ns| {
                    conflict_manager::is_plausible_conflict_timestamp(
                        ns,
                        predecessor_floor,
                        dynamic_baseline_nanos,
                        now_nanos,
                    )
                });
                let key_a = (
                    u8::from(!local_tids.contains(&a.t_id)),
                    u8::from(!plausible_a),
                    ts_a.unwrap_or(u128::MAX),
                    a.t_id.as_str(),
                );
                let key_b = (
                    u8::from(!local_tids.contains(&b.t_id)),
                    u8::from(!plausible_b),
                    ts_b.unwrap_or(u128::MAX),
                    b.t_id.as_str(),
                );
                key_a.cmp(&key_b)
            });
            selected.truncate(conflict_manager::MAX_CONFLICT_BRANCHES);
            conflict_manager::sort_and_dedup_fingerprints(&mut selected);
        }
        let fingerprints = selected.as_slice();
        if fingerprints.is_empty() {
            return Ok(None);
        }
        let derived_is_test_voucher = fingerprints[0].non_redeemable_test_voucher;
        if fingerprints
            .iter()
            .any(|fp| fp.non_redeemable_test_voucher != derived_is_test_voucher)
        {
            return Ok(None);
        }
        if !fingerprints.iter().any(|a| {
            fingerprints
                .iter()
                .any(|b| crate::services::trap_manager::fingerprints_conflict(a, b))
        }) {
            return Ok(None);
        }
        let mut conflicting_transactions = Vec::new();
        for fp in fingerprints {
            if let Some((_, tx)) = local_matches.get(&fp.t_id)
                && conflict_manager::fingerprint_matches_transaction(fp, tx)
            {
                conflicting_transactions.push(tx.clone());
                continue;
            }
            conflicting_transactions.push(crate::models::voucher::Transaction {
                t_id: fp.t_id.clone(),
                t_type: "gossip_soft_placeholder".into(),
                prev_hash: fp.ds_tag.clone(),
                amount: "0.00 (Gossip)".into(),
                sender_ephemeral_pub: Some(fp.sender_ephemeral_pub.clone()),
                layer2_signature: Some(fp.layer2_signature.clone()),
                trap_data: Some(crate::models::voucher::TrapData {
                    ds_tag: fp.ds_tag.clone(),
                    commitment_c: fp.commitment_c.clone(),
                    trap_p: fp.trap_p.clone(),
                    sigma_c: fp.sigma_c.clone(),
                    sigma_z_x: fp.sigma_z_x.clone(),
                    sigma_z_h: fp.sigma_z_h.clone(),
                }),
                t_time: fp.encrypted_timestamp.to_string(),
                ..Default::default()
            });
        }
        let fork = conflicting_transactions
            .iter()
            .find(|tx| !conflict_manager::is_gossip_placeholder_tx(tx))
            .map(|tx| tx.prev_hash.clone())
            .unwrap_or_else(|| fingerprints[0].ds_tag.clone());
        for tx in &mut conflicting_transactions {
            if conflict_manager::is_gossip_placeholder_tx(tx) {
                tx.prev_hash = fork.clone();
            }
        }
        let mut offender_id = format!("ephemeral:{}", fingerprints[0].sender_ephemeral_pub);

        let mut voucher_valid_until: Option<String> = None;
        let mut affected_voucher_name = None;
        let mut voucher_standard_uuid = None;
        let is_test_voucher = derived_is_test_voucher;

        let context_voucher = conflicting_transactions.iter().find_map(|tx| {
            if conflict_manager::is_gossip_placeholder_tx(tx) {
                return None;
            }
            local_matches
                .get(&tx.t_id)
                .map(|(v, _)| v.clone())
                .filter(|v| {
                    v.non_redeemable_test_voucher == context.3
                        && v.transactions.iter().any(|vtx| {
                            let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
                            let c_ok = if vtx.t_type == "init" {
                                context.2.is_empty() || context.2 == none
                            } else {
                                vtx.trap_data.as_ref().is_some_and(|td| {
                                    conflict_manager::spend_commitment_matches(
                                        &td.commitment_c,
                                        &context.2,
                                    )
                                })
                            };
                            vtx.t_id == tx.t_id
                                && vtx.sender_ephemeral_pub.as_deref() == Some(context.1.as_str())
                                && c_ok
                                && (vtx
                                    .trap_data
                                    .as_ref()
                                    .is_some_and(|td| td.ds_tag == context.0)
                                    || crate::services::crypto::get_ds_tag(
                                        &vtx.prev_hash,
                                        &context.1,
                                    )
                                    .is_ok_and(|t| t == context.0))
                        })
                })
        });

        // Autonomous third-party verifiable SST V5 permanent identity extraction
        // over any colliding spend fingerprint pair (requires no VictimWitnessDisclosure).
        if fingerprints.len() >= 2 {
            'extraction: for i in 0..fingerprints.len() {
                for j in (i + 1)..fingerprints.len() {
                    let f1 = &fingerprints[i];
                    let f2 = &fingerprints[j];
                    if conflict_manager::is_init_fingerprint(f1)
                        || conflict_manager::is_init_fingerprint(f2)
                        || f1.sender_ephemeral_pub.is_empty()
                        || f1.sender_ephemeral_pub != f2.sender_ephemeral_pub
                    {
                        continue;
                    }
                    if let Ok(point) =
                        crate::services::trap_manager::extract_sst_v5_identity(f1, f2)
                    {
                        let pk_bytes = point.compress().to_bytes();
                        if let Ok(pk) = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes)
                            && let Ok(did_id) = crate::services::crypto::create_user_id(&pk)
                        {
                            offender_id = did_id;
                            break 'extraction;
                        }
                    }
                }
            }
        }

        if let Some(voucher) = &context_voucher {
            if voucher.non_redeemable_test_voucher != is_test_voucher {
                return Ok(None);
            }
            if chrono::DateTime::parse_from_rfc3339(&voucher.valid_until).is_ok() {
                voucher_valid_until = Some(voucher.valid_until.clone());
            }
            affected_voucher_name = Some(voucher.voucher_standard.name.clone());
            voucher_standard_uuid = Some(voucher.voucher_standard.uuid.clone());
        }
        let voucher_valid_until = voucher_valid_until.unwrap_or_else(|| {
            let now_utc = chrono::Utc::now();
            let floor_dt = now_utc
                + chrono::Duration::days(conflict_manager::proof_retention_floor_days(
                    &offender_id,
                ));
            let max_dt = now_utc + chrono::Duration::days(3650);
            let fp_max_dt = fingerprints
                .iter()
                .filter_map(|fp| {
                    chrono::DateTime::parse_from_rfc3339(&fp.deletable_at)
                        .ok()
                        .map(|dt| dt.with_timezone(&chrono::Utc))
                })
                .max();
            fp_max_dt
                .map_or(floor_dt, |dt| dt.clamp(floor_dt, max_dt))
                .to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
        });

        let fork_point_prev_hash = conflicting_transactions[0].prev_hash.clone();
        let ds_tag = fingerprints[0].ds_tag.clone();

        if conflicting_transactions.len() < 2 {
            return Ok(None);
        }

        let mut proof = conflict_manager::create_proof_of_double_spend(
            offender_id,
            fork_point_prev_hash,
            ds_tag,
            conflicting_transactions,
            voucher_valid_until,
            identity,
            is_test_voucher,
        )?;

        proof.fingerprints = fingerprints.to_vec();
        proof.affected_voucher_name = affected_voucher_name;
        proof.voucher_standard_uuid = voucher_standard_uuid;
        conflict_manager::resign_proof_of_double_spend(&mut proof, identity)?;

        // If we already know the proof and have resolutions, adopt them!
        if let Some(existing_entry) = self.proof_store.proofs.get(&proof.proof_id) {
            proof.resolutions = existing_entry.proof.resolutions.clone();
        }

        Ok(Some(proof))
    }

    /// Internal helper function for Layer 2 replay protection.
    ///
    /// Checks the fingerprints of the latest transactions of all incoming vouchers
    /// in a bundle against local wallet histories (`own_fingerprints.history` and
    /// `known_fingerprints.local_history`). Passive gossip (`foreign_fingerprints`)
    /// is intentionally excluded because receiving gossip about an honest spend
    /// ahead of its bundle does not mean this wallet already received the bundle.
    ///
    /// For `split` transactions, a local history match is permitted only when
    /// `voucher_store` positively proves that every stored occurrence of that split
    /// descended exclusively through its change output (`branch == 1`), meaning the
    /// incoming receiver output (`branch == 0`) has not yet been received or spent.
    pub(crate) fn check_bundle_fingerprints_against_history(
        &self,
        vouchers: &[Voucher],
    ) -> Result<(), VoucherCoreError> {
        for voucher in vouchers {
            let last_tx = voucher.transactions.last().ok_or_else(|| {
                VoucherCoreError::Validation(ValidationError::ReceivedVoucherHasNoTransactions)
            })?;

            // Calculate the relevant fingerprint (the "collision ID")
            let fingerprint =
                conflict_manager::create_fingerprint_for_transaction(last_tx, voucher)?;

            let is_known_in_history = self
                .local_fingerprints_for_tag(&fingerprint.ds_tag)
                .any(|known_fp| conflict_manager::same_spend_evidence(known_fp, &fingerprint));

            let is_known_in_store = !is_known_in_history
                && self.voucher_store.vouchers.values().any(|inst| {
                    !matches!(inst.status, VoucherStatus::Endorsed { .. })
                        && inst.voucher.transactions.iter().any(|tx| {
                            tx.t_id == fingerprint.t_id
                                && conflict_manager::create_fingerprint_for_transaction(
                                    tx,
                                    &inst.voucher,
                                )
                                .is_ok_and(|stored_fp| {
                                    stored_fp.ds_tag == fingerprint.ds_tag
                                        && conflict_manager::same_spend_evidence(
                                            &stored_fp,
                                            &fingerprint,
                                        )
                                })
                        })
                });

            if (is_known_in_history || is_known_in_store)
                && !self.is_split_known_only_via_change_branch(last_tx)
            {
                return Err(VoucherCoreError::TransactionFingerprintAlreadyKnown {
                    fingerprint_hash: fingerprint.ds_tag,
                });
            }
        }

        Ok(())
    }

    fn is_split_known_only_via_change_branch(
        &self,
        last_tx: &crate::models::voucher::Transaction,
    ) -> bool {
        if last_tx.t_type != "split" {
            return false;
        }

        let mut saw_matching_instance = false;
        for instance in self.voucher_store.vouchers.values() {
            let txs = &instance.voucher.transactions;
            for (idx, tx) in txs.iter().enumerate() {
                if tx.t_id != last_tx.t_id {
                    continue;
                }
                saw_matching_instance = true;
                let Some(next_tx) = txs.get(idx + 1) else {
                    return false;
                };
                let Some(next_eph_b58) = next_tx.sender_ephemeral_pub.as_deref() else {
                    return false;
                };
                let Ok(next_eph_bytes) = crate::services::crypto::decode_bs58_fixed::<32>(
                    next_eph_b58,
                    "sender_ephemeral_pub",
                ) else {
                    return false;
                };
                if !matches!(
                    crate::services::l2_gateway::resolve_parent_output_branch_and_commitment(
                        tx,
                        &next_eph_bytes,
                    ),
                    Ok((1, _))
                ) {
                    return false;
                }
            }
        }
        saw_matching_instance
    }

    /// Processes received fingerprints (active and implicit) and updates gossip queues and archives.
    pub fn process_received_fingerprints(
        &mut self,
        bundle_header: &TransactionBundleHeader,
        vouchers: &[Voucher],
        forwarded_fingerprints: &[TransactionFingerprint],
        quarantine_pairs: &[[TransactionFingerprint; 2]],
    ) -> Result<(), VoucherCoreError> {
        self.process_received_fingerprints_with_delta(
            bundle_header,
            vouchers,
            forwarded_fingerprints,
            quarantine_pairs,
        )?;
        Ok(())
    }

    pub(crate) fn process_received_fingerprints_with_delta(
        &mut self,
        bundle_header: &TransactionBundleHeader,
        vouchers: &[Voucher],
        forwarded_fingerprints: &[TransactionFingerprint],
        quarantine_pairs: &[[TransactionFingerprint; 2]],
    ) -> Result<ReceivedFingerprintDelta, VoucherCoreError> {
        let mut newly_added_keys: std::collections::HashSet<(String, bool)> =
            std::collections::HashSet::new();
        let mut voucher_keys: std::collections::HashSet<(String, bool)> =
            std::collections::HashSet::new();
        for v in vouchers {
            for tx in &v.transactions {
                if let Some(td) = &tx.trap_data {
                    voucher_keys.insert((td.ds_tag.clone(), v.non_redeemable_test_voucher));
                }
            }
        }
        // --- Ingress Firewall: Hard rejection if forwarded fps exceed V * 10 or quarantine pairs exceed V * 3 ---
        let max_allowed_fps =
            vouchers.len() * crate::services::bundle_processor::MAX_FINGERPRINTS_PER_VOUCHER;
        if forwarded_fingerprints.len() > max_allowed_fps {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(format!(
                    "Ingress rejected: forwarded fingerprints ({}) exceed maximum allowed ratio of {} per voucher ({})",
                    forwarded_fingerprints.len(),
                    crate::services::bundle_processor::MAX_FINGERPRINTS_PER_VOUCHER,
                    max_allowed_fps
                )),
            ));
        }
        let max_allowed_q_pairs =
            vouchers.len() * crate::services::bundle_processor::MAX_QUARANTINE_PAIRS_PER_VOUCHER;
        if quarantine_pairs.len() > max_allowed_q_pairs {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(format!(
                    "Ingress rejected: quarantine pairs ({}) exceed maximum allowed ratio of 3 pairs per voucher ({})",
                    quarantine_pairs.len(),
                    max_allowed_q_pairs
                )),
            ));
        }

        // --- Phase 1: Incoming Vouchers (Tip + Randomized Predecessor Gossip [Baustein A] -> DirectQueue, Full Chain -> local_history) ---
        use rand::seq::SliceRandom;
        const MAX_DIRECT_QUEUE: usize = 1000;
        const MAX_PREDECESSORS_PER_VOUCHER: usize = 8;
        const MAX_PREDECESSORS_PER_BUNDLE: usize = 32;
        let mut remaining_pred_budget = MAX_PREDECESSORS_PER_BUNDLE;

        for voucher in vouchers {
            let tx_count = voucher.transactions.len();
            if tx_count == 0 {
                continue;
            }
            // Tip transaction Tx_N -> DirectQueue
            let last_tx = &voucher.transactions[tx_count - 1];
            let tip_fp = conflict_manager::create_fingerprint_for_transaction(last_tx, voucher)?;
            if !conflict_manager::is_init_fingerprint(&tip_fp) {
                if !self
                    .active_gossip
                    .direct_queue
                    .iter()
                    .any(|d| conflict_manager::same_spend_evidence(&d.fingerprint, &tip_fp))
                {
                    if self.active_gossip.direct_queue.len() >= MAX_DIRECT_QUEUE {
                        self.active_gossip.direct_queue.pop_front();
                    }
                    self.active_gossip.direct_queue.push_back(
                        crate::models::conflict::DirectEntry {
                            fingerprint: tip_fp.clone(),
                            sent_to: Vec::new(),
                        },
                    );
                }
            }

            // Baustein A: collect unseen non-init predecessor hops (before updating local_history),
            // shuffle via OsRng, enqueue up to K = 8 per voucher (capped at 32 per bundle).
            if tx_count > 2 && remaining_pred_budget > 0 {
                let mut unseen_preds = Vec::new();
                for pred_tx in &voucher.transactions[1..tx_count - 1] {
                    let pred_fp =
                        conflict_manager::create_fingerprint_for_transaction(pred_tx, voucher)?;
                    if conflict_manager::is_init_fingerprint(&pred_fp) {
                        continue;
                    }
                    let already_in_history = self
                        .known_fingerprints
                        .local_history
                        .get(&pred_fp.ds_tag)
                        .is_some_and(|bucket| {
                            bucket
                                .iter()
                                .any(|e| conflict_manager::same_spend_evidence(e, &pred_fp))
                        });
                    let already_queued =
                        self.active_gossip.direct_queue.iter().any(|d| {
                            conflict_manager::same_spend_evidence(&d.fingerprint, &pred_fp)
                        });
                    if !already_in_history && !already_queued {
                        unseen_preds.push(pred_fp);
                    }
                }
                if !unseen_preds.is_empty() {
                    let mut rng = rand::rngs::OsRng;
                    unseen_preds.shuffle(&mut rng);
                    let take_n = unseen_preds
                        .len()
                        .min(MAX_PREDECESSORS_PER_VOUCHER)
                        .min(remaining_pred_budget);
                    for pred_fp in unseen_preds.into_iter().take(take_n) {
                        if !self.active_gossip.direct_queue.iter().any(|d| {
                            conflict_manager::same_spend_evidence(&d.fingerprint, &pred_fp)
                        }) {
                            if self.active_gossip.direct_queue.len() >= MAX_DIRECT_QUEUE {
                                self.active_gossip.direct_queue.pop_front();
                            }
                            self.active_gossip.direct_queue.push_back(
                                crate::models::conflict::DirectEntry {
                                    fingerprint: pred_fp,
                                    sent_to: Vec::new(),
                                },
                            );
                            remaining_pred_budget = remaining_pred_budget.saturating_sub(1);
                        }
                    }
                }
            }

            // All transactions (Tip + older) are added to local_history archive
            for tx in &voucher.transactions {
                let fp = conflict_manager::create_fingerprint_for_transaction(tx, voucher)?;
                let entry = self
                    .known_fingerprints
                    .local_history
                    .entry(fp.ds_tag.clone())
                    .or_default();
                if !entry
                    .iter()
                    .any(|e| conflict_manager::same_spend_evidence(e, &fp))
                {
                    newly_added_keys.insert((fp.ds_tag.clone(), fp.non_redeemable_test_voucher));
                    entry.push(fp);
                }
            }
        }

        // --- Phase 2: Foreign Gossip -> FreshGossipPool ---
        let local_input_bindings = self.collect_local_input_bindings();
        let mut local_keys: std::collections::HashSet<(String, bool)> = self
            .own_fingerprints
            .history
            .iter()
            .flat_map(|(tag, fps)| {
                fps.iter()
                    .map(|fp| (tag.clone(), fp.non_redeemable_test_voucher))
            })
            .chain(
                self.known_fingerprints
                    .local_history
                    .iter()
                    .flat_map(|(tag, fps)| {
                        fps.iter()
                            .map(|fp| (tag.clone(), fp.non_redeemable_test_voucher))
                    }),
            )
            .collect();
        for (tag, is_test) in local_input_bindings.ephs_by_ds_tag.keys() {
            local_keys.insert((tag.clone(), *is_test));
        }

        for fp in forwarded_fingerprints {
            if conflict_manager::is_init_fingerprint(fp)
                || !conflict_manager::verify_fingerprint_signature(fp)
            {
                continue;
            }
            if !local_input_bindings.allows(
                &fp.ds_tag,
                &fp.sender_ephemeral_pub,
                &fp.commitment_c,
                fp.non_redeemable_test_voucher,
            ) {
                continue;
            }

            let mut fp_admitted = fp.clone();
            conflict_manager::assign_local_retention_to_wire_entry(&mut fp_admitted);

            // Push to FreshGossipPool for 70% lottery on future payments (bounded FIFO)
            if !self
                .active_gossip
                .fresh_gossip_pool
                .iter()
                .any(|e| conflict_manager::same_spend_evidence(e, &fp_admitted))
            {
                const MAX_FRESH_GOSSIP_POOL: usize = 3000;
                while self.active_gossip.fresh_gossip_pool.len() >= MAX_FRESH_GOSSIP_POOL {
                    self.active_gossip.fresh_gossip_pool.pop_front();
                }
                self.active_gossip
                    .fresh_gossip_pool
                    .push_back(fp_admitted.clone());
            }

            // Also persist to foreign_fingerprints archive via rolling eviction + 256 local reserve (#15)
            let key = (
                fp_admitted.ds_tag.clone(),
                fp_admitted.non_redeemable_test_voucher,
            );
            if conflict_manager::insert_foreign_fingerprint_with_rolling_eviction(
                &mut self.known_fingerprints,
                &local_keys,
                fp_admitted,
            ) {
                newly_added_keys.insert(key);
            }
        }

        // --- Phase 3: Quarantine Pairs -> QuarantineRelayPool & Double-Spend Verification ---
        for pair in quarantine_pairs {
            let f1 = &pair[0];
            let f2 = &pair[1];
            if conflict_manager::is_init_fingerprint(f1)
                || conflict_manager::is_init_fingerprint(f2)
                || f1.non_redeemable_test_voucher != f2.non_redeemable_test_voucher
                || !crate::services::trap_manager::fingerprints_conflict(f1, f2)
            {
                continue;
            }
            if !conflict_manager::verify_fingerprint_signature(f1)
                || !conflict_manager::verify_fingerprint_signature(f2)
            {
                continue;
            }
            if crate::services::crypto::decode_bs58_fixed::<32>(
                &f1.sender_ephemeral_pub,
                "sender_ephemeral_pub",
            )
            .is_err()
            {
                continue;
            }
            if !local_input_bindings.allows(
                &f1.ds_tag,
                &f1.sender_ephemeral_pub,
                &f1.commitment_c,
                f1.non_redeemable_test_voucher,
            ) {
                continue;
            }

            let mut p0 = f1.clone();
            let mut p1 = f2.clone();
            conflict_manager::assign_local_retention_to_wire_entry(&mut p0);
            conflict_manager::assign_local_retention_to_wire_entry(&mut p1);

            self.enqueue_quarantine_relay_pair(p0.clone(), p1.clone());

            // AUDIT-01-V051-05 / #15: Record in foreign fingerprints archive via rolling eviction
            for p in [p0, p1] {
                let key = (p.ds_tag.clone(), p.non_redeemable_test_voucher);
                if conflict_manager::insert_foreign_fingerprint_with_rolling_eviction(
                    &mut self.known_fingerprints,
                    &local_keys,
                    p,
                ) {
                    newly_added_keys.insert(key);
                }
            }
        }

        Ok(ReceivedFingerprintDelta {
            newly_added_keys,
            voucher_keys,
            sender_id: bundle_header.sender_id.clone(),
        })
    }
}

fn is_terminal_settlement(voucher: &Voucher) -> bool {
    voucher
        .transactions
        .iter()
        .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim")
}

/// Encapsulated offline conflict resolution via "Earliest Wins" heuristic.
///
/// # V5 SST Protocol — Instant Quarantine via Self-Authenticating Fingerprints
///
/// ## Threat Model Boundary (accepted residual risk)
/// Admission of FOREIGN fingerprints into the winner race is restricted to
/// entries carrying a valid `layer2_signature` over the canonical
/// `HMC_TX_AUTH_V5` digest and a valid SST V5 Sigma proof. This strictly reduces the attacker class from
/// "any external peer in the P2P network" (AUDIT-01-F01) to **"actors who at
/// some point possessed the private ephemeral one-time key for this output"**
/// (e.g. the issuer or a previous holder). A former key holder can
/// technically produce signed sibling fingerprints, since they know the
/// signing secret. This is mathematically indistinguishable from a genuine
/// double spend (possession of the key = disposal authority) and matches the
/// core paradigm *„Fraud Detection, Not Prevention“*.
///
/// ARCHITECTURAL INVARIANT: Signed gossip collisions MUST immediately
/// quarantine the losing branch in real-time (milliseconds) without waiting
/// for megabyte-heavy transaction chains to arrive.
#[cfg(test)]
pub(crate) fn resolve_conflict_offline(
    voucher_store: &mut VoucherStore,
    fingerprints: &[crate::models::conflict::TransactionFingerprint],
) {
    resolve_conflict_offline_with_protected(
        voucher_store,
        fingerprints,
        &std::collections::HashSet::new(),
    );
}

pub(crate) fn resolve_conflict_offline_with_protected(
    voucher_store: &mut VoucherStore,
    fingerprints: &[crate::models::conflict::TransactionFingerprint],
    qc_protected_lids: &std::collections::HashSet<String>,
) {
    use crate::services::conflict_manager::{parse_rfc3339_nanos, strict_max_floor};

    let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
    let mut groups: std::collections::BTreeMap<
        (&str, &str, &str, bool),
        Vec<&crate::models::conflict::TransactionFingerprint>,
    > = std::collections::BTreeMap::new();
    for fp in fingerprints {
        if fp.ds_tag.is_empty()
            || fp.sender_ephemeral_pub.is_empty()
            || fp.commitment_c.is_empty()
            || fp.commitment_c == none
        {
            continue;
        }
        groups
            .entry((
                fp.ds_tag.as_str(),
                fp.sender_ephemeral_pub.as_str(),
                fp.commitment_c.as_str(),
                fp.non_redeemable_test_voucher,
            ))
            .or_default()
            .push(fp);
    }

    fn reproduces_local_tag(
        fp: &crate::models::conflict::TransactionFingerprint,
        prev_hash: &str,
        conflicting_txs: &[&crate::models::voucher::Transaction],
    ) -> bool {
        let prev_ok =
            crate::services::crypto::decode_bs58_fixed::<32>(prev_hash, "prev_hash").is_ok();
        if !prev_ok {
            return false;
        }
        let Ok(eph_bytes) = crate::services::crypto::decode_bs58_fixed::<32>(
            &fp.sender_ephemeral_pub,
            "sender_ephemeral_pub",
        ) else {
            return false;
        };
        let expected_tag_ok =
            crate::services::crypto::get_ds_tag(prev_hash, &fp.sender_ephemeral_pub)
                .is_ok_and(|t| t == fp.ds_tag);
        if !expected_tag_ok {
            return false;
        }
        conflicting_txs.iter().any(|tx| {
            tx.prev_hash == prev_hash
                && tx
                    .sender_ephemeral_pub
                    .as_deref()
                    .and_then(|eph| {
                        crate::services::crypto::decode_bs58_fixed::<32>(
                            eph,
                            "sender_ephemeral_pub",
                        )
                        .ok()
                    })
                    .is_some_and(|p| p == eph_bytes)
        })
    }

    let now_nanos = chrono::Utc::now()
        .timestamp_nanos_opt()
        .and_then(|n| u128::try_from(n).ok())
        .unwrap_or_default();

    for ((group_ds_tag, group_eph, group_c, group_is_test), group_fps) in groups {
        // --- 1. Read phase: Find the winner without mutating the store ---
        let conflicting_txs: Vec<_> = voucher_store
            .vouchers
            .values()
            .filter(|inst| inst.voucher.non_redeemable_test_voucher == group_is_test)
            .flat_map(|inst| &inst.voucher.transactions)
            .filter(|tx| {
                tx.trap_data
                    .as_ref()
                    .is_some_and(|td| td.ds_tag == group_ds_tag && td.commitment_c == group_c)
                    && tx.sender_ephemeral_pub.as_deref() == Some(group_eph)
            })
            .collect();

        if conflicting_txs.is_empty() {
            continue;
        }

        let prev_hash = &conflicting_txs[0].prev_hash;

        let earliest_local_tx_nanos = conflicting_txs
            .iter()
            .filter_map(|tx| parse_rfc3339_nanos(&tx.t_time))
            .min();
        let earliest_local_creation_nanos = voucher_store
            .vouchers
            .values()
            .filter(|inst| {
                inst.voucher.non_redeemable_test_voucher == group_is_test
                    && inst.voucher.transactions.iter().any(|tx| {
                        tx.trap_data.as_ref().is_some_and(|td| {
                            td.ds_tag == group_ds_tag && td.commitment_c == group_c
                        }) && tx.sender_ephemeral_pub.as_deref() == Some(group_eph)
                    })
            })
            .filter_map(|inst| parse_rfc3339_nanos(&inst.voucher.creation_date))
            .min();
        let mut predecessor_floor_nanos: Option<(u128, bool)> = None;
        for inst in voucher_store.vouchers.values() {
            if inst.voucher.non_redeemable_test_voucher != group_is_test {
                continue;
            }
            if let Some(pos) = inst.voucher.transactions.iter().position(|tx| {
                tx.trap_data
                    .as_ref()
                    .is_some_and(|td| td.ds_tag == group_ds_tag && td.commitment_c == group_c)
                    && tx.sender_ephemeral_pub.as_deref() == Some(group_eph)
            }) {
                if let Some(c_nanos) = parse_rfc3339_nanos(&inst.voucher.creation_date) {
                    predecessor_floor_nanos =
                        strict_max_floor(predecessor_floor_nanos, c_nanos, false);
                }
                if pos > 0
                    && let Some(p_nanos) =
                        parse_rfc3339_nanos(&inst.voucher.transactions[pos - 1].t_time)
                {
                    predecessor_floor_nanos =
                        strict_max_floor(predecessor_floor_nanos, p_nanos, true);
                }
            }
        }
        let dynamic_baseline_nanos = earliest_local_tx_nanos
            .or(earliest_local_creation_nanos)
            .map(|t| t.min(now_nanos))
            .unwrap_or(now_nanos);

        // Seed race directly from authentic local transactions (#18f-1c), immune to
        // malleated foreign fingerprints with poisoned encrypted_timestamp = 0 winning dedup.
        let mut local_tx_ids: std::collections::HashSet<&str> = std::collections::HashSet::new();
        let mut winner_id: Option<String> = None;
        let mut earliest_time = u128::MAX;
        let mut winner_is_local = false;
        let mut winner_has_cryptographic_proof = false;

        for &tx in &conflicting_txs {
            local_tx_ids.insert(tx.t_id.as_str());
            let Some(local_nanos) = parse_rfc3339_nanos(&tx.t_time) else {
                continue;
            };
            if winner_id.is_none()
                || local_nanos < earliest_time
                || (local_nanos == earliest_time
                    && winner_id
                        .as_deref()
                        .is_some_and(|curr| tx.t_id.as_str() < curr))
            {
                earliest_time = local_nanos;
                winner_id = Some(tx.t_id.clone());
                winner_is_local = true;
                winner_has_cryptographic_proof = true;
            }
        }

        for &fp in group_fps.iter().filter(|fp| {
            !local_tx_ids.contains(fp.t_id.as_str())
                && !conflict_manager::is_init_fingerprint(fp)
                && conflict_manager::verify_fingerprint_signature(fp)
                && reproduces_local_tag(fp, prev_hash, &conflicting_txs)
        }) {
            let tx = crate::models::voucher::Transaction {
                t_id: fp.t_id.clone(),
                prev_hash: prev_hash.clone(),
                ..Default::default()
            };

            if let Ok(decrypted_nanos) =
                conflict_manager::decrypt_transaction_timestamp(&tx, fp.encrypted_timestamp)
            {
                if !conflict_manager::is_plausible_conflict_timestamp(
                    decrypted_nanos,
                    predecessor_floor_nanos,
                    dynamic_baseline_nanos,
                    now_nanos,
                ) {
                    log::warn!(
                        "Ignoring gossip fingerprint '{}': implausible or below-floor timestamp.",
                        fp.t_id
                    );
                    continue;
                }
                if winner_id.is_none()
                    || decrypted_nanos < earliest_time
                    || (decrypted_nanos == earliest_time
                        && winner_id
                            .as_deref()
                            .is_some_and(|curr| fp.t_id.as_str() < curr))
                {
                    earliest_time = decrypted_nanos;
                    winner_id = Some(fp.t_id.clone());
                    winner_is_local = false;
                    winner_has_cryptographic_proof = true;
                }
            }
        }

        // --- 2. Write phase: Enforce Pool-2 single-winner exclusion or quarantine equivocation ---
        let finalized_tx_ids: std::collections::HashSet<String> = voucher_store
            .vouchers
            .values()
            .filter(|inst| {
                inst.voucher.non_redeemable_test_voucher == group_is_test
                    && qc_protected_lids.contains(&inst.local_instance_id)
            })
            .filter_map(|inst| {
                inst.voucher.transactions.iter().find_map(|tx| {
                    (tx.trap_data
                        .as_ref()
                        .is_some_and(|td| td.ds_tag == group_ds_tag && td.commitment_c == group_c)
                        && tx.sender_ephemeral_pub.as_deref() == Some(group_eph))
                    .then(|| tx.t_id.clone())
                })
            })
            .collect();
        let equivocated_finality = finalized_tx_ids.len() >= 2;
        let single_finalized_winner = if finalized_tx_ids.len() == 1 {
            finalized_tx_ids.into_iter().next()
        } else {
            None
        };
        if let Some(ref fin_id) = single_finalized_winner {
            winner_id = Some(fin_id.clone());
            winner_is_local = true;
            winner_has_cryptographic_proof = true;
        }
        let lose_reason = if equivocated_finality {
            "Conflicting L2-finalized branches (server equivocation)"
        } else if single_finalized_winner.is_some() {
            "Lost race to L2-finalized branch"
        } else {
            "Lost offline race"
        };

        drop(conflicting_txs);
        if equivocated_finality || winner_id.is_some() {
            for instance in voucher_store.vouchers.values_mut() {
                if !equivocated_finality && qc_protected_lids.contains(&instance.local_instance_id)
                {
                    continue;
                }
                if instance.voucher.non_redeemable_test_voucher != group_is_test {
                    continue;
                }
                if let Some(tx) = instance.voucher.transactions.iter().find(|tx| {
                    tx.trap_data
                        .as_ref()
                        .is_some_and(|td| td.ds_tag == group_ds_tag && td.commitment_c == group_c)
                        && tx.sender_ephemeral_pub.as_deref() == Some(group_eph)
                }) {
                    let is_winner =
                        !equivocated_finality && winner_id.as_deref().is_some_and(|w| tx.t_id == w);
                    let prev_status = instance.status.clone();
                    let terminal_archived = matches!(prev_status, VoucherStatus::Archived)
                        && is_terminal_settlement(&instance.voucher);

                    if !equivocated_finality
                        && !winner_is_local
                        && !winner_has_cryptographic_proof
                        && matches!(
                            prev_status,
                            VoucherStatus::Active
                                | VoucherStatus::Expired
                                | VoucherStatus::PendingReconciliation { .. }
                        )
                    {
                        log::warn!(
                            "Possession priority: local active/pending/expired voucher '{}' retained; unconfirmed foreign gossip fingerprint '{:?}' cannot quarantine without verified double-spend proof.",
                            instance.voucher.voucher_id,
                            winner_id
                        );
                        continue;
                    }

                    let next_status = match &prev_status {
                        VoucherStatus::Active => Some(if is_winner {
                            VoucherStatus::Active
                        } else {
                            VoucherStatus::Quarantined {
                                reason: lose_reason.to_string(),
                                conflict_tx_id: Some(tx.t_id.clone()),
                            }
                        }),
                        VoucherStatus::Expired => {
                            (!is_winner).then(|| VoucherStatus::Quarantined {
                                reason: lose_reason.to_string(),
                                conflict_tx_id: Some(tx.t_id.clone()),
                            })
                        }
                        VoucherStatus::Archived if terminal_archived && !is_winner => {
                            Some(VoucherStatus::Quarantined {
                                reason: lose_reason.to_string(),
                                conflict_tx_id: Some(tx.t_id.clone()),
                            })
                        }
                        VoucherStatus::PendingReconciliation { .. }
                        | VoucherStatus::Endorsed { .. }
                        | VoucherStatus::Quarantined { .. }
                            if !is_winner =>
                        {
                            Some(VoucherStatus::Quarantined {
                                reason: lose_reason.to_string(),
                                conflict_tx_id: Some(tx.t_id.clone()),
                            })
                        }
                        _ => None,
                    };
                    if let Some(status) = next_status {
                        instance.status = status;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod block_3c_tests {
    use super::*;
    use crate::models::profile::PublicProfile;
    use crate::models::voucher::{Transaction, ValueDefinition, Voucher};
    use crate::services::crypto;
    use crate::test_utils::{
        ACTORS, FREETALER_STANDARD, create_custom_standard, create_voucher_for_manipulation,
        make_signed_fingerprint, setup_in_memory_wallet,
    };
    use crate::{NewVoucherData, VoucherInstance};
    use chrono::Duration;
    use ed25519_dalek::SigningKey;

    fn make_20_year_voucher_with_past_spend(
        owner: &UserIdentity,
        created_days_ago: i64,
        spend_days_ago: i64,
    ) -> (
        Voucher,
        String,
        TransactionFingerprint,
        Transaction,
        crypto::EphemeralKey,
    ) {
        let (std_def, std_hash) = create_custom_standard(&FREETALER_STANDARD.0, |s| {
            s.immutable.issuance.validity_duration_range = vec!["P1M".into(), "P10Y".into()];
        });
        let created_dt = chrono::Utc::now() - Duration::days(created_days_ago);
        let valid_until_dt = created_dt + Duration::days(365 * 6);
        let mut v = create_voucher_for_manipulation(
            NewVoucherData {
                validity_duration: Some("P6Y".into()),
                non_redeemable_test_voucher: true,
                creator_profile: PublicProfile {
                    id: Some(owner.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "10".into(),
                    ..Default::default()
                },
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &owner.signing_key,
        );
        v.creation_date = created_dt.to_rfc3339();
        v.valid_until = valid_until_dt.to_rfc3339();
        v.transactions[0].t_time = created_dt.to_rfc3339();

        let prev_hash = v.transactions[0].t_id.clone();
        let eph_key = crypto::derive_owned_ephemeral_key(&owner.signing_key, &[0x51; 32]).unwrap();
        let eph_pub_b58 = bs58::encode(eph_key.verifying_key().to_bytes()).into_string();
        let ds_tag = crypto::get_ds_tag(&prev_hash, &eph_pub_b58).unwrap();

        let spend_dt = chrono::Utc::now() - Duration::days(spend_days_ago);
        let mut spend_tx = Transaction {
            t_id: String::new(),
            t_type: "transfer".into(),
            prev_hash: prev_hash.clone(),
            amount: "10".into(),
            t_time: spend_dt.to_rfc3339(),
            sender_ephemeral_pub: Some(eph_pub_b58.clone()),
            ..Default::default()
        };
        let t_id = crypto::get_hash(crate::services::utils::to_canonical_json(&spend_tx).unwrap());
        let t_id_bytes = crypto::decode_bs58_fixed::<32>(&t_id, "t_id").unwrap();
        spend_tx.t_id = t_id.clone();
        let blinding_h = eph_key.blinding_scalar().unwrap();
        let e_pt = eph_key.public_point().unwrap();
        let c_pt = eph_key.commitment_point().unwrap();
        let pg_commit = crate::services::l2_gateway::privacy_guard_commitment(None);
        let trap = crate::services::trap_manager::generate_sst_v5_proof(
            &owner.signing_key,
            &blinding_h,
            &e_pt,
            &c_pt,
            &ds_tag,
            &t_id,
            &pg_commit,
        )
        .unwrap();
        spend_tx.trap_data = Some(trap);
        let enc_ts = conflict_manager::encrypt_transaction_timestamp(&spend_tx).unwrap();
        let created_ms = crate::services::utils::parse_timestamp_ms(&spend_tx.t_time).unwrap();
        let l2_vid = crate::services::l2_gateway::extract_layer2_voucher_id(&v).unwrap();
        let payload_hash = crate::services::l2_gateway::calculate_l2_payload_hash_raw(
            &l2_vid,
            &ds_tag,
            &t_id_bytes,
            &eph_key.verifying_key().to_bytes(),
            &spend_tx.trap_data.as_ref().unwrap().commitment_c,
            &spend_tx.trap_data.as_ref().unwrap().trap_p,
            &spend_tx.trap_data.as_ref().unwrap().sigma_c,
            &spend_tx.trap_data.as_ref().unwrap().sigma_z_x,
            &spend_tx.trap_data.as_ref().unwrap().sigma_z_h,
            enc_ts,
            created_ms,
            None,
            &pg_commit,
            false,
        );
        let l2_sig = bs58::encode(eph_key.sign(&payload_hash).to_bytes()).into_string();
        spend_tx.layer2_signature = Some(l2_sig);
        v.transactions.push(spend_tx.clone());

        let fp = conflict_manager::create_fingerprint_for_transaction(&spend_tx, &v).unwrap();
        assert!(
            conflict_manager::verify_fingerprint_signature(&fp),
            "test fixture fp_local must pass verify_fingerprint_signature"
        );
        let local_id = Wallet::calculate_local_instance_id(&v, &owner.user_id).unwrap();
        (v, local_id, fp, spend_tx, eph_key)
    }

    fn make_competing_fp_same_key(
        owner_sk: &SigningKey,
        eph_key: &crypto::EphemeralKey,
        prev_hash: &str,
        ds_tag: &str,
        t_id_bytes: [u8; 32],
        ts_nanos: u128,
        valid_until: &str,
    ) -> TransactionFingerprint {
        let t_id = bs58::encode(t_id_bytes).into_string();
        let pg_commit = crate::services::l2_gateway::privacy_guard_commitment(None);
        let trap = crate::services::trap_manager::generate_sst_v5_proof(
            owner_sk,
            &eph_key.blinding_scalar().unwrap(),
            &eph_key.public_point().unwrap(),
            &eph_key.commitment_point().unwrap(),
            ds_tag,
            &t_id,
            &pg_commit,
        )
        .unwrap();
        let dummy_tx = Transaction {
            t_id: t_id.clone(),
            prev_hash: prev_hash.to_string(),
            t_time: chrono::DateTime::from_timestamp_nanos(ts_nanos as i64).to_rfc3339(),
            ..Default::default()
        };
        let enc_ts = if ts_nanos == 0 {
            // Encrypted value representing year-1970 decoy (decrypted_nanos == 0)
            conflict_manager::encrypt_transaction_timestamp(&Transaction {
                t_id: t_id.clone(),
                prev_hash: prev_hash.to_string(),
                t_time: "1970-01-01T00:00:00Z".into(),
                ..Default::default()
            })
            .unwrap()
        } else {
            conflict_manager::encrypt_transaction_timestamp(&dummy_tx).unwrap()
        };
        let created_ms = (ts_nanos / 1_000_000) as u64;
        let payload_hash = crate::services::l2_gateway::calculate_l2_payload_hash_raw(
            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER,
            ds_tag,
            &t_id_bytes,
            &eph_key.verifying_key().to_bytes(),
            &trap.commitment_c,
            &trap.trap_p,
            &trap.sigma_c,
            &trap.sigma_z_x,
            &trap.sigma_z_h,
            enc_ts,
            created_ms,
            None,
            &pg_commit,
            false,
        );
        let sig = bs58::encode(eph_key.sign(&payload_hash).to_bytes()).into_string();
        let fp = TransactionFingerprint {
            ds_tag: ds_tag.to_string(),
            t_id,
            encrypted_timestamp: enc_ts,
            layer2_signature: sig,
            sender_ephemeral_pub: bs58::encode(eph_key.verifying_key().to_bytes()).into_string(),
            deletable_at: valid_until.to_string(),
            commitment_c: trap.commitment_c,
            trap_p: trap.trap_p,
            sigma_c: trap.sigma_c,
            sigma_z_x: trap.sigma_z_x,
            sigma_z_h: trap.sigma_z_h,
            layer2_voucher_id: crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER.to_string(),
            privacy_guard_hash: pg_commit,
            created_at_ms: created_ms,
            non_redeemable_test_voucher: false,
        };
        assert!(
            conflict_manager::verify_fingerprint_signature(&fp),
            "test fixture competing fp must pass verify_fingerprint_signature"
        );
        fp
    }

    #[test]
    fn test_s3_12_foreign_gossip_skips_corrupt_archive_during_proof_creation() {
        let dir = tempfile::tempdir().unwrap();
        let archive_dir = dir.path().join("archive");
        let corrupt_voucher_dir = archive_dir.join("corrupt-v-id");
        std::fs::create_dir_all(&corrupt_voucher_dir).unwrap();
        // Writing an invalid file in an archive subdir forces any archive scan to fail!
        std::fs::write(corrupt_voucher_dir.join("broken.json.enc"), b"corrupt").unwrap();
        let archive =
            crate::archive::file_archive::FileVoucherArchive::with_key(&archive_dir, [0x11; 32]);

        let bob = &ACTORS.bob.identity;
        let wallet = setup_in_memory_wallet(bob);
        // Foreign conflict (bob has no local voucher / local_history for this ds_tag).
        let foreign_sk = SigningKey::from_bytes(&[0x91; 32]);
        let eph = crypto::derive_owned_ephemeral_key(&foreign_sk, &[0x92; 32]).unwrap();
        let prev_hash = bs58::encode([0x87u8; 32]).into_string();
        let eph_pub_b58 = bs58::encode(eph.verifying_key().to_bytes()).into_string();
        let ds_tag = crypto::get_ds_tag(&prev_hash, &eph_pub_b58).unwrap();
        let fp1 = make_competing_fp_same_key(
            &foreign_sk,
            &eph,
            &prev_hash,
            &ds_tag,
            [0x12u8; 32],
            1_700_000_000_000_000_000,
            "2030-01-01T00:00:00Z",
        );
        let fp2 = make_competing_fp_same_key(
            &foreign_sk,
            &eph,
            &prev_hash,
            &ds_tag,
            [0x13u8; 32],
            1_700_000_100_000_000_000,
            "2030-01-01T00:00:00Z",
        );
        let _ = make_signed_fingerprint;
        let proof_res = wallet.verify_and_create_proof(bob, &[fp1, fp2], Some(&archive));
        assert!(
            proof_res.as_ref().is_ok_and(|p| p.is_some()),
            "foreign gossip proof verification must skip archive entirely and build witness proof, got: {proof_res:?}"
        );
    }

    #[test]
    fn test_16a_predecessor_floor_allows_540_day_causal_conflict_without_365d_clip() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let (v_local, lid, fp_local, tx_local, eph_key) =
            make_20_year_voucher_with_past_spend(alice, 700, 10);
        let foreign_ts = (chrono::Utc::now() - Duration::days(540))
            .timestamp_nanos_opt()
            .unwrap() as u128;
        let fp_foreign_540d = make_competing_fp_same_key(
            &alice.signing_key,
            &eph_key,
            &tx_local.prev_hash,
            &fp_local.ds_tag,
            [0x62u8; 32],
            foreign_ts,
            &v_local.valid_until,
        );

        let mut bob_wallet = setup_in_memory_wallet(bob);
        bob_wallet.voucher_store.vouchers.insert(
            lid.clone(),
            VoucherInstance {
                voucher: v_local,
                status: VoucherStatus::Active,
                local_instance_id: lid.clone(),
            },
        );
        resolve_conflict_offline_with_protected(
            &mut bob_wallet.voucher_store,
            &[fp_local, fp_foreign_540d],
            &std::collections::HashSet::new(),
        );
        assert!(
            matches!(
                bob_wallet.voucher_store.vouchers.get(&lid).unwrap().status,
                VoucherStatus::Quarantined { .. }
            ),
            "540-day-old competing causal branch (>365d ago, still after creation_date) must win and quarantine the 10-day-old branch"
        );
    }

    #[test]
    fn test_16b_17_branch_fork_drops_1970_decoy_and_preserves_earliest_winner() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let (v_local, lid, fp_local, tx_local, eph_key) =
            make_20_year_voucher_with_past_spend(alice, 100, 1);

        // Genuine earliest winner with lexicographically LARGE t_id (starts with high bytes -> 'z'..)
        let earliest_ts = (chrono::Utc::now() - Duration::days(20))
            .timestamp_nanos_opt()
            .unwrap() as u128;
        let earliest_tid = [0xFEu8; 32];
        let fp_earliest = make_competing_fp_same_key(
            &alice.signing_key,
            &eph_key,
            &tx_local.prev_hash,
            &fp_local.ds_tag,
            earliest_tid,
            earliest_ts,
            &v_local.valid_until,
        );
        // 1970 forged decoy (decrypted_nanos == 0) with small t_id (0x01...)
        let fp_1970 = make_competing_fp_same_key(
            &alice.signing_key,
            &eph_key,
            &tx_local.prev_hash,
            &fp_local.ds_tag,
            [0x01u8; 32],
            0,
            &v_local.valid_until,
        );

        let mut all_fps = vec![fp_1970.clone(), fp_earliest.clone(), fp_local.clone()];
        // Add 15 later valid branches (10 hours ago .. 2 hours ago) with smaller lexicographical t_ids
        for idx in 2u8..17u8 {
            let later_ts = (chrono::Utc::now() - Duration::days(5) + Duration::hours(idx as i64))
                .timestamp_nanos_opt()
                .unwrap() as u128;
            all_fps.push(make_competing_fp_same_key(
                &alice.signing_key,
                &eph_key,
                &tx_local.prev_hash,
                &fp_local.ds_tag,
                [idx; 32],
                later_ts,
                &v_local.valid_until,
            ));
        }

        let mut bob_wallet = setup_in_memory_wallet(bob);
        bob_wallet.voucher_store.vouchers.insert(
            lid,
            VoucherInstance {
                voucher: v_local,
                status: VoucherStatus::Active,
                local_instance_id: "lid".into(),
            },
        );
        let proof = bob_wallet
            .verify_and_create_proof(bob, &all_fps, None)
            .unwrap()
            .expect("17-branch fork must produce proof");
        assert!(
            proof
                .fingerprints
                .iter()
                .any(|fp| fp.t_id == fp_earliest.t_id),
            "genuine earliest branch must survive 16-branch cap instead of being truncated by lexicographical order"
        );
        assert!(
            !proof.fingerprints.iter().any(|fp| fp.t_id == fp_1970.t_id),
            "implausible 1970 decoy must be evicted before genuine branches"
        );
    }

    #[test]
    fn test_16c_placeholder_to_full_proof_upgrade_extends_deletable_at_to_valid_until() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (v_local, _, fp1, tx1, eph_key) = make_20_year_voucher_with_past_spend(alice, 30, 2);
        let later_ts = (chrono::Utc::now() - Duration::days(1))
            .timestamp_nanos_opt()
            .unwrap() as u128;
        let mut full_tx2 = tx1.clone();
        full_tx2.t_id = String::new();
        full_tx2.trap_data = None;
        full_tx2.layer2_signature = None;
        full_tx2.privacy_guard = None;
        full_tx2.sender_identity_signature = None;
        full_tx2.t_time = chrono::DateTime::from_timestamp_nanos(later_ts as i64).to_rfc3339();
        let tx2_tid =
            crypto::get_hash(crate::services::utils::to_canonical_json(&full_tx2).unwrap());
        let tx2_tid_bytes = crypto::decode_bs58_fixed::<32>(&tx2_tid, "tx2_tid").unwrap();
        full_tx2.t_id = tx2_tid;
        let fp2 = make_competing_fp_same_key(
            &alice.signing_key,
            &eph_key,
            &tx1.prev_hash,
            &fp1.ds_tag,
            tx2_tid_bytes,
            later_ts,
            &v_local.valid_until,
        );

        let short_del = (chrono::Utc::now() + Duration::days(400))
            .to_rfc3339_opts(chrono::SecondsFormat::Micros, true);
        let bob_wallet = setup_in_memory_wallet(bob);
        let mut ph_proof = bob_wallet
            .verify_and_create_proof(bob, &[fp1.clone(), fp2.clone()], None)
            .unwrap()
            .unwrap();
        ph_proof.deletable_at = short_del;

        let mut witness = setup_in_memory_wallet(charlie);
        witness
            .import_proof_with_priority(ph_proof.clone(), |_| false)
            .unwrap();

        let long_del = (chrono::Utc::now() + Duration::days(2200))
            .to_rfc3339_opts(chrono::SecondsFormat::Micros, true);
        full_tx2.trap_data = Some(crate::services::trap_manager::trap_data_from_fingerprint(
            &fp2,
        ));
        full_tx2.layer2_signature = Some(fp2.layer2_signature.clone());
        let mut full_proof = conflict_manager::create_proof_of_double_spend(
            ph_proof.offender_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![tx1, full_tx2],
            long_del.clone(),
            bob,
            false,
        )
        .unwrap();
        full_proof.fingerprints = vec![fp1, fp2];
        conflict_manager::resign_proof_of_double_spend(&mut full_proof, bob).unwrap();
        witness
            .import_proof_with_priority(full_proof, |_| false)
            .unwrap();

        let stored = witness.proof_store.proofs.values().next().unwrap();
        let stored_dt = chrono::DateTime::parse_from_rfc3339(&stored.proof.deletable_at).unwrap();
        let long_dt = chrono::DateTime::parse_from_rfc3339(&long_del).unwrap();
        assert!(
            stored_dt >= long_dt - Duration::seconds(5),
            "placeholder -> full upgrade must extend deletable_at to real valid_until (~1800d), got {}",
            stored.proof.deletable_at
        );
    }

    #[test]
    fn test_15_phase2_cleanup_preserves_all_local_history_and_enforces_foreign_budget() {
        let seed_wallet = || {
            let mut wallet = setup_in_memory_wallet(&ACTORS.alice.identity);
            for i in 0..12_000u64 {
                let mut b = [0u8; 32];
                b[..8].copy_from_slice(&i.to_le_bytes());
                let tag = bs58::encode(b).into_string();
                let mut fp =
                    crate::test_utils::make_signed_fingerprint(&tag, &tag, 10 + u128::from(i));
                fp.deletable_at = "2040-01-01T00:00:00Z".into();
                wallet
                    .known_fingerprints
                    .local_history
                    .insert(tag, vec![fp]);
            }
            for i in 0..500u64 {
                let mut b = [0x99u8; 32];
                b[..8].copy_from_slice(&i.to_le_bytes());
                let tag = bs58::encode(b).into_string();
                let mut fp =
                    crate::test_utils::make_signed_fingerprint(&tag, &tag, 100_000 + u128::from(i));
                fp.deletable_at = "2040-01-01T00:00:00Z".into();
                wallet
                    .known_fingerprints
                    .foreign_fingerprints
                    .insert(tag, vec![fp]);
            }
            wallet
        };

        // M5: `foreign_fingerprints` budget is decoupled from `local_history` size.
        let mut w_under = seed_wallet();
        let report_under_cap = w_under.run_storage_cleanup(Some(10_000), 50).unwrap();
        assert_eq!(
            report_under_cap.limit_based_fingerprints_removed, 0,
            "12k local_history entries must not starve a 10k foreign budget when only 500 foreign entries exist"
        );

        let mut w_over = seed_wallet();
        let report = w_over.run_storage_cleanup(Some(300), 50).unwrap();
        assert_eq!(
            report.limit_based_fingerprints_removed, 200,
            "Excess foreign fingerprints above decoupled max_foreign=300 must be evicted while keeping local_history untouched"
        );
        let local_after: usize = w_over
            .known_fingerprints
            .local_history
            .values()
            .map(Vec::len)
            .sum();
        let foreign_after: usize = w_over
            .known_fingerprints
            .foreign_fingerprints
            .values()
            .map(Vec::len)
            .sum();
        assert_eq!(
            local_after, 12_000,
            "Phase 2 must NEVER delete local_history entries"
        );
        assert_eq!(
            foreign_after, 300,
            "Phase 2 must enforce decoupled foreign budget down to 300 while ignoring local_history count"
        );
    }

    #[test]
    fn test_15_rolling_eviction_at_10k_and_local_reserve_256() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(bob);

        let (v_local, lid, fp_local, tx_local, eph_key) =
            make_20_year_voucher_with_past_spend(alice, 30, 2);
        wallet.voucher_store.vouchers.insert(
            lid.clone(),
            VoucherInstance {
                voucher: v_local.clone(),
                status: VoucherStatus::Active,
                local_instance_id: lid,
            },
        );
        wallet
            .known_fingerprints
            .local_history
            .insert(fp_local.ds_tag.clone(), vec![fp_local.clone()]);

        // Pre-fill foreign_fingerprints with 10_000 non-local entries across unique ds_tags.
        for i in 0..conflict_manager::MAX_TOTAL_FOREIGN_FINGERPRINTS {
            let mut b = [0x44u8; 32];
            b[..8].copy_from_slice(&(i as u64).to_le_bytes());
            let tag = bs58::encode(b).into_string();
            let mut fp = TransactionFingerprint {
                ds_tag: tag.clone(),
                t_id: tag.clone(),
                deletable_at: format!("{:04}-01-01T00:00:00Z", 2030 + (i % 50)),
                ..Default::default()
            };
            // Deterministic increasing dates so eviction order is clear.
            if i == 0 {
                fp.deletable_at = "2028-01-01T00:00:00Z".into();
            }
            wallet
                .known_fingerprints
                .foreign_fingerprints
                .insert(tag, vec![fp]);
        }

        // 1. New pure-foreign gossip must NOT freeze at 10k; it rolls in via eviction.
        let header = crate::models::profile::TransactionBundleHeader {
            sender_id: alice.user_id.clone(),
            ..Default::default()
        };
        let mut fresh_foreign =
            make_signed_fingerprint("fresh_foreign_post_10k", "fresh_tx_1", 123);
        fresh_foreign.deletable_at = "2099-01-01T00:00:00Z".into();
        wallet
            .process_received_fingerprints(
                &header,
                std::slice::from_ref(&v_local),
                std::slice::from_ref(&fresh_foreign),
                &[],
            )
            .unwrap();
        assert!(
            wallet
                .known_fingerprints
                .foreign_fingerprints
                .get(&fresh_foreign.ds_tag)
                .is_some_and(|v| v.iter().any(|f| f.t_id == fresh_foreign.t_id)),
            "10k foreign pool must use rolling eviction instead of dropping new gossip"
        );

        // 2. A locally-matching foreign conflict fingerprint must be admitted via
        //    admit_foreign_fingerprint, process_received_fingerprints, and import_foreign_fingerprints_with_local_keys.
        let competing_1 = make_competing_fp_same_key(
            &alice.signing_key,
            &eph_key,
            &tx_local.prev_hash,
            &fp_local.ds_tag,
            [0x71u8; 32],
            (chrono::Utc::now() - Duration::days(1))
                .timestamp_nanos_opt()
                .unwrap() as u128,
            &v_local.valid_until,
        );
        assert!(
            wallet.admit_foreign_fingerprint(competing_1.clone()),
            "admit_foreign_fingerprint must admit locally-matching conflict despite 10k non-local entries"
        );

        let competing_2 = make_competing_fp_same_key(
            &alice.signing_key,
            &eph_key,
            &tx_local.prev_hash,
            &fp_local.ds_tag,
            [0x72u8; 32],
            (chrono::Utc::now() - Duration::days(1))
                .timestamp_nanos_opt()
                .unwrap() as u128,
            &v_local.valid_until,
        );
        let mut map = std::collections::HashMap::new();
        map.insert(competing_2.ds_tag.clone(), vec![competing_2.clone()]);
        let raw = serde_json::to_vec(&map).unwrap();
        let bindings = wallet.collect_local_input_bindings();
        let imported = conflict_manager::import_foreign_fingerprints_with_local_keys(
            &mut wallet.known_fingerprints,
            &raw,
            Some(&bindings),
        )
        .unwrap();
        assert_eq!(
            imported, 1,
            "import_foreign_fingerprints_with_local_keys must admit locally-matching conflict despite 10k pool"
        );
    }

    #[test]
    fn test_15_check_bundle_fingerprints_checks_non_endorsed_voucher_store_directly() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(bob);
        let (v_active, lid_active, _, _, _) = make_20_year_voucher_with_past_spend(alice, 30, 2);
        let (v_endorsed, lid_endorsed, _, _, _) =
            make_20_year_voucher_with_past_spend(&ACTORS.charlie.identity, 20, 1);

        // Intentionally leave local_history and own_fingerprints empty to prove voucher_store check.
        wallet.voucher_store.vouchers.insert(
            lid_active.clone(),
            VoucherInstance {
                voucher: v_active.clone(),
                status: VoucherStatus::Active,
                local_instance_id: lid_active,
            },
        );
        wallet.voucher_store.vouchers.insert(
            lid_endorsed.clone(),
            VoucherInstance {
                voucher: v_endorsed.clone(),
                status: VoucherStatus::Endorsed {
                    role: "guarantor".into(),
                },
                local_instance_id: lid_endorsed,
            },
        );

        let err = wallet
            .check_bundle_fingerprints_against_history(&[v_active])
            .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::TransactionFingerprintAlreadyKnown { .. }
            ),
            "Active voucher tip in voucher_store must block replay even if local_history is empty, got: {err:?}"
        );

        assert!(
            wallet
                .check_bundle_fingerprints_against_history(&[v_endorsed])
                .is_ok(),
            "Endorsed historical copy must NOT trigger local replay rejection"
        );
    }
}

#[cfg(test)]
mod block_3f_tests {
    use super::*;
    use crate::models::profile::PublicProfile;
    use crate::models::voucher::{Transaction, ValueDefinition, Voucher};
    use crate::services::conflict_manager;
    use crate::test_utils::{
        ACTORS, REGULAR_TEST_STANDARD, create_voucher_for_manipulation, derive_holder_key,
        setup_in_memory_wallet, setup_service_with_profile,
    };
    use crate::{NewVoucherData, VoucherInstance};
    use chrono::Duration;
    use tempfile::tempdir;

    fn make_two_conflicting_public_txs(
        alice: &UserIdentity,
    ) -> (
        Voucher,
        Transaction,
        Transaction,
        TransactionFingerprint,
        TransactionFingerprint,
    ) {
        let (std_def, std_hash) = (*REGULAR_TEST_STANDARD).clone();
        let v0 = create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        );
        let holder = derive_holder_key(&v0, &alice.signing_key);
        let (v1, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &holder,
            &ACTORS.bob.identity.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let (v2, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &holder,
            &ACTORS.charlie.identity.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let tx1 = v1.transactions[1].clone();
        let tx2 = v2.transactions[1].clone();
        let fp1 = conflict_manager::create_fingerprint_for_transaction(&tx1, &v1).unwrap();
        let fp2 = conflict_manager::create_fingerprint_for_transaction(&tx2, &v2).unwrap();
        (v1, tx1, tx2, fp1, fp2)
    }

    #[test]
    fn test_17b_verify_reporter_signature_covers_metadata_and_rejects_future_timestamp() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let reporter = &ACTORS.bob.identity;
        let (_v, tx1, tx2, fp1, fp2) = make_two_conflicting_public_txs(alice);
        let ds_tag = fp1.ds_tag.clone();

        let mut proof = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            ds_tag.clone(),
            vec![tx1.clone(), tx2.clone()],
            (chrono::Utc::now() + Duration::days(365)).to_rfc3339(),
            reporter,
            false,
        )
        .unwrap();
        // Baseline without mutation verifies; mutating deletable_at stays valid.
        assert_eq!(conflict_manager::verify_reporter_signature(&proof), Ok(()));

        let mut tampered_meta = proof.clone();
        tampered_meta.affected_voucher_name = Some("Spoofed".into());
        assert!(
            matches!(
                conflict_manager::verify_reporter_signature(&tampered_meta),
                Err(VoucherCoreError::ProofImport(_))
            ),
            "#17b: Mutating affected_voucher_name MUST invalidate reporter_signature"
        );

        let mut tampered_fps = proof.clone();
        tampered_fps.fingerprints = vec![fp1, fp2];
        assert!(
            matches!(
                conflict_manager::verify_reporter_signature(&tampered_fps),
                Err(VoucherCoreError::ProofImport(_))
            ),
            "#17b: Appending fingerprints after signing MUST invalidate reporter_signature"
        );

        proof.report_timestamp = (chrono::Utc::now() + Duration::minutes(10)).to_rfc3339();
        let digest = conflict_manager::derive_proof_id(&alice.user_id, &ds_tag, false).unwrap();
        let _ = digest;
        assert!(
            matches!(
                conflict_manager::verify_reporter_signature(&proof),
                Err(VoucherCoreError::ProofImport(_))
            ),
            "#17b: Future report_timestamp (>5m) MUST be rejected fail-closed"
        );
    }

    #[test]
    fn test_4_non_exact_placeholder_and_duplicate_fp_bijection_rejected() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let reporter = &ACTORS.bob.identity;
        let (_v, tx1, tx2, fp1, fp2) = make_two_conflicting_public_txs(alice);

        let mut forged_type = tx2.clone();
        forged_type.t_type = "fake_placeholder_v2".into();
        let mut proof_bad_type = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![tx1.clone(), forged_type],
            (chrono::Utc::now() + Duration::days(365)).to_rfc3339(),
            reporter,
            false,
        )
        .unwrap();
        proof_bad_type.fingerprints = vec![fp1.clone(), fp2.clone()];
        let err_type = conflict_manager::verify_proof_structure(&proof_bad_type).unwrap_err();
        assert!(
            matches!(err_type, VoucherCoreError::ProofImport(_)),
            "#4: Non-allowlisted t_type 'fake_placeholder_v2' MUST be rejected, got: {err_type:?}"
        );

        let mut proof_dup_fp = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![tx1.clone(), tx2.clone()],
            (chrono::Utc::now() + Duration::days(365)).to_rfc3339(),
            reporter,
            false,
        )
        .unwrap();
        let mut extra_fp = fp2.clone();
        extra_fp.created_at_ms += 1;
        proof_dup_fp.fingerprints = vec![fp1.clone(), fp2.clone(), extra_fp];
        let err_bij = conflict_manager::verify_proof_structure(&proof_dup_fp).unwrap_err();
        assert!(
            matches!(err_bij, VoucherCoreError::ProofImport(_)),
            "#4: Extra/duplicate fingerprint violating 1-to-1 bijection MUST be rejected, got: {err_bij:?}"
        );

        let mut mismatch_tx = tx1;
        mismatch_tx.t_time = (chrono::Utc::now() + Duration::seconds(15)).to_rfc3339();
        assert!(
            !conflict_manager::fingerprint_matches_transaction(&fp1, &mismatch_tx),
            "#4: Mismatched tx/fingerprint timestamp MUST fail fingerprint_matches_transaction"
        );
    }

    #[test]
    fn test_4_gate4_mixed_placeholder_and_unsigned_fake_tx_rejected() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let reporter = &ACTORS.charlie.identity;
        let (v1, tx1, mut tx_fake, fp1, fp2) = make_two_conflicting_public_txs(alice);

        let ph_tx1 = Transaction {
            t_id: fp1.t_id.clone(),
            prev_hash: tx1.prev_hash.clone(),
            t_type: "gossip_soft_placeholder".into(),
            sender_ephemeral_pub: Some(fp1.sender_ephemeral_pub.clone()),
            layer2_signature: Some(fp1.layer2_signature.clone()),
            trap_data: Some(crate::services::trap_manager::trap_data_from_fingerprint(
                &fp1,
            )),
            ..Default::default()
        };
        // Mutate tx_fake.amount without touching fp2 fields so Gates 1-3 (structure, reporter sig,
        // SST V5 extraction) pass, forcing Gate 4 (WITH local voucher and WITHOUT local context)
        // to detect the forged transaction!
        tx_fake.amount = "999999.00".into();

        let mut proof = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![ph_tx1, tx_fake],
            v1.valid_until.clone(),
            reporter,
            false,
        )
        .unwrap();
        proof.fingerprints = vec![fp1, fp2];
        conflict_manager::resign_proof_of_double_spend(&mut proof, reporter).unwrap();

        // Case A: Local context present (voucher in wallet_store) -> Gate 4 must verify tx_fake & reject!
        let mut w_local = setup_in_memory_wallet(bob);
        w_local.voucher_store.vouchers.insert(
            "v1-lid".into(),
            VoucherInstance {
                voucher: v1,
                status: VoucherStatus::Active,
                local_instance_id: "v1-lid".into(),
            },
        );
        let err_local = w_local.import_proof(proof.clone()).unwrap_err();
        assert!(
            matches!(
                err_local,
                VoucherCoreError::Wallet(crate::error::WalletError::InvariantViolation { .. })
                    | VoucherCoreError::Validation(
                        crate::error::ValidationError::MismatchedTransactionId { .. }
                    )
            ),
            "#4: Mixed proof with placeholder + forged non-placeholder MUST be rejected WITH local context, got: {err_local:?}"
        );

        // Case B: NoLocalContext witness -> Gate 4 must still run verify_transaction_core_integrity on tx_fake!
        let mut w_witness = setup_in_memory_wallet(bob);
        let err_witness = w_witness.import_proof(proof).unwrap_err();
        assert!(
            matches!(
                err_witness,
                VoucherCoreError::Wallet(crate::error::WalletError::InvariantViolation { .. })
                    | VoucherCoreError::Validation(
                        crate::error::ValidationError::MismatchedTransactionId { .. }
                    )
            ),
            "#4: Mixed proof with placeholder + forged non-placeholder MUST be rejected WITHOUT local context, got: {err_witness:?}"
        );
    }

    #[test]
    fn test_17b_merge_mismatched_test_voucher_rejected_and_resigns_via_app_import() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (*REGULAR_TEST_STANDARD).clone();
        let v0 = create_voucher_for_manipulation(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        );
        let holder = derive_holder_key(&v0, &alice.signing_key);
        let (v1, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &holder,
            &bob.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let (v2, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &holder,
            &charlie.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let (v3, _) = Voucher::create_transaction(
            &v0,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &holder,
            &ACTORS.guarantor1.identity.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let tx1 = v1.transactions[1].clone();
        let tx2 = v2.transactions[1].clone();
        let tx3 = v3.transactions[1].clone();
        let fp1 = conflict_manager::create_fingerprint_for_transaction(&tx1, &v1).unwrap();
        let fp2 = conflict_manager::create_fingerprint_for_transaction(&tx2, &v2).unwrap();
        let fp3 = conflict_manager::create_fingerprint_for_transaction(&tx3, &v3).unwrap();

        let dir = tempdir().unwrap();
        let (mut app, _) = setup_service_with_profile(dir.path(), &ACTORS.david, "Dave", "pw");

        let mut proof_live = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![tx1.clone(), tx2.clone()],
            (chrono::Utc::now() + Duration::days(365)).to_rfc3339(),
            bob,
            false,
        )
        .unwrap();
        proof_live.fingerprints = vec![fp1.clone(), fp2.clone()];
        conflict_manager::resign_proof_of_double_spend(&mut proof_live, bob).unwrap();

        let mut proof_branch3 = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![tx1.clone(), tx3],
            (chrono::Utc::now() + Duration::days(365)).to_rfc3339(),
            charlie,
            false,
        )
        .unwrap();
        proof_branch3.fingerprints = vec![fp1.clone(), fp3];
        conflict_manager::resign_proof_of_double_spend(&mut proof_branch3, charlie).unwrap();

        let mut proof_test_flag = conflict_manager::create_proof_of_double_spend(
            alice.user_id.clone(),
            tx1.prev_hash.clone(),
            fp1.ds_tag.clone(),
            vec![tx1, tx2],
            (chrono::Utc::now() + Duration::days(365)).to_rfc3339(),
            charlie,
            true,
        )
        .unwrap();
        proof_test_flag.fingerprints = vec![fp1, fp2];
        conflict_manager::resign_proof_of_double_spend(&mut proof_test_flag, charlie).unwrap();

        let pid = proof_live.proof_id.clone();
        app.import_proof(proof_live.clone(), Some("pw")).unwrap();
        app.import_proof(proof_branch3, Some("pw")).unwrap();
        app.with_wallet(|w| {
            let stored = &w.proof_store.proofs[&pid].proof;
            assert_eq!(stored.conflicting_transactions.len(), 3);
            assert_eq!(stored.reporter_id, w.get_user_id());
            conflict_manager::verify_reporter_signature(stored).unwrap();
        })
        .unwrap();

        let err = conflict_manager::merge_proof_of_double_spend(
            &mut proof_live,
            proof_test_flag,
            &std::collections::HashSet::new(),
            Some(&ACTORS.david.identity),
            None,
        )
        .unwrap_err();
        assert!(
            matches!(err, VoucherCoreError::ProofImport(_)),
            "#17b: Merging proofs with differing non_redeemable_test_voucher MUST fail, got: {err:?}"
        );
    }

    #[test]
    fn r2_1_local_input_bindings_unsolicited_test_cannot_poison_live_and_blocks_test() {
        let mut w = crate::test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);
        let shared_ds = bs58::encode([0x11; 32]).into_string();
        let live_ds = bs58::encode([0x12; 32]).into_string();
        let eph_sk = crate::test_utils::bound_test_key(&ACTORS.alice.identity.signing_key);
        let eph_pub = bs58::encode(eph_sk.verifying_key().to_bytes()).into_string();

        // Case A: Wallet holds an unsolicited Test decoy using `shared_ds` (no local Live entry on `shared_ds`).
        let mut test_decoy = crate::test_utils::make_signed_fingerprint(&shared_ds, "test-t1", 0);
        test_decoy.non_redeemable_test_voucher = true;
        let test_c = test_decoy.commitment_c.clone();
        w.known_fingerprints
            .local_history
            .insert(shared_ds.clone(), vec![test_decoy]);

        // Case B: Wallet holds a genuine Live voucher on `live_ds`.
        let live_fp = crate::test_utils::make_signed_fingerprint(&live_ds, "live-t1", 0);
        w.own_fingerprints
            .history
            .insert(live_ds.clone(), vec![live_fp]);

        let bindings = w.collect_local_input_bindings();
        let live_actual = &w.own_fingerprints.history[&live_ds][0];
        assert!(
            bindings.allows(&shared_ds, &eph_pub, &test_c, false),
            "R2-1: unsolicited Test decoy must never poison or block Live bindings on shared ds_tag"
        );
        assert!(
            !bindings.allows(
                &live_ds,
                &live_actual.sender_ephemeral_pub,
                &live_actual.commitment_c,
                true
            ),
            "R2-1: Test evidence colliding with existing Live ds_tag must be rejected"
        );
    }

    #[test]
    fn r2_4_failed_proof_merge_does_not_mutate_role_or_origin() {
        let mut w = crate::test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);
        let mut proof = crate::services::conflict_manager::create_proof_of_double_spend(
            ACTORS.bob.user_id.clone(),
            bs58::encode([1u8; 32]).into_string(),
            bs58::encode([0xA4; 32]).into_string(),
            vec![],
            "2099-01-01T00:00:00Z".into(),
            &ACTORS.charlie.identity,
            false,
        )
        .unwrap();
        proof.fingerprints = vec![crate::test_utils::make_signed_fingerprint(
            &proof.ds_tag,
            "fp1",
            0,
        )];
        let pid = proof.proof_id.clone();
        w.proof_store.proofs.insert(
            pid.clone(),
            crate::models::conflict::ProofStoreEntry {
                proof: proof.clone(),
                local_override: false,
                local_note: None,
                conflict_role: crate::models::conflict::ConflictRole::Witness,
                origin: crate::models::conflict::ProofOrigin::GossipWitness {
                    via_sender: Some("did:key:s1".into()),
                },
            },
        );
        // Flip test flag under same proof_id so merge_proof_of_double_spend returns Err
        let mut mismatch = proof;
        mismatch.non_redeemable_test_voucher = true;
        let err = w
            .insert_or_merge_local_proof(
                crate::models::conflict::ProofStoreEntry {
                    proof: mismatch,
                    local_override: false,
                    local_note: None,
                    conflict_role: crate::models::conflict::ConflictRole::Victim,
                    origin: crate::models::conflict::ProofOrigin::Local,
                },
                Some(&ACTORS.alice.identity),
            )
            .expect_err("realm mismatch merge must fail");
        assert!(matches!(err, VoucherCoreError::ProofImport(_)));
        let stored = &w.proof_store.proofs[&pid];
        assert!(matches!(
            stored.conflict_role,
            crate::models::conflict::ConflictRole::Witness
        ));
        assert!(matches!(
            stored.origin,
            crate::models::conflict::ProofOrigin::GossipWitness { .. }
        ));
    }

    #[test]
    fn r2_5_ephemeral_gossip_witness_enforces_sandbox_caps() {
        let mut w = crate::test_utils::setup_in_memory_wallet(&ACTORS.alice.identity);
        for idx in 1..=20u8 {
            let ds = bs58::encode([idx; 32]).into_string();
            let off = format!(
                "ephemeral:{}",
                crate::services::crypto::get_hash_from_slices(&[&[idx]])
            );
            let mut proof = crate::services::conflict_manager::create_proof_of_double_spend(
                off.clone(),
                bs58::encode([0x10; 32]).into_string(),
                ds.clone(),
                vec![],
                "2099-01-01T00:00:00Z".into(),
                &ACTORS.charlie.identity,
                false,
            )
            .unwrap();
            proof.offender_id = off;
            proof.proof_id = format!("eph-proof-{idx}");
            w.insert_or_merge_local_proof(
                crate::models::conflict::ProofStoreEntry {
                    proof,
                    local_override: false,
                    local_note: None,
                    conflict_role: crate::models::conflict::ConflictRole::Witness,
                    origin: crate::models::conflict::ProofOrigin::GossipWitness {
                        via_sender: Some("did:key:sybil-courier".into()),
                    },
                },
                Some(&ACTORS.alice.identity),
            )
            .unwrap();
        }
        assert!(
            w.proof_store.proofs.len() <= 16,
            "R2-5: expected <= 16 ephemeral witness proofs per sender, got {}",
            w.proof_store.proofs.len()
        );
    }
}
