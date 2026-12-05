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
    pub(crate) fn collect_local_input_bindings(&self) -> conflict_manager::LocalInputBindings {
        let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
        let mut bindings = conflict_manager::LocalInputBindings::default();
        fn record_tag_binding(
            bindings: &mut conflict_manager::LocalInputBindings,
            none: &str,
            tag: &str,
            eph_pub: &str,
            commitment_c: &str,
        ) {
            if !eph_pub.is_empty() {
                bindings
                    .ephs_by_ds_tag
                    .entry(tag.to_string())
                    .or_default()
                    .insert(eph_pub.to_string());
            }
            if !commitment_c.is_empty() && commitment_c != none {
                bindings
                    .by_ds_tag
                    .entry(tag.to_string())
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
                        .entry(crate::services::crypto::get_hash(eph_bytes))
                        .or_default()
                        .insert(crate::services::crypto::get_hash(c_bytes));
                }
            }
        }
        fn record_output_anchor(
            bindings: &mut conflict_manager::LocalInputBindings,
            eph_hash_opt: &Option<String>,
            c_hash_opt: &Option<String>,
        ) {
            if let (Some(eh), Some(ch)) = (eph_hash_opt, c_hash_opt)
                && !eh.is_empty()
                && !ch.is_empty()
            {
                bindings
                    .by_eph_hash
                    .entry(eh.clone())
                    .or_default()
                    .insert(ch.clone());
            }
        }
        for instance in self.voucher_store.vouchers.values() {
            for tx in &instance.voucher.transactions {
                if let Some(trap) = &tx.trap_data
                    && let Some(eph) = &tx.sender_ephemeral_pub
                {
                    record_tag_binding(&mut bindings, none, &trap.ds_tag, eph, &trap.commitment_c);
                }
                record_output_anchor(
                    &mut bindings,
                    &tx.receiver_ephemeral_pub_hash,
                    &tx.receiver_commitment_hash,
                );
                record_output_anchor(
                    &mut bindings,
                    &tx.change_ephemeral_pub_hash,
                    &tx.change_commitment_hash,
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
                    );
                }
            }
        }
        bindings
    }

    /// Admits a verified foreign fingerprint under local-key + commitment_c binding,
    /// global/per-bucket caps, and `same_spend_evidence` dedup.
    pub(crate) fn admit_foreign_fingerprint(&mut self, fp: TransactionFingerprint) -> bool {
        let local_bindings = self.collect_local_input_bindings();
        if !local_bindings.allows(&fp.ds_tag, &fp.sender_ephemeral_pub, &fp.commitment_c) {
            return false;
        }
        let total_foreign: usize = self
            .known_fingerprints
            .foreign_fingerprints
            .values()
            .map(Vec::len)
            .sum();
        if total_foreign >= conflict_manager::MAX_TOTAL_FOREIGN_FINGERPRINTS {
            return false;
        }
        let entry = self
            .known_fingerprints
            .foreign_fingerprints
            .entry(fp.ds_tag.clone())
            .or_default();
        if entry.len() >= conflict_manager::MAX_FOREIGN_BUCKET_CAP {
            return false;
        }
        if entry
            .iter()
            .any(|existing| conflict_manager::same_spend_evidence(existing, &fp))
        {
            return false;
        }
        entry.push(fp);
        true
    }

    /// Inserts or merges a locally derived `ProofStoreEntry`, enforcing `MAX_PROOFS` eviction
    /// while keeping existing `local_override`, `local_note`, `ConflictRole::Victim`, and prior
    /// conflicting branches/resolutions intact.
    pub(crate) fn insert_or_merge_local_proof(
        &mut self,
        entry: crate::models::conflict::ProofStoreEntry,
    ) {
        if self.proof_store.proofs.contains_key(&entry.proof.proof_id) {
            let local_t_ids: std::collections::HashSet<String> = self
                .voucher_store
                .vouchers
                .values()
                .flat_map(|inst| inst.voucher.transactions.iter().map(|tx| tx.t_id.clone()))
                .collect();
            if let Some(existing) = self.proof_store.proofs.get_mut(&entry.proof.proof_id) {
                if matches!(
                    entry.conflict_role,
                    crate::models::conflict::ConflictRole::Victim
                ) {
                    existing.conflict_role = crate::models::conflict::ConflictRole::Victim;
                }
                let _ = conflict_manager::merge_proof_of_double_spend(
                    &mut existing.proof,
                    entry.proof,
                    &local_t_ids,
                );
            }
            return;
        }
        self.insert_proof_entry_with_cap(entry);
    }

    /// Inserts a `ProofStoreEntry` while enforcing `MAX_PROOFS` tiered chronological eviction.
    pub(crate) fn insert_proof_entry_with_cap(
        &mut self,
        entry: crate::models::conflict::ProofStoreEntry,
    ) {
        const MAX_PROOFS: usize = 1000;
        if self.proof_store.proofs.len() >= MAX_PROOFS
            && !self.proof_store.proofs.contains_key(&entry.proof.proof_id)
        {
            let tier = |e: &crate::models::conflict::ProofStoreEntry| -> u8 {
                if e.conflict_role != crate::models::conflict::ConflictRole::Witness {
                    return 3;
                }
                if crate::services::crypto::get_pubkey_from_user_id(&e.proof.offender_id).is_err() {
                    return 0; // Ephemeral / non-DID soft proof
                }
                if e.local_override { 1 } else { 2 }
            };
            let ts_key = |ts: &str| -> (i64, u32) {
                chrono::DateTime::parse_from_rfc3339(ts)
                    .map(|dt| (dt.timestamp(), dt.timestamp_subsec_nanos()))
                    .unwrap_or((i64::MIN, 0))
            };

            let new_key = (tier(&entry), ts_key(&entry.proof.report_timestamp));
            let oldest_victim = self
                .proof_store
                .proofs
                .iter()
                .min_by(|(id_a, a), (id_b, b)| {
                    (tier(a), ts_key(&a.proof.report_timestamp), id_a.as_str()).cmp(&(
                        tier(b),
                        ts_key(&b.proof.report_timestamp),
                        id_b.as_str(),
                    ))
                })
                .map(|(k, v)| (k.clone(), (tier(v), ts_key(&v.proof.report_timestamp))));
            if let Some((id, victim_key)) = oldest_victim {
                if new_key <= victim_key {
                    return;
                }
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
        mut proof: ProofOfDoubleSpend,
        is_trusted: F,
    ) -> Result<ProofImportOutcome, VoucherCoreError>
    where
        F: Fn(&str) -> bool,
    {
        let now_utc = chrono::Utc::now();
        if chrono::DateTime::parse_from_rfc3339(&proof.deletable_at).is_ok() {
            let local_valid_until =
                self.voucher_store
                    .vouchers
                    .values()
                    .filter(|inst| {
                        inst.voucher.transactions.iter().any(|local_tx| {
                            conflict_manager::tx_matches_proof_fork(local_tx, &proof)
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
                    + chrono::Duration::days(conflict_manager::FOREIGN_FINGERPRINT_RETENTION_DAYS);
                let max_del = now_utc + chrono::Duration::days(3650);
                let clamped = chrono::DateTime::parse_from_rfc3339(&proof.deletable_at)
                    .map(|dt| dt.with_timezone(&chrono::Utc).clamp(min_del, max_del))
                    .unwrap_or(min_del);
                let bounded = if let Some(existing) = self.proof_store.proofs.get(&proof.proof_id)
                    && let Ok(ex_dt) =
                        chrono::DateTime::parse_from_rfc3339(&existing.proof.deletable_at)
                {
                    clamped.min(ex_dt.with_timezone(&chrono::Utc))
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
        let expected_proof_id =
            conflict_manager::derive_proof_id(&proof.offender_id, &proof.ds_tag)?;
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
            && !self.collect_local_input_bindings().allows(p_ds, p_eph, p_c)
        {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: commitment_c mismatch against local voucher input/output context."
                    .to_string(),
            ));
        }

        let matches_local_tx_or_fork = |local_tx: &crate::models::voucher::Transaction| -> bool {
            conflict_manager::tx_matches_proof_fork(local_tx, &proof)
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
            if instance
                .voucher
                .transactions
                .iter()
                .any(matches_local_tx_or_fork)
                && let Ok(vid) =
                    crate::services::l2_gateway::extract_layer2_voucher_id(&instance.voucher)
            {
                layer2_voucher_id = Some(vid);
                break;
            }
        }

        enum VerificationOutcome {
            FullyVerified,
            NoLocalContext,
            FingerprintOnly,
        }
        let outcome = match &layer2_voucher_id {
            Some(_)
                if proof
                    .conflicting_transactions
                    .iter()
                    .any(|tx| tx.t_type.contains("placeholder")) =>
            {
                VerificationOutcome::FingerprintOnly
            }
            Some(vid) => {
                for tx in &proof.conflicting_transactions {
                    if crate::services::voucher_validation::verify_transaction_integrity_and_signature(tx, vid).is_err() {
                        // A locally verifiable transaction that fails its
                        // integrity/L2 checks proves tampering -> hard reject.
                        return Err(crate::Error::Wallet(crate::error::WalletError::InvariantViolation { message:
                            "Cannot import proof: conflicting transaction failed integrity/L2-signature verification.".to_string(),
                         }));
                    }
                }
                VerificationOutcome::FullyVerified
            }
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
            if let Some(pos) = instance
                .voucher
                .transactions
                .iter()
                .position(matches_local_tx_or_fork)
            {
                if self.is_hop_l2_qc_confirmed(&instance.voucher, pos) {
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
                    for local_tx in &instance.voucher.transactions {
                        if matches_local_tx_or_fork(local_tx) && !tx_ids.contains(&local_tx.t_id) {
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

                if let Some(winner_id) = winner_tx_id.as_ref() {
                    for instance in self.voucher_store.vouchers.values_mut() {
                        if let Some(tx) = instance
                            .voucher
                            .transactions
                            .iter()
                            .find(|tx| matches_local_tx_or_fork(tx))
                        {
                            let prev_status = instance.status.clone();
                            let is_winner = tx.t_id == *winner_id;

                            if !is_winner
                                && !qc_protected_lids.contains(&instance.local_instance_id)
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
                                    reason: "Lost race in imported proof".to_string(),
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
                        ) {
                            fp_candidates.push(fp);
                        }
                    }
                }
                for instance in self.voucher_store.vouchers.values() {
                    for local_tx in &instance.voucher.transactions {
                        if matches_local_tx_or_fork(local_tx)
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

        // --- Role determination (victim vs. witness) ---
        let mut has_quarantined = false;

        for instance in self.voucher_store.vouchers.values() {
            if matches!(instance.status, VoucherStatus::Quarantined { .. })
                && instance
                    .voucher
                    .transactions
                    .iter()
                    .any(matches_local_tx_or_fork)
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

        // AUDIT-01-V051-04: Clamp unauthenticated report_timestamp to now if it is in the future or invalid
        let now_utc = chrono::Utc::now();
        if let Ok(ts) = chrono::DateTime::parse_from_rfc3339(&proof.report_timestamp) {
            let max_allowed = now_utc + chrono::Duration::minutes(5);
            if ts > max_allowed {
                proof.report_timestamp = now_utc.to_rfc3339();
            }
        } else {
            proof.report_timestamp = now_utc.to_rfc3339();
        }

        let proof_id = proof.proof_id.clone();
        if is_existing_entry {
            let local_t_ids: std::collections::HashSet<String> = self
                .voucher_store
                .vouchers
                .values()
                .flat_map(|inst| inst.voucher.transactions.iter().map(|tx| tx.t_id.clone()))
                .collect();
            let existing = self
                .proof_store
                .proofs
                .get_mut(&proof_id)
                .expect("checked contains_key above");
            if matches!(conflict_role, crate::models::conflict::ConflictRole::Victim) {
                existing.conflict_role = crate::models::conflict::ConflictRole::Victim;
            }
            let _ = conflict_manager::merge_proof_of_double_spend(
                &mut existing.proof,
                proof,
                &local_t_ids,
            )?;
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
        };

        self.insert_proof_entry_with_cap(entry);
        Ok(ProofImportOutcome {
            proof_id,
            already_known: false,
            added_endorsements,
        })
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
        let mut local_anchor = None;
        for fp in &selected {
            if let Some(tx) = self.find_transaction_in_stores(&fp.t_id, archive)? {
                if conflict_manager::fingerprint_matches_transaction(fp, &tx) {
                    local_anchor = Some(fp.clone());
                    break;
                }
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
        );
        selected.retain(|fp| {
            fp.ds_tag == context.0
                && fp.sender_ephemeral_pub == context.1
                && fp.commitment_c == context.2
        });
        if selected.len() > conflict_manager::MAX_CONFLICT_BRANCHES {
            if let Some(anchor) = local_anchor {
                if let Some(index) = selected.iter().position(|fp| fp == &anchor) {
                    selected.swap(0, index);
                }
            }
            selected.truncate(conflict_manager::MAX_CONFLICT_BRANCHES);
            conflict_manager::sort_and_dedup_fingerprints(&mut selected);
        }
        let fingerprints = selected.as_slice();
        if !fingerprints.iter().any(|a| {
            fingerprints
                .iter()
                .any(|b| crate::services::trap_manager::fingerprints_conflict(a, b))
        }) {
            return Ok(None);
        }
        let mut conflicting_transactions = Vec::new();
        for fp in fingerprints {
            if let Some(tx) = self.find_transaction_in_stores(&fp.t_id, archive)? {
                if conflict_manager::fingerprint_matches_transaction(fp, &tx) {
                    conflicting_transactions.push(tx);
                    continue;
                }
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
            .find(|tx| !tx.t_type.contains("placeholder"))
            .map(|tx| tx.prev_hash.clone())
            .unwrap_or_else(|| fingerprints[0].ds_tag.clone());
        for tx in &mut conflicting_transactions {
            if tx.t_type.contains("placeholder") {
                tx.prev_hash = fork.clone();
            }
        }
        let mut offender_id = format!("ephemeral:{}", fingerprints[0].sender_ephemeral_pub);

        let mut voucher_valid_until: Option<String> = None;
        let mut affected_voucher_name = None;
        let mut voucher_standard_uuid = None;
        let mut is_test_voucher = false;

        let context_voucher = conflicting_transactions.iter().find_map(|tx| {
            if tx.t_type.contains("placeholder") {
                return None;
            }
            self.find_voucher_for_transaction(&tx.t_id, archive)
                .ok()
                .flatten()
                .filter(|v| {
                    v.transactions.iter().any(|vtx| {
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
                                || crate::services::crypto::get_ds_tag(&vtx.prev_hash, &context.1)
                                    .is_ok_and(|t| t == context.0))
                    })
                })
        });

        if let Some(voucher) = &context_voucher {
            if chrono::DateTime::parse_from_rfc3339(&voucher.valid_until).is_ok() {
                voucher_valid_until = Some(voucher.valid_until.clone());
            }
            affected_voucher_name = Some(voucher.voucher_standard.name.clone());
            voucher_standard_uuid = Some(voucher.voucher_standard.uuid.clone());
            is_test_voucher = voucher.non_redeemable_test_voucher;
        }
        let voucher_valid_until = voucher_valid_until
            .or_else(|| {
                fingerprints
                    .iter()
                    .filter_map(|fp| {
                        chrono::DateTime::parse_from_rfc3339(&fp.deletable_at)
                            .ok()
                            .map(|dt| (dt.with_timezone(&chrono::Utc), fp.deletable_at.clone()))
                    })
                    .max_by_key(|(dt, _)| *dt)
                    .map(|(_, raw)| raw)
            })
            .unwrap_or_else(|| {
                (chrono::Utc::now()
                    + chrono::Duration::days(conflict_manager::FOREIGN_FINGERPRINT_RETENTION_DAYS))
                .to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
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

            let is_known_locally = self
                .local_fingerprints_for_tag(&fingerprint.ds_tag)
                .any(|known_fp| conflict_manager::same_spend_evidence(known_fp, &fingerprint));

            if is_known_locally && !self.is_split_known_only_via_change_branch(last_tx) {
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
        _bundle_header: &TransactionBundleHeader,
        vouchers: &[Voucher],
        forwarded_fingerprints: &[TransactionFingerprint],
        quarantine_pairs: &[[TransactionFingerprint; 2]],
    ) -> Result<std::collections::HashSet<String>, VoucherCoreError> {
        let mut newly_added_ds_tags = std::collections::HashSet::new();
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
                    newly_added_ds_tags.insert(fp.ds_tag.clone());
                    entry.push(fp);
                }
            }
        }

        // --- Phase 2: Foreign Gossip -> FreshGossipPool ---
        let local_input_bindings = self.collect_local_input_bindings();

        let mut current_total_foreign: usize = self
            .known_fingerprints
            .foreign_fingerprints
            .values()
            .map(|v| v.len())
            .sum();

        for fp in forwarded_fingerprints {
            if conflict_manager::is_init_fingerprint(fp)
                || !conflict_manager::verify_fingerprint_signature(fp)
            {
                continue;
            }
            if !local_input_bindings.allows(&fp.ds_tag, &fp.sender_ephemeral_pub, &fp.commitment_c)
            {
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

            // Also persist to foreign_fingerprints archive under caps
            if current_total_foreign < conflict_manager::MAX_TOTAL_FOREIGN_FINGERPRINTS {
                let entry = self
                    .known_fingerprints
                    .foreign_fingerprints
                    .entry(fp_admitted.ds_tag.clone())
                    .or_default();
                if entry.len() < conflict_manager::MAX_FOREIGN_BUCKET_CAP {
                    let is_exact_duplicate = entry.iter().any(|existing| {
                        conflict_manager::same_spend_evidence(existing, &fp_admitted)
                    });
                    if !is_exact_duplicate {
                        newly_added_ds_tags.insert(fp_admitted.ds_tag.clone());
                        entry.push(fp_admitted);
                        current_total_foreign += 1;
                    }
                }
            }
        }

        // --- Phase 3: Quarantine Pairs -> QuarantineRelayPool & Double-Spend Verification ---
        for pair in quarantine_pairs {
            let f1 = &pair[0];
            let f2 = &pair[1];
            if conflict_manager::is_init_fingerprint(f1)
                || conflict_manager::is_init_fingerprint(f2)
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
            if !local_input_bindings.allows(&f1.ds_tag, &f1.sender_ephemeral_pub, &f1.commitment_c)
            {
                continue;
            }

            let mut p0 = f1.clone();
            let mut p1 = f2.clone();
            conflict_manager::assign_local_retention_to_wire_entry(&mut p0);
            conflict_manager::assign_local_retention_to_wire_entry(&mut p1);

            let is_duplicate_pair = self.active_gossip.quarantine_relay_pool.iter().any(|e| {
                (conflict_manager::same_spend_evidence(&e[0], f1)
                    && conflict_manager::same_spend_evidence(&e[1], f2))
                    || (conflict_manager::same_spend_evidence(&e[0], f2)
                        && conflict_manager::same_spend_evidence(&e[1], f1))
            });
            if !is_duplicate_pair {
                const MAX_QUARANTINE_RELAY_POOL: usize = 500;
                while self.active_gossip.quarantine_relay_pool.len() >= MAX_QUARANTINE_RELAY_POOL {
                    self.active_gossip.quarantine_relay_pool.pop_front();
                }
                self.active_gossip
                    .quarantine_relay_pool
                    .push_back([p0.clone(), p1.clone()]);
            }

            // AUDIT-01-V051-05: Record in foreign fingerprints archive under caps & dedup
            for p in [p0, p1] {
                if current_total_foreign < conflict_manager::MAX_TOTAL_FOREIGN_FINGERPRINTS {
                    let entry = self
                        .known_fingerprints
                        .foreign_fingerprints
                        .entry(p.ds_tag.clone())
                        .or_default();
                    if entry.len() < conflict_manager::MAX_FOREIGN_BUCKET_CAP {
                        let is_duplicate = entry
                            .iter()
                            .any(|existing| conflict_manager::same_spend_evidence(existing, &p));
                        if !is_duplicate {
                            newly_added_ds_tags.insert(p.ds_tag.clone());
                            entry.push(p);
                            current_total_foreign += 1;
                        }
                    }
                }
            }
        }

        Ok(newly_added_ds_tags)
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
        (&str, &str, &str),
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
    const CLOCK_SKEW_NANOS: u128 = 24 * 3600 * 1_000_000_000;
    let max_plausible_nanos = now_nanos.saturating_add(CLOCK_SKEW_NANOS);
    const DEFAULT_LOOKBACK_NANOS: u128 = 365 * 24 * 3600 * 1_000_000_000;

    for ((group_ds_tag, group_eph, group_c), group_fps) in groups {
        // --- 1. Read phase: Find the winner without mutating the store ---
        let conflicting_txs: Vec<_> = voucher_store
            .vouchers
            .values()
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
                inst.voucher.transactions.iter().any(|tx| {
                    tx.trap_data
                        .as_ref()
                        .is_some_and(|td| td.ds_tag == group_ds_tag && td.commitment_c == group_c)
                        && tx.sender_ephemeral_pub.as_deref() == Some(group_eph)
                })
            })
            .filter_map(|inst| parse_rfc3339_nanos(&inst.voucher.creation_date))
            .min();
        let mut predecessor_floor_nanos: Option<(u128, bool)> = None;
        for inst in voucher_store.vouchers.values() {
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
        let min_plausible_nanos = dynamic_baseline_nanos.saturating_sub(DEFAULT_LOOKBACK_NANOS);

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
                let below_floor = predecessor_floor_nanos.is_some_and(|(floor, strict)| {
                    if strict {
                        decrypted_nanos <= floor
                    } else {
                        decrypted_nanos < floor
                    }
                });
                if decrypted_nanos == 0
                    || decrypted_nanos > max_plausible_nanos
                    || decrypted_nanos < min_plausible_nanos
                    || below_floor
                {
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

        // --- 2. Write phase: Update status based on winning transaction ID ---
        drop(conflicting_txs);
        if let Some(winner_id) = winner_id.as_ref() {
            for instance in voucher_store.vouchers.values_mut() {
                if qc_protected_lids.contains(&instance.local_instance_id) {
                    continue;
                }
                if let Some(tx) = instance.voucher.transactions.iter().find(|tx| {
                    tx.trap_data
                        .as_ref()
                        .is_some_and(|td| td.ds_tag == group_ds_tag && td.commitment_c == group_c)
                        && tx.sender_ephemeral_pub.as_deref() == Some(group_eph)
                }) {
                    let is_winner = tx.t_id == *winner_id;
                    let prev_status = instance.status.clone();
                    let terminal_archived = matches!(prev_status, VoucherStatus::Archived)
                        && is_terminal_settlement(&instance.voucher);

                    if !winner_is_local
                        && !winner_has_cryptographic_proof
                        && matches!(
                            prev_status,
                            VoucherStatus::Active
                                | VoucherStatus::Expired
                                | VoucherStatus::PendingReconciliation { .. }
                        )
                    {
                        log::warn!(
                            "Possession priority: local active/pending/expired voucher '{}' retained; unconfirmed foreign gossip fingerprint '{}' cannot quarantine without verified double-spend proof.",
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
                                reason: "Lost offline race".to_string(),
                            }
                        }),
                        VoucherStatus::Expired => {
                            (!is_winner).then(|| VoucherStatus::Quarantined {
                                reason: "Lost offline race".to_string(),
                            })
                        }
                        VoucherStatus::Archived if terminal_archived && !is_winner => {
                            Some(VoucherStatus::Quarantined {
                                reason: "Lost offline race".to_string(),
                            })
                        }
                        VoucherStatus::PendingReconciliation { .. }
                        | VoucherStatus::Endorsed { .. }
                        | VoucherStatus::Quarantined { .. }
                            if !is_winner =>
                        {
                            Some(VoucherStatus::Quarantined {
                                reason: "Lost offline race".to_string(),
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
