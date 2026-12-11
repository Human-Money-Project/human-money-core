//! # src/wallet/conflicts/proofs.rs
//!
//! Proof handling for double-spend conflicts:
//! listing, retrieval, endorsement creation and validation.

use super::super::Wallet;
use crate::error::VoucherCoreError;
use crate::models::conflict::{ProofOfDoubleSpend, ResolutionEndorsement};
use crate::models::profile::UserIdentity;
use crate::services::conflict_manager;
use crate::wallet::ProofOfDoubleSpendSummary;
use crate::wallet::format_bff_name;
use ed25519_dalek::VerifyingKey;

pub(crate) enum EndorsementInsertOutcome {
    Added,
    ReplacedLowerPriority,
    DuplicateIgnored,
    CapacityFullIgnored,
}

fn parse_endorsement_ts_key(ts: &str) -> (i64, u32) {
    chrono::DateTime::parse_from_rfc3339(ts)
        .map(|dt| (dt.timestamp(), dt.timestamp_subsec_nanos()))
        .unwrap_or((i64::MIN, 0))
}

/// Inserts a cryptographically verified endorsement into `resolutions` enforcing:
/// - First-Seen-Immutable deduplication per decoded Ed25519 public key (`endorser_pk`)
/// - `MAX_RESOLUTION_ENDORSEMENTS` capacity with `OwnIdentity (2) > Trusted (1) > Unknown (0)` eviction
pub(crate) fn insert_verified_endorsement(
    resolutions: &mut Vec<ResolutionEndorsement>,
    endorsement: ResolutionEndorsement,
    endorser_pk: VerifyingKey,
    own_pk: Option<VerifyingKey>,
    is_trusted: &dyn Fn(&str) -> bool,
) -> EndorsementInsertOutcome {
    let new_pk_bytes = endorser_pk.to_bytes();

    if resolutions.iter().any(|existing| {
        crate::services::crypto::get_pubkey_from_user_id(&existing.endorser_id)
            .ok()
            .map(|pk| pk.to_bytes())
            == Some(new_pk_bytes)
    }) {
        return EndorsementInsertOutcome::DuplicateIgnored;
    }

    if resolutions.len() < conflict_manager::MAX_RESOLUTION_ENDORSEMENTS {
        resolutions.push(endorsement);
        return EndorsementInsertOutcome::Added;
    }

    let own_pk_bytes = own_pk.map(|pk| pk.to_bytes());
    let priority_of = |did: &str, pk_bytes: Option<[u8; 32]>| -> u8 {
        if own_pk_bytes.is_some() && pk_bytes == own_pk_bytes {
            2
        } else if is_trusted(did) {
            1
        } else {
            0
        }
    };

    let new_prio = priority_of(&endorsement.endorser_id, Some(new_pk_bytes));
    let min_entry = resolutions.iter().enumerate().min_by_key(|(_, existing)| {
        let existing_pk_bytes =
            crate::services::crypto::get_pubkey_from_user_id(&existing.endorser_id)
                .ok()
                .map(|pk| pk.to_bytes());
        (
            priority_of(&existing.endorser_id, existing_pk_bytes),
            parse_endorsement_ts_key(&existing.resolution_timestamp),
            std::cmp::Reverse(existing.endorsement_id.as_str()),
        )
    });

    if let Some((min_idx, existing)) = min_entry {
        let min_pk_bytes = crate::services::crypto::get_pubkey_from_user_id(&existing.endorser_id)
            .ok()
            .map(|pk| pk.to_bytes());
        let min_prio = priority_of(&existing.endorser_id, min_pk_bytes);
        if new_prio > min_prio {
            resolutions[min_idx] = endorsement;
            return EndorsementInsertOutcome::ReplacedLowerPriority;
        }
    }

    EndorsementInsertOutcome::CapacityFullIgnored
}

impl Wallet {
    /// Returns all separated `witness_proof_store` entries that are NOT shadowed or overridden
    /// in `proof_store` (by `proof_id` or overlapping `ForkKey`) (#2, #9).
    pub(crate) fn non_overridden_witness_proofs(
        &self,
    ) -> impl Iterator<Item = &ProofOfDoubleSpend> {
        let overridden_keys: std::collections::HashSet<crate::models::conflict::ForkKey> = self
            .proof_store
            .proofs
            .values()
            .filter(|e| e.local_override)
            .flat_map(|e| e.proof.extract_fork_keys())
            .collect();
        self.witness_proof_store.entries.iter().filter(move |w| {
            !self
                .proof_store
                .proofs
                .get(&w.proof_id)
                .is_some_and(|e| e.local_override)
                && !w
                    .extract_fork_keys()
                    .iter()
                    .any(|fk| overridden_keys.contains(fk))
        })
    }

    /// Unified read-only iterator yielding `(is_local_override, &ProofOfDoubleSpend)` across
    /// `proof_store` and non-overridden entries in `witness_proof_store` (#2, #9).
    pub(crate) fn all_conflict_proofs(&self) -> Vec<(bool, &ProofOfDoubleSpend)> {
        let mut out: Vec<(bool, &ProofOfDoubleSpend)> = self
            .proof_store
            .proofs
            .values()
            .map(|e| (e.local_override, &e.proof))
            .collect();
        for w in self.non_overridden_witness_proofs() {
            if !self.proof_store.proofs.contains_key(&w.proof_id) {
                out.push((false, w));
            }
        }
        out
    }

    /// Returns a list of summaries of all known double-spend conflicts across
    /// the sealed `proof_store` and the separated `DeviceState` `witness_proof_store`.
    pub fn list_conflicts(&self) -> Vec<ProofOfDoubleSpendSummary> {
        let mut summaries: Vec<ProofOfDoubleSpendSummary> = self
            .proof_store
            .proofs
            .values()
            .map(|entry| {
                let proof = &entry.proof;
                ProofOfDoubleSpendSummary {
                    proof_id: proof.proof_id.to_string(),
                    offender_id: proof.offender_id.clone(),
                    fork_point_prev_hash: proof.fork_point_prev_hash.clone(),
                    report_timestamp: proof.report_timestamp.clone(),
                    local_override: entry.local_override,
                    endorsement_count: proof.resolutions.as_ref().map_or(0, Vec::len),
                    local_note: entry.local_note.clone(),
                    conflict_role: entry.conflict_role,
                    affected_voucher_name: proof.affected_voucher_name.clone(),
                    display_affected_voucher_name: proof
                        .affected_voucher_name
                        .as_ref()
                        .map(|n| format_bff_name(n, proof.non_redeemable_test_voucher)),
                    voucher_standard_uuid: proof.voucher_standard_uuid.clone(),
                    is_test_voucher: proof.non_redeemable_test_voucher,
                }
            })
            .collect();
        for proof in self.non_overridden_witness_proofs() {
            if self.proof_store.proofs.contains_key(&proof.proof_id) {
                continue;
            }
            summaries.push(ProofOfDoubleSpendSummary {
                proof_id: proof.proof_id.to_string(),
                offender_id: proof.offender_id.clone(),
                fork_point_prev_hash: proof.fork_point_prev_hash.clone(),
                report_timestamp: proof.report_timestamp.clone(),
                local_override: false,
                endorsement_count: proof.resolutions.as_ref().map_or(0, Vec::len),
                local_note: None,
                conflict_role: crate::models::conflict::ConflictRole::Witness,
                affected_voucher_name: proof.affected_voucher_name.clone(),
                display_affected_voucher_name: proof
                    .affected_voucher_name
                    .as_ref()
                    .map(|n| format_bff_name(n, proof.non_redeemable_test_voucher)),
                voucher_standard_uuid: proof.voucher_standard_uuid.clone(),
                is_test_voucher: proof.non_redeemable_test_voucher,
            });
        }
        summaries
    }

    /// Retrieves a complete `ProofOfDoubleSpend` by its ID (checks sealed `proof_store`,
    /// then separated `witness_proof_store`).
    pub fn get_proof_of_double_spend(
        &self,
        proof_id: &str,
    ) -> Result<ProofOfDoubleSpend, VoucherCoreError> {
        self.proof_store
            .proofs
            .get(proof_id)
            .map(|entry| entry.proof.clone())
            .or_else(|| self.witness_proof_store.find_by_proof_id(proof_id).cloned())
            .ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::ProofNotFound {
                    proof_id: proof_id.to_string(),
                })
            })
    }

    /// Finds the associated double-spend conflict proof ID for a voucher using cascading match strategies.
    ///
    /// [INTENTIONAL DESIGN REQUIREMENT / READ-ONLY UI HELPER]
    /// 1. This function is strictly read-only (`&self`) and serves as a UI lookup helper to find
    ///    relevant conflict details when a user inspects a voucher in the GUI.
    /// 2. It DOES NOT mutate state and NEVER moves vouchers into quarantine. Quarantine
    ///    (`VoucherStatus::Quarantined`) is enforced strictly in `ingress.rs` / `transactions.rs`
    ///    requiring full cryptographic double-spend proofs with matching DS-tags and signatures.
    pub fn get_proof_id_for_voucher(&self, local_id: &str) -> Option<String> {
        // Direct lookup of the voucher instance
        let instance = self.voucher_store.vouchers.get(local_id)?;
        let voucher_txs = &instance.voucher.transactions;

        let mut proofs: Vec<_> = self.all_conflict_proofs();
        proofs.sort_by(|a, b| a.1.proof_id.cmp(&b.1.proof_id));

        // Match 1: Direct transaction ID + fork `(ds_tag, sender_ephemeral_pub)` match
        for (_, proof) in &proofs {
            if proof
                .conflicting_transactions
                .iter()
                .filter(|tx| !tx.t_id.is_empty())
                .any(|tx| {
                    voucher_txs.iter().any(|vtx| {
                        vtx.t_id == tx.t_id
                            && conflict_manager::tx_matches_proof_fork(
                                vtx,
                                instance.voucher.non_redeemable_test_voucher,
                                proof,
                            )
                    })
                })
            {
                return Some(proof.proof_id.to_string());
            }
        }

        // Match 2: Cryptographic fork `(ds_tag, sender_ephemeral_pub)` match (covers both stored
        // `trap_data.ds_tag` and recomputed `get_ds_tag(prev_hash, eph)`).
        for (_, proof) in &proofs {
            if voucher_txs.iter().any(|vtx| {
                conflict_manager::tx_matches_proof_fork(
                    vtx,
                    instance.voucher.non_redeemable_test_voucher,
                    proof,
                )
            }) {
                return Some(proof.proof_id.to_string());
            }
        }

        log::warn!(
            "=== No proof found for quarantined voucher {} after checking {} conflicts ===",
            local_id,
            self.proof_store.proofs.len()
        );
        None
    }

    /// Creates a signed resolution endorsement (`ResolutionEndorsement`) for a conflict.
    ///
    /// This method does not mutate the wallet state, but only creates the
    /// signed object which can then be transmitted to other parties.
    ///
    /// # Arguments
    /// * `identity` - The identity of the wallet owner confirming the resolution.
    /// * `proof_id` - The ID of the conflict being resolved.
    /// * `notes` - An optional human-readable note (max 512 UTF-8 bytes).
    pub fn create_resolution_endorsement(
        &self,
        identity: &UserIdentity,
        proof_id: &str,
        notes: Option<String>,
    ) -> Result<ResolutionEndorsement, VoucherCoreError> {
        let entry = self
            .proof_store
            .proofs
            .get(proof_id)
            .map(|e| &e.proof)
            .or_else(|| self.witness_proof_store.find_by_proof_id(proof_id))
            .ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::ProofNotFound {
                    proof_id: proof_id.to_string(),
                })
            })?;
        let offender_pk = crate::services::crypto::get_pubkey_from_user_id(&entry.offender_id)
            .ok()
            .or_else(|| {
                conflict_manager::extract_sst_v5_did_from_proof_traps(entry).map(|(_, pk)| pk)
            });
        let is_offender = offender_pk == Some(identity.public_key);
        if is_offender {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(
                    "Cannot add endorsement: offender cannot endorse their own conflict resolution"
                        .to_string(),
                ),
            ));
        }
        conflict_manager::create_and_sign_resolution_endorsement(proof_id, identity, notes)
    }

    /// Adds an (externally received) resolution endorsement to an existing conflict proof.
    ///
    /// Enforces integrity (`endorsement_id`, `notes <= 512` bytes, RFC3339 timestamp, Ed25519
    /// signature), proof linkage, non-self-forgiveness, 1 endorsement per `endorser_pk`
    /// (First-Seen-Immutable), and `MAX_RESOLUTION_ENDORSEMENTS` capacity.
    /// Note: Endorsements are advisory WoT evidence only and NEVER flip `KnownOffender`
    /// to `Resolved` without explicit `local_override`.
    pub fn add_resolution_endorsement(
        &mut self,
        endorsement: ResolutionEndorsement,
    ) -> Result<(), VoucherCoreError> {
        self.add_resolution_endorsement_with_priority(endorsement, |_| false)
            .map(|_| ())
    }

    /// Adds a verified resolution endorsement using `is_trusted` for Sybil-resistant
    /// priority eviction (`OwnIdentity > Trusted > Unknown`) when the proof already
    /// holds `MAX_RESOLUTION_ENDORSEMENTS` entries.
    ///
    /// Returns `Ok(true)` if inserted or replacing a lower-priority entry, `Ok(false)` if
    /// ignored because an endorsement from the same public key is already present, or `Err`
    /// if validation failed or capacity is full with equal/higher priority entries.
    pub fn add_resolution_endorsement_with_priority<F>(
        &mut self,
        endorsement: ResolutionEndorsement,
        is_trusted: F,
    ) -> Result<bool, VoucherCoreError>
    where
        F: Fn(&str) -> bool,
    {
        // Verify content hash, field bounds, and endorser signature before looking up state.
        let endorser_pk = conflict_manager::verify_resolution_endorsement_integrity(&endorsement)?;
        let own_pk = crate::services::crypto::get_pubkey_from_user_id(&self.profile.user_id).ok();

        // Check authorization BEFORE mutating any store, and update witness proofs in-place
        // without promoting them into Sealed `proof_store` (#18a).
        if let Some(entry) = self.proof_store.proofs.get(&endorsement.proof_id) {
            conflict_manager::verify_resolution_endorsement_authorization(
                &entry.proof,
                &endorsement,
                &endorser_pk,
            )?;
            let entry_mut = self
                .proof_store
                .proofs
                .get_mut(&endorsement.proof_id)
                .expect("checked above");
            let resolutions = entry_mut.proof.resolutions.get_or_insert_with(Vec::new);
            return match insert_verified_endorsement(
                resolutions,
                endorsement,
                endorser_pk,
                own_pk,
                &is_trusted,
            ) {
                EndorsementInsertOutcome::Added
                | EndorsementInsertOutcome::ReplacedLowerPriority => Ok(true),
                EndorsementInsertOutcome::DuplicateIgnored => Ok(false),
                EndorsementInsertOutcome::CapacityFullIgnored => Err(VoucherCoreError::Wallet(
                    crate::error::WalletError::EndorsementError {
                        reason: "Resolution endorsement capacity reached for this proof"
                            .to_string(),
                    },
                )),
            };
        }

        let witness_idx = self
            .witness_proof_store
            .entries
            .iter()
            .position(|p| p.proof_id == endorsement.proof_id)
            .ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::ProofNotFound {
                    proof_id: endorsement.proof_id.clone(),
                })
            })?;
        conflict_manager::verify_resolution_endorsement_authorization(
            &self.witness_proof_store.entries[witness_idx],
            &endorsement,
            &endorser_pk,
        )?;
        let resolutions = self.witness_proof_store.entries[witness_idx]
            .resolutions
            .get_or_insert_with(Vec::new);
        match insert_verified_endorsement(
            resolutions,
            endorsement,
            endorser_pk,
            own_pk,
            &is_trusted,
        ) {
            EndorsementInsertOutcome::Added | EndorsementInsertOutcome::ReplacedLowerPriority => {
                Ok(true)
            }
            EndorsementInsertOutcome::DuplicateIgnored => Ok(false),
            EndorsementInsertOutcome::CapacityFullIgnored => Err(VoucherCoreError::Wallet(
                crate::error::WalletError::EndorsementError {
                    reason: "Resolution endorsement capacity reached for this proof".to_string(),
                },
            )),
        }
    }

    /// Sets the local override for a conflict.
    /// If the proof currently lives in `witness_proof_store`, promotes it into the sealed
    /// `proof_store` so the user's explicit trust decision is backed up and never evicted.
    /// Always purges any matching `proof_id`/`ForkKey` entry from `witness_proof_store` (#9).
    pub fn set_conflict_local_override(
        &mut self,
        proof_id: &str,
        value: bool,
        note: Option<String>,
    ) -> Result<(), VoucherCoreError> {
        if !self.proof_store.proofs.contains_key(proof_id) {
            if let Some(idx) = self
                .witness_proof_store
                .entries
                .iter()
                .position(|e| e.proof_id == proof_id)
            {
                if !value {
                    // #17c.4: Never promote a non-overridden foreign witness proof into the sealed
                    // `proof_store` when clearing/disabling `local_override`.
                    return Ok(());
                }
                let witness_proof = self
                    .witness_proof_store
                    .remove_by_proof_id(proof_id)
                    .unwrap_or_else(|| self.witness_proof_store.entries.remove(idx));
                self.insert_proof_entry_with_cap(crate::models::conflict::ProofStoreEntry {
                    proof: witness_proof,
                    local_override: true,
                    local_note: note,
                    conflict_role: crate::models::conflict::ConflictRole::Witness,
                    origin: crate::models::conflict::ProofOrigin::Imported,
                });
                return Ok(());
            }
        }
        let fks = {
            let entry = self.proof_store.proofs.get_mut(proof_id).ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::ProofNotFound {
                    proof_id: proof_id.to_string(),
                })
            })?;
            entry.local_override = value;
            entry.local_note = note;
            entry.proof.extract_fork_keys()
        };
        self.witness_proof_store.remove_matching(proof_id, &fks);
        Ok(())
    }
}
