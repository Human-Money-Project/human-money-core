//! # src/services/conflict_manager.rs
//!
//! This module encapsulates the entire business logic for detection, verification,
//! and management of double-spending conflicts. It operates on the wallet's
//! data structures but is decoupled from the `Wallet` facade.

use std::collections::HashMap;

use crate::error::VoucherCoreError;
use crate::models::conflict::{
    ForkKey, KnownFingerprints, MAX_FOREIGN_GOSSIP_CACHE, OfflineGossipCache, OwnFingerprints,
    ProofOfDoubleSpend, ProofStore, ResolutionEndorsement, TransactionFingerprint,
};
use crate::models::profile::{UserIdentity, VoucherStore};
use crate::models::voucher::{Transaction, Voucher};
use crate::services::crypto::{get_hash, get_hash_from_slices};
use crate::services::utils::{get_current_timestamp, to_canonical_json};
use crate::wallet::DoubleSpendCheckResult;
use chrono::{DateTime, Datelike, NaiveDate, SecondsFormat};
use rand::Rng;

/// Maximum number of `ResolutionEndorsement` entries stored per `ProofOfDoubleSpend`.
pub const MAX_RESOLUTION_ENDORSEMENTS: usize = 32;

/// Maximum UTF-8 byte length allowed for `ResolutionEndorsement::notes`.
pub const MAX_ENDORSEMENT_NOTES_BYTES: usize = 512;

/// Maximum number of colliding spend branches retained per `ProofOfDoubleSpend` when merging N-way forks.
pub const MAX_CONFLICT_BRANCHES: usize = 16;

/// Maximum UTF-8 byte length allowed for `ResolutionEndorsement::resolution_timestamp`.
const MAX_ENDORSEMENT_TIMESTAMP_BYTES: usize = 64;

/// Derives the canonical indivisible `ForkKey` for a spend transaction (returns `None` for genesis/invalid).
pub fn fork_key_for_transaction(tx: &Transaction, is_test: bool) -> Option<ForkKey> {
    if tx.t_type == "init" {
        return None;
    }
    let trap = tx.trap_data.as_ref()?;
    let eph = tx.sender_ephemeral_pub.as_deref()?;
    let key = ForkKey::new(
        trap.ds_tag.clone(),
        eph.to_string(),
        trap.commitment_c.clone(),
        is_test,
    );
    key.is_valid_spend_key().then_some(key)
}

/// Derives the canonical indivisible `ForkKey` for a spend fingerprint (returns `None` for genesis/invalid).
pub fn fork_key_for_fingerprint(fp: &TransactionFingerprint) -> Option<ForkKey> {
    if is_init_fingerprint(fp) {
        return None;
    }
    let key = ForkKey::from_fingerprint(fp);
    key.is_valid_spend_key().then_some(key)
}

/// Outcome of admitting a verified foreign Live trace into the single-pot `OfflineGossipCache`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForeignGossipOutcome {
    /// Rejected (Test voucher, genesis, invalid ForkKey, or failed V5 signature).
    Rejected,
    /// Identical trace (`ForkKey` + `t_id`) already cached.
    Duplicate,
    /// Admitted into the 2,000-entry random-eviction cache (1 entry per `ForkKey`).
    Inserted,
    /// Second valid distinct trace for an existing `ForkKey` — triggers immediate SST-V5 extraction.
    Collision {
        existing: Box<TransactionFingerprint>,
        incoming: Box<TransactionFingerprint>,
    },
}

/// Admits a single foreign Live trace into `OfflineGossipCache` under Law 1:
/// - Rejects Test vouchers, genesis entries, invalid `ForkKey`s, and unverified V5 signatures.
/// - Neutralizes untrusted wire retention with local retention.
/// - Enforces strictly 1 entry per `ForkKey`: a second distinct valid trace returns `Collision`
///   for immediate SST-V5 extraction instead of accumulating buckets.
/// - Uses random eviction at `MAX_FOREIGN_GOSSIP_CACHE` (2,000) while preserving arrival order
///   for the newest ~50 window.
pub fn insert_foreign_gossip_trace(
    gossip_cache: &mut OfflineGossipCache,
    fp: TransactionFingerprint,
) -> ForeignGossipOutcome {
    insert_foreign_gossip_trace_for_sender(gossip_cache, fp, None)
}

/// Admits a verified foreign Live trace into `OfflineGossipCache`, enforcing
/// `MAX_FOREIGN_TRACES_PER_SENDER` when `sender_id` is supplied (`B5`).
pub fn insert_foreign_gossip_trace_for_sender(
    gossip_cache: &mut OfflineGossipCache,
    mut fp: TransactionFingerprint,
    sender_id: Option<&str>,
) -> ForeignGossipOutcome {
    if fp.non_redeemable_test_voucher || is_init_fingerprint(&fp) {
        return ForeignGossipOutcome::Rejected;
    }
    let key = ForkKey::from_fingerprint(&fp);
    if !key.is_valid_spend_key() || !verify_fingerprint_signature(&fp) {
        return ForeignGossipOutcome::Rejected;
    }
    assign_local_retention_to_wire_entry(&mut fp);

    if let Some(pos) = gossip_cache
        .foreign_traces
        .iter()
        .position(|existing| ForkKey::from_fingerprint(existing) == key)
    {
        if gossip_cache.foreign_traces[pos].t_id == fp.t_id {
            return ForeignGossipOutcome::Duplicate;
        }
        let existing = gossip_cache.foreign_traces[pos].clone();
        return ForeignGossipOutcome::Collision {
            existing: Box::new(existing),
            incoming: Box::new(fp),
        };
    }

    if let Some(sid) = sender_id.map(str::trim).filter(|s| !s.is_empty()) {
        let keys = gossip_cache
            .foreign_trace_senders
            .entry(sid.to_string())
            .or_default();
        while keys.len() >= crate::models::conflict::MAX_FOREIGN_TRACES_PER_SENDER {
            let evicted_fk = keys.remove(0);
            gossip_cache
                .foreign_traces
                .retain(|existing| ForkKey::from_fingerprint(existing) != evicted_fk);
        }
        keys.push(key.clone());
    }

    if gossip_cache.foreign_traces.len() >= MAX_FOREIGN_GOSSIP_CACHE {
        let mut rng = rand::thread_rng();
        let evict_idx = rng.gen_range(0..gossip_cache.foreign_traces.len());
        let evicted = gossip_cache.foreign_traces.remove(evict_idx);
        let evicted_fk = ForkKey::from_fingerprint(&evicted);
        gossip_cache.foreign_trace_senders.retain(|_, fks| {
            fks.retain(|k| k != &evicted_fk);
            !fks.is_empty()
        });
    }
    gossip_cache.foreign_traces.push(fp);
    ForeignGossipOutcome::Inserted
}

/// Returns `true` when `c` is a non-empty, non-placeholder spend trap commitment.
pub(crate) fn is_valid_spend_commitment(c: &str) -> bool {
    !c.is_empty() && c != crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER
}

/// Returns `true` when both spend commitment values are valid (non-empty, non-`"none"`) and equal.
pub(crate) fn spend_commitment_matches(tx_c: &str, fp_c: &str) -> bool {
    is_valid_spend_commitment(fp_c) && tx_c == fp_c
}

/// Rounds an RFC3339 timestamp to the microsecond end of its UTC calendar month
/// (`YYYY-MM-DDT23:59:59.999999Z`), aligning archived-voucher retention with
/// month-rounded transaction fingerprints.
pub(crate) fn end_of_month_rfc3339(rfc3339: &str) -> Result<String, VoucherCoreError> {
    let parsed_date = DateTime::parse_from_rfc3339(rfc3339).map_err(|e| {
        VoucherCoreError::InvalidTimestamp(format!("Failed to parse valid_until: {}", e))
    })?;

    let year = parsed_date.year();
    let month = parsed_date.month();

    let first_of_next_month = if month == 12 {
        NaiveDate::from_ymd_opt(year + 1, 1, 1)
    } else {
        NaiveDate::from_ymd_opt(year, month + 1, 1)
    }
    .ok_or_else(|| {
        VoucherCoreError::InvalidTimestamp("Failed to calculate next month's date".to_string())
    })?;

    let last_day_of_month = first_of_next_month.pred_opt().ok_or_else(|| {
        VoucherCoreError::InvalidTimestamp("Failed to get last day of month".to_string())
    })?;
    let end_of_month_dt = last_day_of_month
        .and_hms_micro_opt(23, 59, 59, 999999)
        .ok_or_else(|| {
            VoucherCoreError::InvalidTimestamp("Failed to set time for end of month".to_string())
        })?
        .and_utc();
    Ok(end_of_month_dt.to_rfc3339_opts(SecondsFormat::Micros, true))
}

/// Creates a single, self-authenticating fingerprint for a given transaction.
/// Contains the logic for anonymizing the `valid_until` timestamp.
pub fn create_fingerprint_for_transaction(
    transaction: &Transaction,
    voucher: &Voucher,
) -> Result<TransactionFingerprint, VoucherCoreError> {
    // 1. Anonymize the `valid_until` timestamp by rounding to the end of the month.
    let valid_until_rounded = end_of_month_rfc3339(&voucher.valid_until)?;

    // 2. Build the fingerprint carrying the full SST V5 zero-knowledge proof
    // (`commitment_c`, `trap_p`, `sigma_c`, `sigma_z_x`, `sigma_z_h`), or canonical
    // `"none"` placeholders for genesis (`init`) transactions.
    let (tag, commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h) = if transaction.t_type == "init"
    {
        let fallback_tag = crate::services::crypto::get_ds_tag(
            &transaction.prev_hash,
            transaction.sender_ephemeral_pub.as_deref().unwrap_or(""),
        )?;
        let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER.to_string();
        (
            fallback_tag,
            none.clone(),
            none.clone(),
            none.clone(),
            none.clone(),
            none,
        )
    } else if let Some(trap) = &transaction.trap_data {
        (
            trap.ds_tag.clone(),
            trap.commitment_c.clone(),
            trap.trap_p.clone(),
            trap.sigma_c.clone(),
            trap.sigma_z_x.clone(),
            trap.sigma_z_h.clone(),
        )
    } else {
        return Err(VoucherCoreError::MissingTrapData);
    };

    // For 'init' fingerprints the RAW transaction-level deletable_at is kept
    // (it is cryptographically bound into the V5 layer2_signature and init
    // fingerprints never leave the wallet via gossip). For spends the
    // anonymized month-rounded voucher validity is used for retention only.
    let effective_deletable_at = if transaction.t_type == "init" {
        transaction
            .deletable_at
            .clone()
            .unwrap_or(valid_until_rounded)
    } else {
        valid_until_rounded
    };

    let fp_voucher_hop_binding = if transaction.t_type == "init" {
        crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER.to_string()
    } else {
        let l2_vid = crate::services::l2_gateway::extract_layer2_voucher_id(voucher)?;
        crate::services::l2_gateway::calculate_voucher_hop_binding(&l2_vid, &tag)
    };

    Ok(TransactionFingerprint {
        ds_tag: tag,
        t_id: transaction.t_id.clone(),
        encrypted_timestamp: encrypt_transaction_timestamp(transaction)?,
        layer2_signature: transaction.layer2_signature.clone().unwrap_or_default(),
        sender_ephemeral_pub: transaction.sender_ephemeral_pub.clone().unwrap_or_default(),
        deletable_at: effective_deletable_at,
        commitment_c,
        trap_p,
        sigma_c,
        sigma_z_x,
        sigma_z_h,
        voucher_hop_binding: fp_voucher_hop_binding,
        privacy_guard_hash: crate::services::l2_gateway::privacy_guard_commitment(
            transaction.privacy_guard.as_deref(),
        ),
        non_redeemable_test_voucher: voucher.non_redeemable_test_voucher,
    })
}

/// SECURITY GATE (V5 Protocol): Verifies a fingerprint's embedded
/// `layer2_signature` under [`TransactionFingerprint::sender_ephemeral_pub`] over
/// the canonical `HMC_TX_AUTH_V5` digest, WITHOUT re-running the SST V5 Sigma proof.
pub(crate) fn verify_fingerprint_l2_signature(fp: &TransactionFingerprint) -> bool {
    let ephem_pub_bytes = match crate::services::crypto::decode_bs58_fixed::<32>(
        &fp.sender_ephemeral_pub,
        "sender_ephemeral_pub",
    ) {
        Ok(v) => v,
        Err(e) => {
            log::debug!(
                "Fingerprint signature verification failed: invalid sender_ephemeral_pub: {e:?}"
            );
            return false;
        }
    };
    let t_id_bytes = match crate::services::crypto::decode_bs58_fixed::<32>(&fp.t_id, "t_id") {
        Ok(v) => v,
        Err(e) => {
            log::debug!("Fingerprint signature verification failed: invalid t_id: {e:?}");
            return false;
        }
    };
    let sig_bytes = match crate::services::crypto::decode_bs58_fixed::<64>(
        &fp.layer2_signature,
        "layer2_signature",
    ) {
        Ok(v) => v,
        Err(e) => {
            log::debug!(
                "Fingerprint signature verification failed: invalid layer2_signature: {e:?}"
            );
            return false;
        }
    };

    let verifying_key = match ed25519_dalek::VerifyingKey::from_bytes(&ephem_pub_bytes) {
        Ok(k) => k,
        Err(e) => {
            log::debug!("Fingerprint signature verification failed: invalid verifying key: {e:?}");
            return false;
        }
    };
    let signature = ed25519_dalek::Signature::from_bytes(&sig_bytes);

    let (challenge_tag, deletable_at) = if is_init_fingerprint(fp) {
        (fp.t_id.clone(), Some(fp.deletable_at.as_str()))
    } else {
        (fp.ds_tag.clone(), None)
    };

    let payload_hash = crate::services::l2_gateway::calculate_l2_payload_hash_raw(
        &fp.voucher_hop_binding,
        &challenge_tag,
        &t_id_bytes,
        &ephem_pub_bytes,
        &fp.commitment_c,
        &fp.trap_p,
        &fp.sigma_c,
        &fp.sigma_z_x,
        &fp.sigma_z_h,
        fp.encrypted_timestamp,
        deletable_at,
        &fp.privacy_guard_hash,
        fp.non_redeemable_test_voucher,
    );

    let is_valid =
        crate::services::crypto::verify_ed25519(&verifying_key, &payload_hash, &signature);
    if !is_valid {
        log::debug!(
            "Fingerprint signature verification failed: signature mismatch for t_id={}",
            fp.t_id
        );
    }
    is_valid
}

/// SECURITY GATE (V5 Protocol): Verifies that a fingerprint's SST V5 Sigma proof
/// (for spend fingerprints) and embedded `HMC_TX_AUTH_V5` `layer2_signature` under
/// [`TransactionFingerprint::sender_ephemeral_pub`] both validate.
///
/// Challenge-tag selection mirrors [`crate::services::l2_gateway::derive_challenge_tag`]:
/// - init/no-trap fingerprint (see [`is_init_fingerprint`]): challenge tag is
///   `fp.t_id`, and the raw `deletable_at` is bound into the digest.
/// - otherwise (spend fingerprint): challenge tag is `fp.ds_tag`.
///
/// Returns `false` for malformed inputs (invalid base58, wrong lengths,
/// missing key/signature, or invalid SST V5 Sigma proof) — fail-closed.
pub fn verify_fingerprint_signature(fp: &TransactionFingerprint) -> bool {
    if crate::services::crypto::decode_bs58_fixed::<32>(&fp.ds_tag, "ds_tag").is_err() {
        log::debug!("Fingerprint signature verification failed: invalid ds_tag");
        return false;
    }
    if !is_init_fingerprint(fp) {
        let ephem_pub_bytes = match crate::services::crypto::decode_bs58_fixed::<32>(
            &fp.sender_ephemeral_pub,
            "sender_ephemeral_pub",
        ) {
            Ok(v) => v,
            Err(e) => {
                log::debug!(
                    "Fingerprint signature verification failed: invalid sender_ephemeral_pub: {e:?}"
                );
                return false;
            }
        };
        let trap = crate::services::trap_manager::trap_data_from_fingerprint(fp);
        if let Err(e) = crate::services::trap_manager::verify_sst_v5_proof(
            &trap,
            &ephem_pub_bytes,
            &fp.ds_tag,
            &fp.t_id,
            &fp.privacy_guard_hash,
        ) {
            log::debug!(
                "Fingerprint SST V5 proof verification failed for t_id={}: {e}",
                fp.t_id
            );
            return false;
        }
    }

    verify_fingerprint_l2_signature(fp)
}

/// Canonical marker for genesis ('init') fingerprints, which carry no SST V5 proof
/// (`"none"` across all 5 proof fields and `voucher_hop_binding`) and never circulate in gossip.
pub fn is_init_fingerprint(fp: &TransactionFingerprint) -> bool {
    let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
    fp.commitment_c == none
        && fp.trap_p == none
        && fp.sigma_c == none
        && fp.sigma_z_x == none
        && fp.sigma_z_h == none
}

/// Parses an RFC 3339 timestamp string into nanoseconds since the Unix epoch.
pub(crate) fn parse_rfc3339_nanos(s: &str) -> Option<u128> {
    chrono::DateTime::parse_from_rfc3339(s)
        .ok()
        .and_then(|dt| dt.timestamp_nanos_opt())
        .and_then(|n| u128::try_from(n).ok())
}

pub(crate) const CLOCK_SKEW_NANOS: u128 = 24 * 3600 * 1_000_000_000;
pub(crate) const DEFAULT_LOOKBACK_NANOS: u128 = 365 * 24 * 3600 * 1_000_000_000;

/// Checks timestamp plausibility for competing conflict branches.
/// Rejects year-1970 sentinels (`0`) and beyond `now + CLOCK_SKEW_NANOS`.
/// When a causal local `predecessor_floor` (`creation_date` or prior hop `t_time`) exists,
/// enforces only that causal floor without applying the 365-day lookback clip.
pub(crate) fn is_plausible_conflict_timestamp(
    cand_nanos: u128,
    predecessor_floor: Option<(u128, bool)>,
    dynamic_baseline_nanos: u128,
    now_nanos: u128,
) -> bool {
    let max_plausible_nanos = now_nanos.saturating_add(CLOCK_SKEW_NANOS);
    if cand_nanos == 0 || cand_nanos > max_plausible_nanos {
        return false;
    }
    match predecessor_floor {
        Some((floor, true)) => cand_nanos > floor,
        Some((floor, false)) => cand_nanos >= floor,
        None => cand_nanos >= dynamic_baseline_nanos.saturating_sub(DEFAULT_LOOKBACK_NANOS),
    }
}

pub(crate) fn strict_max_floor(
    current: Option<(u128, bool)>,
    nanos: u128,
    strict: bool,
) -> Option<(u128, bool)> {
    Some(match current {
        None => (nanos, strict),
        Some((c_nanos, c_strict)) => {
            if nanos > c_nanos || (nanos == c_nanos && strict && !c_strict) {
                (nanos, strict)
            } else {
                (c_nanos, c_strict)
            }
        }
    })
}

/// Canonical "did THIS user author this transaction?" predicate.
///
/// # SECURITY (WH3-00-903): single source of truth for sender attribution
/// The transfer path (`transaction_handler::_execute_single_transfer`)
/// counts anonymous stealth/flexible spends (sender_id = None,
/// recipient = ANONYMOUS_ID) as own sends, and its direct fingerprint insert
/// stores them without a sender check. Every scan/rebuild that recomputes
/// `own_fingerprints` MUST apply the identical definition, otherwise each
/// full-replace silently drops the directly inserted stealth entries and the
/// proactive self-double-spend guard goes blind.
///
/// Note on received vouchers: anonymity means authorship is intentionally
/// NOT derivable from chain data, so a received stealth voucher is counted
/// as own as well. This errs toward MORE protective self-double-spend
/// detection and richer evidence custody; distinct per-input `ds_tag`s make
/// spurious guard trips cryptographically impossible.
pub fn is_own_transaction(tx: &Transaction, user_id: &str) -> bool {
    tx.sender_id.as_deref() == Some(user_id)
        || (tx.sender_id.is_none() && tx.recipient_id == crate::models::voucher::ANONYMOUS_ID)
}

/// Local `(ds_tag -> {(eph, is_test)})` and scoped output anchor `(H(E) -> {(parent_t_id, H(C))})`
/// bindings preventing commitment re-splitting and cross-realm relabeling without allowing
/// unrelated transactions to poison gossip admission (#3).
#[derive(Debug, Clone, Default)]
pub(crate) struct LocalInputBindings {
    pub(crate) ephs_by_ds_tag: HashMap<(String, bool), std::collections::HashSet<String>>,
    pub(crate) by_ds_tag: HashMap<(String, bool), std::collections::HashSet<(String, String)>>,
    pub(crate) output_anchors_by_eph_hash: HashMap<(String, bool), Vec<(String, String)>>,
}

impl LocalInputBindings {
    pub(crate) fn allows(
        &self,
        ds_tag: &str,
        eph_pub: &str,
        commitment_c: &str,
        is_test: bool,
    ) -> bool {
        let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
        if commitment_c.is_empty() || commitment_c == none {
            return false;
        }
        let realm_key = (ds_tag.to_string(), is_test);
        // Reject Test evidence whenever ANY local Live voucher shares the same `ds_tag`.
        if is_test {
            let live_key = (ds_tag.to_string(), false);
            if self.ephs_by_ds_tag.contains_key(&live_key) || self.by_ds_tag.contains_key(&live_key)
            {
                return false;
            }
        }
        if let Some(allowed_ephs) = self.ephs_by_ds_tag.get(&realm_key)
            && !allowed_ephs.contains(eph_pub)
        {
            return false;
        }
        if let Some(allowed_pairs) = self.by_ds_tag.get(&realm_key)
            && !allowed_pairs
                .iter()
                .any(|(e, c)| e == eph_pub && c == commitment_c)
        {
            return false;
        }
        if let Ok(eph_bytes) =
            crate::services::crypto::decode_bs58_fixed::<32>(eph_pub, "sender_ephemeral_pub")
        {
            let eph_hash = crate::services::crypto::get_hash(eph_bytes);
            if is_test
                && let Some(live_anchors) = self
                    .output_anchors_by_eph_hash
                    .get(&(eph_hash.clone(), false))
                && live_anchors.iter().any(|(parent_tid, _)| {
                    crate::services::crypto::get_ds_tag(parent_tid, eph_pub)
                        .ok()
                        .as_deref()
                        == Some(ds_tag)
                })
            {
                return false;
            }
            if let Some(anchors) = self.output_anchors_by_eph_hash.get(&(eph_hash, is_test)) {
                let mut matching_parent_anchors = anchors.iter().filter(|(parent_tid, _)| {
                    crate::services::crypto::get_ds_tag(parent_tid, eph_pub)
                        .ok()
                        .as_deref()
                        == Some(ds_tag)
                });
                if let Some(first) = matching_parent_anchors.next() {
                    let Ok(c_bytes) = crate::services::crypto::decode_bs58_fixed::<32>(
                        commitment_c,
                        "commitment_c",
                    ) else {
                        return false;
                    };
                    let c_hash = crate::services::crypto::get_hash(c_bytes);
                    if first.1 != c_hash && !matching_parent_anchors.any(|(_, ch)| ch == &c_hash) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Extracts `(ds_tag, sender_ephemeral_pub, commitment_c)` identifying the exact double-spend fork of `proof`.
pub(crate) fn proof_fork_key(proof: &ProofOfDoubleSpend) -> Option<(&str, &str, &str)> {
    let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
    if proof.ds_tag.is_empty() {
        return None;
    }
    let (eph, c) = proof
        .conflicting_transactions
        .iter()
        .filter_map(|tx| {
            let e = tx.sender_ephemeral_pub.as_deref()?;
            let c = tx.trap_data.as_ref().map(|td| td.commitment_c.as_str())?;
            (!e.is_empty() && !c.is_empty() && c != none).then_some((e, c))
        })
        .chain(proof.fingerprints.iter().filter_map(|fp| {
            (!fp.sender_ephemeral_pub.is_empty()
                && !fp.commitment_c.is_empty()
                && fp.commitment_c != none)
                .then_some((fp.sender_ephemeral_pub.as_str(), fp.commitment_c.as_str()))
        }))
        .next()?;
    Some((proof.ds_tag.as_str(), eph, c))
}

/// Returns `true` iff `tx` binds cryptographically to `fork_key` (`is_test, ds_tag, E, C`).
pub fn tx_matches_fork_key(tx: &Transaction, voucher_is_test: bool, fork_key: &ForkKey) -> bool {
    if voucher_is_test != fork_key.is_test || !fork_key.is_valid_spend_key() {
        return false;
    }
    let Some(trap) = tx.trap_data.as_ref() else {
        return false;
    };
    tx.sender_ephemeral_pub.as_deref() == Some(fork_key.sender_ephemeral_pub.as_str())
        && spend_commitment_matches(&trap.commitment_c, &fork_key.commitment_c)
        && (trap.ds_tag == fork_key.ds_tag
            || crate::services::crypto::get_ds_tag(&tx.prev_hash, &fork_key.sender_ephemeral_pub)
                .is_ok_and(|t| t == fork_key.ds_tag))
}

/// Returns `true` iff `tx` binds cryptographically to the same `(non_redeemable_test_voucher, ds_tag, E, C)`
/// spend fork as `proof` (via stored `trap_data` or recomputed `get_ds_tag(prev_hash, eph)`).
pub fn tx_matches_proof_fork(
    tx: &Transaction,
    voucher_is_test: bool,
    proof: &ProofOfDoubleSpend,
) -> bool {
    let Some((proof_ds_tag, proof_eph, proof_c)) = proof_fork_key(proof) else {
        return false;
    };
    let fk = ForkKey::new(
        proof_ds_tag.to_string(),
        proof_eph.to_string(),
        proof_c.to_string(),
        proof.non_redeemable_test_voucher,
    );
    tx_matches_fork_key(tx, voucher_is_test, &fk)
}

/// Scans the `VoucherStore` and builds the current fingerprint collections.
/// This function correctly partitions the fingerprints into the critical "own"
/// history and the general "known" history.
pub fn scan_and_rebuild_fingerprints(
    voucher_store: &VoucherStore,
    user_id: &str,
) -> Result<(OwnFingerprints, KnownFingerprints), VoucherCoreError> {
    let mut own = OwnFingerprints::default();
    let mut known = KnownFingerprints::default();

    for instance in voucher_store.vouchers.values() {
        // Ignore endorsed vouchers during fingerprint scan, since they do not belong
        // to the user and must not contribute to double-spend detection.
        if matches!(
            instance.status,
            crate::wallet::instance::VoucherStatus::Endorsed { .. }
        ) {
            continue;
        }
        for tx in &instance.voucher.transactions {
            let fingerprint = create_fingerprint_for_transaction(tx, &instance.voucher)?;

            // Every transaction is added to the general local history.
            // CORRECTION: Prevent duplicates. A Vec is used to preserve order,
            // but we check for uniqueness before adding.
            let known_entry = known
                .local_history
                .entry(fingerprint.ds_tag.clone())
                .or_default();
            if !known_entry
                .iter()
                .any(|e| same_spend_evidence(e, &fingerprint))
            {
                known_entry.push(fingerprint.clone());
            }

            // Only if the user authored the transaction is the fingerprint
            // also added to the critical "own" fingerprints.
            // SECURITY (WH3-00-903): the canonical is_sender definition
            // (see [`is_own_transaction`]) includes anonymous stealth/flexible
            // spends; a stricter filter here would make every full-replace
            // rebuild wipe the directly inserted stealth history.
            if is_own_transaction(tx, user_id) {
                let own_entry = own.history.entry(fingerprint.ds_tag.clone()).or_default();
                if !own_entry
                    .iter()
                    .any(|e| same_spend_evidence(e, &fingerprint))
                {
                    own_entry.push(fingerprint);
                }
            }
        }
    }
    for fps in known.local_history.values_mut() {
        sort_and_dedup_fingerprints(fps);
    }
    for fps in own.history.values_mut() {
        sort_and_dedup_fingerprints(fps);
    }
    Ok((own, known))
}

/// True when two fingerprints represent the exact same spend transaction content
/// on `(ds_tag, sender_ephemeral_pub, commitment_c, is_test, t_id)`.
pub(crate) fn same_spend_evidence(a: &TransactionFingerprint, b: &TransactionFingerprint) -> bool {
    a.ds_tag == b.ds_tag
        && a.sender_ephemeral_pub == b.sender_ephemeral_pub
        && a.commitment_c == b.commitment_c
        && a.non_redeemable_test_voucher == b.non_redeemable_test_voucher
        && a.t_id == b.t_id
}

/// Stable spend-content ordering; signature/guard-reencryption variants deduplicate on
/// `(ds_tag, sender_ephemeral_pub, t_id)`.
pub(crate) fn sort_and_dedup_fingerprints(fingerprints: &mut Vec<TransactionFingerprint>) {
    fingerprints.sort_by(|a, b| {
        (
            (
                a.ds_tag.as_str(),
                a.sender_ephemeral_pub.as_str(),
                a.t_id.as_str(),
                a.non_redeemable_test_voucher,
                a.commitment_c.as_str(),
                a.trap_p.as_str(),
                a.sigma_c.as_str(),
            ),
            (
                a.sigma_z_x.as_str(),
                a.sigma_z_h.as_str(),
                a.encrypted_timestamp,
                a.voucher_hop_binding.as_str(),
                a.privacy_guard_hash.as_str(),
                a.layer2_signature.as_str(),
                a.deletable_at.as_str(),
            ),
        )
            .cmp(&(
                (
                    b.ds_tag.as_str(),
                    b.sender_ephemeral_pub.as_str(),
                    b.t_id.as_str(),
                    b.non_redeemable_test_voucher,
                    b.commitment_c.as_str(),
                    b.trap_p.as_str(),
                    b.sigma_c.as_str(),
                ),
                (
                    b.sigma_z_x.as_str(),
                    b.sigma_z_h.as_str(),
                    b.encrypted_timestamp,
                    b.voucher_hop_binding.as_str(),
                    b.privacy_guard_hash.as_str(),
                    b.layer2_signature.as_str(),
                    b.deletable_at.as_str(),
                ),
            ))
    });
    fingerprints.dedup_by(|a, b| same_spend_evidence(a, b));
}

/// Synthesizes a `TransactionFingerprint` from a full conflicting `Transaction`, preserving
/// encrypted timestamp formatting (`u128` literal or RFC3339 encryption) rather than falling back to `0`.
pub(crate) fn synthesize_fingerprint_from_tx(
    tx: &Transaction,
    voucher_hop_binding: String,
    deletable_at: String,
    non_redeemable_test_voucher: bool,
) -> Option<TransactionFingerprint> {
    let (Some(eph), Some(sig), Some(trap)) = (
        &tx.sender_ephemeral_pub,
        &tx.layer2_signature,
        &tx.trap_data,
    ) else {
        return None;
    };
    let encrypted_timestamp = tx
        .t_time
        .parse::<u128>()
        .ok()
        .or_else(|| encrypt_transaction_timestamp(tx).ok())
        .unwrap_or(0);
    Some(TransactionFingerprint {
        ds_tag: trap.ds_tag.clone(),
        t_id: tx.t_id.clone(),
        commitment_c: trap.commitment_c.clone(),
        trap_p: trap.trap_p.clone(),
        sigma_c: trap.sigma_c.clone(),
        sigma_z_x: trap.sigma_z_x.clone(),
        sigma_z_h: trap.sigma_z_h.clone(),
        sender_ephemeral_pub: eph.clone(),
        layer2_signature: sig.clone(),
        privacy_guard_hash: crate::services::l2_gateway::privacy_guard_commitment(
            tx.privacy_guard.as_deref(),
        ),
        voucher_hop_binding,
        encrypted_timestamp,
        deletable_at,
        non_redeemable_test_voucher,
    })
}

/// Performs a complete double-spend check across own history, local voucher history,
/// non-overridden sealed proofs, and verified foreign gossip traces — strictly grouped
/// and keyed by indivisible `ForkKey` (Law 1).
///
/// Respects `entry.local_override == true` (forgiven proofs never re-emit conflicts) and
/// emits ONLY genuine `>= 2`-branch colliding `ForkKey`s (zero `unverifiable_warnings`).
pub fn check_for_double_spend(
    own_fingerprints: &OwnFingerprints,
    known_fingerprints: &KnownFingerprints,
    proof_store: &ProofStore,
    gossip_cache: &OfflineGossipCache,
) -> DoubleSpendCheckResult {
    check_for_double_spend_with_witnesses(
        own_fingerprints,
        known_fingerprints,
        proof_store,
        gossip_cache,
        None,
    )
}

/// Checks local fingerprint stores, sealed proofs, separated `WitnessProofStore` proofs (#2),
/// and the volatile `OfflineGossipCache` keyed by indivisible `ForkKey` (Law 1).
pub fn check_for_double_spend_with_witnesses(
    own_fingerprints: &OwnFingerprints,
    known_fingerprints: &KnownFingerprints,
    proof_store: &ProofStore,
    gossip_cache: &OfflineGossipCache,
    witness_store: Option<&crate::models::conflict::WitnessProofStore>,
) -> DoubleSpendCheckResult {
    let mut result = DoubleSpendCheckResult::default();
    let mut by_fork_key: HashMap<ForkKey, std::collections::HashSet<TransactionFingerprint>> =
        HashMap::new();

    let mut add_fp = |fp: &TransactionFingerprint| {
        let key = ForkKey::from_fingerprint(fp);
        if key.is_valid_spend_key() {
            by_fork_key.entry(key).or_default().insert(fp.clone());
        }
    };

    for fps in own_fingerprints.history.values() {
        for fp in fps {
            add_fp(fp);
        }
    }
    for fps in known_fingerprints.local_history.values() {
        for fp in fps {
            add_fp(fp);
        }
    }
    for fp in &gossip_cache.foreign_traces {
        add_fp(fp);
    }
    for [fp_a, fp_b] in &gossip_cache.proven_live_pairs {
        if fp_a.non_redeemable_test_voucher != fp_b.non_redeemable_test_voucher {
            continue;
        }
        let key_a = ForkKey::from_fingerprint(fp_a);
        if !key_a.is_valid_spend_key() || key_a != ForkKey::from_fingerprint(fp_b) {
            continue;
        }
        if !verify_fingerprint_signature(fp_a) || !verify_fingerprint_signature(fp_b) {
            continue;
        }
        add_fp(fp_a);
        add_fp(fp_b);
    }

    let add_proof_evidence =
        |proof: &ProofOfDoubleSpend, add_fp: &mut dyn FnMut(&TransactionFingerprint)| {
            for fp in &proof.fingerprints {
                add_fp(fp);
            }
            if proof.fingerprints.is_empty() {
                for tx in &proof.conflicting_transactions {
                    let Some(trap) = &tx.trap_data else {
                        continue;
                    };
                    let inferred_binding = known_fingerprints
                        .local_history
                        .get(&trap.ds_tag)
                        .and_then(|v| v.first())
                        .map(|f| f.voucher_hop_binding.clone())
                        .unwrap_or_else(|| {
                            crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER.to_string()
                        });
                    if let Some(fp) = synthesize_fingerprint_from_tx(
                        tx,
                        inferred_binding,
                        proof.deletable_at.clone(),
                        proof.non_redeemable_test_voucher,
                    ) {
                        add_fp(&fp);
                    }
                }
            }
        };

    // Include non-overridden sealed proofs and witness proofs so clearing volatile cache or
    // intermediary-forwarded burned vouchers cannot hide proven fraud (#2).
    let mut overridden_proof_ids: std::collections::HashSet<&str> =
        std::collections::HashSet::new();
    let mut overridden_keys: std::collections::HashSet<ForkKey> = std::collections::HashSet::new();
    for entry in proof_store.proofs.values() {
        if entry.local_override {
            overridden_proof_ids.insert(entry.proof.proof_id.as_str());
            for fk in entry.proof.extract_fork_keys() {
                overridden_keys.insert(fk);
            }
            continue;
        }
        add_proof_evidence(&entry.proof, &mut add_fp);
    }

    if let Some(w_store) = witness_store {
        for w_proof in &w_store.entries {
            if overridden_proof_ids.contains(w_proof.proof_id.as_str())
                || w_proof
                    .extract_fork_keys()
                    .iter()
                    .any(|fk| overridden_keys.contains(fk))
            {
                continue;
            }
            add_proof_evidence(w_proof, &mut add_fp);
        }
    }

    for (fork_key, fps_set) in by_fork_key {
        if overridden_keys.contains(&fork_key) {
            continue;
        }
        let mut fps_vec: Vec<TransactionFingerprint> = fps_set.into_iter().collect();
        sort_and_dedup_fingerprints(&mut fps_vec);
        let unique_t_ids: std::collections::HashSet<&str> =
            fps_vec.iter().map(|fp| fp.t_id.as_str()).collect();
        if unique_t_ids.len() > 1 {
            result.verifiable_conflicts.insert(fork_key, fps_vec);
        }
    }
    result
}

/// Derives the deterministic `proof_id` for a double-spend conflict bound to the full 4-tuple
/// `ForkKey` (`ds_tag, sender_ephemeral_pub, commitment_c, is_test_voucher`) (#4).
///
/// Formula (canonical, shared by creation AND import verification):
/// `proof_id = SHA3-256_len_prefixed("HMC_PROOF_ID_V1" || is_test || offender_pk_bytes || ds_tag_bytes || eph_bytes || c_bytes)`.
pub fn derive_proof_id(
    offender_id: &str,
    ds_tag: &str,
    sender_ephemeral_pub: &str,
    commitment_c: &str,
    is_test_voucher: bool,
) -> Result<String, VoucherCoreError> {
    if offender_id.len() > 256 {
        return Err(VoucherCoreError::ProofImport(
            "Invalid offender_id length".to_string(),
        ));
    }
    let sanitized: String = offender_id.chars().filter(|c| !c.is_whitespace()).collect();
    let offender_pk_bytes = if let Some(rest) = sanitized.strip_prefix("did:key:z") {
        if rest.len() > 64 {
            return Err(VoucherCoreError::ProofImport(
                "Invalid offender_id did format".to_string(),
            ));
        }
        bs58::decode(rest).into_vec().map_err(|_| {
            VoucherCoreError::ProofImport("Invalid offender_id did format".to_string())
        })?
    } else {
        // Fallback for anonymous offenders (Gossip soft proofs):
        // If there is no DID format, use the bytes of the offender_id string
        // as a replacement for the public key bytes. This enables deterministic
        // proof_id calculation even for conflicts where the identity of the
        // offender has not yet been mathematically extracted.
        sanitized.into_bytes()
    };

    let ds_tag_bytes = crate::services::crypto::decode_bs58_fixed::<32>(ds_tag, "ds_tag")
        .map_err(|_| VoucherCoreError::ProofImport("Invalid ds_tag format".to_string()))?;
    let encode_component = |value: &str, allow_none_placeholder: bool| -> Vec<u8> {
        if value.is_empty() {
            Vec::new()
        } else if allow_none_placeholder
            && value == crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER
        {
            b"none".to_vec()
        } else if let Ok(raw) =
            crate::services::crypto::decode_bs58_fixed::<32>(value, "proof_id_field")
        {
            let mut v = Vec::with_capacity(33);
            v.push(0x01);
            v.extend_from_slice(&raw);
            v
        } else {
            // Canonical length-prefixed encoding for synthetic/non-32B test placeholders;
            // disjoint from 0x00 (empty), 0x01 (32B Base58), and b"none" (0x6e).
            let raw = value.as_bytes();
            let mut v = Vec::with_capacity(5 + raw.len());
            v.push(0x02);
            v.extend_from_slice(&(raw.len() as u32).to_be_bytes());
            v.extend_from_slice(raw);
            v
        }
    };
    let eph_bytes = encode_component(sender_ephemeral_pub, false);
    let c_bytes = encode_component(commitment_c, true);

    Ok(get_hash_from_slices(&[
        b"HMC_PROOF_ID_V1",
        &[u8::from(is_test_voucher)],
        &offender_pk_bytes,
        &ds_tag_bytes,
        &eph_bytes,
        &c_bytes,
    ]))
}

/// Attempts deterministic SST V5 permanent `did:key` extraction from colliding trap evidence in `proof`.
pub(crate) fn extract_sst_v5_did_from_proof_traps(
    proof: &ProofOfDoubleSpend,
) -> Option<(String, ed25519_dalek::VerifyingKey)> {
    let mut candidates: Vec<TransactionFingerprint> = proof.fingerprints.clone();
    for tx in &proof.conflicting_transactions {
        if !candidates.iter().any(|fp| fp.t_id == tx.t_id) {
            let tx_ds_tag = tx.trap_data.as_ref().map(|t| t.ds_tag.as_str());
            let mut bindings: Vec<&str> = vec!["none", ""];
            for fp in &proof.fingerprints {
                if tx_ds_tag == Some(fp.ds_tag.as_str())
                    && !bindings.contains(&fp.voucher_hop_binding.as_str())
                {
                    bindings.push(fp.voucher_hop_binding.as_str());
                }
            }
            for vid in bindings {
                if let Some(fp) = synthesize_fingerprint_from_tx(
                    tx,
                    vid.to_string(),
                    proof.deletable_at.clone(),
                    proof.non_redeemable_test_voucher,
                ) && verify_fingerprint_l2_signature(&fp)
                {
                    candidates.push(fp);
                    break;
                }
            }
        }
    }
    for i in 0..candidates.len() {
        for j in (i + 1)..candidates.len() {
            if let Ok(point) = crate::services::trap_manager::extract_sst_v5_identity(
                &candidates[i],
                &candidates[j],
            ) {
                let pk_bytes = point.compress().to_bytes();
                if let Ok(pk) = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes)
                    && let Ok(did) = crate::services::crypto::create_user_id(&pk)
                {
                    return Some((did, pk));
                }
            }
        }
    }
    None
}

/// SECURITY GATE: Verifies the reporter signature of an imported proof.
/// Exact transaction-type marker for reconstructed gossip soft placeholders.
#[inline]
pub fn is_gossip_placeholder_tx(tx: &Transaction) -> bool {
    tx.t_type == "gossip_soft_placeholder"
}

#[inline]
fn is_valid_conflict_tx_type(t_type: &str) -> bool {
    matches!(
        t_type,
        "init" | "transfer" | "split" | "redeem" | "claim" | "gossip_soft_placeholder"
    )
}

#[derive(serde::Serialize)]
struct ProofReporterDigestPayload<'a> {
    proof_id: &'a str,
    offender_id: &'a str,
    fork_point_prev_hash: &'a str,
    ds_tag: &'a str,
    conflicting_transactions: &'a [Transaction],
    fingerprints: &'a [TransactionFingerprint],
    relay_evidence: &'a Option<crate::models::conflict::RelayEvidenceEnvelope>,
    reporter_id: &'a str,
    report_timestamp: &'a str,
    affected_voucher_name: &'a Option<String>,
    voucher_standard_uuid: &'a Option<String>,
    non_redeemable_test_voucher: bool,
}

/// Computes the canonical SHA3-256 signing digest covering all semantic fields of a
/// `ProofOfDoubleSpend` (`#17b`, excluding local `deletable_at` and independent `resolutions`).
pub fn compute_proof_reporter_digest(
    proof: &ProofOfDoubleSpend,
) -> Result<String, VoucherCoreError> {
    let payload = ProofReporterDigestPayload {
        proof_id: &proof.proof_id,
        offender_id: &proof.offender_id,
        fork_point_prev_hash: &proof.fork_point_prev_hash,
        ds_tag: &proof.ds_tag,
        conflicting_transactions: &proof.conflicting_transactions,
        fingerprints: &proof.fingerprints,
        relay_evidence: &proof.relay_evidence,
        reporter_id: &proof.reporter_id,
        report_timestamp: &proof.report_timestamp,
        affected_voucher_name: &proof.affected_voucher_name,
        voucher_standard_uuid: &proof.voucher_standard_uuid,
        non_redeemable_test_voucher: proof.non_redeemable_test_voucher,
    };
    let canonical = to_canonical_json(&payload)?;
    Ok(get_hash_from_slices(&[
        b"HMC_PROOF_REPORTER_V1",
        canonical.as_bytes(),
    ]))
}

/// Updates `reporter_id` + `report_timestamp` and signs all semantic fields of `proof` (`#17b`).
pub fn resign_proof_of_double_spend(
    proof: &mut ProofOfDoubleSpend,
    reporter_identity: &UserIdentity,
) -> Result<(), VoucherCoreError> {
    proof.reporter_id = reporter_identity.user_id.clone();
    proof.report_timestamp = get_current_timestamp();
    let digest = compute_proof_reporter_digest(proof)?;
    let sig_bytes = crate::services::crypto::sign_ed25519_domain(
        &reporter_identity.signing_key,
        crate::services::crypto::SIG_DOMAIN_CONFLICT_PROOF,
        digest.as_bytes(),
    );
    proof.reporter_signature = bs58::encode(sig_bytes.to_bytes()).into_string();
    Ok(())
}

/// Cryptographically verifies `reporter_signature` over all semantic fields of `proof`
/// and fails closed on invalid or future (> now + 5m) `report_timestamp` (`#17b`).
pub fn verify_reporter_signature(proof: &ProofOfDoubleSpend) -> Result<(), VoucherCoreError> {
    let report_dt = DateTime::parse_from_rfc3339(&proof.report_timestamp).map_err(|_| {
        VoucherCoreError::ProofImport(
            "Cannot import proof: invalid RFC3339 report_timestamp.".to_string(),
        )
    })?;
    if report_dt > crate::services::utils::now_utc() + chrono::Duration::minutes(5) {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: report_timestamp is too far in the future.".to_string(),
        ));
    }
    let reporter_pk = crate::services::crypto::get_pubkey_from_user_id(&proof.reporter_id)
        .map_err(|_| {
            VoucherCoreError::ProofImport(format!(
                "Cannot import proof: reporter_id '{}' is not a valid DID identity.",
                proof.reporter_id
            ))
        })?;
    let sig_bytes = crate::services::crypto::decode_bs58_fixed::<64>(
        &proof.reporter_signature,
        "reporter_signature",
    )
    .map_err(|e| {
        VoucherCoreError::ProofImport(format!(
            "Cannot import proof: invalid reporter_signature: {}",
            e
        ))
    })?;
    let signature = ed25519_dalek::Signature::from_bytes(&sig_bytes);
    let digest = compute_proof_reporter_digest(proof)?;

    if !crate::services::crypto::verify_ed25519_domain(
        &reporter_pk,
        crate::services::crypto::SIG_DOMAIN_CONFLICT_PROOF,
        digest.as_bytes(),
        &signature,
    ) {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: reporter_signature does not verify over proof contents."
                .to_string(),
        ));
    }
    Ok(())
}

/// Matches all spend data available in both full transactions and fingerprints (`#4`).
pub fn fingerprint_matches_transaction(fp: &TransactionFingerprint, tx: &Transaction) -> bool {
    let is_placeholder = is_gossip_placeholder_tx(tx);
    let ts_and_guard_match = if is_placeholder {
        true
    } else {
        parse_rfc3339_nanos(&tx.t_time).is_some_and(|tx_ns| {
            decrypt_transaction_timestamp(tx, fp.encrypted_timestamp).ok() == Some(tx_ns)
        }) && crate::services::l2_gateway::privacy_guard_commitment(tx.privacy_guard.as_deref())
            == fp.privacy_guard_hash
    };
    tx.t_id == fp.t_id
        && tx.layer2_signature.as_deref() == Some(fp.layer2_signature.as_str())
        && tx.sender_ephemeral_pub.as_deref() == Some(fp.sender_ephemeral_pub.as_str())
        && tx.trap_data.as_ref().is_some_and(|t| {
            t.ds_tag == fp.ds_tag
                && t.commitment_c == fp.commitment_c
                && t.trap_p == fp.trap_p
                && t.sigma_c == fp.sigma_c
                && t.sigma_z_x == fp.sigma_z_x
                && t.sigma_z_h == fp.sigma_z_h
        })
        && ts_and_guard_match
}

/// SECURITY GATE: Structural collision validation for imported proofs.
///
/// Ensures the contained transactions form a genuine double spend on `(ds_tag, E)`
/// with allowlisted `t_type`s, distinct `t_id`s sharing `fork_point_prev_hash`,
/// 1-to-1 bijection with `fingerprints` when present, and bound `proof_id`.
pub fn verify_proof_structure(proof: &ProofOfDoubleSpend) -> Result<(), VoucherCoreError> {
    crate::services::crypto::decode_bs58_fixed::<32>(&proof.ds_tag, "ds_tag").map_err(|_| {
        VoucherCoreError::ProofImport(
            "Cannot import proof: invalid proof ds_tag format.".to_string(),
        )
    })?;

    let txs = &proof.conflicting_transactions;
    if txs.len() < 2 {
        return Err(VoucherCoreError::ProofImport(format!(
            "Cannot import proof: expected at least 2 conflicting transactions, found {}.",
            txs.len()
        )));
    }

    let mut seen_t_ids = std::collections::HashSet::new();
    let mut tx_by_tid: HashMap<&str, &Transaction> = HashMap::with_capacity(txs.len());
    let mut input_keys = std::collections::HashSet::new();
    let mut ds_tags = std::collections::HashSet::new();
    let mut commitments = std::collections::HashSet::new();
    let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;

    for tx in txs {
        if !is_valid_conflict_tx_type(&tx.t_type) {
            return Err(VoucherCoreError::ProofImport(format!(
                "Cannot import proof: disallowed transaction t_type '{}'.",
                tx.t_type
            )));
        }
        input_keys.insert(tx.sender_ephemeral_pub.as_deref());
        if !seen_t_ids.insert(&tx.t_id) {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: duplicate t_id among conflicting transactions.".to_string(),
            ));
        }
        tx_by_tid.insert(tx.t_id.as_str(), tx);
        if tx.prev_hash != proof.fork_point_prev_hash {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: conflicting transactions do not share the fork point prev_hash.".to_string(),
            ));
        }

        if is_gossip_placeholder_tx(tx) {
            let trap = tx.trap_data.as_ref().ok_or_else(|| {
                VoucherCoreError::ProofImport(
                    "Cannot import proof: gossip soft placeholder missing trap_data.".to_string(),
                )
            })?;
            if trap.commitment_c == none && trap.trap_p == none && trap.sigma_c == none {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: init placeholder cannot prove a spend collision."
                        .to_string(),
                ));
            }
            if trap.commitment_c.is_empty() || trap.commitment_c == none {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: placeholder missing valid commitment_c.".to_string(),
                ));
            }
            commitments.insert(trap.commitment_c.clone());
            let expected_tag = if tx.prev_hash == trap.ds_tag {
                trap.ds_tag.clone()
            } else {
                crate::services::crypto::get_ds_tag(
                    &tx.prev_hash,
                    tx.sender_ephemeral_pub.as_deref().unwrap_or(""),
                )?
            };
            if trap.ds_tag != expected_tag {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: gossip soft placeholder ds_tag does not match the fork point.".to_string(),
                ));
            }
            ds_tags.insert(trap.ds_tag.clone());
            let eph_pub_raw = tx.sender_ephemeral_pub.as_ref().ok_or_else(|| {
                VoucherCoreError::ProofImport(
                    "Cannot import proof: gossip soft placeholder missing sender_ephemeral_pub."
                        .to_string(),
                )
            })?;
            crate::services::crypto::decode_bs58_fixed::<32>(
                eph_pub_raw,
                "sender_ephemeral_pub",
            )
            .map_err(|_| {
                VoucherCoreError::ProofImport(
                    "Cannot import proof: gossip soft placeholder sender_ephemeral_pub must be 32 bytes."
                        .to_string(),
                )
            })?;
            continue;
        }

        let eph_pub_raw = tx.sender_ephemeral_pub.as_ref().ok_or_else(|| {
            VoucherCoreError::ProofImport(
                "Cannot import proof: conflicting transaction missing sender_ephemeral_pub."
                    .to_string(),
            )
        })?;
        let _ =
            crate::services::crypto::decode_bs58_fixed::<32>(eph_pub_raw, "sender_ephemeral_pub")
                .map_err(|e| VoucherCoreError::ProofImport(e.to_string()))?;

        let trap = tx.trap_data.as_ref().ok_or_else(|| {
            VoucherCoreError::ProofImport(
                "Cannot import proof: conflicting transaction missing trap_data.".to_string(),
            )
        })?;
        if trap.commitment_c.is_empty() || trap.commitment_c == none {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: conflicting transaction missing valid commitment_c."
                    .to_string(),
            ));
        }
        commitments.insert(trap.commitment_c.clone());

        let recomputed_ds_tag = crate::services::crypto::get_ds_tag(&tx.prev_hash, eph_pub_raw)
            .map_err(|e| VoucherCoreError::ProofImport(e.to_string()))?;
        if trap.ds_tag != recomputed_ds_tag {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: trap_data.ds_tag does not match recomputed input tag."
                    .to_string(),
            ));
        }
        ds_tags.insert(recomputed_ds_tag);
    }

    if input_keys.len() != 1 || input_keys.contains(&None) {
        return Err(VoucherCoreError::ProofImport(
            "Conflicting evidence must share one ephemeral input key".into(),
        ));
    }
    if commitments.len() != 1 {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: conflicting transactions must share a single commitment_c."
                .into(),
        ));
    }
    let expected_commitment = commitments.iter().next().expect("len == 1");
    if ds_tags.len() != 1 || !ds_tags.contains(&proof.ds_tag) {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: transactions do not collide on a single ds_tag matching proof.ds_tag."
                .to_string(),
        ));
    }
    if proof
        .fingerprints
        .iter()
        .any(|fp| fp.ds_tag != proof.ds_tag || &fp.commitment_c != expected_commitment)
    {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: fingerprint ds_tag or commitment_c mismatches proof.".to_string(),
        ));
    }
    if proof
        .fingerprints
        .iter()
        .any(|fp| fp.non_redeemable_test_voucher != proof.non_redeemable_test_voucher)
    {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: fingerprint non_redeemable_test_voucher mismatches proof."
                .to_string(),
        ));
    }
    if !proof.fingerprints.is_empty() {
        let requires_full_fp_coverage = !proof.offender_id.starts_with("ephemeral:");
        if (requires_full_fp_coverage && proof.fingerprints.len() != txs.len())
            || proof.fingerprints.len() > txs.len()
        {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: fingerprints must have a 1-to-1 correspondence with conflicting transactions."
                    .to_string(),
            ));
        }
        let mut seen_fp_tids = std::collections::HashSet::with_capacity(proof.fingerprints.len());
        for fp in &proof.fingerprints {
            if !seen_fp_tids.insert(&fp.t_id) {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: duplicate t_id among fingerprints.".to_string(),
                ));
            }
            let Some(tx) = tx_by_tid.get(fp.t_id.as_str()) else {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: fingerprint references unknown conflicting transaction."
                        .to_string(),
                ));
            };
            if !fingerprint_matches_transaction(fp, tx) {
                return Err(VoucherCoreError::ProofImport(
                    "Cannot import proof: fingerprint does not match its corresponding transaction."
                        .to_string(),
                ));
            }
        }
        if txs
            .iter()
            .any(|tx| is_gossip_placeholder_tx(tx) && !seen_fp_tids.contains(&tx.t_id))
        {
            return Err(VoucherCoreError::ProofImport(
                "Cannot import proof: placeholder transaction lacks matching fingerprint."
                    .to_string(),
            ));
        }
    }
    let expected_eph = input_keys.iter().next().and_then(|o| *o).unwrap_or("");
    let expected_proof_id = derive_proof_id(
        &proof.offender_id,
        &proof.ds_tag,
        expected_eph,
        expected_commitment,
        proof.non_redeemable_test_voucher,
    )?;
    if proof.proof_id != expected_proof_id {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::InvariantViolation {
                message: "Cannot import proof: proof_id is inconsistent with offender/ds_tag data."
                    .to_string(),
            },
        ));
    }
    if DateTime::parse_from_rfc3339(&proof.deletable_at).is_err() {
        return Err(VoucherCoreError::ProofImport(
            "Cannot import proof: invalid RFC3339 deletable_at timestamp.".to_string(),
        ));
    }
    Ok(())
}

/// Creates a tamper-proof, portable proof (`ProofOfDoubleSpend`).
pub fn create_proof_of_double_spend(
    offender_id: String,
    fork_point_prev_hash: String,
    ds_tag: String,
    conflicting_transactions: Vec<Transaction>,
    deletable_at: String,
    reporter_identity: &UserIdentity,
    non_redeemable_test_voucher: bool,
) -> Result<ProofOfDoubleSpend, VoucherCoreError> {
    if DateTime::parse_from_rfc3339(&deletable_at).is_err() {
        return Err(VoucherCoreError::ProofImport(
            "Cannot create proof: invalid RFC3339 deletable_at timestamp.".to_string(),
        ));
    }
    let eph_for_id = conflicting_transactions
        .iter()
        .find_map(|tx| tx.sender_ephemeral_pub.as_deref())
        .unwrap_or("");
    let c_for_id = conflicting_transactions
        .iter()
        .find_map(|tx| tx.trap_data.as_ref().map(|td| td.commitment_c.as_str()))
        .unwrap_or("");
    let proof_id = derive_proof_id(
        &offender_id,
        &ds_tag,
        eph_for_id,
        c_for_id,
        non_redeemable_test_voucher,
    )?;
    let mut proof = ProofOfDoubleSpend {
        schema_version: crate::models::conflict::CURRENT_PROOF_SCHEMA_VERSION,
        fingerprints: Vec::new(),
        relay_evidence: None,
        proof_id,
        offender_id,
        fork_point_prev_hash,
        ds_tag,
        conflicting_transactions,
        deletable_at,
        reporter_id: reporter_identity.user_id.clone(),
        report_timestamp: String::new(),
        reporter_signature: String::new(),
        affected_voucher_name: None,
        voucher_standard_uuid: None,
        resolutions: None,
        non_redeemable_test_voucher,
    };
    resign_proof_of_double_spend(&mut proof, reporter_identity)?;

    Ok(proof)
}

/// Pure helper that merges new branch/fingerprint/placeholder-upgrade/metadata evidence from
/// `incoming` into `existing` for the same `(proof_id, ds_tag)`.
///
/// Guarantees:
/// - Rejects mismatched `non_redeemable_test_voucher` classification (`#17b`).
/// - Never downgrades a real `fork_point_prev_hash` (`!= ds_tag`) to a placeholder `ds_tag`.
/// - Upgrades placeholder `gossip_soft_placeholder` transactions to real full transactions by `t_id`
///   and normalizes remaining placeholder `prev_hash` values so `verify_proof_structure` stays valid.
/// - Merges conflicting branches without dropping prior branches (enforcing `MAX_CONFLICT_BRANCHES`
///   while prioritizing `local_t_ids` and non-placeholder branches).
/// - Merges deduplicated fingerprints, longer `deletable_at`, missing display metadata, and
///   additional `resolutions` without overwriting existing endorsements, and re-signs `existing`
///   under `local_identity` whenever any signed semantic field changes (`#17b`).
pub fn merge_proof_of_double_spend(
    existing: &mut ProofOfDoubleSpend,
    mut incoming: ProofOfDoubleSpend,
    local_t_ids: &std::collections::HashSet<String>,
    local_identity: Option<&UserIdentity>,
    predecessor_floor: Option<(u128, bool)>,
) -> Result<bool, VoucherCoreError> {
    if existing.proof_id != incoming.proof_id || existing.ds_tag != incoming.ds_tag {
        return Err(VoucherCoreError::ProofImport(
            "Cannot merge proofs with differing proof_id or ds_tag".to_string(),
        ));
    }
    if existing.non_redeemable_test_voucher != incoming.non_redeemable_test_voucher {
        return Err(VoucherCoreError::ProofImport(
            "Cannot merge proofs with differing non_redeemable_test_voucher classification"
                .to_string(),
        ));
    }
    let none = crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER;
    let extract_eph = |p: &ProofOfDoubleSpend| -> Option<String> {
        proof_fork_key(p)
            .map(|k| k.1.to_string())
            .or_else(|| {
                p.conflicting_transactions
                    .iter()
                    .filter_map(|tx| tx.sender_ephemeral_pub.as_deref())
                    .find(|e| !e.is_empty())
                    .map(str::to_string)
            })
            .or_else(|| {
                p.fingerprints
                    .iter()
                    .map(|fp| fp.sender_ephemeral_pub.as_str())
                    .find(|e| !e.is_empty())
                    .map(str::to_string)
            })
    };
    if let (Some(ex_e), Some(in_e)) = (extract_eph(existing), extract_eph(&incoming))
        && ex_e != in_e
    {
        return Err(VoucherCoreError::ProofImport(
            "Cannot merge proofs with differing sender_ephemeral_pub".to_string(),
        ));
    }
    let extract_c = |p: &ProofOfDoubleSpend| -> Option<String> {
        proof_fork_key(p).map(|k| k.2.to_string()).or_else(|| {
            p.fingerprints
                .iter()
                .map(|fp| fp.commitment_c.clone())
                .find(|c| !c.is_empty() && c != none)
        })
    };
    if let (Some(ex_c), Some(in_c)) = (extract_c(existing), extract_c(&incoming))
        && ex_c != in_c
    {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::CommitmentMismatchInConflict {
                ds_tag: existing.ds_tag.clone(),
            },
        ));
    }

    let mut changed = false;
    let mut signed_changed = false;

    // 1. Canonicalize fork_point_prev_hash: real prev_hash always beats placeholder (== ds_tag).
    let existing_has_real_prev = existing.fork_point_prev_hash != existing.ds_tag
        && existing
            .conflicting_transactions
            .iter()
            .any(|tx| !is_gossip_placeholder_tx(tx));
    let incoming_has_real_prev = incoming.fork_point_prev_hash != incoming.ds_tag
        && incoming
            .conflicting_transactions
            .iter()
            .any(|tx| !is_gossip_placeholder_tx(tx));

    if !existing_has_real_prev && incoming_has_real_prev {
        existing.fork_point_prev_hash = incoming.fork_point_prev_hash.clone();
        changed = true;
        signed_changed = true;
    }

    let canonical_prev_hash = existing.fork_point_prev_hash.clone();
    for tx in &mut existing.conflicting_transactions {
        if is_gossip_placeholder_tx(tx) && tx.prev_hash != canonical_prev_hash {
            tx.prev_hash = canonical_prev_hash.clone();
            changed = true;
            signed_changed = true;
        }
    }
    for tx in &mut incoming.conflicting_transactions {
        if is_gossip_placeholder_tx(tx) && tx.prev_hash != canonical_prev_hash {
            tx.prev_hash = canonical_prev_hash.clone();
        }
    }

    // 2. Merge conflicting transactions by t_id (real tx replaces placeholder).
    for in_tx in incoming.conflicting_transactions {
        if let Some(pos) = existing
            .conflicting_transactions
            .iter()
            .position(|tx| tx.t_id == in_tx.t_id)
        {
            if is_gossip_placeholder_tx(&existing.conflicting_transactions[pos])
                && !is_gossip_placeholder_tx(&in_tx)
            {
                existing.conflicting_transactions[pos] = in_tx;
                changed = true;
                signed_changed = true;
            }
        } else {
            existing.conflicting_transactions.push(in_tx);
            changed = true;
            signed_changed = true;
        }
    }

    // 3. Merge and deduplicate fingerprints.
    let pre_fp_len = existing.fingerprints.len();
    for fp in incoming.fingerprints {
        if !existing
            .fingerprints
            .iter()
            .any(|e| same_spend_evidence(e, &fp))
        {
            existing.fingerprints.push(fp);
            changed = true;
            signed_changed = true;
        }
    }
    sort_and_dedup_fingerprints(&mut existing.fingerprints);
    if existing.fingerprints.len() != pre_fp_len {
        changed = true;
        signed_changed = true;
    }

    // 4. Enforce DoS cap (`MAX_CONFLICT_BRANCHES = 16`), prioritizing local branches,
    // plausible earliest timestamps, and full transactions over placeholders.
    if existing.conflicting_transactions.len() > MAX_CONFLICT_BRANCHES {
        let now_nanos = crate::services::utils::now_utc()
            .timestamp_nanos_opt()
            .and_then(|n| u128::try_from(n).ok())
            .unwrap_or_default();
        let fp_by_tid: HashMap<&str, &TransactionFingerprint> = existing
            .fingerprints
            .iter()
            .map(|fp| (fp.t_id.as_str(), fp))
            .collect();
        let mut prioritized = std::mem::take(&mut existing.conflicting_transactions);
        let dynamic_baseline_nanos = prioritized
            .iter()
            .filter(|tx| local_t_ids.contains(&tx.t_id) && !is_gossip_placeholder_tx(tx))
            .filter_map(|tx| parse_rfc3339_nanos(&tx.t_time))
            .min()
            .map(|t| t.min(now_nanos))
            .unwrap_or(now_nanos);
        let branch_ts = |tx: &Transaction| -> Option<u128> {
            if !is_gossip_placeholder_tx(tx) {
                parse_rfc3339_nanos(&tx.t_time)
            } else {
                fp_by_tid.get(tx.t_id.as_str()).and_then(|fp| {
                    if existing.fork_point_prev_hash != existing.ds_tag {
                        let synth = Transaction {
                            t_id: tx.t_id.clone(),
                            prev_hash: existing.fork_point_prev_hash.clone(),
                            ..Default::default()
                        };
                        decrypt_transaction_timestamp(&synth, fp.encrypted_timestamp).ok()
                    } else {
                        None
                    }
                })
            }
        };
        prioritized.sort_by(|a, b| {
            let ts_a = branch_ts(a);
            let ts_b = branch_ts(b);
            let plausible_a = ts_a.is_some_and(|ns| {
                is_plausible_conflict_timestamp(
                    ns,
                    predecessor_floor,
                    dynamic_baseline_nanos,
                    now_nanos,
                )
            });
            let plausible_b = ts_b.is_some_and(|ns| {
                is_plausible_conflict_timestamp(
                    ns,
                    predecessor_floor,
                    dynamic_baseline_nanos,
                    now_nanos,
                )
            });
            let key_a = (
                u8::from(!local_t_ids.contains(&a.t_id)),
                u8::from(!plausible_a),
                ts_a.unwrap_or(u128::MAX),
                u8::from(is_gossip_placeholder_tx(a)),
                a.t_id.as_str(),
            );
            let key_b = (
                u8::from(!local_t_ids.contains(&b.t_id)),
                u8::from(!plausible_b),
                ts_b.unwrap_or(u128::MAX),
                u8::from(is_gossip_placeholder_tx(b)),
                b.t_id.as_str(),
            );
            key_a.cmp(&key_b)
        });
        prioritized.truncate(MAX_CONFLICT_BRANCHES);
        prioritized.sort_by(|a, b| a.t_id.cmp(&b.t_id));
        existing.conflicting_transactions = prioritized;

        let kept_ids: std::collections::HashSet<&str> = existing
            .conflicting_transactions
            .iter()
            .map(|tx| tx.t_id.as_str())
            .collect();
        existing
            .fingerprints
            .retain(|fp| kept_ids.contains(fp.t_id.as_str()));
        changed = true;
        signed_changed = true;
    } else {
        existing
            .conflicting_transactions
            .sort_by(|a, b| a.t_id.cmp(&b.t_id));
    }

    // 5. Merge deletable_at (max valid RFC3339), non-empty metadata, and non-overwriting resolutions.
    if let Ok(in_dt) = DateTime::parse_from_rfc3339(&incoming.deletable_at) {
        let should_update = match DateTime::parse_from_rfc3339(&existing.deletable_at) {
            Ok(ex_dt) => in_dt > ex_dt,
            Err(_) => true,
        };
        if should_update {
            existing.deletable_at = incoming.deletable_at;
            changed = true;
        }
    }
    if existing
        .affected_voucher_name
        .as_deref()
        .is_none_or(str::is_empty)
        && let Some(name) = incoming.affected_voucher_name
        && !name.is_empty()
    {
        existing.affected_voucher_name = Some(name);
        changed = true;
        signed_changed = true;
    }
    if existing
        .voucher_standard_uuid
        .as_deref()
        .is_none_or(str::is_empty)
        && let Some(uuid) = incoming.voucher_standard_uuid
        && !uuid.is_empty()
    {
        existing.voucher_standard_uuid = Some(uuid);
        changed = true;
        signed_changed = true;
    }
    if let Some(in_res) = incoming.resolutions {
        let own_pk = local_identity.map(|id| id.public_key);
        if merge_unverified_endorsements_for_proof(existing, &in_res, own_pk, &|_| false) > 0 {
            changed = true;
        }
    }

    if signed_changed && let Some(identity) = local_identity {
        resign_proof_of_double_spend(existing, identity)?;
    }

    Ok(changed)
}

/// Result of attempting to insert a verified resolution endorsement into a proof's list.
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
    endorser_pk: ed25519_dalek::VerifyingKey,
    own_pk: Option<ed25519_dalek::VerifyingKey>,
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

    if resolutions.len() < MAX_RESOLUTION_ENDORSEMENTS {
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

/// Merges already-verified `(ResolutionEndorsement, VerifyingKey)` pairs into `target`.
pub(crate) fn merge_verified_endorsement_pairs(
    target: &mut Option<Vec<ResolutionEndorsement>>,
    verified: Vec<(ResolutionEndorsement, ed25519_dalek::VerifyingKey)>,
    own_pk: Option<ed25519_dalek::VerifyingKey>,
    is_trusted: &dyn Fn(&str) -> bool,
) -> usize {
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

/// Verifies and merges candidate endorsements bound to `target_proof.proof_id`, enforcing
/// signature/content integrity, proof linkage, non-self-forgiveness, Ed25519 public-key
/// deduplication, and `MAX_RESOLUTION_ENDORSEMENTS` priority eviction.
pub(crate) fn merge_unverified_endorsements_for_proof(
    target_proof: &mut ProofOfDoubleSpend,
    candidates: &[ResolutionEndorsement],
    own_pk: Option<ed25519_dalek::VerifyingKey>,
    is_trusted: &dyn Fn(&str) -> bool,
) -> usize {
    if candidates.is_empty() {
        return 0;
    }
    let verified: Vec<(ResolutionEndorsement, ed25519_dalek::VerifyingKey)> = candidates
        .iter()
        .filter_map(|cand| {
            let endorser_pk = verify_resolution_endorsement_integrity(cand).ok()?;
            verify_resolution_endorsement_authorization(target_proof, cand, &endorser_pk).ok()?;
            Some((cand.clone(), endorser_pk))
        })
        .collect();
    merge_verified_endorsement_pairs(&mut target_proof.resolutions, verified, own_pk, is_trusted)
}

/// Creates and signs a resolution endorsement (`ResolutionEndorsement`) for an
/// existing conflict proof.
///
/// # Arguments
/// * `proof_id` - The ID of the `ProofOfDoubleSpend` being endorsed.
/// * `endorser_identity` - The identity of the participant confirming resolution.
/// * `notes` - An optional human-readable note (max `MAX_ENDORSEMENT_NOTES_BYTES` UTF-8 bytes).
///
/// # Returns
/// A `Result` containing the signed `ResolutionEndorsement`.
pub fn create_and_sign_resolution_endorsement(
    proof_id: &str,
    endorser_identity: &UserIdentity,
    notes: Option<String>,
) -> Result<ResolutionEndorsement, VoucherCoreError> {
    if notes
        .as_ref()
        .is_some_and(|n| n.len() > MAX_ENDORSEMENT_NOTES_BYTES)
    {
        return Err(VoucherCoreError::Wallet(
            crate::error::WalletError::EndorsementError {
                reason: format!(
                    "Endorsement notes exceed maximum length of {} bytes",
                    MAX_ENDORSEMENT_NOTES_BYTES
                ),
            },
        ));
    }

    let resolution_timestamp = get_current_timestamp();

    // 1. Create temporary object for hashing (without ID and signature)
    let endorsement_data = serde_json::json!({
        "proof_id": proof_id,
        "endorser_id": endorser_identity.user_id,
        "resolution_timestamp": resolution_timestamp,
        "notes": notes
    });

    // 2. Generate ID and signature
    let endorsement_id = get_hash(to_canonical_json(&endorsement_data)?);
    let signature_bytes = crate::services::crypto::sign_ed25519_domain(
        &endorser_identity.signing_key,
        crate::services::crypto::SIG_DOMAIN_ENDORSEMENT,
        endorsement_id.as_bytes(),
    );
    let endorser_signature = bs58::encode(signature_bytes.to_bytes()).into_string();

    // 3. Assemble final object
    Ok(ResolutionEndorsement {
        endorsement_id,
        proof_id: proof_id.to_string(),
        endorser_id: endorser_identity.user_id.clone(),
        resolution_timestamp,
        notes,
        endorser_signature,
    })
}

/// Verifies field bounds, timestamp syntax, canonical content hash (`endorsement_id`), and
/// Ed25519 signature of a [`ResolutionEndorsement`], returning the verified endorser public key.
pub(crate) fn verify_resolution_endorsement_integrity(
    endorsement: &ResolutionEndorsement,
) -> Result<ed25519_dalek::VerifyingKey, VoucherCoreError> {
    if endorsement
        .notes
        .as_ref()
        .is_some_and(|n| n.len() > MAX_ENDORSEMENT_NOTES_BYTES)
    {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::EndorsementError {
                reason: format!(
                    "Cannot add endorsement: notes exceed maximum length of {} bytes.",
                    MAX_ENDORSEMENT_NOTES_BYTES
                ),
            },
        ));
    }
    if endorsement.resolution_timestamp.len() > MAX_ENDORSEMENT_TIMESTAMP_BYTES
        || DateTime::parse_from_rfc3339(&endorsement.resolution_timestamp).is_err()
    {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::EndorsementError {
                reason: "Cannot add endorsement: resolution_timestamp must be valid RFC3339."
                    .to_string(),
            },
        ));
    }

    let expected_endorsement_id = get_hash(to_canonical_json(&serde_json::json!({
        "proof_id": endorsement.proof_id,
        "endorser_id": endorsement.endorser_id,
        "resolution_timestamp": endorsement.resolution_timestamp,
        "notes": endorsement.notes,
    }))?);
    if endorsement.endorsement_id != expected_endorsement_id {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::InvariantViolation {
                message: "Cannot add endorsement: endorsement_id does not match canonical hash of endorsement fields"
                    .to_string(),
            },
        ));
    }

    let endorser_pk = crate::services::crypto::ValidatedUserId::parse_exact(
        &endorsement.endorser_id,
    )
    .map(|uid| *uid.public_key())
    .map_err(|_| {
        crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
            message: format!(
                "Cannot add endorsement: endorser_id '{}' is not a resolvable DID identity.",
                endorsement.endorser_id
            ),
        })
    })?;
    let sig_bytes = crate::services::crypto::decode_bs58_fixed::<64>(
        &endorsement.endorser_signature,
        "endorser_signature",
    )
    .map_err(|e| {
        crate::Error::Wallet(crate::error::WalletError::InvariantViolation {
            message: format!("Cannot add endorsement: invalid endorser_signature: {}", e),
        })
    })?;
    let signature = ed25519_dalek::Signature::from_bytes(&sig_bytes);
    if !crate::services::crypto::verify_ed25519_domain(
        &endorser_pk,
        crate::services::crypto::SIG_DOMAIN_ENDORSEMENT,
        endorsement.endorsement_id.as_bytes(),
        &signature,
    ) {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::InvariantViolation {
                message: "Cannot add endorsement: endorser_signature does not verify over \
                 endorsement_id for the claimed endorser identity."
                    .to_string(),
            },
        ));
    }
    Ok(endorser_pk)
}

/// Checks proof linkage and non-self-forgiveness for an already integrity-verified
/// [`ResolutionEndorsement`].
///
/// Any non-offender participant (direct recipient, downstream offline victim, guarantor,
/// or community witness) may attach an advisory resolution endorsement. Self-endorsement
/// by `offender_id` is unconditionally rejected.
pub(crate) fn verify_resolution_endorsement_authorization(
    proof: &ProofOfDoubleSpend,
    endorsement: &ResolutionEndorsement,
    endorser_pk: &ed25519_dalek::VerifyingKey,
) -> Result<(), VoucherCoreError> {
    if endorsement.proof_id != proof.proof_id {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::InvariantViolation {
                message: "Cannot add endorsement: endorsement proof_id does not match target proof"
                    .to_string(),
            },
        ));
    }

    let ephem_offender_pk = proof
        .offender_id
        .strip_prefix("ephemeral:")
        .and_then(|s| {
            crate::services::crypto::decode_bs58_fixed::<32>(s, "ephemeral_offender").ok()
        })
        .and_then(|bytes| ed25519_dalek::VerifyingKey::from_bytes(&bytes).ok());
    let extracted_offender_pk = extract_sst_v5_did_from_proof_traps(proof).map(|(_, pk)| pk);
    let did_offender_pk = crate::services::crypto::get_pubkey_from_user_id(&proof.offender_id).ok();
    let is_offender_pk = did_offender_pk.as_ref() == Some(endorser_pk)
        || ephem_offender_pk.as_ref() == Some(endorser_pk)
        || extracted_offender_pk.as_ref() == Some(endorser_pk);

    if is_offender_pk {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::SecurityViolation(
                "Cannot add endorsement: offender cannot endorse their own conflict resolution"
                    .to_string(),
            ),
        ));
    }

    Ok(())
}

/// Verifies integrity, proof binding, and non-self-forgiveness of a [`ResolutionEndorsement`]
/// for a target [`ProofOfDoubleSpend`], returning the verified endorser public key.
pub(crate) fn verify_resolution_endorsement_for_proof_key(
    proof: &ProofOfDoubleSpend,
    endorsement: &ResolutionEndorsement,
) -> Result<ed25519_dalek::VerifyingKey, VoucherCoreError> {
    let endorser_pk = verify_resolution_endorsement_integrity(endorsement)?;
    verify_resolution_endorsement_authorization(proof, endorsement, &endorser_pk)?;
    Ok(endorser_pk)
}

/// Prunes expired or invalid foreign traces from `OfflineGossipCache` (`StorageTier::Cache`).
/// `#10`: Retains gossip traces across the 180-day courtesy-redeem grace window after
/// `deletable_at` (`valid_until`) so offline double-spend detection remains active until courtesy
/// redemption closes.
pub fn cleanup_gossip_cache(
    gossip_cache: &mut OfflineGossipCache,
    now: &DateTime<chrono::Utc>,
) -> usize {
    let grace = chrono::Duration::days(crate::models::voucher::COURTESY_REDEEM_GRACE_DAYS);
    let is_within_grace = |deletable_at: &str| {
        DateTime::parse_from_rfc3339(deletable_at)
            .is_ok_and(|dt| dt.with_timezone(&chrono::Utc) + grace > *now)
    };
    let before = gossip_cache.foreign_traces.len()
        + gossip_cache.local_tips.len()
        + gossip_cache.proven_live_pairs.len();
    gossip_cache.foreign_traces.retain(|fp| {
        !fp.non_redeemable_test_voucher
            && !is_init_fingerprint(fp)
            && is_within_grace(&fp.deletable_at)
            && verify_fingerprint_signature(fp)
    });
    gossip_cache.local_tips.retain(|fp| {
        !fp.non_redeemable_test_voucher
            && !is_init_fingerprint(fp)
            && (fp.deletable_at.is_empty() || is_within_grace(&fp.deletable_at))
    });
    gossip_cache.proven_live_pairs.retain(|pair| {
        is_within_grace(&pair[0].deletable_at) || is_within_grace(&pair[1].deletable_at)
    });
    let live_fks: std::collections::HashSet<ForkKey> = gossip_cache
        .foreign_traces
        .iter()
        .map(ForkKey::from_fingerprint)
        .collect();
    gossip_cache.foreign_trace_senders.retain(|_, fks| {
        fks.retain(|k| live_fks.contains(k));
        !fks.is_empty()
    });
    before.saturating_sub(
        gossip_cache.foreign_traces.len()
            + gossip_cache.local_tips.len()
            + gossip_cache.proven_live_pairs.len(),
    )
}

/// Cleans up the persistent fingerprint history based on a longer retention period.
/// Returns the number of removed entries.
pub fn cleanup_expired_histories(
    own_fingerprints: &mut OwnFingerprints,
    known_fingerprints: &mut KnownFingerprints,
    now: &DateTime<chrono::Utc>,
    grace_period: &chrono::Duration,
) -> usize {
    let mut count: usize = 0;
    own_fingerprints.history.retain(|_, fps| {
        let before = fps.len();
        fps.retain(|fp| {
            if let Ok(valid_until) = DateTime::parse_from_rfc3339(&fp.deletable_at)
                .map(|dt| dt.with_timezone(&chrono::Utc))
            {
                return match valid_until.checked_add_signed(*grace_period) {
                    Some(purge_date) => *now < purge_date,
                    None => true,
                };
            }
            true // In case of a parse error, keep it to be safe
        });
        count += before - fps.len();
        !fps.is_empty()
    });
    known_fingerprints.local_history.retain(|_, fps| {
        let before = fps.len();
        fps.retain(|fp| {
            if let Ok(valid_until) = DateTime::parse_from_rfc3339(&fp.deletable_at)
                .map(|dt| dt.with_timezone(&chrono::Utc))
            {
                return match valid_until.checked_add_signed(*grace_period) {
                    Some(purge_date) => *now < purge_date,
                    None => true,
                };
            }
            true // In case of a parse error, keep it to be safe
        });
        count += before - fps.len();
        !fps.is_empty()
    });
    count
}

/// Fixed sealed storage cap for `known_fingerprints.local_history`.
/// Deep foreign hops are evicted oldest-first once exceeded, while own spend
/// touchpoints (`own_fingerprints`), live voucher `init`/`tip` entries, and
/// `Quarantined`/`PendingReconciliation` vouchers remain protected.
pub const MAX_LOCAL_HISTORY_FINGERPRINTS: usize = 4_096;

/// Enforces `cap` across `known_fingerprints.local_history`, evicting the oldest
/// unprotected deep foreign hops first and keeping `protected_tids` intact.
pub fn enforce_local_history_cap(
    known_fingerprints: &mut KnownFingerprints,
    own_fingerprints: &OwnFingerprints,
    protected_tids: &std::collections::HashSet<String>,
    cap: usize,
) -> usize {
    let total: usize = known_fingerprints
        .local_history
        .values()
        .map(Vec::len)
        .sum();
    if total <= cap {
        return 0;
    }

    let own_tids: std::collections::HashSet<&str> = own_fingerprints
        .history
        .values()
        .flatten()
        .map(|fp| fp.t_id.as_str())
        .collect();

    let mut evictable: Vec<(Option<DateTime<chrono::Utc>>, usize, String, String)> = Vec::new();
    for (ds_tag, fps) in &known_fingerprints.local_history {
        for (idx, fp) in fps.iter().enumerate() {
            if protected_tids.contains(&fp.t_id) || own_tids.contains(fp.t_id.as_str()) {
                continue;
            }
            let deletable = DateTime::parse_from_rfc3339(&fp.deletable_at)
                .ok()
                .map(|dt| dt.with_timezone(&chrono::Utc));
            evictable.push((deletable, idx, ds_tag.clone(), fp.t_id.clone()));
        }
    }

    let excess = total - cap;
    evictable.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.cmp(&b.2))
            .then_with(|| a.3.cmp(&b.3))
    });

    let to_remove: std::collections::HashSet<(String, usize)> = evictable
        .into_iter()
        .take(excess)
        .map(|(_, idx, ds_tag, _)| (ds_tag, idx))
        .collect();

    if to_remove.is_empty() {
        return 0;
    }

    let mut removed = 0usize;
    known_fingerprints.local_history.retain(|ds_tag, fps| {
        let mut idx = 0usize;
        fps.retain(|_| {
            let keep = !to_remove.contains(&(ds_tag.clone(), idx));
            idx += 1;
            if !keep {
                removed += 1;
            }
            keep
        });
        !fps.is_empty()
    });
    removed
}

/// SECURITY (HMSEC-SA06-15): Neutral wire marker that replaces the
/// voucher-derived retention timestamp in the GOSSIP WIRE FORMAT (forwarded
/// bundle fingerprints). All transactions of one voucher family share the
/// same coarse voucher-validity-derived deadline; publishing it verbatim lets
/// passive observers cluster anonymous spends into origin families. The exact
/// value remains strictly local for retention cleanup.
pub const NEUTRAL_WIRE_DEADLINE: &str = "";

/// SECURITY (HMSEC-SA06-15): Uniform local retention period assigned to
/// FOREIGN fingerprints at ingress. Wire deadlines are untrusted (they may be
/// attacker-chosen to poison retention or to leak voucher validity); every
/// admitted foreign trace receives this locally chosen deadline so
/// `cleanup_gossip_cache` RFC 3339 expiry checks work without carrying any
/// sender-controlled time information.
pub const FOREIGN_FINGERPRINT_RETENTION_DAYS: i64 = 180;

/// Retention floor in days for extracted permanent `did:key` witness proofs (`#16c`: 5y + 1y grace = 6y).
pub const WITNESS_PROOF_RETENTION_DAYS: i64 = 5 * 365;

/// Returns the local witness proof retention floor in days: 5 years for extracted permanent
/// `did:key` offenders, and 180 days for unextracted `ephemeral:` placeholders.
pub fn proof_retention_floor_days(offender_id: &str) -> i64 {
    if crate::services::crypto::get_pubkey_from_user_id(offender_id).is_ok() {
        WITNESS_PROOF_RETENTION_DAYS
    } else {
        FOREIGN_FINGERPRINT_RETENTION_DAYS
    }
}

/// Replaces a foreign fingerprint's wire retention claim with the uniform
/// locally chosen deadline ([`FOREIGN_FINGERPRINT_RETENTION_DAYS`]).
pub fn assign_local_retention_to_wire_entry(fp: &mut TransactionFingerprint) {
    let deadline = crate::services::utils::now_utc()
        + chrono::Duration::days(FOREIGN_FINGERPRINT_RETENTION_DAYS);
    fp.deletable_at = deadline.to_rfc3339_opts(SecondsFormat::Micros, true);
}

/// Derives deterministic 128-bit XOR key for L2 timestamp obfuscation from (prev_hash, t_id).
fn derive_timestamp_xor_key(transaction: &Transaction) -> Result<u128, VoucherCoreError> {
    let prev_hash_bytes =
        crate::services::crypto::decode_bs58_fixed::<32>(&transaction.prev_hash, "prev_hash")
            .map_err(|_| VoucherCoreError::Fingerprint("Invalid prev_hash format".to_string()))?;
    let t_id_bytes = crate::services::crypto::decode_bs58_fixed::<32>(&transaction.t_id, "t_id")?;

    let key_hash =
        crate::services::crypto::get_raw_hash_from_slices(&[&prev_hash_bytes, &t_id_bytes]);
    let key_bytes: [u8; 16] = key_hash[..16]
        .try_into()
        .expect("32-byte digest always contains at least 16 bytes");
    Ok(u128::from_le_bytes(key_bytes))
}

/// Encrypts the timestamp of a transaction for use in an L2 context.
///
/// Encryption is performed via XOR with a key that is deterministically derived from the
/// transaction itself. This ensures that anyone who possesses the
/// conflicting transactions can decrypt the timestamp.
///
/// # Arguments
/// * `transaction` - The transaction whose timestamp is to be encrypted.
///
/// # Returns
/// A `u128` value representing the encrypted timestamp in nanoseconds.
pub fn encrypt_transaction_timestamp(transaction: &Transaction) -> Result<u128, VoucherCoreError> {
    let nanos = DateTime::parse_from_rfc3339(&transaction.t_time)
        .map_err(|e| {
            VoucherCoreError::InvalidTimestamp(format!("Failed to parse timestamp: {}", e))
        })?
        .timestamp_nanos_opt()
        .ok_or_else(|| {
            VoucherCoreError::InvalidTimestamp(
                "Invalid timestamp for nanosecond conversion".to_string(),
            )
        })? as u128;

    let key = derive_timestamp_xor_key(transaction)?;

    Ok(nanos ^ key)
}

/// Decrypts the timestamp of a transaction that was encrypted with `encrypt_transaction_timestamp`.
///
/// Since encryption is based on XOR, the decryption function is identical.
///
/// # Arguments
/// * `transaction` - The transaction to which the timestamp belongs.
/// * `encrypted_nanos` - The encrypted timestamp in nanoseconds (`u128`).
///
/// # Returns
/// The original decrypted timestamp in nanoseconds.
pub fn decrypt_transaction_timestamp(
    transaction: &Transaction,
    encrypted_nanos: u128,
) -> Result<u128, VoucherCoreError> {
    let key = derive_timestamp_xor_key(transaction)?;

    Ok(encrypted_nanos ^ key)
}

#[cfg(test)]
mod law1_gossip_and_fork_key_tests {
    use super::*;

    #[test]
    fn fork_key_serde_roundtrip_and_invalid_rejected() {
        let live = ForkKey::new("ds1", "eph1", "comm1", false);
        let test = ForkKey::new("ds1", "eph1", "comm1", true);
        assert_ne!(live, test);
        let j = serde_json::to_string(&live).unwrap();
        assert_eq!(j, "\"ds1|eph1|comm1|live\"");
        let back: ForkKey = serde_json::from_str(&j).unwrap();
        assert_eq!(back, live);
        let bad_realm = serde_json::from_str::<ForkKey>("\"ds1|eph1|comm1|bogus\"")
            .expect_err("bogus realm must fail ForkKey deserialization");
        assert!(bad_realm.to_string().contains("invalid realm"));
        let missing_field = serde_json::from_str::<ForkKey>("\"ds1|eph1\"")
            .expect_err("truncated ForkKey must fail deserialization");
        assert!(missing_field.to_string().contains("missing commitment_c"));
    }

    #[test]
    fn gossip_cache_rejects_test_and_unverified_traces() {
        let mut cache = OfflineGossipCache::default();
        let test_fp = TransactionFingerprint {
            ds_tag: "ds_test".to_string(),
            t_id: "tx_test".to_string(),
            sender_ephemeral_pub: "eph_test".to_string(),
            commitment_c: "comm_test".to_string(),
            non_redeemable_test_voucher: true,
            ..Default::default()
        };
        assert_eq!(
            insert_foreign_gossip_trace(&mut cache, test_fp),
            ForeignGossipOutcome::Rejected
        );
        let forged_live = TransactionFingerprint {
            ds_tag: "ds_live".to_string(),
            t_id: "tx_live".to_string(),
            sender_ephemeral_pub: "eph_live".to_string(),
            commitment_c: "comm_live".to_string(),
            layer2_signature: "forged".to_string(),
            non_redeemable_test_voucher: false,
            ..Default::default()
        };
        assert_eq!(
            insert_foreign_gossip_trace(&mut cache, forged_live),
            ForeignGossipOutcome::Rejected
        );
        assert!(cache.is_empty());
    }

    #[test]
    fn issue10_cleanup_gossip_cache_retains_traces_across_180d_courtesy_grace() {
        let mut wallet =
            crate::test_utils::setup_in_memory_wallet(&crate::test_utils::ACTORS.alice.identity);
        let mut std_defs = std::collections::HashMap::new();
        std_defs.insert(
            crate::test_utils::REGULAR_TEST_STANDARD
                .0
                .immutable
                .identity
                .uuid
                .clone(),
            crate::test_utils::REGULAR_TEST_STANDARD.0.clone(),
        );
        let lid = crate::test_utils::add_voucher_to_wallet(
            &mut wallet,
            &crate::test_utils::ACTORS.alice.identity,
            "40",
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            true,
        )
        .unwrap();
        let tx_res = wallet
            .execute_multi_transfer_and_bundle(
                &crate::test_utils::ACTORS.alice.identity,
                &std_defs,
                crate::wallet::MultiTransferRequest {
                    recipient_id: crate::test_utils::ACTORS.bob.identity.user_id.clone(),
                    sources: vec![crate::wallet::SourceTransfer {
                        local_instance_id: lid,
                        amount_to_send: "40.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                    allow_known_offender_recipient: false,
                },
                None,
            )
            .unwrap();
        let opened = crate::services::bundle_processor::open_and_verify_bundle(
            &crate::test_utils::ACTORS.bob.identity,
            &tx_res.bundle_bytes,
        )
        .unwrap();
        let v = &opened.vouchers[0];
        let valid_fp =
            create_fingerprint_for_transaction(v.transactions.last().unwrap(), v).unwrap();
        let deletable_dt = DateTime::parse_from_rfc3339(&valid_fp.deletable_at)
            .unwrap()
            .with_timezone(&chrono::Utc);

        let mut cache = OfflineGossipCache::default();
        cache.local_tips.push(valid_fp.clone());
        assert_eq!(
            insert_foreign_gossip_trace(&mut cache, valid_fp.clone()),
            ForeignGossipOutcome::Inserted
        );
        let mut fp_alt = valid_fp.clone();
        fp_alt.t_id = "alt_pair_tid".to_string();
        cache.proven_live_pairs.push([valid_fp, fp_alt]);

        let foreign_dt = DateTime::parse_from_rfc3339(&cache.foreign_traces[0].deletable_at)
            .unwrap()
            .with_timezone(&chrono::Utc);
        assert!(foreign_dt < deletable_dt);

        // Day foreign_dt + 90 (inside 180d grace window for both foreign_dt and deletable_dt) -> all 3 retain
        let day_90 = foreign_dt + chrono::Duration::days(90);
        assert_eq!(cleanup_gossip_cache(&mut cache, &day_90), 0);
        assert_eq!(cache.local_tips.len(), 1);
        assert_eq!(cache.foreign_traces.len(), 1);
        assert_eq!(cache.proven_live_pairs.len(), 1);

        // Day foreign_dt + 181 -> only foreign_traces expires; local_tips & proven_live_pairs stay inside 180d grace
        let foreign_expired = foreign_dt + chrono::Duration::days(181);
        assert_eq!(cleanup_gossip_cache(&mut cache, &foreign_expired), 1);
        assert_eq!(cache.local_tips.len(), 1);
        assert!(cache.foreign_traces.is_empty());
        assert_eq!(cache.proven_live_pairs.len(), 1);

        // Day deletable_dt + 181 after courtesy grace window expires -> local_tips & proven_live_pairs pruned
        let day_181 = deletable_dt + chrono::Duration::days(181);
        assert_eq!(cleanup_gossip_cache(&mut cache, &day_181), 2);
        assert!(cache.is_empty());
    }
}
