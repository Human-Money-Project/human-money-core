//! # src/wallet/coin_selection.rs
//!
//! Gravitational Coin Selection for Human Money vouchers.
//!
//! Implements deterministic scoring and a 3-stage selection strategy:
//! Stage 1: Exact-Match-First (single voucher exactly equals target)
//! Stage 2: Subset-Sum (combination of vouchers exactly equals target, no split)
//! Stage 3: Greedy-Split (ranked list, midpoint + split-reserve scoring within `TRUST_BAND_MARGIN`)
//!
//! Scoring components (deterministic, summed):
//! - **Boomerang +10000**: voucher previously came from the current recipient (return flow).
//! - **Eigen -2500**: voucher was self-issued (creator == wallet owner) — penalty to avoid
//!   circulating own debt first.
//! - **FEFO / Relatives Alter 0..1000**: earlier-expiring vouchers score higher when expiry dates
//!   differ, falling back to relative creation age when expiry dates are identical.
//! - **S_chain only for own**: chain-length bonus only for self-issued vouchers.
//! - **S_fit Exact Match +300 / Split -100**: exact amount match bonus, split penalty.
//! - **S_wot 0..6000 (or negative veto)**: recipient-perspective WoT score; negative bonuses
//!   (`KnownOffender`) exclude the voucher completely.

use chrono::{DateTime, Utc};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::models::profile::UserIdentity;

/// Maximum recipient-perspective WoT bonus in coin selection.
pub const MAX_WOT_BONUS: i64 = 6_000;

/// Maximum score gap from `ranked[0]` within which ExactMatch / SubsetExact may bypass a split.
pub const TRUST_BAND_MARGIN: i64 = 1_500;

/// Maximum midpoint bonus awarded when splitting a voucher close to 50/50 (`Stage 3`).
const MIDPOINT_SPLIT_MAX_BONUS: i64 = 300;

/// Score penalty per already consumed split on a voucher branch (`Stage 3`).
const SPLIT_RESERVE_PENALTY_PER_SPLIT: i64 = 80;

/// Maximum voluntary round-up window above `target` in basis points (`2500` = +25%).
pub const ROUND_UP_MAX_BPS: u32 = 2_500;

/// Maximum number of voluntary split-free round-up options returned per transfer plan.
pub const MAX_ROUND_UP_OPTIONS: usize = 3;

/// Maximum `s_fit` swing (`-100` split to `+300` exact match) when target changes.
const ROUND_UP_FIT_MARGIN: i64 = 400;

/// Minimum relative spacing between two suggested round-up chips in basis points (`300` = 3%).
const ROUND_UP_MIN_STEP_BPS: u32 = 300;

/// Maximum free vouchers combined in a single round-up search.
const ROUND_UP_MAX_FREE_VOUCHERS: usize = 4;

/// Conservative selection byte target leaving headroom below `MAX_DECRYPTED_BUNDLE_BYTES` (2 MiB).
pub const MAX_SELECTION_BUNDLE_BYTES: usize = 1_750_000;
const SELECTION_BUNDLE_OVERHEAD_BYTES: usize = 4_096;

/// O(1) serialized byte estimate for one voucher + L2 sidecars during coin selection (`A9`).
pub(crate) fn estimate_voucher_bundle_bytes(
    inst: &crate::wallet::instance::VoucherInstance,
) -> usize {
    const BASE_VOUCHER_WIRE_BYTES: usize = 900;
    const PER_TX_WIRE_BYTES: usize = 1_800;
    const PER_SIG_WIRE_BYTES: usize = 700;
    const PER_ANCHOR_SIDECAR_BYTES: usize = 4_500;
    BASE_VOUCHER_WIRE_BYTES
        .saturating_add(
            inst.voucher
                .transactions
                .len()
                .saturating_mul(PER_TX_WIRE_BYTES),
        )
        .saturating_add(
            inst.voucher
                .signatures
                .len()
                .saturating_mul(PER_SIG_WIRE_BYTES),
        )
        .saturating_add(if inst.voucher.layer2_anchor.is_some() {
            PER_ANCHOR_SIDECAR_BYTES
        } else {
            0
        })
}

/// Top ranked window inspected by `find_exact_subset` and round-up search.
const ROUND_UP_SUBSET_TOP_K: usize = 20;

/// Maximum candidate sums verified through full Stage 1+2 re-selection.
const MAX_ROUND_UP_CANDIDATE_CHECKS: usize = 32;

/// Per-standard transfer and firewall rules enforced during coin selection so transfer plans
/// match Layer-1 validation (`allow_partial_transfers`, `min_transfer_amount`, and
/// `issuance_minimum_validity_duration`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StandardSelectionRules {
    pub allow_partial_transfers: bool,
    pub min_transfer_amount: Option<Decimal>,
    pub issuance_minimum_validity_duration: Option<String>,
}

impl Default for StandardSelectionRules {
    fn default() -> Self {
        Self {
            allow_partial_transfers: true,
            min_transfer_amount: None,
            issuance_minimum_validity_duration: None,
        }
    }
}

impl StandardSelectionRules {
    /// Extracts coin-selection rules from a parsed `VoucherStandardDefinition`.
    pub fn from_standard(
        def: &crate::models::voucher_standard_definition::VoucherStandardDefinition,
    ) -> Result<Self, crate::error::VoucherCoreError> {
        let min_transfer_amount = match &def.immutable.features.min_transfer_amount {
            Some(s) => Some(
                crate::services::voucher_validation::parse_and_validate_standard_amount(
                    s,
                    def.immutable.features.amount_decimal_places as u32,
                )
                .map_err(|e| {
                    crate::error::StandardDefinitionError::InvalidMinTransferAmount(format!(
                        "Cannot parse min_transfer_amount '{}': {}",
                        s, e
                    ))
                })?,
            ),
            None => None,
        };
        let min_dur = def
            .immutable
            .issuance
            .issuance_minimum_validity_duration
            .trim();
        let issuance_minimum_validity_duration = if min_dur.is_empty() {
            None
        } else {
            Some(min_dur.to_string())
        };
        Ok(Self {
            allow_partial_transfers: def.immutable.features.allow_partial_transfers,
            min_transfer_amount,
            issuance_minimum_validity_duration,
        })
    }
}

// ---------------------------------------------------------------------------
// Public types
// ---------------------------------------------------------------------------

/// Reason for selecting a voucher (for forensic/UI explainability).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SelectionReason {
    /// Single voucher exactly matches the target amount.
    ExactMatch,
    /// Part of a subset that exactly matches the target (no split).
    SubsetExact,
    /// Selected via greedy ranking, may include a split on the last item.
    Greedy,
    /// Scored but not selected.
    NotSelected,
}

/// A voucher ranked by gravitational score.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RankedVoucher {
    /// Local instance id of the voucher.
    pub local_instance_id: String,
    /// Deterministic total score (higher = preferred).
    pub score: i64,
    /// Breakdown for debugging / audit.
    pub breakdown: ScoreBreakdown,
    /// Reason (filled after selection).
    pub reason: SelectionReason,
    /// Current spendable amount of this voucher.
    pub amount: Decimal,
    /// Standard UUID of the voucher.
    pub standard_uuid: String,
}

/// Detailed score components (`V8_Firewall_Redeem`).
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ScoreBreakdown {
    pub s_closure: i64,
    pub s_wot: i64,
    pub s_geo: i64,
    pub s_routing: i64,
    pub s_eigen: i64,
    pub s_age: i64,
    pub s_chain: i64,
    pub s_fit: i64,
}

/// A voluntary, split-free higher payment amount using whole vouchers within the same trust band.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RoundUpOption {
    /// Total split-free payment amount (`> target`).
    pub amount: Decimal,
    /// Extra amount above target (`amount - target`).
    pub delta: Decimal,
    /// Exact number of whole vouchers selected if the user switches to `amount`.
    pub voucher_count: usize,
}

/// Result of `prepare_transfer`: ordered list of sources to use.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransferPlan {
    /// Ranked + selected vouchers in order of use.
    pub selected: Vec<RankedVoucher>,
    /// Total amount covered by `selected` (may exceed target if split not needed, or equal if exact).
    pub total_selected: Decimal,
    /// Target amount requested.
    pub target: Decimal,
    /// Whether the last voucher needs a split (true if total_selected > target).
    pub needs_split: bool,
    /// Overall plan reason.
    pub plan_reason: SelectionReason,
    /// Voluntary split-free round-up options (`> target`, up to +25%), populated only when `needs_split` is true.
    pub round_up_options: Vec<RoundUpOption>,
}

impl TransferPlan {
    /// Converts this `TransferPlan` into concrete [`crate::wallet::SourceTransfer`] requests
    /// capped at `self.target`.
    pub fn to_source_transfers(&self) -> Vec<crate::wallet::SourceTransfer> {
        let mut remaining = self.target;
        let mut sources = Vec::with_capacity(self.selected.len());
        for rv in &self.selected {
            if remaining <= Decimal::ZERO {
                break;
            }
            let amt = rv.amount.min(remaining);
            sources.push(crate::wallet::SourceTransfer {
                local_instance_id: rv.local_instance_id.clone(),
                amount_to_send: amt.to_string(),
            });
            remaining =
                crate::services::voucher_validation::exact_sub_nonneg_decimal(remaining, amt)
                    .unwrap_or(Decimal::ZERO);
        }
        sources
    }
}

// ---------------------------------------------------------------------------
// Scoring
// ---------------------------------------------------------------------------

/// Compute deterministic score for a single voucher instance.
///
/// Parameters:
/// - `instance` – the voucher instance (must be Active)
/// - `standard_uuid` – the voucher's standard UUID (redundant but explicit)
/// - `amount` – spendable amount of the voucher
/// - `target` – the transfer target amount
/// - `recipient_id` – intended recipient (for boomerang)
/// - `owner_id` – wallet owner's user_id (for eigen check)
/// - `is_boomerang` – true if voucher's source sender == recipient_id
/// - `is_eigen` – true if voucher creator == owner_id
/// - `age_ratio` – relative age 0.0..1.0 (1.0 = oldest in wallet for this asset class)
/// - `chain_len` – number of transactions beyond init (hop depth)
#[allow(clippy::too_many_arguments)] // Keep the established scoring API stable.
pub fn score_voucher(
    amount: Decimal,
    target: Decimal,
    is_boomerang: bool,
    is_eigen: bool,
    age_ratio: f64,
    chain_len: usize,
    standard_uuid: &str,
    _recipient_id: &str,
) -> (i64, ScoreBreakdown) {
    let _ = standard_uuid;
    let mut bd = ScoreBreakdown::default();

    bd.s_closure = if is_boomerang { 8_000 } else { 0 };
    bd.s_routing = bd.s_closure;

    // Eigen -2500 (penalty for self-issued)
    bd.s_eigen = if is_eigen { -2500 } else { 0 };

    // Continuous age ratio fallback for standalone unit scoring
    let age_clamped = age_ratio.clamp(0.0, 1.0);
    bd.s_age = (age_clamped * 1000.0).round() as i64;

    // S_chain only for own (eigen) vouchers: chain_len bonus
    bd.s_chain = if is_eigen {
        (chain_len.min(50) as i64) * 10
    } else {
        0
    };

    // S_fit: Exact Match +300 / Split -100
    bd.s_fit = if amount == target {
        300
    } else if amount > target {
        -100
    } else {
        0
    };

    let total = bd.s_routing + bd.s_eigen + bd.s_age + bd.s_chain + bd.s_fit;
    (total, bd)
}

// ---------------------------------------------------------------------------
// Ranking
// ---------------------------------------------------------------------------

/// Rank all active vouchers for a given target and recipient.
///
/// Rank all active, non-expired, non-offender vouchers with full identity and test-realm context.
#[allow(clippy::too_many_arguments)]
pub fn rank_vouchers_with_context(
    wallet: &crate::wallet::Wallet,
    identity: &UserIdentity,
    target: Decimal,
    standard_uuid_filter: Option<&str>,
    is_test_filter: Option<bool>,
    recipient_id: &str,
    wot_bonuses: Option<&HashMap<String, i64>>,
) -> Vec<RankedVoucher> {
    rank_vouchers_with_rules(
        wallet,
        identity,
        target,
        standard_uuid_filter,
        is_test_filter,
        recipient_id,
        wot_bonuses,
        None,
        None,
    )
}

/// Rank all active, non-expired, non-offender vouchers enforcing optional per-standard rules and recipient geo.
#[allow(clippy::too_many_arguments)]
pub fn rank_vouchers_with_rules(
    wallet: &crate::wallet::Wallet,
    identity: &UserIdentity,
    target: Decimal,
    standard_uuid_filter: Option<&str>,
    is_test_filter: Option<bool>,
    recipient_id: &str,
    wot_bonuses: Option<&HashMap<String, i64>>,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
    recipient_geo: Option<&[String]>,
) -> Vec<RankedVoucher> {
    rank_vouchers_internal(
        wallet,
        identity,
        target,
        standard_uuid_filter,
        is_test_filter,
        recipient_id,
        wot_bonuses,
        standard_rules,
        recipient_geo,
        crate::services::utils::now_utc(),
    )
}

struct CandidateVoucher<'a> {
    lid: &'a String,
    inst: &'a crate::wallet::instance::VoucherInstance,
    amount: Decimal,
    valid_until: DateTime<Utc>,
    is_eigen: bool,
    in_firewall: bool,
}

#[allow(clippy::too_many_arguments)]
fn rank_vouchers_internal(
    wallet: &crate::wallet::Wallet,
    identity: &UserIdentity,
    target: Decimal,
    standard_uuid_filter: Option<&str>,
    is_test_filter: Option<bool>,
    recipient_id: &str,
    wot_bonuses: Option<&HashMap<String, i64>>,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
    recipient_geo: Option<&[String]>,
    now: DateTime<Utc>,
) -> Vec<RankedVoucher> {
    let mut candidates: Vec<CandidateVoucher<'_>> = Vec::new();

    for (lid, inst) in &wallet.voucher_store.vouchers {
        if let Some(filter) = standard_uuid_filter
            && inst.voucher.voucher_standard.uuid != filter
        {
            continue;
        }
        if let Some(is_test) = is_test_filter
            && inst.voucher.non_redeemable_test_voucher != is_test
        {
            continue;
        }
        if wot_bonuses
            .and_then(|b| b.get(lid))
            .is_some_and(|&bonus| bonus < 0)
        {
            continue;
        }

        let rule = standard_rules.and_then(|m| m.get(&inst.voucher.voucher_standard.uuid));
        let Some(eval) = wallet.evaluate_voucher_spendability(
            lid,
            inst,
            identity,
            Some(recipient_id),
            rule,
            now,
        ) else {
            continue;
        };
        let max_round_up = target
            .checked_mul(Decimal::from(10_000u32 + ROUND_UP_MAX_BPS))
            .map(|v| v / Decimal::from(10_000u32));
        if target > Decimal::ZERO
            && eval.amount > target
            && (rule.is_some_and(|r| !r.allow_partial_transfers)
                || !inst.voucher.can_append_split())
            && max_round_up.is_none_or(|upper| eval.amount > upper)
        {
            continue;
        }

        candidates.push(CandidateVoucher {
            lid,
            inst,
            amount: eval.amount,
            valid_until: eval.valid_until,
            is_eigen: eval.is_eigen,
            in_firewall: eval.in_firewall,
        });
    }

    let mut ranked: Vec<RankedVoucher> = Vec::with_capacity(candidates.len());

    for c in candidates {
        let inst = c.inst;
        let lid = c.lid;
        let amount = c.amount;
        let is_eigen = c.is_eigen;
        let in_firewall = c.in_firewall;

        let is_creator_return =
            !recipient_id.is_empty() && !is_eigen && inst.voucher.is_to_creator(recipient_id);
        let is_guarantor_return = !is_creator_return
            && !recipient_id.is_empty()
            && !is_eigen
            && inst.voucher.is_guarantor_user_id(recipient_id);
        let is_boomerang = if is_creator_return || is_guarantor_return || recipient_id.is_empty() {
            false
        } else {
            wallet
                .get_voucher_source_sender(lid, identity)
                .ok()
                .flatten()
                .as_deref()
                == Some(recipient_id)
        };

        // 1. Firewall-aware closure hierarchy (V8_Firewall_Redeem)
        let s_closure = if is_creator_return {
            if in_firewall { 14_500 } else { 11_000 }
        } else if is_guarantor_return {
            if in_firewall { 10_000 } else { 8_500 }
        } else if is_boomerang {
            8_000
        } else {
            0
        };

        // 2. Edge-free Geo proximity (ManualGeo 0..=3)
        let h_geo = match recipient_geo {
            Some(rec_geo) if !rec_geo.is_empty() => {
                if !inst.voucher.creator_profile.geo.is_empty() {
                    crate::services::geo::compute_geo_proximity(
                        rec_geo,
                        &inst.voucher.creator_profile.geo,
                        1.0,
                    )
                } else {
                    let guarantor_geos: Vec<String> = inst
                        .voucher
                        .signatures
                        .iter()
                        .filter(|s| s.role.eq_ignore_ascii_case("guarantor"))
                        .filter_map(|s| s.details.as_ref())
                        .flat_map(|d| d.geo.iter().cloned())
                        .collect();
                    crate::services::geo::compute_geo_proximity(rec_geo, &guarantor_geos, 0.85)
                }
            }
            _ => 0.0,
        };
        let s_geo = (900.0 * h_geo).round() as i64;

        // 3. WoT + Soft-Combine
        let s_wot = wot_bonuses
            .and_then(|b| b.get(lid))
            .copied()
            .unwrap_or(0)
            .clamp(0, MAX_WOT_BONUS);
        let r_wg = s_wot.max(s_geo) + (0.30 * (s_wot.min(s_geo) as f64)).round() as i64;
        let s_routing = s_closure.max(r_wg) + (0.10 * (s_closure.min(r_wg) as f64)).round() as i64;

        // 4. Affinity-driven hyperbolic aging + firewall boost
        let trust = (s_wot as f64 / MAX_WOT_BONUS as f64).clamp(0.0, 1.0);
        let affinity = if s_closure > 0 { 1.0 } else { trust.max(h_geo) };
        let r_days = ((c.valid_until - now).num_seconds().max(0) as f64) / 86_400.0;
        let s_age_base =
            ((250.0 + 1850.0 * affinity) / (1.0 + (r_days / 90.0).powf(1.5))).round() as i64;
        let s_age = s_age_base
            + if in_firewall && affinity > 0.25 {
                350
            } else {
                0
            };

        let s_eigen = if is_eigen { -2500 } else { 0 };
        let chain_len = inst.voucher.transactions.len().saturating_sub(1);
        let splits = inst.voucher.split_count();
        let split_exhaustion_bonus = if amount <= target && splits > 0 {
            if splits >= crate::models::voucher::MAX_SPLITS_PER_PATH {
                300
            } else {
                (splits as i64) * 40
            }
        } else {
            0
        };
        let s_chain = (if is_eigen {
            (chain_len.min(50) as i64) * 10
        } else {
            0
        }) + split_exhaustion_bonus;
        let s_fit = if amount == target {
            300
        } else if amount > target {
            -100
        } else {
            0
        };

        let breakdown = ScoreBreakdown {
            s_closure,
            s_wot,
            s_geo,
            s_routing,
            s_eigen,
            s_age,
            s_chain,
            s_fit,
        };
        let score = s_routing + s_eigen + s_age + s_chain + s_fit;

        ranked.push(RankedVoucher {
            local_instance_id: lid.clone(),
            score,
            breakdown,
            reason: SelectionReason::NotSelected,
            amount,
            standard_uuid: inst.voucher.voucher_standard.uuid.clone(),
        });
    }

    // Deterministic sort: descending score, then lexicographic local_instance_id
    ranked.sort_by(|a, b| {
        b.score
            .cmp(&a.score)
            .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
    });
    ranked
}

// ---------------------------------------------------------------------------
// 3-Stage Selection
// ---------------------------------------------------------------------------

/// Maximum allowed DP states in subset-sum search to prevent DoS / high memory usage.
pub const MAX_DP_STATES: usize = 2000;

/// Prepare a transfer plan with full identity, test-realm isolation, and WoT score bonuses.
#[allow(clippy::too_many_arguments)]
pub fn prepare_transfer_with_context(
    wallet: &crate::wallet::Wallet,
    identity: &UserIdentity,
    target: Decimal,
    standard_uuid_filter: Option<&str>,
    is_test_filter: Option<bool>,
    recipient_id: &str,
    wot_bonuses: Option<&HashMap<String, i64>>,
) -> Result<TransferPlan, crate::error::VoucherCoreError> {
    prepare_transfer_with_rules(
        wallet,
        identity,
        target,
        standard_uuid_filter,
        is_test_filter,
        recipient_id,
        wot_bonuses,
        None,
        None,
    )
}

/// Prepare a transfer plan enforcing optional per-standard rules (`allow_partial_transfers`,
/// `min_transfer_amount`, `issuance_minimum_validity_duration`) and optional recipient geo.
#[allow(clippy::too_many_arguments)]
pub fn prepare_transfer_with_rules(
    wallet: &crate::wallet::Wallet,
    identity: &UserIdentity,
    target: Decimal,
    standard_uuid_filter: Option<&str>,
    is_test_filter: Option<bool>,
    recipient_id: &str,
    wot_bonuses: Option<&HashMap<String, i64>>,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
    recipient_geo: Option<&[String]>,
) -> Result<TransferPlan, crate::error::VoucherCoreError> {
    if target <= Decimal::ZERO {
        return Err(crate::error::VoucherCoreError::Wallet(
            crate::error::WalletError::InvalidAmount {
                reason: "Target amount must be positive".to_string(),
            },
        ));
    }

    let ranked = rank_vouchers_with_rules(
        wallet,
        identity,
        target,
        standard_uuid_filter,
        is_test_filter,
        recipient_id,
        wot_bonuses,
        standard_rules,
        recipient_geo,
    );

    if ranked.is_empty() {
        return Err(crate::error::VoucherCoreError::Wallet(
            crate::error::WalletError::InvalidAmount {
                reason: "No active vouchers available for selection".to_string(),
            },
        ));
    }

    if is_test_filter.is_none() {
        let mut saw_live = false;
        let mut saw_test = false;
        for r in &ranked {
            if let Some(inst) = wallet.voucher_store.vouchers.get(&r.local_instance_id) {
                if inst.voucher.non_redeemable_test_voucher {
                    saw_test = true;
                } else {
                    saw_live = true;
                }
            }
        }
        if saw_live && saw_test {
            return Err(crate::error::VoucherCoreError::Validation(
                crate::error::ValidationError::MixedTestAndLiveVouchersInBundleForbidden,
            ));
        }
    }

    // #6: Reject mixing distinct voucher standards (e.g. Minuto + FreeTaler) in a single plan.
    // DESIGN INTENT (#13 deferred): `StandardSelectionRules` stays minimal without an extra
    // `amount_decimal_places` field; callers pass `standard_rules` when selecting per standard.
    let mut plan_standard_uuid: Option<&str> = None;
    for r in &ranked {
        if let Some(inst) = wallet.voucher_store.vouchers.get(&r.local_instance_id) {
            let uuid = inst.voucher.voucher_standard.uuid.as_str();
            if let Some(first) = plan_standard_uuid {
                if first != uuid {
                    return Err(crate::error::VoucherCoreError::Validation(
                        crate::error::ValidationError::MixedStandardsInBundleForbidden,
                    ));
                }
            } else {
                plan_standard_uuid = Some(uuid);
            }
        }
    }

    select_ranked_vouchers(wallet, ranked, target, standard_rules)
}

fn select_ranked_vouchers(
    wallet: &crate::wallet::Wallet,
    ranked: Vec<RankedVoucher>,
    target: Decimal,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Result<TransferPlan, crate::error::VoucherCoreError> {
    let sat_add = |a: Decimal, b: Decimal| {
        crate::services::voucher_validation::exact_add_nonneg_decimal(a, b).unwrap_or(Decimal::MAX)
    };

    // Quick insufficient funds check (exact saturating summation)
    let total_available: Decimal = ranked
        .iter()
        .fold(Decimal::ZERO, |acc, r| sat_add(acc, r.amount));
    if total_available < target {
        return Err(crate::error::VoucherCoreError::InsufficientFunds {
            available: total_available,
            needed: target,
        });
    }

    // Wave-8 #8 / B7 Tier-1: Prefer homogeneous L2 server pools OR pure offline pools first,
    // then single L2 server + offline (`Tier 2`), before general fallback, so bundles do not
    // unnecessary mix servers or downgrade Online-Green when avoidable.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
    enum PoolKey {
        SyncServer(humoco_proto::LockPubKey),
        HmnnCell([u8; 32]),
        AnchoredUnpinned([u8; 32]),
        Offline,
    }
    let mut grouped: std::collections::BTreeMap<PoolKey, Vec<RankedVoucher>> =
        std::collections::BTreeMap::new();
    for rv in &ranked {
        let key = match wallet
            .voucher_store
            .vouchers
            .get(&rv.local_instance_id)
            .and_then(|inst| inst.voucher.layer2_anchor)
        {
            None => PoolKey::Offline,
            Some(aid) => {
                let anchor_hex = hex::encode(aid);
                if let Some(manifest) = wallet.profile.l2_anchor_manifests.get(&anchor_hex) {
                    PoolKey::SyncServer(manifest.server.lock_pub)
                } else if let Some(params) = wallet.profile.l2_hmnn_anchor_params.get(&anchor_hex) {
                    PoolKey::HmnnCell(params.network_id)
                } else {
                    PoolKey::AnchoredUnpinned(aid)
                }
            }
        };
        grouped.entry(key).or_default().push(rv.clone());
    }

    if grouped.len() > 1 {
        let has_sync = grouped
            .keys()
            .any(|k| matches!(k, PoolKey::SyncServer(_) | PoolKey::AnchoredUnpinned(_)));
        let has_hmnn = grouped.keys().any(|k| matches!(k, PoolKey::HmnnCell(_)));

        let mut ordered_pools: Vec<(PoolKey, Vec<RankedVoucher>)> = grouped.into_iter().collect();
        ordered_pools.sort_by(|(ka, pa), (kb, pb)| {
            let eff_a = if matches!(ka, PoolKey::Offline) {
                pa[0].score
            } else {
                pa[0].score.saturating_add(TRUST_BAND_MARGIN)
            };
            let eff_b = if matches!(kb, PoolKey::Offline) {
                pb[0].score
            } else {
                pb[0].score.saturating_add(TRUST_BAND_MARGIN)
            };
            eff_b.cmp(&eff_a).then_with(|| ka.cmp(kb))
        });

        let mut capacity_reason: Option<String> = None;
        for (_, pool) in &ordered_pools {
            match select_plan_for_pool(wallet, pool, target, standard_rules) {
                Ok(plan) => return Ok(plan),
                Err(PoolFailure::BundleCapacityExceeded(reason)) => {
                    capacity_reason.get_or_insert(reason);
                }
                Err(PoolFailure::InsufficientOrUnmatchable) => {}
            }
        }
        if let Some(offline_pool) = ordered_pools
            .iter()
            .find(|(k, _)| matches!(k, PoolKey::Offline))
            .map(|(_, p)| p)
        {
            for (k, online_pool) in &ordered_pools {
                if matches!(k, PoolKey::Offline) {
                    continue;
                }
                let mut tier2: Vec<RankedVoucher> = online_pool
                    .iter()
                    .chain(offline_pool.iter())
                    .cloned()
                    .collect();
                tier2.sort_by(|a, b| {
                    b.score
                        .cmp(&a.score)
                        .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
                });
                match select_plan_for_pool(wallet, &tier2, target, standard_rules) {
                    Ok(plan) => return Ok(plan),
                    Err(PoolFailure::BundleCapacityExceeded(reason)) => {
                        capacity_reason.get_or_insert(reason);
                    }
                    Err(PoolFailure::InsufficientOrUnmatchable) => {}
                }
            }
        }
        // B7 Tier-3 strict separation: NEVER fall back to mixing SyncLock and HMNN in one plan!
        // Try same-backend multi-pool fallback first (`WALLET-F12`).
        if has_sync && has_hmnn {
            let sync_plus_offline: Vec<RankedVoucher> = ordered_pools
                .iter()
                .filter(|(k, _)| {
                    matches!(
                        k,
                        PoolKey::SyncServer(_) | PoolKey::AnchoredUnpinned(_) | PoolKey::Offline
                    )
                })
                .flat_map(|(_, p)| p.iter().cloned())
                .collect();
            let hmnn_plus_offline: Vec<RankedVoucher> = ordered_pools
                .iter()
                .filter(|(k, _)| matches!(k, PoolKey::HmnnCell(_) | PoolKey::Offline))
                .flat_map(|(_, p)| p.iter().cloned())
                .collect();
            let prefer_hmnn = ordered_pools
                .iter()
                .find(|(k, _)| !matches!(k, PoolKey::Offline))
                .is_some_and(|(k, _)| matches!(k, PoolKey::HmnnCell(_)));
            let combined_order = if prefer_hmnn {
                [hmnn_plus_offline, sync_plus_offline]
            } else {
                [sync_plus_offline, hmnn_plus_offline]
            };
            for mut combined in combined_order {
                combined.sort_by(|a, b| {
                    b.score
                        .cmp(&a.score)
                        .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
                });
                match select_plan_for_pool(wallet, &combined, target, standard_rules) {
                    Ok(plan) => return Ok(plan),
                    Err(PoolFailure::BundleCapacityExceeded(reason)) => {
                        capacity_reason.get_or_insert(reason);
                    }
                    Err(PoolFailure::InsufficientOrUnmatchable) => {}
                }
            }
            if capacity_reason.is_none()
                && total_available >= target
                && select_plan_for_pool(wallet, &ranked, target, standard_rules).is_ok()
            {
                return Err(crate::error::VoucherCoreError::Wallet(
                    crate::error::WalletError::MixedOnlineBackendsNotAllowed,
                ));
            }
        } else {
            match select_plan_for_pool(wallet, &ranked, target, standard_rules) {
                Ok(plan) => return Ok(plan),
                Err(PoolFailure::BundleCapacityExceeded(reason)) => {
                    return Err(crate::error::VoucherCoreError::BundleCapacityExceeded { reason });
                }
                Err(PoolFailure::InsufficientOrUnmatchable) => {}
            }
        }
        if let Some(reason) = capacity_reason {
            return Err(crate::error::VoucherCoreError::BundleCapacityExceeded { reason });
        }
        return Err(crate::error::VoucherCoreError::InsufficientFunds {
            available: total_available,
            needed: target,
        });
    }

    match select_plan_for_pool(wallet, &ranked, target, standard_rules) {
        Ok(plan) => Ok(plan),
        Err(PoolFailure::BundleCapacityExceeded(reason)) => {
            Err(crate::error::VoucherCoreError::BundleCapacityExceeded { reason })
        }
        Err(PoolFailure::InsufficientOrUnmatchable) => {
            Err(crate::error::VoucherCoreError::InsufficientFunds {
                available: total_available,
                needed: target,
            })
        }
    }
}

/// Backend classification of one voucher or bundle under `B7` (`Online-Postfach` vs `Notar-Netz` vs `Offline`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BundleL2BackendKind {
    Offline,
    SyncLock,
    Hmnn,
}

impl BundleL2BackendKind {
    /// Stable lowercase identifier for DTOs (`offline`, `sync_lock`, `hmnn`).
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Offline => "offline",
            Self::SyncLock => "sync_lock",
            Self::Hmnn => "hmnn",
        }
    }
}

/// Classifies one [`VoucherInstance`] into `Offline`, `SyncLock`, or `Hmnn` (`B7`).
pub fn classify_voucher_l2_backend(
    wallet: &crate::wallet::Wallet,
    inst: &crate::wallet::instance::VoucherInstance,
) -> BundleL2BackendKind {
    match inst.voucher.layer2_anchor {
        None => BundleL2BackendKind::Offline,
        Some(aid) => {
            let anchor_hex = hex::encode(aid);
            if wallet
                .profile
                .l2_hmnn_anchor_params
                .contains_key(&anchor_hex)
            {
                BundleL2BackendKind::Hmnn
            } else {
                BundleL2BackendKind::SyncLock
            }
        }
    }
}

/// Enforces `B7` Tier-3 strict separation on manually chosen source voucher IDs:
/// allowing `[SyncLock + Offline]` or `[Hmnn + Offline]` in one bundle, while hard-blocking `[SyncLock + Hmnn]`.
pub fn validate_manual_selection_b7(
    wallet: &crate::wallet::Wallet,
    local_ids: &[String],
) -> Result<BundleL2BackendKind, crate::error::VoucherCoreError> {
    let mut saw_sync = false;
    let mut saw_hmnn = false;
    for lid in local_ids {
        if let Some(inst) = wallet.voucher_store.vouchers.get(lid) {
            match classify_voucher_l2_backend(wallet, inst) {
                BundleL2BackendKind::SyncLock => saw_sync = true,
                BundleL2BackendKind::Hmnn => saw_hmnn = true,
                BundleL2BackendKind::Offline => {}
            }
        }
    }
    if saw_sync && saw_hmnn {
        return Err(crate::error::VoucherCoreError::Wallet(
            crate::error::WalletError::MixedOnlineBackendsNotAllowed,
        ));
    }
    if saw_hmnn {
        Ok(BundleL2BackendKind::Hmnn)
    } else if saw_sync {
        Ok(BundleL2BackendKind::SyncLock)
    } else {
        Ok(BundleL2BackendKind::Offline)
    }
}

/// Automatic `B7` transfer checkout plan: either 1 bundle (`Single`) or 2 separate online
/// partial payments (`SplitTwoPayments`) when a wallet only covers `target` across both pools.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum B7TransferPlan {
    Single(TransferPlan),
    SplitTwoPayments {
        sync_lock_plan: TransferPlan,
        hmnn_plan: TransferPlan,
    },
}

/// Plans a transfer under `B7` 3-tier rules, splitting into two separate non-mixing bundles
/// (`SyncLock` vs `Hmnn`) whenever needed to meet `target` without crossing `schema_version = 1` vs `2`.
pub fn plan_transfer_b7(
    wallet: &crate::wallet::Wallet,
    ranked: Vec<RankedVoucher>,
    target: Decimal,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Result<B7TransferPlan, crate::error::VoucherCoreError> {
    if let Ok(single) = select_ranked_vouchers(wallet, ranked.clone(), target, standard_rules) {
        return Ok(B7TransferPlan::Single(single));
    }

    let sat_add = |a: Decimal, b: Decimal| {
        crate::services::voucher_validation::exact_add_nonneg_decimal(a, b).unwrap_or(Decimal::MAX)
    };
    let mut sync_and_offline = Vec::new();
    let mut hmnn_and_offline = Vec::new();
    let mut sync_only = Vec::new();
    let mut hmnn_only = Vec::new();
    for rv in &ranked {
        let kind = wallet
            .voucher_store
            .vouchers
            .get(&rv.local_instance_id)
            .map_or(BundleL2BackendKind::Offline, |inst| {
                classify_voucher_l2_backend(wallet, inst)
            });
        match kind {
            BundleL2BackendKind::Hmnn => {
                hmnn_only.push(rv.clone());
                hmnn_and_offline.push(rv.clone());
            }
            BundleL2BackendKind::SyncLock => {
                sync_only.push(rv.clone());
                sync_and_offline.push(rv.clone());
            }
            BundleL2BackendKind::Offline => {
                sync_and_offline.push(rv.clone());
                hmnn_and_offline.push(rv.clone());
            }
        }
    }

    // Tier-2 non-mixing single-pool fallback before ever splitting into two payments (`B7`).
    let sync_tier2 =
        select_ranked_vouchers(wallet, sync_and_offline.clone(), target, standard_rules);
    let hmnn_tier2 =
        select_ranked_vouchers(wallet, hmnn_and_offline.clone(), target, standard_rules);
    match (sync_tier2, hmnn_tier2) {
        (Ok(s_plan), Ok(h_plan)) => {
            let first_is_hmnn = ranked.iter().find_map(|rv| {
                let is_h = h_plan
                    .selected
                    .iter()
                    .any(|s| s.local_instance_id == rv.local_instance_id);
                let is_s = s_plan
                    .selected
                    .iter()
                    .any(|s| s.local_instance_id == rv.local_instance_id);
                match (is_h, is_s) {
                    (true, false) => Some(true),
                    (false, true) => Some(false),
                    _ => None,
                }
            });
            return Ok(B7TransferPlan::Single(if first_is_hmnn == Some(true) {
                h_plan
            } else {
                s_plan
            }));
        }
        (Ok(plan), Err(_)) | (Err(_), Ok(plan)) => {
            return Ok(B7TransferPlan::Single(plan));
        }
        (Err(_), Err(_)) => {}
    }

    // Tier-3: only split across two payments if both online pools are strictly needed.
    let try_split = |pool_sync: Vec<RankedVoucher>, pool_hmnn: Vec<RankedVoucher>| {
        let s_total = pool_sync
            .iter()
            .fold(Decimal::ZERO, |acc, r| sat_add(acc, r.amount));
        let h_total = pool_hmnn
            .iter()
            .fold(Decimal::ZERO, |acc, r| sat_add(acc, r.amount));
        if s_total > Decimal::ZERO && h_total > Decimal::ZERO && sat_add(s_total, h_total) >= target
        {
            let first_target = s_total.min(target);
            let second_target = target.checked_sub(first_target).unwrap_or(Decimal::ZERO);
            if first_target > Decimal::ZERO
                && second_target > Decimal::ZERO
                && let (Ok(p1), Ok(p2)) = (
                    select_ranked_vouchers(wallet, pool_sync, first_target, standard_rules),
                    select_ranked_vouchers(wallet, pool_hmnn, second_target, standard_rules),
                )
            {
                return Some(B7TransferPlan::SplitTwoPayments {
                    sync_lock_plan: p1,
                    hmnn_plan: p2,
                });
            }
        }
        None
    };

    if let Some(split) =
        try_split(sync_and_offline, hmnn_only).or_else(|| try_split(sync_only, hmnn_and_offline))
    {
        return Ok(split);
    }

    select_ranked_vouchers(wallet, ranked, target, standard_rules).map(B7TransferPlan::Single)
}

enum PoolFailure {
    InsufficientOrUnmatchable,
    BundleCapacityExceeded(String),
}

fn select_plan_for_pool(
    wallet: &crate::wallet::Wallet,
    pool: &[RankedVoucher],
    target: Decimal,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Result<TransferPlan, PoolFailure> {
    let sat_add = |a: Decimal, b: Decimal| {
        crate::services::voucher_validation::exact_add_nonneg_decimal(a, b).unwrap_or(Decimal::MAX)
    };
    let pool_total = pool
        .iter()
        .fold(Decimal::ZERO, |acc, r| sat_add(acc, r.amount));
    if pool_total < target {
        return Err(PoolFailure::InsufficientOrUnmatchable);
    }

    let est_bytes = |lid: &str| {
        wallet
            .voucher_store
            .vouchers
            .get(lid)
            .map_or(1_024, estimate_voucher_bundle_bytes)
    };
    let max_per_bundle = crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE;
    let subset_fits_bundle = |subset: &[RankedVoucher]| -> bool {
        if subset.len() > max_per_bundle {
            return false;
        }
        let sum_bytes = subset
            .iter()
            .fold(SELECTION_BUNDLE_OVERHEAD_BYTES, |acc, r| {
                acc.saturating_add(est_bytes(&r.local_instance_id))
            });
        sum_bytes <= MAX_SELECTION_BUNDLE_BYTES
    };

    let mut capacity_blocked = false;
    let (exact_plan_opt, tried_full_subset) = select_exact_plan(pool, target);
    if let Some((selected, plan_reason)) = exact_plan_opt {
        if subset_fits_bundle(&selected) {
            return Ok(TransferPlan {
                total_selected: target,
                target,
                needs_split: false,
                plan_reason,
                selected,
                round_up_options: Vec::new(),
            });
        }
        capacity_blocked = true;
    }

    // Stage 3: Greedy-Split (Primary prioritized order)
    let can_split = |lid: &str| {
        wallet
            .voucher_store
            .vouchers
            .get(lid)
            .is_some_and(|inst| inst.voucher.can_append_split())
    };
    let path_split_count = |lid: &str| {
        wallet
            .voucher_store
            .vouchers
            .get(lid)
            .map_or(0, |inst| inst.voucher.split_count())
    };
    let mut selected_opt = run_greedy_split(
        pool,
        target,
        max_per_bundle,
        &can_split,
        &path_split_count,
        &est_bytes,
        &mut capacity_blocked,
        standard_rules,
    );

    // Fallback Cascade ONLY when primary Greedy-Split could not satisfy `target`
    if selected_opt.is_none() {
        // Fallback A: Full-pool single exact match outside TRUST_BAND_MARGIN
        if let Some(exact) = pool.iter().find(|r| r.amount == target) {
            let mut chosen = exact.clone();
            chosen.reason = SelectionReason::ExactMatch;
            let single = vec![chosen];
            if subset_fits_bundle(&single) {
                return Ok(TransferPlan {
                    total_selected: target,
                    target,
                    needs_split: false,
                    plan_reason: SelectionReason::ExactMatch,
                    selected: single,
                    round_up_options: Vec::new(),
                });
            }
            capacity_blocked = true;
        }

        // Fallback B1: Full-pool subset match if Stage 2 skipped it due to trusted_band_total >= target
        if !tried_full_subset && let Some(mut subset) = find_exact_subset(pool, target) {
            if subset_fits_bundle(&subset) {
                for r in &mut subset {
                    r.reason = SelectionReason::SubsetExact;
                }
                return Ok(TransferPlan {
                    total_selected: target,
                    target,
                    needs_split: false,
                    plan_reason: SelectionReason::SubsetExact,
                    selected: subset,
                    round_up_options: Vec::new(),
                });
            }
            capacity_blocked = true;
        }

        // Largest-first view (lazy: built only when primary path + Fallbacks A/B1 failed)
        let mut by_amount_desc = pool.to_vec();
        by_amount_desc.sort_by(|a, b| {
            b.amount
                .cmp(&a.amount)
                .then_with(|| b.score.cmp(&a.score))
                .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
        });

        // Fallback B2: Largest-first exact subset match when > 20 vouchers exist
        if pool.len() > 20
            && let Some(mut subset) = find_exact_subset(&by_amount_desc, target)
        {
            if subset_fits_bundle(&subset) {
                for r in &mut subset {
                    r.reason = SelectionReason::SubsetExact;
                }
                return Ok(TransferPlan {
                    total_selected: target,
                    target,
                    needs_split: false,
                    plan_reason: SelectionReason::SubsetExact,
                    selected: subset,
                    round_up_options: Vec::new(),
                });
            }
            capacity_blocked = true;
        }

        // Fallback C1: Non-splittable vouchers first (by ranked order) to avoid wasting splits early.
        let ranked_non_split_first =
            partition_non_splittable_first(pool, &can_split, standard_rules);
        selected_opt = run_greedy_split(
            &ranked_non_split_first,
            target,
            max_per_bundle,
            &can_split,
            &path_split_count,
            &est_bytes,
            &mut capacity_blocked,
            standard_rules,
        )
        // Fallback C2: Largest-first Greedy-Split (both raw and non-splittable-first)
        .or_else(|| {
            run_greedy_split(
                &by_amount_desc,
                target,
                max_per_bundle,
                &can_split,
                &path_split_count,
                &est_bytes,
                &mut capacity_blocked,
                standard_rules,
            )
        })
        .or_else(|| {
            let desc_non_split_first =
                partition_non_splittable_first(&by_amount_desc, &can_split, standard_rules);
            run_greedy_split(
                &desc_non_split_first,
                target,
                max_per_bundle,
                &can_split,
                &path_split_count,
                &est_bytes,
                &mut capacity_blocked,
                standard_rules,
            )
        })
        // Fallback C3: Smallest-first non-splittable-first Greedy-Split
        .or_else(|| {
            let mut by_amount_asc = by_amount_desc;
            by_amount_asc.reverse();
            let asc_non_split_first =
                partition_non_splittable_first(&by_amount_asc, &can_split, standard_rules);
            run_greedy_split(
                &asc_non_split_first,
                target,
                max_per_bundle,
                &can_split,
                &path_split_count,
                &est_bytes,
                &mut capacity_blocked,
                standard_rules,
            )
        });
    }

    let Some(selected) = selected_opt else {
        if capacity_blocked {
            return Err(PoolFailure::BundleCapacityExceeded(format!(
                "Total balance ({pool_total}) covers target ({target}), but selected vouchers exceed single-bundle limits ({max_per_bundle} vouchers / {MAX_SELECTION_BUNDLE_BYTES} B); please split into smaller transfers."
            )));
        }
        return Err(PoolFailure::InsufficientOrUnmatchable);
    };

    // total_selected is sum of selected voucher amounts (before split)
    let total_selected: Decimal = selected
        .iter()
        .fold(Decimal::ZERO, |acc, r| sat_add(acc, r.amount));
    let needs_split = total_selected > target;
    let round_up_options = if needs_split {
        find_round_up_options(pool, &selected, target, total_selected)
    } else {
        Vec::new()
    };

    Ok(TransferPlan {
        selected,
        total_selected,
        target,
        needs_split,
        plan_reason: SelectionReason::Greedy,
        round_up_options,
    })
}

/// Computes the deterministic `0..=300` midpoint split bonus:
/// `round(300 * 2 * min(remaining, sender_remainder) / voucher_amount)`.
fn compute_midpoint_split_bonus(
    remaining: Decimal,
    sender_remainder: Decimal,
    voucher_amount: Decimal,
) -> i64 {
    let smaller_part = remaining.min(sender_remainder);
    if voucher_amount <= Decimal::ZERO || smaller_part <= Decimal::ZERO {
        return 0;
    }
    let scale = Decimal::from(MIDPOINT_SPLIT_MAX_BONUS * 2);
    let scaled = match smaller_part.checked_mul(scale) {
        Some(num) => num / voucher_amount,
        None => (smaller_part / voucher_amount) * scale,
    };
    let rounded =
        scaled.round_dp_with_strategy(0, rust_decimal::RoundingStrategy::MidpointAwayFromZero);
    i64::try_from(rounded)
        .unwrap_or(0)
        .clamp(0, MIDPOINT_SPLIT_MAX_BONUS)
}

/// Validates whether `rv` can satisfy `remaining` via a split and returns `Some(sender_remainder)`.
fn valid_split_remainder(
    rv: &RankedVoucher,
    remaining: Decimal,
    can_split: &dyn Fn(&str) -> bool,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Option<Decimal> {
    if rv.amount <= remaining {
        return None;
    }
    let rule = standard_rules.and_then(|m| m.get(&rv.standard_uuid));
    if !can_split(&rv.local_instance_id) || !rule.is_none_or(|r| r.allow_partial_transfers) {
        return None;
    }
    let sender_remainder =
        crate::services::voucher_validation::exact_sub_nonneg_decimal(rv.amount, remaining)?;
    if let Some(min_amt) = rule.and_then(|r| r.min_transfer_amount)
        && (remaining < min_amt || sender_remainder < min_amt)
    {
        return None;
    }
    Some(sender_remainder)
}

/// Selects the best split candidate within `TRUST_BAND_MARGIN` of the top valid split candidate,
/// maximizing `base_score + midpoint_bonus - 80 * path_split_count` (preserving order on ties).
fn select_best_split_candidate<'a>(
    candidates: &'a [RankedVoucher],
    remaining: Decimal,
    can_split: &dyn Fn(&str) -> bool,
    path_split_count: &dyn Fn(&str) -> usize,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Option<&'a RankedVoucher> {
    let valid: Vec<(&RankedVoucher, Decimal)> = candidates
        .iter()
        .filter_map(|cand| {
            valid_split_remainder(cand, remaining, can_split, standard_rules).map(|rem| (cand, rem))
        })
        .collect();
    let best_base_score = valid.iter().map(|(c, _)| c.score).max()?;
    let mut best_choice: Option<(&RankedVoucher, i64)> = None;
    for (cand, sender_remainder) in valid {
        if best_base_score.saturating_sub(cand.score) > TRUST_BAND_MARGIN {
            continue;
        }
        let midpoint_bonus = compute_midpoint_split_bonus(remaining, sender_remainder, cand.amount);
        let splits = i64::try_from(path_split_count(&cand.local_instance_id)).unwrap_or(i64::MAX);
        let split_penalty = SPLIT_RESERVE_PENALTY_PER_SPLIT.saturating_mul(splits);
        let effective_score = cand
            .score
            .saturating_add(midpoint_bonus)
            .saturating_sub(split_penalty);
        if best_choice.is_none_or(|(_, best_eff)| effective_score > best_eff) {
            best_choice = Some((cand, effective_score));
        }
    }
    best_choice.map(|(cand, _)| cand)
}

/// Pure Greedy-Split pass over an ordered slice of candidate vouchers.
#[allow(clippy::too_many_arguments)]
fn run_greedy_split(
    ordered: &[RankedVoucher],
    target: Decimal,
    max_per_bundle: usize,
    can_split: &dyn Fn(&str) -> bool,
    path_split_count: &dyn Fn(&str) -> usize,
    est_bytes: &dyn Fn(&str) -> usize,
    capacity_blocked: &mut bool,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Option<Vec<RankedVoucher>> {
    let mut selected = Vec::new();
    let mut acc = Decimal::ZERO;
    let mut acc_bytes = SELECTION_BUNDLE_OVERHEAD_BYTES;
    for (idx, rv) in ordered.iter().enumerate() {
        if acc >= target || selected.len() >= max_per_bundle {
            if acc < target {
                *capacity_blocked = true;
            }
            break;
        }
        let cand_bytes = est_bytes(&rv.local_instance_id);
        if acc_bytes.saturating_add(cand_bytes) > MAX_SELECTION_BUNDLE_BYTES {
            *capacity_blocked = true;
            continue;
        }
        let Some(remaining) =
            crate::services::voucher_validation::exact_sub_nonneg_decimal(target, acc)
        else {
            break;
        };
        if rv.amount < remaining && selected.len() + 1 >= max_per_bundle {
            *capacity_blocked = true;
            continue;
        }
        if rv.amount > remaining {
            if valid_split_remainder(rv, remaining, can_split, standard_rules).is_none() {
                continue;
            }
            let chosen_ref = select_best_split_candidate(
                &ordered[idx..],
                remaining,
                can_split,
                path_split_count,
                standard_rules,
            )
            .unwrap_or(rv);
            let chosen_bytes = est_bytes(&chosen_ref.local_instance_id);
            if acc_bytes.saturating_add(chosen_bytes) > MAX_SELECTION_BUNDLE_BYTES {
                *capacity_blocked = true;
                continue;
            }
            let mut chosen = chosen_ref.clone();
            chosen.reason = SelectionReason::Greedy;
            acc = crate::services::voucher_validation::exact_add_nonneg_decimal(acc, chosen.amount)
                .unwrap_or(Decimal::MAX);
            selected.push(chosen);
            break;
        } else if rv.amount < remaining {
            let Some(after) =
                crate::services::voucher_validation::exact_sub_nonneg_decimal(remaining, rv.amount)
            else {
                continue;
            };
            let later_can_satisfy = ordered[idx + 1..].iter().any(|later| {
                let l_rule = standard_rules.and_then(|m| m.get(&later.standard_uuid));
                let l_min_ok = l_rule.and_then(|r| r.min_transfer_amount).is_none_or(|m| {
                    after >= m
                        && (later.amount <= after
                            || crate::services::voucher_validation::exact_sub_nonneg_decimal(
                                later.amount,
                                after,
                            )
                            .is_some_and(|rem| rem >= m))
                });
                let l_split_ok = later.amount <= after
                    || (can_split(&later.local_instance_id)
                        && l_rule.is_none_or(|r| r.allow_partial_transfers));
                l_min_ok && l_split_ok
            });
            if !later_can_satisfy {
                continue;
            }
        }
        let covers_remaining = rv.amount >= remaining;
        let mut chosen = rv.clone();
        chosen.reason = SelectionReason::Greedy;
        acc = crate::services::voucher_validation::exact_add_nonneg_decimal(acc, chosen.amount)
            .unwrap_or(Decimal::MAX);
        acc_bytes = acc_bytes.saturating_add(cand_bytes);
        selected.push(chosen);
        if covers_remaining {
            break;
        }
    }
    (acc >= target).then_some(selected)
}

fn partition_non_splittable_first(
    items: &[RankedVoucher],
    can_split: &dyn Fn(&str) -> bool,
    standard_rules: Option<&HashMap<String, StandardSelectionRules>>,
) -> Vec<RankedVoucher> {
    let is_splittable = |r: &RankedVoucher| {
        can_split(&r.local_instance_id)
            && standard_rules
                .and_then(|m| m.get(&r.standard_uuid))
                .is_none_or(|sr| sr.allow_partial_transfers)
    };
    let mut non_splittable: Vec<RankedVoucher> = items
        .iter()
        .filter(|r| !is_splittable(r))
        .cloned()
        .collect();
    non_splittable.extend(items.iter().filter(|r| is_splittable(r)).cloned());
    non_splittable
}

/// Runs Stage 1 (ExactMatch) and Stage 2 (SubsetExact) on a sorted `ranked` list for `target`.
///
/// The returned `bool` indicates whether full-`ranked` subset search already ran in Stage 2.
fn select_exact_plan(
    ranked: &[RankedVoucher],
    target: Decimal,
) -> (Option<(Vec<RankedVoucher>, SelectionReason)>, bool) {
    let Some(first) = ranked.first() else {
        return (None, false);
    };
    let best_score = first.score;

    // Stage 1: Exact-Match-First (single voucher within trust band of top candidate)
    if let Some(exact) = ranked
        .iter()
        .find(|r| r.amount == target && best_score - r.score <= TRUST_BAND_MARGIN)
    {
        let mut selected = vec![exact.clone()];
        selected[0].reason = SelectionReason::ExactMatch;
        return (Some((selected, SelectionReason::ExactMatch)), false);
    }

    // Stage 2: Subset-Sum (exact combination without split, respecting trust band)
    let trusted_band: Vec<RankedVoucher> = ranked
        .iter()
        .filter(|r| best_score - r.score <= TRUST_BAND_MARGIN)
        .cloned()
        .collect();
    let trusted_band_total: Decimal = trusted_band.iter().fold(Decimal::ZERO, |acc, r| {
        crate::services::voucher_validation::exact_add_nonneg_decimal(acc, r.amount)
            .unwrap_or(Decimal::MAX)
    });

    if let Some(mut subset) = find_exact_subset(&trusted_band, target) {
        for r in &mut subset {
            r.reason = SelectionReason::SubsetExact;
        }
        return (Some((subset, SelectionReason::SubsetExact)), false);
    }

    if trusted_band_total < target {
        if let Some(mut subset) = find_exact_subset(ranked, target) {
            for r in &mut subset {
                r.reason = SelectionReason::SubsetExact;
            }
            return (Some((subset, SelectionReason::SubsetExact)), true);
        }
        return (None, true);
    }

    (None, false)
}

fn score_without_fit(rv: &RankedVoucher) -> i64 {
    rv.score - rv.breakdown.s_fit
}

fn rescore_ranked_for_target(ranked: &[RankedVoucher], new_target: Decimal) -> Vec<RankedVoucher> {
    let mut rescored: Vec<RankedVoucher> = ranked
        .iter()
        .map(|rv| {
            let mut copy = rv.clone();
            let base_score = score_without_fit(&copy);
            let new_s_fit = match copy.amount.cmp(&new_target) {
                std::cmp::Ordering::Equal => 300,
                std::cmp::Ordering::Greater => -100,
                std::cmp::Ordering::Less => 0,
            };
            copy.breakdown.s_fit = new_s_fit;
            copy.score = base_score + new_s_fit;
            copy
        })
        .collect();
    rescored.sort_by(|a, b| {
        b.score
            .cmp(&a.score)
            .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
    });
    rescored
}

fn roundness_score(amount: Decimal) -> u8 {
    let normalized = amount.normalize();
    let scale = normalized.scale();
    if scale == 0 {
        let mantissa = normalized.mantissa();
        if mantissa % 10 == 0 {
            4
        } else if mantissa % 5 == 0 {
            3
        } else {
            2
        }
    } else if scale == 1 {
        1
    } else {
        0
    }
}

fn shortlist_candidate_sums(
    candidates: &std::collections::BTreeSet<Decimal>,
    total_selected: Decimal,
) -> Vec<Decimal> {
    let all: Vec<Decimal> = candidates.iter().copied().collect();
    if all.len() <= MAX_ROUND_UP_CANDIDATE_CHECKS {
        return all;
    }

    let mut picked: std::collections::BTreeSet<Decimal> = std::collections::BTreeSet::new();
    for &c in all.iter().take(8) {
        picked.insert(c);
    }
    if let Some(&last) = all.last() {
        picked.insert(last);
    }
    if candidates.contains(&total_selected) {
        picked.insert(total_selected);
    }

    let remaining: Vec<Decimal> = all
        .iter()
        .copied()
        .filter(|c| !picked.contains(c))
        .collect();
    let slots = MAX_ROUND_UP_CANDIDATE_CHECKS.saturating_sub(picked.len());
    if slots > 0 && !remaining.is_empty() {
        let step = (remaining.len() as f64) / (slots as f64);
        for i in 0..slots {
            let idx = ((i as f64) * step).floor() as usize;
            if let Some(&val) = remaining.get(idx.min(remaining.len() - 1)) {
                picked.insert(val);
            }
        }
    }
    picked.into_iter().collect()
}

fn pick_spaced_round_up_options(
    mut verified: Vec<RoundUpOption>,
    target: Decimal,
    upper_bound: Decimal,
) -> Vec<RoundUpOption> {
    if verified.is_empty() {
        return Vec::new();
    }
    verified.sort_by(|a, b| a.amount.cmp(&b.amount));
    verified.dedup_by(|a, b| a.amount == b.amount);

    let first = verified[0].clone();
    let min_gap = target
        .checked_mul(Decimal::from(ROUND_UP_MIN_STEP_BPS))
        .map(|v| v / Decimal::from(10_000u32))
        .unwrap_or(Decimal::ZERO);

    let rest: Vec<RoundUpOption> = verified[1..]
        .iter()
        .filter(|o| o.amount - first.amount >= min_gap)
        .cloned()
        .collect();

    if rest.is_empty() {
        return vec![first];
    }

    let mut chosen = vec![first];
    if rest.len() == 1 {
        chosen.push(rest[0].clone());
        return chosen;
    }

    if rest.len() == 2 {
        if rest[1].amount - rest[0].amount >= min_gap {
            chosen.extend(rest);
        } else {
            let better = rest
                .into_iter()
                .min_by_key(|o| {
                    (
                        o.voucher_count,
                        std::cmp::Reverse(roundness_score(o.amount)),
                        o.amount,
                    )
                })
                .expect("rest has two items");
            chosen.push(better);
        }
        return chosen;
    }

    let mid_target = target + (upper_bound - target) / Decimal::from(2u32);
    let max_rest_amount = rest.last().expect("rest non-empty").amount;
    let mid_pool: Vec<&RoundUpOption> = {
        let with_upper_room: Vec<&RoundUpOption> = rest
            .iter()
            .filter(|o| max_rest_amount - o.amount >= min_gap)
            .collect();
        if with_upper_room.is_empty() {
            rest.iter().collect()
        } else {
            with_upper_room
        }
    };
    let mid = (*mid_pool
        .iter()
        .min_by_key(|o| {
            (
                (o.amount - mid_target).abs(),
                o.voucher_count,
                std::cmp::Reverse(roundness_score(o.amount)),
                o.amount,
            )
        })
        .expect("mid_pool non-empty"))
    .clone();

    let upper_opt = rest
        .iter()
        .filter(|o| o.amount > mid.amount && o.amount - mid.amount >= min_gap)
        .min_by_key(|o| {
            (
                o.voucher_count,
                std::cmp::Reverse(roundness_score(o.amount)),
                std::cmp::Reverse(o.amount),
            )
        })
        .cloned();

    chosen.push(mid);
    if let Some(upper) = upper_opt {
        chosen.push(upper);
    }
    chosen.sort_by(|a, b| a.amount.cmp(&b.amount));
    chosen
}

/// Finds up to `MAX_ROUND_UP_OPTIONS` voluntary, split-free round-up amounts in `(target, target * 1.25]`
/// within the same routing/trust band, preserving any higher-priority prefix vouchers.
fn find_round_up_options(
    ranked: &[RankedVoucher],
    base_selected: &[RankedVoucher],
    target: Decimal,
    total_selected: Decimal,
) -> Vec<RoundUpOption> {
    let Some(extra) = target
        .checked_mul(Decimal::from(ROUND_UP_MAX_BPS))
        .map(|v| v / Decimal::from(10_000u32))
    else {
        return Vec::new();
    };
    let Some(upper_bound) =
        crate::services::voucher_validation::exact_add_nonneg_decimal(target, extra)
    else {
        return Vec::new();
    };
    if upper_bound <= target {
        return Vec::new();
    }

    let Some(split_rv) = base_selected.last() else {
        return Vec::new();
    };
    let split_no_fit = score_without_fit(split_rv);
    let safe_band = TRUST_BAND_MARGIN - ROUND_UP_FIT_MARGIN;
    let max_per_bundle = crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE;

    let prefix: Vec<&RankedVoucher> = base_selected[..base_selected.len().saturating_sub(1)]
        .iter()
        .filter(|v| score_without_fit(v) > split_no_fit + safe_band)
        .collect();
    let prefix_ids: std::collections::HashSet<&str> = prefix
        .iter()
        .map(|v| v.local_instance_id.as_str())
        .collect();
    let prefix_sum: Decimal = prefix.iter().fold(Decimal::ZERO, |acc, v| {
        crate::services::voucher_validation::exact_add_nonneg_decimal(acc, v.amount)
            .unwrap_or(Decimal::MAX)
    });
    let Some(rem_upper) =
        crate::services::voucher_validation::exact_sub_nonneg_decimal(upper_bound, prefix_sum)
    else {
        return Vec::new();
    };

    let top_ranked = &ranked[..ranked.len().min(ROUND_UP_SUBSET_TOP_K)];
    let free_top_no_fit = top_ranked
        .iter()
        .filter(|r| !prefix_ids.contains(r.local_instance_id.as_str()))
        .map(score_without_fit)
        .max();

    let mut candidate_sums: std::collections::BTreeSet<Decimal> = std::collections::BTreeSet::new();
    if total_selected > target && total_selected <= upper_bound {
        candidate_sums.insert(total_selected);
    }

    if let Some(top_no_fit) = free_top_no_fit
        && rem_upper > Decimal::ZERO
    {
        let free_pool: Vec<&RankedVoucher> = top_ranked
            .iter()
            .filter(|r| {
                !prefix_ids.contains(r.local_instance_id.as_str())
                    && top_no_fit - score_without_fit(r) <= safe_band
            })
            .collect();

        let mut dp: std::collections::BTreeMap<Decimal, usize> = std::collections::BTreeMap::new();
        dp.insert(Decimal::ZERO, 0);
        let mut overflowed = false;

        for rv in free_pool {
            if dp.len() > MAX_DP_STATES {
                overflowed = true;
                break;
            }
            let mut next_entries: Vec<(Decimal, usize)> = Vec::new();
            for (&sum, &count) in &dp {
                if count >= ROUND_UP_MAX_FREE_VOUCHERS || prefix.len() + count >= max_per_bundle {
                    continue;
                }
                let Some(new_sum) =
                    crate::services::voucher_validation::exact_add_nonneg_decimal(sum, rv.amount)
                else {
                    continue;
                };
                if new_sum > rem_upper {
                    continue;
                }
                let next_count = count + 1;
                if dp.get(&new_sum).is_none_or(|&prev| next_count < prev) {
                    next_entries.push((new_sum, next_count));
                }
            }
            for (new_sum, next_count) in next_entries {
                dp.entry(new_sum)
                    .and_modify(|prev| {
                        if next_count < *prev {
                            *prev = next_count;
                        }
                    })
                    .or_insert(next_count);
            }
            if dp.len() > MAX_DP_STATES {
                overflowed = true;
                break;
            }
        }

        if !overflowed {
            for &s in dp.keys() {
                if let Some(total) =
                    crate::services::voucher_validation::exact_add_nonneg_decimal(prefix_sum, s)
                    && total > target
                    && total <= upper_bound
                {
                    candidate_sums.insert(total);
                }
            }
        }
    }

    let shortlisted = shortlist_candidate_sums(&candidate_sums, total_selected);
    let mut verified: Vec<RoundUpOption> = Vec::new();

    for cand in shortlisted {
        let rescored = rescore_ranked_for_target(ranked, cand);
        let (Some((verified_sel, _)), _) = select_exact_plan(&rescored, cand) else {
            continue;
        };
        let verified_sum = verified_sel.iter().fold(Decimal::ZERO, |acc, r| {
            crate::services::voucher_validation::exact_add_nonneg_decimal(acc, r.amount)
                .unwrap_or(Decimal::MAX)
        });
        if verified_sum != cand {
            continue;
        }
        let retains_prefix = prefix_ids.iter().all(|pid| {
            verified_sel
                .iter()
                .any(|v| v.local_instance_id.as_str() == *pid)
        });
        if !retains_prefix {
            continue;
        }
        let all_in_trust_band = verified_sel.iter().all(|v| {
            if prefix_ids.contains(v.local_instance_id.as_str()) {
                true
            } else {
                free_top_no_fit.is_some_and(|top| top - score_without_fit(v) <= TRUST_BAND_MARGIN)
            }
        });
        if !all_in_trust_band {
            continue;
        }
        let Some(delta) =
            crate::services::voucher_validation::exact_sub_nonneg_decimal(cand, target)
        else {
            continue;
        };
        verified.push(RoundUpOption {
            amount: cand,
            delta,
            voucher_count: verified_sel.len(),
        });
    }

    pick_spaced_round_up_options(verified, target, upper_bound)
}

/// Bounded exact subset search.
///
/// Uses DP with BTreeMap from sum -> best subset maximizing amount-weighted quality
/// (`Σ scaled_amount_i * score_i`, `#13e`) and breaking ties by fewer vouchers.
fn find_exact_subset(ranked: &[RankedVoucher], target: Decimal) -> Option<Vec<RankedVoucher>> {
    let n = ranked.len();
    if n == 0 {
        return None;
    }
    let candidates: Vec<RankedVoucher> = if n > 20 {
        ranked.iter().take(20).cloned().collect()
    } else {
        ranked.to_vec()
    };

    // Align all candidate amounts onto a common scale so weighted scores `amount_i * score_i`
    // are strictly additive across exact subsets (`Σ amount_i == target`), handle negative scores
    // cleanly, and never overflow silently (falling back to None -> Greedy on extreme inputs).
    let common_scale = candidates
        .iter()
        .map(|c| c.amount.normalize().scale())
        .max()
        .unwrap_or(0);
    let mut weights: Vec<i128> = Vec::with_capacity(candidates.len());
    for rv in &candidates {
        let norm = rv.amount.normalize();
        let shift = common_scale - norm.scale();
        let scale_factor = 10i128.checked_pow(shift)?;
        let scaled_mantissa = norm.mantissa().checked_mul(scale_factor)?;
        weights.push(scaled_mantissa.checked_mul(i128::from(rv.score))?);
    }

    // DP: map sum -> (weighted_score_sum, subset_indices)
    let mut dp: std::collections::BTreeMap<Decimal, (i128, Vec<usize>)> =
        std::collections::BTreeMap::new();
    dp.insert(Decimal::ZERO, (0, Vec::new()));

    for (idx, rv) in candidates.iter().enumerate() {
        if dp.len() > MAX_DP_STATES {
            return None;
        }
        let rv_weight = weights[idx];

        let mut new_entries: std::collections::BTreeMap<Decimal, (i128, Vec<usize>)> =
            std::collections::BTreeMap::new();
        for (sum, (score_sum, subset)) in &dp {
            if subset.len() >= crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE {
                continue;
            }
            let Some(new_sum) =
                crate::services::voucher_validation::exact_add_nonneg_decimal(*sum, rv.amount)
            else {
                continue;
            };
            if new_sum > target {
                continue;
            }
            let Some(new_score) = score_sum.checked_add(rv_weight) else {
                continue;
            };
            let mut new_subset = subset.clone();
            new_subset.push(idx);
            let better_than_dp = match dp.get(&new_sum) {
                Some((es, esub)) => {
                    new_score > *es || (new_score == *es && new_subset.len() < esub.len())
                }
                None => true,
            };
            let better_than_new = match new_entries.get(&new_sum) {
                Some((es, esub)) => {
                    new_score > *es || (new_score == *es && new_subset.len() < esub.len())
                }
                None => true,
            };
            if better_than_dp && better_than_new {
                new_entries.insert(new_sum, (new_score, new_subset));
            }
        }
        dp.extend(new_entries);

        if dp.len() > MAX_DP_STATES {
            return None;
        }
    }

    if let Some((_, indices)) = dp.get(&target) {
        if indices.is_empty() {
            return None;
        }
        let subset = indices.iter().map(|i| candidates[*i].clone()).collect();
        return Some(subset);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use std::str::FromStr;

    #[test]
    fn test_score_boomerang_dominates() {
        let (score_b, _) = score_voucher(
            dec!(10),
            dec!(10),
            true,
            false,
            0.5,
            0,
            "uuid",
            "did:key:zBob",
        );
        let (score_no, _) = score_voucher(
            dec!(10),
            dec!(10),
            false,
            false,
            0.5,
            0,
            "uuid",
            "did:key:zBob",
        );
        assert!(score_b > score_no);
        assert!(score_b - score_no >= 8000);
    }

    #[test]
    fn test_score_eigen_penalty() {
        let (score_eigen, _) = score_voucher(
            dec!(10),
            dec!(10),
            false,
            true,
            0.5,
            0,
            "uuid",
            "did:key:zBob",
        );
        let (score_normal, _) = score_voucher(
            dec!(10),
            dec!(10),
            false,
            false,
            0.5,
            0,
            "uuid",
            "did:key:zBob",
        );
        assert!(score_normal > score_eigen);
        assert_eq!(score_normal - score_eigen, 2500);
    }

    #[test]
    fn test_score_fit_exact_vs_split() {
        let (s_exact, _) = score_voucher(dec!(10), dec!(10), false, false, 0.0, 0, "uuid", "r");
        let (s_split, _) = score_voucher(dec!(20), dec!(10), false, false, 0.0, 0, "uuid", "r");
        assert!(s_exact > s_split);
        assert_eq!(s_exact - s_split, 400); // +300 vs -100
    }

    #[test]
    fn test_find_exact_subset_early_exit() {
        let ranked = vec![
            RankedVoucher {
                local_instance_id: "v1".to_string(),
                score: 100,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: dec!(5),
                standard_uuid: "std".to_string(),
            },
            RankedVoucher {
                local_instance_id: "v2".to_string(),
                score: 90,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: dec!(5),
                standard_uuid: "std".to_string(),
            },
            RankedVoucher {
                local_instance_id: "v3".to_string(),
                score: 50,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: dec!(10),
                standard_uuid: "std".to_string(),
            },
        ];
        let Some(s) = find_exact_subset(&ranked, dec!(10)) else {
            panic!("exact subset summing to 10 must be found");
        };
        assert_eq!(s.len(), 2, "greedy early-exit should pick v1+v2 before v3");
        assert_eq!(s[0].local_instance_id, "v1");
        assert_eq!(s[1].local_instance_id, "v2");
        let total: Decimal = s
            .iter()
            .fold(Decimal::ZERO, |acc, v| acc.saturating_add(v.amount));
        assert_eq!(total, dec!(10));
    }

    #[test]
    fn test_find_exact_subset_dp_cap_fallback() {
        // If DP states explode beyond MAX_DP_STATES, find_exact_subset returns None safely
        let mut ranked = Vec::new();
        for i in 1..=20 {
            // Power of 2 amounts to generate up to 2^20 distinct sums if unconstrained
            ranked.push(RankedVoucher {
                local_instance_id: format!("v{}", i),
                score: 100 - i,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: Decimal::from(1i64 << (i - 1)),
                standard_uuid: "std".to_string(),
            });
        }
        // Very large target that encompasses all combinations
        let result = find_exact_subset(&ranked, Decimal::from(10_000_000));
        // With 20 items and unique sums, states would exceed 2000, so it must return None cleanly
        assert!(result.is_none());
    }

    fn bind_tx_to_owner(tx: &mut crate::Transaction, owner: &UserIdentity, sender_did: &str) {
        if tx.t_time.is_empty() {
            tx.t_time = "2024-01-01T00:00:00Z".to_string();
        }
        let seed_arr = [0x42u8; 32];
        let recv_key =
            crate::services::crypto::derive_owned_ephemeral_key(&owner.signing_key, &seed_arr)
                .unwrap();
        let payload = crate::models::voucher::RecipientPayload {
            next_key_seed: bs58::encode(seed_arr).into_string(),
            sender_permanent_did: sender_did.to_string(),
            timestamp: 1_704_067_200,
            input_key_seed: None,
        };
        tx.privacy_guard = Some(
            crate::services::crypto::encrypt_recipient_payload(
                &serde_json::to_vec(&payload).unwrap(),
                &owner.signing_key.verifying_key(),
            )
            .unwrap(),
        );
        tx.receiver_ephemeral_pub_hash = Some(crate::services::crypto::get_hash(
            recv_key.verifying_key().to_bytes(),
        ));
        tx.receiver_commitment_hash = Some(crate::services::crypto::get_hash(
            recv_key.commitment_bytes().unwrap(),
        ));
    }

    #[test]
    fn test_rank_vouchers_with_wot_bonus_clamping_and_ordering() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        let v1 = make_test_voucher("v1", "std-1", "10.00", None);
        let v2 = make_test_voucher("v2", "std-1", "10.00", None);

        wallet.add_voucher_instance(
            "inst-a".to_string(),
            v1,
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "inst-b".to_string(),
            v2,
            crate::wallet::instance::VoucherStatus::Active,
        );

        // Without WoT bonus: lexicographic tie-break: inst-a before inst-b
        let unranked = rank_vouchers_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-1"),
            None,
            &bob_id,
            None,
        );
        assert_eq!(unranked[0].local_instance_id, "inst-a");
        assert_eq!(unranked[0].breakdown.s_wot, 0);

        // With WoT bonus: inst-b gets 500 bonus, should now rank first
        let mut bonuses = HashMap::new();
        bonuses.insert("inst-b".to_string(), 500);
        let ranked = rank_vouchers_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-1"),
            None,
            &bob_id,
            Some(&bonuses),
        );
        assert_eq!(ranked[0].local_instance_id, "inst-b");
        assert_eq!(ranked[0].breakdown.s_wot, 500);
        assert_eq!(ranked[1].local_instance_id, "inst-a");
        assert_eq!(ranked[1].breakdown.s_wot, 0);
        assert_eq!(ranked[0].score - ranked[1].score, 500);

        // Clamping & veto test: bonus > MAX_WOT_BONUS is clamped to 6000, negative bonus excludes voucher
        let mut clamped_bonuses = HashMap::new();
        clamped_bonuses.insert("inst-a".to_string(), 9000); // should clamp to MAX_WOT_BONUS (6000)
        clamped_bonuses.insert("inst-b".to_string(), -1); // should exclude inst-b (KnownOffender veto)
        let ranked_clamped = rank_vouchers_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-1"),
            None,
            &bob_id,
            Some(&clamped_bonuses),
        );
        assert_eq!(ranked_clamped.len(), 1);
        assert_eq!(ranked_clamped[0].local_instance_id, "inst-a");
        assert_eq!(ranked_clamped[0].breakdown.s_wot, MAX_WOT_BONUS);
    }

    #[test]
    fn test_prepare_transfer_with_wot() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        let v1 = make_test_voucher("v1", "std-1", "10.00", None);
        let v2 = make_test_voucher("v2", "std-1", "10.00", None);

        wallet.add_voucher_instance(
            "inst-a".to_string(),
            v1,
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "inst-b".to_string(),
            v2,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let mut bonuses = HashMap::new();
        bonuses.insert("inst-b".to_string(), 750);

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-1"),
            None,
            &bob_id,
            Some(&bonuses),
        )
        .unwrap();
        assert_eq!(plan.selected[0].local_instance_id, "inst-b");
        assert_eq!(plan.selected[0].breakdown.s_wot, 750);
    }

    #[test]
    fn test_received_split_uses_tx_amount_not_sender_remaining() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // Alice is the recipient of a split (tx.amount = 10, sender kept 90).
        let mut v = crate::Voucher::default();
        v.voucher_id = "v-split".to_string();
        v.voucher_standard.uuid = "std-split".to_string();
        v.nominal_value.amount = "100.00".to_string();
        v.creation_date = "2024-01-01T00:00:00Z".to_string();
        v.valid_until = "2099-01-01T00:00:00Z".to_string();
        let mut tx = crate::Transaction::default();
        tx.t_type = "split".to_string();
        tx.t_time = "2024-01-01T00:00:00Z".to_string();
        tx.sender_id = Some(bob_id.clone());
        tx.amount = "10.00".to_string();
        tx.sender_remaining_amount = Some("90.00".to_string());
        bind_tx_to_owner(&mut tx, alice, &bob_id);
        v.transactions.push(tx);

        wallet.add_voucher_instance(
            "inst-split".to_string(),
            v,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let ranked = rank_vouchers_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-split"),
            None,
            &bob_id,
            None,
        );
        assert_eq!(ranked.len(), 1);
        assert_eq!(ranked[0].amount, dec!(10));
    }

    #[test]
    fn test_is_test_filter_isolates_real_and_test_vouchers() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        let mut v_real = make_test_voucher("v-real", "std-shared", "50.00", None);
        v_real.non_redeemable_test_voucher = false;

        let mut v_test = make_test_voucher("v-test", "std-shared", "100.00", None);
        v_test.non_redeemable_test_voucher = true;

        wallet.add_voucher_instance(
            "inst-real".to_string(),
            v_real,
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "inst-test".to_string(),
            v_test,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let err = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(120),
            Some("std-shared"),
            Some(false),
            &bob_id,
            None,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            crate::error::VoucherCoreError::InsufficientFunds { .. }
        ));

        let plan_test = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(80),
            Some("std-shared"),
            Some(true),
            &bob_id,
            None,
        )
        .unwrap();
        assert_eq!(plan_test.selected.len(), 1);
        assert_eq!(plan_test.selected[0].local_instance_id, "inst-test");
    }

    #[test]
    fn test_high_wot_split_beats_untrusted_exact_match() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        let v_trusted = make_test_voucher("v-trusted", "std-wot", "100.00", None);
        let v_untrusted_exact = make_test_voucher("v-untrusted", "std-wot", "60.00", None);

        wallet.add_voucher_instance(
            "inst-trusted".to_string(),
            v_trusted,
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "inst-untrusted".to_string(),
            v_untrusted_exact,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let mut bonuses = HashMap::new();
        bonuses.insert("inst-trusted".to_string(), 4_000);
        bonuses.insert("inst-untrusted".to_string(), 0);

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(60),
            Some("std-wot"),
            None,
            &bob_id,
            Some(&bonuses),
        )
        .unwrap();
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[0].local_instance_id, "inst-trusted");
        assert!(plan.needs_split);
    }

    #[test]
    fn test_stealth_creator_return_gets_boomerang_priority() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        let v_stealth_bob = make_test_voucher("v-bob", "std-stealth", "20.00", Some(&bob_id));

        wallet.add_voucher_instance(
            "inst-bob".to_string(),
            v_stealth_bob,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let ranked = rank_vouchers_with_context(
            &wallet,
            alice,
            dec!(20),
            Some("std-stealth"),
            None,
            &bob_id,
            None,
        );
        assert_eq!(ranked.len(), 1);
        assert_eq!(ranked[0].breakdown.s_closure, 11_000);
    }

    #[test]
    fn s04_q4_empty_valid_until_and_ambiguous_identityless_stealth_split_fail_closed() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // 1. Empty `valid_until` must be excluded fail-closed (even with valid ownership).
        let mut v_empty_vu = make_test_voucher("v-empty-vu", "std-q4", "25.00", None);
        v_empty_vu.valid_until.clear();
        wallet.add_voucher_instance(
            "inst-empty-vu".to_string(),
            v_empty_vu,
            crate::wallet::instance::VoucherStatus::Active,
        );

        // 2. Unkeyed anonymous split (`sender_id == None`, no matching recipient/change key)
        //    must fail closed to Decimal::ZERO / excluded.
        let mut v_ambig_split = crate::Voucher::default();
        v_ambig_split.voucher_id = "v-ambig-split".to_string();
        v_ambig_split.voucher_standard.uuid = "std-q4".to_string();
        v_ambig_split.nominal_value.amount = "100.00".to_string();
        v_ambig_split.creation_date = "2024-01-01T00:00:00Z".to_string();
        v_ambig_split.valid_until = "2099-01-01T00:00:00Z".to_string();
        v_ambig_split.transactions.push(crate::Transaction {
            t_type: "split".to_string(),
            t_time: "2024-01-01T00:00:00Z".to_string(),
            sender_id: None,
            amount: "10.00".to_string(),
            sender_remaining_amount: Some("90.00".to_string()),
            ..Default::default()
        });
        wallet.add_voucher_instance(
            "inst-ambig-split".to_string(),
            v_ambig_split,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let ranked = rank_vouchers_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-q4"),
            None,
            &bob_id,
            None,
        );
        assert!(
            ranked.is_empty(),
            "Both empty valid_until and unkeyed ambiguous split must be excluded, got {:?}",
            ranked
        );
    }

    fn make_test_voucher(
        id: &str,
        std_uuid: &str,
        amount: &str,
        creator_id: Option<&str>,
    ) -> crate::Voucher {
        use crate::test_utils::ACTORS;
        let alice = &ACTORS.alice.identity;
        let default_sender = &ACTORS.charlie.identity.user_id;
        let mut v = crate::Voucher::default();
        v.voucher_id = id.to_string();
        v.voucher_standard.uuid = std_uuid.to_string();
        v.nominal_value.amount = amount.to_string();
        v.creator_profile.id = creator_id.map(str::to_string);
        v.creation_date = "2024-01-01T00:00:00Z".to_string();
        v.valid_until = "2099-01-01T00:00:00Z".to_string();
        let mut tx = crate::Transaction::default();
        tx.t_type = "transfer".to_string();
        tx.t_time = "2024-01-01T00:00:00Z".to_string();
        tx.sender_id = creator_id.map(str::to_string);
        tx.amount = amount.to_string();
        bind_tx_to_owner(&mut tx, alice, creator_id.unwrap_or(default_sender));
        v.transactions.push(tx);
        v
    }

    #[test]
    fn test_round_up_options_only_populated_on_split_and_spaced_within_25_percent() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        for (idx, amt) in [
            ("v1", "10.00"),
            ("v2", "9.00"),
            ("v3", "10.00"),
            ("v4", "22.00"),
            ("v5", "25.00"), // > +25% of 18.50 (23.125), must be excluded
        ] {
            wallet.add_voucher_instance(
                idx.to_string(),
                make_test_voucher(idx, "std-ru", amt, None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        // ExactMatch -> empty round_up_options
        let exact_plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(10),
            Some("std-ru"),
            None,
            &bob_id,
            None,
        )
        .unwrap();
        assert!(!exact_plan.needs_split);
        assert!(exact_plan.round_up_options.is_empty());

        // SubsetExact -> empty round_up_options
        let subset_plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(19),
            Some("std-ru"),
            None,
            &bob_id,
            None,
        )
        .unwrap();
        assert!(!subset_plan.needs_split);
        assert!(subset_plan.round_up_options.is_empty());

        // Split needed at 18.50 -> exact 3 spaced round-up tiers: [19.00 (2), 20.00 (2), 22.00 (1)]
        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(18.50),
            Some("std-ru"),
            None,
            &bob_id,
            None,
        )
        .unwrap();
        assert!(plan.needs_split);
        assert_eq!(
            plan.round_up_options,
            vec![
                RoundUpOption {
                    amount: dec!(19.00),
                    delta: dec!(0.50),
                    voucher_count: 2,
                },
                RoundUpOption {
                    amount: dec!(20.00),
                    delta: dec!(1.50),
                    voucher_count: 2,
                },
                RoundUpOption {
                    amount: dec!(22.00),
                    delta: dec!(3.50),
                    voucher_count: 1,
                },
            ]
        );
        for opt in &plan.round_up_options {
            let roundtrip = prepare_transfer_with_context(
                &wallet,
                alice,
                opt.amount,
                Some("std-ru"),
                None,
                &bob_id,
                None,
            )
            .unwrap();
            assert!(!roundtrip.needs_split);
            assert_eq!(roundtrip.selected.len(), opt.voucher_count);
        }
    }

    #[test]
    fn test_round_up_respects_exact_25_percent_boundary() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // Target 20 -> +25% upper bound is exactly 25.00; 26.00 must be excluded.
        wallet.add_voucher_instance(
            "v25".to_string(),
            make_test_voucher("v25", "std-b", "25.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "v26".to_string(),
            make_test_voucher("v26", "std-b", "26.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(20),
            Some("std-b"),
            None,
            &bob_id,
            None,
        )
        .unwrap();
        assert!(plan.needs_split);
        assert_eq!(plan.round_up_options.len(), 1);
        assert_eq!(plan.round_up_options[0].amount, dec!(25.00));
        assert_eq!(plan.round_up_options[0].delta, dec!(5.00));
        assert_eq!(plan.round_up_options[0].voucher_count, 1);
    }

    #[test]
    fn test_round_up_excludes_untrusted_voucher_outside_trust_band() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        wallet.add_voucher_instance(
            "inst-trusted".to_string(),
            make_test_voucher("v-trusted", "std-tb", "50.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "inst-untrusted-fit".to_string(),
            make_test_voucher("v-untrusted", "std-tb", "20.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );

        let mut bonuses = HashMap::new();
        bonuses.insert("inst-trusted".to_string(), 4_000);
        bonuses.insert("inst-untrusted-fit".to_string(), 0);

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(18.50),
            Some("std-tb"),
            None,
            &bob_id,
            Some(&bonuses),
        )
        .unwrap();
        assert!(plan.needs_split);
        assert!(
            plan.round_up_options.is_empty(),
            "Untrusted 20.00 voucher must never leak into round_up_options: {:?}",
            plan.round_up_options
        );
    }

    #[test]
    fn test_round_up_creator_return_prefix_protection_against_subset_sum_trap() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();

        // Case A: Creator-return voucher `creator-12` (12.00) cannot participate in exact 20.00
        // made of `wot-10` + `wot-5-1` + `wot-5-2` (or `4x5`), so Stage 2 for 20.00 would drop
        // `creator-12`. Prefix protection must catch this and NOT suggest 20.00!
        let mut wallet_trap = setup_in_memory_wallet(alice);
        wallet_trap.add_voucher_instance(
            "creator-12".to_string(),
            make_test_voucher("vc", "std-cr", "12.00", Some(&bob_id)),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet_trap.add_voucher_instance(
            "wot-10".to_string(),
            make_test_voucher("vw10", "std-cr", "10.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        for i in 1..=4 {
            wallet_trap.add_voucher_instance(
                format!("wot-5-{}", i),
                make_test_voucher(&format!("vw5-{}", i), "std-cr", "5.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        let mut high_wot = HashMap::new();
        high_wot.insert("wot-10".to_string(), 6_000);
        for i in 1..=4 {
            high_wot.insert(format!("wot-5-{}", i), 6_000);
        }

        let plan_trap = prepare_transfer_with_context(
            &wallet_trap,
            alice,
            dec!(18.50),
            Some("std-cr"),
            None,
            &bob_id,
            Some(&high_wot),
        )
        .unwrap();
        assert!(plan_trap.needs_split);
        assert_eq!(plan_trap.selected[0].local_instance_id, "creator-12");
        assert!(
            plan_trap
                .round_up_options
                .iter()
                .all(|o| o.amount != dec!(20)),
            "20.00 must be rejected when Stage 2 would drop creator-12"
        );
        for opt in &plan_trap.round_up_options {
            let rt = prepare_transfer_with_context(
                &wallet_trap,
                alice,
                opt.amount,
                Some("std-cr"),
                None,
                &bob_id,
                Some(&high_wot),
            )
            .unwrap();
            assert!(!rt.needs_split);
            assert!(
                rt.selected
                    .iter()
                    .any(|v| v.local_instance_id == "creator-12"),
                "Any offered round-up option must preserve creator-12"
            );
        }

        // Case B: With `creator-10` (10.00) + `wot-10` (10.00) + `4x5`, value-weighted scoring
        // (W8-#13e) gives `creator-10 + wot-10` a strictly higher score than `4x5`, so 20.00 IS
        // safely suggested with `voucher_count == 2` and `creator-10` preserved!
        let mut wallet_safe = setup_in_memory_wallet(alice);
        wallet_safe.add_voucher_instance(
            "creator-10".to_string(),
            make_test_voucher("vc", "std-cr", "10.00", Some(&bob_id)),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet_safe.add_voucher_instance(
            "wot-10".to_string(),
            make_test_voucher("vw10", "std-cr", "10.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        for i in 1..=4 {
            wallet_safe.add_voucher_instance(
                format!("wot-5-{}", i),
                make_test_voucher(&format!("vw5-{}", i), "std-cr", "5.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        let mut safe_wot = HashMap::new();
        safe_wot.insert("wot-10".to_string(), 4_000);
        for i in 1..=4 {
            safe_wot.insert(format!("wot-5-{}", i), 1_500);
        }
        let plan_safe = prepare_transfer_with_context(
            &wallet_safe,
            alice,
            dec!(18.50),
            Some("std-cr"),
            None,
            &bob_id,
            Some(&safe_wot),
        )
        .unwrap();
        assert!(plan_safe.needs_split);
        let opt_20 = plan_safe
            .round_up_options
            .iter()
            .find(|o| o.amount == dec!(20))
            .expect("20.00 round-up option must be offered when creator-10 is preserved");
        assert_eq!(opt_20.delta, dec!(1.50));
        assert_eq!(opt_20.voucher_count, 2);
        let rt_20 = prepare_transfer_with_context(
            &wallet_safe,
            alice,
            dec!(20),
            Some("std-cr"),
            None,
            &bob_id,
            Some(&safe_wot),
        )
        .unwrap();
        assert!(!rt_20.needs_split);
        assert_eq!(rt_20.selected.len(), 2);
        assert!(
            rt_20
                .selected
                .iter()
                .any(|v| v.local_instance_id == "creator-10")
        );
    }

    #[test]
    fn test_round_up_spacing_roundness_and_shortlist_caps() {
        // 1. roundness_score hierarchy: div10 (4) > div5 (3) > int (2) > 1-dec (1) > 2-dec (0)
        assert_eq!(roundness_score(dec!(20.00)), 4);
        assert_eq!(roundness_score(dec!(15.00)), 3);
        assert_eq!(roundness_score(dec!(17.00)), 2);
        assert_eq!(roundness_score(dec!(17.50)), 1);
        assert_eq!(roundness_score(dec!(17.25)), 0);

        // 2. When two upper candidates are closer than 3% min_gap, pick fewer vouchers then rounder amount.
        let spaced = pick_spaced_round_up_options(
            vec![
                RoundUpOption {
                    amount: dec!(19.00),
                    delta: dec!(0.50),
                    voucher_count: 2,
                },
                RoundUpOption {
                    amount: dec!(20.00),
                    delta: dec!(1.50),
                    voucher_count: 1,
                },
                RoundUpOption {
                    amount: dec!(20.20),
                    delta: dec!(1.70),
                    voucher_count: 2,
                },
            ],
            dec!(18.50),
            dec!(23.125),
        );
        assert_eq!(spaced.len(), 2);
        assert_eq!(spaced[0].amount, dec!(19.00));
        assert_eq!(spaced[1].amount, dec!(20.00));

        // 3. When > 3 spaced tiers exist, select first + mid + upper (<= 3).
        let three_tiers = pick_spaced_round_up_options(
            vec![
                RoundUpOption {
                    amount: dec!(19.00),
                    delta: dec!(0.50),
                    voucher_count: 2,
                },
                RoundUpOption {
                    amount: dec!(19.80),
                    delta: dec!(1.30),
                    voucher_count: 2,
                },
                RoundUpOption {
                    amount: dec!(20.80),
                    delta: dec!(2.30),
                    voucher_count: 2,
                },
                RoundUpOption {
                    amount: dec!(22.00),
                    delta: dec!(3.50),
                    voucher_count: 1,
                },
                RoundUpOption {
                    amount: dec!(23.00),
                    delta: dec!(4.50),
                    voucher_count: 3,
                },
            ],
            dec!(18.50),
            dec!(23.125),
        );
        assert_eq!(
            three_tiers.iter().map(|o| o.amount).collect::<Vec<_>>(),
            vec![dec!(19.00), dec!(20.80), dec!(22.00)]
        );

        // 4. Shortlist caps at MAX_ROUND_UP_CANDIDATE_CHECKS while preserving smallest 8 & total_selected.
        let mut many_cands = std::collections::BTreeSet::new();
        for i in 1..=60 {
            many_cands.insert(dec!(100) + Decimal::new(i, 2));
        }
        let shortlisted = shortlist_candidate_sums(&many_cands, dec!(100.42));
        assert_eq!(shortlisted.len(), MAX_ROUND_UP_CANDIDATE_CHECKS);
        assert!(shortlisted.contains(&dec!(100.01)));
        assert!(shortlisted.contains(&dec!(100.08)));
        assert!(shortlisted.contains(&dec!(100.42)));
        assert!(shortlisted.contains(&dec!(100.60)));
    }

    #[test]
    fn test_round_up_free_voucher_count_cap_and_prefix_safe_band() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // 6 vouchers of 1.00 each, target = 4.80 (upper_bound = 6.00): total_selected = 5.00 (5 vouchers)
        // succeeds via total_selected, while 6.00 is inside +25% yet requires 6 > ROUND_UP_MAX_FREE_VOUCHERS (4)
        // free vouchers and must NOT be assembled by the DP loop.
        for i in 1..=6 {
            wallet.add_voucher_instance(
                format!("u-{}", i),
                make_test_voucher(&format!("vu-{}", i), "std-cap", "1.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(4.80),
            Some("std-cap"),
            None,
            &bob_id,
            None,
        )
        .unwrap();
        assert!(plan.needs_split);
        assert_eq!(
            plan.round_up_options
                .iter()
                .map(|o| o.amount)
                .collect::<Vec<_>>(),
            vec![dec!(5.00)]
        );

        // safe_band boundary (TRUST_BAND_MARGIN - ROUND_UP_FIT_MARGIN = 1100):
        // v-top (100.00, WoT 4000) splits for target 18.50.
        // v-edge (20.00, WoT 2700, gap 1300 > 1100, <= 1500) must be excluded.
        // v-safe (22.00, WoT 2900, gap 1100 == 1100) must be included.
        let mut w_band = setup_in_memory_wallet(alice);
        w_band.add_voucher_instance(
            "v-top".to_string(),
            make_test_voucher("vt", "std-sb", "100.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        w_band.add_voucher_instance(
            "v-edge".to_string(),
            make_test_voucher("ve", "std-sb", "20.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        w_band.add_voucher_instance(
            "v-safe".to_string(),
            make_test_voucher("vs", "std-sb", "22.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let mut wot_sb = HashMap::new();
        wot_sb.insert("v-top".to_string(), 4_000);
        wot_sb.insert("v-edge".to_string(), 2_700);
        wot_sb.insert("v-safe".to_string(), 2_900);
        let plan_sb = prepare_transfer_with_context(
            &w_band,
            alice,
            dec!(18.50),
            Some("std-sb"),
            None,
            &bob_id,
            Some(&wot_sb),
        )
        .unwrap();
        assert!(plan_sb.needs_split);
        assert_eq!(
            plan_sb.round_up_options,
            vec![RoundUpOption {
                amount: dec!(22.00),
                delta: dec!(3.50),
                voucher_count: 1,
            }]
        );
    }

    proptest::proptest! {
        #[test]
        fn proptest_round_up_options_invariants(
            amounts in proptest::collection::vec(1u32..=100, 2..=10),
            target_num in 1u32..=150,
            has_fraction in proptest::bool::ANY,
        ) {
            use crate::test_utils::{ACTORS, setup_in_memory_wallet};
            let alice = &ACTORS.alice.identity;
            let bob_id = ACTORS.bob.identity.user_id.clone();
            let mut wallet = setup_in_memory_wallet(alice);

            let mut total_avail = Decimal::ZERO;
            for (idx, amt) in amounts.iter().enumerate() {
                let d = Decimal::from(*amt);
                total_avail += d;
                wallet.add_voucher_instance(
                    format!("p-{}", idx),
                    make_test_voucher(&format!("pv-{}", idx), "std-prop", &d.to_string(), None),
                    crate::wallet::instance::VoucherStatus::Active,
                );
            }

            let target = Decimal::from(target_num)
                + if has_fraction { dec!(0.50) } else { Decimal::ZERO };
            proptest::prop_assume!(target <= total_avail);

            let plan = prepare_transfer_with_context(&wallet, alice, target, Some("std-prop"), None, &bob_id, None).unwrap();
            if !plan.needs_split {
                proptest::prop_assert!(plan.round_up_options.is_empty());
            } else {
                proptest::prop_assert!(plan.round_up_options.len() <= MAX_ROUND_UP_OPTIONS);
                let upper = target + (target * Decimal::from(ROUND_UP_MAX_BPS)) / Decimal::from(10_000u32);
                for win in plan.round_up_options.windows(2) {
                    proptest::prop_assert!(win[0].amount < win[1].amount);
                }
                for opt in &plan.round_up_options {
                    proptest::prop_assert!(opt.amount > target && opt.amount <= upper);
                    proptest::prop_assert_eq!(opt.delta, opt.amount - target);
                    let rt = prepare_transfer_with_context(&wallet, alice, opt.amount, Some("std-prop"), None, &bob_id, None).unwrap();
                    proptest::prop_assert!(!rt.needs_split);
                    proptest::prop_assert_eq!(rt.selected.len(), opt.voucher_count);
                }
            }
        }
    }

    fn assert_plan_covers_target(plan: &TransferPlan, target: Decimal, min_amt: Option<Decimal>) {
        assert!(
            plan.selected.len() <= crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE,
            "plan exceeds MAX_VOUCHERS_PER_BUNDLE: {}",
            plan.selected.len()
        );
        assert!(plan.total_selected >= target);
        let src_sum: Decimal = plan
            .to_source_transfers()
            .into_iter()
            .map(|s| Decimal::from_str(&s.amount_to_send).unwrap())
            .sum();
        assert_eq!(src_sum, target, "to_source_transfers sum must equal target");
        if let Some(min) = min_amt
            && plan.needs_split
        {
            let remainder = plan.total_selected - target;
            assert!(
                remainder >= min,
                "split remainder {remainder} violates min_transfer_amount {min}"
            );
        }
    }

    #[test]
    fn test_stage3_handles_more_than_32_small_vouchers_plus_large_voucher() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);
        for i in 0..35 {
            wallet.add_voucher_instance(
                format!("s-{i}"),
                make_test_voucher(&format!("sv-{i}"), "std-c5", "1.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        wallet.add_voucher_instance(
            "big".into(),
            make_test_voucher("bv", "std-c5", "200.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(100),
            Some("std-c5"),
            None,
            &ACTORS.bob.user_id,
            None,
        )
        .unwrap();
        assert!(plan.total_selected >= dec!(100));
        assert_plan_covers_target(&plan, dec!(100), None);
    }

    #[test]
    fn test_stage3_handles_more_than_32_small_vouchers_plus_two_non_splittable_large() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);
        for i in 0..35 {
            wallet.add_voucher_instance(
                format!("s-{i}"),
                make_test_voucher(&format!("sv-{i}"), "std-c5-ns", "1.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        for id in ["z-big-a", "z-big-b"] {
            wallet.add_voucher_instance(
                id.into(),
                make_test_voucher(id, "std-c5-ns", "50.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        let mut rules = HashMap::new();
        rules.insert(
            "std-c5-ns".into(),
            StandardSelectionRules {
                allow_partial_transfers: false,
                ..Default::default()
            },
        );
        let plan = prepare_transfer_with_rules(
            &wallet,
            alice,
            dec!(100),
            Some("std-c5-ns"),
            None,
            &ACTORS.bob.user_id,
            None,
            Some(&rules),
            None,
        )
        .unwrap();
        assert!(!plan.needs_split);
        assert_eq!(plan.selected.len(), 2);
        assert_plan_covers_target(&plan, dec!(100), None);
    }

    #[test]
    fn test_stage3_min_transfer_amount_avoids_dead_end_prefix_and_finds_valid_combination() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);
        for i in 0..20 {
            wallet.add_voucher_instance(
                format!("d-{i}"),
                make_test_voucher(&format!("dv-{i}"), "std-c5-min", "14.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        wallet.add_voucher_instance(
            "ok-12".into(),
            make_test_voucher("o12", "std-c5-min", "12.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "ok-13".into(),
            make_test_voucher("o13", "std-c5-min", "13.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let mut wot = HashMap::new();
        for i in 0..20 {
            wot.insert(format!("d-{i}"), 4_000);
        }
        wot.insert("ok-12".into(), 500);
        wot.insert("ok-13".into(), 500);
        let mut rules = HashMap::new();
        rules.insert(
            "std-c5-min".into(),
            StandardSelectionRules {
                allow_partial_transfers: true,
                min_transfer_amount: Some(dec!(10)),
                ..Default::default()
            },
        );
        let plan = prepare_transfer_with_rules(
            &wallet,
            alice,
            dec!(25),
            Some("std-c5-min"),
            None,
            &ACTORS.bob.user_id,
            Some(&wot),
            Some(&rules),
            None,
        )
        .unwrap();
        assert_eq!(plan.total_selected, dec!(25));
        assert_plan_covers_target(&plan, dec!(25), Some(dec!(10)));
    }

    #[test]
    fn test_stage3_outside_trust_band_exact_single_match_when_non_splittable() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);
        for id in ["hi-a", "hi-b"] {
            wallet.add_voucher_instance(
                id.into(),
                make_test_voucher(id, "std-c5-tb", "15.00", None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        wallet.add_voucher_instance(
            "low-exact".into(),
            make_test_voucher("le", "std-c5-tb", "25.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let mut wot = HashMap::new();
        wot.insert("hi-a".into(), 4_000);
        wot.insert("hi-b".into(), 4_000);
        wot.insert("low-exact".into(), 100);
        let mut rules = HashMap::new();
        rules.insert(
            "std-c5-tb".into(),
            StandardSelectionRules {
                allow_partial_transfers: false,
                ..Default::default()
            },
        );
        let plan = prepare_transfer_with_rules(
            &wallet,
            alice,
            dec!(25),
            Some("std-c5-tb"),
            None,
            &ACTORS.bob.user_id,
            Some(&wot),
            Some(&rules),
            None,
        )
        .unwrap();
        assert!(!plan.needs_split);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[0].local_instance_id, "low-exact");
        assert_plan_covers_target(&plan, dec!(25), None);
    }

    #[test]
    fn test_stage3_truly_unsolvable_min_transfer_amount_still_returns_insufficient_funds() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);
        for (id, amt) in [("a", "18.00"), ("b", "18.00"), ("c", "30.00")] {
            wallet.add_voucher_instance(
                id.into(),
                make_test_voucher(id, "std-c5-neg", amt, None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }
        let mut rules = HashMap::new();
        rules.insert(
            "std-c5-neg".into(),
            StandardSelectionRules {
                allow_partial_transfers: true,
                min_transfer_amount: Some(dec!(10)),
                ..Default::default()
            },
        );
        let err = prepare_transfer_with_rules(
            &wallet,
            alice,
            dec!(25),
            Some("std-c5-neg"),
            None,
            &ACTORS.bob.user_id,
            None,
            Some(&rules),
            None,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            crate::error::VoucherCoreError::InsufficientFunds { available, needed }
                if available == dec!(66) && needed == dec!(25)
        ));
    }

    #[test]
    fn test_6_coin_selection_excludes_hop_255_for_non_creator_allows_for_creator() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};

        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(bob);

        let mut v = make_test_voucher("hop255", "std-hop255", "50.00", Some(&alice.user_id));
        v.transactions.clear();
        for i in 0..crate::models::voucher::MAX_PATH_DEPTH {
            let mut tx = crate::Transaction::default();
            tx.t_type = if i == 0 { "init" } else { "transfer" }.to_string();
            tx.amount = "50.00".to_string();
            tx.t_time = "2025-01-01T00:00:00Z".to_string();
            v.transactions.push(tx);
        }
        bind_tx_to_owner(v.transactions.last_mut().unwrap(), bob, &alice.user_id);
        assert_eq!(v.hop_depth(), 255);
        wallet.add_voucher_instance(
            "hop255".into(),
            v,
            crate::wallet::instance::VoucherStatus::Active,
        );

        // Non-creator target (charlie) cannot receive a normal transfer at hop 256 -> excluded.
        let non_creator_err = prepare_transfer_with_context(
            &wallet,
            bob,
            dec!(50),
            Some("std-hop255"),
            None,
            &charlie.user_id,
            None,
        )
        .unwrap_err();
        assert!(
            matches!(
                non_creator_err,
                crate::error::VoucherCoreError::Wallet(crate::error::WalletError::InvalidAmount { ref reason })
                    if reason.contains("No active vouchers available")
            ),
            "hop_depth == 255 voucher MUST be excluded for non-creator targets, got: {non_creator_err:?}"
        );

        // Creator target (alice) CAN redeem at hop 256 -> selected.
        let creator_plan = prepare_transfer_with_context(
            &wallet,
            bob,
            dec!(50),
            Some("std-hop255"),
            None,
            &alice.user_id,
            None,
        )
        .expect("hop_depth == 255 voucher MUST remain selectable for creator redeem");
        assert_eq!(creator_plan.selected.len(), 1);
        assert_eq!(creator_plan.selected[0].local_instance_id, "hop255");
    }

    #[test]
    fn test_s3_5_coin_selection_non_splittable_first_fallback_succeeds() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};

        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        // Higher-score splittable voucher (0 hops, soonest expiry? No: give splittable sooner expiry so it ranks first!)
        let mut splittable_80 = make_test_voucher("split-80", "std-s35", "80.00", None);
        splittable_80.valid_until = "2027-01-01T00:00:00Z".to_string();
        wallet.add_voucher_instance(
            "split-80".into(),
            splittable_80,
            crate::wallet::instance::VoucherStatus::Active,
        );

        // Lower-score non-splittable voucher (128 transactions -> >= SPLIT_CONSOLIDATION_DEPTH_THRESHOLD, later expiry)
        let mut non_split_80 = make_test_voucher("nonsplit-80", "std-s35", "80.00", None);
        non_split_80.valid_until = "2029-01-01T00:00:00Z".to_string();
        for _ in 0..crate::models::voucher::SPLIT_CONSOLIDATION_DEPTH_THRESHOLD {
            let mut tx = crate::Transaction::default();
            tx.t_type = "transfer".to_string();
            tx.amount = "80.00".to_string();
            tx.t_time = "2025-01-01T00:00:00Z".to_string();
            non_split_80.transactions.push(tx);
        }
        bind_tx_to_owner(
            non_split_80.transactions.last_mut().unwrap(),
            alice,
            &ACTORS.charlie.user_id,
        );
        wallet.add_voucher_instance(
            "nonsplit-80".into(),
            non_split_80,
            crate::wallet::instance::VoucherStatus::Active,
        );

        // Target 100.00: only solvable by picking nonsplit-80 first (full 80) + splitting split-80 for 20.
        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(100),
            Some("std-s35"),
            None,
            &bob.user_id,
            None,
        )
        .expect(
            "partition_non_splittable_first fallback MUST solve 80(non-split) + 80(split) for 100",
        );
        assert_plan_covers_target(&plan, dec!(100), None);
        let picked_ids: Vec<&str> = plan
            .selected
            .iter()
            .map(|r| r.local_instance_id.as_str())
            .collect();
        assert_eq!(picked_ids, vec!["nonsplit-80", "split-80"]);
    }

    #[test]
    fn test_midpoint_split_prefers_100_over_500_and_300_for_50() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // Give 500 the lexicographically smallest ID so legacy Greedy-Split would have picked 500.
        for (lid, amt) in [
            ("a-500", "500.00"),
            ("b-300", "300.00"),
            ("c-100", "100.00"),
        ] {
            wallet.add_voucher_instance(
                lid.to_string(),
                make_test_voucher(lid, "std-mid-1", amt, None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(50),
            Some("std-mid-1"),
            None,
            &bob_id,
            None,
        )
        .expect("midpoint split plan for 50 must succeed");
        assert!(plan.needs_split);
        assert_eq!(plan.plan_reason, SelectionReason::Greedy);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[0].local_instance_id, "c-100");
        assert_eq!(plan.selected[0].amount, dec!(100));
    }

    #[test]
    fn test_midpoint_split_prefers_500_over_1000_and_300_for_200() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // Order IDs so 1000 and 300 precede 500 in tie-break order.
        for (lid, amt) in [
            ("a-1000", "1000.00"),
            ("b-300", "300.00"),
            ("c-500", "500.00"),
        ] {
            wallet.add_voucher_instance(
                lid.to_string(),
                make_test_voucher(lid, "std-mid-2", amt, None),
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(200),
            Some("std-mid-2"),
            None,
            &bob_id,
            None,
        )
        .expect("midpoint split plan for 200 must succeed");
        assert!(plan.needs_split);
        assert_eq!(plan.plan_reason, SelectionReason::Greedy);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[0].local_instance_id, "c-500");
        assert_eq!(plan.selected[0].amount, dec!(500));
    }

    #[test]
    fn test_midpoint_split_respects_trust_band_margin() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        wallet.add_voucher_instance(
            "trusted-500".to_string(),
            make_test_voucher("v-trusted", "std-mid-3", "500.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "stranger-100".to_string(),
            make_test_voucher("v-stranger", "std-mid-3", "100.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );

        let mut bonuses = HashMap::new();
        bonuses.insert("trusted-500".to_string(), 4_000);
        bonuses.insert("stranger-100".to_string(), 0);

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(50),
            Some("std-mid-3"),
            None,
            &bob_id,
            Some(&bonuses),
        )
        .expect("trusted split plan for 50 must succeed");
        assert!(plan.needs_split);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(
            plan.selected[0].local_instance_id, "trusted-500",
            "stranger 100 outside TRUST_BAND_MARGIN must NOT overtake trusted 500"
        );
    }

    #[test]
    fn test_midpoint_split_prefers_fresher_split_reserve_over_depleted_branch() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};
        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();
        let mut wallet = setup_in_memory_wallet(alice);

        // Exact boundary verification for midpoint bonus formula.
        assert_eq!(
            compute_midpoint_split_bonus(dec!(50), dec!(50), dec!(100)),
            300
        );
        assert_eq!(
            compute_midpoint_split_bonus(dec!(40), dec!(60), dec!(100)),
            240
        );
        assert_eq!(
            compute_midpoint_split_bonus(dec!(10), dec!(90), dec!(100)),
            60
        );

        // Depleted 100er with 4 prior splits: +300 midpoint - 4 * 80 = -20 vs fresh 300er: +100 - 0 = +100.
        let mut depleted_100 = make_test_voucher("v-dep-100", "std-mid-4", "100.00", None);
        let final_transfer = depleted_100.transactions.pop().unwrap();
        for _ in 0..4 {
            let mut split_tx = crate::Transaction::default();
            split_tx.t_type = "split".to_string();
            split_tx.t_time = "2024-01-01T00:00:00Z".to_string();
            split_tx.amount = "100.00".to_string();
            split_tx.sender_remaining_amount = Some("100.00".to_string());
            depleted_100.transactions.push(split_tx);
        }
        depleted_100.transactions.push(final_transfer);

        wallet.add_voucher_instance(
            "a-depleted-100".to_string(),
            depleted_100,
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet.add_voucher_instance(
            "b-fresh-300".to_string(),
            make_test_voucher("v-fresh-300", "std-mid-4", "300.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );

        let plan = prepare_transfer_with_context(
            &wallet,
            alice,
            dec!(50),
            Some("std-mid-4"),
            None,
            &bob_id,
            None,
        )
        .expect("fresh split reserve plan for 50 must succeed");
        assert!(plan.needs_split);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[0].local_instance_id, "b-fresh-300");
    }

    #[test]
    fn test_compute_midpoint_split_bonus_zero_and_max_boundaries() {
        assert_eq!(
            compute_midpoint_split_bonus(dec!(0), dec!(50), dec!(100)),
            0
        );
        assert_eq!(
            compute_midpoint_split_bonus(dec!(50), dec!(0), dec!(100)),
            0
        );
        assert_eq!(compute_midpoint_split_bonus(dec!(50), dec!(50), dec!(0)), 0);

        // Overflow-safe fallback branch when smaller_part * 600 exceeds Decimal::MAX (0.25 -> 150, not clamped 300).
        let quarter_max = Decimal::MAX / Decimal::from(4);
        assert_eq!(
            compute_midpoint_split_bonus(quarter_max, quarter_max, Decimal::MAX),
            150
        );
    }

    #[test]
    fn test_valid_split_remainder_boundary_guards() {
        let mk = |id: &str, amt: Decimal| RankedVoucher {
            local_instance_id: id.to_string(),
            score: 1_000,
            breakdown: ScoreBreakdown::default(),
            reason: SelectionReason::NotSelected,
            amount: amt,
            standard_uuid: "std-rule".to_string(),
        };
        let rv_20 = mk("v20", dec!(20));

        // Disallow when can_split is false even if partial transfers are allowed.
        let mut rules_allow = HashMap::new();
        rules_allow.insert(
            "std-rule".to_string(),
            StandardSelectionRules {
                allow_partial_transfers: true,
                min_transfer_amount: Some(dec!(5)),
                issuance_minimum_validity_duration: None,
            },
        );
        assert_eq!(
            valid_split_remainder(&rv_20, dec!(10), &|_| false, Some(&rules_allow)),
            None
        );

        // Disallow when allow_partial_transfers is false even if can_split is true.
        let mut rules_no_partial = HashMap::new();
        rules_no_partial.insert(
            "std-rule".to_string(),
            StandardSelectionRules {
                allow_partial_transfers: false,
                min_transfer_amount: None,
                issuance_minimum_validity_duration: None,
            },
        );
        assert_eq!(
            valid_split_remainder(&rv_20, dec!(10), &|_| true, Some(&rules_no_partial)),
            None
        );

        // Exact min_transfer_amount boundaries (min = 5):
        // remaining == 5 (remainder == 15) -> allowed; remaining == 4 -> rejected.
        assert_eq!(
            valid_split_remainder(&rv_20, dec!(5), &|_| true, Some(&rules_allow)),
            Some(dec!(15))
        );
        assert_eq!(
            valid_split_remainder(&rv_20, dec!(4), &|_| true, Some(&rules_allow)),
            None
        );
        // sender_remainder == 5 (remaining == 15) -> allowed; sender_remainder == 4 -> rejected.
        assert_eq!(
            valid_split_remainder(&rv_20, dec!(15), &|_| true, Some(&rules_allow)),
            Some(dec!(5))
        );
        assert_eq!(
            valid_split_remainder(&rv_20, dec!(16), &|_| true, Some(&rules_allow)),
            None
        );
    }

    #[test]
    fn test_select_best_split_candidate_trust_band_and_tie_break() {
        let mk = |id: &str, score: i64, amt: Decimal| RankedVoucher {
            local_instance_id: id.to_string(),
            score,
            breakdown: ScoreBreakdown::default(),
            reason: SelectionReason::NotSelected,
            amount: amt,
            standard_uuid: "std-band".to_string(),
        };

        // 1. Exact TRUST_BAND_MARGIN boundary (gap == 1500 allowed, gap == 1501 excluded).
        let top_depleted = mk("top-500", 2_000, dec!(500));
        let exact_boundary = mk("boundary-100", 2_000 - TRUST_BAND_MARGIN, dec!(100));
        let just_outside = mk("outside-100", 2_000 - TRUST_BAND_MARGIN - 1, dec!(100));

        let splits = |lid: &str| if lid == "top-500" { 20 } else { 0 };
        let on_boundary_pool = [top_depleted.clone(), exact_boundary];
        let chosen_on_boundary =
            select_best_split_candidate(&on_boundary_pool, dec!(50), &|_| true, &splits, None)
                .unwrap();
        assert_eq!(chosen_on_boundary.local_instance_id, "boundary-100");

        let outside_pool = [top_depleted, just_outside];
        let chosen_outside =
            select_best_split_candidate(&outside_pool, dec!(50), &|_| true, &splits, None).unwrap();
        assert_eq!(chosen_outside.local_instance_id, "top-500");

        // 2. Exact effective_score tie preserves input order ("first-100" before "second-100").
        let first = mk("first-100", 1_000, dec!(100));
        let second = mk("second-100", 1_000, dec!(100));
        let tie_pool = [first, second];
        let tie_winner =
            select_best_split_candidate(&tie_pool, dec!(50), &|_| true, &|_| 0, None).unwrap();
        assert_eq!(tie_winner.local_instance_id, "first-100");
    }

    #[test]
    fn test_coin_selection_skips_6_split_voucher_for_splitting_and_uses_whole_for_exact_or_combined()
     {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};

        let alice = &ACTORS.alice.identity;
        let bob_id = ACTORS.bob.identity.user_id.clone();

        let make_6_split = |id: &str, std_uuid: &str, amt: &str| {
            let mut v = make_test_voucher(id, std_uuid, amt, None);
            let final_transfer = v.transactions.pop().unwrap();
            for _ in 0..crate::models::voucher::MAX_SPLITS_PER_PATH {
                let mut split_tx = crate::Transaction::default();
                split_tx.t_type = "split".to_string();
                split_tx.t_time = "2024-01-01T00:00:00Z".to_string();
                split_tx.amount = amt.to_string();
                split_tx.sender_remaining_amount = Some(amt.to_string());
                v.transactions.push(split_tx);
            }
            v.transactions.push(final_transfer);
            assert_eq!(v.split_count(), crate::models::voucher::MAX_SPLITS_PER_PATH);
            assert!(!v.can_append_split());
            v
        };

        // 1. Oversized 6-split voucher alone cannot satisfy a smaller split target.
        let mut wallet_only_exhausted = setup_in_memory_wallet(alice);
        wallet_only_exhausted.add_voucher_instance(
            "exhausted-100".to_string(),
            make_6_split("v-ex-100", "std-split-cap", "100.00"),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let err_split = prepare_transfer_with_context(
            &wallet_only_exhausted,
            alice,
            dec!(50),
            Some("std-split-cap"),
            None,
            &bob_id,
            None,
        )
        .unwrap_err();
        assert!(
            matches!(
                err_split,
                crate::error::VoucherCoreError::Wallet(
                    crate::error::WalletError::InvalidAmount { .. }
                )
            ),
            "Oversized 6-split voucher must be skipped for splitting, got: {err_split:?}"
        );

        // 2. Same 6-split voucher IS selected whole for exact match (100.00).
        let exact_plan = prepare_transfer_with_context(
            &wallet_only_exhausted,
            alice,
            dec!(100),
            Some("std-split-cap"),
            None,
            &bob_id,
            None,
        )
        .expect("Exact-match 6-split voucher must remain selectable for whole transfer");
        assert!(!exact_plan.needs_split);
        assert_eq!(exact_plan.plan_reason, SelectionReason::ExactMatch);
        assert_eq!(exact_plan.selected.len(), 1);
        assert_eq!(exact_plan.selected[0].local_instance_id, "exhausted-100");

        // 3. When both 6-split 100 and fresh 100 exist, splitting for 50 skips exhausted and picks fresh.
        let mut wallet_pair = setup_in_memory_wallet(alice);
        wallet_pair.add_voucher_instance(
            "a-exhausted-100".to_string(),
            make_6_split("v-ex-100b", "std-split-cap-2", "100.00"),
            crate::wallet::instance::VoucherStatus::Active,
        );
        wallet_pair.add_voucher_instance(
            "b-fresh-100".to_string(),
            make_test_voucher("v-fr-100", "std-split-cap-2", "100.00", None),
            crate::wallet::instance::VoucherStatus::Active,
        );
        let split_plan = prepare_transfer_with_context(
            &wallet_pair,
            alice,
            dec!(50),
            Some("std-split-cap-2"),
            None,
            &bob_id,
            None,
        )
        .expect("Fresh voucher must be selected for splitting when 6-split voucher is present");
        assert!(split_plan.needs_split);
        assert_eq!(split_plan.selected.len(), 1);
        assert_eq!(split_plan.selected[0].local_instance_id, "b-fresh-100");

        // 4. Combined payment: 80 (6 splits) + 80 (0 splits) for target 100 uses 6-split whole and splits fresh.
        let mut wallet_combo = setup_in_memory_wallet(alice);
        let mut fresh_80 = make_test_voucher("v-fr-80", "std-split-cap-3", "80.00", None);
        fresh_80.valid_until = "2027-01-01T00:00:00Z".to_string();
        wallet_combo.add_voucher_instance(
            "fresh-80".to_string(),
            fresh_80,
            crate::wallet::instance::VoucherStatus::Active,
        );
        let mut exhausted_80 = make_6_split("v-ex-80", "std-split-cap-3", "80.00");
        exhausted_80.valid_until = "2029-01-01T00:00:00Z".to_string();
        wallet_combo.add_voucher_instance(
            "exhausted-80".to_string(),
            exhausted_80,
            crate::wallet::instance::VoucherStatus::Active,
        );
        let combo_plan = prepare_transfer_with_context(
            &wallet_combo,
            alice,
            dec!(100),
            Some("std-split-cap-3"),
            None,
            &bob_id,
            None,
        )
        .expect("6-split voucher must be usable whole while fresh voucher supplies split change");
        assert!(combo_plan.needs_split);
        let picked_ids: Vec<&str> = combo_plan
            .selected
            .iter()
            .map(|r| r.local_instance_id.as_str())
            .collect();
        assert_eq!(picked_ids, vec!["exhausted-80", "fresh-80"]);
    }

    #[test]
    fn test_coin_selection_allows_splitting_non_creator_voucher_at_depth_40() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};

        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(bob);

        let mut v40 =
            make_test_voucher("noncreator-40", "std-nc-40", "100.00", Some(&alice.user_id));
        v40.transactions.clear();
        for i in 0..40 {
            let mut tx = crate::Transaction::default();
            tx.t_type = if i == 0 { "init" } else { "transfer" }.to_string();
            tx.amount = "100.00".to_string();
            tx.t_time = "2025-01-01T00:00:00Z".to_string();
            v40.transactions.push(tx);
        }
        bind_tx_to_owner(v40.transactions.last_mut().unwrap(), bob, &charlie.user_id);
        assert!(v40.transactions.len() >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD);
        assert!(v40.can_append_split());
        wallet.add_voucher_instance(
            "noncreator-40".to_string(),
            v40,
            crate::wallet::instance::VoucherStatus::Active,
        );

        let plan = prepare_transfer_with_context(
            &wallet,
            bob,
            dec!(40),
            Some("std-nc-40"),
            None,
            &charlie.user_id,
            None,
        )
        .expect("Non-creator voucher at depth 40 (between 32 and 128) must remain splittable");
        assert!(plan.needs_split);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[0].local_instance_id, "noncreator-40");
    }

    #[test]
    fn test_can_append_split_exact_depth_127_vs_128_boundary() {
        use crate::test_utils::{ACTORS, setup_in_memory_wallet};

        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let mut wallet = setup_in_memory_wallet(bob);

        let make_at_len = |lid: &str, len: usize| {
            let mut v = make_test_voucher(lid, "std-b128", "100.00", Some(&alice.user_id));
            v.transactions.clear();
            for i in 0..len {
                let mut tx = crate::Transaction::default();
                tx.t_type = if i == 0 { "init" } else { "transfer" }.to_string();
                tx.amount = "100.00".to_string();
                tx.t_time = "2025-01-01T00:00:00Z".to_string();
                v.transactions.push(tx);
            }
            bind_tx_to_owner(v.transactions.last_mut().unwrap(), bob, &charlie.user_id);
            v
        };

        let v127 = make_at_len("v-127", 127);
        assert!(v127.can_append_split());
        let v128 = make_at_len("v-128", 128);
        assert!(!v128.can_append_split());

        // At len == 128 (exact SPLIT_CONSOLIDATION_DEPTH_THRESHOLD), oversized 100.00 cannot be split for 40.00.
        wallet.add_voucher_instance(
            "v-128".to_string(),
            v128,
            crate::wallet::instance::VoucherStatus::Active,
        );
        let err_128 = prepare_transfer_with_context(
            &wallet,
            bob,
            dec!(40),
            Some("std-b128"),
            None,
            &charlie.user_id,
            None,
        )
        .unwrap_err();
        assert!(
            matches!(
                err_128,
                crate::error::VoucherCoreError::Wallet(
                    crate::error::WalletError::InvalidAmount { .. }
                )
            ),
            "Voucher at len == 128 must not be splittable, got: {err_128:?}"
        );

        // At len == 127, oversized 100.00 IS still splittable for 40.00.
        wallet.add_voucher_instance(
            "v-127".to_string(),
            v127,
            crate::wallet::instance::VoucherStatus::Active,
        );
        let plan_127 = prepare_transfer_with_context(
            &wallet,
            bob,
            dec!(40),
            Some("std-b128"),
            None,
            &charlie.user_id,
            None,
        )
        .expect("Voucher at len == 127 must still be splittable");
        assert!(plan_127.needs_split);
        assert_eq!(plan_127.selected[0].local_instance_id, "v-127");
    }

    #[test]
    fn b7_three_tier_selection_blocks_cross_backend_mixing_and_splits_two_payments() {
        let alice = &crate::test_utils::ACTORS.alice.identity;
        let mut wallet = crate::test_utils::setup_in_memory_wallet(alice);

        let sync_aid = [0x11; 32];
        let hmnn_aid = [0x22; 32];
        let params = humoco_proto::hmnn::HmnnAnchorParams {
            network_id: [0x99; 32],
            creator_root_pub: [0x88; 32],
            retain_until_quarter: 8200,
        };
        wallet
            .profile
            .l2_hmnn_anchor_params
            .insert(hex::encode(params.anchor_id()), params.clone());

        let mut v_sync = make_test_voucher("v-sync", "std-b7", "50.00", Some(&alice.user_id));
        v_sync.layer2_anchor = Some(sync_aid);
        let mut v_hmnn = make_test_voucher("v-hmnn", "std-b7", "50.00", Some(&alice.user_id));
        v_hmnn.layer2_anchor = Some(params.anchor_id());
        let mut v_off = make_test_voucher("v-off", "std-b7", "30.00", Some(&alice.user_id));
        v_off.layer2_anchor = None;
        let mut v_unpinned_sync =
            make_test_voucher("v-sync-2", "std-b7", "10.00", Some(&alice.user_id));
        v_unpinned_sync.layer2_anchor = Some(hmnn_aid); // not in l2_hmnn_anchor_params -> SyncLock

        for (id, v) in [
            ("v-sync", v_sync),
            ("v-hmnn", v_hmnn),
            ("v-off", v_off),
            ("v-sync-2", v_unpinned_sync),
        ] {
            wallet.add_voucher_instance(
                id.to_string(),
                v,
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        // Manual mix [v-sync + v-hmnn] MUST fail with MixedOnlineBackendsNotAllowed
        assert_eq!(
            validate_manual_selection_b7(&wallet, &["v-sync".to_string(), "v-hmnn".to_string()]),
            Err(crate::error::VoucherCoreError::Wallet(
                crate::error::WalletError::MixedOnlineBackendsNotAllowed,
            ))
        );
        // Tier 2 [v-hmnn + v-off] MUST pass cleanly
        assert_eq!(
            validate_manual_selection_b7(&wallet, &["v-hmnn".to_string(), "v-off".to_string()]),
            Ok(BundleL2BackendKind::Hmnn)
        );

        let ranked = vec![
            RankedVoucher {
                local_instance_id: "v-sync".to_string(),
                score: 2000,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: dec!(50),
                standard_uuid: "std-b7".to_string(),
            },
            RankedVoucher {
                local_instance_id: "v-hmnn".to_string(),
                score: 1900,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: dec!(50),
                standard_uuid: "std-b7".to_string(),
            },
        ];
        // Sending 90 requires both Online-Postfach (50) and Notar-Netz (40 of 50) -> SplitTwoPayments!
        match plan_transfer_b7(&wallet, ranked, dec!(90), None).unwrap() {
            B7TransferPlan::SplitTwoPayments {
                sync_lock_plan,
                hmnn_plan,
            } => {
                assert_eq!(sync_lock_plan.total_selected, dec!(50));
                assert_eq!(hmnn_plan.target, dec!(40));
                assert_eq!(hmnn_plan.total_selected, dec!(50));
                assert!(hmnn_plan.needs_split);
                assert_eq!(sync_lock_plan.selected[0].local_instance_id, "v-sync");
                assert_eq!(hmnn_plan.selected[0].local_instance_id, "v-hmnn");
            }
            B7TransferPlan::Single(p) => {
                panic!("expected SplitTwoPayments across distinct online backends, got {p:?}")
            }
        }
    }

    #[test]
    fn test_plan_transfer_b7_prefers_tier2_single_pool_over_split_or_insufficient() {
        let alice = &crate::test_utils::ACTORS.alice;
        let mut wallet = crate::test_utils::setup_in_memory_wallet(&alice.identity);

        let params_a = humoco_proto::hmnn::HmnnAnchorParams {
            network_id: [0x11; 32],
            creator_root_pub: [0x22; 32],
            retain_until_quarter: humoco_proto::encode_quarter(2030, 1).unwrap(),
        };
        let params_b = humoco_proto::hmnn::HmnnAnchorParams {
            network_id: [0x33; 32],
            creator_root_pub: [0x44; 32],
            retain_until_quarter: humoco_proto::encode_quarter(2030, 1).unwrap(),
        };
        for p in [&params_a, &params_b] {
            wallet
                .profile
                .l2_hmnn_anchor_params
                .insert(hex::encode(p.anchor_id()), p.clone());
        }

        let mut v_s1 = make_test_voucher("v-s1", "std-b7", "25.00", Some(&alice.user_id));
        v_s1.layer2_anchor = Some([0x77; 32]);
        let mut v_s2 = make_test_voucher("v-s2", "std-b7", "25.00", Some(&alice.user_id));
        v_s2.layer2_anchor = Some([0x78; 32]);
        let mut v_off = make_test_voucher("v-off", "std-b7", "30.00", Some(&alice.user_id));
        v_off.layer2_anchor = None;
        let mut v_h1 = make_test_voucher("v-h1", "std-b7", "25.00", Some(&alice.user_id));
        v_h1.layer2_anchor = Some(params_a.anchor_id());
        let mut v_h2 = make_test_voucher("v-h2", "std-b7", "25.00", Some(&alice.user_id));
        v_h2.layer2_anchor = Some(params_b.anchor_id());
        let mut v_s_small = make_test_voucher("v-ss", "std-b7", "10.00", Some(&alice.user_id));
        v_s_small.layer2_anchor = Some([0x79; 32]);

        for (id, v) in [
            ("v-s1", v_s1),
            ("v-s2", v_s2),
            ("v-off", v_off),
            ("v-h1", v_h1),
            ("v-h2", v_h2),
            ("v-ss", v_s_small),
        ] {
            wallet.add_voucher_instance(
                id.to_string(),
                v,
                crate::wallet::instance::VoucherStatus::Active,
            );
        }

        let rv = |id: &str, amt: Decimal, score: i64| RankedVoucher {
            local_instance_id: id.to_string(),
            score,
            breakdown: ScoreBreakdown::default(),
            reason: SelectionReason::NotSelected,
            amount: amt,
            standard_uuid: "std-b7".to_string(),
        };

        // Case A: Sync(25+25=50) + Offline(30) + Hmnn(25+25=50), target=70 -> Single(Sync+Offline=80)
        let pool_a = vec![
            rv("v-s1", dec!(25), 2000),
            rv("v-s2", dec!(25), 1950),
            rv("v-h1", dec!(25), 1900),
            rv("v-h2", dec!(25), 1850),
            rv("v-off", dec!(30), 1800),
        ];
        match plan_transfer_b7(&wallet, pool_a, dec!(70), None).unwrap() {
            B7TransferPlan::Single(p) => assert_eq!(p.total_selected, dec!(80)),
            other => panic!("expected Single(Sync+Offline), got {other:?}"),
        }

        // Case B: Sync(10) + Offline(30) + Hmnn(25+25=50), target=70 -> Single(Hmnn+Offline=80), NOT Split!
        let pool_b = vec![
            rv("v-ss", dec!(10), 2100),
            rv("v-h1", dec!(25), 2000),
            rv("v-h2", dec!(25), 1950),
            rv("v-off", dec!(30), 1800),
        ];
        match plan_transfer_b7(&wallet, pool_b, dec!(70), None).unwrap() {
            B7TransferPlan::Single(p) => assert_eq!(p.total_selected, dec!(80)),
            other => panic!("expected Single(Hmnn+Offline), got {other:?}"),
        }
    }

    #[test]
    fn test_wallet_f12_capacity_exceeded_not_masked_by_mixed_online_error() {
        let alice = &crate::test_utils::ACTORS.alice;
        let mut wallet = crate::test_utils::setup_in_memory_wallet(&alice.identity);

        let params = humoco_proto::hmnn::HmnnAnchorParams {
            network_id: [0x11; 32],
            creator_root_pub: [0x22; 32],
            retain_until_quarter: humoco_proto::encode_quarter(2030, 1).unwrap(),
        };
        wallet
            .profile
            .l2_hmnn_anchor_params
            .insert(hex::encode(params.anchor_id()), params.clone());

        let max_v = crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE;
        let mut ranked = Vec::new();
        for i in 0..=max_v {
            let id = format!("sync-{i}");
            let mut v = make_test_voucher(&id, "std-f12", "1.00", Some(&alice.user_id));
            v.layer2_anchor = Some([0x77; 32]);
            wallet.add_voucher_instance(
                id.clone(),
                v,
                crate::wallet::instance::VoucherStatus::Active,
            );
            ranked.push(RankedVoucher {
                local_instance_id: id,
                score: 2000 - i as i64,
                breakdown: ScoreBreakdown::default(),
                reason: SelectionReason::NotSelected,
                amount: dec!(1),
                standard_uuid: "std-f12".to_string(),
            });
        }
        let mut v_hmnn = make_test_voucher("hmnn-1", "std-f12", "1.00", Some(&alice.user_id));
        v_hmnn.layer2_anchor = Some(params.anchor_id());
        wallet.add_voucher_instance(
            "hmnn-1".to_string(),
            v_hmnn,
            crate::wallet::instance::VoucherStatus::Active,
        );
        ranked.push(RankedVoucher {
            local_instance_id: "hmnn-1".to_string(),
            score: 1000,
            breakdown: ScoreBreakdown::default(),
            reason: SelectionReason::NotSelected,
            amount: dec!(1),
            standard_uuid: "std-f12".to_string(),
        });

        let target = Decimal::from(max_v + 1);
        let err = select_ranked_vouchers(&wallet, ranked, target, None).unwrap_err();
        assert!(
            matches!(
                err,
                crate::error::VoucherCoreError::BundleCapacityExceeded { .. }
            ),
            "expected BundleCapacityExceeded, got {err:?}"
        );
    }
}
