use crate::error::{ValidationError, VoucherCoreError};
use crate::models::voucher::{Transaction, Voucher};
use crate::models::voucher_standard_definition::{PrivacyMode, VoucherStandardDefinition};
use crate::services::crypto::{get_hash, get_hash_from_slices};
use crate::services::utils::to_canonical_json;
use ed25519_dalek::Signature;
use rust_decimal::Decimal;

const MAX_DECIMAL_MANTISSA_U128: u128 = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF;

/// Parses a strictly canonical ASCII decimal amount string (`[0-9]+(\.[0-9]+)?`)
/// without underscores, signs, whitespace, leading/trailing dots, or silent rounding (`#17`).
pub fn parse_canonical_decimal_amount(s: &str) -> Result<Decimal, crate::error::VoucherCoreError> {
    if s.is_empty() || s.starts_with('.') || s.ends_with('.') {
        return Err(crate::error::VoucherCoreError::AmountConversion(format!(
            "Non-canonical decimal amount string '{}'",
            s
        )));
    }
    let mut seen_dot = false;
    for b in s.bytes() {
        match b {
            b'0'..=b'9' => {}
            b'.' if !seen_dot => seen_dot = true,
            _ => {
                return Err(crate::error::VoucherCoreError::AmountConversion(format!(
                    "Non-canonical decimal amount string '{}'",
                    s
                )));
            }
        }
    }
    Decimal::from_str_exact(s)
        .map_err(|e| crate::error::VoucherCoreError::AmountConversion(e.to_string()))
}

/// Checks whether a non-negative `Decimal` fits exactly inside 96-bit `rust_decimal` precision
/// when represented at `allowed_decimal_places` (preventing `format!("{:.dp}")` self-brick and
/// silent rounding on mixed-scale arithmetic).
fn decimal_fits_at_scale(val: Decimal, allowed_decimal_places: u32) -> bool {
    if val.is_sign_negative() {
        return false;
    }
    let norm = val.normalize();
    if norm.scale() > allowed_decimal_places {
        return false;
    }
    let shift = allowed_decimal_places - norm.scale();
    10u128
        .checked_pow(shift)
        .and_then(|p| u128::try_from(norm.mantissa()).ok()?.checked_mul(p))
        .is_some_and(|m| m <= MAX_DECIMAL_MANTISSA_U128)
}

/// Parses a canonical non-negative decimal amount string and enforces both precision
/// (`<= allowed_decimal_places`) and exact 96-bit fit at `allowed_decimal_places` (`#1`).
pub fn parse_and_validate_standard_amount(
    s: &str,
    allowed_decimal_places: u32,
) -> Result<Decimal, crate::error::VoucherCoreError> {
    let val = parse_canonical_decimal_amount(s)?;
    let norm = val.normalize();
    if norm.scale() > allowed_decimal_places {
        return Err(crate::error::VoucherCoreError::AmountPrecisionExceeded {
            allowed: allowed_decimal_places,
            found: norm.scale(),
        });
    }
    if !decimal_fits_at_scale(val, allowed_decimal_places) {
        return Err(crate::error::VoucherCoreError::AmountConversion(format!(
            "Decimal amount '{}' overflows 96-bit precision at {} decimal places",
            s, allowed_decimal_places
        )));
    }
    Ok(val)
}

/// Formats a non-negative `Decimal` at `allowed_decimal_places`, guaranteeing exact
/// roundtrip parseability under `parse_and_validate_standard_amount` (`#1`).
pub fn format_exact_decimal_amount(
    val: Decimal,
    allowed_decimal_places: u32,
) -> Result<String, crate::error::VoucherCoreError> {
    if val.is_sign_negative() {
        return Err(crate::error::VoucherCoreError::AmountConversion(
            "Negative decimal amount cannot be formatted".to_string(),
        ));
    }
    let norm = val.normalize();
    if norm.scale() > allowed_decimal_places {
        return Err(crate::error::VoucherCoreError::AmountPrecisionExceeded {
            allowed: allowed_decimal_places,
            found: norm.scale(),
        });
    }
    if !decimal_fits_at_scale(norm, allowed_decimal_places) {
        return Err(crate::error::VoucherCoreError::AmountConversion(format!(
            "Decimal amount '{}' overflows 96-bit precision at {} decimal places",
            norm, allowed_decimal_places
        )));
    }
    Ok(format!("{:.1$}", norm, allowed_decimal_places as usize))
}

fn build_exact_nonneg_decimal(
    mantissa: u128,
    min_scale: u32,
    desired_scale: u32,
) -> Option<Decimal> {
    if mantissa > MAX_DECIMAL_MANTISSA_U128 {
        return None;
    }
    if desired_scale > min_scale
        && let Some(scaled) = 10u128
            .checked_pow(desired_scale - min_scale)
            .and_then(|p| mantissa.checked_mul(p))
            .filter(|&m| m <= MAX_DECIMAL_MANTISSA_U128)
        && let Ok(d) =
            Decimal::try_from_i128_with_scale(i128::try_from(scaled).ok()?, desired_scale)
    {
        return Some(d);
    }
    Decimal::try_from_i128_with_scale(i128::try_from(mantissa).ok()?, min_scale).ok()
}

/// Exact non-negative `Decimal` addition without `rust_decimal`'s silent mixed-scale rounding (`#1`).
/// Normalizes both operands first so trailing zeros (e.g. `0.000000000`) never cause false overflows,
/// while preserving `max(a.scale(), b.scale())` whenever the result still fits in 96 bits.
pub fn exact_add_nonneg_decimal(a: Decimal, b: Decimal) -> Option<Decimal> {
    if a.is_sign_negative() || b.is_sign_negative() {
        return None;
    }
    let desired_scale = a.scale().max(b.scale());
    let a = a.normalize();
    let b = b.normalize();
    let s = a.scale().max(b.scale());
    let pow_a = 10u128.checked_pow(s - a.scale())?;
    let pow_b = 10u128.checked_pow(s - b.scale())?;
    let ma = u128::try_from(a.mantissa()).ok()?.checked_mul(pow_a)?;
    let mb = u128::try_from(b.mantissa()).ok()?.checked_mul(pow_b)?;
    let sum = ma.checked_add(mb)?;
    build_exact_nonneg_decimal(sum, s, desired_scale)
}

/// Exact non-negative `Decimal` subtraction (`a - b`, requiring `a >= b >= 0`) without
/// `rust_decimal`'s silent mixed-scale rounding (`#1`).
pub fn exact_sub_nonneg_decimal(a: Decimal, b: Decimal) -> Option<Decimal> {
    if a.is_sign_negative() || b.is_sign_negative() {
        return None;
    }
    let desired_scale = a.scale().max(b.scale());
    let a = a.normalize();
    let b = b.normalize();
    let s = a.scale().max(b.scale());
    let pow_a = 10u128.checked_pow(s - a.scale())?;
    let pow_b = 10u128.checked_pow(s - b.scale())?;
    let ma = u128::try_from(a.mantissa()).ok()?.checked_mul(pow_a)?;
    let mb = u128::try_from(b.mantissa()).ok()?.checked_mul(pow_b)?;
    let diff = ma.checked_sub(mb)?;
    build_exact_nonneg_decimal(diff, s, desired_scale)
}

/// SECURITY (AUDIT-W4-INT-502): parses an RFC 3339 timestamp into an instant
/// for ordering comparisons. Chain time-ordering invariants must hold on
/// parsed INSTANTS, not on raw strings: RFC 3339 allows arbitrary UTC
/// offsets, so lexicographic string comparison does not imply chronological
/// order (e.g. `"2026-01-02T00:00:00Z"` vs `"2026-01-01T23:59:59-14:00"`).
/// Unparseable timestamps are rejected fail-closed.
pub(crate) fn parse_rfc3339_instant(
    timestamp: &str,
    entity: &str,
    id: &str,
) -> Result<chrono::DateTime<chrono::FixedOffset>, VoucherCoreError> {
    chrono::DateTime::parse_from_rfc3339(timestamp).map_err(|_| {
        ValidationError::InvalidTimeOrder {
            entity: entity.to_string(),
            id: id.to_string(),
            time1: timestamp.to_string(),
            time2: "unparseable RFC 3339 timestamp".to_string(),
        }
        .into()
    })
}

pub fn validate_privacy_mode(
    voucher: &Voucher,
    mode: &PrivacyMode,
) -> Result<(), VoucherCoreError> {
    for (i, tx) in voucher.transactions.iter().enumerate() {
        if i == 0 {
            if tx.sender_id.is_none() {
                return Err(ValidationError::InvalidTransaction(
                    "Init transaction must always have a sender_id (creator).".to_string(),
                )
                .into());
            }
            continue;
        }

        if tx.recipient_id.trim() != tx.recipient_id {
            return Err(ValidationError::InvalidTransaction(
                format!("Transaction {} has recipient_id with leading/trailing whitespace (obfuscation attempt).", tx.t_id)
            ).into());
        }

        match mode {
            PrivacyMode::Public => {
                match &tx.sender_id {
                    None => {
                        return Err(ValidationError::PrivacyModeViolation {
                            t_id: tx.t_id.clone(),
                            reason: "Missing sender_id in 'public' mode.".to_string(),
                        }
                        .into());
                    }
                    Some(id) if id == crate::models::voucher::ANONYMOUS_ID => {
                        return Err(ValidationError::PrivacyModeViolation {
                            t_id: tx.t_id.clone(),
                            reason: "Explicit anonymous sender_id in 'public' mode.".to_string(),
                        }
                        .into());
                    }
                    Some(id) => {
                        crate::services::crypto::ValidatedUserId::parse_exact(id).map_err(|e| {
                            ValidationError::InvalidTransaction(format!(
                                "Transaction {} has invalid public sender_id '{}': {}",
                                tx.t_id, id, e
                            ))
                        })?;
                    }
                }
                if tx.recipient_id == crate::models::voucher::ANONYMOUS_ID {
                    return Err(ValidationError::PrivacyModeViolation {
                        t_id: tx.t_id.clone(),
                        reason: "Anonymous recipient_id in 'public' mode.".to_string(),
                    }
                    .into());
                }
                crate::services::crypto::ValidatedUserId::parse_exact(&tx.recipient_id).map_err(
                    |e| {
                        ValidationError::InvalidTransaction(format!(
                            "Transaction {} has invalid recipient_id '{}' in 'public' mode: {}",
                            tx.t_id, tx.recipient_id, e
                        ))
                    },
                )?;
            }
            PrivacyMode::Stealth => {
                if tx.sender_id.is_some() {
                    return Err(ValidationError::PrivacyModeViolation {
                        t_id: tx.t_id.clone(),
                        reason: "Explicit sender_id in 'stealth' mode.".to_string(),
                    }
                    .into());
                }
                if tx.sender_identity_signature.is_some() {
                    return Err(ValidationError::PrivateSignatureLeak {
                        t_id: tx.t_id.clone(),
                    }
                    .into());
                }
                if tx.recipient_id != crate::models::voucher::ANONYMOUS_ID {
                    return Err(ValidationError::PrivacyModeViolation {
                        t_id: tx.t_id.clone(),
                        reason: format!(
                            "Non-anonymous recipient_id ('{}') in 'stealth' mode. DIDs are strictly forbidden.",
                            tx.recipient_id
                        ),
                    }.into());
                }
            }
            PrivacyMode::Flexible => {
                if tx.recipient_id.contains(':') || tx.recipient_id.contains('@') {
                    return Err(ValidationError::PrivacyModeViolation {
                        t_id: tx.t_id.clone(),
                        reason: format!(
                            "Identity leak detected: recipient_id ('{}') contains DID markers in 'flexible' mode.",
                            tx.recipient_id
                        ),
                    }.into());
                }
                if tx.recipient_id != crate::models::voucher::ANONYMOUS_ID {
                    return Err(ValidationError::PrivacyModeViolation {
                        t_id: tx.t_id.clone(),
                        reason: format!(
                            "Non-anonymous recipient_id ('{}') in 'flexible' mode.",
                            tx.recipient_id
                        ),
                    }
                    .into());
                }
                match &tx.sender_id {
                    None => {}
                    Some(id) if id == crate::models::voucher::ANONYMOUS_ID => {
                        return Err(ValidationError::PrivacyModeViolation {
                            t_id: tx.t_id.clone(),
                            reason: "Explicit anonymous sender_id in 'flexible' mode.".to_string(),
                        }
                        .into());
                    }
                    Some(id) => {
                        crate::services::crypto::ValidatedUserId::parse_exact(id).map_err(|e| {
                            ValidationError::InvalidTransaction(format!(
                                "Transaction {} has invalid sender_id '{}' in 'flexible' mode: {}",
                                tx.t_id, id, e
                            ))
                        })?;
                    }
                }
                if tx.sender_id.is_none() && tx.sender_identity_signature.is_some() {
                    return Err(ValidationError::FlexibleModeIdentityInconsistency {
                        t_id: tx.t_id.clone(),
                    }
                    .into());
                }
            }
        }
    }
    Ok(())
}

/// Checks whether `valid_until` satisfies `tx_time + min_duration_str`.
///
/// Returns `Ok(Some(min_required_rfc3339))` if `valid_until < tx_time + min_duration_str`,
/// `Ok(None)` if satisfied or `min_duration_str` is empty.
pub(crate) fn check_min_issuance_validity(
    tx_time: &str,
    tx_id: &str,
    valid_until: &str,
    creation_date: &str,
    min_duration_str: &str,
) -> Result<Option<String>, VoucherCoreError> {
    if min_duration_str.is_empty() {
        return Ok(None);
    }
    let tx_time_dt =
        parse_rfc3339_instant(tx_time, "Transaction", tx_id)?.with_timezone(&chrono::Utc);
    let min_required_dt =
        crate::services::utils::add_iso8601_duration(tx_time_dt, min_duration_str)?;
    let valid_until_dt = chrono::DateTime::parse_from_rfc3339(valid_until)
        .map_err(|_| ValidationError::InvalidDateLogic {
            creation: creation_date.to_string(),
            valid_until: valid_until.to_string(),
        })?
        .with_timezone(&chrono::Utc);
    if valid_until_dt < min_required_dt {
        Ok(Some(min_required_dt.to_rfc3339()))
    } else {
        Ok(None)
    }
}

fn parse_tx_amount_with_negative_error(s: &str) -> Result<Decimal, crate::error::VoucherCoreError> {
    if let Some(unsigned) = s.strip_prefix('-')
        && parse_canonical_decimal_amount(unsigned).is_ok()
    {
        return Err(ValidationError::NegativeOrZeroAmount {
            amount: s.to_string(),
        }
        .into());
    }
    parse_canonical_decimal_amount(s)
}

pub fn verify_transactions(
    voucher: &Voucher,
    standard: &VoucherStandardDefinition,
) -> Result<(), VoucherCoreError> {
    if voucher.transactions.is_empty() {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction("Transaction list is empty.".to_string()),
        ));
    }

    if voucher.hop_depth() > crate::models::voucher::MAX_PATH_DEPTH {
        return Err(ValidationError::HopLimitExceeded {
            depth: voucher.hop_depth(),
            max: crate::models::voucher::MAX_PATH_DEPTH,
        }
        .into());
    }

    let allowed_decimal_places = standard.immutable.features.amount_decimal_places as u32;

    for (i, tx) in voucher.transactions.iter().enumerate() {
        let amt = parse_tx_amount_with_negative_error(&tx.amount)?;
        let amt_scale = amt.normalize().scale();
        if amt_scale > allowed_decimal_places {
            return Err(ValidationError::InvalidAmountPrecision {
                path: if tx.t_type == "init" {
                    "nominal_value.amount".to_string()
                } else {
                    format!("transactions[{}].amount", i)
                },
                max_places: allowed_decimal_places as u8,
                found: amt_scale,
            }
            .into());
        }
        if let Some(rem) = &tx.sender_remaining_amount {
            let rem_amt = parse_tx_amount_with_negative_error(rem)?;
            let rem_scale = rem_amt.normalize().scale();
            if rem_scale > allowed_decimal_places {
                return Err(ValidationError::InvalidAmountPrecision {
                    path: format!("transactions[{}].sender_remaining_amount", i),
                    max_places: allowed_decimal_places as u8,
                    found: rem_scale,
                }
                .into());
            }
        }
    }

    let init_tx = voucher.transactions.first().ok_or_else(|| {
        VoucherCoreError::Validation(ValidationError::InvalidTransaction(
            "Transaction list is empty.".to_string(),
        ))
    })?;
    let layer2_voucher_id = crate::services::l2_gateway::extract_layer2_voucher_id(voucher)?;

    verify_transaction_basics(init_tx, voucher, true)?;
    verify_transaction_integrity_and_signature(
        init_tx,
        &layer2_voucher_id,
        voucher.non_redeemable_test_voucher,
    )?;
    verify_transaction_output_anchors(init_tx)?;

    let mut last_tx_id = init_tx.t_id.clone();
    let mut last_tx_time = init_tx.t_time.clone();

    let valid_until_dt = chrono::DateTime::parse_from_rfc3339(&voucher.valid_until)
        .map_err(|_| ValidationError::InvalidDateLogic {
            creation: voucher.creation_date.clone(),
            valid_until: voucher.valid_until.clone(),
        })?
        .with_timezone(&chrono::Utc);
    let courtesy_deadline_dt = voucher.courtesy_redeem_deadline();

    let mut valid_previous_outputs = vec![parse_canonical_decimal_amount(&init_tx.amount)?];
    let mut redeem_depth: Option<usize> = None;
    let mut split_count: usize = 0;

    for (i, tx) in voucher.transactions.iter().enumerate().skip(1) {
        let prev_tx = &voucher.transactions[i - 1];

        let tx_time_dt =
            parse_rfc3339_instant(&tx.t_time, "Transaction", &tx.t_id)?.with_timezone(&chrono::Utc);
        let tx_expired = if tx.t_type == "redeem" {
            courtesy_deadline_dt.is_none_or(|dl| tx_time_dt >= dl)
        } else {
            tx_time_dt >= valid_until_dt
        };
        if tx_expired {
            return Err(ValidationError::VoucherExpired {
                valid_until: voucher.valid_until.clone(),
                tx_time: tx.t_time.clone(),
            }
            .into());
        }

        if let Some(r_depth) = redeem_depth {
            return Err(ValidationError::TransactionAfterRedeemForbidden {
                depth: i,
                redeem_depth: r_depth,
            }
            .into());
        }
        if tx.t_type == "redeem" || tx.t_type == "claim" {
            redeem_depth = Some(i);
        }

        if i == crate::models::voucher::MAX_PATH_DEPTH
            && !matches!(tx.t_type.as_str(), "redeem" | "claim")
        {
            return Err(ValidationError::HopLimitExceeded {
                depth: i,
                max: crate::models::voucher::MAX_PATH_DEPTH,
            }
            .into());
        }

        let is_to_creator = voucher.is_to_creator(&tx.recipient_id);

        if is_to_creator && matches!(tx.t_type.as_str(), "transfer" | "split") {
            if i + 1 >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD {
                return Err(ValidationError::RedeemRequiredInConsolidationZone {
                    depth: i,
                    threshold: crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD,
                }
                .into());
            }

            if let Some(min_required) = check_min_issuance_validity(
                &tx.t_time,
                &tx.t_id,
                &voucher.valid_until,
                &voucher.creation_date,
                &standard
                    .immutable
                    .issuance
                    .issuance_minimum_validity_duration,
            )? {
                return Err(ValidationError::RedeemRequiredForExpiredIssuance {
                    valid_until: voucher.valid_until.clone(),
                    min_required,
                }
                .into());
            }
        }

        if i >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD
            && tx
                .sender_id
                .as_deref()
                .is_some_and(|sid| voucher.is_to_creator(sid))
        {
            // DESIGN INTENT (not a vulnerability): Prior stealth-hop identities remain hidden (`None`)
            // to downstream verifiers (`#1b`): authenticity is enforced via per-hop SST V5 Sigma proofs
            // (`HMC_TX_AUTH_V5`), while immediate 1-hop sender identity is authenticated by the receiver
            // over the decrypted envelope/channel and logged locally for offline forensics.
            return Err(ValidationError::IssuerRecirculationForbidden {
                depth: i,
                threshold: crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD,
            }
            .into());
        }

        if tx.t_type == "split" {
            if i >= crate::models::voucher::SPLIT_CONSOLIDATION_DEPTH_THRESHOLD {
                return Err(ValidationError::SplitForbiddenInConsolidationZone {
                    depth: i,
                    max_split_depth: crate::models::voucher::SPLIT_CONSOLIDATION_DEPTH_THRESHOLD,
                }
                .into());
            }
            split_count += 1;
            if split_count > crate::models::voucher::MAX_SPLITS_PER_PATH {
                return Err(ValidationError::SplitLimitExceeded {
                    splits: split_count,
                    max: crate::models::voucher::MAX_SPLITS_PER_PATH,
                }
                .into());
            }
        }

        if matches!(tx.t_type.as_str(), "transfer" | "split")
            && (i == 1
                || tx
                    .sender_id
                    .as_deref()
                    .is_some_and(|sid| voucher.is_to_creator(sid)))
            && let Some(min_required) = check_min_issuance_validity(
                &tx.t_time,
                &tx.t_id,
                &voucher.valid_until,
                &voucher.creation_date,
                &standard
                    .immutable
                    .issuance
                    .issuance_minimum_validity_duration,
            )?
        {
            return Err(ValidationError::IssuanceMinimumValidityViolated {
                valid_until: voucher.valid_until.clone(),
                min_required,
            }
            .into());
        }
        if let Some(min_str) = &standard.immutable.features.min_transfer_amount {
            let min_amt = parse_canonical_decimal_amount(min_str)?;
            let amt = parse_canonical_decimal_amount(&tx.amount)?;
            if amt < min_amt {
                return Err(ValidationError::MinTransferAmountViolated {
                    amount: tx.amount.clone(),
                    min_allowed: min_str.clone(),
                }
                .into());
            }
            if tx.t_type == "split" {
                if let Some(rem) = &tx.sender_remaining_amount {
                    let rem_amt = parse_canonical_decimal_amount(rem)?;
                    if rem_amt < min_amt {
                        return Err(ValidationError::MinTransferAmountViolated {
                            amount: rem.clone(),
                            min_allowed: min_str.clone(),
                        }
                        .into());
                    }
                }
            }
        }

        verify_transaction_basics(tx, voucher, false)?;
        verify_transaction_integrity_and_signature(
            tx,
            &layer2_voucher_id,
            voucher.non_redeemable_test_voucher,
        )?;
        verify_transaction_output_anchors(tx)?;

        if tx.prev_hash != last_tx_id {
            return Err(ValidationError::InvalidTransaction(
                "Transaction chain broken: prev_hash does not match t_id of previous transaction."
                    .to_string(),
            )
            .into());
        }
        // SECURITY (AUDIT-W4-INT-502): compare parsed instants, not raw
        // RFC 3339 strings (offset confusion would defeat string ordering).
        if parse_rfc3339_instant(&tx.t_time, "Transaction", &tx.t_id)?
            <= parse_rfc3339_instant(&last_tx_time, "Transaction", &tx.t_id)?
        {
            return Err(ValidationError::InvalidTimeOrder {
                entity: "Transaction".to_string(),
                id: tx.t_id.clone(),
                time1: last_tx_time,
                time2: tx.t_time.clone(),
            }
            .into());
        }

        let current_amount = parse_canonical_decimal_amount(&tx.amount)?;
        let current_remainder = if let Some(rem) = &tx.sender_remaining_amount {
            parse_canonical_decimal_amount(rem)?
        } else {
            Decimal::ZERO
        };
        // SECURITY (HMC-SEC-04-02 / Wave-8 #1): Both amounts are attacker-controlled and
        // rust_decimal's checked_add silently rounds on mixed-scale overflow. Use exact u128
        // arithmetic so impossible sums are always rejected as InsufficientFundsInChain.
        let total_input_needed = match exact_add_nonneg_decimal(current_amount, current_remainder) {
            Some(sum) => sum,
            None => {
                return Err(ValidationError::InsufficientFundsInChain {
                    user_id: tx
                        .sender_id
                        .clone()
                        .unwrap_or_else(|| crate::models::voucher::ANONYMOUS_ID.to_string()),
                    needed: format!(
                        "overflow (amount {} + remaining {})",
                        current_amount, current_remainder
                    ),
                    available: valid_previous_outputs
                        .iter()
                        .map(|d| d.to_string())
                        .collect::<Vec<_>>()
                        .join(" or "),
                }
                .into());
            }
        };

        let mut match_found = false;
        for valid_out in &valid_previous_outputs {
            if total_input_needed.normalize() == valid_out.normalize() {
                match_found = true;
                break;
            }
        }

        if !match_found {
            return Err(ValidationError::InsufficientFundsInChain {
                user_id: tx
                    .sender_id
                    .clone()
                    .unwrap_or_else(|| crate::models::voucher::ANONYMOUS_ID.to_string()),
                needed: total_input_needed.to_string(),
                available: valid_previous_outputs
                    .iter()
                    .map(|d| d.to_string())
                    .collect::<Vec<_>>()
                    .join(" or "),
            }
            .into());
        }

        valid_previous_outputs.clear();
        valid_previous_outputs.push(current_amount);
        if let Some(rem) = &tx.sender_remaining_amount {
            valid_previous_outputs.push(parse_canonical_decimal_amount(rem)?);
        }

        if let Some(revealed_pub) = &tx.sender_ephemeral_pub {
            let pub_bytes =
                crate::services::crypto::decode_bs58_fixed::<32>(revealed_pub, "revealed_pub")?;
            let hash_pub = get_hash(pub_bytes);
            let (correct_anchor, expected_commit_anchor, owner) =
                if prev_tx.receiver_ephemeral_pub_hash.as_ref() == Some(&hash_pub) {
                    (
                        prev_tx.receiver_ephemeral_pub_hash.as_ref(),
                        prev_tx.receiver_commitment_hash.as_ref(),
                        Some(prev_tx.recipient_id.as_str()),
                    )
                } else if prev_tx.change_ephemeral_pub_hash.as_ref() == Some(&hash_pub) {
                    (
                        prev_tx.change_ephemeral_pub_hash.as_ref(),
                        prev_tx.change_commitment_hash.as_ref(),
                        prev_tx.sender_id.as_deref(),
                    )
                } else {
                    (None, None, None)
                };
            if let (Some(owner), Some(sender)) = (owner, tx.sender_id.as_deref()) {
                if owner != crate::models::voucher::ANONYMOUS_ID {
                    let _ = crate::services::crypto::get_pubkey_from_user_id(sender)?;
                    if owner != sender {
                        return Err(ValidationError::InvalidTransaction(
                            "Public sender differs from the spent output owner".into(),
                        )
                        .into());
                    }
                }
            }

            if correct_anchor.is_none() {
                return Err(ValidationError::InvalidTransaction(
                    "P2PKH chain broken: sender_ephemeral_pub does not match any previous anchor."
                        .to_string(),
                )
                .into());
            }

            // SST V5: EVERY spend hop (1..=k) MUST carry a valid Pedersen-VRF Sigma proof
            // and open to the spent output's Pedersen commitment C hash.
            let trap = tx
                .trap_data
                .as_ref()
                .ok_or_else(|| ValidationError::InvalidSstProof {
                    t_id: tx.t_id.clone(),
                    reason: "Spend transaction missing required SST V5 trap_data".to_string(),
                })?;

            if trap.ds_tag.contains(':')
                || trap.ds_tag.contains('@')
                || trap.commitment_c.contains(':')
                || trap.commitment_c.contains('@')
                || trap.trap_p.contains(':')
                || trap.trap_p.contains('@')
                || trap.sigma_c.contains(':')
                || trap.sigma_c.contains('@')
                || trap.sigma_z_x.contains(':')
                || trap.sigma_z_x.contains('@')
                || trap.sigma_z_h.contains(':')
                || trap.sigma_z_h.contains('@')
            {
                return Err(ValidationError::InvalidSstProof {
                    t_id: tx.t_id.clone(),
                    reason: "Forbidden DID markers in SST V5 trap_data".to_string(),
                }
                .into());
            }

            let _ = crate::services::crypto::decode_bs58_fixed::<32>(&trap.ds_tag, "ds_tag")?;

            let expected_ds_tag = crate::services::crypto::get_ds_tag(&tx.prev_hash, revealed_pub)?;
            if trap.ds_tag != expected_ds_tag {
                return Err(VoucherCoreError::Crypto(format!(
                    "Trap DS-Tag does not match expected input (Context Mismatch/Replay). Expected: {}, Found: {}",
                    expected_ds_tag, trap.ds_tag
                )));
            }

            let c_point =
                crate::services::trap_manager::parse_point_bs58(&trap.commitment_c, "commitment_c")
                    .map_err(|e| ValidationError::InvalidSstProof {
                        t_id: tx.t_id.clone(),
                        reason: e.to_string(),
                    })?;
            let actual_commit_hash = get_hash(c_point.compress().as_bytes());
            let expected_commit_hash =
                expected_commit_anchor.ok_or_else(|| ValidationError::CommitmentHashMismatch {
                    t_id: tx.t_id.clone(),
                    reason: "Spent parent output lacks Pedersen commitment hash anchor".to_string(),
                })?;
            if &actual_commit_hash != expected_commit_hash {
                return Err(ValidationError::CommitmentHashMismatch {
                    t_id: tx.t_id.clone(),
                    reason: format!(
                        "Commitment hash mismatch: expected {}, got {}",
                        expected_commit_hash, actual_commit_hash
                    ),
                }
                .into());
            }

            let guard_hash =
                crate::services::l2_gateway::privacy_guard_commitment(tx.privacy_guard.as_deref());
            crate::services::trap_manager::verify_sst_v5_proof(
                trap,
                &pub_bytes,
                &trap.ds_tag,
                &tx.t_id,
                &guard_hash,
            )?;
        } else {
            return Err(ValidationError::InvalidTransaction(
                "Missing sender_ephemeral_pub on spend transaction".to_string(),
            )
            .into());
        }

        let sender_balance_before_tx = {
            let my_revealed_pub_hash = if let Some(k) = &tx.sender_ephemeral_pub {
                let bytes =
                    crate::services::crypto::decode_bs58_fixed::<32>(k, "sender_ephemeral_pub")?;
                get_hash(bytes)
            } else {
                "".to_string()
            };

            if Some(&my_revealed_pub_hash) == prev_tx.receiver_ephemeral_pub_hash.as_ref() {
                parse_canonical_decimal_amount(&prev_tx.amount)?
            } else if Some(&my_revealed_pub_hash) == prev_tx.change_ephemeral_pub_hash.as_ref() {
                parse_canonical_decimal_amount(
                    prev_tx.sender_remaining_amount.as_deref().unwrap_or("0"),
                )?
            } else {
                Decimal::ZERO
            }
        };

        let amount_to_send = parse_canonical_decimal_amount(&tx.amount)?;
        if sender_balance_before_tx < amount_to_send {
            return Err(ValidationError::InsufficientFundsInChain {
                user_id: tx.sender_id.clone().unwrap_or("anonymous".to_string()),
                needed: amount_to_send.to_string(),
                available: sender_balance_before_tx.to_string(),
            }
            .into());
        }

        if (tx.t_type == "transfer" || tx.t_type == "redeem" || tx.t_type == "claim")
            && sender_balance_before_tx != amount_to_send
        {
            return Err(ValidationError::FullTransferAmountMismatch {
                expected: sender_balance_before_tx.to_string(),
                found: amount_to_send.to_string(),
            }
            .into());
        }

        if (tx.t_type == "transfer" || tx.t_type == "redeem" || tx.t_type == "claim")
            && tx.sender_remaining_amount.is_some()
        {
            return Err(ValidationError::InvalidTransaction(format!(
                "A '{}' transaction must not have a sender_remaining_amount.",
                tx.t_type
            ))
            .into());
        }

        if tx.t_type == "split" {
            // SECURITY (HMSEC-SA04-05): Split-Anchor Separation invariant.
            // The receiver output and the change output must be committed to
            // two DIFFERENT keys. A split with identical anchors is fully
            // self-consistent and would otherwise pass every signature and
            // conservation check, but it places BOTH branches under the
            // control of a single key: whoever holds that key can spend the
            // recipient branch before the honest recipient, framing them as
            // a double-spender, and transfer/change fingerprints become
            // trivially linkable. No legitimate creation path can produce
            // this state (recipient seed is randomly generated, the change
            // seed is deterministically derived from the sender's permanent
            // key via HKDF).
            if tx.receiver_ephemeral_pub_hash.is_some()
                && tx.receiver_ephemeral_pub_hash == tx.change_ephemeral_pub_hash
            {
                return Err(ValidationError::InvalidTransaction(
                    "Split transaction must commit DISTINCT anchors for the receiver and change outputs (anchor overlap detected).".to_string(),
                )
                .into());
            }

            let remaining_amount = match tx.sender_remaining_amount.as_deref() {
                Some(rem_str) => parse_canonical_decimal_amount(rem_str)?,
                None => {
                    return Err(ValidationError::InvalidTransaction(
                        "Split transaction must have a sender_remaining_amount.".to_string(),
                    )
                    .into());
                }
            };

            // SECURITY (HMC-SEC-04-02 / Wave-8 #1): Exact u128 addition prevents
            // rust_decimal mixed-scale silent rounding from bypassing split conservation.
            let split_total = match exact_add_nonneg_decimal(amount_to_send, remaining_amount) {
                Some(sum) => sum,
                None => {
                    return Err(ValidationError::InvalidTransaction(format!(
                        "Impossible split: sent amount ({}) plus remaining amount ({}) overflows the maximum representable value.",
                        amount_to_send, remaining_amount
                    ))
                    .into());
                }
            };

            if sender_balance_before_tx != split_total {
                return Err(ValidationError::InvalidTransaction(format!(
                    "Invalid split balance: previous balance ({}) does not equal sent amount ({}) + remaining amount ({}).",
                    sender_balance_before_tx, amount_to_send, remaining_amount
                )).into());
            }
        }

        last_tx_id = tx.t_id.clone();
        last_tx_time = tx.t_time.clone();
    }

    Ok(())
}

pub fn verify_transaction_basics(
    tx: &Transaction,
    voucher: &Voucher,
    is_init: bool,
) -> Result<(), VoucherCoreError> {
    if is_init {
        if tx.t_type != "init" {
            return Err(ValidationError::InvalidTransaction(
                "First transaction must be of type 'init'.".to_string(),
            )
            .into());
        }
        if voucher.voucher_nonce.len() > 64 {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction("Invalid voucher_nonce format".to_string()),
            ));
        }
        if voucher.voucher_id.len() > 64 {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction("Invalid voucher_id format".to_string()),
            ));
        }
        let nonce_bytes = bs58::decode(&voucher.voucher_nonce)
            .into_vec()
            .map_err(|_| {
                VoucherCoreError::Validation(ValidationError::InvalidTransaction(
                    "Invalid voucher_nonce format".to_string(),
                ))
            })?;
        let voucher_id_bytes = bs58::decode(&voucher.voucher_id).into_vec().map_err(|_| {
            VoucherCoreError::Validation(ValidationError::InvalidTransaction(
                "Invalid voucher_id format".to_string(),
            ))
        })?;
        let expected_prev_hash = get_hash_from_slices(&[&voucher_id_bytes, &nonce_bytes]);
        if tx.prev_hash != expected_prev_hash {
            return Err(ValidationError::InvalidTransaction(
                "Initial transaction has invalid prev_hash.".to_string(),
            )
            .into());
        }
        // SST V5: Genesis ('init') must not carry trap_data, and must bind (E_0, C_0) via genesis_blinding_scalar h_0.
        if tx.trap_data.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "Initial ('init') transaction must not carry trap_data.".to_string(),
            )
            .into());
        }
        // SECURITY (AUDIT-W4-INT-501): issuer attribution is MANDATORY for issuance.
        let creator_id = voucher.creator_profile.id.as_deref().ok_or_else(|| {
            ValidationError::BusinessRuleViolated(
                "Initial transaction has no attributed creator (creator_profile.id is \
                 missing); unattributed issuance is rejected."
                    .to_string(),
            )
        })?;
        if Some(creator_id) != tx.sender_id.as_deref() || creator_id != tx.recipient_id {
            return Err(ValidationError::InitPartyMismatch {
                expected: creator_id.to_string(),
                found: tx.sender_id.clone().unwrap_or_default(),
            }
            .into());
        }

        let h0_str = tx.genesis_blinding_scalar.as_deref().ok_or_else(|| {
            ValidationError::InvalidGenesisBlindingScalar {
                t_id: tx.t_id.clone(),
                reason: "Initial ('init') transaction missing genesis_blinding_scalar h_0"
                    .to_string(),
            }
        })?;
        let h0 =
            crate::services::trap_manager::parse_scalar_bs58(h0_str, "genesis_blinding_scalar")
                .map_err(|e| ValidationError::InvalidGenesisBlindingScalar {
                    t_id: tx.t_id.clone(),
                    reason: e.to_string(),
                })?;
        if h0 == curve25519_dalek::scalar::Scalar::ZERO {
            return Err(ValidationError::InvalidGenesisBlindingScalar {
                t_id: tx.t_id.clone(),
                reason: "genesis_blinding_scalar h_0 must be non-zero".to_string(),
            }
            .into());
        }
        let creator_pk = crate::services::crypto::ValidatedUserId::parse_exact(creator_id)?
            .public_key()
            .to_owned();
        let x_creator = crate::services::crypto::ed25519_pk_to_curve_point(&creator_pk)?;
        let e_0 = x_creator + curve25519_dalek::constants::ED25519_BASEPOINT_POINT * h0;
        let c_0 = x_creator + crate::services::trap_manager::pedersen_generator_b() * h0;
        if curve25519_dalek::traits::IsIdentity::is_identity(&e_0)
            || !e_0.is_torsion_free()
            || curve25519_dalek::traits::IsIdentity::is_identity(&c_0)
            || !c_0.is_torsion_free()
        {
            return Err(ValidationError::InvalidGenesisBlindingScalar {
                t_id: tx.t_id.clone(),
                reason: "Derived genesis (E_0, C_0) is not a prime-order non-identity point"
                    .to_string(),
            }
            .into());
        }
        let expected_e0_hash = get_hash(e_0.compress().as_bytes());
        let expected_c0_hash = get_hash(c_0.compress().as_bytes());
        if tx.receiver_ephemeral_pub_hash.as_deref() != Some(expected_e0_hash.as_str()) {
            return Err(ValidationError::InvalidGenesisBlindingScalar {
                t_id: tx.t_id.clone(),
                reason: "init receiver_ephemeral_pub_hash does not match X_Creator + h_0 * G"
                    .to_string(),
            }
            .into());
        }
        let init_commit_hash = tx.receiver_commitment_hash.as_deref().ok_or_else(|| {
            ValidationError::MissingReceiverCommitmentHash {
                t_id: tx.t_id.clone(),
            }
        })?;
        if init_commit_hash != expected_c0_hash.as_str() {
            return Err(ValidationError::InvalidGenesisBlindingScalar {
                t_id: tx.t_id.clone(),
                reason: "init receiver_commitment_hash does not match X_Creator + h_0 * B"
                    .to_string(),
            }
            .into());
        }
        let nominal_amount = parse_canonical_decimal_amount(&voucher.nominal_value.amount)?;
        let init_amount = parse_canonical_decimal_amount(&tx.amount)?;
        if init_amount.normalize() != nominal_amount.normalize() {
            return Err(ValidationError::InitAmountMismatch {
                expected: nominal_amount.to_string(),
                found: init_amount.to_string(),
            }
            .into());
        }
        // SECURITY (AUDIT-W4-INT-502 / #13): instant-based comparison; enforce init < valid_until
        // alongside creation_date <= init_t_time without wall-clock checks in chain validation.
        let init_dt = parse_rfc3339_instant(&tx.t_time, "Initial Transaction", &tx.t_id)?;
        let creation_dt =
            parse_rfc3339_instant(&voucher.creation_date, "Initial Transaction", &tx.t_id)?;
        if init_dt < creation_dt {
            return Err(ValidationError::InvalidTimeOrder {
                entity: "Initial Transaction".to_string(),
                id: tx.t_id.clone(),
                time1: voucher.creation_date.clone(),
                time2: tx.t_time.clone(),
            }
            .into());
        }
        let valid_until_dt =
            chrono::DateTime::parse_from_rfc3339(&voucher.valid_until).map_err(|_| {
                ValidationError::InvalidDateLogic {
                    creation: voucher.creation_date.clone(),
                    valid_until: voucher.valid_until.clone(),
                }
            })?;
        if init_dt >= valid_until_dt.with_timezone(&chrono::Utc) {
            return Err(ValidationError::InvalidDateLogic {
                creation: tx.t_time.clone(),
                valid_until: voucher.valid_until.clone(),
            }
            .into());
        }
        if voucher.layer2_anchor.is_some() {
            let del_str =
                tx.deletable_at
                    .as_deref()
                    .ok_or_else(|| ValidationError::InvalidDateLogic {
                        creation: String::new(),
                        valid_until: voucher.valid_until.clone(),
                    })?;
            let del_dt = chrono::DateTime::parse_from_rfc3339(del_str).map_err(|_| {
                ValidationError::InvalidDateLogic {
                    creation: del_str.to_string(),
                    valid_until: voucher.valid_until.clone(),
                }
            })?;
            let vu_dt =
                chrono::DateTime::parse_from_rfc3339(&voucher.valid_until).map_err(|_| {
                    ValidationError::InvalidDateLogic {
                        creation: del_str.to_string(),
                        valid_until: voucher.valid_until.clone(),
                    }
                })?;
            if del_dt < vu_dt {
                return Err(ValidationError::InvalidDateLogic {
                    creation: del_str.to_string(),
                    valid_until: voucher.valid_until.clone(),
                }
                .into());
            }
        }
    } else {
        if tx.t_type == "init" {
            return Err(ValidationError::InvalidTransaction(
                "Found subsequent transaction with invalid type 'init'.".to_string(),
            )
            .into());
        }
        if tx.deletable_at.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "Non-init transaction must not carry deletable_at.".to_string(),
            )
            .into());
        }
        if tx.t_type != "split"
            && tx.sender_id.is_some()
            && tx.sender_id == Some(tx.recipient_id.clone())
        {
            return Err(ValidationError::InvalidTransaction(
                "Sender and recipient cannot be the same in a non-init transaction.".to_string(),
            )
            .into());
        }
    }

    if tx.t_type == "split" {
        if tx.sender_remaining_amount.is_none() {
            return Err(ValidationError::InvalidTransaction(
                "Transaction of type 'split' must have a sender_remaining_amount.".to_string(),
            )
            .into());
        }
    } else if tx.t_type == "transfer" {
        if tx.sender_remaining_amount.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "Transaction of type 'transfer' must not have a sender_remaining_amount."
                    .to_string(),
            )
            .into());
        }
    } else if tx.t_type == "redeem" {
        if tx.sender_remaining_amount.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "Transaction of type 'redeem' must not have a sender_remaining_amount.".to_string(),
            )
            .into());
        }
        let creator_id = voucher.creator_profile.id.as_deref().ok_or_else(|| {
            ValidationError::InvalidRedeemRecipient {
                recipient: tx.recipient_id.clone(),
                creator: String::new(),
            }
        })?;
        if tx.recipient_id != crate::models::voucher::ANONYMOUS_ID && tx.recipient_id != creator_id
        {
            return Err(ValidationError::InvalidRedeemRecipient {
                recipient: tx.recipient_id.clone(),
                creator: creator_id.to_string(),
            }
            .into());
        }
    } else if tx.t_type == "claim" {
        if tx.sender_remaining_amount.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "Transaction of type 'claim' must not have a sender_remaining_amount.".to_string(),
            )
            .into());
        }
        if voucher
            .transactions
            .first()
            .is_some_and(|init| tx.prev_hash == init.t_id)
            || tx
                .sender_id
                .as_deref()
                .is_some_and(|sid| voucher.is_to_creator(sid))
        {
            return Err(ValidationError::CreatorClaimForbidden.into());
        }
        if tx
            .sender_id
            .as_deref()
            .is_some_and(|sid| sid == tx.recipient_id)
        {
            return Err(ValidationError::InvalidClaimRecipient {
                recipient: tx.recipient_id.clone(),
            }
            .into());
        }
        if !voucher.signatures.iter().any(|s| {
            crate::models::signature::KnownSignatureRole::parse(&s.role)
                .is_some_and(|r| r.allows_claim())
        }) {
            return Err(ValidationError::InvalidClaimRecipient {
                recipient: tx.recipient_id.clone(),
            }
            .into());
        }
        if tx.recipient_id != crate::models::voucher::ANONYMOUS_ID
            && !voucher.is_guarantor_user_id(&tx.recipient_id)
        {
            return Err(ValidationError::InvalidClaimRecipient {
                recipient: tx.recipient_id.clone(),
            }
            .into());
        }
    } else if is_init {
        if tx.sender_remaining_amount.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "Transaction of type 'init' must not have a sender_remaining_amount.".to_string(),
            )
            .into());
        }
    } else {
        return Err(ValidationError::InvalidTransaction(format!(
            "Unknown transaction type: {}",
            tx.t_type
        ))
        .into());
    }

    if parse_canonical_decimal_amount(&tx.amount)? <= Decimal::ZERO {
        return Err(ValidationError::NegativeOrZeroAmount {
            amount: tx.amount.clone(),
        }
        .into());
    }

    if let Some(rem) = &tx.sender_remaining_amount {
        if parse_canonical_decimal_amount(rem)? <= Decimal::ZERO {
            return Err(ValidationError::NegativeOrZeroAmount {
                amount: rem.clone(),
            }
            .into());
        }
    }

    if !is_init {
        if tx.genesis_blinding_scalar.is_some() {
            return Err(ValidationError::InvalidGenesisBlindingScalar {
                t_id: tx.t_id.clone(),
                reason: "Non-init transaction must not carry genesis_blinding_scalar".to_string(),
            }
            .into());
        }
        if tx.trap_data.is_none() {
            return Err(ValidationError::InvalidSstProof {
                t_id: tx.t_id.clone(),
                reason: "Spend transaction missing required SST V5 trap_data".to_string(),
            }
            .into());
        }
    }

    Ok(())
}

pub(super) fn verify_transaction_output_anchors(
    transaction: &Transaction,
) -> Result<(), VoucherCoreError> {
    #[cfg(feature = "test-utils")]
    if crate::is_signature_bypass_active() {
        return Ok(());
    }

    match &transaction.receiver_ephemeral_pub_hash {
        Some(hash) => {
            crate::services::crypto::decode_bs58_fixed::<32>(hash, "receiver_ephemeral_pub_hash")
                .map_err(|e| {
                ValidationError::InvalidTransaction(format!(
                    "Transaction {} has invalid receiver_ephemeral_pub_hash: {}",
                    transaction.t_id, e
                ))
            })?;
        }
        None => {
            return Err(ValidationError::InvalidTransaction(format!(
                "Transaction {} is missing required receiver_ephemeral_pub_hash anchor",
                transaction.t_id
            ))
            .into());
        }
    }

    match &transaction.receiver_commitment_hash {
        Some(hash) => {
            crate::services::crypto::decode_bs58_fixed::<32>(hash, "receiver_commitment_hash")
                .map_err(|e| ValidationError::CommitmentHashMismatch {
                    t_id: transaction.t_id.clone(),
                    reason: format!("Invalid receiver_commitment_hash: {}", e),
                })?;
        }
        None => {
            return Err(ValidationError::MissingReceiverCommitmentHash {
                t_id: transaction.t_id.clone(),
            }
            .into());
        }
    }

    match (
        &transaction.change_ephemeral_pub_hash,
        &transaction.change_commitment_hash,
    ) {
        (Some(_), None) => {
            return Err(ValidationError::ChangeCommitmentHashMismatch {
                t_id: transaction.t_id.clone(),
                reason: "change_ephemeral_pub_hash is set without change_commitment_hash"
                    .to_string(),
            }
            .into());
        }
        (None, Some(_)) => {
            return Err(ValidationError::ChangeCommitmentHashMismatch {
                t_id: transaction.t_id.clone(),
                reason: "change_commitment_hash is set without change_ephemeral_pub_hash"
                    .to_string(),
            }
            .into());
        }
        _ => {}
    }

    if transaction.t_type == "split" {
        match &transaction.change_ephemeral_pub_hash {
            Some(hash) => {
                crate::services::crypto::decode_bs58_fixed::<32>(hash, "change_ephemeral_pub_hash")
                    .map_err(|e| {
                        ValidationError::InvalidTransaction(format!(
                            "Split transaction {} has invalid change_ephemeral_pub_hash: {}",
                            transaction.t_id, e
                        ))
                    })?;
            }
            None => {
                return Err(ValidationError::InvalidTransaction(format!(
                    "Split transaction {} is missing required change_ephemeral_pub_hash anchor",
                    transaction.t_id
                ))
                .into());
            }
        }
        if let Some(ch_hash) = &transaction.change_commitment_hash {
            crate::services::crypto::decode_bs58_fixed::<32>(ch_hash, "change_commitment_hash")
                .map_err(|e| ValidationError::ChangeCommitmentHashMismatch {
                    t_id: transaction.t_id.clone(),
                    reason: format!("Invalid change_commitment_hash: {}", e),
                })?;
        }
    } else if transaction.change_ephemeral_pub_hash.is_some()
        || transaction.change_commitment_hash.is_some()
    {
        return Err(ValidationError::ChangeCommitmentHashMismatch {
            t_id: transaction.t_id.clone(),
            reason: format!(
                "Non-split transaction ('{}') must not carry change anchors",
                transaction.t_type
            ),
        }
        .into());
    }

    Ok(())
}

/// Verifies transaction ID integrity, optional `privacy_guard` non-emptiness, non-init
/// `deletable_at` absence, public-sender identity signature, and `#1a` `sender_blinding_scalar`
/// binding ($E = X_S + h \cdot G \land C = X_S + h \cdot B$ when `sender_id` is public).
/// Safe to execute without local voucher context (e.g. Gate 4 `NoLocalContext` conflict import).
pub fn verify_transaction_core_integrity(
    transaction: &Transaction,
) -> Result<(), VoucherCoreError> {
    #[cfg(feature = "test-utils")]
    if crate::is_signature_bypass_active() {
        return Ok(());
    }

    let mut tx_for_tid_calc = transaction.clone();
    tx_for_tid_calc.t_id = "".to_string();
    tx_for_tid_calc.layer2_signature = None;
    tx_for_tid_calc.sender_identity_signature = None;
    // SST V5 rule: The canonical t_id preimage EXCLUDES `trap_data` AND
    // `privacy_guard` (while binding output E/C hashes and public blinding scalars).
    tx_for_tid_calc.trap_data = None;
    tx_for_tid_calc.privacy_guard = None;

    if let Some(guard) = &transaction.privacy_guard
        && guard.is_empty()
    {
        return Err(ValidationError::InvalidTransaction(
            "Empty privacy_guard is not permitted; omit the field (None) for public transactions"
                .to_string(),
        )
        .into());
    }

    let calculated_tid = get_hash(to_canonical_json(&tx_for_tid_calc)?);
    if transaction.t_id != calculated_tid {
        return Err(ValidationError::MismatchedTransactionId {
            t_id: transaction.t_id.clone(),
        }
        .into());
    }

    if transaction.t_type != "init" && transaction.deletable_at.is_some() {
        return Err(ValidationError::InvalidTransaction(
            "Non-init transaction must not carry deletable_at.".to_string(),
        )
        .into());
    }

    if transaction.t_type == "init" {
        if transaction.sender_blinding_scalar.is_some() {
            return Err(ValidationError::InvalidTransaction(
                "init transaction must not carry sender_blinding_scalar".to_string(),
            )
            .into());
        }
    } else if let Some(sender_id) = &transaction.sender_id {
        let h_str = transaction
            .sender_blinding_scalar
            .as_deref()
            .ok_or_else(|| {
                ValidationError::InvalidTransaction(
                    "Public spend transaction missing required sender_blinding_scalar".to_string(),
                )
            })?;
        let h = crate::services::trap_manager::parse_scalar_bs58(h_str, "sender_blinding_scalar")
            .map_err(|e| ValidationError::InvalidTransaction(e.to_string()))?;
        if h == curve25519_dalek::scalar::Scalar::ZERO {
            return Err(ValidationError::InvalidTransaction(
                "sender_blinding_scalar must be non-zero".to_string(),
            )
            .into());
        }
        let validated_sender = crate::services::crypto::ValidatedUserId::parse_exact(sender_id)?;
        let x_s =
            crate::services::crypto::ed25519_pk_to_curve_point(validated_sender.public_key())?;
        let expected_e = x_s + curve25519_dalek::constants::ED25519_BASEPOINT_POINT * h;
        let expected_c = x_s + crate::services::trap_manager::pedersen_generator_b() * h;

        let e_str = transaction.sender_ephemeral_pub.as_deref().ok_or_else(|| {
            ValidationError::InvalidTransaction(
                "Public spend transaction missing sender_ephemeral_pub".to_string(),
            )
        })?;
        let e_bytes =
            crate::services::crypto::decode_bs58_fixed::<32>(e_str, "sender_ephemeral_pub")
                .map_err(|e| ValidationError::InvalidTransaction(e.to_string()))?;
        if e_bytes != expected_e.compress().to_bytes() {
            return Err(ValidationError::InvalidTransaction(
                "sender_ephemeral_pub E does not equal X_S + sender_blinding_scalar * G"
                    .to_string(),
            )
            .into());
        }
        let trap = transaction.trap_data.as_ref().ok_or_else(|| {
            ValidationError::InvalidTransaction(
                "Public spend transaction missing trap_data commitment_c".to_string(),
            )
        })?;
        let c_bytes =
            crate::services::crypto::decode_bs58_fixed::<32>(&trap.commitment_c, "commitment_c")
                .map_err(|e| ValidationError::InvalidTransaction(e.to_string()))?;
        if c_bytes != expected_c.compress().to_bytes() {
            return Err(ValidationError::InvalidTransaction(
                "trap_data.commitment_c does not equal X_S + sender_blinding_scalar * B"
                    .to_string(),
            )
            .into());
        }
    } else if transaction.sender_blinding_scalar.is_some() {
        return Err(ValidationError::InvalidTransaction(
            "Stealth spend transaction must not carry sender_blinding_scalar".to_string(),
        )
        .into());
    }

    if let Some(sender_id) = &transaction.sender_id {
        let identity_sig_enc = transaction
            .sender_identity_signature
            .as_ref()
            .ok_or_else(|| {
                ValidationError::InvalidTransaction(
                    "Missing sender_identity_signature for public sender".to_string(),
                )
            })?;

        let validated_sender = crate::services::crypto::ValidatedUserId::parse_exact(sender_id)?;
        let pub_key = validated_sender.public_key();
        let sig_bytes = crate::services::crypto::decode_bs58_fixed::<64>(
            identity_sig_enc,
            "sender_identity_signature",
        )
        .map_err(|e| ValidationError::SignatureDecodeError(e.to_string()))?;
        let signature = Signature::from_bytes(&sig_bytes);

        let t_id_raw = crate::services::crypto::decode_bs58_fixed::<32>(&transaction.t_id, "t_id")
            .map_err(|e| ValidationError::SignatureDecodeError(e.to_string()))?;
        if !crate::services::crypto::verify_ed25519_domain(
            pub_key,
            crate::services::crypto::SIG_DOMAIN_TX_SENDER,
            &t_id_raw,
            &signature,
        ) {
            return Err(ValidationError::InvalidTransaction(
                "Invalid sender_identity_signature".to_string(),
            )
            .into());
        }
    }

    Ok(())
}

pub fn verify_transaction_integrity_and_signature(
    transaction: &Transaction,
    layer2_voucher_id: &str,
    non_redeemable_test_voucher: bool,
) -> Result<(), VoucherCoreError> {
    #[cfg(feature = "test-utils")]
    if crate::is_signature_bypass_active() {
        return Ok(());
    }

    verify_transaction_core_integrity(transaction)?;

    if let Some(l2_sig) = &transaction.layer2_signature {
        if let Some(sender_ephem_pub) = &transaction.sender_ephemeral_pub {
            let ephem_pub_32 = crate::services::crypto::decode_bs58_fixed::<32>(
                sender_ephem_pub,
                "sender_ephemeral_pub",
            )
            .map_err(|e| ValidationError::SignatureDecodeError(e.to_string()))?;
            let l2_sig_bytes =
                crate::services::crypto::decode_bs58_fixed::<64>(l2_sig, "layer2_signature")
                    .map_err(|e| ValidationError::SignatureDecodeError(e.to_string()))?;

            let ephem_key =
                ed25519_dalek::VerifyingKey::from_bytes(&ephem_pub_32).map_err(|_| {
                    ValidationError::SignatureDecodeError("Invalid ephemeral pubkey bytes".into())
                })?;
            let signature = Signature::from_bytes(&l2_sig_bytes);

            let t_id_32 =
                crate::services::crypto::decode_bs58_fixed::<32>(&transaction.t_id, "t_id")
                    .map_err(|e| ValidationError::SignatureDecodeError(e.to_string()))?;

            let challenge_ds_tag = crate::services::l2_gateway::derive_challenge_tag(transaction)
                .map_err(|_| {
                ValidationError::InvalidTransaction(
                    "Missing trap_data for non-init transaction".to_string(),
                )
            })?;

            let (c_str, p_str, sc_str, zx_str, zh_str) = match &transaction.trap_data {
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
            let encrypted_timestamp =
                crate::services::conflict_manager::encrypt_transaction_timestamp(transaction)?;

            let effective_deletable_at = if transaction.t_type == "init" {
                transaction.deletable_at.as_deref()
            } else {
                None
            };
            let payload_binding = if transaction.t_type == "init" {
                crate::services::l2_gateway::TRAP_NONE_PLACEHOLDER.to_string()
            } else {
                crate::services::l2_gateway::calculate_voucher_hop_binding(
                    layer2_voucher_id,
                    &challenge_ds_tag,
                )
            };
            let payload_hash = crate::services::l2_gateway::calculate_l2_payload_hash_raw(
                &payload_binding,
                &challenge_ds_tag,
                &t_id_32,
                &ephem_pub_32,
                c_str,
                p_str,
                sc_str,
                zx_str,
                zh_str,
                encrypted_timestamp,
                effective_deletable_at,
                &crate::services::l2_gateway::privacy_guard_commitment(
                    transaction.privacy_guard.as_deref(),
                ),
                non_redeemable_test_voucher,
            );

            if ephem_key.verify_strict(&payload_hash, &signature).is_err() {
                return Err(ValidationError::InvalidTransaction(
                    "Invalid layer2_signature (Technical Proof)".to_string(),
                )
                .into());
            }
        } else {
            return Err(ValidationError::InvalidTransaction(
                "Missing sender_ephemeral_pub for L2 signature".to_string(),
            )
            .into());
        }
    } else {
        return Err(
            ValidationError::InvalidTransaction("Missing layer2_signature".to_string()).into(),
        );
    }

    Ok(())
}

#[cfg(test)]
mod block_3f_tests {
    use super::*;
    use crate::NewVoucherData;
    use crate::models::profile::{PublicProfile, TransactionBundle};
    use crate::models::voucher::{ValueDefinition, Voucher};
    use crate::services::voucher_validation::{StandardRegistry, ValidationPipeline};
    use crate::test_utils::{
        ACTORS, REGULAR_TEST_STANDARD, REGULAR_TEST_STANDARD_TOML, derive_holder_key,
    };

    fn sign_sybil_spend_with_sender(
        tx: &mut Transaction,
        voucher_id: &str,
        sybil_identity: &crate::models::profile::UserIdentity,
        eph_key: &crate::services::crypto::EphemeralKey,
        claimed_sender: &crate::models::profile::UserIdentity,
    ) {
        tx.sender_id = Some(claimed_sender.user_id.clone());
        tx.t_id = "".into();
        tx.layer2_signature = None;
        tx.sender_identity_signature = None;
        tx.trap_data = None;
        tx.privacy_guard = None;
        tx.t_id = get_hash(to_canonical_json(tx).unwrap());

        let ds_tag = crate::services::crypto::get_ds_tag(
            &tx.prev_hash,
            tx.sender_ephemeral_pub.as_deref().unwrap(),
        )
        .unwrap();
        let guard_hash = crate::services::l2_gateway::privacy_guard_commitment(None);
        let h = eph_key.blinding_scalar().unwrap();
        let e_pt = eph_key.public_point().unwrap();
        let c_pt = eph_key.commitment_point().unwrap();
        tx.trap_data = Some(
            crate::services::trap_manager::generate_sst_v5_proof(
                &sybil_identity.signing_key,
                &h,
                &e_pt,
                &c_pt,
                &ds_tag,
                &tx.t_id,
                &guard_hash,
            )
            .unwrap(),
        );
        let t_id_32 = crate::services::crypto::decode_bs58_fixed::<32>(&tx.t_id, "t_id").unwrap();
        let ephem_32 = crate::services::crypto::decode_bs58_fixed::<32>(
            tx.sender_ephemeral_pub.as_deref().unwrap(),
            "eph",
        )
        .unwrap();
        let trap = tx.trap_data.as_ref().unwrap();
        let enc_ts = crate::services::conflict_manager::encrypt_transaction_timestamp(tx).unwrap();
        let payload_hash = crate::services::l2_gateway::calculate_l2_payload_hash_raw(
            &crate::services::l2_gateway::calculate_voucher_hop_binding(voucher_id, &ds_tag),
            &ds_tag,
            &t_id_32,
            &ephem_32,
            &trap.commitment_c,
            &trap.trap_p,
            &trap.sigma_c,
            &trap.sigma_z_x,
            &trap.sigma_z_h,
            enc_ts,
            None,
            &guard_hash,
            false,
        );
        tx.layer2_signature =
            Some(bs58::encode(eph_key.sign(&payload_hash).to_bytes()).into_string());
        let id_sig = crate::services::crypto::sign_ed25519(&claimed_sender.signing_key, &t_id_32);
        tx.sender_identity_signature = Some(bs58::encode(id_sig.to_bytes()).into_string());
    }

    #[test]
    fn test_1a_public_spend_sybil_key_mismatch_rejected() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (*REGULAR_TEST_STANDARD).clone();

        let v_c = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(charlie.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "20.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &charlie.signing_key,
        )
        .unwrap();
        let c_holder = derive_holder_key(&v_c, &charlie.signing_key);
        let (v_spent, _) = Voucher::create_transaction(
            &v_c,
            &std_def,
            &charlie.user_id,
            &charlie.signing_key,
            &c_holder,
            &bob.user_id,
            "20.00",
            Some(false),
        )
        .unwrap();
        let mut sybil_tx = v_spent.transactions[1].clone();
        sign_sybil_spend_with_sender(
            &mut sybil_tx,
            &v_spent.voucher_id,
            charlie,
            &c_holder,
            alice,
        );

        let err = verify_transaction_integrity_and_signature(&sybil_tx, &v_spent.voucher_id, false)
            .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
            ),
            "#1a: Public spend whose (E,C) came from Sybil X_Charlie instead of claimed sender X_Alice MUST be rejected, got: {err:?}"
        );

        // Also assert verify_transaction_core_integrity rejects missing/zero scalar, stealth-with-scalar, and init-with-scalar.
        let (v_stealth, _) = Voucher::create_transaction(
            &v_c,
            &std_def,
            &charlie.user_id,
            &charlie.signing_key,
            &c_holder,
            &bob.user_id,
            "20.00",
            Some(true),
        )
        .unwrap();
        let mut stealth_with_scalar = v_stealth.transactions[1].clone();
        stealth_with_scalar.sender_blinding_scalar = Some("1111".into());
        assert!(matches!(
            verify_transaction_core_integrity(&stealth_with_scalar),
            Err(VoucherCoreError::Validation(
                ValidationError::MismatchedTransactionId { .. }
                    | ValidationError::InvalidTransaction(_)
            ))
        ));

        let mut init_with_scalar = v_c.transactions[0].clone();
        init_with_scalar.sender_blinding_scalar = init_with_scalar.genesis_blinding_scalar.clone();
        init_with_scalar.t_id = String::new();
        init_with_scalar.layer2_signature = None;
        init_with_scalar.sender_identity_signature = None;
        init_with_scalar.trap_data = None;
        init_with_scalar.privacy_guard = None;
        init_with_scalar.t_id = get_hash(to_canonical_json(&init_with_scalar).unwrap());
        assert!(matches!(
            verify_transaction_core_integrity(&init_with_scalar),
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(_)
            ))
        ));
    }

    #[test]
    fn test_1a_pipeline_public_bundle_rejects_mismatched_last_tx_sender_id() {
        crate::set_signature_bypass(false);
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let charlie = &ACTORS.charlie.identity;
        let (std_def, std_hash) = (*REGULAR_TEST_STANDARD).clone();

        let v_a = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "20.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let a_holder = derive_holder_key(&v_a, &alice.signing_key);
        let (mut v_spent, _) = Voucher::create_transaction(
            &v_a,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            &a_holder,
            &bob.user_id,
            "20.00",
            Some(false),
        )
        .unwrap();
        // Rebuild tx1 with privacy_guard = None (valid public tx where recipient_id is explicit)
        sign_sybil_spend_with_sender(
            &mut v_spent.transactions[1],
            &v_spent.voucher_id,
            alice,
            &a_holder,
            alice,
        );
        assert!(v_spent.transactions[1].privacy_guard.is_none());
        assert_eq!(
            v_spent.transactions[1].sender_id.as_deref(),
            Some(alice.user_id.as_str())
        );

        let mut bundle = TransactionBundle {
            schema_version: 1,
            bundle_id: "bundle-1a".into(),
            sender_id: charlie.user_id.clone(),
            recipient_id: bob.user_id.clone(),
            vouchers: vec![v_spent],
            timestamp: crate::services::utils::get_current_timestamp(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: vec![],
            quarantine_pairs: vec![],
            anchor_manifests: std::collections::BTreeMap::new(),
            genesis_tickets: vec![],
            causal_outputs: std::collections::BTreeMap::new(),
            lock_receipts: vec![],
            root_mig_sigs: std::collections::BTreeMap::new(),
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: None,
            ..Default::default()
        };
        let mut to_sign = bundle.clone();
        to_sign.sender_signature.clear();
        let digest = crate::services::crypto::get_hash(
            crate::services::utils::to_canonical_json(&to_sign).unwrap(),
        );
        bundle.sender_signature = bs58::encode(
            crate::services::crypto::sign_ed25519_domain(
                &charlie.signing_key,
                crate::services::crypto::SIG_DOMAIN_BUNDLE,
                digest.as_bytes(),
            )
            .to_bytes(),
        )
        .into_string();

        let mut map = std::collections::HashMap::new();
        map.insert(
            std_def.immutable.identity.uuid.clone(),
            REGULAR_TEST_STANDARD_TOML.clone(),
        );
        let registry = StandardRegistry::from_toml_map(&map).unwrap();
        let err =
            ValidationPipeline::validate_incoming_bundle(&bundle, bob, &registry, None, 0, false)
                .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
            ),
            "#1a: Public bundle where last_tx.sender_id != bundle.sender_id MUST be rejected, got: {err:?}"
        );
    }
}
