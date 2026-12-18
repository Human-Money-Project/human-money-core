use crate::error::{StandardDefinitionError, ValidationError, VoucherCoreError};
use crate::models::voucher::Voucher;
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::crypto::get_hash;
use crate::services::utils::to_canonical_json;

pub fn verify_standard_identity(
    voucher: &Voucher,
    standard: &VoucherStandardDefinition,
) -> Result<(), VoucherCoreError> {
    if voucher.voucher_standard.uuid != standard.immutable.identity.uuid {
        return Err(ValidationError::StandardUuidMismatch {
            expected: standard.immutable.identity.uuid.clone(),
            found: voucher.voucher_standard.uuid.clone(),
        }
        .into());
    }

    standard.validate_invariants()?;

    let expected_hash = standard.compute_logic_hash()?;

    if voucher.voucher_standard.standard_definition_hash != expected_hash {
        return Err(VoucherCoreError::Standard(
            StandardDefinitionError::StandardHashMismatch,
        ));
    }

    // AUDIT-M03-010 usage-time re-verification (defense-in-depth): the issuer
    // signature is normally anchored once at import; here every definition
    // entering validation must STILL carry a present-and-valid signature over
    // its canonical representation. The signed canonical JSON covers both
    // zones, so post-import `[mutable]`-zone rewrites (issuer_name/contract
    // text phishing) or stripped/garbage signature blocks are rejected at use
    // time instead of staying invisible for the installation's lifetime.
    if !standard.verify_signature()? {
        return Err(VoucherCoreError::Standard(
            StandardDefinitionError::InvalidSignature,
        ));
    }

    verify_test_only_policy(voucher, standard)?;

    Ok(())
}

/// Enforces that standards marked `immutable.features.test_only = true` reject live vouchers.
pub fn verify_test_only_policy(
    voucher: &Voucher,
    standard: &VoucherStandardDefinition,
) -> Result<(), VoucherCoreError> {
    if standard.immutable.features.test_only && !voucher.non_redeemable_test_voucher {
        return Err(ValidationError::TestVoucherRequiredForStandard {
            standard_name: standard.immutable.identity.name.clone(),
            uuid: standard.immutable.identity.uuid.clone(),
        }
        .into());
    }
    Ok(())
}

pub fn verify_standard_name(
    voucher: &Voucher,
    standard: &VoucherStandardDefinition,
) -> Result<(), VoucherCoreError> {
    if voucher.voucher_standard.name != standard.immutable.identity.name {
        return Err(ValidationError::FieldValueMismatch {
            field: "voucher_standard.name".to_string(),
            expected: serde_json::Value::String(standard.immutable.identity.name.clone()),
            found: serde_json::Value::String(voucher.voucher_standard.name.clone()),
        }
        .into());
    }
    Ok(())
}

pub fn verify_voucher_hash(voucher: &Voucher) -> Result<(), VoucherCoreError> {
    crate::services::utils::check_schema_version(
        "voucher",
        voucher.schema_version,
        crate::models::voucher::CURRENT_VOUCHER_SCHEMA_VERSION,
    )?;
    let mut voucher_to_hash = voucher.clone();
    voucher_to_hash.voucher_id = "".to_string();
    voucher_to_hash.transactions.clear();
    // DESIGN INTENT (not a vulnerability): Voucher.signatures is intentionally not hashed into voucher_id or tx_1.
    // Forging real guarantors is impossible (Ed25519), unknown Sybil signatures yield 0% WoT trust, and stripping
    // real guarantors only degrades the holder's own acceptance (also enables offline detached co-signing).
    voucher_to_hash.signatures.clear();

    let calculated_hash = get_hash(to_canonical_json(&voucher_to_hash)?);

    if calculated_hash != voucher.voucher_id {
        Err(ValidationError::InvalidVoucherHash.into())
    } else {
        Ok(())
    }
}

pub fn verify_anti_spoofing(voucher: &Voucher) -> Result<(), VoucherCoreError> {
    if !voucher.non_redeemable_test_voucher {
        let currency_upper = voucher.nominal_value.unit.trim_start().to_uppercase();
        let standard_upper = voucher.voucher_standard.name.trim_start().to_uppercase();

        if currency_upper.starts_with("TEST") {
            return Err(ValidationError::DeceptiveNaming {
                reason: format!("Currency unit '{}' starts with 'TEST' but voucher is NOT marked as test voucher.", voucher.nominal_value.unit)
            }.into());
        }

        if let Some(ref abbr) = voucher.nominal_value.abbreviation
            && abbr.trim_start().to_uppercase().starts_with("TEST")
        {
            return Err(ValidationError::DeceptiveNaming {
                reason: format!(
                    "Currency abbreviation '{}' starts with 'TEST' but voucher is NOT marked as test voucher.",
                    abbr
                ),
            }
            .into());
        }

        if standard_upper.starts_with("TEST") {
            return Err(ValidationError::DeceptiveNaming {
                reason: format!("Standard name '{}' starts with 'TEST' but voucher is NOT marked as test voucher.", voucher.voucher_standard.name)
            }.into());
        }
    }
    Ok(())
}

pub fn verify_nominal_value(
    voucher: &Voucher,
    standard: &VoucherStandardDefinition,
) -> Result<(), VoucherCoreError> {
    if voucher.nominal_value.unit != standard.immutable.blueprint.unit {
        return Err(ValidationError::NominalUnitMismatch {
            expected: standard.immutable.blueprint.unit.clone(),
            found: voucher.nominal_value.unit.clone(),
        }
        .into());
    }
    let expected_abbr = standard.display_abbreviation();
    if voucher.nominal_value.abbreviation.as_deref() != Some(expected_abbr) {
        return Err(ValidationError::FieldValueMismatch {
            field: "nominal_value.abbreviation".to_string(),
            expected: serde_json::json!(expected_abbr),
            found: serde_json::json!(voucher.nominal_value.abbreviation),
        }
        .into());
    }
    let decimal_places = standard.immutable.features.amount_decimal_places as u32;
    let nom_amt = super::chain::parse_and_validate_standard_amount(
        &voucher.nominal_value.amount,
        decimal_places,
    )
    .map_err(|err| match err {
        VoucherCoreError::AmountPrecisionExceeded { allowed, found } => {
            ValidationError::InvalidAmountPrecision {
                path: "nominal_value.amount".to_string(),
                max_places: allowed as u8,
                found,
            }
            .into()
        }
        other => other,
    })?;
    if let Some(min_str) = &standard.immutable.features.min_transfer_amount {
        let min_amt = super::chain::parse_and_validate_standard_amount(min_str, decimal_places)?;
        if nom_amt < min_amt {
            return Err(ValidationError::MinTransferAmountViolated {
                amount: voucher.nominal_value.amount.clone(),
                min_allowed: min_str.clone(),
            }
            .into());
        }
    }
    match (
        &voucher.collateral,
        &standard.immutable.blueprint.collateral_type,
    ) {
        (Some(collateral), Some(expected_type)) => {
            if collateral.collateral_type.as_deref() != Some(expected_type.as_str()) {
                return Err(ValidationError::FieldValueMismatch {
                    field: "collateral.collateral_type".to_string(),
                    expected: serde_json::json!(Some(expected_type)),
                    found: serde_json::json!(collateral.collateral_type),
                }
                .into());
            }
        }
        (Some(collateral), None) => {
            return Err(ValidationError::FieldValueMismatch {
                field: "collateral".to_string(),
                expected: serde_json::Value::Null,
                found: serde_json::json!(collateral),
            }
            .into());
        }
        (None, _) => {}
    }
    Ok(())
}

pub fn verify_validity_duration(
    voucher: &Voucher,
    standard: &VoucherStandardDefinition,
) -> Result<(), VoucherCoreError> {
    let standard_min_duration = standard
        .immutable
        .issuance
        .issuance_minimum_validity_duration
        .clone();

    if !standard_min_duration.is_empty() {
        let creation_dt = chrono::DateTime::parse_from_rfc3339(&voucher.creation_date)
            .map_err(|_| ValidationError::InvalidDateLogic {
                creation: voucher.creation_date.clone(),
                valid_until: voucher.valid_until.clone(),
            })?
            .with_timezone(&chrono::Utc);

        let min_valid_until_dt =
            crate::services::utils::add_iso8601_duration(creation_dt, &standard_min_duration)?;

        let actual_valid_until_dt = chrono::DateTime::parse_from_rfc3339(&voucher.valid_until)
            .map_err(|_| ValidationError::InvalidDateLogic {
                creation: voucher.creation_date.clone(),
                valid_until: voucher.valid_until.clone(),
            })?
            .with_timezone(&chrono::Utc);

        if actual_valid_until_dt < min_valid_until_dt {
            return Err(ValidationError::ValidityDurationTooShort.into());
        }
    }

    let standard_min_range = standard
        .immutable
        .issuance
        .validity_duration_range
        .first()
        .cloned()
        .unwrap_or_default();

    if !standard_min_range.is_empty() {
        let creation_dt = chrono::DateTime::parse_from_rfc3339(&voucher.creation_date)
            .map_err(|_| ValidationError::InvalidDateLogic {
                creation: voucher.creation_date.clone(),
                valid_until: voucher.valid_until.clone(),
            })?
            .with_timezone(&chrono::Utc);

        let min_range_valid_until_dt =
            crate::services::utils::add_iso8601_duration(creation_dt, &standard_min_range)?;

        let actual_valid_until_dt = chrono::DateTime::parse_from_rfc3339(&voucher.valid_until)
            .map_err(|_| ValidationError::InvalidDateLogic {
                creation: voucher.creation_date.clone(),
                valid_until: voucher.valid_until.clone(),
            })?
            .with_timezone(&chrono::Utc);

        if actual_valid_until_dt < min_range_valid_until_dt {
            return Err(ValidationError::ValidityDurationTooShort.into());
        }
    }

    let standard_max_duration = standard
        .immutable
        .issuance
        .validity_duration_range
        .get(1)
        .cloned()
        .unwrap_or_default();

    if !standard_max_duration.is_empty() {
        let creation_dt = chrono::DateTime::parse_from_rfc3339(&voucher.creation_date)
            .map_err(|_| ValidationError::InvalidDateLogic {
                creation: voucher.creation_date.clone(),
                valid_until: voucher.valid_until.clone(),
            })?
            .with_timezone(&chrono::Utc);

        let mut max_valid_until_dt =
            crate::services::utils::add_iso8601_duration(creation_dt, &standard_max_duration)?;

        if let Some(rounding_str) = &standard.immutable.issuance.round_up_validity_to {
            max_valid_until_dt =
                crate::services::utils::round_up_date(max_valid_until_dt, rounding_str)?;
        }

        let actual_valid_until_dt = chrono::DateTime::parse_from_rfc3339(&voucher.valid_until)
            .map_err(|_| ValidationError::InvalidDateLogic {
                creation: voucher.creation_date.clone(),
                valid_until: voucher.valid_until.clone(),
            })?
            .with_timezone(&chrono::Utc);

        if actual_valid_until_dt > max_valid_until_dt {
            return Err(ValidationError::ValidityDurationTooLong {
                max_allowed: standard_max_duration,
            }
            .into());
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_verify_nominal_value_success() {
        let mut voucher = Voucher::default();
        voucher.nominal_value.unit = "Minuten".to_string();
        voucher.nominal_value.abbreviation = Some("Minuten".to_string());
        voucher.nominal_value.amount = "10.00".to_string();

        let mut standard = VoucherStandardDefinition::default();
        standard.immutable.blueprint.unit = "Minuten".to_string();

        assert!(verify_nominal_value(&voucher, &standard).is_ok());
    }

    /// Attack invariant: `verify_nominal_value` accepts matching unit (positive baseline)
    /// and rejects mismatched unit with `ValidationError::NominalUnitMismatch`.
    #[test]
    fn test_verify_nominal_value_mismatch() {
        let mut voucher = Voucher::default();
        voucher.nominal_value.unit = "Minuten".to_string();
        voucher.nominal_value.abbreviation = Some("Minuten".to_string());
        voucher.nominal_value.amount = "10.00".to_string();

        let mut standard = VoucherStandardDefinition::default();
        standard.immutable.blueprint.unit = "Minuten".to_string();

        assert!(verify_nominal_value(&voucher, &standard).is_ok());

        voucher.nominal_value.unit = "Gramm Gold".to_string();
        let result = verify_nominal_value(&voucher, &standard);
        match result {
            Err(VoucherCoreError::Validation(ValidationError::NominalUnitMismatch {
                expected,
                found,
            })) => {
                assert_eq!(expected, "Minuten");
                assert_eq!(found, "Gramm Gold");
            }
            other => panic!("Expected NominalUnitMismatch, got {:?}", other),
        }
    }

    /// Attack invariant: `verify_validity_duration` accepts validity within `[P3Y, P5Y]`
    /// (positive baseline) and rejects `P2Y` with `ValidationError::ValidityDurationTooShort`.
    #[test]
    fn test_verify_validity_duration_min_range_violation() {
        let mut voucher = Voucher::default();
        voucher.creation_date = "2026-01-01T00:00:00Z".to_string();
        // Positive baseline: 4 years is within [3, 5] years.
        voucher.valid_until = "2030-01-01T00:00:00Z".to_string();

        let mut standard = VoucherStandardDefinition::default();
        standard
            .immutable
            .issuance
            .issuance_minimum_validity_duration = "P1Y".to_string();
        // Standard requires between 3 and 5 years
        standard.immutable.issuance.validity_duration_range =
            vec!["P3Y".to_string(), "P5Y".to_string()];

        verify_validity_duration(&voucher, &standard)
            .expect("P4Y validity within [P3Y, P5Y] baseline must pass");

        // 2 years validity violates minimum P3Y
        voucher.valid_until = "2028-01-01T00:00:00Z".to_string();
        let result = verify_validity_duration(&voucher, &standard);
        match result {
            Err(VoucherCoreError::Validation(ValidationError::ValidityDurationTooShort)) => {}
            other => panic!("Expected ValidityDurationTooShort, got {:?}", other),
        }
    }

    #[test]
    fn test_10_create_with_key_overwrites_abbreviation_and_verify_nominal_value_rejects_mismatch() {
        use crate::models::voucher::{Collateral, NewVoucherData, ValueDefinition};
        use crate::test_utils::{ACTORS, REGULAR_TEST_STANDARD, create_custom_standard};

        let alice = &ACTORS.alice.identity;
        let (mut std_def, std_hash) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
            s.immutable.blueprint.unit = "Minuto".to_string();
            s.immutable.blueprint.abbreviation = Some("Min".to_string());
            s.immutable.blueprint.collateral_type = Some("personal_guarantee".to_string());
        });
        let std_toml = toml::to_string(&std_def).unwrap();
        let (_, computed_hash) =
            VoucherStandardDefinition::from_toml(&std_toml).unwrap_or_else(|_| {
                // create_custom_standard clears signature; compute logic hash directly
                let h = std_def.compute_logic_hash().unwrap();
                (std_def.clone(), h)
            });
        let _ = std_hash;
        std_def.immutable.identity.name = REGULAR_TEST_STANDARD.0.immutable.identity.name.clone();

        let created = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: "Minuto".into(),
                    amount: "50".into(),
                    abbreviation: Some("EUR".into()), // user-supplied spoofed abbreviation
                    description: None,
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            &std_def,
            &computed_hash,
            &alice.signing_key,
        )
        .expect("create_with_key must succeed");

        assert_eq!(
            created.nominal_value.abbreviation.as_deref(),
            Some("Min"),
            "Voucher::create_with_key must unconditionally overwrite abbreviation from standard"
        );
        verify_nominal_value(&created, &std_def)
            .expect("created voucher with matching abbreviation must validate");

        // Spoofed abbreviation on an incoming voucher must be rejected.
        let mut spoofed_abbr = created.clone();
        spoofed_abbr.nominal_value.abbreviation = Some("EUR".to_string());
        let err_abbr = verify_nominal_value(&spoofed_abbr, &std_def).unwrap_err();
        assert!(
            matches!(
                err_abbr,
                VoucherCoreError::Validation(ValidationError::FieldValueMismatch { ref field, .. })
                    if field == "nominal_value.abbreviation"
            ),
            "Mismatched nominal_value.abbreviation must fail, got: {err_abbr:?}"
        );

        // Spoofed collateral_type must also be rejected.
        let mut spoofed_col = created.clone();
        spoofed_col.collateral = Some(Collateral {
            value: ValueDefinition::default(),
            collateral_type: Some("gold_bullion".to_string()),
            redeem_condition: None,
        });
        let err_col = verify_nominal_value(&spoofed_col, &std_def).unwrap_err();
        assert!(
            matches!(
                err_col,
                VoucherCoreError::Validation(ValidationError::FieldValueMismatch { ref field, .. })
                    if field == "collateral.collateral_type"
            ),
            "Mismatched collateral.collateral_type must fail, got: {err_col:?}"
        );
    }

    #[test]
    fn test_10_anti_spoofing_rejects_test_prefixed_abbreviation_on_live_voucher() {
        let mut voucher = Voucher::default();
        voucher.non_redeemable_test_voucher = false;
        voucher.nominal_value.unit = "Minuto".to_string();
        voucher.nominal_value.abbreviation = Some("  test-min".to_string());
        voucher.voucher_standard.name = "Local Minuto".to_string();

        let err = verify_anti_spoofing(&voucher).unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(ValidationError::DeceptiveNaming { .. })
            ),
            "TEST-prefixed abbreviation on non-test voucher must fail with DeceptiveNaming, got: {err:?}"
        );
    }
}
