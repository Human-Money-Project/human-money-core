use super::{ACTORS, TEST_ISSUER};
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::crypto::get_hash;
use crate::services::utils::to_canonical_json;
use lazy_static::lazy_static;
use std::path::PathBuf;
use toml;

lazy_static! {
    /// Loads the Minuto standard and signs it at runtime for tests.
    pub static ref MINUTO_STANDARD: (VoucherStandardDefinition, String) = {
        let issuer = &TEST_ISSUER;
        let toml_str = include_str!("../../voucher_standards/minuto_v1/standard.toml");

        let mut standard: VoucherStandardDefinition = toml::from_str(toml_str)
            .expect("Failed to parse Minuto TOML template for tests");

        standard.sign(&issuer.identity.signing_key).expect("sign MINUTO_STANDARD");
        let canonical_json_immutable = to_canonical_json(&standard.immutable).unwrap();
        let logic_hash = get_hash(canonical_json_immutable.as_bytes());
        (standard, logic_hash)
    };

    /// Loads the FreeTaler standard and signs it at runtime for tests.
    pub static ref FREETALER_STANDARD: (VoucherStandardDefinition, String) = {
        let issuer = &TEST_ISSUER;
        let toml_str = include_str!("../../voucher_standards/freetaler_v1/standard.toml");

        let mut standard: VoucherStandardDefinition = toml::from_str(toml_str)
            .expect("Failed to parse FreeTaler TOML template for tests");

        standard.sign(&issuer.identity.signing_key).expect("sign FREETALER_STANDARD");
        let canonical_json_immutable = to_canonical_json(&standard.immutable).unwrap();
        let logic_hash = get_hash(canonical_json_immutable.as_bytes());
        (standard, logic_hash)
    };

    /// Dedicated regular (`test_only = false`) test standard derived from FreeTaler
    /// for fixtures minting non-test (`non_redeemable_test_voucher = false`) vouchers.
    pub static ref REGULAR_TEST_STANDARD: (VoucherStandardDefinition, String) = {
        create_custom_standard(&FREETALER_STANDARD.0, |s| {
            s.immutable.identity.uuid = "REGULAR-TEST-V1".to_string();
            s.immutable.identity.name = "RegularTaler".to_string();
            s.immutable.features.test_only = false;
            s.immutable.issuance.validity_duration_range =
                vec!["P1Y".to_string(), "P10Y".to_string()];
            s.immutable.issuance.issuance_minimum_validity_duration = "P1M".to_string();
            s.mutable.app_config.default_validity_duration = Some("P1Y".to_string());
        })
    };

    /// Serialized & signed TOML form of `REGULAR_TEST_STANDARD` (`test_only = false`).
    pub static ref REGULAR_TEST_STANDARD_TOML: String =
        toml::to_string(&REGULAR_TEST_STANDARD.0).expect("serialize REGULAR_TEST_STANDARD");

    /// Loads the `required_signatures` test standard and signs it at runtime.
    pub static ref REQUIRED_SIG_STANDARD: (VoucherStandardDefinition, String) = {
        let issuer_for_signing = &TEST_ISSUER;
        let toml_str = include_str!("../../tests/test_data/standards/standard_required_signatures.toml");

        let mut standard_value: toml::Value = toml::from_str(toml_str)
            .expect("Failed to parse Required Sig TOML as toml::Value");

        let correct_issuer_id = ACTORS.issuer.user_id.clone();
        let correct_charlie_id = ACTORS.charlie.user_id.clone();

        if let Some(toml::Value::Table(validation)) = standard_value.get_mut("validation")
            && let Some(toml::Value::Array(sig_rules)) = validation.get_mut("required_signatures")
        {
            for rule_value in sig_rules.iter_mut() {
                if let Some(rule) = rule_value.as_table_mut()
                    && let Some(toml::Value::String(desc)) = rule.get("role_description")
                    && desc == "Official stamp from the authority"
                {
                    let new_allowed_ids = toml::Value::Array(vec![
                        toml::Value::String(correct_issuer_id.clone()),
                        toml::Value::String(correct_charlie_id.clone()),
                    ]);
                    rule.insert("allowed_signer_ids".to_string(), new_allowed_ids);
                    break;
                }
            }
        }

        let mut standard: VoucherStandardDefinition = standard_value.try_into()
            .expect("Failed to deserialize modified TOML value into VoucherStandardDefinition");

        standard.sign(&issuer_for_signing.identity.signing_key).expect("sign REQUIRED_SIG_STANDARD");
        let canonical_json_immutable = to_canonical_json(&standard.immutable).unwrap();
        let logic_hash = get_hash(canonical_json_immutable.as_bytes());
        (standard, logic_hash)
    };
}

#[allow(dead_code)]
pub fn generate_signed_standard_toml(template_path: &str) -> String {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    let mut absolute_path = PathBuf::from(manifest_dir);
    absolute_path.push(template_path);

    let issuer = &TEST_ISSUER;
    let toml_str = std::fs::read_to_string(&absolute_path).unwrap_or_else(|e| {
        panic!(
            "Failed to read TOML template at '{:?}': {}",
            absolute_path, e
        )
    });

    let mut standard: VoucherStandardDefinition =
        toml::from_str(&toml_str).expect("Failed to parse TOML template for signing");

    standard
        .sign(&issuer.identity.signing_key)
        .expect("sign template standard");

    toml::to_string(&standard).expect("Failed to serialize standard back to TOML string")
}

#[allow(dead_code)]
pub fn create_custom_standard(
    base_standard: &VoucherStandardDefinition,
    modifier: impl FnOnce(&mut VoucherStandardDefinition),
) -> (VoucherStandardDefinition, String) {
    let mut standard = base_standard.clone();
    modifier(&mut standard);
    standard
        .sign(&TEST_ISSUER.identity.signing_key)
        .expect("sign custom standard");

    let canonical_json_immutable = to_canonical_json(&standard.immutable).unwrap();
    let logic_hash = get_hash(canonical_json_immutable.as_bytes());

    (standard, logic_hash)
}
