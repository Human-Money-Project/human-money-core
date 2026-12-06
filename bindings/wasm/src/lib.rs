//! # human_money_wasm
//!
//! WebAssembly bindings for `human_money_core`.
//! Exposes cryptographic functions, standard definition signing, TOML canonicalization,
//! and browser-side CEL expression syntax validation.
// DESIGN INTENT (not a vulnerability): Pure-Rust WASM bindings omit filesystem/SQLite/network
// wallet state intentionally; host web clients inject storage & transport externally.

use human_money_core::{
    MnemonicLanguage,
    crypto::{self, get_hash},
    models::voucher_standard_definition::{
        CURRENT_STANDARD_SCHEMA_VERSION, VoucherStandardDefinition,
    },
    services::utils::probe_future_toml_schema_version,
    to_canonical_json,
};
use serde::{Deserialize, Serialize};
use wasm_bindgen::prelude::*;

/// Sign standard response payload.
#[derive(Serialize, Deserialize)]
pub struct SignStandardResult {
    pub toml: String,
    pub signature: String,
    pub issuer_id: String,
    pub logic_hash: String,
}

/// Verify standard response payload.
#[derive(Serialize, Deserialize)]
pub struct VerifyStandardResult {
    pub valid: bool,
    pub logic_hash: String,
    pub issuer_id: String,
    pub signature: String,
}

/// CEL Diagnostic result per rule.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct CelDiagnostic {
    pub rule_id: String,
    pub expression: String,
    pub message: String,
    pub valid: bool,
    pub error: Option<String>,
}

/// Summary representation of standard zones for frontend visualization.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct StandardSummary {
    pub uuid: String,
    pub name: String,
    pub abbreviation: String,
    pub unit: String,
    pub collateral_type: Option<String>,
    pub allow_partial_transfers: bool,
    pub balances_are_summable: bool,
    pub amount_decimal_places: u8,
    pub min_transfer_amount: Option<String>,
    pub privacy_mode: String,
    pub allowed_t_types: Vec<String>,
    pub test_only: bool,
    pub validity_duration_range: Vec<String>,
    pub issuance_minimum_validity_duration: String,
    pub additional_signatures_range: Vec<u32>,
    pub allowed_signature_roles: Vec<String>,
    pub revision: u64,
    pub issuer_name: String,
    pub homepage_url: Option<String>,
    pub documentation_url: Option<String>,
    pub keywords: Vec<String>,
    pub default_validity_duration: Option<String>,
    pub round_up_validity_to: Option<String>,
    pub i18n_languages: Vec<String>,
}

/// Comprehensive diagnostic result of standard TOML parsing & inspection.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct StandardDiagnosticResult {
    pub valid: bool,
    pub clean_toml: String,
    pub logic_hash: Option<String>,
    pub is_signed: bool,
    pub signature_valid: Option<bool>,
    pub issuer_id: Option<String>,
    pub summary: Option<StandardSummary>,
    pub cel_diagnostics: Vec<CelDiagnostic>,
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
    pub standard: Option<VoucherStandardDefinition>,
}

/// Sanitizes raw input by stripping Markdown code fences or surrounding prose,
/// while preserving already-valid TOML documents (including `# [header]` comments
/// and embedded triple-backticks inside string values) verbatim.
pub fn sanitize_toml_content(raw: &str) -> String {
    let text = raw.trim().replace("\r\n", "\n");
    if text.is_empty() || toml::from_str::<toml::Value>(&text).is_ok() {
        return text;
    }

    // Case 1: Line-anchored Markdown code fence ```toml ... ``` or ``` ... ```
    let lines: Vec<&str> = text.lines().collect();
    if let Some(open_idx) = lines
        .iter()
        .position(|line| line.trim_start().starts_with("```"))
        && let Some(rel_close) = lines[open_idx + 1..]
            .iter()
            .position(|line| line.trim_start().starts_with("```"))
    {
        let extracted = lines[open_idx + 1..open_idx + 1 + rel_close]
            .join("\n")
            .trim()
            .to_string();
        if !extracted.is_empty() {
            return extracted;
        }
    }

    // Case 2: Extract starting from line-anchored `schema_version = ...` or `[section]`
    // (never matching `[` inside comments or mid-line prose).
    let start_line = lines
        .iter()
        .position(|line| {
            let trimmed = line.trim_start();
            trimmed.starts_with("schema_version")
                && trimmed["schema_version".len()..]
                    .trim_start()
                    .starts_with('=')
        })
        .or_else(|| {
            lines
                .iter()
                .position(|line| line.trim_start().starts_with('['))
        });
    if let Some(start_idx) = start_line {
        let slice = &lines[start_idx..];
        let end_idx = slice
            .iter()
            .position(|line| line.trim_start().starts_with("```"))
            .unwrap_or(slice.len());
        let candidate = slice[..end_idx].join("\n").trim().to_string();
        if !candidate.is_empty() {
            return candidate;
        }
    }

    text
}

/// Parses an optional mnemonic language name or ISO code into one of the 11 supported
/// [`MnemonicLanguage`] variants (defaulting to [`MnemonicLanguage::English`] when omitted/empty).
pub fn parse_mnemonic_language(language: Option<&str>) -> Result<MnemonicLanguage, String> {
    let Some(raw) = language.map(str::trim).filter(|s| !s.is_empty()) else {
        return Ok(MnemonicLanguage::English);
    };
    match raw.to_ascii_lowercase().as_str() {
        "en" | "english" => Ok(MnemonicLanguage::English),
        "de" | "german" | "deutsch" => Ok(MnemonicLanguage::German),
        "fr" | "french" | "français" | "francais" => Ok(MnemonicLanguage::French),
        "es" | "spanish" | "español" | "espanol" => Ok(MnemonicLanguage::Spanish),
        "it" | "italian" | "italiano" => Ok(MnemonicLanguage::Italian),
        "pt" | "portuguese" | "português" | "portugues" => Ok(MnemonicLanguage::Portuguese),
        "cs" | "cz" | "czech" | "čeština" | "cestina" => Ok(MnemonicLanguage::Czech),
        "ja" | "jp" | "japanese" => Ok(MnemonicLanguage::Japanese),
        "ko" | "kr" | "korean" => Ok(MnemonicLanguage::Korean),
        "zh-hans" | "zh_hans" | "zh-cn" | "zh_cn" | "chinese_simplified" | "chinesesimplified" => {
            Ok(MnemonicLanguage::ChineseSimplified)
        }
        "zh-hant"
        | "zh_hant"
        | "zh-tw"
        | "zh_tw"
        | "chinese_traditional"
        | "chinesetraditional" => Ok(MnemonicLanguage::ChineseTraditional),
        _ => Err(format!("Unsupported mnemonic language: '{raw}'")),
    }
}

/// Safely validates CEL expression without panicking even on malformed antlr tokens,
/// enforcing the same static length and nesting depth budgets as `DynamicPolicyEngine`.
pub fn safe_validate_cel(expr: &str) -> Result<(), String> {
    if expr.trim().is_empty() {
        return Err("CEL expression cannot be empty".to_string());
    }
    let expr_owned = expr.to_string();
    let res = std::panic::catch_unwind(move || {
        human_money_core::services::dynamic_policy_engine::DynamicPolicyEngine::validate_cel_syntax(
            &expr_owned,
        )
    });
    match res {
        Ok(Ok(())) => Ok(()),
        Ok(Err(e)) => Err(format!("CEL syntax error: {:?}", e)),
        Err(_) => {
            Err("CEL syntax error: expression contains invalid tokens or structure".to_string())
        }
    }
}

/// Generates a new BIP-39 mnemonic phrase (12 or 24 words) in the requested language (default: English).
#[wasm_bindgen]
pub fn generate_mnemonic(word_count: u32, language: Option<String>) -> Result<String, JsError> {
    let lang = parse_mnemonic_language(language.as_deref()).map_err(|e| JsError::new(&e))?;
    crypto::generate_mnemonic(word_count as usize, lang).map_err(|e| JsError::new(&e.to_string()))
}

/// Validates a BIP-39 mnemonic phrase in the requested language (default: English).
#[wasm_bindgen]
pub fn validate_mnemonic(phrase: &str, language: Option<String>) -> Result<bool, JsError> {
    let lang = parse_mnemonic_language(language.as_deref()).map_err(|e| JsError::new(&e))?;
    match crypto::validate_mnemonic_phrase(phrase, lang) {
        Ok(()) => Ok(true),
        Err(e) => Err(JsError::new(&e)),
    }
}

/// Derives the `did:key` issuer ID from a given mnemonic, optional passphrase, and optional language (default: English).
#[wasm_bindgen]
pub fn derive_issuer_id(
    mnemonic: &str,
    passphrase: Option<String>,
    language: Option<String>,
) -> Result<String, JsError> {
    let lang = parse_mnemonic_language(language.as_deref()).map_err(|e| JsError::new(&e))?;
    let pass = passphrase.as_deref().filter(|p| !p.is_empty());
    let (public_key, _) = crypto::derive_ed25519_keypair(mnemonic, pass, lang)
        .map_err(|e| JsError::new(&e.to_string()))?;

    crypto::create_user_id(&public_key).map_err(|e| JsError::new(&e.to_string()))
}

/// Validates a CEL (Common Expression Language) expression for syntax correctness.
#[wasm_bindgen]
pub fn validate_cel_expression(expression: &str) -> Result<(), JsError> {
    safe_validate_cel(expression).map_err(|e| JsError::new(&e))
}

/// Sanitizes Markdown / text wrapper and returns clean TOML.
#[wasm_bindgen]
pub fn sanitize_markdown_toml(raw_input: &str) -> String {
    sanitize_toml_content(raw_input)
}

/// Parses and thoroughly diagnoses a standard TOML input (including Markdown stripping,
/// schema check, CEL syntax validation, and logic hash computation).
#[wasm_bindgen]
pub fn parse_and_diagnose_standard(raw_input: &str) -> Result<String, JsError> {
    let clean_toml = sanitize_toml_content(raw_input);

    if clean_toml.trim().is_empty() {
        let res = StandardDiagnosticResult {
            valid: false,
            clean_toml: String::new(),
            logic_hash: None,
            is_signed: false,
            signature_valid: None,
            issuer_id: None,
            summary: None,
            cel_diagnostics: Vec::new(),
            errors: vec!["Eingabe ist leer oder enthält kein gültiges TOML.".to_string()],
            warnings: Vec::new(),
            standard: None,
        };
        return serde_json::to_string(&res).map_err(|e| JsError::new(&e.to_string()));
    }

    let mut errors = Vec::new();
    let warnings = Vec::new();

    // 1. Parse into VoucherStandardDefinition
    let standard_opt: Option<VoucherStandardDefinition> = if let Err(future_err) =
        probe_future_toml_schema_version(
            &clean_toml,
            "VoucherStandardDefinition",
            CURRENT_STANDARD_SCHEMA_VERSION,
        ) {
        errors.push(future_err.to_string());
        None
    } else {
        match toml::from_str::<VoucherStandardDefinition>(&clean_toml) {
            Ok(std) => {
                if std.schema_version != CURRENT_STANDARD_SCHEMA_VERSION {
                    errors.push(format!(
                        "Ungültige schema_version: {} (erwartet {})",
                        std.schema_version, CURRENT_STANDARD_SCHEMA_VERSION
                    ));
                    None
                } else {
                    Some(std)
                }
            }
            Err(err) => {
                errors.push(format!("TOML-Schemafehler: {}", err));
                None
            }
        }
    };

    if let Some(standard) = standard_opt {
        // 2. Compute logic hash
        let logic_hash = match to_canonical_json(&standard.immutable) {
            Ok(canonical_json) => Some(get_hash(canonical_json.as_bytes())),
            Err(e) => {
                errors.push(format!("Kanonisierungsfehler der Immutable-Zone: {}", e));
                None
            }
        };

        // 3. Check CEL rules individually
        let mut cel_diagnostics = Vec::new();
        for (rule_id, rule) in &standard.immutable.custom_rules {
            match safe_validate_cel(&rule.expression) {
                Ok(_) => {
                    cel_diagnostics.push(CelDiagnostic {
                        rule_id: rule_id.clone(),
                        expression: rule.expression.clone(),
                        message: rule.message.clone(),
                        valid: true,
                        error: None,
                    });
                }
                Err(err_msg) => {
                    let full_err = format!("CEL-Fehler in Regel '{}': {}", rule_id, err_msg);
                    errors.push(full_err.clone());
                    cel_diagnostics.push(CelDiagnostic {
                        rule_id: rule_id.clone(),
                        expression: rule.expression.clone(),
                        message: rule.message.clone(),
                        valid: false,
                        error: Some(full_err),
                    });
                }
            }
        }

        // Sort CEL diagnostics by rule_id for deterministic order
        cel_diagnostics.sort_by(|a, b| a.rule_id.cmp(&b.rule_id));

        // 4. Check Signature and invariants independently if signed
        let is_signed = standard.signature.is_some();
        let (signature_valid, issuer_id) = if standard.signature.is_some() {
            if let Err(e) = standard.validate_invariants() {
                errors.push(format!("Invariante verletzt: {}", e));
            }
            let is_valid = matches!(standard.verify_signature(), Ok(true));
            let id_opt = (!standard.immutable.identity.issuer_id.is_empty())
                .then(|| standard.immutable.identity.issuer_id.clone());
            (Some(is_valid), id_opt)
        } else {
            if let Err(e) = standard.validate_draft_invariants() {
                errors.push(format!("Invariante verletzt: {}", e));
            }
            (
                None,
                (!standard.immutable.identity.issuer_id.is_empty())
                    .then(|| standard.immutable.identity.issuer_id.clone()),
            )
        };

        if is_signed && signature_valid == Some(false) {
            errors.push("Signaturblock ist vorhanden, aber die Signatur ist ungültig oder passt nicht zum Inhalt.".to_string());
        }

        // 5. Extract sorted language keys
        let i18n_languages: Vec<String> = standard.mutable.i18n.keys().cloned().collect();

        // 6. Build summary
        let summary = StandardSummary {
            uuid: standard.immutable.identity.uuid.clone(),
            name: standard.immutable.identity.name.clone(),
            abbreviation: standard.display_abbreviation().to_string(),
            unit: standard.immutable.blueprint.unit.clone(),
            collateral_type: standard.immutable.blueprint.collateral_type.clone(),
            allow_partial_transfers: standard.immutable.features.allow_partial_transfers,
            balances_are_summable: standard.immutable.features.balances_are_summable,
            amount_decimal_places: standard.immutable.features.amount_decimal_places,
            min_transfer_amount: standard.immutable.features.min_transfer_amount.clone(),
            privacy_mode: serde_json::to_value(standard.immutable.features.privacy_mode)
                .ok()
                .and_then(|v| v.as_str().map(|s| s.to_string()))
                .unwrap_or_else(|| "flexible".to_string()),
            allowed_t_types: standard.immutable.features.allowed_t_types.clone(),
            test_only: standard.immutable.features.test_only,
            validity_duration_range: standard.immutable.issuance.validity_duration_range.clone(),
            issuance_minimum_validity_duration: standard
                .immutable
                .issuance
                .issuance_minimum_validity_duration
                .clone(),
            additional_signatures_range: standard
                .immutable
                .issuance
                .additional_signatures_range
                .clone(),
            allowed_signature_roles: standard.immutable.issuance.allowed_signature_roles.clone(),
            revision: standard.mutable.revision,
            issuer_name: standard.mutable.metadata.issuer_name.clone(),
            homepage_url: standard.mutable.metadata.homepage_url.clone(),
            documentation_url: standard.mutable.metadata.documentation_url.clone(),
            keywords: standard.mutable.metadata.keywords.clone(),
            default_validity_duration: standard
                .mutable
                .app_config
                .default_validity_duration
                .clone(),
            round_up_validity_to: standard.immutable.issuance.round_up_validity_to.clone(),
            i18n_languages,
        };

        let valid = errors.is_empty();

        let result = StandardDiagnosticResult {
            valid,
            clean_toml,
            logic_hash,
            is_signed,
            signature_valid,
            issuer_id,
            summary: Some(summary),
            cel_diagnostics,
            errors,
            warnings,
            standard: Some(standard),
        };

        serde_json::to_string(&result).map_err(|e| JsError::new(&e.to_string()))
    } else {
        let result = StandardDiagnosticResult {
            valid: false,
            clean_toml,
            logic_hash: None,
            is_signed: false,
            signature_valid: None,
            issuer_id: None,
            summary: None,
            cel_diagnostics: Vec::new(),
            errors,
            warnings,
            standard: None,
        };

        serde_json::to_string(&result).map_err(|e| JsError::new(&e.to_string()))
    }
}

/// Converts a JSON string representation of a VoucherStandardDefinition to canonical TOML string.
#[wasm_bindgen]
pub fn to_toml_preview(standard_json: &str) -> Result<String, JsError> {
    let standard: VoucherStandardDefinition = serde_json::from_str(standard_json)
        .map_err(|e| JsError::new(&format!("Invalid standard JSON: {}", e)))?;

    toml::to_string_pretty(&standard)
        .map_err(|e| JsError::new(&format!("TOML serialization error: {}", e)))
}

fn sign_standard_impl(
    standard_json: &str,
    mnemonic: &str,
    passphrase: Option<String>,
    language: Option<&str>,
) -> Result<String, String> {
    // 1. Parse JSON standard definition
    let mut standard: VoucherStandardDefinition =
        serde_json::from_str(standard_json).map_err(|e| format!("Invalid standard JSON: {}", e))?;

    // 2. Validate mnemonic and derive Ed25519 keypair
    let lang = parse_mnemonic_language(language)?;
    let pass = passphrase.as_deref().filter(|p| !p.is_empty());
    let (public_key, signing_key) = crypto::derive_ed25519_keypair(mnemonic, pass, lang)
        .map_err(|e| format!("Key derivation error: {}", e))?;

    let issuer_id = crypto::create_user_id(&public_key)
        .map_err(|e| format!("Issuer ID generation error: {}", e))?;

    // 3. Bind issuer_id inside [immutable.identity], validate invariants, and sign under SIG_DOMAIN_STANDARD
    standard.immutable.identity.issuer_id = issuer_id.clone();
    standard
        .validate_invariants()
        .map_err(|e| format!("Standard invariant error: {}", e))?;
    let signature_b58 = standard
        .sign(&signing_key)
        .map_err(|e| format!("Standard signing error: {}", e))?;

    // 8. Compute immutable logic_hash
    let canonical_json_immutable = to_canonical_json(&standard.immutable)
        .map_err(|e| format!("Immutable canonical JSON error: {}", e))?;
    let logic_hash = get_hash(canonical_json_immutable.as_bytes());

    // 9. Format as TOML
    let toml_str =
        toml::to_string_pretty(&standard).map_err(|e| format!("TOML formatting error: {}", e))?;

    let result = SignStandardResult {
        toml: toml_str,
        signature: signature_b58,
        issuer_id,
        logic_hash,
    };

    serde_json::to_string(&result).map_err(|e| format!("JSON response error: {}", e))
}

/// Signs a VoucherStandardDefinition JSON string using an Ed25519 key derived from a mnemonic phrase, optional passphrase, and optional language (default: English).
/// Returns a JSON string containing the final signed TOML, signature, issuer_id, and logic_hash.
#[wasm_bindgen]
pub fn sign_standard(
    standard_json: &str,
    mnemonic: &str,
    passphrase: Option<String>,
    language: Option<String>,
) -> Result<String, JsError> {
    sign_standard_impl(standard_json, mnemonic, passphrase, language.as_deref())
        .map_err(|e| JsError::new(&e))
}

/// Verifies a signed standard TOML string and returns logic_hash and issuer details.
#[wasm_bindgen]
pub fn verify_standard(toml_content: &str) -> Result<String, JsError> {
    let (standard, logic_hash) = VoucherStandardDefinition::from_toml(toml_content)
        .map_err(|e| JsError::new(&format!("Standard verification failed: {}", e)))?;

    let sig_block = standard
        .signature
        .ok_or_else(|| JsError::new("Missing signature block"))?;

    let result = VerifyStandardResult {
        valid: true,
        logic_hash,
        issuer_id: standard.immutable.identity.issuer_id,
        signature: sig_block.signature,
    };

    serde_json::to_string(&result).map_err(|e| JsError::new(&format!("JSON response error: {}", e)))
}

/// Returns canonical signature role metadata (guarantor, approver, witness, auditor, trustee, notary) as JSON.
#[wasm_bindgen]
pub fn get_known_signature_roles() -> Result<String, JsError> {
    let roles: Vec<human_money_core::SignatureRoleMetadata> =
        human_money_core::KnownSignatureRole::all_additional()
            .iter()
            .map(|r| r.metadata())
            .collect();
    serde_json::to_string(&roles)
        .map_err(|e| JsError::new(&format!("JSON serialization error: {}", e)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cel_validation() {
        assert!(safe_validate_cel("1 + 1 == 2").is_ok());
        let err_syntax =
            safe_validate_cel("invalid (( expression").expect_err("malformed CEL must fail");
        assert!(
            err_syntax.contains("CEL syntax error:"),
            "unexpected syntax error message: {err_syntax}"
        );
        let err_empty = safe_validate_cel("").expect_err("empty CEL must fail");
        assert!(
            err_empty.contains("CEL expression cannot be empty"),
            "unexpected empty CEL error message: {err_empty}"
        );
        let err_empty_parens =
            safe_validate_cel("().all(x, x)").expect_err("().all(x, x) must fail without panic");
        assert!(
            err_empty_parens.contains("Empty parenthesized expression"),
            "().all(x, x) must fail in pre-parse budget scan, got: {err_empty_parens}"
        );
    }

    #[test]
    fn test_sanitize_toml_content_with_markdown() {
        let md = r#"
Here is the standard definition:
```toml
[immutable.identity]
uuid = "123e4567-e89b-12d3-a456-426614174000"
name = "Test"
abbreviation = "TST"
```
Hope that helps!
"#;
        let clean = sanitize_toml_content(md);
        assert!(clean.starts_with("[immutable.identity]"));
        assert!(clean.ends_with("abbreviation = \"TST\""));
    }

    #[test]
    fn test_diagnose_valid_standard() {
        let toml_sample = r#"
schema_version = 1

[immutable.identity]
uuid = "123e4567-e89b-12d3-a456-426614174000"
name = "Minuto Regional"

[immutable.blueprint]
unit = "Minuten"
abbreviation = "MIN"
collateral_type = "personal_guarantee"

[immutable.features]
allow_partial_transfers = true
balances_are_summable = true
amount_decimal_places = 0
privacy_mode = "flexible"
allowed_t_types = ["init", "transfer", "split"]

[immutable.issuance]
validity_duration_range = ["P1Y", "P5Y"]
issuance_minimum_validity_duration = "P1Y"
additional_signatures_range = [2, 2]
allowed_signature_roles = ["guarantor"]

[immutable.custom_rules.max_transfer]
expression = "Voucher.transactions.all(t, t.t_type == 'init' || t.amount != '0')"
message = "Transactions must have positive amount"

[mutable]
revision = 1

[mutable.metadata]
issuer_name = "Minuto Association"

[mutable.app_config]
default_validity_duration = "P5Y"

[mutable.i18n.de]
description = "Beschreibung"
footnote = "Fussnote"

[mutable.i18n.en]
description = "Description"
"#;
        let diag_json = parse_and_diagnose_standard(toml_sample).unwrap();
        let diag: StandardDiagnosticResult = serde_json::from_str(&diag_json).unwrap();
        let parsed: VoucherStandardDefinition = toml::from_str(toml_sample).unwrap();
        let expected_hash = get_hash(to_canonical_json(&parsed.immutable).unwrap().as_bytes());
        assert!(diag.valid);
        assert_eq!(diag.logic_hash.as_deref(), Some(expected_hash.as_str()));
        assert_eq!(diag.cel_diagnostics.len(), 1);
        assert!(diag.cel_diagnostics[0].valid);
        assert_eq!(diag.summary.unwrap().name, "Minuto Regional");
    }

    #[test]
    fn test_diagnose_invalid_cel() {
        let toml_sample = r#"
schema_version = 1

[immutable.identity]
uuid = "123e4567-e89b-12d3-a456-426614174000"
name = "Minuto Regional"

[immutable.blueprint]
unit = "Minuten"
abbreviation = "MIN"
collateral_type = "personal_guarantee"

[immutable.features]
allow_partial_transfers = true
balances_are_summable = true
amount_decimal_places = 0
privacy_mode = "flexible"
allowed_t_types = ["init", "transfer", "split"]

[immutable.issuance]
validity_duration_range = ["P1Y", "P5Y"]
issuance_minimum_validity_duration = "P1Y"
additional_signatures_range = [2, 2]
allowed_signature_roles = ["guarantor"]

[immutable.custom_rules.broken_rule]
expression = "Voucher.nominal_value.amount <<<<< '5000'"
message = "Invalid"

[mutable]
revision = 1

[mutable.metadata]
issuer_name = "Minuto Association"
"#;
        let diag_json = parse_and_diagnose_standard(toml_sample).unwrap();
        let diag: StandardDiagnosticResult = serde_json::from_str(&diag_json).unwrap();
        assert!(!diag.valid);
        assert!(!diag.errors.is_empty());
        assert_eq!(diag.cel_diagnostics.len(), 1);
        assert!(!diag.cel_diagnostics[0].valid);
    }

    #[test]
    fn test_diagnose_future_schema_version_rejected() {
        let toml_sample = r#"
schema_version = 2

[immutable.identity]
uuid = "123e4567-e89b-12d3-a456-426614174000"
name = "Future Standard"
"#;
        let diag_json = parse_and_diagnose_standard(toml_sample).unwrap();
        let diag: StandardDiagnosticResult = serde_json::from_str(&diag_json).unwrap();
        assert!(!diag.valid);
        assert!(
            diag.errors
                .iter()
                .any(|e| e.contains("VoucherStandardDefinition") && e.contains("format version 2")),
            "expected future format diagnostic, got errors: {:?}",
            diag.errors
        );
    }

    #[test]
    fn fix_19a_4_tampered_signed_standard_sets_valid_false_and_error() {
        let signed_toml = include_str!("../../../voucher_standards/freetaler_v1/standard.toml");
        assert!(signed_toml.contains("unit = \"Taler\""));
        let tampered_toml = signed_toml.replacen("unit = \"Taler\"", "unit = \"TamperedTaler\"", 1);

        let diag_json = parse_and_diagnose_standard(&tampered_toml).unwrap();
        let diag: StandardDiagnosticResult = serde_json::from_str(&diag_json).unwrap();
        assert!(diag.is_signed);
        assert_eq!(diag.signature_valid, Some(false));
        assert!(
            !diag.valid,
            "signed standard with invalid signature must set valid == false"
        );
        assert!(
            !diag.errors.is_empty(),
            "signed standard with invalid signature must populate errors, got warnings: {:?}",
            diag.warnings
        );
    }

    #[test]
    fn test_sign_standard_impl_rejects_bad_schema_version_and_signs_v1() {
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        let signed_toml = include_str!("../../../voucher_standards/freetaler_v1/standard.toml");
        let (std_v1, _) = VoucherStandardDefinition::from_toml(signed_toml).unwrap();

        let mut std_zero = std_v1.clone();
        std_zero.schema_version = 0;
        let err_zero = sign_standard_impl(
            &serde_json::to_string(&std_zero).unwrap(),
            mnemonic,
            None,
            None,
        )
        .unwrap_err();
        assert!(
            err_zero.contains("Invalid voucher_standard schema_version 0"),
            "sign_standard_impl must reject schema_version 0, got: {err_zero}"
        );

        let mut std_future = std_v1.clone();
        std_future.schema_version = 2;
        let err_future = sign_standard_impl(
            &serde_json::to_string(&std_future).unwrap(),
            mnemonic,
            None,
            None,
        )
        .unwrap_err();
        assert!(
            err_future.contains("Unsupported") && err_future.contains("voucher_standard"),
            "sign_standard_impl must reject schema_version 2, got: {err_future}"
        );

        let valid_json = serde_json::to_string(&std_v1).unwrap();
        let out_json = sign_standard_impl(&valid_json, mnemonic, None, None).unwrap();
        let parsed: SignStandardResult = serde_json::from_str(&out_json).unwrap();
        let verified_json = verify_standard(&parsed.toml).unwrap();
        let verified: VerifyStandardResult = serde_json::from_str(&verified_json).unwrap();
        assert!(verified.valid);
    }

    #[test]
    fn test_s3_7_standard_summary_exposes_min_transfer_amount() {
        let mut toml_sample =
            include_str!("../../../voucher_standards/minuto_v1/standard.toml").to_string();
        if !toml_sample.contains("min_transfer_amount") {
            toml_sample = toml_sample.replacen(
                "allow_partial_transfers = true",
                "allow_partial_transfers = true\nmin_transfer_amount = \"10\"",
                1,
            );
        }
        let diag_json = parse_and_diagnose_standard(&toml_sample).unwrap();
        let diag: StandardDiagnosticResult = serde_json::from_str(&diag_json).unwrap();
        let summary = diag.summary.expect("summary must be populated");
        assert_eq!(
            summary.min_transfer_amount.as_deref(),
            Some("10"),
            "StandardSummary must expose exact min_transfer_amount when set in standard"
        );
    }

    #[test]
    fn m7e_sanitize_preserves_valid_toml_with_header_brackets_and_backticks() {
        let valid_toml = "# [v1] Official Standard Header\nschema_version = 1\n\n[mutable.i18n.en]\ndescription = \"\"\"\nExample:\n```text\nhello\n```\n\"\"\"\n";
        let clean = sanitize_toml_content(valid_toml);
        assert_eq!(
            clean,
            valid_toml.trim(),
            "M7e: valid TOML containing header [brackets] or triple-backticks in strings must not be mangled"
        );
    }

    #[test]
    fn m7e_parse_and_diagnose_separates_valid_signature_from_invariant_error() {
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        let signed_toml = include_str!("../../../voucher_standards/freetaler_v1/standard.toml");
        let (mut std_def, _) = VoucherStandardDefinition::from_toml(signed_toml).unwrap();
        let (pk, sk) =
            crypto::derive_ed25519_keypair(mnemonic, None, MnemonicLanguage::English).unwrap();
        std_def.immutable.identity.issuer_id = crypto::create_user_id(&pk).unwrap();
        // Inject a broken CEL rule, then cryptographically sign the standard so signature IS valid
        // while invariants/CEL fail.
        std_def.immutable.custom_rules.insert(
            "bad_rule".to_string(),
            human_money_core::models::voucher_standard_definition::DynamicRule {
                expression: "Voucher.amount <<<<< '1'".to_string(),
                message: "Broken".to_string(),
            },
        );
        std_def.sign(&sk).unwrap();
        let signed_bad_cel_toml = toml::to_string_pretty(&std_def).unwrap();

        let diag_json = parse_and_diagnose_standard(&signed_bad_cel_toml).unwrap();
        let diag: StandardDiagnosticResult = serde_json::from_str(&diag_json).unwrap();
        assert!(diag.is_signed);
        assert!(
            !diag.valid,
            "broken CEL rule must keep overall valid == false"
        );
        assert_eq!(
            diag.signature_valid,
            Some(true),
            "M7e: cryptographically valid signature must report signature_valid == Some(true) despite CEL/invariant error"
        );
        assert!(
            !diag
                .errors
                .iter()
                .any(|e| e.contains("Signatur ist ungültig")),
            "M7e: must not emit misleading invalid-signature error when signature is valid: {:?}",
            diag.errors
        );
    }

    #[test]
    fn m7e_mnemonic_functions_support_all_11_languages_and_german_signing() {
        for (code, expected) in [
            ("en", MnemonicLanguage::English),
            ("de", MnemonicLanguage::German),
            ("fr", MnemonicLanguage::French),
            ("es", MnemonicLanguage::Spanish),
            ("it", MnemonicLanguage::Italian),
            ("pt", MnemonicLanguage::Portuguese),
            ("cs", MnemonicLanguage::Czech),
            ("ja", MnemonicLanguage::Japanese),
            ("ko", MnemonicLanguage::Korean),
            ("zh-hans", MnemonicLanguage::ChineseSimplified),
            ("zh-hant", MnemonicLanguage::ChineseTraditional),
        ] {
            assert_eq!(parse_mnemonic_language(Some(code)).unwrap(), expected);
        }
        assert_eq!(
            parse_mnemonic_language(None).unwrap(),
            MnemonicLanguage::English
        );
        let err_lang = parse_mnemonic_language(Some("klingon")).unwrap_err();
        assert!(err_lang.contains("Unsupported mnemonic language"));

        let german_phrase = crypto::generate_mnemonic(12, MnemonicLanguage::German).unwrap();
        assert!(crypto::validate_mnemonic_phrase(&german_phrase, MnemonicLanguage::German).is_ok());

        let signed_toml = include_str!("../../../voucher_standards/freetaler_v1/standard.toml");
        let (std_v1, _) = VoucherStandardDefinition::from_toml(signed_toml).unwrap();
        let out_json = sign_standard_impl(
            &serde_json::to_string(&std_v1).unwrap(),
            &german_phrase,
            None,
            Some("german"),
        )
        .expect("M7e: German mnemonic must sign standards cleanly");
        let signed: SignStandardResult = serde_json::from_str(&out_json).unwrap();
        let verified: VerifyStandardResult =
            serde_json::from_str(&verify_standard(&signed.toml).unwrap()).unwrap();
        assert!(verified.valid);
    }
}
