//! # src/models/signature.rs
//!
//! Defines a generic wrapper structure for detached signatures,
//! needed for the signing workflow.

use crate::error::{ValidationError, VoucherCoreError};
use crate::models::profile::{PublicProfile, UserIdentity};
use crate::models::voucher::{Voucher, VoucherSignature};
use crate::services::crypto::ValidatedUserId;
use crate::services::utils::get_current_timestamp;
use serde::{Deserialize, Serialize};

/// Maximum permitted UTF-8 byte length for opaque `anchor_delegations_json` carried
/// inside an encrypted [`SigningRequestBundle`].
pub const MAX_ANCHOR_DELEGATIONS_JSON_BYTES: usize = 65_536;

/// Maximum permitted Unicode scalar count for an optional `VoucherSignature.statement`.
pub const MAX_SIGNATURE_STATEMENT_CHARS: usize = 200;
/// Maximum permitted UTF-8 byte length for an optional `VoucherSignature.statement`.
pub const MAX_SIGNATURE_STATEMENT_BYTES: usize = 256;

/// Checks bounded ticket count (`<= 1` for `N = 1`), unique server `lock_pub` keys, and individual ticket signatures.
pub(crate) fn validate_ticket_committee_bounds(
    tickets: &[humoco_proto::GenesisTicket],
) -> Result<(), VoucherCoreError> {
    if tickets.len() > 1 {
        return Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(format!(
                "DetachedSignature carries too many GenesisTickets ({} > 1)",
                tickets.len(),
            )),
        ));
    }
    let mut seen_lock_pubs = std::collections::HashSet::with_capacity(tickets.len());
    for ticket in tickets {
        if !seen_lock_pubs.insert(ticket.lock_pub) {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(
                    "DetachedSignature carries duplicate GenesisTicket lock_pub".to_string(),
                ),
            ));
        }
        if !ticket.verify() {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(
                    "Invalid GenesisTicket carried in DetachedSignature".to_string(),
                ),
            ));
        }
    }
    Ok(())
}

/// High-level semantic category of a signature role.
#[derive(Serialize, Deserialize, Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[serde(rename_all = "snake_case")]
pub enum RoleCategory {
    Liability,
    Authorization,
    Verification,
    Custody,
    Custom,
}

/// Canonical signature roles recognized across the HuMoCo ecosystem.
///
/// The wire field `VoucherSignature.role` remains an open `String` so standards
/// can define custom domain roles, while well-known roles provide standardized
/// semantics and UX/liability guarantees.
#[derive(Serialize, Deserialize, Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[serde(rename_all = "snake_case")]
pub enum KnownSignatureRole {
    Creator,
    Guarantor,
    Approver,
    Witness,
    Auditor,
    Trustee,
    Notary,
}

/// Machine-readable semantics for a signature role.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct SignatureRoleMetadata {
    pub role: String,
    pub category: RoleCategory,
    pub carries_liability: bool,
    pub allows_claim: bool,
}

const ALL_ADDITIONAL_KNOWN_ROLES: [KnownSignatureRole; 6] = [
    KnownSignatureRole::Guarantor,
    KnownSignatureRole::Approver,
    KnownSignatureRole::Witness,
    KnownSignatureRole::Auditor,
    KnownSignatureRole::Trustee,
    KnownSignatureRole::Notary,
];

impl KnownSignatureRole {
    /// Returns the canonical lowercase wire identifier for this role.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Creator => "creator",
            Self::Guarantor => "guarantor",
            Self::Approver => "approver",
            Self::Witness => "witness",
            Self::Auditor => "auditor",
            Self::Trustee => "trustee",
            Self::Notary => "notary",
        }
    }

    /// Parses a canonical role identifier (case-insensitive, trimmed).
    pub fn parse(role: &str) -> Option<Self> {
        match role.trim().to_ascii_lowercase().as_str() {
            "creator" => Some(Self::Creator),
            "guarantor" => Some(Self::Guarantor),
            "approver" => Some(Self::Approver),
            "witness" => Some(Self::Witness),
            "auditor" => Some(Self::Auditor),
            "trustee" => Some(Self::Trustee),
            "notary" => Some(Self::Notary),
            _ => None,
        }
    }

    /// Returns the semantic category for this role.
    pub const fn category(self) -> RoleCategory {
        match self {
            Self::Creator | Self::Guarantor => RoleCategory::Liability,
            Self::Approver => RoleCategory::Authorization,
            Self::Witness | Self::Auditor | Self::Notary => RoleCategory::Verification,
            Self::Trustee => RoleCategory::Custody,
        }
    }

    /// Returns `true` if signing in this role creates direct financial liability.
    pub const fn carries_liability(self) -> bool {
        matches!(self, Self::Creator | Self::Guarantor)
    }

    /// Returns `true` if this role may be targeted by a `Tx_claim` default claim.
    pub const fn allows_claim(self) -> bool {
        matches!(self, Self::Guarantor)
    }

    /// Lists all canonical co-signer roles (excluding the reserved `creator` role).
    pub const fn all_additional() -> &'static [KnownSignatureRole] {
        &ALL_ADDITIONAL_KNOWN_ROLES
    }

    /// Returns the full metadata descriptor for this canonical role.
    pub fn metadata(self) -> SignatureRoleMetadata {
        SignatureRoleMetadata {
            role: self.as_str().to_string(),
            category: self.category(),
            carries_liability: self.carries_liability(),
            allows_claim: self.allows_claim(),
        }
    }
}

impl SignatureRoleMetadata {
    /// Resolves metadata for any wire role string (canonical or custom).
    pub fn for_role(role: &str) -> Self {
        if let Some(known) = KnownSignatureRole::parse(role) {
            known.metadata()
        } else {
            Self {
                role: role.to_string(),
                category: RoleCategory::Custom,
                carries_liability: false,
                allows_claim: false,
            }
        }
    }
}

fn is_forbidden_statement_char(c: char) -> bool {
    c.is_control()
        || matches!(
            c,
            '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}' | '\u{200E}' | '\u{200F}' | '\u{061C}'
        )
}

/// Validates and normalizes an optional `VoucherSignature.statement`.
///
/// Trims leading/trailing whitespace and collapses empty values to `None`.
/// Rejects control characters, Unicode BiDi overrides, and inputs exceeding
/// `MAX_SIGNATURE_STATEMENT_CHARS` (200) or `MAX_SIGNATURE_STATEMENT_BYTES` (256).
pub fn validate_and_normalize_signature_statement(
    raw: Option<&str>,
) -> Result<Option<String>, VoucherCoreError> {
    let Some(s) = raw else {
        return Ok(None);
    };
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    if trimmed.chars().any(is_forbidden_statement_char) {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidSignatureStatement(
                "Statement contains forbidden control or directional formatting characters"
                    .to_string(),
            ),
        ));
    }
    let char_count = trimmed.chars().count();
    if char_count > MAX_SIGNATURE_STATEMENT_CHARS {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidSignatureStatement(format!(
                "Statement exceeds maximum length ({} > {} chars)",
                char_count, MAX_SIGNATURE_STATEMENT_CHARS
            )),
        ));
    }
    if trimmed.len() > MAX_SIGNATURE_STATEMENT_BYTES {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidSignatureStatement(format!(
                "Statement exceeds maximum UTF-8 size ({} > {} bytes)",
                trimmed.len(),
                MAX_SIGNATURE_STATEMENT_BYTES
            )),
        ));
    }
    Ok(Some(trimmed.to_string()))
}

/// Validates an already-attached `VoucherSignature.statement` fail-closed,
/// rejecting invalid characters/bounds as well as unnormalized whitespace or empty strings.
pub(crate) fn validate_attached_signature_statement(
    statement: Option<&str>,
) -> Result<(), VoucherCoreError> {
    let Some(raw) = statement else {
        return Ok(());
    };
    let normalized = validate_and_normalize_signature_statement(Some(raw))?;
    if normalized.as_deref() != Some(raw) {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidSignatureStatement(
                "Attached signature statement must be non-empty and trimmed".to_string(),
            ),
        ));
    }
    Ok(())
}

/// Current canonical schema version for `SigningRequestBundle` payloads.
pub const CURRENT_SIGNING_REQUEST_SCHEMA_VERSION: u32 = 1;

/// Current canonical schema version for `DetachedSignature` payloads.
pub const CURRENT_DETACHED_SIGNATURE_SCHEMA_VERSION: u32 = 1;

/// Canonical encrypted payload for `PayloadType::VoucherForSigning` (`.ask`) containers.
///
/// Bundles the voucher submitted for co-signing together with optional Layer-2
/// [`humoco_proto::AnchorManifest`] and opaque `anchor_delegations_json` sidecars
/// inside the AEAD-encrypted and creator-signed `SecureContainer`, eliminating
/// cleartext metadata leakage in the outer envelope.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct SigningRequestBundle {
    /// Wire schema version (`1`).
    pub schema_version: u32,
    /// The voucher submitted to a guarantor or co-signer.
    pub voucher: Voucher,
    /// Optional verified Layer-2 anchor manifest matching `voucher.layer2_anchor`.
    /// Must be `None` when `voucher.layer2_anchor.is_none()`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anchor_manifest: Option<humoco_proto::AnchorManifest>,
    /// Optional opaque JSON array of signed server delegations (bounded to
    /// [`MAX_ANCHOR_DELEGATIONS_JSON_BYTES`]). Must be `None` when
    /// `voucher.layer2_anchor.is_none()`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anchor_delegations_json: Option<String>,
}

/// Validates byte bounds and normalizes empty/whitespace `anchor_delegations_json` to `None`.
pub fn normalize_anchor_delegations_json(
    raw: Option<&str>,
) -> Result<Option<String>, VoucherCoreError> {
    let Some(s) = raw else {
        return Ok(None);
    };
    if s.len() > MAX_ANCHOR_DELEGATIONS_JSON_BYTES {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "anchor_delegations_json exceeds maximum size ({} > {} bytes)",
                s.len(),
                MAX_ANCHOR_DELEGATIONS_JSON_BYTES
            )),
        ));
    }
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    Ok(Some(trimmed.to_string()))
}

impl SigningRequestBundle {
    /// Deserializes a `SigningRequestBundle` from JSON bytes, surfacing future bundle or nested voucher versions.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, VoucherCoreError> {
        crate::services::utils::deserialize_versioned_json(
            bytes,
            "signing_request_bundle",
            CURRENT_SIGNING_REQUEST_SCHEMA_VERSION,
            |bundle: &SigningRequestBundle| {
                crate::services::utils::check_schema_version(
                    "signing_request_bundle",
                    bundle.schema_version,
                    CURRENT_SIGNING_REQUEST_SCHEMA_VERSION,
                )?;
                crate::services::utils::check_schema_version(
                    "voucher",
                    bundle.voucher.schema_version,
                    crate::models::voucher::CURRENT_VOUCHER_SCHEMA_VERSION,
                )
            },
        )
    }

    /// Enforces fail-closed invariants on `anchor_manifest` and `anchor_delegations_json`
    /// and normalizes empty/whitespace delegation strings to `None`.
    pub fn validate_and_normalize(&mut self) -> Result<(), VoucherCoreError> {
        for sig in &self.voucher.signatures {
            validate_attached_signature_statement(sig.statement.as_deref())?;
        }
        self.anchor_delegations_json =
            normalize_anchor_delegations_json(self.anchor_delegations_json.as_deref())?;

        match self.voucher.layer2_anchor {
            None => {
                if self.anchor_manifest.is_some() {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::InvalidTransaction(
                            "SigningRequestBundle cannot carry anchor_manifest for unanchored (N=0) voucher"
                                .to_string(),
                        ),
                    ));
                }
                if self.anchor_delegations_json.is_some() {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::InvalidTransaction(
                            "SigningRequestBundle cannot carry anchor_delegations_json for unanchored (N=0) voucher"
                                .to_string(),
                        ),
                    ));
                }
            }
            Some(aid) => {
                if let Some(ref manifest) = self.anchor_manifest {
                    crate::services::l2_gateway::validate_external_manifest(
                        &aid,
                        manifest,
                        Some(&self.voucher),
                    )?;
                }
            }
        }

        Ok(())
    }
}

/// Detached signature payload transported inside a `SecureContainer` when a signer
/// (e.g. guarantor, notary, witness) returns a co-signature and optional single-voucher
/// bound `GenesisTicket`s for co-signer-nominated Sync Lock servers.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct DetachedSignature {
    /// Wire schema version (`1`).
    pub schema_version: u32,
    pub signature: VoucherSignature,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub genesis_tickets: Vec<humoco_proto::GenesisTicket>,
}

impl DetachedSignature {
    /// Creates an unsigned/pending `DetachedSignature` wrapping `signature` with no attached tickets.
    pub fn new(signature: VoucherSignature) -> Self {
        Self {
            schema_version: CURRENT_DETACHED_SIGNATURE_SCHEMA_VERSION,
            signature,
            genesis_tickets: Vec::new(),
        }
    }

    /// Deserializes a `DetachedSignature` from JSON bytes, surfacing future schema versions.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, VoucherCoreError> {
        crate::services::utils::deserialize_versioned_json(
            bytes,
            "detached_signature",
            CURRENT_DETACHED_SIGNATURE_SCHEMA_VERSION,
            |sig: &DetachedSignature| {
                crate::services::utils::check_schema_version(
                    "detached_signature",
                    sig.schema_version,
                    CURRENT_DETACHED_SIGNATURE_SCHEMA_VERSION,
                )
            },
        )
    }

    /// Attaches bound server `GenesisTicket`s to this `DetachedSignature`.
    pub fn with_genesis_tickets(
        mut self,
        genesis_tickets: Vec<humoco_proto::GenesisTicket>,
    ) -> Self {
        self.genesis_tickets = genesis_tickets;
        self
    }

    /// Returns a reference to the inner `VoucherSignature`.
    pub fn inner(&self) -> &VoucherSignature {
        &self.signature
    }

    /// Consumes the wrapper and returns the inner `VoucherSignature`.
    pub fn into_inner(self) -> VoucherSignature {
        self.signature
    }

    /// Completes and signs a `DetachedSignature`.
    ///
    /// This function takes a partially populated `DetachedSignature` object,
    /// fills the cryptographic fields (`signature_id`, `signature`, `signature_time`),
    /// and returns the complete, signed object.
    ///
    /// # Arguments
    /// * `signer_identity` - The identity of the signer.
    /// * `details` - The optional `PublicProfile` of the signer.
    /// * `voucher_id` - The voucher ID to which the signature relates.
    /// * `init_t_id` - The transaction ID of the genesis (init) transaction.
    ///
    /// # Returns
    /// A `Result` containing the completed `DetachedSignature`.
    pub fn complete_and_sign(
        self,
        signer_identity: &UserIdentity,
        details: Option<PublicProfile>,
        voucher_id: &str,
        init_t_id: &str,
    ) -> Result<Self, VoucherCoreError> {
        self.complete_and_sign_inner(signer_identity, details, voucher_id, init_t_id, None)
    }

    /// Completes and signs a detached signature while enforcing creation/expiry bounds (`#9`, `#15`):
    /// - Rejects already-expired drafts (`now > valid_until`).
    /// - If the creator's clock is slightly ahead (`now < creation_date` within `MAX_FUTURE_GRACE_PERIOD_SECONDS`),
    ///   clamps `signature_time` to `creation_date + 1ms` so F2F signing succeeds cleanly without
    ///   violating `signature_time >= creation_date`.
    pub fn complete_and_sign_with_bounds(
        self,
        signer_identity: &UserIdentity,
        details: Option<PublicProfile>,
        voucher_id: &str,
        init_t_id: &str,
        creation_date: &str,
        valid_until: &str,
    ) -> Result<Self, VoucherCoreError> {
        self.complete_and_sign_inner(
            signer_identity,
            details,
            voucher_id,
            init_t_id,
            Some((creation_date, valid_until)),
        )
    }

    fn complete_and_sign_inner(
        mut self,
        signer_identity: &UserIdentity,
        details: Option<PublicProfile>,
        voucher_id: &str,
        init_t_id: &str,
        time_bounds: Option<(&str, &str)>,
    ) -> Result<Self, VoucherCoreError> {
        let role = self.signature.role.as_str();
        if role.is_empty() || role.trim() != role || role.eq_ignore_ascii_case("creator") {
            return Err(VoucherCoreError::MismatchedSignatureData(
                "Detached signatures must specify a non-empty, trimmed, non-'creator' role"
                    .to_string(),
            ));
        }

        if let Some(ref d) = self.signature.details {
            d.validate_geo()?;
            d.validate_gender()?;
        }

        validate_ticket_committee_bounds(&self.genesis_tickets)?;

        {
            let sig = &mut self.signature;
            sig.signer_id = signer_identity.user_id.clone();
            sig.voucher_id = voucher_id.to_string();

            // If details parameter is Some, use it to complete the signature by merging
            // with existing details, giving priority to values in the details parameter.
            // If details parameter is None, explicitly clear the details (e.g., for include_details=false).
            match &details {
                Some(profile_details) => match &sig.details {
                    Some(sig_details) => {
                        let PublicProfile {
                            protocol_version,
                            id,
                            first_name,
                            last_name,
                            organization,
                            community,
                            address,
                            gender,
                            email,
                            phone,
                            geo,
                            url,
                            service_offer,
                            needs,
                            picture_url,
                        } = profile_details;
                        let mut merged_details = sig_details.clone();

                        if let Some(v) = protocol_version {
                            merged_details.protocol_version = Some(v.clone());
                        }
                        if let Some(v) = id {
                            merged_details.id = Some(v.clone());
                        }
                        if let Some(v) = first_name {
                            merged_details.first_name = Some(v.clone());
                        }
                        if let Some(v) = last_name {
                            merged_details.last_name = Some(v.clone());
                        }
                        if let Some(v) = organization {
                            merged_details.organization = Some(v.clone());
                        }
                        if let Some(v) = community {
                            merged_details.community = Some(v.clone());
                        }
                        if let Some(v) = address {
                            merged_details.address = Some(v.clone());
                        }
                        if let Some(v) = gender {
                            merged_details.gender = Some(v.clone());
                        }
                        if let Some(v) = email {
                            merged_details.email = Some(v.clone());
                        }
                        if let Some(v) = phone {
                            merged_details.phone = Some(v.clone());
                        }
                        if !geo.is_empty() {
                            merged_details.geo = geo.clone();
                        }
                        if let Some(v) = url {
                            merged_details.url = Some(v.clone());
                        }
                        if let Some(v) = service_offer {
                            merged_details.service_offer = Some(v.clone());
                        }
                        if let Some(v) = needs {
                            merged_details.needs = Some(v.clone());
                        }
                        if let Some(v) = picture_url {
                            merged_details.picture_url = Some(v.clone());
                        }

                        sig.details = Some(merged_details);
                    }
                    None => {
                        sig.details = Some(profile_details.clone());
                    }
                },
                None => {
                    sig.details = None;
                }
            }
            if let Some(ref d) = sig.details {
                d.validate_geo()?;
                d.validate_gender()?;
            }
            sig.statement = validate_and_normalize_signature_statement(sig.statement.as_deref())?;
        }

        // Reset cryptographic fields and determine timestamp uniformly
        let signature_time = if let Some((creation_date, valid_until)) = time_bounds {
            let now = crate::services::utils::now_utc();
            let creation_dt = crate::services::utils::parse_rfc3339_utc(creation_date)?;
            let valid_until_dt = crate::services::utils::parse_rfc3339_utc(valid_until)?;
            if now > valid_until_dt {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::InvalidTimeOrder {
                        entity: "DetachedSignature".to_string(),
                        id: voucher_id.to_string(),
                        time1: now.to_rfc3339(),
                        time2: valid_until.to_string(),
                    },
                ));
            }
            let sig_dt = if now <= creation_dt {
                if creation_dt.signed_duration_since(now)
                    > chrono::Duration::seconds(
                        crate::services::utils::MAX_FUTURE_GRACE_PERIOD_SECONDS,
                    )
                {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::InvalidTimeOrder {
                            entity: "DetachedSignature".to_string(),
                            id: voucher_id.to_string(),
                            time1: creation_date.to_string(),
                            time2: now.to_rfc3339(),
                        },
                    ));
                }
                let clamped = creation_dt + chrono::Duration::milliseconds(1);
                if clamped > valid_until_dt {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::InvalidTimeOrder {
                            entity: "DetachedSignature".to_string(),
                            id: voucher_id.to_string(),
                            time1: clamped.to_rfc3339(),
                            time2: valid_until.to_string(),
                        },
                    ));
                }
                clamped
            } else {
                now
            };
            let mut formatted = sig_dt.to_rfc3339_opts(chrono::SecondsFormat::Micros, true);
            if let Ok(parsed) = crate::services::utils::parse_rfc3339_utc(&formatted)
                && parsed < creation_dt
            {
                let bumped = creation_dt + chrono::Duration::milliseconds(1);
                if bumped > valid_until_dt {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::InvalidTimeOrder {
                            entity: "DetachedSignature".to_string(),
                            id: voucher_id.to_string(),
                            time1: bumped.to_rfc3339(),
                            time2: valid_until.to_string(),
                        },
                    ));
                }
                formatted = bumped.to_rfc3339_opts(chrono::SecondsFormat::Micros, true);
            }
            formatted
        } else {
            get_current_timestamp()
        };
        self.signature.signature_time = signature_time;
        let signature_id = self.signature.calculate_signature_id(init_t_id)?;
        let digital_signature = crate::services::crypto::sign_ed25519_domain(
            &signer_identity.signing_key,
            crate::services::crypto::SIG_DOMAIN_VOUCHER_SIG,
            signature_id.as_bytes(),
        );
        let signature_str = bs58::encode(digital_signature.to_bytes()).into_string();

        self.signature.signature_id = signature_id;
        self.signature.signature = signature_str;

        Ok(self)
    }

    /// Validates the cryptographic integrity of a `DetachedSignature` and any attached `GenesisTicket`s.
    ///
    /// Checks whether `signature_id` matches metadata, whether
    /// the digital `signature` is valid, and whether all attached `genesis_tickets` verify.
    ///
    /// # Arguments
    /// * `init_t_id` - The transaction ID of the genesis (init) transaction.
    ///
    /// # Returns
    /// An empty `Result` if validation succeeds.
    pub fn validate(&self, init_t_id: &str) -> Result<(), VoucherCoreError> {
        let role = self.signature.role.as_str();
        if role.is_empty() || role.trim() != role || role.eq_ignore_ascii_case("creator") {
            return Err(VoucherCoreError::MismatchedSignatureData(
                "Detached signatures must specify a non-empty, trimmed, non-'creator' role"
                    .to_string(),
            ));
        }

        if let Some(ref d) = self.signature.details {
            d.validate_geo()?;
            d.validate_gender()?;
        }
        validate_attached_signature_statement(self.signature.statement.as_deref())?;

        validate_ticket_committee_bounds(&self.genesis_tickets)?;

        // #8 (Law 4): Reject future-dated detached signatures beyond the central clock grace window.
        crate::services::utils::verify_not_far_in_future(
            &self.signature.signature_time,
            "DetachedSignature",
            &self.signature.signature_id,
        )?;

        // --- BYPASS CHECK START ---
        #[cfg(feature = "test-utils")]
        {
            if crate::is_signature_bypass_active() {
                return Ok(());
            }
        }
        // --- BYPASS CHECK END ---

        let sig = &self.signature;
        let signer_id = sig.signer_id.clone();
        let expected_sig_id = sig.signature_id.clone();
        let signature_b58 = sig.signature.clone();

        let calculated_sig_id = sig.calculate_signature_id(init_t_id)?;

        if calculated_sig_id != expected_sig_id {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidSignatureId(expected_sig_id),
            ));
        }

        let public_key = *ValidatedUserId::parse_exact(&signer_id)?.public_key();
        let signature_array = crate::services::crypto::decode_bs58_fixed::<64>(
            &signature_b58,
            "signature",
        )
        .map_err(|e| {
            VoucherCoreError::Validation(ValidationError::SignatureDecodeError(e.to_string()))
        })?;
        let signature = ed25519_dalek::Signature::from_bytes(&signature_array);

        if !crate::services::crypto::verify_ed25519_domain(
            &public_key,
            crate::services::crypto::SIG_DOMAIN_VOUCHER_SIG,
            expected_sig_id.as_bytes(),
            &signature,
        ) {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidSignature {
                    signer_id: signer_id.to_string(),
                },
            ));
        }

        Ok(())
    }
}
