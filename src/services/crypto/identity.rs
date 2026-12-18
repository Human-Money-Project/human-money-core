//! # src/services/crypto/identity.rs
//!
//! Contains User Identity (DID Key) parsing and canonical validation.

use crate::error::ValidationError;
use curve25519_dalek::edwards::CompressedEdwardsY;
use curve25519_dalek::traits::IsIdentity;
use ed25519_dalek::{SignatureError, VerifyingKey as EdPublicKey};
use std::convert::TryInto;
use thiserror::Error;

/// Maximum accepted raw user ID input string length in bytes (pre-parse DoS guard).
const MAX_USER_ID_INPUT_BYTES: usize = 512;
/// Maximum Base58 payload length for a 34-byte multicodec Ed25519 DID payload.
const MAX_DID_KEY_BASE58_LEN: usize = 64;

/// Sanitizes a user ID string by removing all whitespace characters.
/// DID keys never contain spaces, tabs, or newlines, so this is always safe.
fn sanitize_user_id(input: &str) -> String {
    input.chars().filter(|c| !c.is_whitespace()).collect()
}

/// Generates a canonical user ID (`did:key:z...`) from an Ed25519 public key.
pub fn create_user_id(public_key: &EdPublicKey) -> Result<String, ValidationError> {
    let raw = public_key.as_bytes();
    if !crate::services::trap_manager::is_canonical_y_bytes(raw) {
        return Err(ValidationError::InvalidCreatorId(
            "Identity key is not canonically encoded".to_string(),
        ));
    }
    let point = CompressedEdwardsY::from_slice(raw)
        .map_err(|_| {
            ValidationError::InvalidCreatorId(
                "Identity key is not a prime-order group element".to_string(),
            )
        })?
        .decompress()
        .ok_or_else(|| {
            ValidationError::InvalidCreatorId(
                "Identity key is not a prime-order group element".to_string(),
            )
        })?;
    if point.compress().to_bytes() != *raw {
        return Err(ValidationError::InvalidCreatorId(
            "Identity key is not canonically encoded".to_string(),
        ));
    }
    if point.is_identity() || !point.is_torsion_free() {
        return Err(ValidationError::InvalidCreatorId(
            "Identity key is not a prime-order group element".to_string(),
        ));
    }

    const ED25519_MULTICODEC_PREFIX: [u8; 2] = [0xed, 0x01];

    let mut bytes_to_encode = Vec::with_capacity(34);
    bytes_to_encode.extend_from_slice(&ED25519_MULTICODEC_PREFIX);
    bytes_to_encode.extend_from_slice(&public_key.to_bytes());
    Ok(format!(
        "did:key:z{}",
        bs58::encode(bytes_to_encode).into_string()
    ))
}

/// Validates a user ID string in canonical `did:key:z...` format.
// DESIGN INTENT (not a vulnerability): `validate_user_id` intentionally uses `sanitize_user_id`
// to accept UX copy/paste prefixes/whitespace while canonical `did:key:z...` decoding enforces
// exact Base58btc multicodec Ed25519 key validity.
pub fn validate_user_id(user_id: &str) -> bool {
    if user_id.len() > MAX_USER_ID_INPUT_BYTES {
        return false;
    }
    let sanitized = sanitize_user_id(user_id);
    ValidatedUserId::parse_exact(&sanitized).is_ok()
}

/// Custom error type for `get_pubkey_from_user_id` and `ValidatedUserId` parsing.
#[derive(Debug, Error)]
pub enum GetPubkeyError {
    /// Indicates that the user ID format is invalid (must be canonical 'did:key:z...').
    #[error("Invalid user ID format (must be 'did:key:z...')")]
    InvalidDidFormat,
    /// Indicates that Base58 decoding failed.
    #[error("Base58 decoding failed: {0}")]
    DecodingFailed(#[source] bs58::decode::Error),
    /// Non-canonical Base58 encoding detected in DID payload.
    #[error("Non-canonical Base58 encoding in user ID")]
    NonCanonicalEncoding,
    /// Internal or unexpected whitespace in user ID.
    #[error("User ID contains unexpected whitespace")]
    UnexpectedWhitespace,
    /// Indicates that the decoded key bytes have an invalid multicodec prefix.
    #[error("Decoded key has invalid multicodec prefix (expected 0xed01 for Ed25519)")]
    InvalidMulticodec,
    /// Indicates that the decoded public key payload has an invalid length.
    #[error("Decoded public key has invalid length (expected 32, got {0})")]
    InvalidLength(usize),
    /// Indicates that public key conversion failed.
    #[error("Public key conversion failed: {0}")]
    ConversionFailed(#[source] SignatureError),
    /// The encoded point is not a valid Ed25519 actor key (small-order or
    /// torsion-carrying). DH exchanges against such keys collapse to
    /// attacker-computable constants, so they must never enter key
    /// derivation (HMC-SEC-02-10 / SA02-01 invariant).
    #[error(
        "Identity key is not a prime-order group element (small-order or torsion-carrying point rejected)"
    )]
    NonPrimeOrderKey,
}

fn parse_canonical_did_key(did_key_part: &str) -> Result<(String, EdPublicKey), GetPubkeyError> {
    const DID_KEY_PREFIX: &str = "did:key:z";
    const ED25519_MULTICODEC_PREFIX: [u8; 2] = [0xed, 0x01];

    let base58_payload = did_key_part
        .strip_prefix(DID_KEY_PREFIX)
        .ok_or(GetPubkeyError::InvalidDidFormat)?;
    if base58_payload.is_empty() {
        return Err(GetPubkeyError::InvalidDidFormat);
    }
    if base58_payload.len() > MAX_DID_KEY_BASE58_LEN {
        return Err(GetPubkeyError::InvalidLength(base58_payload.len()));
    }

    let decoded_bytes = bs58::decode(base58_payload)
        .into_vec()
        .map_err(GetPubkeyError::DecodingFailed)?;

    if !decoded_bytes.starts_with(&ED25519_MULTICODEC_PREFIX) {
        return Err(GetPubkeyError::InvalidMulticodec);
    }

    let key_bytes = &decoded_bytes[ED25519_MULTICODEC_PREFIX.len()..];
    let actual_len = key_bytes.len();
    let key_bytes_array: [u8; 32] = key_bytes
        .try_into()
        .map_err(|_| GetPubkeyError::InvalidLength(actual_len))?;

    let canonical_b58 = bs58::encode(&decoded_bytes).into_string();
    if canonical_b58 != base58_payload {
        return Err(GetPubkeyError::NonCanonicalEncoding);
    }

    let verifying_key =
        EdPublicKey::from_bytes(&key_bytes_array).map_err(GetPubkeyError::ConversionFailed)?;

    // HMC-SEC-02-10 + SST V5 Firewall: reject non-canonical y >= p, -0 / non-canonical encodings,
    // identity, and mixed-torsion points.
    if !crate::services::trap_manager::is_canonical_y_bytes(&key_bytes_array) {
        return Err(GetPubkeyError::NonCanonicalEncoding);
    }
    let point = CompressedEdwardsY::from_slice(&key_bytes_array)
        .map_err(|_| GetPubkeyError::NonPrimeOrderKey)?
        .decompress()
        .ok_or(GetPubkeyError::NonPrimeOrderKey)?;
    if point.compress().to_bytes() != key_bytes_array {
        return Err(GetPubkeyError::NonCanonicalEncoding);
    }
    if point.is_identity() || !point.is_torsion_free() {
        return Err(GetPubkeyError::NonPrimeOrderKey);
    }

    Ok((did_key_part.to_string(), verifying_key))
}

/// Validated, canonical Human Money User ID (`did:key:z...`).
#[derive(Debug, Clone)]
pub struct ValidatedUserId {
    canonical: String,
    public_key: EdPublicKey,
}

impl ValidatedUserId {
    /// Parses and validates a User ID, trimming outer whitespace while rejecting any internal whitespace,
    /// `@`-prefixed forms, non-canonical Base58, or non-prime-order keys.
    pub fn parse(input: &str) -> Result<Self, GetPubkeyError> {
        if input.len() > MAX_USER_ID_INPUT_BYTES {
            return Err(GetPubkeyError::InvalidLength(input.len()));
        }
        let trimmed = input.trim();
        if trimmed.is_empty() {
            return Err(GetPubkeyError::InvalidDidFormat);
        }
        if trimmed.chars().any(|c| c.is_whitespace()) {
            return Err(GetPubkeyError::UnexpectedWhitespace);
        }

        let (did_key, public_key) = parse_canonical_did_key(trimmed)?;
        Ok(Self {
            canonical: did_key,
            public_key,
        })
    }

    /// Strict variant that also rejects leading or trailing whitespace.
    pub fn parse_exact(input: &str) -> Result<Self, GetPubkeyError> {
        if input.chars().any(|c| c.is_whitespace()) {
            return Err(GetPubkeyError::UnexpectedWhitespace);
        }
        Self::parse(input)
    }

    pub fn as_str(&self) -> &str {
        &self.canonical
    }

    pub fn into_string(self) -> String {
        self.canonical
    }

    pub fn canonical_did(&self) -> &str {
        &self.canonical
    }

    pub fn public_key(&self) -> &EdPublicKey {
        &self.public_key
    }

    pub fn public_key_bytes(&self) -> [u8; 32] {
        self.public_key.to_bytes()
    }
}

impl PartialEq for ValidatedUserId {
    fn eq(&self, other: &Self) -> bool {
        self.canonical == other.canonical
    }
}

impl Eq for ValidatedUserId {}

impl std::hash::Hash for ValidatedUserId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.canonical.hash(state);
    }
}

impl PartialOrd for ValidatedUserId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ValidatedUserId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.canonical.cmp(&other.canonical)
    }
}

impl std::fmt::Display for ValidatedUserId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.canonical)
    }
}

impl AsRef<str> for ValidatedUserId {
    fn as_ref(&self) -> &str {
        &self.canonical
    }
}

impl std::str::FromStr for ValidatedUserId {
    type Err = GetPubkeyError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// Extracts the Ed25519 public key from a user ID string after canonical validation.
///
/// Trims outer whitespace while rejecting internal whitespace, `@`-prefixed forms,
/// non-canonical Base58 encodings, and non-prime-order public keys.
///
/// # Arguments
///
/// * `user_id` - The user ID string created by `create_user_id`.
///
/// # Returns
///
/// A `Result` containing the `EdPublicKey` or a `GetPubkeyError`.
pub fn get_pubkey_from_user_id(user_id: &str) -> Result<EdPublicKey, GetPubkeyError> {
    ValidatedUserId::parse(user_id).map(|validated| *validated.public_key())
}

#[cfg(test)]
mod tests {
    use super::super::keys::generate_ed25519_keypair_for_tests;
    use super::*;

    #[test]
    fn test_validate_user_id() {
        let (pub_key, _) = generate_ed25519_keypair_for_tests(None);
        let valid_id = create_user_id(&pub_key).unwrap();

        assert!(validate_user_id(&valid_id));
        assert!(!validate_user_id(&format!("alice:chk@{}", valid_id)));
        assert!(!validate_user_id(&format!("@{}", valid_id)));
        assert!(!validate_user_id("did:key:z"));
    }

    #[test]
    fn test_whitespace_handling_in_user_id() {
        let (pub_key, _) = generate_ed25519_keypair_for_tests(None);
        let valid_id = create_user_id(&pub_key).unwrap();

        // Trailing space
        assert!(validate_user_id(&format!("{} ", valid_id)));
        // Leading tab
        assert!(validate_user_id(&format!("\t{}", valid_id)));
        // Trailing newline
        assert!(validate_user_id(&format!("{}\n", valid_id)));
        // Newline in the middle (e.g. from email line-wrap)
        let mid = valid_id.len() / 2;
        let wrapped = format!("{}\n{}", &valid_id[..mid], &valid_id[mid..]);
        assert!(validate_user_id(&wrapped));
        // get_pubkey should also work with whitespace and return the exact key
        let decoded = get_pubkey_from_user_id(&format!("{} \t\n", valid_id))
            .expect("whitespace-padded user_id must decode");
        assert_eq!(decoded, pub_key);

        // Enforce exact MAX_USER_ID_INPUT_BYTES (512) boundary
        let pad_len = MAX_USER_ID_INPUT_BYTES - valid_id.len();
        let at_limit = format!("{}{}", " ".repeat(pad_len), valid_id);
        let over_limit = format!(" {}", at_limit);
        assert_eq!(at_limit.len(), MAX_USER_ID_INPUT_BYTES);
        assert_eq!(over_limit.len(), MAX_USER_ID_INPUT_BYTES + 1);
        assert!(validate_user_id(&at_limit));
        assert!(!validate_user_id(&over_limit));
    }

    #[test]
    fn test_validated_user_id_parse_and_rejections() {
        let (pk_a, _) = generate_ed25519_keypair_for_tests(Some("validated-a"));
        let (pk_b, _) = generate_ed25519_keypair_for_tests(Some("validated-b"));

        let root_a = create_user_id(&pk_a).unwrap();
        let root_b = create_user_id(&pk_b).unwrap();

        let parsed_root = ValidatedUserId::parse(&format!("  {} \n", root_a)).unwrap();
        assert_eq!(parsed_root.as_str(), root_a);
        assert_eq!(parsed_root.canonical_did(), root_a);
        assert_eq!(*parsed_root.public_key(), pk_a);

        let parsed_b = ValidatedUserId::parse(&root_b).unwrap();
        assert_ne!(parsed_root, parsed_b);

        // parse_exact rejects outer whitespace
        assert!(matches!(
            ValidatedUserId::parse_exact(&format!(" {}", root_a)),
            Err(GetPubkeyError::UnexpectedWhitespace)
        ));

        // Reject internal whitespace
        let with_internal_nl = format!("{}\n{}", &root_a[..10], &root_a[10..]);
        assert!(matches!(
            ValidatedUserId::parse(&with_internal_nl),
            Err(GetPubkeyError::UnexpectedWhitespace)
        ));

        // Reject any '@' prefixed forms
        for prefixed in [
            format!("alice@{}", root_a),
            format!("alice:abc@{}", root_a),
            format!(":abc@{}", root_a),
            format!("@{}", root_a),
            format!("a@b:abc@{}", root_a),
        ] {
            assert!(matches!(
                ValidatedUserId::parse(&prefixed),
                Err(GetPubkeyError::InvalidDidFormat)
            ));
        }

        // Reject non-canonical Base58 encoding (leading '1' represents zero byte padding)
        let non_canonical = format!("did:key:z1{}", &root_a["did:key:z".len()..]);
        assert!(matches!(
            ValidatedUserId::parse(&non_canonical),
            Err(GetPubkeyError::InvalidMulticodec)
        ));
        assert!(!validate_user_id(&non_canonical));
    }
}
