//! # Cryptographic Domain Separators
//!
//! This module centralizes all salt, label, and info strings used for
//! domain separation in cryptographic operations.
//!
//! ## Important
//! These constants are cryptographically bound. Changing any of these
//! values breaks compatibility with existing keys and data.
//! Changes require a new protocol version.

/// SLIP-0010 master key derivation: Standard HMAC key for Ed25519.
/// Corresponds to SLIP-0010 standard: `HMAC-SHA512(key="ed25519 seed", data=seed)`.
pub const SLIP10_ED25519_SEED_LABEL: &[u8] = b"ed25519 seed";

/// HKDF label for X25519 Diffie-Hellman key exchange.
/// Binds the derived SharedSecret to the `human-money-core` context.
pub const HKDF_X25519_EXCHANGE_LABEL: &[u8] = b"human-money-core/x25519-exchange";

/// Argon2id salt suffix for profile folder ID derivation.
/// Used in `AppService` to derive a deterministic folder ID
/// from the profile password.
pub const ARGON2_PROFILE_FOLDER_SALT: &[u8] = b"human-money-profile-folder-v1";

/// Explicit domain separator for transaction sender identity signatures (`Transaction.sender_identity_signature`).
pub const SIG_DOMAIN_TX_SENDER: &[u8] = b"HMC_SIG_TX_SENDER_V1:";

/// Explicit domain separator for voucher signatures (`VoucherSignature.signature`, creator/guarantor/additional).
pub const SIG_DOMAIN_VOUCHER_SIG: &[u8] = b"HMC_SIG_VOUCHER_SIG_V1:";

/// Explicit domain separator for transaction bundle sender signatures (`TransactionBundle.sender_signature`).
pub const SIG_DOMAIN_BUNDLE: &[u8] = b"HMC_SIG_BUNDLE_V1:";

/// Explicit domain separator for SecureContainer envelope signatures (`SecureContainer.signature`).
pub const SIG_DOMAIN_CONTAINER: &[u8] = b"HMC_SIG_CONTAINER_V1:";

/// Explicit domain separator for WalletSeal signatures (`WalletSeal.signature`).
pub const SIG_DOMAIN_SEAL: &[u8] = b"HMC_SIG_SEAL_V1:";

/// Explicit domain separator for LocalIntegrityRecord signatures (`LocalIntegrityRecord.signature`).
pub const SIG_DOMAIN_INTEGRITY: &[u8] = b"HMC_SIG_INTEGRITY_V1:";

/// Explicit domain separator for ProofOfDoubleSpend reporter signatures (`ProofOfDoubleSpend.reporter_signature`).
pub const SIG_DOMAIN_CONFLICT_PROOF: &[u8] = b"HMC_SIG_CONFLICT_PROOF_V1:";

/// Explicit domain separator for ResolutionEndorsement signatures (`ResolutionEndorsement.endorser_signature`).
pub const SIG_DOMAIN_ENDORSEMENT: &[u8] = b"HMC_SIG_ENDORSEMENT_V1:";

/// Explicit domain separator for VoucherStandardDefinition issuer signatures (`VoucherStandardDefinition.signature`).
pub const SIG_DOMAIN_STANDARD: &[u8] = b"HMC_SIG_STANDARD_V1:";
