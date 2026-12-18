// tests/services/crypto_properties.rs
// cargo test --test services_tests
//!
//! Property and boundary tests for `src/services/crypto_utils.rs`.
//!
//! These tests verify the fundamental invariants (correctness, determinism,
//! input validation) of the cryptographic utility functions. They complement the
//! general integration tests in `crypto.rs` with more precise edge-case scenarios:
//!
//! - **Completeness**: Are all valid inputs processed correctly?
//! - **Rejection**: Are invalid inputs reliably rejected?
//! - **Determinism**: Do functions always produce the same result for identical inputs?
//! - **Commutativity**: Is the argument order irrelevant where expected?
//! - **Error messages**: Do error types contain descriptive text for end users/logging?
//!
//! Run: `cargo test --test services_tests services::crypto_properties`

use human_money_core::MnemonicLanguage;
use human_money_core::error::{ValidationError, VoucherCoreError};
use human_money_core::services::crypto::{
    SymmetricEncryptionError, create_user_id, decrypt_data, encrypt_data,
    encrypt_recipient_payload, generate_ed25519_keypair_for_tests, generate_mnemonic,
    validate_user_id,
};

// =============================================================================
// Mnemonic Generation
// =============================================================================

/// All five word counts supported by the BIP-39 standard (12, 15, 18, 21, 24)
/// must generate a phrase with exactly that word count.
///
/// Background: BIP-39 defines entropy lengths from 128–256 bits in 32-bit increments,
/// which corresponds to word counts 12, 15, 18, 21, and 24. Each of these is an
/// independent, supported use case.
#[test]
fn test_mnemonic_generation_covers_all_bip39_sizes() -> Result<(), Box<dyn std::error::Error>> {
    let valid_counts = [12usize, 15, 18, 21, 24];
    for &count in &valid_counts {
        let mnemonic = generate_mnemonic(count, MnemonicLanguage::English)
            .unwrap_or_else(|_| panic!("generate_mnemonic({count}) should succeed"));
        let word_count_actual = mnemonic.split_whitespace().count();
        assert_eq!(
            word_count_actual, count,
            "generate_mnemonic({count}) produced {word_count_actual} words, expected {count}"
        );
    }
    Ok(())
}

/// Word counts that do not correspond to a BIP-39 entropy multiple (e.g. 11, 13, 0)
/// must be rejected with an error.
#[test]
fn test_mnemonic_generation_rejects_unsupported_sizes() {
    for count in [11usize, 13, 0] {
        let err = generate_mnemonic(count, MnemonicLanguage::English).unwrap_err();
        let core_err = err.downcast_ref::<VoucherCoreError>();
        assert!(
            matches!(
                core_err,
                Some(VoucherCoreError::Crypto(msg)) if msg.contains("Invalid entropy length")
            ),
            "word_count={count} must fail with Crypto('Invalid entropy length'), got: {err:?}"
        );
    }
}

// =============================================================================
// Short Hash of User IDs
// =============================================================================

/// `get_short_hash_from_user_id` serves as a compact heuristic identifier for known peers.
/// The following invariants must hold:
/// - Deterministic (same ID -> same hash)
/// - Unique (different IDs -> different hashes, statistically)
/// - Fixed 4-byte output (no empty, trivial, or variable return value)
#[test]
fn test_short_hash_is_deterministic_unique_and_fixed_size() {
    use human_money_core::services::crypto::get_short_hash_from_user_id;

    let hash_alice = get_short_hash_from_user_id("alice@did:key:z6MkTest1");
    let hash_bob = get_short_hash_from_user_id("bob@did:key:z6MkTest2");

    // Different IDs -> different hashes (no constant return value)
    assert_ne!(
        hash_alice, hash_bob,
        "Different user IDs must produce different short hashes"
    );

    // Deterministic: same input -> same hash
    let hash_alice_again = get_short_hash_from_user_id("alice@did:key:z6MkTest1");
    assert_eq!(
        hash_alice, hash_alice_again,
        "Short hash must be deterministic"
    );

    // No trivial constants as return value
    assert_ne!(hash_alice, [0u8; 4], "Short hash must not be all-zero");
    assert_ne!(hash_alice, [1u8; 4], "Short hash must not be all-one");

    // Output length is always exactly 4 bytes, regardless of input length
    let hash_single_char = get_short_hash_from_user_id("x");
    assert_eq!(
        hash_single_char.len(),
        4,
        "Short hash must always be exactly 4 bytes"
    );
}

// =============================================================================
// HKDF Info Vector (build_hkdf_info)
// =============================================================================

/// The HKDF info vector must contain both key bytes and the label.
/// It must not be empty and must differ for different key pairs.
///
/// Background: `build_hkdf_info` encodes both public keys into a deterministic,
/// order-independent context string for the HKDF-Expand step during DH key exchange.
#[test]
fn test_hkdf_info_contains_key_material_and_differs_per_keypair() {
    use human_money_core::services::crypto::{build_hkdf_info, generate_ephemeral_x25519_keypair};

    let (pk1, _) = generate_ephemeral_x25519_keypair();
    let (pk2, _) = generate_ephemeral_x25519_keypair();

    let info = build_hkdf_info(&pk1, &pk2);

    // Non-empty vector
    assert!(!info.is_empty(), "HKDF info must not be empty");
    // Must contain the label (32 bytes) plus at least one key (32 bytes)
    assert!(
        info.len() > 32,
        "HKDF info must include label + key material (> 32 bytes)"
    );

    // Different keys -> different info vector
    let (pk3, _) = generate_ephemeral_x25519_keypair();
    let info_different = build_hkdf_info(&pk1, &pk3);
    assert_ne!(
        info, info_different,
        "Different key pairs must produce different HKDF info"
    );
}

/// The info vector must be identical regardless of argument order
/// (commutativity). This is necessary so sender and recipient can derive the same
/// symmetric key without coordinating the order in advance.
#[test]
fn test_hkdf_info_is_independent_of_argument_order() {
    use human_money_core::services::crypto::{
        build_hkdf_info, ed25519_pub_to_x25519, generate_ed25519_keypair_for_tests,
    };

    let (ed_a, _) = generate_ed25519_keypair_for_tests(Some("hkdf-key-aaaaa"));
    let (ed_b, _) = generate_ed25519_keypair_for_tests(Some("hkdf-key-zzzzz"));
    let pk_a = ed25519_pub_to_x25519(&ed_a);
    let pk_b = ed25519_pub_to_x25519(&ed_b);

    let info_ab = build_hkdf_info(&pk_a, &pk_b);
    let info_ba = build_hkdf_info(&pk_b, &pk_a);

    assert_eq!(
        info_ab, info_ba,
        "build_hkdf_info must produce the same result regardless of argument order"
    );

    // At least one of the keys must be found as a byte sequence in the result
    let contains_a = info_ab.windows(32).any(|w| w == pk_a.as_bytes());
    let contains_b = info_ab.windows(32).any(|w| w == pk_b.as_bytes());
    assert!(
        contains_a || contains_b,
        "HKDF info must contain actual key bytes, not placeholder data"
    );
}

// =============================================================================
// Minimum Length for Encrypted Recipient Payloads
// =============================================================================

/// An encrypted Privacy Guard package consists of an ephemeral public key
/// (32 bytes) followed by nonce + ciphertext (min. 12 bytes). Inputs below this
/// threshold of 44 bytes must be rejected immediately with an error
/// before decryption is attempted.
///
/// Edge cases with various lengths below the threshold verify that the check
/// is implemented correctly (e.g. not using subtraction instead of addition).
#[test]
fn test_recipient_payload_decryption_requires_minimum_byte_length() {
    use human_money_core::services::crypto::{
        decrypt_recipient_payload, encode_base64, generate_ed25519_keypair_for_tests,
        generate_ephemeral_x25519_keypair,
    };

    let (pk, sk) = generate_ed25519_keypair_for_tests(Some("min-length-test"));

    let valid_guard = encrypt_recipient_payload(b"ok-payload", &pk).unwrap();
    let decrypted =
        decrypt_recipient_payload(&valid_guard, &sk).expect("valid recipient payload must decrypt");
    assert_eq!(decrypted.as_slice(), b"ok-payload");

    for short_len in [43usize, 20, 21, 0] {
        let short_payload = vec![0u8; short_len];
        let err = decrypt_recipient_payload(&encode_base64(&short_payload), &sk).unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Crypto(ref msg) if msg.contains("Invalid privacy guard length")
            ),
            "{short_len} bytes must fail with Invalid privacy guard length, got: {err:?}"
        );
    }

    // 44 bytes = contributory 32-byte ephemeral PK + 12-byte nonce passes the length check
    // and fails only at AEAD verification (`DecryptionFailed`).
    let (eph_pk, _) = generate_ephemeral_x25519_keypair();
    let mut min_len_payload = Vec::with_capacity(44);
    min_len_payload.extend_from_slice(eph_pk.as_bytes());
    min_len_payload.extend_from_slice(&[0u8; 12]);
    let err_44 = decrypt_recipient_payload(&encode_base64(&min_len_payload), &sk).unwrap_err();
    assert!(
        matches!(
            err_44,
            VoucherCoreError::SymmetricEncryption(SymmetricEncryptionError::DecryptionFailed)
        ),
        "44 bytes must pass length check and fail AEAD with DecryptionFailed, got: {err_44:?}"
    );
}

// =============================================================================
// Nonce Prefix in Symmetric Decryption
// =============================================================================

/// `decrypt_data` expects a prepended 12-byte nonce (ChaCha20-Poly1305).
/// Inputs under 12 bytes must be rejected with `InvalidLength`.
/// Inputs of 12 bytes or more pass the length check and fail only at
/// AEAD verification (different error type: `DecryptionFailed`).
///
/// The differing error behavior for 11 vs. 12 bytes is the relevant invariant:
/// It demonstrates that the length check uses an exact, correct threshold.
#[test]
fn test_symmetric_decryption_distinguishes_length_error_from_decryption_error() {
    use chacha20poly1305::aead::{OsRng, rand_core::RngCore};

    let mut key = [0u8; 32];
    OsRng.fill_bytes(&mut key);

    let ciphertext = encrypt_data(&key, b"roundtrip").expect("encrypt baseline");
    assert_eq!(
        decrypt_data(&key, &ciphertext).expect("decrypt baseline"),
        b"roundtrip"
    );

    // 11 bytes -> too short for a nonce -> InvalidLength
    let err_11 = decrypt_data(&key, &[0u8; 11]).unwrap_err();
    assert!(
        matches!(err_11, SymmetricEncryptionError::InvalidLength(_)),
        "Input shorter than NONCE_SIZE must produce SymmetricEncryptionError::InvalidLength, got: {err_11:?}"
    );

    // 12 bytes -> nonce OK, but no ciphertext -> DecryptionFailed (not InvalidLength)
    let err_12 = decrypt_data(&key, &[0u8; 12]).unwrap_err();
    assert!(
        matches!(err_12, SymmetricEncryptionError::DecryptionFailed),
        "Exactly 12 bytes must pass length check and fail with DecryptionFailed, got: {err_12:?}"
    );

    // Empty input -> InvalidLength
    let err_empty = decrypt_data(&key, &[]).unwrap_err();
    assert!(
        matches!(err_empty, SymmetricEncryptionError::InvalidLength(_)),
        "Empty input must fail with SymmetricEncryptionError::InvalidLength, got: {err_empty:?}"
    );
}

// =============================================================================
// Validation of Existing User IDs
// =============================================================================

/// `validate_user_id` must accept a canonical `did:key:z...` and reject structurally
/// invalid or `@`-prefixed strings.
#[test]
fn test_user_id_validation_rejects_malformed_input_and_prefixed_forms() {
    assert!(!validate_user_id(""), "Empty string must fail");
    assert!(!validate_user_id("not-a-user-id"), "Plain string must fail");
    assert!(!validate_user_id("only@one"), "Missing DID part must fail");
    assert!(!validate_user_id("a@@did:key:z"), "Double '@' must fail");
    assert!(!validate_user_id("x@NOTADID"), "Non-DID suffix must fail");

    let (pub_key_root, _) = generate_ed25519_keypair_for_tests(Some("root-ok"));
    let root_id = create_user_id(&pub_key_root).unwrap();
    assert!(
        validate_user_id(&root_id),
        "Canonical did:key ID must be valid"
    );
    assert!(root_id.starts_with("did:key:z"));

    assert!(
        !validate_user_id(&format!("prefix@{root_id}")),
        "Legacy '@' prefix form must be rejected"
    );
    assert!(
        !validate_user_id(&format!("0:abc@{root_id}")),
        "Checksummed '@' prefix form must be rejected"
    );
    assert!(
        !validate_user_id(&format!("{root_id}extra")),
        "Trailing garbage must be rejected"
    );
}

// =============================================================================
// Error Messages (Display & Error::source)
// =============================================================================

/// All variants of `ValidationError` must provide a non-empty, readable error message.
/// This is important for meaningful feedback to users and developers.
#[test]
fn test_user_id_error_variants_have_descriptive_messages() {
    let errors = [
        ValidationError::InvalidVoucherHash,
        ValidationError::InvalidCreatorId("bad-did".to_string()),
        ValidationError::InvalidSignatureId("sig-1".to_string()),
    ];
    for e in &errors {
        let msg = format!("{e}");
        assert!(
            !msg.is_empty(),
            "Display for {e:?} must not be an empty string"
        );
    }
}

/// `GetPubkeyError` must provide a readable error message for all variants.
/// For variants that wrap a cause (`DecodingFailed`, `ConversionFailed`),
/// `Error::source()` must return `Some` so that the causal chain can be traced.
/// All other variants should return `None`.
#[test]
fn test_get_pubkey_error_has_readable_messages_and_correct_cause_chain() {
    use human_money_core::services::crypto::GetPubkeyError;
    use std::error::Error;

    // Display must provide a non-empty message for all terminal variants
    for e in [
        GetPubkeyError::InvalidDidFormat,
        GetPubkeyError::NonCanonicalEncoding,
        GetPubkeyError::UnexpectedWhitespace,
        GetPubkeyError::InvalidMulticodec,
        GetPubkeyError::InvalidLength(10),
        GetPubkeyError::NonPrimeOrderKey,
    ] {
        assert!(
            !format!("{e}").is_empty(),
            "Display for {e:?} must not be empty"
        );
    }

    // Variants without cause -> source() == None
    assert!(
        GetPubkeyError::InvalidDidFormat.source().is_none(),
        "No source for InvalidDidFormat"
    );
    assert!(
        GetPubkeyError::NonCanonicalEncoding.source().is_none(),
        "No source for NonCanonicalEncoding"
    );
    assert!(
        GetPubkeyError::UnexpectedWhitespace.source().is_none(),
        "No source for UnexpectedWhitespace"
    );
    assert!(
        GetPubkeyError::InvalidMulticodec.source().is_none(),
        "No source for InvalidMulticodec"
    );
    assert!(
        GetPubkeyError::InvalidLength(0).source().is_none(),
        "No source for InvalidLength"
    );
    assert!(
        GetPubkeyError::NonPrimeOrderKey.source().is_none(),
        "No source for NonPrimeOrderKey"
    );

    // DecodingFailed wraps a bs58 error -> source() must forward the cause
    let decode_err = bs58::decode("!invalid!").into_vec().unwrap_err();
    let e_decode = GetPubkeyError::DecodingFailed(decode_err);
    assert!(
        e_decode.source().is_some(),
        "DecodingFailed must expose its wrapped error via source()"
    );
}

// =============================================================================
// Curve Derivations (ed25519_pk_to_curve_point)
// =============================================================================

/// `ed25519_pk_to_curve_point` converts an Ed25519 verification key
/// into a point on the Edwards25519 curve. This function is used,
/// among other things, for cryptographic trap computations.
///
/// Invariants:
/// - Different keys -> different curve points (no collision)
/// - Same key -> always the same point (determinism)
#[test]
fn test_curve_point_derivation_is_injective_and_deterministic() {
    use human_money_core::services::crypto::{
        ed25519_pk_to_curve_point, generate_ed25519_keypair_for_tests,
    };

    let (pub_key_a, _) = generate_ed25519_keypair_for_tests(Some("curve-key-a"));
    let (pub_key_b, _) = generate_ed25519_keypair_for_tests(Some("curve-key-b"));

    let point_a = ed25519_pk_to_curve_point(&pub_key_a).unwrap();
    let point_b = ed25519_pk_to_curve_point(&pub_key_b).unwrap();

    // Different keys -> different points (injectivity)
    assert_ne!(
        point_a, point_b,
        "Different public keys must map to different Edwards curve points"
    );

    // Deterministic: same key -> always same point
    let point_a_again = ed25519_pk_to_curve_point(&pub_key_a).unwrap();
    assert_eq!(
        point_a, point_a_again,
        "Same public key must always produce the same curve point"
    );
}
