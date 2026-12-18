//! # Resign FreeTaler Standard Example
//!
//! This helper script signs or resigns the FreeTaler v1 Standard Definition TOML definition file
//! to update features (such as decimal places) and generate a valid cryptographic signature.
//!
//! Run with: `cargo run --example resign_freetaler`

use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::services::crypto;
use std::fs;

fn main() {
    let toml_path = "voucher_standards/freetaler_v1/standard.toml";
    let toml_str = fs::read_to_string(toml_path).expect("Failed to read TOML");

    let mut standard: VoucherStandardDefinition =
        toml::from_str(&toml_str).expect("Failed to parse TOML");

    // Update decimal places (though already done, let's be sure)
    standard.immutable.features.amount_decimal_places = 2;

    // Setup signer (TEST_ISSUER from test_utils)
    let mnemonic = "seek ethics foam novel hat faculty royal donkey burger frost advice visa";
    let (_public_key, signing_key) = crypto::generate_ed25519_keypair_for_tests(Some(mnemonic));

    standard
        .sign(&signing_key)
        .expect("Failed to sign FreeTaler standard");

    // Serialize back to TOML
    let new_toml = toml::to_string(&standard).expect("Failed to serialize TOML");

    // Write back
    fs::write(toml_path, new_toml).expect("Failed to write TOML");

    println!("Updated and signed FreeTaler TOML at {}", toml_path);
}
