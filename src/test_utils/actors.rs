use crate::UserIdentity;
use crate::services::crypto::{self, create_user_id};
use crate::services::mnemonic::MnemonicLanguage;
use std::ops::Deref;

/// Bundles all information of a test user.
/// Contains the mnemonic needed for `FileStorage::new` and `login`.
#[derive(Clone)]
pub struct TestUser {
    pub identity: UserIdentity,
    pub mnemonic: String,
    pub passphrase: Option<&'static str>,
}

impl Deref for TestUser {
    type Target = UserIdentity;

    fn deref(&self) -> &Self::Target {
        &self.identity
    }
}

/// Creates a `TestUser` instance using the slow, production-grade key derivation.
/// Necessary for tests verifying passphrases or recovery logic.
pub fn user_from_mnemonic_slow(mnemonic: &str, passphrase: Option<&'static str>) -> TestUser {
    let (public_key, signing_key) =
        crypto::derive_ed25519_keypair(mnemonic, passphrase, MnemonicLanguage::English)
            .expect("Failed to derive keypair from test mnemonic");

    let user_id = create_user_id(&public_key).unwrap();

    let (mnemonic_entropy, mnemonic_language) =
        crate::services::mnemonic::MnemonicProcessor::to_entropy(
            mnemonic,
            MnemonicLanguage::English,
        )
        .map(|e| (Some(e), Some(MnemonicLanguage::English)))
        .unwrap_or((None, None));
    let has_bip39_passphrase = passphrase.is_some_and(|p| !p.is_empty());

    let identity = UserIdentity {
        signing_key,
        public_key,
        user_id,
        mnemonic_entropy,
        mnemonic_language,
        has_bip39_passphrase,
        mnemonic_retained: true,
    };

    TestUser {
        identity,
        mnemonic: mnemonic.to_string(),
        passphrase,
    }
}

/// Creates a `TestUser` instance using fast key derivation intended only for tests.
/// Keeps most tests performant. Ignores passphrases.
pub fn user_from_mnemonic_fast(mnemonic: &str) -> TestUser {
    let (public_key, signing_key) = crypto::generate_ed25519_keypair_for_tests(Some(mnemonic));

    let user_id = create_user_id(&public_key).unwrap();

    let identity = UserIdentity {
        signing_key,
        public_key,
        user_id,
        mnemonic_entropy: None,
        mnemonic_language: None,
        has_bip39_passphrase: false,
        mnemonic_retained: false,
    };

    TestUser {
        identity,
        mnemonic: mnemonic.to_string(),
        passphrase: None,
    }
}

/// Fixed, deterministic mnemonics for reproducible tests.
pub mod mnemonics {
    pub const ALICE: &str = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
    pub const BOB: &str =
        "legal winner thank year wave sausage worth useful legal winner thank yellow";
    pub const CHARLIE: &str =
        "letter advice cage absurd amount doctor acoustic avoid letter advice cage above";
    pub const DAVID: &str =
        "brother offer escape switch virtual school pet quiz point hurdle boil popular";
    pub const ISSUER: &str = "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo wrong";
    pub const HACKER: &str =
        "clog cloud attitude around people thought sad will cute police feature junior";
    pub const REPORTER: &str =
        "travel shell spy arctic clarify velvet wrist cigar jewel vintage life head";
}

/// A structure containing all uniquely created identities required for tests.
#[allow(dead_code)]
pub struct TestActors {
    pub alice: TestUser,
    pub bob: TestUser,
    pub charlie: TestUser,
    pub david: TestUser,
    pub issuer: TestUser,
    pub hacker: TestUser,
    pub guarantor1: TestUser,
    pub guarantor2: TestUser,
    pub male_guarantor: TestUser,
    pub female_guarantor: TestUser,
    pub sender: TestUser,
    pub recipient1: TestUser,
    pub recipient2: TestUser,
    pub test_user: TestUser,
    pub victim: TestUser,
    pub reporter: TestUser,
}

#[allow(dead_code)]
pub fn init_test_issuer() -> TestUser {
    user_from_mnemonic_fast(
        "seek ethics foam novel hat faculty royal donkey burger frost advice visa",
    )
}

#[allow(dead_code)]
pub fn init_actors() -> TestActors {
    TestActors {
        alice: user_from_mnemonic_slow(mnemonics::ALICE, None),
        bob: user_from_mnemonic_fast(mnemonics::BOB),
        charlie: user_from_mnemonic_fast(mnemonics::CHARLIE),
        david: user_from_mnemonic_fast(mnemonics::DAVID),
        issuer: user_from_mnemonic_fast(mnemonics::ISSUER),
        guarantor1: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        guarantor2: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        male_guarantor: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        female_guarantor: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        sender: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        recipient1: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        recipient2: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        victim: user_from_mnemonic_fast(&generate_valid_mnemonic()),
        reporter: user_from_mnemonic_fast(mnemonics::REPORTER),
        hacker: user_from_mnemonic_slow(mnemonics::HACKER, Some("wrong")),
        test_user: user_from_mnemonic_slow(&generate_valid_mnemonic(), Some("pass")),
    }
}

#[allow(dead_code)]
pub fn generate_valid_mnemonic() -> String {
    crypto::generate_mnemonic(12, MnemonicLanguage::English)
        .expect("Test mnemonic generation should not fail")
}
