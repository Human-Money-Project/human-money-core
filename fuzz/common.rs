#![allow(dead_code)]

use human_money_core::models::profile::UserIdentity;
use human_money_core::models::voucher_standard_definition::VoucherStandardDefinition;
use human_money_core::wallet::Wallet;
use human_money_core::{BUILTIN_FREETALER_V1_TOML, MnemonicLanguage};
use std::sync::OnceLock;

pub const ALICE_MNEMONIC: &str =
    "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
pub const BOB_MNEMONIC: &str =
    "legal winner thank year wave sausage worth useful legal winner thank yellow";

static ALICE_WALLET_AND_ID: OnceLock<(Wallet, UserIdentity)> = OnceLock::new();
static BOB_ID: OnceLock<UserIdentity> = OnceLock::new();
static FREETALER: OnceLock<(VoucherStandardDefinition, String)> = OnceLock::new();

fn alice_pair() -> &'static (Wallet, UserIdentity) {
    ALICE_WALLET_AND_ID.get_or_init(|| {
        Wallet::new_from_mnemonic(
            ALICE_MNEMONIC,
            None,
            MnemonicLanguage::English,
            "fuzz-instance-alice".to_string(),
            false,
        )
        .expect("alice mnemonic must initialize wallet")
    })
}

pub fn alice() -> &'static UserIdentity {
    &alice_pair().1
}

pub fn base_alice_wallet() -> &'static Wallet {
    &alice_pair().0
}

pub fn bob() -> &'static UserIdentity {
    BOB_ID.get_or_init(|| {
        let (_wallet, identity) = Wallet::new_from_mnemonic(
            BOB_MNEMONIC,
            None,
            MnemonicLanguage::English,
            "fuzz-instance-bob".to_string(),
            false,
        )
        .expect("bob mnemonic must initialize identity");
        identity
    })
}

pub fn freetaler_standard() -> &'static (VoucherStandardDefinition, String) {
    FREETALER.get_or_init(|| {
        VoucherStandardDefinition::from_toml(BUILTIN_FREETALER_V1_TOML)
            .expect("built-in FreeTaler standard must parse")
    })
}
