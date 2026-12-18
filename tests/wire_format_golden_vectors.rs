use human_money_core::models::backup::{BackupManifestPayload, CURRENT_BACKUP_FORMAT_VERSION};
use human_money_core::models::profile::TransactionBundle;
use human_money_core::models::seal::{CURRENT_SEAL_VERSION, SealValidationResult, WalletSeal};
use human_money_core::models::secure_container::{
    CURRENT_CONTAINER_SCHEMA_VERSION, SecureContainer,
};
use human_money_core::models::signature::SigningRequestBundle;
use human_money_core::models::voucher::CURRENT_VOUCHER_SCHEMA_VERSION;
use human_money_core::models::voucher_standard_definition::{
    CURRENT_STANDARD_SCHEMA_VERSION, VoucherStandardDefinition,
};
use human_money_core::services::crypto::decode_base64;
use human_money_core::services::voucher_validation::{
    validate_voucher_against_standard, verify_voucher_hash,
};
use human_money_core::test_utils::{ACTORS, REGULAR_TEST_STANDARD};
use human_money_core::{ValidationError, Voucher, VoucherCoreError};
use serde_json::json;

const FROZEN_VOUCHER_V1_JSON: &str = r#"{"schema_version":1,"voucher_standard":{"name":"RegularTaler","uuid":"REGULAR-TEST-V1","standard_definition_hash":"2s3oesLciBERpziuibkaZZw6WR3wBkBPKDB3YC3B1GKy"},"voucher_id":"aAtFxJywWSWn33CbtyCVzJWPw3yH6MftjHdLaN4y79u","voucher_nonce":"DXmAQXHWtmj2Q74Sp5CXBk","creation_date":"2026-12-17T19:26:41.608274Z","valid_until":"2031-12-17T19:26:41.608274Z","non_redeemable_test_voucher":false,"layer2_anchor":null,"nominal_value":{"unit":"Taler","amount":"25.00","abbreviation":"Taler"},"creator":{"id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH"},"transactions":[{"t_id":"48umU8tfZf3SwKx83QsnDaJdKT8N4gVZTUrk4vBWSLvw","t_type":"init","t_time":"2026-12-17T19:26:41.608274Z","prev_hash":"6yEWd6ZTHRpYsE8CR1PA9KyQWL57v5dv4dQk96S54uT6","receiver_ephemeral_pub_hash":"AB5nNvCgSTQkbxxuV12oQuyr8ozuQwmLeepFTCBriSrX","receiver_commitment_hash":"EofHPab4e12iWzMR4Te1aU2KAFGoGfHhkwXtEsshaVRB","sender_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","sender_identity_signature":"2pUH7TjHGNj44kuS6ppoLK3TpsvdRFmiLDn8bf5na6FYGqx6c8Pda72cdGQr11V8tx12UgNqhdyEV1LhTYyWeMSs","recipient_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","amount":"25.00","sender_ephemeral_pub":"9WbCLA2ZzFAccWUT2Q6sRqovuzxw9G86in9cHsBDvgKL","genesis_blinding_scalar":"AhaMLeHdf1B4mhsshWaMwPKsgy1aDLFsGcKGoUvUpqnh","layer2_signature":"125bspATQK3WDxpuUXhNTwfSwxgBnCsLuAocCW4sKJw64JvHRMFHUPKaqgDWW7VM68zUhEyoEZwCpxUtxgoLHKyf","deletable_at":"2031-12-17T19:26:41.608274Z"}],"signatures":[{"voucher_id":"aAtFxJywWSWn33CbtyCVzJWPw3yH6MftjHdLaN4y79u","signature_id":"75eervJCgeDK6VVt6sS6Fd8rEfvXHmdpaBKjipvw3qMJ","signer_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","signature":"3Ksf6cXyLkoSPT8s83TA1rFizWjWiXVxEZeLWaGBPMQJUXBcZDdLshGJM9m3Mr3RN1D7SfLwZJENtEEQJJgbe7d7","signature_time":"2026-12-17T19:26:41.608274Z","role":"creator"}]}"#;

const FROZEN_BUNDLE_V1_JSON: &str = r#"{"schema_version":1,"bundle_id":"golden-bundle-v1","sender_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","recipient_id":"did:key:z6MkvARmXmTXnwyJz9uXbzJjEVKVb9PegegGZMqiuQQCHzo2","vouchers":[{"schema_version":1,"voucher_standard":{"name":"RegularTaler","uuid":"REGULAR-TEST-V1","standard_definition_hash":"2s3oesLciBERpziuibkaZZw6WR3wBkBPKDB3YC3B1GKy"},"voucher_id":"aAtFxJywWSWn33CbtyCVzJWPw3yH6MftjHdLaN4y79u","voucher_nonce":"DXmAQXHWtmj2Q74Sp5CXBk","creation_date":"2026-12-17T19:26:41.608274Z","valid_until":"2031-12-17T19:26:41.608274Z","non_redeemable_test_voucher":false,"layer2_anchor":null,"nominal_value":{"unit":"Taler","amount":"25.00","abbreviation":"Taler"},"creator":{"id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH"},"transactions":[{"t_id":"48umU8tfZf3SwKx83QsnDaJdKT8N4gVZTUrk4vBWSLvw","t_type":"init","t_time":"2026-12-17T19:26:41.608274Z","prev_hash":"6yEWd6ZTHRpYsE8CR1PA9KyQWL57v5dv4dQk96S54uT6","receiver_ephemeral_pub_hash":"AB5nNvCgSTQkbxxuV12oQuyr8ozuQwmLeepFTCBriSrX","receiver_commitment_hash":"EofHPab4e12iWzMR4Te1aU2KAFGoGfHhkwXtEsshaVRB","sender_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","sender_identity_signature":"2pUH7TjHGNj44kuS6ppoLK3TpsvdRFmiLDn8bf5na6FYGqx6c8Pda72cdGQr11V8tx12UgNqhdyEV1LhTYyWeMSs","recipient_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","amount":"25.00","sender_ephemeral_pub":"9WbCLA2ZzFAccWUT2Q6sRqovuzxw9G86in9cHsBDvgKL","genesis_blinding_scalar":"AhaMLeHdf1B4mhsshWaMwPKsgy1aDLFsGcKGoUvUpqnh","layer2_signature":"125bspATQK3WDxpuUXhNTwfSwxgBnCsLuAocCW4sKJw64JvHRMFHUPKaqgDWW7VM68zUhEyoEZwCpxUtxgoLHKyf","deletable_at":"2031-12-17T19:26:41.608274Z"}],"signatures":[{"voucher_id":"aAtFxJywWSWn33CbtyCVzJWPw3yH6MftjHdLaN4y79u","signature_id":"75eervJCgeDK6VVt6sS6Fd8rEfvXHmdpaBKjipvw3qMJ","signer_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","signature":"3Ksf6cXyLkoSPT8s83TA1rFizWjWiXVxEZeLWaGBPMQJUXBcZDdLshGJM9m3Mr3RN1D7SfLwZJENtEEQJJgbe7d7","signature_time":"2026-12-17T19:26:41.608274Z","role":"creator"}]}],"timestamp":"2026-11-28T00:00:00.000000Z","notes":null,"sender_signature":"","forwarded_fingerprints":[],"quarantine_pairs":[],"genesis_tickets":[],"lock_receipts":[],"sender_profile_name":"Issuer"}"#;

const FROZEN_CONTAINER_V1_JSON: &str = r#"{"schema_version":1,"protected":"eyJhbGciOiJFQ0RILUVTK0EyNTZLVyIsImVuYyI6IkMyMFAiLCJlcGsiOiJxWl9VcmZSbkMyQXZORDJ5Rk1oRmJ0bllPWUpZQWZlQ0FpZklWY3pvaEVvIiwidHlwIjoiaHR0cHM6Ly9naXRodWIuY29tL0h1bWFuLU1vbmV5LVByb2plY3QvaHVtYW4tbW9uZXktY29yZS90cmVlL21haW4vcHJvdG9jb2xzL2dlbmVyaWMvMS4wL2dvbGRlbi12ZWN0b3IubWQifQ","recipients":[{"encrypted_key":"cjdIk3quQ7AXy2_Ax_wdq_0oGPT3JDlf5z-VD1ZXGruOHGEii-3tuUP-hfHzU1qUpzx76K-aXLMLMAi_"},{"encrypted_key":"KntHAabPpSfY-q21u0Qon1avynaEdU2f7cEaF0qWVk6xryQzpIVk3TD3cPNqrK8qlOBVIcyM8mA7V8tX"}],"iv":"dpdUhtnp-f_1SV0W","ciphertext":"O6GumX1qFojbyeJOqYBNIfeZZLTS0syC2YA3Q-s","tag":"-q89aSnQ2_eTTqe2XdKGbA","signature":"lVjFVwOl2z7mJK46gKsTW63R5fJ9NuNC6Cip-B9Sr2VJZvLsZUV7D6Ngy1rwjVEXn8cmuCODNanRMYI1LQApAg","et":"asymmetric","i":"8oy6E9uUGacZB3PABHCNKWgr1LQzGL4yLynFxs5rPDUk","c":{"Generic":"golden-vector"}}"#;

const FROZEN_SEAL_V1_JSON: &str = r#"{"payload":{"version":1,"user_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","epoch":0,"epoch_start_time":"2026-12-04T22:57:01.157128Z","tx_nonce":0,"prev_seal_hash":"CJoJBSg8E3aV6YxYs1DRZae79AFjt97nLHpPL8rHA4MF","state_hash":"H9bnSQ5VvBY3p2SmUjSJobPyo6ukeZSsVTwhTyyqYa5Z","timestamp":"2026-12-04T22:57:01.157128Z","instance_id":"golden-instance-01"},"signature":"3TqpQ53XBMyrG5r8J3xY89Dc4VMuDiNMuy3kjhRVo6GHwtTFUXDPNM8h5NHVrzy8AAaHibDgwUYhWSYKeeM2oECy"}"#;

const FROZEN_BACKUP_MANIFEST_V1_JSON: &str = r#"{"format_version":1,"profile_name":"GoldenProfile","folder_name":"golden_profile","seal":{"payload":{"version":1,"user_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","epoch":0,"epoch_start_time":"2026-12-04T22:57:01.157128Z","tx_nonce":0,"prev_seal_hash":"CJoJBSg8E3aV6YxYs1DRZae79AFjt97nLHpPL8rHA4MF","state_hash":"H9bnSQ5VvBY3p2SmUjSJobPyo6ukeZSsVTwhTyyqYa5Z","timestamp":"2026-12-04T22:57:01.157128Z","instance_id":"golden-instance-01"},"signature":"3TqpQ53XBMyrG5r8J3xY89Dc4VMuDiNMuy3kjhRVo6GHwtTFUXDPNM8h5NHVrzy8AAaHibDgwUYhWSYKeeM2oECy"},"seal_chain":[{"payload":{"version":1,"user_id":"did:key:z6MkfMmYqupbmVvxSJaKrXgfj4WhVgwNHk63zSaMaMYgZ3LH","epoch":0,"epoch_start_time":"2026-12-04T22:57:01.157128Z","tx_nonce":0,"prev_seal_hash":"CJoJBSg8E3aV6YxYs1DRZae79AFjt97nLHpPL8rHA4MF","state_hash":"H9bnSQ5VvBY3p2SmUjSJobPyo6ukeZSsVTwhTyyqYa5Z","timestamp":"2026-12-04T22:57:01.157128Z","instance_id":"golden-instance-01"},"signature":"3TqpQ53XBMyrG5r8J3xY89Dc4VMuDiNMuy3kjhRVo6GHwtTFUXDPNM8h5NHVrzy8AAaHibDgwUYhWSYKeeM2oECy"}],"integrity":{"payload":{"version":1,"seal_hash":"C5R5u28DeKKLVxZg11ynH5HyRjDuFZXsLqaR2wuCQ9Cn","item_hashes":{"vouchers":"5fGehYVBjwipbD66YGkm9gvmarbrBqLRjEdh8RYH5wjY"},"timestamp":"2026-12-04T22:57:01.157185Z"},"signature":"mHVwgspW5vABgcvmENBkWXnBhxnowUJk5PN6XXC2jUfTqzurkHcwb9DQyWeetmUtnCHYVNDGWHqB5UaR4go4tsQ"},"blob_map":{"vouchers":"blob_0001"},"source_integrity":{"payload":{"version":1,"seal_hash":"C5R5u28DeKKLVxZg11ynH5HyRjDuFZXsLqaR2wuCQ9Cn","item_hashes":{"vouchers":"5fGehYVBjwipbD66YGkm9gvmarbrBqLRjEdh8RYH5wjY"},"timestamp":"2026-12-04T22:57:01.157185Z"},"signature":"mHVwgspW5vABgcvmENBkWXnBhxnowUJk5PN6XXC2jUfTqzurkHcwb9DQyWeetmUtnCHYVNDGWHqB5UaR4go4tsQ"}}"#;

#[test]
fn golden_v1_standards_parse_and_verify() {
    let (minuto, minuto_hash) = VoucherStandardDefinition::from_toml(include_str!(
        "../voucher_standards/minuto_v1/standard.toml"
    ))
    .expect("built-in minuto_v1 standard must parse and verify");
    assert_eq!(minuto.schema_version, CURRENT_STANDARD_SCHEMA_VERSION);
    assert_eq!(minuto.immutable.identity.uuid, "MINUTO-V1-2025-09");
    assert!(!minuto_hash.is_empty());

    let (freetaler, freetaler_hash) = VoucherStandardDefinition::from_toml(include_str!(
        "../voucher_standards/freetaler_v1/standard.toml"
    ))
    .expect("built-in freetaler_v1 standard must parse and verify");
    assert_eq!(freetaler.schema_version, CURRENT_STANDARD_SCHEMA_VERSION);
    assert_eq!(
        freetaler.immutable.identity.uuid,
        "b8f3c6a2-4d91-4f7a-9b2e-1c5d8a3f6e90"
    );
    assert!(!freetaler_hash.is_empty());
}

#[test]
fn golden_v1_frozen_vectors_deserialize_and_verify() {
    let voucher =
        Voucher::from_json_str(FROZEN_VOUCHER_V1_JSON).expect("frozen v1 voucher must deserialize");
    assert_eq!(voucher.schema_version, CURRENT_VOUCHER_SCHEMA_VERSION);
    validate_voucher_against_standard(&voucher, &REGULAR_TEST_STANDARD.0)
        .expect("frozen v1 voucher must verify against standard without re-serialization");

    let bundle = TransactionBundle::from_json_bytes(FROZEN_BUNDLE_V1_JSON.as_bytes())
        .expect("frozen v1 bundle must deserialize");
    assert_eq!(bundle.schema_version, 1);
    assert_eq!(bundle.vouchers.len(), 1);
    assert_eq!(bundle.vouchers[0].voucher_id, voucher.voucher_id);

    let container = SecureContainer::from_json_bytes(FROZEN_CONTAINER_V1_JSON.as_bytes())
        .expect("frozen v1 container must deserialize");
    assert_eq!(container.schema_version, CURRENT_CONTAINER_SCHEMA_VERSION);
    container
        .verify_integrity()
        .expect("frozen v1 container integrity must verify");
    container
        .verify_container_signature(&ACTORS.issuer.user_id)
        .expect("frozen v1 container signature must verify");
    let plaintext = container
        .open(Some(&ACTORS.alice.identity), None)
        .expect("frozen v1 container must decrypt for alice");
    assert_eq!(plaintext, b"frozen-v1-container-plaintext");

    let seal: WalletSeal =
        serde_json::from_str(FROZEN_SEAL_V1_JSON).expect("frozen v1 seal must deserialize");
    assert_eq!(seal.payload.version, CURRENT_SEAL_VERSION);
    let seal_status = seal
        .verify_integrity(
            &ACTORS.issuer.user_id,
            &ACTORS.issuer.user_id,
            "golden-instance-01",
        )
        .expect("frozen v1 seal signature must verify");
    assert_eq!(seal_status, SealValidationResult::Valid);

    let backup: BackupManifestPayload = serde_json::from_str(FROZEN_BACKUP_MANIFEST_V1_JSON)
        .expect("frozen v1 backup manifest must deserialize");
    assert_eq!(backup.format_version, CURRENT_BACKUP_FORMAT_VERSION);
    assert_eq!(backup.seal, seal);
    assert!(
        backup
            .integrity
            .verify_signature(&ACTORS.issuer.user_id)
            .unwrap()
    );
    assert!(
        backup
            .source_integrity
            .verify_signature(&ACTORS.issuer.user_id)
            .unwrap()
    );
}

#[test]
fn reject_future_and_zero_voucher_bundle_and_signing_req_versions() {
    let mut voucher_v2: serde_json::Value = serde_json::from_str(FROZEN_VOUCHER_V1_JSON).unwrap();
    voucher_v2["schema_version"] = json!(2);
    voucher_v2["future_l1_field"] = json!("new-field");
    assert_eq!(
        Voucher::from_json_str(&voucher_v2.to_string()).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "voucher".to_string(),
            found: 2,
            max_supported: 1,
        }
    );

    let mut voucher_v0: serde_json::Value = serde_json::from_str(FROZEN_VOUCHER_V1_JSON).unwrap();
    voucher_v0["schema_version"] = json!(0);
    assert!(matches!(
        Voucher::from_json_str(&voucher_v0.to_string()).unwrap_err(),
        VoucherCoreError::InvalidPayload(_)
    ));

    let mut bundle_v3: serde_json::Value = serde_json::from_str(FROZEN_BUNDLE_V1_JSON).unwrap();
    bundle_v3["schema_version"] = json!(3);
    bundle_v3["future_bundle_ext"] = json!(true);
    assert_eq!(
        TransactionBundle::from_json_bytes(bundle_v3.to_string().as_bytes()).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "transaction_bundle".to_string(),
            found: 3,
            max_supported: 2,
        }
    );

    // B7 Tier-3 strict separation: schema_version=2 bundle must reject Sync-Lock sidecars,
    // and schema_version=1 bundle must reject HMNN sidecars.
    let mut mixed_v1: serde_json::Value = serde_json::from_str(FROZEN_BUNDLE_V1_JSON).unwrap();
    mixed_v1["hmnn_roster_chain"] = json!([]);
    mixed_v1["hmnn_commit_qcs"] = json!([{
        "network_id": "00".repeat(32),
        "epoch_id": 0,
        "slot": "00".repeat(32),
        "entry_hash": "00".repeat(32),
        "quorum_sigs": { "signer_bitmap": 0, "sigs": [] }
    }]);
    assert!(matches!(
        TransactionBundle::from_json_bytes(mixed_v1.to_string().as_bytes()).unwrap_err(),
        VoucherCoreError::Validation(human_money_core::ValidationError::SecurityViolation(_))
    ));

    let mut bundle_nested_v2: serde_json::Value =
        serde_json::from_str(FROZEN_BUNDLE_V1_JSON).unwrap();
    bundle_nested_v2["vouchers"][0]["schema_version"] = json!(2);
    bundle_nested_v2["vouchers"][0]["future_l1_field"] = json!("nested");
    assert_eq!(
        TransactionBundle::from_json_bytes(bundle_nested_v2.to_string().as_bytes()).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "voucher".to_string(),
            found: 2,
            max_supported: 1,
        }
    );

    let mut bundle_v0: serde_json::Value = serde_json::from_str(FROZEN_BUNDLE_V1_JSON).unwrap();
    bundle_v0["schema_version"] = json!(0);
    assert!(matches!(
        TransactionBundle::from_json_bytes(bundle_v0.to_string().as_bytes()).unwrap_err(),
        VoucherCoreError::InvalidPayload(_)
    ));

    let signing_req_nested_v2 = json!({
        "voucher": voucher_v2
    });
    assert_eq!(
        SigningRequestBundle::from_json_bytes(signing_req_nested_v2.to_string().as_bytes())
            .unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "voucher".to_string(),
            found: 2,
            max_supported: 1,
        }
    );
}

#[test]
fn reject_future_and_zero_container_versions_and_ciphers() {
    let mut container_v2: serde_json::Value =
        serde_json::from_str(FROZEN_CONTAINER_V1_JSON).unwrap();
    container_v2["schema_version"] = json!(2);
    container_v2["future_pq_kem"] = json!("ML-KEM-768");
    assert_eq!(
        SecureContainer::from_json_bytes(container_v2.to_string().as_bytes()).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "secure_container".to_string(),
            found: 2,
            max_supported: 1,
        }
    );

    let mut container_v0: serde_json::Value =
        serde_json::from_str(FROZEN_CONTAINER_V1_JSON).unwrap();
    container_v0["schema_version"] = json!(0);
    assert!(matches!(
        SecureContainer::from_json_bytes(container_v0.to_string().as_bytes()).unwrap_err(),
        VoucherCoreError::InvalidPayload(_)
    ));

    let mut future_alg_container =
        SecureContainer::from_json_bytes(FROZEN_CONTAINER_V1_JSON.as_bytes()).unwrap();
    let mut header_json: serde_json::Value =
        serde_json::from_slice(&decode_base64(&future_alg_container.protected).unwrap()).unwrap();
    header_json["alg"] = json!("ML-KEM-768");
    future_alg_container.protected =
        human_money_core::services::crypto::encode_base64(header_json.to_string().as_bytes());
    assert_eq!(
        future_alg_container
            .open(Some(&ACTORS.alice.identity), None)
            .unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "secure_container_crypto".to_string(),
            found: 2,
            max_supported: 1,
        }
    );

    let base_container =
        SecureContainer::from_json_bytes(FROZEN_CONTAINER_V1_JSON.as_bytes()).unwrap();
    let base_header: serde_json::Value =
        serde_json::from_slice(&decode_base64(&base_container.protected).unwrap()).unwrap();

    for weak_enc in ["", "none"] {
        let mut weak_c = base_container.clone();
        let mut h = base_header.clone();
        h["enc"] = json!(weak_enc);
        weak_c.protected =
            human_money_core::services::crypto::encode_base64(h.to_string().as_bytes());
        assert!(
            matches!(
                weak_c.open(Some(&ACTORS.alice.identity), None).unwrap_err(),
                VoucherCoreError::ContainerValidation(ref msg) if msg.contains("alg/enc/typ")
            ),
            "enc='{weak_enc}' must yield ContainerValidation, not UnsupportedFutureFormat"
        );
    }

    let mut future_enc_c = base_container;
    let mut future_enc_h = base_header;
    future_enc_h["enc"] = json!("XChaCha20-PQ");
    future_enc_c.protected =
        human_money_core::services::crypto::encode_base64(future_enc_h.to_string().as_bytes());
    assert_eq!(
        future_enc_c
            .open(Some(&ACTORS.alice.identity), None)
            .unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "secure_container_crypto".to_string(),
            found: 2,
            max_supported: 1,
        }
    );
}

#[test]
fn reject_future_and_zero_voucher_standard_versions() {
    let future_toml = include_str!("../voucher_standards/minuto_v1/standard.toml").replacen(
        "schema_version = 1",
        "schema_version = 2\nfuture_section = true",
        1,
    );
    assert_eq!(
        VoucherStandardDefinition::from_toml(&future_toml).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "voucher_standard".to_string(),
            found: 2,
            max_supported: 1,
        }
    );

    let zero_toml = include_str!("../voucher_standards/minuto_v1/standard.toml").replacen(
        "schema_version = 1",
        "schema_version = 0",
        1,
    );
    assert!(matches!(
        VoucherStandardDefinition::from_toml(&zero_toml).unwrap_err(),
        VoucherCoreError::InvalidPayload(_)
    ));
}

#[test]
fn verify_voucher_hash_checks_integrity_and_schema_version() {
    let valid = Voucher::from_json_str(FROZEN_VOUCHER_V1_JSON).unwrap();
    verify_voucher_hash(&valid).expect("frozen v1 voucher must pass verify_voucher_hash");

    let mut tampered = valid.clone();
    tampered.voucher_id = "11111111111111111111111111111111111111111111".to_string();
    assert_eq!(
        verify_voucher_hash(&tampered).unwrap_err(),
        VoucherCoreError::Validation(ValidationError::InvalidVoucherHash)
    );

    let mut future_in_mem = valid;
    future_in_mem.schema_version = 2;
    assert_eq!(
        verify_voucher_hash(&future_in_mem).unwrap_err(),
        VoucherCoreError::UnsupportedFutureFormat {
            component: "voucher".to_string(),
            found: 2,
            max_supported: 1,
        }
    );
}

#[test]
fn voucher_signature_optional_statement_wire_roundtrip_and_omission() {
    let base = Voucher::from_json_str(FROZEN_VOUCHER_V1_JSON).unwrap();
    // Frozen vector without `statement` must omit `"statement"` when re-serialized
    let serialized = base.to_json_string().unwrap();
    assert!(!serialized.contains("\"statement\""));

    // Attached signature carrying `statement` round-trips cleanly and binds to signature_id
    let detached = human_money_core::models::signature::DetachedSignature::new(
        human_money_core::VoucherSignature {
            role: "approver".to_string(),
            statement: Some("  Registry #2026-42  ".to_string()),
            ..Default::default()
        },
    )
    .complete_and_sign(
        &ACTORS.bob.identity,
        None,
        &base.voucher_id,
        &base.transactions[0].t_id,
    )
    .expect("detached signature with valid statement must sign");

    let sig = detached.inner();
    assert_eq!(sig.statement.as_deref(), Some("Registry #2026-42"));

    let json = serde_json::to_string(&detached).unwrap();
    let decoded: human_money_core::models::signature::DetachedSignature =
        serde_json::from_str(&json).unwrap();
    decoded
        .validate(&base.transactions[0].t_id)
        .expect("round-tripped detached signature with statement must validate");
}

#[test]
fn public_spend_carries_and_verifies_sender_blinding_scalar() {
    let base = Voucher::from_json_str(FROZEN_VOUCHER_V1_JSON).unwrap();
    let issuer = &ACTORS.issuer.identity;
    let holder_key = human_money_core::test_utils::derive_holder_key(&base, &issuer.signing_key);
    let issuer_voucher = Voucher::create_transaction(
        &base,
        &REGULAR_TEST_STANDARD.0,
        &issuer.user_id,
        &issuer.signing_key,
        &holder_key,
        &ACTORS.bob.identity.user_id,
        "25.00",
        Some(false),
    )
    .expect("public spend must mint sender_blinding_scalar")
    .0;

    let spend = &issuer_voucher.transactions[1];
    assert_eq!(spend.sender_id.as_deref(), Some(issuer.user_id.as_str()));
    let scalar_b58 = spend
        .sender_blinding_scalar
        .as_deref()
        .expect("public spend must populate sender_blinding_scalar (#1a)");
    let decoded_scalar = bs58::decode(scalar_b58).into_vec().unwrap();
    assert_eq!(decoded_scalar.len(), 32);
    assert!(decoded_scalar.iter().any(|&b| b != 0));
    let json = issuer_voucher.to_json_string().unwrap();
    let decoded = Voucher::from_json_str(&json).unwrap();
    validate_voucher_against_standard(&decoded, &REGULAR_TEST_STANDARD.0)
        .expect("round-tripped public spend with sender_blinding_scalar must validate");
}

#[test]
fn class1_substructs_deny_unknown_fields() {
    use human_money_core::models::profile::PublicProfile;
    use human_money_core::models::seal::SealPayload;
    use human_money_core::models::signature::DetachedSignature;
    use human_money_core::models::voucher::{Address, Collateral, ValueDefinition};

    fn assert_denies_extra<T>(val: serde_json::Value, label: &str)
    where
        T: serde::de::DeserializeOwned + std::fmt::Debug,
    {
        serde_json::from_value::<T>(val.clone())
            .unwrap_or_else(|e| panic!("{label} baseline deserialize failed: {e}"));
        let mut bad = val;
        bad.as_object_mut()
            .unwrap()
            .insert("unknown_extra_field".to_string(), serde_json::json!(1));
        let err = serde_json::from_value::<T>(bad).unwrap_err();
        assert!(
            err.to_string()
                .contains("unknown field `unknown_extra_field`"),
            "{label} must fail closed on unknown field, got: {err}"
        );
    }

    assert_denies_extra::<PublicProfile>(
        serde_json::to_value(PublicProfile {
            first_name: Some("Alice".to_string()),
            ..Default::default()
        })
        .unwrap(),
        "PublicProfile",
    );

    assert_denies_extra::<Address>(serde_json::to_value(Address::default()).unwrap(), "Address");

    let collateral = Collateral {
        value: ValueDefinition {
            unit: "EUR".to_string(),
            amount: "10.00".to_string(),
            abbreviation: Some("EUR".to_string()),
            description: None,
        },
        collateral_type: Some("goods".to_string()),
        redeem_condition: None,
    };
    let collateral_json = serde_json::to_value(&collateral).unwrap();
    let roundtrip_collateral: Collateral = serde_json::from_value(collateral_json.clone()).unwrap();
    assert_eq!(roundtrip_collateral, collateral);
    assert_denies_extra::<Collateral>(collateral_json, "Collateral");

    let seal: WalletSeal = serde_json::from_str(FROZEN_SEAL_V1_JSON).unwrap();
    assert_denies_extra::<WalletSeal>(serde_json::to_value(&seal).unwrap(), "WalletSeal");
    assert_denies_extra::<SealPayload>(serde_json::to_value(&seal.payload).unwrap(), "SealPayload");

    let voucher = Voucher::from_json_str(FROZEN_VOUCHER_V1_JSON).unwrap();
    let req = SigningRequestBundle {
        schema_version: human_money_core::models::signature::CURRENT_SIGNING_REQUEST_SCHEMA_VERSION,
        voucher,
        anchor_manifest: None,
        anchor_delegations_json: None,
    };
    assert_denies_extra::<SigningRequestBundle>(
        serde_json::to_value(&req).unwrap(),
        "SigningRequestBundle",
    );

    let detached = DetachedSignature::new(human_money_core::VoucherSignature::default());
    assert_denies_extra::<DetachedSignature>(
        serde_json::to_value(&detached).unwrap(),
        "DetachedSignature",
    );
}
