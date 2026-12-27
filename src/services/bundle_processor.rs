//! # src/services/bundle_processor.rs
//!
//! Encapsulates the logic for creating, encrypting, opening, and verifying
//! transaction bundles (`TransactionBundle`) and their `SecureContainer`.
//! This module is stateless and only operates on the data passed to it.

use ed25519_dalek::Signature;

use crate::error::ValidationError;
use crate::error::VoucherCoreError;
use crate::models::conflict::TransactionFingerprint;
use crate::models::profile::{TransactionBundle, UserIdentity};
use crate::models::secure_container::{
    ContainerConfig, EncryptionType, PayloadType, PrivacyMode, SecureContainer,
};
use crate::models::voucher::Voucher;
use crate::services::crypto::{ValidatedUserId, get_hash};
use crate::services::utils::{get_current_timestamp, to_canonical_json};
use zeroize::Zeroizing;

pub const MAX_VOUCHERS_PER_BUNDLE: usize = 32;
/// Hard per-bundle cap for single-pot offline gossip traces (Law 1).
pub const MAX_FORWARDED_FINGERPRINTS_PER_BUNDLE: usize =
    crate::models::conflict::MAX_OUTBOUND_GOSSIP_TOTAL;
/// Hard per-bundle cap for proven Live conflict pairs (Law 1).
pub const MAX_QUARANTINE_PAIRS_PER_BUNDLE: usize =
    crate::models::conflict::MAX_PROVEN_PAIRS_PER_BUNDLE;
pub const MAX_GENESIS_TICKETS_PER_BUNDLE: usize = 1;
pub const MAX_LOCK_RECEIPTS_PER_VOUCHER: usize = crate::models::voucher::MAX_PATH_DEPTH + 1;
pub const MAX_LOCK_RECEIPTS_PER_BUNDLE: usize =
    MAX_VOUCHERS_PER_BUNDLE * MAX_LOCK_RECEIPTS_PER_VOUCHER;
pub const MAX_WOT_SYNC_BYTES: usize = 65_536; // 64 KiB
pub const MAX_CONTACT_CARD_JSON_BYTES: usize = 8192; // 8 KiB

/// Rejects identical voucher instances (`(voucher_id, last_tx.t_id)`) within one bundle so
/// single vouchers cannot be multiplied across checkout or summary totals (#1), while
/// preserving split siblings and conflicting forks that carry distinct `last_tx.t_id`s.
fn reject_duplicate_bundle_vouchers(vouchers: &[Voucher]) -> Result<(), VoucherCoreError> {
    let mut seen = std::collections::HashSet::with_capacity(vouchers.len());
    for voucher in vouchers {
        let last_tid = voucher
            .transactions
            .last()
            .map(|tx| tx.t_id.as_str())
            .unwrap_or("");
        if !seen.insert((voucher.voucher_id.as_str(), last_tid)) {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Duplicate voucher instance in bundle: voucher '{}' tip '{}'",
                    voucher.voucher_id, last_tid
                )),
            ));
        }
    }
    Ok(())
}

/// Creates a `TransactionBundle`, wraps it in a `SecureContainer` and serializes it.
/// This function is stateless and does not modify any wallet.
///
/// # Returns
/// A tuple containing the serialized bytes of the `SecureContainer` and the fully
/// created `TransactionBundle` (including ID and signature).
pub fn create_and_encrypt_bundle(
    identity: &UserIdentity,
    vouchers: Vec<Voucher>,
    recipient_id: &str,
    notes: Option<String>,
    forwarded_fingerprints: Vec<TransactionFingerprint>,
    quarantine_pairs: Vec<[TransactionFingerprint; 2]>,
    sender_profile_name: Option<String>,
) -> Result<(Vec<u8>, TransactionBundle), VoucherCoreError> {
    create_and_encrypt_bundle_with_causal_outputs(
        identity,
        vouchers,
        recipient_id,
        notes,
        forwarded_fingerprints,
        quarantine_pairs,
        sender_profile_name,
        std::collections::BTreeMap::new(),
    )
}

/// Includes separately signed L2 output sidecars while preserving every L1 byte.
#[allow(clippy::too_many_arguments)]
pub fn create_and_encrypt_bundle_with_causal_outputs(
    identity: &UserIdentity,
    vouchers: Vec<Voucher>,
    recipient_id: &str,
    notes: Option<String>,
    forwarded_fingerprints: Vec<TransactionFingerprint>,
    quarantine_pairs: Vec<[TransactionFingerprint; 2]>,
    sender_profile_name: Option<String>,
    causal_outputs: std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
) -> Result<(Vec<u8>, TransactionBundle), VoucherCoreError> {
    create_and_encrypt_bundle_with_causal_outputs_and_wot(
        identity,
        vouchers,
        recipient_id,
        notes,
        forwarded_fingerprints,
        quarantine_pairs,
        sender_profile_name,
        causal_outputs,
        None,
        None,
    )
}

/// Creates a `TransactionBundle` with optional L2 causal outputs, optional piggybacked WOT sync package,
/// and optional piggybacked contact card JSON.
#[allow(clippy::too_many_arguments)]
pub fn create_and_encrypt_bundle_with_causal_outputs_and_wot(
    identity: &UserIdentity,
    vouchers: Vec<Voucher>,
    recipient_id: &str,
    notes: Option<String>,
    forwarded_fingerprints: Vec<TransactionFingerprint>,
    quarantine_pairs: Vec<[TransactionFingerprint; 2]>,
    sender_profile_name: Option<String>,
    causal_outputs: std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
    wot_sync_json: Option<String>,
    contact_card_json: Option<String>,
) -> Result<(Vec<u8>, TransactionBundle), VoucherCoreError> {
    create_and_encrypt_bundle_with_sync_locks(
        identity,
        vouchers,
        recipient_id,
        notes,
        forwarded_fingerprints,
        quarantine_pairs,
        sender_profile_name,
        causal_outputs,
        std::collections::BTreeMap::new(),
        Vec::new(),
        std::collections::BTreeMap::new(),
        Vec::new(),
        wot_sync_json,
        contact_card_json,
    )
}

/// Creates a `TransactionBundle` carrying full Sync Lock committee sidecars (`AnchorManifest` map,
/// offline `GenesisTicket`s, `root_mig_sigs` map, and collected hop `QuorumCertificate`s).
#[allow(clippy::too_many_arguments)]
pub fn create_and_encrypt_bundle_with_sync_locks(
    identity: &UserIdentity,
    vouchers: Vec<Voucher>,
    recipient_id: &str,
    notes: Option<String>,
    forwarded_fingerprints: Vec<TransactionFingerprint>,
    quarantine_pairs: Vec<[TransactionFingerprint; 2]>,
    sender_profile_name: Option<String>,
    causal_outputs: std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
    anchor_manifests: std::collections::BTreeMap<String, humoco_proto::AnchorManifest>,
    genesis_tickets: Vec<humoco_proto::GenesisTicket>,
    root_mig_sigs: std::collections::BTreeMap<String, String>,
    lock_receipts: Vec<humoco_proto::LockReceipt>,
    wot_sync_json: Option<String>,
    contact_card_json: Option<String>,
) -> Result<(Vec<u8>, TransactionBundle), VoucherCoreError> {
    if vouchers.len() > MAX_VOUCHERS_PER_BUNDLE {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Too many vouchers in bundle: {} exceeds maximum allowed {}",
                vouchers.len(),
                MAX_VOUCHERS_PER_BUNDLE
            )),
        ));
    }
    reject_duplicate_bundle_vouchers(&vouchers)?;
    let live_gossip_allowed = bundle_allows_live_gossip(&vouchers);
    let max_forwarded_fps = if live_gossip_allowed {
        MAX_FORWARDED_FINGERPRINTS_PER_BUNDLE
    } else {
        0
    };
    if forwarded_fingerprints.len() > max_forwarded_fps {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Too many forwarded fingerprints in bundle: {} exceeds maximum allowed ({})",
                forwarded_fingerprints.len(),
                max_forwarded_fps
            )),
        ));
    }
    let max_quarantine = if live_gossip_allowed {
        MAX_QUARANTINE_PAIRS_PER_BUNDLE
    } else {
        0
    };
    if quarantine_pairs.len() > max_quarantine {
        return Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(format!(
                "Too many quarantine pairs in bundle: {} exceeds maximum allowed ({})",
                quarantine_pairs.len(),
                max_quarantine
            )),
        ));
    }
    if anchor_manifests.len() > MAX_VOUCHERS_PER_BUNDLE
        || root_mig_sigs.len() > MAX_VOUCHERS_PER_BUNDLE
        || genesis_tickets.len() > vouchers.len().max(1) * MAX_GENESIS_TICKETS_PER_BUNDLE
        || lock_receipts.len() > vouchers.len().max(1) * MAX_LOCK_RECEIPTS_PER_VOUCHER
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidL2Proof,
        ));
    }
    if let Some(ref wot) = wot_sync_json
        && wot.len() > MAX_WOT_SYNC_BYTES
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "wot_sync_json exceeds maximum allowed size ({} > {} bytes)",
                wot.len(),
                MAX_WOT_SYNC_BYTES
            )),
        ));
    }
    if let Some(ref card) = contact_card_json
        && card.len() > MAX_CONTACT_CARD_JSON_BYTES
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "contact_card_json exceeds maximum allowed size ({} > {} bytes)",
                card.len(),
                MAX_CONTACT_CARD_JSON_BYTES
            )),
        ));
    }
    validate_bundle_privacy_homogeneity(&vouchers)?;
    validate_bundle_realm_homogeneity(&vouchers)?;
    validate_bundle_standard_homogeneity(&vouchers)?;
    let validated_recipient = ValidatedUserId::parse(recipient_id)?;
    let canonical_recipient = validated_recipient.as_str();

    let bundle = TransactionBundle {
        schema_version: crate::models::profile::CURRENT_BUNDLE_SCHEMA_VERSION,
        bundle_id: "".to_string(),
        sender_id: identity.user_id.clone(),
        recipient_id: canonical_recipient.to_string(),
        vouchers,
        timestamp: get_current_timestamp(),
        notes,
        sender_signature: "".to_string(),
        forwarded_fingerprints,
        quarantine_pairs,
        sender_profile_name,
        causal_outputs,
        anchor_manifests,
        genesis_tickets,
        root_mig_sigs,
        lock_receipts,
        wot_sync_json,
        contact_card_json,
        hmnn_anchor_params: std::collections::BTreeMap::new(),
        hmnn_commit_qcs: Vec::new(),
        hmnn_roster_chain: Vec::new(),
    };

    seal_and_finalize_bundle(identity, bundle, canonical_recipient)
}

/// Creates a `TransactionBundle` carrying HMNN v2+ notary cell sidecars (`schema_version = 2`,
/// strictly separated from Sync-Lock v1 sidecars per `B7` while permitting Tier-2 HMNN + Offline).
#[allow(clippy::too_many_arguments)]
pub fn create_and_encrypt_bundle_with_hmnn(
    identity: &UserIdentity,
    vouchers: Vec<Voucher>,
    recipient_id: &str,
    notes: Option<String>,
    forwarded_fingerprints: Vec<TransactionFingerprint>,
    quarantine_pairs: Vec<[TransactionFingerprint; 2]>,
    sender_profile_name: Option<String>,
    causal_outputs: std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
    root_mig_sigs: std::collections::BTreeMap<String, String>,
    hmnn_anchor_params: std::collections::BTreeMap<String, humoco_proto::hmnn::HmnnAnchorParams>,
    hmnn_commit_qcs: Vec<humoco_proto::hmnn::CommitQc>,
    hmnn_roster_chain: Vec<humoco_proto::hmnn::RosterCheckpoint>,
    wot_sync_json: Option<String>,
    contact_card_json: Option<String>,
) -> Result<(Vec<u8>, TransactionBundle), VoucherCoreError> {
    if vouchers.len() > MAX_VOUCHERS_PER_BUNDLE {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Too many vouchers in bundle: {} exceeds maximum allowed {}",
                vouchers.len(),
                MAX_VOUCHERS_PER_BUNDLE
            )),
        ));
    }
    reject_duplicate_bundle_vouchers(&vouchers)?;
    let live_gossip_allowed = bundle_allows_live_gossip(&vouchers);
    let max_forwarded_fps = if live_gossip_allowed {
        MAX_FORWARDED_FINGERPRINTS_PER_BUNDLE
    } else {
        0
    };
    if forwarded_fingerprints.len() > max_forwarded_fps {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Too many forwarded fingerprints in bundle: {} exceeds maximum allowed ({})",
                forwarded_fingerprints.len(),
                max_forwarded_fps
            )),
        ));
    }
    let max_quarantine = if live_gossip_allowed {
        MAX_QUARANTINE_PAIRS_PER_BUNDLE
    } else {
        0
    };
    if quarantine_pairs.len() > max_quarantine {
        return Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(format!(
                "Too many quarantine pairs in bundle: {} exceeds maximum allowed ({})",
                quarantine_pairs.len(),
                max_quarantine
            )),
        ));
    }
    let max_causal: usize = vouchers.iter().map(|v| v.transactions.len()).sum();
    if causal_outputs.len() > max_causal
        || root_mig_sigs.len() > MAX_VOUCHERS_PER_BUNDLE
        || hmnn_anchor_params.len() > MAX_VOUCHERS_PER_BUNDLE
        || hmnn_commit_qcs.len() > MAX_VOUCHERS_PER_BUNDLE
        || hmnn_roster_chain.len() > 64
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidL2Proof,
        ));
    }
    for (key, params) in &hmnn_anchor_params {
        if hex::encode(params.anchor_id()) != *key {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidL2Proof,
            ));
        }
    }
    if let Some(ref wot) = wot_sync_json
        && wot.len() > MAX_WOT_SYNC_BYTES
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "wot_sync_json exceeds maximum allowed size ({} > {} bytes)",
                wot.len(),
                MAX_WOT_SYNC_BYTES
            )),
        ));
    }
    if let Some(ref card) = contact_card_json
        && card.len() > MAX_CONTACT_CARD_JSON_BYTES
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "contact_card_json exceeds maximum allowed size ({} > {} bytes)",
                card.len(),
                MAX_CONTACT_CARD_JSON_BYTES
            )),
        ));
    }
    validate_bundle_privacy_homogeneity(&vouchers)?;
    validate_bundle_realm_homogeneity(&vouchers)?;
    validate_bundle_standard_homogeneity(&vouchers)?;
    let validated_recipient = ValidatedUserId::parse(recipient_id)?;
    let canonical_recipient = validated_recipient.as_str();

    let bundle = TransactionBundle {
        schema_version: crate::models::profile::HMNN_BUNDLE_SCHEMA_VERSION,
        bundle_id: String::new(),
        sender_id: identity.user_id.clone(),
        recipient_id: canonical_recipient.to_string(),
        vouchers,
        timestamp: get_current_timestamp(),
        notes,
        sender_signature: String::new(),
        forwarded_fingerprints,
        quarantine_pairs,
        sender_profile_name,
        causal_outputs,
        anchor_manifests: std::collections::BTreeMap::new(),
        genesis_tickets: Vec::new(),
        root_mig_sigs,
        lock_receipts: Vec::new(),
        wot_sync_json,
        contact_card_json,
        hmnn_anchor_params,
        hmnn_commit_qcs,
        hmnn_roster_chain,
    };

    seal_and_finalize_bundle(identity, bundle, canonical_recipient)
}

fn seal_and_finalize_bundle(
    identity: &UserIdentity,
    mut bundle: TransactionBundle,
    canonical_recipient: &str,
) -> Result<(Vec<u8>, TransactionBundle), VoucherCoreError> {
    let bundle_json_for_id = to_canonical_json(&bundle)?;
    bundle.bundle_id = get_hash(bundle_json_for_id);

    let signature = crate::services::crypto::sign_ed25519_domain(
        &identity.signing_key,
        crate::services::crypto::SIG_DOMAIN_BUNDLE,
        bundle.bundle_id.as_bytes(),
    );
    bundle.sender_signature = bs58::encode(signature.to_bytes()).into_string();
    let signed_bundle_bytes = Zeroizing::new(serde_json::to_vec(&bundle)?);
    if signed_bundle_bytes.len() > MAX_DECRYPTED_BUNDLE_BYTES {
        return Err(VoucherCoreError::Validation(
            ValidationError::BundleSizeExceeded {
                actual_bytes: signed_bundle_bytes.len(),
                max_bytes: MAX_DECRYPTED_BUNDLE_BYTES,
            },
        ));
    }

    let mut secure_container = SecureContainer::seal(
        identity,
        &ContainerConfig::TargetDid(
            canonical_recipient.to_string(),
            PrivacyMode::TrialDecryption,
        ),
        &signed_bundle_bytes,
        PayloadType::TransactionBundle, // content type
    )?;

    // A2 (Zero-Knowledge Envelope): TransactionBundle envelopes MUST NEVER carry
    // a plaintext Ed25519 signature made with the sender's permanent identity key,
    // regardless of Public/Flexible/Stealth mode — otherwise any relay/server can
    // distinguish Public vs Stealth and run an offline sender-identity oracle.
    // `container.i` remains verifiable (hashed over the empty-signature form), and
    // inner `bundle.sender_signature` guarantees sender authenticity after AEAD open.
    secure_container.signature = String::new();

    let container_bytes = serde_json::to_vec(&secure_container)?;
    if container_bytes.len() > MAX_CONTAINER_BYTES {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Container exceeds maximum size ({} > {} bytes)",
                container_bytes.len(),
                MAX_CONTAINER_BYTES
            )),
        ));
    }

    Ok((container_bytes, bundle))
}

/// Validates that all voucher chains in a bundle share the same privacy mode.
/// A bundle cannot mix anonymous/stealth and public transaction chains (fail-closed).
fn validate_bundle_privacy_homogeneity(vouchers: &[Voucher]) -> Result<(), ValidationError> {
    let has_anonymous = vouchers.iter().any(|v| {
        v.transactions.last().is_some_and(|tx| {
            tx.sender_id.is_none() || tx.recipient_id == crate::models::voucher::ANONYMOUS_ID
        })
    });
    let has_public = vouchers.iter().any(|v| {
        v.transactions.last().is_some_and(|tx| {
            tx.sender_id.is_some() && tx.recipient_id != crate::models::voucher::ANONYMOUS_ID
        })
    });
    if has_anonymous && has_public {
        return Err(ValidationError::MixedPrivacyModesInBundleForbidden);
    }
    Ok(())
}

/// Validates that all vouchers in a bundle share the same Live vs Test realm.
/// A bundle cannot mix non-redeemable test vouchers with live vouchers (fail-closed).
fn validate_bundle_realm_homogeneity(vouchers: &[Voucher]) -> Result<(), ValidationError> {
    let has_test = vouchers.iter().any(|v| v.non_redeemable_test_voucher);
    let has_live = vouchers.iter().any(|v| !v.non_redeemable_test_voucher);
    if has_test && has_live {
        return Err(ValidationError::MixedTestAndLiveVouchersInBundleForbidden);
    }
    Ok(())
}

/// Validates that all vouchers in a bundle share the same standard UUID (`#6`).
/// Mixed-standard bundles are rejected on both egress creation and ingress open.
fn validate_bundle_standard_homogeneity(vouchers: &[Voucher]) -> Result<(), ValidationError> {
    if let Some(first_uuid) = vouchers.first().map(|v| v.voucher_standard.uuid.as_str())
        && vouchers
            .iter()
            .any(|v| v.voucher_standard.uuid.as_str() != first_uuid)
    {
        return Err(ValidationError::MixedStandardsInBundleForbidden);
    }
    Ok(())
}

/// Maximum allowed decrypted `TransactionBundle` JSON payload size (2 MiB).
pub const MAX_DECRYPTED_BUNDLE_BYTES: usize = 2 * 1024 * 1024;

/// Maximum allowed `SecureContainer` size (3 MiB), re-exported from [`crate::models::secure_container`].
pub use crate::models::secure_container::MAX_CONTAINER_BYTES;

/// Returns `true` iff live offline gossip (`forwarded_fingerprints` / `quarantine_pairs`) may travel
/// in this bundle: non-empty voucher list with zero test vouchers (`#9`).
pub(crate) fn bundle_allows_live_gossip(vouchers: &[Voucher]) -> bool {
    !vouchers.is_empty() && vouchers.iter().all(|v| !v.non_redeemable_test_voucher)
}

pub fn open_and_verify_bundle(
    identity: &UserIdentity,
    container_bytes: &[u8],
) -> Result<TransactionBundle, VoucherCoreError> {
    let container = SecureContainer::from_json_bytes(container_bytes)?;

    if container.c != PayloadType::TransactionBundle {
        return Err(VoucherCoreError::InvalidPayloadType);
    }

    // HMC-SEC-06-03: Enforce the "no plaintext financial payloads" fuse on
    // the RECEIVE side as well. The creation-side check
    // (`PlaintextNotAllowedForFinancialPayload`) only binds honest senders;
    // without this gate a hand-crafted `EncryptionType::None` container is
    // processed end-to-end by the wallet (CWE-311).
    if container.et == EncryptionType::None {
        return Err(VoucherCoreError::PlaintextNotAllowedForFinancialPayload);
    }

    // HMC-SEC-06-01: Recompute the container integrity ID from the received
    // bytes before decryption. Both `i` and `signature` are excluded.
    container.verify_integrity()?;

    // A2 (Uniform Zero-Knowledge Envelope): TransactionBundle containers MUST carry
    // neither an outer permanent-key signature nor unprotected AEAD-exempt metadata,
    // uniformly across Public, Flexible, and Stealth modes.
    if !container.signature.is_empty() || container.unprotected.is_some() {
        return Err(ValidationError::InvalidContainerSignature.into());
    }

    let decrypted_bundle_bytes = Zeroizing::new(container.open(Some(identity), None)?);
    if decrypted_bundle_bytes.len() > MAX_DECRYPTED_BUNDLE_BYTES {
        return Err(VoucherCoreError::InvalidPayload(
            "Decrypted bundle exceeds maximum size".into(),
        ));
    }
    let mut bundle = TransactionBundle::from_json_bytes(&decrypted_bundle_bytes)?;

    if let Some(ref wot) = bundle.wot_sync_json
        && wot.len() > MAX_WOT_SYNC_BYTES
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "wot_sync_json exceeds maximum allowed size ({} > {} bytes)",
                wot.len(),
                MAX_WOT_SYNC_BYTES
            )),
        ));
    }

    if bundle.vouchers.len() > MAX_VOUCHERS_PER_BUNDLE {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Too many vouchers in bundle: {} exceeds maximum allowed {}",
                bundle.vouchers.len(),
                MAX_VOUCHERS_PER_BUNDLE
            )),
        ));
    }
    reject_duplicate_bundle_vouchers(&bundle.vouchers)?;
    for voucher in &bundle.vouchers {
        let depth = voucher.hop_depth();
        if depth > crate::models::voucher::MAX_PATH_DEPTH {
            return Err(VoucherCoreError::Validation(
                ValidationError::HopLimitExceeded {
                    depth,
                    max: crate::models::voucher::MAX_PATH_DEPTH,
                },
            ));
        }
    }
    if bundle.anchor_manifests.len() > MAX_VOUCHERS_PER_BUNDLE
        || bundle.root_mig_sigs.len() > MAX_VOUCHERS_PER_BUNDLE
        || bundle.genesis_tickets.len()
            > bundle.vouchers.len().max(1) * MAX_GENESIS_TICKETS_PER_BUNDLE
        || bundle.lock_receipts.len() > bundle.vouchers.len().max(1) * MAX_LOCK_RECEIPTS_PER_VOUCHER
    {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidL2Proof,
        ));
    }
    let live_gossip_allowed = bundle_allows_live_gossip(&bundle.vouchers);
    let max_forwarded_fps = if live_gossip_allowed {
        MAX_FORWARDED_FINGERPRINTS_PER_BUNDLE
    } else {
        0
    };
    if bundle.forwarded_fingerprints.len() > max_forwarded_fps {
        return Err(VoucherCoreError::Validation(
            ValidationError::InvalidTransaction(format!(
                "Too many forwarded fingerprints in bundle: {} exceeds maximum allowed ({})",
                bundle.forwarded_fingerprints.len(),
                max_forwarded_fps
            )),
        ));
    }
    let max_quarantine = if live_gossip_allowed {
        MAX_QUARANTINE_PAIRS_PER_BUNDLE
    } else {
        0
    };
    if bundle.quarantine_pairs.len() > max_quarantine {
        return Err(VoucherCoreError::Validation(
            ValidationError::SecurityViolation(format!(
                "Too many quarantine pairs in bundle: {} exceeds maximum allowed ({})",
                bundle.quarantine_pairs.len(),
                max_quarantine
            )),
        ));
    }

    validate_bundle_privacy_homogeneity(&bundle.vouchers)?;
    validate_bundle_realm_homogeneity(&bundle.vouchers)?;
    validate_bundle_standard_homogeneity(&bundle.vouchers)?;

    // HMC-SEC-06-01 (bundle level): Recompute `bundle_id` from the received
    // content and require an exact match. `bundle_id` and `sender_signature`
    // are excluded exactly as during creation. This enforces the documented
    // contract that the sender signature makes the ENTIRE bundle
    // tamper-proof; a stolen `(bundle_id, sender_signature)` pair can no
    // longer be re-attached to manipulated content (CWE-347).
    let mut bundle_for_hash = bundle.clone();
    bundle_for_hash.bundle_id = String::new();
    bundle_for_hash.sender_signature = String::new();
    let expected_bundle_id = get_hash(to_canonical_json(&bundle_for_hash)?);
    if bundle.bundle_id != expected_bundle_id {
        return Err(ValidationError::InvalidBundleSignature.into());
    }

    // Inner bundle authenticity is verified solely via `bundle.sender_signature`
    // (the outer envelope carries no signature for uniform Public/Stealth privacy).
    verify_bundle_signature(&bundle)?;

    // CORE-014: If contact_card_json exceeds MAX_CONTACT_CARD_JSON_BYTES, drop it (None)
    // after the signature and bundle_id have been verified so payment never fails because of an oversized card.
    if bundle
        .contact_card_json
        .as_ref()
        .is_some_and(|s| s.len() > MAX_CONTACT_CARD_JSON_BYTES)
    {
        bundle.contact_card_json = None;
    }

    Ok(bundle)
}

/// Verifies the digital signature of a `TransactionBundle`.
fn verify_bundle_signature(bundle: &TransactionBundle) -> Result<(), VoucherCoreError> {
    let validated_sender = ValidatedUserId::parse_exact(&bundle.sender_id)?;
    let sender_pubkey_ed = validated_sender.public_key();
    let signature_bytes = crate::services::crypto::decode_bs58_fixed::<64>(
        &bundle.sender_signature,
        "sender_signature",
    )
    .map_err(|e| ValidationError::SignatureDecodeError(e.to_string()))?;
    let signature = Signature::from_bytes(&signature_bytes);

    if !crate::services::crypto::verify_ed25519_domain(
        sender_pubkey_ed,
        crate::services::crypto::SIG_DOMAIN_BUNDLE,
        bundle.bundle_id.as_bytes(),
        &signature,
    ) {
        return Err(ValidationError::InvalidBundleSignature.into());
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::secure_container::ContainerConfig;
    use crate::services::crypto::{
        create_user_id, decode_base64, encode_base64, generate_ed25519_keypair_for_tests,
        sign_ed25519_domain,
    };

    #[test]
    fn test_verify_container_signature_invalid() {
        let (pub_key1, sign_key1) = generate_ed25519_keypair_for_tests(None);
        let id1 = crate::models::profile::UserIdentity {
            user_id: create_user_id(&pub_key1).unwrap(),
            signing_key: sign_key1,
            public_key: pub_key1,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        let (pub_key2, _sign_key2) = generate_ed25519_keypair_for_tests(None);
        let id2_str = create_user_id(&pub_key2).unwrap();

        let bundle_container = SecureContainer::seal(
            &id1,
            &ContainerConfig::TargetDid(id2_str.clone(), PrivacyMode::TrialDecryption),
            b"test_payload",
            PayloadType::TransactionBundle,
        )
        .unwrap();
        assert!(
            bundle_container.signature.is_empty(),
            "A2: TransactionBundle outer envelope signature must stay empty"
        );

        let mut container = SecureContainer::seal(
            &id1,
            &ContainerConfig::TargetDid(id2_str, PrivacyMode::TrialDecryption),
            b"test_payload",
            PayloadType::ProofOfDoubleSpend,
        )
        .unwrap();

        container
            .verify_container_signature(&id1.user_id)
            .expect("valid container signature baseline must pass");

        // Mutate signature
        let mut sig_bytes = decode_base64(&container.signature).unwrap();
        sig_bytes[0] ^= 0xFF; // Flip bits
        container.signature = encode_base64(&sig_bytes);

        let err = container.verify_container_signature(&id1.user_id);
        assert!(
            matches!(
                err,
                Err(VoucherCoreError::Validation(
                    ValidationError::InvalidContainerSignature
                ))
            ),
            "Expected InvalidContainerSignature, got {:?}",
            err
        );
    }

    #[test]
    fn test_verify_bundle_signature_invalid() {
        let (pub_key, sign_key) = generate_ed25519_keypair_for_tests(None);
        let user_id = create_user_id(&pub_key).unwrap();

        let mut bundle = TransactionBundle {
            schema_version: crate::models::profile::CURRENT_BUNDLE_SCHEMA_VERSION,
            causal_outputs: Default::default(),
            bundle_id: "test".to_string(),
            sender_id: user_id,
            recipient_id: "test2".to_string(),
            vouchers: vec![],
            timestamp: "0".to_string(),
            notes: None,
            sender_signature: "".to_string(),
            forwarded_fingerprints: vec![],
            quarantine_pairs: vec![],
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: None,
            anchor_manifests: Default::default(),
            genesis_tickets: vec![],
            root_mig_sigs: Default::default(),
            lock_receipts: vec![],
            ..Default::default()
        };

        let signature = sign_ed25519_domain(
            &sign_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            b"different_data",
        );
        bundle.sender_signature = bs58::encode(signature.to_bytes()).into_string();

        let err = verify_bundle_signature(&bundle);
        assert!(
            matches!(
                err,
                Err(VoucherCoreError::Validation(
                    ValidationError::InvalidBundleSignature
                ))
            ),
            "Expected InvalidBundleSignature, got {:?}",
            err
        );
    }

    #[test]
    fn test_bundle_wot_sync_roundtrip_public() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        let wot_sync_payload = r#"{"version":1,"trust_list":["did:key:zTest"]}"#.to_string();

        let (container_bytes, created_bundle) =
            create_and_encrypt_bundle_with_causal_outputs_and_wot(
                &alice,
                vec![],
                &bob.user_id,
                Some("Test wot sync".to_string()),
                vec![],
                vec![],
                None,
                Default::default(),
                Some(wot_sync_payload.clone()),
                None,
            )
            .expect("Bundle creation with wot_sync_json must succeed");

        assert_eq!(created_bundle.wot_sync_json, Some(wot_sync_payload.clone()));

        // Decrypt on Bob's side
        let opened_bundle = open_and_verify_bundle(&bob, &container_bytes)
            .expect("Bob must successfully open and verify bundle");

        assert_eq!(opened_bundle.wot_sync_json, Some(wot_sync_payload));
        assert_eq!(opened_bundle.bundle_id, created_bundle.bundle_id);
        assert_eq!(opened_bundle.sender_id, alice.user_id);
    }

    #[test]
    fn test_bundle_wot_sync_roundtrip_stealth() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        let (_, _, _, _, mut stealth_voucher, _) = crate::test_utils::setup_voucher_with_one_tx();
        let last_tx = stealth_voucher
            .transactions
            .last_mut()
            .expect("voucher must have a transaction");
        last_tx.recipient_id = crate::models::voucher::ANONYMOUS_ID.to_string();
        last_tx.sender_id = None;

        let wot_sync_payload = r#"{"stealth_sync":true}"#.to_string();

        let (container_bytes, created_bundle) =
            create_and_encrypt_bundle_with_causal_outputs_and_wot(
                &alice,
                vec![stealth_voucher],
                &bob.user_id,
                None,
                vec![],
                vec![],
                None,
                Default::default(),
                Some(wot_sync_payload.clone()),
                None,
            )
            .expect("Stealth bundle creation with wot_sync_json must succeed");

        // Verify that in stealth mode, container envelope signature is cleared (HMSEC-SA06-08)
        let container: SecureContainer = serde_json::from_slice(&container_bytes).unwrap();
        assert!(
            container.signature.is_empty(),
            "Stealth mode envelope signature must be cleared"
        );

        // Decrypt on Bob's side
        let opened_bundle = open_and_verify_bundle(&bob, &container_bytes)
            .expect("Bob must successfully open and verify stealth bundle");

        assert_eq!(opened_bundle.wot_sync_json, Some(wot_sync_payload));
        assert_eq!(opened_bundle.bundle_id, created_bundle.bundle_id);
    }

    #[test]
    fn test_bundle_wot_sync_oversized_rejected() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        // 0. Exact MAX_WOT_SYNC_BYTES boundary must succeed at creation and receive
        let boundary_wot = "x".repeat(MAX_WOT_SYNC_BYTES);
        let (ok_bytes, _) = create_and_encrypt_bundle_with_causal_outputs_and_wot(
            &alice,
            vec![],
            &bob.user_id,
            None,
            vec![],
            vec![],
            None,
            Default::default(),
            Some(boundary_wot),
            None,
        )
        .expect("MAX_WOT_SYNC_BYTES boundary must succeed");
        let opened_boundary = open_and_verify_bundle(&bob, &ok_bytes)
            .expect("MAX_WOT_SYNC_BYTES bundle must open cleanly");
        assert_eq!(
            opened_boundary.wot_sync_json.as_deref().map(str::len),
            Some(MAX_WOT_SYNC_BYTES)
        );

        let oversized_wot = "x".repeat(MAX_WOT_SYNC_BYTES + 1);

        // 1. Rejected at creation
        let create_err = create_and_encrypt_bundle_with_causal_outputs_and_wot(
            &alice,
            vec![],
            &bob.user_id,
            None,
            vec![],
            vec![],
            None,
            Default::default(),
            Some(oversized_wot.clone()),
            None,
        );
        assert!(
            matches!(
                create_err,
                Err(VoucherCoreError::Validation(ValidationError::InvalidTransaction(ref msg)))
                    if msg.contains("wot_sync_json exceeds maximum allowed size")
            ),
            "Expected oversized wot_sync error on create, got {:?}",
            create_err
        );

        // 2. Rejected at receive / open_and_verify_bundle
        let mut bundle = TransactionBundle {
            schema_version: crate::models::profile::CURRENT_BUNDLE_SCHEMA_VERSION,
            causal_outputs: Default::default(),
            bundle_id: String::new(),
            sender_id: alice.user_id.clone(),
            recipient_id: bob.user_id.clone(),
            vouchers: vec![],
            timestamp: crate::services::utils::get_current_timestamp(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: vec![],
            quarantine_pairs: vec![],
            sender_profile_name: None,
            wot_sync_json: Some(oversized_wot),
            contact_card_json: None,
            anchor_manifests: Default::default(),
            genesis_tickets: vec![],
            root_mig_sigs: Default::default(),
            lock_receipts: vec![],
            ..Default::default()
        };
        bundle.bundle_id = get_hash(to_canonical_json(&bundle).unwrap());
        let sig = sign_ed25519_domain(
            &alice.signing_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            bundle.bundle_id.as_bytes(),
        );
        bundle.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        let bundle_bytes = serde_json::to_vec(&bundle).unwrap();

        let mut container = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &bundle_bytes,
            PayloadType::TransactionBundle,
        )
        .unwrap();
        container.signature = String::new();
        let container_bytes = serde_json::to_vec(&container).unwrap();

        let open_err = open_and_verify_bundle(&bob, &container_bytes);
        assert!(
            matches!(
                open_err,
                Err(VoucherCoreError::Validation(ValidationError::InvalidTransaction(ref msg)))
                    if msg.contains("wot_sync_json exceeds maximum allowed size")
            ),
            "Expected oversized wot_sync error on open, got {:?}",
            open_err
        );
    }

    #[test]
    fn test_bundle_contact_card_roundtrip() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        let card_payload = r#"{"name":"Alice Smith","email":"alice@example.com"}"#.to_string();

        let (container_bytes, created_bundle) =
            create_and_encrypt_bundle_with_causal_outputs_and_wot(
                &alice,
                vec![],
                &bob.user_id,
                Some("Here is my card".to_string()),
                vec![],
                vec![],
                None,
                Default::default(),
                None,
                Some(card_payload.clone()),
            )
            .expect("Bundle creation with contact_card_json must succeed");

        assert_eq!(created_bundle.contact_card_json, Some(card_payload.clone()));

        let opened_bundle = open_and_verify_bundle(&bob, &container_bytes)
            .expect("Bob must successfully open and verify bundle");

        assert_eq!(opened_bundle.contact_card_json, Some(card_payload));
        assert_eq!(opened_bundle.bundle_id, created_bundle.bundle_id);
    }

    #[test]
    fn test_bundle_contact_card_missing_omitted_in_json() {
        let bundle = TransactionBundle {
            contact_card_json: None,
            ..Default::default()
        };
        let json = serde_json::to_string(&bundle).unwrap();
        assert!(!json.contains("contact_card_json"));
    }

    #[test]
    fn test_bundle_contact_card_oversized_rejected_on_creation() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        // Exact MAX_CONTACT_CARD_JSON_BYTES boundary must succeed at creation and receive
        let boundary_card = "c".repeat(MAX_CONTACT_CARD_JSON_BYTES);
        let (ok_bytes, _) = create_and_encrypt_bundle_with_causal_outputs_and_wot(
            &alice,
            vec![],
            &bob.user_id,
            None,
            vec![],
            vec![],
            None,
            Default::default(),
            None,
            Some(boundary_card),
        )
        .expect("MAX_CONTACT_CARD_JSON_BYTES boundary must succeed");
        let opened_boundary = open_and_verify_bundle(&bob, &ok_bytes)
            .expect("MAX_CONTACT_CARD_JSON_BYTES bundle must open cleanly");
        assert_eq!(
            opened_boundary.contact_card_json.as_deref().map(str::len),
            Some(MAX_CONTACT_CARD_JSON_BYTES)
        );

        let oversized_card = "c".repeat(MAX_CONTACT_CARD_JSON_BYTES + 1);

        let create_err = create_and_encrypt_bundle_with_causal_outputs_and_wot(
            &alice,
            vec![],
            &bob.user_id,
            None,
            vec![],
            vec![],
            None,
            Default::default(),
            None,
            Some(oversized_card),
        );
        assert!(
            matches!(
                create_err,
                Err(VoucherCoreError::Validation(ValidationError::InvalidTransaction(ref msg)))
                    if msg.contains("contact_card_json exceeds maximum allowed size")
            ),
            "Expected oversized contact_card error on create, got {:?}",
            create_err
        );
    }

    #[test]
    fn test_bundle_contact_card_oversized_dropped_on_receive() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        // Handcraft a bundle with >8192 bytes contact_card_json and sign it legitimately
        let oversized_card = "c".repeat(MAX_CONTACT_CARD_JSON_BYTES + 100);
        let mut bundle = TransactionBundle {
            schema_version: crate::models::profile::CURRENT_BUNDLE_SCHEMA_VERSION,
            causal_outputs: Default::default(),
            bundle_id: String::new(),
            sender_id: alice.user_id.clone(),
            recipient_id: bob.user_id.clone(),
            vouchers: vec![],
            timestamp: crate::services::utils::get_current_timestamp(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: vec![],
            quarantine_pairs: vec![],
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: Some(oversized_card),
            anchor_manifests: Default::default(),
            genesis_tickets: vec![],
            root_mig_sigs: Default::default(),
            lock_receipts: vec![],
            ..Default::default()
        };
        bundle.bundle_id = get_hash(to_canonical_json(&bundle).unwrap());
        let sig = sign_ed25519_domain(
            &alice.signing_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            bundle.bundle_id.as_bytes(),
        );
        bundle.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        let bundle_bytes = serde_json::to_vec(&bundle).unwrap();

        let mut container = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &bundle_bytes,
            PayloadType::TransactionBundle,
        )
        .unwrap();
        container.signature = String::new();
        let container_bytes = serde_json::to_vec(&container).unwrap();

        // On receive: verification succeeds, payment is NOT rejected, but contact_card_json is None!
        let opened_bundle = open_and_verify_bundle(&bob, &container_bytes)
            .expect("Receive must succeed even if contact_card_json is oversized");
        assert_eq!(opened_bundle.contact_card_json, None);
        assert_eq!(opened_bundle.bundle_id, bundle.bundle_id);
    }

    #[test]
    fn test_bundle_contact_card_opaque_garbage_payload() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        // Garbage non-JSON string with control/unicode characters
        let garbage = "not-json\x00\x01\x1f---🚀🎉\n\t--random-bytes-opaque";

        let (container_bytes, created_bundle) =
            create_and_encrypt_bundle_with_causal_outputs_and_wot(
                &alice,
                vec![],
                &bob.user_id,
                None,
                vec![],
                vec![],
                None,
                Default::default(),
                None,
                Some(garbage.to_string()),
            )
            .expect("Bundle creation with opaque garbage payload must succeed");

        assert_eq!(created_bundle.contact_card_json, Some(garbage.to_string()));

        let opened_bundle = open_and_verify_bundle(&bob, &container_bytes)
            .expect("Bob must successfully open bundle with opaque garbage");

        assert_eq!(opened_bundle.contact_card_json, Some(garbage.to_string()));
    }

    #[test]
    fn test_bundle_contact_card_tampering_detected() {
        let (pub_a, sign_a) = generate_ed25519_keypair_for_tests(None);
        let alice = UserIdentity {
            user_id: create_user_id(&pub_a).unwrap(),
            signing_key: sign_a,
            public_key: pub_a,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };
        let (pub_b, sign_b) = generate_ed25519_keypair_for_tests(None);
        let bob = UserIdentity {
            user_id: create_user_id(&pub_b).unwrap(),
            signing_key: sign_b,
            public_key: pub_b,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        };

        let card_payload = r#"{"name":"Alice Smith"}"#.to_string();

        let mut bundle = TransactionBundle {
            schema_version: crate::models::profile::CURRENT_BUNDLE_SCHEMA_VERSION,
            causal_outputs: Default::default(),
            bundle_id: String::new(),
            sender_id: alice.user_id.clone(),
            recipient_id: bob.user_id.clone(),
            vouchers: vec![],
            timestamp: crate::services::utils::get_current_timestamp(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: vec![],
            quarantine_pairs: vec![],
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: Some(card_payload),
            anchor_manifests: Default::default(),
            genesis_tickets: vec![],
            root_mig_sigs: Default::default(),
            lock_receipts: vec![],
            ..Default::default()
        };
        bundle.bundle_id = get_hash(to_canonical_json(&bundle).unwrap());
        let sig = sign_ed25519_domain(
            &alice.signing_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            bundle.bundle_id.as_bytes(),
        );
        bundle.sender_signature = bs58::encode(sig.to_bytes()).into_string();

        // 0. Positive baseline: unmodified signed bundle opens cleanly with exact card payload
        let valid_bytes = serde_json::to_vec(&bundle).unwrap();
        let mut valid_container = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &valid_bytes,
            PayloadType::TransactionBundle,
        )
        .unwrap();
        valid_container.signature = String::new();
        let opened_valid =
            open_and_verify_bundle(&bob, &serde_json::to_vec(&valid_container).unwrap())
                .expect("Unmodified bundle with contact_card_json must verify");
        assert_eq!(
            opened_valid.contact_card_json.as_deref(),
            Some(r#"{"name":"Alice Smith"}"#)
        );

        // 1. Tamper by changing payload content
        let mut tampered_bundle = bundle.clone();
        tampered_bundle.contact_card_json = Some(r#"{"name":"Eve Smith"}"#.to_string());
        let tampered_bytes = serde_json::to_vec(&tampered_bundle).unwrap();
        let mut container = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &tampered_bytes,
            PayloadType::TransactionBundle,
        )
        .unwrap();
        container.signature = String::new();
        let res = open_and_verify_bundle(&bob, &serde_json::to_vec(&container).unwrap());
        assert!(matches!(
            res,
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidBundleSignature
            ))
        ));

        // 2. Tamper by clearing payload (Some -> None)
        let mut tampered_bundle2 = bundle.clone();
        tampered_bundle2.contact_card_json = None;
        let tampered_bytes2 = serde_json::to_vec(&tampered_bundle2).unwrap();
        let mut container2 = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &tampered_bytes2,
            PayloadType::TransactionBundle,
        )
        .unwrap();
        container2.signature = String::new();
        let res2 = open_and_verify_bundle(&bob, &serde_json::to_vec(&container2).unwrap());
        assert!(matches!(
            res2,
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidBundleSignature
            ))
        ));
    }

    #[test]
    fn test_zero_voucher_bundle_rejects_forwarded_fingerprints_on_create_and_open() {
        let alice = crate::test_utils::ACTORS.alice.identity.clone();
        let bob = crate::test_utils::ACTORS.bob.identity.clone();
        let fp = crate::models::conflict::TransactionFingerprint {
            ds_tag: "ds_zero".into(),
            t_id: "tx_zero".into(),
            encrypted_timestamp: 1,
            layer2_signature: String::new(),
            sender_ephemeral_pub: String::new(),
            deletable_at: String::new(),
            commitment_c: "c".into(),
            trap_p: "p".into(),
            sigma_c: "sc".into(),
            sigma_z_x: "zx".into(),
            sigma_z_h: "zh".into(),
            voucher_hop_binding: "v".into(),
            privacy_guard_hash: String::new(),
            non_redeemable_test_voucher: false,
        };
        let create_err = create_and_encrypt_bundle_with_sync_locks(
            &alice,
            vec![],
            &bob.user_id,
            None,
            vec![fp.clone()],
            vec![],
            None,
            std::collections::BTreeMap::new(),
            std::collections::BTreeMap::new(),
            vec![],
            std::collections::BTreeMap::new(),
            vec![],
            None,
            None,
        )
        .unwrap_err();
        assert!(
            matches!(
                create_err,
                VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
            ),
            "0-voucher bundle creation with forwarded_fingerprints must fail, got: {create_err:?}"
        );

        let bundle = TransactionBundle {
            schema_version: 1,
            bundle_id: String::new(),
            sender_id: alice.user_id.clone(),
            recipient_id: bob.user_id.clone(),
            vouchers: vec![],
            timestamp: "2026-01-01T00:00:00Z".into(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: vec![fp],
            quarantine_pairs: vec![],
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: None,
            causal_outputs: std::collections::BTreeMap::new(),
            anchor_manifests: std::collections::BTreeMap::new(),
            genesis_tickets: vec![],
            root_mig_sigs: std::collections::BTreeMap::new(),
            lock_receipts: vec![],
            ..Default::default()
        };
        let mut signed = bundle;
        signed.bundle_id = get_hash(to_canonical_json(&signed).unwrap());
        let sig = sign_ed25519_domain(
            &alice.signing_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            signed.bundle_id.as_bytes(),
        );
        signed.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        let mut container = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &serde_json::to_vec(&signed).unwrap(),
            PayloadType::TransactionBundle,
        )
        .unwrap();
        container.signature = String::new();
        let open_err =
            open_and_verify_bundle(&bob, &serde_json::to_vec(&container).unwrap()).unwrap_err();
        assert!(
            matches!(
                open_err,
                VoucherCoreError::Validation(ValidationError::InvalidTransaction(_))
            ),
            "opening 0-voucher bundle with forwarded_fingerprints must fail, got: {open_err:?}"
        );
    }

    #[test]
    fn test_zero_voucher_bundle_rejects_quarantine_pairs_on_create_and_open() {
        let alice = crate::test_utils::ACTORS.alice.identity.clone();
        let bob = crate::test_utils::ACTORS.bob.identity.clone();
        let fp = crate::models::conflict::TransactionFingerprint {
            ds_tag: "ds_qp".into(),
            t_id: "tx_qp".into(),
            encrypted_timestamp: 1,
            layer2_signature: String::new(),
            sender_ephemeral_pub: String::new(),
            deletable_at: String::new(),
            commitment_c: "c".into(),
            trap_p: "p".into(),
            sigma_c: "sc".into(),
            sigma_z_x: "zx".into(),
            sigma_z_h: "zh".into(),
            voucher_hop_binding: "v".into(),
            privacy_guard_hash: String::new(),
            non_redeemable_test_voucher: false,
        };
        let create_err = create_and_encrypt_bundle_with_sync_locks(
            &alice,
            vec![],
            &bob.user_id,
            None,
            vec![],
            vec![[fp.clone(), fp.clone()]],
            None,
            std::collections::BTreeMap::new(),
            std::collections::BTreeMap::new(),
            vec![],
            std::collections::BTreeMap::new(),
            vec![],
            None,
            None,
        )
        .unwrap_err();
        assert!(
            matches!(
                create_err,
                VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
            ),
            "0-voucher bundle creation with quarantine_pairs must fail, got: {create_err:?}"
        );

        let mut signed = TransactionBundle {
            schema_version: 1,
            bundle_id: String::new(),
            sender_id: alice.user_id.clone(),
            recipient_id: bob.user_id.clone(),
            vouchers: vec![],
            timestamp: "2026-01-01T00:00:00Z".into(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: vec![],
            quarantine_pairs: vec![[fp.clone(), fp]],
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: None,
            causal_outputs: std::collections::BTreeMap::new(),
            anchor_manifests: std::collections::BTreeMap::new(),
            genesis_tickets: vec![],
            root_mig_sigs: std::collections::BTreeMap::new(),
            lock_receipts: vec![],
            ..Default::default()
        };
        signed.bundle_id = get_hash(to_canonical_json(&signed).unwrap());
        let sig = sign_ed25519_domain(
            &alice.signing_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            signed.bundle_id.as_bytes(),
        );
        signed.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        let mut container = SecureContainer::seal(
            &alice,
            &ContainerConfig::TargetDid(bob.user_id.clone(), PrivacyMode::TrialDecryption),
            &serde_json::to_vec(&signed).unwrap(),
            PayloadType::TransactionBundle,
        )
        .unwrap();
        container.signature = String::new();
        let open_err =
            open_and_verify_bundle(&bob, &serde_json::to_vec(&container).unwrap()).unwrap_err();
        assert!(
            matches!(
                open_err,
                VoucherCoreError::Validation(ValidationError::SecurityViolation(_))
            ),
            "opening 0-voucher bundle with quarantine_pairs must fail, got: {open_err:?}"
        );
    }

    #[test]
    fn w6_09_bundle_allows_live_gossip_rejects_empty_test_and_mixed_bundles() {
        let std_def = &crate::test_utils::MINUTO_STANDARD.0;
        let std_hash = &crate::test_utils::MINUTO_STANDARD.1;
        let alice = &crate::test_utils::ACTORS.alice;
        let mut v_data =
            crate::test_utils::create_minuto_voucher_data(crate::models::profile::PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            });
        v_data.nominal_value.amount = "10.00".into();
        let mut live = crate::test_utils::create_voucher_for_manipulation(
            v_data,
            std_def,
            std_hash,
            &alice.signing_key,
        );
        live.non_redeemable_test_voucher = false;
        let mut test_v = live.clone();
        test_v.non_redeemable_test_voucher = true;

        assert!(!bundle_allows_live_gossip(&[]));
        assert!(bundle_allows_live_gossip(std::slice::from_ref(&live)));
        assert!(!bundle_allows_live_gossip(std::slice::from_ref(&test_v)));
        assert!(!bundle_allows_live_gossip(&[live, test_v]));
    }
}
