//! # src/models/profile.rs
//!
//! Defines the data structures for a complete user profile,
//! including identity, voucher holdings, and a history of transaction bundles.
//! These structures are responsible for managing a user's "wallet".

use crate::models::conflict::TransactionFingerprint;
use crate::models::voucher::Address; // Imports the Address structure
use crate::models::voucher::Voucher;
use crate::wallet::instance::VoucherInstance;
use ed25519_dalek::{SigningKey, VerifyingKey as EdPublicKey};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use zeroize::ZeroizeOnDrop;

/// Represents the cryptographic identity of a user.
/// The private key is kept securely in memory and zeroized on drop.
#[derive(ZeroizeOnDrop, Clone)]
pub struct UserIdentity {
    /// The user's private Ed25519 key.
    /// **Important:** This key is not serialized and never leaves the profile.
    /// `ed25519_dalek::SigningKey` already implements `ZeroizeOnDrop` natively.
    pub signing_key: SigningKey,
    /// The public Ed25519 key, derived from the private key.
    #[zeroize(skip)]
    pub public_key: EdPublicKey,
    /// The public, shareable user ID, generated from the public key.
    #[zeroize(skip)]
    pub user_id: String,
    /// Optional BIP-39 mnemonic entropy bytes (16 or 32 bytes) zeroized on drop.
    pub mnemonic_entropy: Option<Vec<u8>>,
    /// Optional language used for the retained BIP-39 mnemonic phrase.
    #[zeroize(skip)]
    pub mnemonic_language: Option<crate::services::mnemonic::MnemonicLanguage>,
    /// Indicates whether a BIP-39 25th-word passphrase was supplied during profile creation.
    /// Note: The actual passphrase is NEVER stored.
    #[zeroize(skip)]
    pub has_bip39_passphrase: bool,
    /// Encrypted metadata flag indicating whether the isolated mnemonic vault on disk still
    /// retains recovery words. Preserved across `clear_mnemonic_cache()` so `DailyPay` sessions
    /// can accurately report status without decrypting the mnemonic vault.
    #[zeroize(skip)]
    pub mnemonic_retained: bool,
}

impl UserIdentity {
    /// Securely wipes any cached mnemonic entropy and metadata from RAM.
    pub fn clear_mnemonic_cache(&mut self) {
        if let Some(ref mut entropy) = self.mnemonic_entropy {
            zeroize::Zeroize::zeroize(entropy);
        }
        self.mnemonic_entropy = None;
        self.mnemonic_language = None;
        self.has_bip39_passphrase = false;
    }
}

/// An enum indicating the direction of a transaction from the profile holder's perspective.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Default)]
pub enum TransactionDirection {
    #[default]
    Sent,
    Received,
}

/// A lightweight summary of a `TransactionBundle` for display in a history.
/// Contains all metadata, but instead of the full vouchers, only their IDs.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Default)]
pub struct TransactionBundleHeader {
    /// The unique ID of the associated bundle.
    pub bundle_id: String,
    /// The user ID of the sender.
    pub sender_id: String,
    /// The user ID of the recipient.
    pub recipient_id: String,
    /// A list of IDs of the vouchers transferred in this bundle.
    pub voucher_ids: Vec<String>,
    /// The timestamp of bundle creation in ISO 8601 format.
    pub timestamp: String,
    /// An optional note added by the sender.
    pub notes: Option<String>,
    /// The digital signature of the sender confirming the authenticity of the bundle.
    pub sender_signature: String,
    /// Indicates whether the bundle was sent or received.
    pub direction: TransactionDirection,
    /// Optional profile name of the sender.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sender_profile_name: Option<String>,
    /// Maximum `valid_until` across the bundle's vouchers so expired `Received` headers can be pruned safely.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_valid_until: Option<String>,
}

/// Current canonical schema version for `TransactionBundle` envelopes (Sync-Lock / Offline).
pub const CURRENT_BUNDLE_SCHEMA_VERSION: u32 = 1;

/// Wire schema version for HMNN v2+ notary bundles (`B7` strict separation from Sync-Lock v1).
pub const HMNN_BUNDLE_SCHEMA_VERSION: u32 = 2;

/// Represents a complete, signed bundle for an exchange of vouchers.
/// This is the atomic unit exchanged between users.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct TransactionBundle {
    /// Wire schema version (`1`).
    pub schema_version: u32,
    /// A unique ID for this bundle, generated from the hash of its content (excluding signature).
    pub bundle_id: String,
    /// The user ID of the sender.
    pub sender_id: String,
    /// The user ID of the recipient.
    pub recipient_id: String,
    /// A list of the full `Voucher` objects being transferred.
    pub vouchers: Vec<Voucher>,
    /// The timestamp of bundle creation in ISO 8601 format.
    pub timestamp: String,
    /// An optional note visible to the recipient.
    pub notes: Option<String>,
    /// The digital signature of the sender signing the `bundle_id`, thus making the
    /// entire bundle tamper-proof.
    pub sender_signature: String,

    /// The list of forwarded fingerprints supporting double-spend detection.
    #[serde(default)]
    pub forwarded_fingerprints: Vec<TransactionFingerprint>,

    /// Quarantine pairs carried on-top for immediate fraud propagation.
    #[serde(default)]
    pub quarantine_pairs: Vec<[TransactionFingerprint; 2]>,
    /// Optional signed L2 output sidecars in the transport envelope, not in L1.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub causal_outputs: std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,

    /// Voucher-pinned Sync Lock committee manifests, keyed by hex-encoded `effective_anchor_id`.
    ///
    /// **Architectural Invariant (ADR-001):** `bundle_id` hashes canonical JSON of `TransactionBundle`.
    /// Future additive L2 sidecars MUST either use `#[serde(default, skip_serializing_if = "Option::is_none")]`
    /// (preserving byte-identical `bundle_id` for Sync-Lock bundles) or a dedicated `SecureContainer`
    /// `PayloadType`, ensuring older clients fail closed cleanly.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub anchor_manifests: std::collections::BTreeMap<String, humoco_proto::AnchorManifest>,

    /// Server-signed offline `GenesisTicket`s for initial bucket creation.
    #[serde(default)]
    pub genesis_tickets: Vec<humoco_proto::GenesisTicket>,

    /// Offline creator migration signatures authorizing `depth == 0` (`HUMOCO_ROOT_MIG_AUTH_V1`),
    /// keyed by each voucher's `init.t_id` and hex-encoded (64 bytes).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub root_mig_sigs: std::collections::BTreeMap<String, String>,

    /// Verified hop `LockReceipt`s carried along offline/online transfers (`0..m`).
    #[serde(default)]
    pub lock_receipts: Vec<humoco_proto::LockReceipt>,

    /// Optional profile name of the sender.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sender_profile_name: Option<String>,

    /// Optional serialized WOT sync package for trust graph piggybacking.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub wot_sync_json: Option<String>,

    /// Optional serialized contact card JSON for marketplace piggybacking.
    /// This field is an opaque transport payload, not interpreted by `human-money-core`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contact_card_json: Option<String>,

    /// HMNN v2+ cell anchor parameters keyed by lowercase 64-hex `anchor_id` (`schema_version = 2`).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub hmnn_anchor_params:
        std::collections::BTreeMap<String, humoco_proto::hmnn::HmnnAnchorParams>,

    /// Verified HMNN v2+ `CommitQc` certificates carried for `0-RTT` offline checkout (`schema_version = 2`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hmnn_commit_qcs: Vec<humoco_proto::hmnn::CommitQc>,

    /// Compact HMNN v2+ `RosterCheckpoint` chain steps carried for `0-RTT` verification (`schema_version = 2`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hmnn_roster_chain: Vec<humoco_proto::hmnn::RosterCheckpoint>,
}

impl Default for TransactionBundle {
    fn default() -> Self {
        Self {
            schema_version: CURRENT_BUNDLE_SCHEMA_VERSION,
            bundle_id: String::new(),
            sender_id: String::new(),
            recipient_id: String::new(),
            vouchers: Vec::new(),
            timestamp: String::new(),
            notes: None,
            sender_signature: String::new(),
            forwarded_fingerprints: Vec::new(),
            quarantine_pairs: Vec::new(),
            causal_outputs: std::collections::BTreeMap::new(),
            anchor_manifests: std::collections::BTreeMap::new(),
            genesis_tickets: Vec::new(),
            root_mig_sigs: std::collections::BTreeMap::new(),
            lock_receipts: Vec::new(),
            sender_profile_name: None,
            wot_sync_json: None,
            contact_card_json: None,
            hmnn_anchor_params: std::collections::BTreeMap::new(),
            hmnn_commit_qcs: Vec::new(),
            hmnn_roster_chain: Vec::new(),
        }
    }
}

impl TransactionBundle {
    /// Deserializes a `TransactionBundle` from JSON bytes, validating both bundle and nested voucher versions,
    /// plus `B7` strict separation between `Online-Postfach` (`schema_version = 1`) and `Notar-Netz` (`schema_version = 2`).
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, crate::error::VoucherCoreError> {
        crate::services::utils::deserialize_versioned_json(
            bytes,
            "transaction_bundle",
            HMNN_BUNDLE_SCHEMA_VERSION,
            |bundle: &TransactionBundle| {
                crate::services::utils::check_schema_version(
                    "transaction_bundle",
                    bundle.schema_version,
                    HMNN_BUNDLE_SCHEMA_VERSION,
                )?;
                if bundle.schema_version == CURRENT_BUNDLE_SCHEMA_VERSION {
                    if !bundle.hmnn_anchor_params.is_empty()
                        || !bundle.hmnn_commit_qcs.is_empty()
                        || !bundle.hmnn_roster_chain.is_empty()
                    {
                        return Err(crate::error::VoucherCoreError::Validation(
                            crate::error::ValidationError::SecurityViolation(
                                "Sync-Lock v1 bundle must not contain HMNN v2 sidecars".to_string(),
                            ),
                        ));
                    }
                } else if bundle.schema_version == HMNN_BUNDLE_SCHEMA_VERSION {
                    if !bundle.anchor_manifests.is_empty()
                        || !bundle.genesis_tickets.is_empty()
                        || !bundle.lock_receipts.is_empty()
                    {
                        return Err(crate::error::VoucherCoreError::Validation(
                            crate::error::ValidationError::SecurityViolation(
                                "HMNN v2 bundle must not mix Sync-Lock v1 sidecars (B7)"
                                    .to_string(),
                            ),
                        ));
                    }
                    if bundle.hmnn_anchor_params.len()
                        > crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE
                        || bundle.hmnn_commit_qcs.len()
                            > crate::services::bundle_processor::MAX_VOUCHERS_PER_BUNDLE
                        || bundle.hmnn_roster_chain.len() > 64
                    {
                        return Err(crate::error::VoucherCoreError::Validation(
                            crate::error::ValidationError::InvalidL2Proof,
                        ));
                    }
                    for (key, params) in &bundle.hmnn_anchor_params {
                        if hex::encode(params.anchor_id()) != *key {
                            return Err(crate::error::VoucherCoreError::Validation(
                                crate::error::ValidationError::InvalidL2Proof,
                            ));
                        }
                    }
                }
                for v in &bundle.vouchers {
                    crate::services::utils::check_schema_version(
                        "voucher",
                        v.schema_version,
                        crate::models::voucher::CURRENT_VOUCHER_SCHEMA_VERSION,
                    )?;
                }
                Ok(())
            },
        )
    }

    /// Creates a `TransactionBundleHeader` from a `TransactionBundle`.
    pub fn to_header(&self, direction: TransactionDirection) -> TransactionBundleHeader {
        TransactionBundleHeader {
            bundle_id: self.bundle_id.clone(),
            sender_id: self.sender_id.clone(),
            recipient_id: self.recipient_id.clone(),
            voucher_ids: self.vouchers.iter().map(|v| v.voucher_id.clone()).collect(),
            timestamp: self.timestamp.clone(),
            notes: self.notes.clone(),
            sender_signature: self.sender_signature.clone(),
            direction,
            sender_profile_name: self.sender_profile_name.clone(),
            max_valid_until: self
                .vouchers
                .iter()
                .map(|v| v.valid_until.as_str())
                .max()
                .map(str::to_string),
        }
    }

    /// Returns the carried `AnchorManifest` matching `anchor_id`, verified via `verify_anchor_id`.
    pub fn anchor_manifest_for(
        &self,
        anchor_id: &[u8; 32],
    ) -> Option<&humoco_proto::AnchorManifest> {
        let key = hex::encode(anchor_id);
        self.anchor_manifests
            .get(&key)
            .filter(|m| m.verify_anchor_id(anchor_id).is_ok())
    }

    /// Returns the decoded `root_mig_sig` for `init_t_id`, if present and valid 64-byte hex.
    pub fn root_mig_sig_for(&self, init_t_id: &str) -> Option<[u8; 64]> {
        self.root_mig_sigs
            .get(init_t_id)
            .and_then(|s| humoco_proto::types::decode_hex_fixed::<64>(s).ok())
    }
}

/// Represents the persistent storage for all vouchers of a user.
/// This structure is kept separate from `UserProfile` to keep metadata
/// lightweight and efficiently manage the voucher collection.
#[derive(Serialize, Deserialize, Debug, Clone, Default)]
pub struct VoucherStore {
    /// The inventory of vouchers, indexed by their local instance ID (`local_voucher_instance_id`).
    pub vouchers: HashMap<String, VoucherInstance>,
}

/// Maximum number of bundle metadata headers retained in persistent history before FIFO pruning.
pub const MAX_BUNDLE_HISTORY: usize = 1000;

/// Represents the persistent storage for the metadata of transaction bundles.
/// This structure is kept separate from `UserProfile` in its own encrypted file.
#[derive(Serialize, Deserialize, Debug, Clone, Default)]
pub struct BundleMetadataStore {
    /// A history of all sent and received transaction bundles,
    /// indexed by `bundle_id`.
    pub history: HashMap<String, TransactionBundleHeader>,
}

impl BundleMetadataStore {
    /// Inserts a bundle header into history, enforcing `MAX_BUNDLE_HISTORY` via oldest-first pruning.
    pub fn insert(&mut self, header: TransactionBundleHeader) {
        let updating_existing = self.history.contains_key(&header.bundle_id);
        let target_max = if updating_existing {
            MAX_BUNDLE_HISTORY
        } else {
            MAX_BUNDLE_HISTORY.saturating_sub(1)
        };
        while self.history.len() > target_max {
            let oldest_key = self
                .history
                .iter()
                .filter(|(k, _)| !updating_existing || *k != &header.bundle_id)
                .min_by(|(k1, h1), (k2, h2)| {
                    let t1 = chrono::DateTime::parse_from_rfc3339(&h1.timestamp)
                        .ok()
                        .map(|dt| dt.with_timezone(&chrono::Utc));
                    let t2 = chrono::DateTime::parse_from_rfc3339(&h2.timestamp)
                        .ok()
                        .map(|dt| dt.with_timezone(&chrono::Utc));
                    t1.cmp(&t2)
                        .then_with(|| h1.timestamp.cmp(&h2.timestamp))
                        .then_with(|| k1.cmp(k2))
                })
                .map(|(k, _)| k.clone());
            match oldest_key {
                Some(key) => {
                    self.history.remove(&key);
                }
                None => break,
            }
        }
        self.history.insert(header.bundle_id.clone(), header);
    }
}

/// A standardized public profile that can be reused in signatures and
/// in the creator field.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Default)]
#[serde(deny_unknown_fields)]
pub struct PublicProfile {
    /// Protocol version string (e.g. "v1")
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub protocol_version: Option<String>,

    /// The user ID (did:key) of the profile holder.
    /// Optional, as it is often redundant with the parent ID (e.g. signer_id).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_name: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub last_name: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub organization: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub community: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub address: Option<Address>,

    /// Gender of creator ISO 5218 (1 = male, 2 = female, 0 = not known, 9 = Not applicable).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gender: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub email: Option<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub phone: Option<String>,

    /// Up to 3 canonical geo circles (`lat:lon:radius_km`) indicating coarse routing regions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub geo: Vec<String>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub url: Option<String>,

    /// A textual description of the services or goods offered.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub service_offer: Option<String>,

    /// A textual description of the needed services or goods.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub needs: Option<String>,

    /// URL to a profile picture (optional).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub picture_url: Option<String>,
}

impl PublicProfile {
    /// Validates `geo` entries (at most 3 unique canonical `lat:lon:radius_km` circles).
    pub fn validate_geo(&self) -> Result<(), crate::error::ValidationError> {
        crate::services::geo::validate_geo_list(&self.geo)
    }

    /// Validates `gender` against ISO/IEC 5218 (`"0"` = not known, `"1"` = male, `"2"` = female, `"9"` = not applicable).
    /// `None` is valid; empty strings, surrounding whitespace, or arbitrary text are rejected.
    pub fn validate_gender(&self) -> Result<(), crate::error::ValidationError> {
        if let Some(ref g) = self.gender {
            if !matches!(g.as_str(), "0" | "1" | "2" | "9") {
                return Err(crate::error::ValidationError::InvalidGender(g.clone()));
            }
        }
        Ok(())
    }

    /// Normalizes a caller-supplied `PublicProfile` for embedding inside a detached
    /// `VoucherSignature`: clears redundant `id`, trims empty strings and empty
    /// addresses, and returns `None` when no meaningful field remains.
    pub fn normalize_for_signature(self) -> Option<Self> {
        let trim_opt = |opt: Option<String>| -> Option<String> {
            opt.and_then(|s| {
                let trimmed = s.trim();
                if trimmed.is_empty() {
                    None
                } else {
                    Some(trimmed.to_string())
                }
            })
        };

        let first_name = trim_opt(self.first_name);
        let last_name = trim_opt(self.last_name);
        let organization = trim_opt(self.organization);
        let community = trim_opt(self.community);
        let address = self.address.and_then(Address::normalized_non_empty);
        let gender = trim_opt(self.gender);
        let email = trim_opt(self.email);
        let phone = trim_opt(self.phone);
        let geo: Vec<String> = self
            .geo
            .into_iter()
            .map(|entry| entry.trim().to_string())
            .filter(|entry| !entry.is_empty())
            .collect();
        let url = trim_opt(self.url);
        let service_offer = trim_opt(self.service_offer);
        let needs = trim_opt(self.needs);
        let picture_url = trim_opt(self.picture_url);

        let has_any_content = first_name.is_some()
            || last_name.is_some()
            || organization.is_some()
            || community.is_some()
            || address.is_some()
            || gender.is_some()
            || email.is_some()
            || phone.is_some()
            || !geo.is_empty()
            || url.is_some()
            || service_offer.is_some()
            || needs.is_some()
            || picture_url.is_some();

        if !has_any_content {
            return None;
        }

        Some(Self {
            protocol_version: Some(
                trim_opt(self.protocol_version).unwrap_or_else(|| "v1".to_string()),
            ),
            id: None,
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
        })
    }
}

/// Locally Green-checkout-verified L2 finalized hop binding (Pool-2).
/// Binds both `child_lock` (`tx.t_id`) and the exact deterministic `entry_hash` (Law 1 & Law 2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FinalizedHopEntry {
    pub child_lock: String,
    pub entry_hash: String,
}

/// The main structure representing the entire state of a user wallet.
/// It contains identity, voucher inventory, and transaction history.
/// This structure is serialized and stored encrypted on disk.
#[derive(Serialize, Deserialize, Debug, Clone, Default)]
pub struct UserProfile {
    /// The public user ID. Derived from `identity` and duplicated here for easy access.
    pub user_id: String,
    // Fields for profile details
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub last_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub organization: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub community: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub address: Option<Address>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gender: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub email: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub phone: Option<String>,
    /// Comfort-layer ~1 km coordinates (marketplace / local maps only, never placed on L1 vouchers).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coordinates: Option<String>,
    /// Up to 3 canonical geo circles (`lat:lon:radius_km`) for L1 vouchers and payment requests.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub geo: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub url: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub service_offer: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub needs: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub picture_url: Option<String>,
    /// Private durable Sync Lock completion intents, never included in public profiles.
    #[serde(default, skip_serializing_if = "HashMap::is_empty")]
    pub l2_send_intents: HashMap<String, crate::models::l2_intent::L2SendIntent>,
    /// Recipient-owned durable challenges and completed purchase associations.
    #[serde(default, skip_serializing_if = "HashMap::is_empty")]
    pub l2_checkout_purchases: HashMap<String, crate::app_service::checkout::CheckoutPurchase>,
    /// Client-custodied L2 sidecars; never serialized into L1 vouchers.
    pub l2_causal_outputs:
        std::collections::BTreeMap<String, humoco_proto::causal::CausalOutputProof>,
    /// Sync Lock committee manifests keyed by lowercase 64-hex `anchor_id`.
    pub l2_anchor_manifests: std::collections::BTreeMap<String, humoco_proto::AnchorManifest>,
    /// Optional hex-encoded `anchor_nonce`s keyed by lowercase 64-hex `anchor_id` for offline root sigs.
    pub l2_anchor_nonces: std::collections::BTreeMap<String, String>,
    /// Server-signed offline `GenesisTicket`s keyed by lowercase 64-hex `anchor_id`.
    pub l2_genesis_tickets: std::collections::BTreeMap<String, Vec<humoco_proto::GenesisTicket>>,
    /// Creator offline root migration signatures (`128-hex`) keyed by `init.t_id`.
    pub l2_root_mig_sigs: std::collections::BTreeMap<String, String>,
    /// Verified Sync Lock `LockReceipt`s collected per voucher keyed by `init.t_id`.
    pub l2_lock_receipts: std::collections::BTreeMap<String, Vec<humoco_proto::LockReceipt>>,
    /// Locally Green-checkout-verified L2 finalized hops keyed by `init.t_id` -> (`slot_hex` -> `FinalizedHopEntry`).
    /// Strict Pool-2 finality store: populated ONLY after `evaluate_voucher_chain_checkout` returns `Confirmed`
    /// under the local wallet's trust policy (NEVER from transported bundle sidecars or `l2_lock_receipts`).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub l2_finalized_hops:
        std::collections::BTreeMap<String, std::collections::BTreeMap<String, FinalizedHopEntry>>,
    /// HMNN v2+ cell anchor parameters keyed by lowercase 64-hex `anchor_id`.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub l2_hmnn_anchor_params:
        std::collections::BTreeMap<String, humoco_proto::hmnn::HmnnAnchorParams>,
    /// Verified HMNN v2+ `CommitQc` certificates keyed by transaction `t_id`.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub l2_hmnn_commit_qcs: std::collections::BTreeMap<String, humoco_proto::hmnn::CommitQc>,
    /// Cached HMNN `RosterCheckpoint` chains keyed by lowercase 64-hex `network_id`.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub l2_hmnn_rosters:
        std::collections::BTreeMap<String, Vec<humoco_proto::hmnn::RosterCheckpoint>>,
}

// Implement `Default` for UserProfile to create an empty instance that is then populated.
// The `identity` is added separately after creation.

impl UserProfile {
    pub(crate) fn prune_expired_checkout_purchases(&mut self, now_ms: u64) -> bool {
        let previous_len = self.l2_checkout_purchases.len();
        self.l2_checkout_purchases.retain(|_, purchase| {
            if purchase.completed {
                purchase.max_l2_deadline_ms() > now_ms
            } else {
                purchase.expires_at_ms > now_ms && purchase.min_l2_deadline_ms() > now_ms
            }
        });
        previous_len != self.l2_checkout_purchases.len()
    }

    pub(crate) fn active_checkout_purchase_count(&self, now_ms: u64) -> usize {
        self.l2_checkout_purchases
            .values()
            .filter(|purchase| {
                !purchase.completed
                    && purchase.expires_at_ms > now_ms
                    && purchase.min_l2_deadline_ms() > now_ms
            })
            .count()
    }

    pub(crate) fn mark_checkout_purchase_completed(&mut self, purchase_id: &str) -> bool {
        let Some(purchase) = self.l2_checkout_purchases.get_mut(purchase_id) else {
            return false;
        };
        purchase.completed = true;
        true
    }

    /// Converts this `UserProfile` into a `PublicProfile`, including the `id`.
    pub fn to_public_profile(&self) -> PublicProfile {
        self.to_public_profile_with_id(true)
    }

    /// Converts this `UserProfile` into a `PublicProfile`, optionally including the `id`.
    pub fn to_public_profile_with_id(&self, include_id: bool) -> PublicProfile {
        PublicProfile {
            protocol_version: Some("v1".to_string()),
            id: if include_id {
                Some(self.user_id.clone())
            } else {
                None
            },
            first_name: self.first_name.clone(),
            last_name: self.last_name.clone(),
            organization: self.organization.clone(),
            community: self.community.clone(),
            address: self.address.clone(),
            gender: self.gender.clone(),
            email: self.email.clone(),
            phone: self.phone.clone(),
            geo: self.geo.clone(),
            url: self.url.clone(),
            service_offer: self.service_offer.clone(),
            needs: self.needs.clone(),
            picture_url: self.picture_url.clone(),
        }
    }
}

impl From<&UserProfile> for PublicProfile {
    fn from(profile: &UserProfile) -> Self {
        profile.to_public_profile()
    }
}

#[cfg(test)]
mod tests {
    use super::UserProfile;
    use crate::app_service::checkout::{CheckoutChallengeContext, CheckoutPurchase};
    use humoco_proto::AnchorManifest;

    fn dummy_ctx(l2_deadline_ms: u64) -> CheckoutChallengeContext {
        CheckoutChallengeContext {
            anchor_id: [1u8; 32],
            target_slot: [2u8; 32],
            target_child_lock: [3u8; 32],
            target_entry_hash: [5u8; 32],
            recipient_nonce: [4u8; 32],
            init_deletable_at_ms: l2_deadline_ms,
            manifest: AnchorManifest {
                server: humoco_proto::ServerEntry {
                    write_url: "https://sync.example/sync.php".into(),
                    read_url: "https://sync.example/data".into(),
                    admin_pub: [0u8; 32],
                    lock_pub: [0u8; 32],
                    locator_issued_at: 0,
                    locator_sig: [0u8; 64],
                },
                creator_root_pub: [0u8; 32],
                issued_at_ms: 0,
                retain_until_quarter: 0,
            },
            l2_deadline_ms,
        }
    }

    #[test]
    fn prune_expired_checkout_purchases_removes_completed_after_root_validity() {
        let mut profile = UserProfile::default();
        profile.l2_checkout_purchases.insert(
            "completed-expired".into(),
            CheckoutPurchase {
                bundle_hash: [1u8; 32],
                contexts: vec![Some(dummy_ctx(1_000))],
                expires_at_ms: 500,
                completed: true,
                imported_local_instance_ids: vec!["loc-1".into()],
            },
        );
        profile.l2_checkout_purchases.insert(
            "completed-valid".into(),
            CheckoutPurchase {
                bundle_hash: [2u8; 32],
                contexts: vec![Some(dummy_ctx(5_000))],
                expires_at_ms: 500,
                completed: true,
                imported_local_instance_ids: vec!["loc-2".into()],
            },
        );
        profile.l2_checkout_purchases.insert(
            "pending-expired".into(),
            CheckoutPurchase {
                bundle_hash: [3u8; 32],
                contexts: vec![Some(dummy_ctx(5_000))],
                expires_at_ms: 900,
                completed: false,
                imported_local_instance_ids: Vec::new(),
            },
        );

        assert!(profile.prune_expired_checkout_purchases(1_000));
        assert!(
            !profile
                .l2_checkout_purchases
                .contains_key("completed-expired")
        );
        assert!(
            profile
                .l2_checkout_purchases
                .contains_key("completed-valid")
        );
        assert!(
            !profile
                .l2_checkout_purchases
                .contains_key("pending-expired")
        );
    }

    #[test]
    fn normalize_for_signature_clears_id_trims_fields_and_collapses_empty_payloads() {
        use super::PublicProfile;
        use crate::models::voucher::Address;

        let empty_profile = PublicProfile {
            protocol_version: Some("v1".into()),
            id: Some("did:key:z6MkRedundant".into()),
            first_name: Some("   ".into()),
            address: Some(Address {
                street: " ".into(),
                house_number: "".into(),
                zip_code: "\t".into(),
                city: "".into(),
                country: "".into(),
                full_address: "  ".into(),
            }),
            geo: vec![" ".into()],
            ..Default::default()
        };
        assert_eq!(
            empty_profile.normalize_for_signature(),
            None,
            "whitespace-only profile + redundant id must collapse to None"
        );

        let selective = PublicProfile {
            protocol_version: None,
            id: Some("did:key:z6MkMustBeStripped".into()),
            first_name: Some("  Ada ".into()),
            last_name: Some("".into()),
            address: Some(Address {
                street: "".into(),
                house_number: "".into(),
                zip_code: " 79098 ".into(),
                city: " Freiburg ".into(),
                country: "".into(),
                full_address: ", , ".into(),
            }),
            gender: Some(" 2 ".into()),
            ..Default::default()
        };
        let normalized = selective
            .normalize_for_signature()
            .expect("non-empty profile must remain Some");
        assert_eq!(normalized.protocol_version.as_deref(), Some("v1"));
        assert_eq!(normalized.id, None);
        assert_eq!(normalized.first_name.as_deref(), Some("Ada"));
        assert_eq!(normalized.last_name, None);
        assert_eq!(normalized.gender.as_deref(), Some("2"));
        let addr = normalized.address.expect("non-empty address must be kept");
        assert_eq!(addr.zip_code, "79098");
        assert_eq!(addr.city, "Freiburg");
        assert_eq!(addr.full_address, "79098 Freiburg");
    }

    #[test]
    fn normalize_for_signature_preserves_every_single_profile_field() {
        use super::PublicProfile;
        type FieldCheck = (
            &'static str,
            fn(&mut PublicProfile),
            fn(&PublicProfile) -> bool,
        );

        let checks: &[FieldCheck] = &[
            (
                "first_name",
                |p| p.first_name = Some("Ada".into()),
                |p| p.first_name.as_deref() == Some("Ada"),
            ),
            (
                "last_name",
                |p| p.last_name = Some("Lovelace".into()),
                |p| p.last_name.as_deref() == Some("Lovelace"),
            ),
            (
                "organization",
                |p| p.organization = Some("Co-op".into()),
                |p| p.organization.as_deref() == Some("Co-op"),
            ),
            (
                "community",
                |p| p.community = Some("Regio".into()),
                |p| p.community.as_deref() == Some("Regio"),
            ),
            (
                "address",
                |p| {
                    p.address = Some(crate::models::voucher::Address {
                        city: "Freiburg".into(),
                        ..Default::default()
                    });
                },
                |p| p.address.as_ref().map(|a| a.city.as_str()) == Some("Freiburg"),
            ),
            (
                "gender",
                |p| p.gender = Some("2".into()),
                |p| p.gender.as_deref() == Some("2"),
            ),
            (
                "email",
                |p| p.email = Some("a@b.org".into()),
                |p| p.email.as_deref() == Some("a@b.org"),
            ),
            (
                "phone",
                |p| p.phone = Some("+49123".into()),
                |p| p.phone.as_deref() == Some("+49123"),
            ),
            (
                "geo",
                |p| p.geo = vec!["47.9990:7.8421:10".into()],
                |p| p.geo == vec!["47.9990:7.8421:10".to_string()],
            ),
            (
                "url",
                |p| p.url = Some("https://example.org".into()),
                |p| p.url.as_deref() == Some("https://example.org"),
            ),
            (
                "service_offer",
                |p| p.service_offer = Some("Bread".into()),
                |p| p.service_offer.as_deref() == Some("Bread"),
            ),
            (
                "needs",
                |p| p.needs = Some("Wood".into()),
                |p| p.needs.as_deref() == Some("Wood"),
            ),
            (
                "picture_url",
                |p| p.picture_url = Some("https://x/p.png".into()),
                |p| p.picture_url.as_deref() == Some("https://x/p.png"),
            ),
        ];
        for (label, set_field, verify_field) in checks {
            let mut p = PublicProfile::default();
            set_field(&mut p);
            let normalized = p
                .normalize_for_signature()
                .unwrap_or_else(|| panic!("single-field PublicProfile ({label}) must remain Some"));
            assert!(
                verify_field(&normalized),
                "normalized PublicProfile dropped or altered field ({label}): {normalized:?}"
            );
        }
    }

    #[test]
    fn normalized_address_preserves_every_single_component_and_formats_full_address() {
        use crate::models::voucher::Address;
        type AddressCase = (&'static str, fn(&mut Address), &'static str);

        let cases: &[AddressCase] = &[
            ("street", |a| a.street = "Main St".into(), "Main St"),
            ("house_number", |a| a.house_number = "7a".into(), "7a"),
            ("zip_code", |a| a.zip_code = "79098".into(), "79098"),
            ("city", |a| a.city = "Freiburg".into(), "Freiburg"),
            ("country", |a| a.country = "DE".into(), "DE"),
            (
                "full_address",
                |a| a.full_address = "PO Box 42".into(),
                "PO Box 42",
            ),
        ];
        for (label, set_field, expected) in cases {
            let mut a = Address::default();
            set_field(&mut a);
            let normalized = a
                .normalized_non_empty()
                .unwrap_or_else(|| panic!("single-component Address ({label}) must remain Some"));
            assert_eq!(normalized.full_address, *expected, "mismatch for {label}");
        }
    }

    #[test]
    fn validate_gender_accepts_iso_5218_and_none() {
        use super::PublicProfile;
        for valid in [None, Some("0"), Some("1"), Some("2"), Some("9")] {
            let profile = PublicProfile {
                gender: valid.map(str::to_string),
                ..Default::default()
            };
            assert!(
                profile.validate_gender().is_ok(),
                "expected ISO 5218 gender {valid:?} to be valid"
            );
        }
    }

    #[test]
    fn validate_gender_rejects_non_iso_values() {
        use super::PublicProfile;
        for invalid in ["", " ", " 1 ", "weiblich", "male", "female", "3", "99", "x"] {
            let profile = PublicProfile {
                gender: Some(invalid.to_string()),
                ..Default::default()
            };
            let err = profile
                .validate_gender()
                .expect_err(&format!("expected non-ISO gender {invalid:?} to fail"));
            assert_eq!(
                err,
                crate::error::ValidationError::InvalidGender(invalid.to_string())
            );
        }
    }
}
