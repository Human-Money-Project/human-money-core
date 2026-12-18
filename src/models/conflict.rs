//! # src/models/conflict.rs
//!
//! Defines the data structures for detecting, proving, and resolving double-spending conflicts
//! under Law 1 (indivisible `ForkKey`, single-pot `OfflineGossipCache` in `StorageTier::Cache`,
//! and strictly separated `WitnessProofStore` in `StorageTier::DeviceState`).

use crate::models::voucher::Transaction;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::collections::HashMap;
use std::fmt;

//==============================================================================
// PART 1: INDIVISIBLE FORK IDENTITY & FINGERPRINTS
//==============================================================================

/// Compiler-enforced, indivisible conflict/fork identity (Law 1).
///
/// Every conflict lookup, history correlation, quarantine check, and checkout guard
/// MUST key on `ForkKey` rather than bare `ds_tag` strings so Test/Live realms and
/// distinct `(sender_ephemeral_pub, commitment_c)` inputs can never cross-talk.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ForkKey {
    pub ds_tag: String,
    pub sender_ephemeral_pub: String,
    pub commitment_c: String,
    pub is_test: bool,
}

impl ForkKey {
    pub fn new(
        ds_tag: impl Into<String>,
        sender_ephemeral_pub: impl Into<String>,
        commitment_c: impl Into<String>,
        is_test: bool,
    ) -> Self {
        Self {
            ds_tag: ds_tag.into(),
            sender_ephemeral_pub: sender_ephemeral_pub.into(),
            commitment_c: commitment_c.into(),
            is_test,
        }
    }

    pub fn from_fingerprint(fp: &TransactionFingerprint) -> Self {
        Self {
            ds_tag: fp.ds_tag.clone(),
            sender_ephemeral_pub: fp.sender_ephemeral_pub.clone(),
            commitment_c: fp.commitment_c.clone(),
            is_test: fp.non_redeemable_test_voucher,
        }
    }

    /// Returns `true` when this key represents a spend-hop SST V5 fork (not a genesis `"none"` entry).
    pub fn is_valid_spend_key(&self) -> bool {
        !self.ds_tag.is_empty()
            && !self.sender_ephemeral_pub.is_empty()
            && !self.commitment_c.is_empty()
            && self.commitment_c != "none"
            && !self.ds_tag.contains('|')
            && !self.sender_ephemeral_pub.contains('|')
            && !self.commitment_c.contains('|')
    }
}

impl fmt::Display for ForkKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}|{}|{}|{}",
            self.ds_tag,
            self.sender_ephemeral_pub,
            self.commitment_c,
            if self.is_test { "test" } else { "live" }
        )
    }
}

impl Serialize for ForkKey {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for ForkKey {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        let mut parts = s.split('|');
        let ds_tag = parts
            .next()
            .ok_or_else(|| serde::de::Error::custom("missing ds_tag in ForkKey"))?;
        let sender_ephemeral_pub = parts
            .next()
            .ok_or_else(|| serde::de::Error::custom("missing sender_ephemeral_pub in ForkKey"))?;
        let commitment_c = parts
            .next()
            .ok_or_else(|| serde::de::Error::custom("missing commitment_c in ForkKey"))?;
        let realm = parts
            .next()
            .ok_or_else(|| serde::de::Error::custom("missing realm in ForkKey"))?;
        if parts.next().is_some() {
            return Err(serde::de::Error::custom("unexpected extra '|' in ForkKey"));
        }
        let is_test = match realm {
            "live" => false,
            "test" => true,
            _ => {
                return Err(serde::de::Error::custom(
                    "invalid realm in ForkKey (expected 'live' or 'test')",
                ));
            }
        };
        Ok(Self {
            ds_tag: ds_tag.to_string(),
            sender_ephemeral_pub: sender_ephemeral_pub.to_string(),
            commitment_c: commitment_c.to_string(),
            is_test,
        })
    }
}

/// Represents an individual, self-authenticating fingerprint of a transaction.
/// Contains all cryptographic evidence required to verify transaction authorization,
/// verify SST V5 zero-knowledge trap proofs, and autonomously extract a double-spender's permanent `did:key`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, Hash, Default)]
#[serde(deny_unknown_fields)]
pub struct TransactionFingerprint {
    /// The double-spend tag (DS tag).
    pub ds_tag: String,

    /// The unique ID of the transaction (`t_id`). A diverging value here with an
    /// identical `ForkKey` signals a double spend.
    pub t_id: String,

    /// The encrypted timestamp of the transaction in nanoseconds (u128).
    /// `encrypted_nanos = original_nanos ^ truncate_16_bytes(hash(prev_hash || t_id))`
    pub encrypted_timestamp: u128,

    /// The technical signature (`HMC_TX_AUTH_V5`, Layer 2) of the sender.
    pub layer2_signature: String,

    /// The revealed ephemeral public key $E$ of the sender (32 bytes, Base58).
    #[serde(default)]
    pub sender_ephemeral_pub: String,

    /// The date after which the fingerprint can be safely deleted from storage
    /// (corresponds to `deletable_at` of the 'init' transaction).
    pub deletable_at: String,

    /// Pedersen commitment $C = X + h \cdot B$ (32 bytes, Base58). Genesis fingerprints carry `"none"`.
    pub commitment_c: String,

    /// SST V5 trap evaluation point $P_i = x \cdot (G + \tau_i \cdot H_\mu)$ (32 bytes, Base58). Genesis fingerprints carry `"none"`.
    pub trap_p: String,

    /// SST V5 Sigma-proof challenge scalar $c$ (32 bytes, Base58). Genesis fingerprints carry `"none"`.
    pub sigma_c: String,

    /// SST V5 Sigma-proof response scalar $z_x$ (32 bytes, Base58). Genesis fingerprints carry `"none"`.
    pub sigma_z_x: String,

    /// SST V5 Sigma-proof response scalar $z_h$ (32 bytes, Base58). Genesis fingerprints carry `"none"`.
    pub sigma_z_h: String,

    /// Per-hop blinded voucher binding authenticated by `HMC_TX_AUTH_V5` (`"none"` for genesis).
    #[serde(default)]
    pub voucher_hop_binding: String,

    /// Canonical commitment of the transaction's `privacy_guard` (`HMC_TX_AUTH_V5` binding).
    #[serde(default)]
    pub privacy_guard_hash: String,

    /// Cryptographic separation flag (`HMC_TX_AUTH_V5_TEST` vs `HMC_TX_AUTH_V5`) binding test vouchers.
    #[serde(default)]
    pub non_redeemable_test_voucher: bool,
}

/// Sealed storage container for locally witnessed voucher transaction history ONLY.
/// Foreign gossip traces live strictly in `OfflineGossipCache` (`StorageTier::Cache`) and
/// NEVER enter `Sealed` storage or cloud backups.
#[derive(Serialize, Deserialize, Debug, Default, Clone)]
pub struct KnownFingerprints {
    /// **History (persistent, Sealed):** Complete history of all fingerprints of
    /// transactions that ever took place on vouchers held by the user.
    #[serde(default)]
    pub local_history: HashMap<String, Vec<TransactionFingerprint>>,
}

/// Persistent storage for all fingerprints of transactions where the wallet owner was the **sender**.
#[derive(Serialize, Deserialize, Debug, Default, Clone)]
pub struct OwnFingerprints {
    /// **History (persistent, Sealed):** Complete and immutable history
    /// of all fingerprints of transactions where the user was the sender.
    #[serde(default)]
    pub history: HashMap<String, Vec<TransactionFingerprint>>,
}

//==============================================================================
// PART 2: SINGLE-POT OFFLINE GOSSIP CACHE (StorageTier::Cache, NEVER Sealed)
//==============================================================================

/// Maximum fresh local offline tips kept in `OfflineGossipCache`.
pub const MAX_LOCAL_OFFLINE_TIPS: usize = 20;
/// Maximum foreign Live traces kept in `OfflineGossipCache` (1 entry per `ForkKey`, random eviction).
pub const MAX_FOREIGN_GOSSIP_CACHE: usize = 2_000;
/// Maximum foreign Live traces attributable to a single relay/sender DID (`B5`).
pub const MAX_FOREIGN_TRACES_PER_SENDER: usize = 64;
/// Maximum foreign gossip traces accepted per valid incoming payment bundle.
pub const MAX_INCOMING_GOSSIP_PER_BUNDLE: usize = 8;
/// Maximum total gossip traces attached to an outgoing payment bundle.
pub const MAX_OUTBOUND_GOSSIP_TOTAL: usize = 8;
/// Maximum fresh local offline tips included per outgoing bundle (novelty mix 3+3+2).
pub const MAX_OUTBOUND_LOCAL_TIPS: usize = 3;
/// Maximum random traces drawn from the newest `RECENT_FOREIGN_WINDOW` foreign traces.
pub const MAX_OUTBOUND_RECENT_FOREIGN: usize = 3;
/// Window of newest foreign traces used by the novelty mix.
pub const RECENT_FOREIGN_WINDOW: usize = 50;
/// Maximum already-proven Live conflict pairs accepted/attached per bundle.
pub const MAX_PROVEN_PAIRS_PER_BUNDLE: usize = 1;
/// Maximum cached proven Live conflict pairs kept for outbound 1-pair piggyback.
pub const MAX_PROVEN_PAIR_CACHE: usize = 32;

/// Single-pot offline gossip cache stored strictly in `StorageTier::Cache` (never Sealed/Backup).
///
/// **"Online mutes gossip":** Only Live (non-test), non-genesis steps without Online-Green enter:
/// - All non-genesis steps of pure offline vouchers (`N = 0`, on send & receive)
/// - Yellow/offline-accepted steps of anchored vouchers (`N >= 1`, on receive — removed on Online-Green)
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, Default)]
pub struct OfflineGossipCache {
    /// Fresh local offline tips (max `MAX_LOCAL_OFFLINE_TIPS`, newest at back).
    #[serde(default)]
    pub local_tips: Vec<TransactionFingerprint>,
    /// Verified foreign Live traces (max `MAX_FOREIGN_GOSSIP_CACHE`, newest at back,
    /// strictly 1 entry per `ForkKey`, random eviction when full).
    #[serde(default)]
    pub foreign_traces: Vec<TransactionFingerprint>,
    /// Small bounded ring of SST-V5-proven Live conflict pairs ready for attaching max 1 pair/payment.
    #[serde(default)]
    pub proven_live_pairs: Vec<[TransactionFingerprint; 2]>,
    /// Per-sender FIFO index enforcing `MAX_FOREIGN_TRACES_PER_SENDER` (local `Cache` tier only).
    #[serde(default, skip_serializing_if = "HashMap::is_empty")]
    pub foreign_trace_senders: HashMap<String, Vec<ForkKey>>,
}

impl OfflineGossipCache {
    pub fn is_empty(&self) -> bool {
        self.local_tips.is_empty()
            && self.foreign_traces.is_empty()
            && self.proven_live_pairs.is_empty()
    }

    /// Removes any local offline tip matching `fork_key` (called when a hop attains Online-Green).
    pub fn remove_local_tip(&mut self, fork_key: &ForkKey) -> bool {
        let before = self.local_tips.len();
        self.local_tips
            .retain(|fp| &ForkKey::from_fingerprint(fp) != fork_key);
        self.local_tips.len() != before
    }

    /// Pushes a verified Live non-genesis local offline tip (deduped by `ForkKey`, capped at `MAX_LOCAL_OFFLINE_TIPS`).
    pub fn push_local_tip(&mut self, fp: TransactionFingerprint) {
        if fp.non_redeemable_test_voucher {
            return;
        }
        let key = ForkKey::from_fingerprint(&fp);
        if !key.is_valid_spend_key() {
            return;
        }
        self.local_tips
            .retain(|existing| ForkKey::from_fingerprint(existing) != key);
        if self.local_tips.len() >= MAX_LOCAL_OFFLINE_TIPS {
            self.local_tips.remove(0);
        }
        self.local_tips.push(fp);
    }

    /// Records an SST-V5-proven Live conflict pair for outbound 1-pair piggybacking.
    pub fn push_proven_live_pair(&mut self, pair: [TransactionFingerprint; 2]) {
        if pair[0].non_redeemable_test_voucher || pair[1].non_redeemable_test_voucher {
            return;
        }
        let k0 = ForkKey::from_fingerprint(&pair[0]);
        if !k0.is_valid_spend_key() || k0 != ForkKey::from_fingerprint(&pair[1]) {
            return;
        }
        if !crate::services::trap_manager::fingerprints_conflict(&pair[0], &pair[1]) {
            return;
        }
        let already = self.proven_live_pairs.iter().any(|p| {
            ForkKey::from_fingerprint(&p[0]) == k0
                && ((crate::services::conflict_manager::same_spend_evidence(&p[0], &pair[0])
                    && crate::services::conflict_manager::same_spend_evidence(&p[1], &pair[1]))
                    || (crate::services::conflict_manager::same_spend_evidence(&p[0], &pair[1])
                        && crate::services::conflict_manager::same_spend_evidence(&p[1], &pair[0])))
        });
        if already {
            return;
        }
        if self.proven_live_pairs.len() >= MAX_PROVEN_PAIR_CACHE {
            self.proven_live_pairs.remove(0);
        }
        self.proven_live_pairs.push(pair);
    }
}

//==============================================================================
// PART 3: STRUCTURES FOR PROVING AND RESOLVING CONFLICTS
//==============================================================================

/// Additive opaque envelope reserved for future relay-level fraud evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelayEvidenceEnvelope {
    pub version: u8,
    pub payload_b64: String,
}

/// Current canonical schema version for `ProofOfDoubleSpend` payloads.
pub const CURRENT_PROOF_SCHEMA_VERSION: u32 = 1;

/// Portable signed conflict evidence with autonomously verifiable SST V5 attribution.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofOfDoubleSpend {
    /// Wire schema version (`1`).
    pub schema_version: u32,
    /// The unique, deterministic ID of this conflict:
    /// `proof_id = hash(offender_id + ds_tag)`.
    pub proof_id: String,

    /// Permanent `did:key` offender extracted autonomously via SST V5 Lagrange interpolation.
    pub offender_id: String,

    /// The `prev_hash` from which the fraudulent transactions fork.
    pub fork_point_prev_hash: String,

    /// Canonical 32-byte Base58 double-spend tag `(prev_hash, sender_ephemeral_pub)` of this fork.
    pub ds_tag: String,

    /// The complete, conflicting transactions that prove the fraud.
    pub conflicting_transactions: Vec<Transaction>,

    /// Original authenticated evidence, including guard hashes, commitments, and SST V5 proofs.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fingerprints: Vec<TransactionFingerprint>,

    /// Optional forward-compatible relay-evidence slot (omitted when `None`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relay_evidence: Option<RelayEvidenceEnvelope>,

    /// The date after which this proof can be deleted.
    pub deletable_at: String,

    pub reporter_id: String,
    pub report_timestamp: String,

    /// The signature of the creator (reporter) over the `proof_id`.
    pub reporter_signature: String,

    /// The name of the affected voucher (optional, for better UI display).
    #[serde(default)]
    pub affected_voucher_name: Option<String>,

    /// The standard UUID of the affected voucher (optional).
    #[serde(default)]
    pub voucher_standard_uuid: Option<String>,

    /// Advisory resolution endorsements. Can be `None` if unresolved.
    pub resolutions: Option<Vec<ResolutionEndorsement>>,
    /// Indicates whether this is a conflict involving test vouchers.
    pub non_redeemable_test_voucher: bool,
}

/// The role of the local wallet with respect to a conflict.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, Default)]
pub enum ConflictRole {
    /// One of the colliding paths affects a voucher that was held locally.
    Victim,
    /// The collision was detected passively (e.g. via offline gossip).
    #[default]
    Witness,
}

/// The trustworthiness status of a partner.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum TrustStatus {
    /// No negative entries present.
    Clean,
    /// Unresolved proof of fraud exists. Display warning.
    KnownOffender(String),
    /// Conflict was explicitly unlocked locally via `local_override`.
    Resolved {
        proof_id: String,
        note: Option<String>,
    },
}

/// Provenance of a sealed conflict proof (`ProofStore`).
/// Foreign gossip witness proofs NEVER enter `ProofStore` — they live in `WitnessProofStore` (`DeviceState`).
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
pub enum ProofOrigin {
    /// Discovered locally against wallet vouchers/history or direct L2 conflict.
    #[default]
    Local,
    /// Explicitly imported by the user (e.g. from external `.hmcproof` file) or promoted via user action.
    Imported,
}

/// Local wrapper for a sealed double-spend proof that stores private user decisions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofStoreEntry {
    /// The cryptographic core proof.
    pub proof: ProofOfDoubleSpend,
    /// Did the user manually click "trust"?
    pub local_override: bool,
    /// Optional user note for manual resolution.
    #[serde(default)]
    pub local_note: Option<String>,
    /// Was the user a victim or witness?
    pub conflict_role: ConflictRole,
    /// Provenance inside `ProofStore`.
    #[serde(default)]
    pub origin: ProofOrigin,
}

/// Signed advisory endorsement by a participant stating that a conflict is resolved from their perspective.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResolutionEndorsement {
    pub endorsement_id: String,
    pub proof_id: String,
    pub endorser_id: String,
    pub resolution_timestamp: String,
    pub notes: Option<String>,
    pub endorser_signature: String,
}

//==============================================================================
// PART 4: SEPARATED CONFLICT PROOF STORES (Sealed vs. DeviceState Witness Pot)
//==============================================================================

/// Sealed storage container for own Victim proofs, user-imported proofs, and manual `local_override` decisions.
#[derive(Serialize, Deserialize, Debug, Default, Clone)]
pub struct ProofStore {
    #[serde(default)]
    pub proofs: HashMap<String, ProofStoreEntry>,
}

/// Maximum foreign witness proofs retained in `WitnessProofStore` (`StorageTier::DeviceState`).
pub const MAX_WITNESS_PROOFS: usize = 512;
/// Maximum distinct `ForkKey` witness proofs retained per single `offender_id` (#9).
pub const MAX_WITNESS_PROOFS_PER_OFFENDER: usize = 5;

impl ProofOfDoubleSpend {
    /// Deserializes a `ProofOfDoubleSpend` from JSON bytes, surfacing future schema versions.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, crate::error::VoucherCoreError> {
        crate::services::utils::deserialize_versioned_json(
            bytes,
            "double_spend_proof",
            CURRENT_PROOF_SCHEMA_VERSION,
            |proof: &ProofOfDoubleSpend| {
                crate::services::utils::check_schema_version(
                    "double_spend_proof",
                    proof.schema_version,
                    CURRENT_PROOF_SCHEMA_VERSION,
                )
            },
        )
    }

    /// Extracts all distinct valid `ForkKey`s evidenced by this proof's fingerprints or
    /// conflicting transactions.
    pub fn extract_fork_keys(&self) -> Vec<ForkKey> {
        let mut keys = Vec::new();
        for fp in &self.fingerprints {
            let fk = ForkKey::from_fingerprint(fp);
            if fk.is_valid_spend_key() && !keys.contains(&fk) {
                keys.push(fk);
            }
        }
        for tx in &self.conflicting_transactions {
            if let Some(ephem) = tx.sender_ephemeral_pub.as_deref()
                && let Some(trap) = &tx.trap_data
            {
                let fk = ForkKey {
                    ds_tag: trap.ds_tag.clone(),
                    sender_ephemeral_pub: ephem.to_string(),
                    commitment_c: trap.commitment_c.clone(),
                    is_test: self.non_redeemable_test_voucher,
                };
                if fk.is_valid_spend_key() && !keys.contains(&fk) {
                    keys.push(fk);
                }
            }
        }
        keys
    }
}

/// Strictly separated store for foreign SST-V5-verified Live witness fraud proofs.
///
/// - Persisted in `StorageTier::DeviceState` (`device/witness_proofs.enc`): survives "Clear Cache",
///   NEVER enters `Sealed` backups or `WalletSeal`, and can NEVER evict own Victim proofs or
///   manual `local_override` decisions in `ProofStore`.
/// - Max `MAX_WITNESS_PROOFS` (512) entries total, max `MAX_WITNESS_PROOFS_PER_OFFENDER` (5)
///   distinct `ForkKey` entries per `offender_id`, with 2-tier FIFO eviction (oldest multi-entry
///   offender duplicate evicted before sole-offender proofs).
#[derive(Serialize, Deserialize, Debug, Default, Clone)]
pub struct WitnessProofStore {
    /// Ordered oldest-to-newest Live witness proofs (deduplicated by `proof_id` / `ForkKey`).
    #[serde(default)]
    pub entries: Vec<ProofOfDoubleSpend>,
}

impl WitnessProofStore {
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Inserts a verified Live foreign `did:key` witness proof (#9).
    ///
    /// Rejects Test proofs, non-DID (`ephemeral:...`) proofs, duplicate `proof_id`/`ForkKey`
    /// entries, and more than `MAX_WITNESS_PROOFS_PER_OFFENDER` entries for one offender.
    pub fn insert_live_witness(&mut self, proof: ProofOfDoubleSpend) -> bool {
        self.insert_live_witness_protecting(proof, &std::collections::HashSet::new())
    }

    /// Inserts a verified Live foreign witness proof while protecting offenders in `protected_dids`
    /// (locally known issuers, guarantors, and direct counterparties) during capacity eviction (`B5`).
    pub fn insert_live_witness_protecting(
        &mut self,
        proof: ProofOfDoubleSpend,
        protected_dids: &std::collections::HashSet<String>,
    ) -> bool {
        if proof.non_redeemable_test_voucher
            || crate::services::crypto::get_pubkey_from_user_id(&proof.offender_id).is_err()
        {
            return false;
        }
        let incoming_fks = proof.extract_fork_keys();
        if self.entries.iter().any(|existing| {
            existing.proof_id == proof.proof_id
                || (!incoming_fks.is_empty()
                    && existing
                        .extract_fork_keys()
                        .iter()
                        .any(|ek| incoming_fks.contains(ek)))
        }) {
            return false;
        }
        let offender_count = self
            .entries
            .iter()
            .filter(|e| e.offender_id == proof.offender_id)
            .count();
        if offender_count >= MAX_WITNESS_PROOFS_PER_OFFENDER {
            return false;
        }
        if self.entries.len() >= MAX_WITNESS_PROOFS {
            let mut counts: HashMap<&str, usize> = HashMap::new();
            for e in &self.entries {
                *counts.entry(e.offender_id.as_str()).or_insert(0) += 1;
            }
            let evict_idx = self
                .entries
                .iter()
                .position(|e| {
                    !protected_dids.contains(e.offender_id.as_str())
                        && counts.get(e.offender_id.as_str()).copied().unwrap_or(0) > 1
                })
                .or_else(|| {
                    self.entries
                        .iter()
                        .position(|e| !protected_dids.contains(e.offender_id.as_str()))
                })
                .or_else(|| {
                    self.entries
                        .iter()
                        .position(|e| counts.get(e.offender_id.as_str()).copied().unwrap_or(0) > 1)
                })
                .unwrap_or(0);
            self.entries.remove(evict_idx);
        }
        self.entries.push(proof);
        true
    }

    pub fn find_by_offender(&self, offender_id: &str) -> Option<&ProofOfDoubleSpend> {
        self.entries.iter().find(|p| p.offender_id == offender_id)
    }

    pub fn find_by_proof_id(&self, proof_id: &str) -> Option<&ProofOfDoubleSpend> {
        self.entries.iter().find(|p| p.proof_id == proof_id)
    }

    pub fn remove_by_proof_id(&mut self, proof_id: &str) -> Option<ProofOfDoubleSpend> {
        let pos = self.entries.iter().position(|p| p.proof_id == proof_id)?;
        Some(self.entries.remove(pos))
    }

    /// Removes all witness entries matching `proof_id` or sharing any `ForkKey` (#9).
    pub fn remove_matching(&mut self, proof_id: &str, fork_keys: &[ForkKey]) -> usize {
        let before = self.entries.len();
        self.entries.retain(|existing| {
            existing.proof_id != proof_id
                && (fork_keys.is_empty()
                    || !existing
                        .extract_fork_keys()
                        .iter()
                        .any(|fk| fork_keys.contains(fk)))
        });
        before - self.entries.len()
    }
}
