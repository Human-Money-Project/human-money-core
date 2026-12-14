//! Private durable outbound Sync Lock completion state; never part of the L1 deed.

use humoco_proto::{
    AnchorManifest, GenesisTicket, LockEntry, LockPubKey, LockReceipt, bucket_purge_after_secs,
};
use serde::{Deserialize, Serialize};

/// Terminal resolution outcome for an outbound Sync Lock send intent.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum IntentTerminalResolution {
    /// Target slot confirmation received from the pinned Sync Lock server without conflict.
    Confirmed { resolved_at_ms: u64 },
    /// Server reported a conflicting `ConflictSeen` spend on the same slot.
    Conflicted {
        resolved_at_ms: u64,
        observed_child: String,
    },
    /// Voucher lifetime expired before server completion.
    Expired { resolved_at_ms: u64 },
    /// User explicitly abandoned an unreachable intent so split change can proceed offline.
    AbandonedByUser { resolved_at_ms: u64 },
}

/// Backend-owned pending Sync Lock completion state (`CORE-020`),
/// retried deterministically against the voucher's pinned Sync Lock server until resolved.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct L2SendIntent {
    /// Local voucher instance identifier blocked from replacement while pending.
    pub local_instance_id: String,
    /// Voucher-pinned Rev-1 anchor ID (`layer2_anchor`).
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub anchor_id: [u8; 32],
    /// Canonical 701-byte `LockEntry` batch covering hops `0..=k` (reused verbatim on retry).
    pub entries: Vec<LockEntry>,
    /// Current `AnchorManifest` for locating and verifying the pinned Sync Lock server.
    pub manifest: AnchorManifest,
    /// Optional server-signed `GenesisTicket`s for initial bucket creation.
    pub genesis_tickets: Vec<GenesisTicket>,
    /// Serialized L1 transaction bytes for local forensic reconciliation.
    pub transaction_bytes: Vec<u8>,
    /// Creation timestamp of this intent (UTC ms), never regenerated on retry.
    pub created_at_ms: u64,
    /// Monetary root validity end (UTC ms).
    pub root_valid_until_ms: u64,
    /// Distinct `FirstWrite` receipts collected so far from the pinned Sync Lock server.
    pub collected_receipts: Vec<LockReceipt>,
    /// Conflicting `FirstWrite` receipts whose `(child_lock, entry_hash)` differed from
    /// this intent's target entry (`#8` — retained so later dispatch waves detect equivocation).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mismatched_first_write_receipts: Vec<LockReceipt>,
    /// Local instance ID of any split-change voucher created during this transfer.
    pub created_change_local_id: Option<String>,
    /// Server lock keys that self-equivocated during earlier attempts of this intent (#10).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub excluded_equivocating_pubs: Vec<LockPubKey>,
    /// Verified active-revision `ConflictSeen` receipts preserved across waves so a single
    /// server reporting a competing lock without a full `LockEntry` blocks false Pool-2
    /// (`l2_finalized_hops`) promotion (`#1`) without triggering false self-quarantine.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conflict_seen_receipts: Vec<LockReceipt>,
    /// Terminal completion state once finalized.
    pub terminal_resolution: Option<IntentTerminalResolution>,
}

/// Optional checkout trust policy passed when completing L2 send intents (`#9`).
/// Only intents backed by an explicit trust policy may promote Pool-2 (`l2_finalized_hops`)
/// after running the full chain checkout evaluation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IntentCheckoutTrustPolicy {
    pub base_trusted_keys: Vec<LockPubKey>,
    pub independently_pinned_creator_keys: Vec<LockPubKey>,
    pub trusted_guarantor_ids: Vec<String>,
}

impl L2SendIntent {
    /// Retention deadline in UTC Unix milliseconds (`retain_until_quarter + 30d`), matching
    /// Sync Lock server `410 retention_expired` windows.
    pub fn retention_deadline_ms(&self) -> Option<u64> {
        bucket_purge_after_secs(self.manifest.retain_until_quarter)
            .ok()
            .map(|secs| secs.saturating_mul(1_000))
    }
}
