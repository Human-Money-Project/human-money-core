//! # `src/services/l2_gateway.rs`
//!
//! Stateless business logic for HuMoCo Layer-2 Sync Locks (`human-money-postbox` Lock Channel).
//!
//! ## Phase 1 Paradigm (`N = 1` Cooperative Single-Server Protection)
//! - Phase 1 (`human-money-postbox`) deliberately uses **one fixed cooperative protection server (`N = 1`)**
//!   per voucher (e.g. a club, regional exchange, or host chosen at issuance). Do NOT introduce BFT
//!   committees or multi-server quorum math here: multi-server fault tolerance for larger amounts or
//!   trade among strangers belongs exclusively in Phase 2 (`human-money-node` HMNN v2).
//! - Protection relies on deterministic exposure (`EquivocationProof` + L1 SST V5) rather than BFT distrust.
//!
//! ## Protocol Architecture (`SPEC.md` §6.3–6.6):
//! - **Voucher-Pinned Server:** Each anchored voucher carries an immutable `anchor_id`
//!   (`voucher.layer2_anchor`) matching `AnchorManifest::rev1_anchor_id()`.
//! - **Pro-Hop AEAD (`XChaCha20-Poly1305`):** Sensitive per-hop metadata (`voucher_hop_binding`,
//!   SST V5 proof `(commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h)`, `privacy_guard_hash`,
//!   `encrypted_timestamp`, `deletable_at_ms`, `layer2_signature`) is encrypted
//!   under `(anchor_id, ds_tag, sender_pubkey)` into a canonical 361-byte blob embedded inside the
//!   701-byte `LockEntry`.
//! - **Deterministic Retry Invariant:** Clients deterministically derive the 24-byte nonce from
//!   `(anchor_id, ds_tag, child_lock, layer2_signature)` so two honest terminals locking the exact
//!   same transaction produce byte-identical 701-byte `LockEntry` records.
//!
//! ## Future Backend Seam (ADR-001)
//! - `HopPlaintextPayload`, Pro-Hop AEAD, `LockEntry` construction, SST V5 forensics, and
//!   `CheckoutReleaseVerdict` (Z01/Z08) stay backend-neutral; only committee resolution/transport
//!   and Green-Rule evaluation are Sync-Lock-specific.
//! - Intentionally NO speculative `LockBackend` trait is defined while Sync-Locks are the sole
//!   active L2 backend (Zero-Compat / KISS).

use crate::error::VoucherCoreError;
use crate::models::conflict::TransactionFingerprint;
use crate::models::layer2_api::{L2ProcessingOutcome, SyncLockBatchRequest};
use crate::models::profile::UserIdentity;
use crate::models::voucher::{Transaction, Voucher};
use crate::services::crypto;
use chacha20poly1305::{
    XChaCha20Poly1305,
    aead::{Aead, KeyInit, Payload},
};
use ed25519_dalek::{Signer, SigningKey};
use humoco_proto::{
    AnchorManifest, CausalOutputProof, EquivocationProof, GenesisTicket, LockEntry, LockPubKey,
    LockReceipt, LockReceiptKind, ServerEntry, compute_root_mig_auth_digest,
    derive_anchor_root_seed, derive_bucket, derive_hop_aead_aad, derive_hop_aead_key,
    derive_hop_aead_nonce, derive_slot, required_lock_pow_bits, retention_covers, solve_lock_pow,
    verify_lock_pow, verify_root_mig_auth,
};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// Domain-separation tag for the V5 transaction-authentication digest (`HMC_TX_AUTH_V5`).
pub use humoco_proto::crypto::{
    DEFAULT_LOCK_POW_BASE_BITS, HMC_TX_AUTH_V5_DOMAIN, MAX_LOCK_POW_BITS, TRAP_NONE_PLACEHOLDER,
};

/// Domain-separation tag for V5 transaction-authentication digests on `non_redeemable_test_voucher == true`.
pub const HMC_TX_AUTH_V5_TEST_DOMAIN: &[u8] = b"HMC_TX_AUTH_V5_TEST";

/// Plaintext payload size (321 bytes) inside `LockEntry::encrypted_payload` (`SPEC.md` §6.4).
pub const HOP_PLAINTEXT_LEN: usize = humoco_proto::causal::HOP_PLAINTEXT_LEN;

/// Encrypted payload size (361 bytes = 24B nonce || 321B ct || 16B tag) (`SPEC.md` §6.4).
pub const HOP_ENCRYPTED_PAYLOAD_LEN: usize = humoco_proto::causal::HOP_ENCRYPTED_PAYLOAD_LEN;

/// Max iterations when solving client-side depth-progressive lock PoW.
const MAX_CLIENT_POW_ITERS: u64 = 16_777_216;

fn invalid_l2(msg: impl Into<String>) -> VoucherCoreError {
    VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(msg.into()))
}

fn verify_incoming_manifest_not_future(manifest: &AnchorManifest) -> Result<(), VoucherCoreError> {
    let max_allowed_secs = crate::services::utils::now_utc()
        .timestamp()
        .saturating_add(crate::services::utils::MAX_FUTURE_GRACE_PERIOD_SECONDS);
    let max_allowed_secs_u64 = u64::try_from(max_allowed_secs).unwrap_or(0);
    let max_allowed_ms = max_allowed_secs_u64.saturating_mul(1_000);
    let anchor_hex = manifest
        .anchor_id()
        .map(hex::encode)
        .unwrap_or_else(|_| "unknown".into());
    let limit_ts = chrono::DateTime::from_timestamp(max_allowed_secs, 0)
        .map(|dt| dt.to_rfc3339())
        .unwrap_or_else(|| max_allowed_secs.to_string());
    if manifest.issued_at_ms > max_allowed_ms {
        let found_secs = i64::try_from(manifest.issued_at_ms / 1_000).unwrap_or(i64::MAX);
        let wait_secs = found_secs.saturating_sub(max_allowed_secs).max(1);
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::FutureTimestampRejected {
                entity: "AnchorManifest".into(),
                id: anchor_hex,
                timestamp: manifest.issued_at_ms.to_string(),
                limit: limit_ts,
                wait_duration: format!("{wait_secs}s"),
            },
        ));
    }
    if manifest.server.locator_issued_at > max_allowed_secs_u64 {
        let found_secs = i64::try_from(manifest.server.locator_issued_at).unwrap_or(i64::MAX);
        let wait_secs = found_secs.saturating_sub(max_allowed_secs).max(1);
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::FutureTimestampRejected {
                entity: "AnchorManifestLocator".into(),
                id: anchor_hex,
                timestamp: manifest.server.locator_issued_at.to_string(),
                limit: limit_ts,
                wait_duration: format!("{wait_secs}s"),
            },
        ));
    }
    Ok(())
}

/// Pure external `AnchorManifest` gatekeeper enforcing:
/// (a) `verify_anchor_id(anchor_id)`,
/// (b) `verify_incoming_manifest_not_future(manifest)`,
/// (c) `voucher.layer2_anchor == Some(*anchor_id)` and `verify_voucher_l2_retention_coverage` when `voucher` is `Some`.
pub(crate) fn validate_external_manifest(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    voucher: Option<&Voucher>,
) -> Result<(), VoucherCoreError> {
    manifest
        .verify_anchor_id(anchor_id)
        .map_err(|e| invalid_l2(format!("AnchorManifest failed verify_anchor_id: {e}")))?;
    verify_incoming_manifest_not_future(manifest)?;
    if let Some(v) = voucher {
        if v.layer2_anchor != Some(*anchor_id) {
            return Err(invalid_l2(
                "AnchorManifest anchor_id mismatches voucher.layer2_anchor",
            ));
        }
        verify_voucher_l2_retention_coverage(v, manifest)?;
    }
    Ok(())
}

mod batch;
mod checkout;
mod entries;
mod payload;
mod verify;

#[cfg(test)]
mod tests;

pub use batch::*;
pub use checkout::*;
pub use entries::*;
pub use payload::*;
pub use verify::*;

use checkout::{build_hop_expected_child_map, filter_verified_receipts};
