//! Pure, WASM-safe HMNN v2+ virtual-voucher wallet state anchor (`Stage 3`).
//!
//! Anchors a wallet's monotonic `WalletSeal` chain onto the existing 10 blind HMNN notary
//! routes (`701B LockEntry` + `66B HmnnAnchorParams` + `POST /v1/lock/quorum` +
//! `GET /v1/lock/{anchor_id}`) with **zero** changes to `human-money-node` or `humoco-proto`:
//! - **1 blind `CREATE` stamp** (`initial_allowance = 255`, fixed `Q4` in `year + 2` grid ⇒ `T(q) = 1`)
//!   unlocks **255 free linear state hops** (`has_change = 0`, `output_branch = 0`, `pow_nonce = 0`).
//! - **Quick-PIN-compatible deterministic derivation** from `identity.signing_key` bound to
//!   `(network_id, seal_epoch, chain_gen)`: recovery (`epoch + 1`) always starts on a fresh chain
//!   so an earlier `409 Conflict` can never permanently wedge the wallet.
//! - **Crash- & privacy-safe 2-step rotation:** starting at `depth >= 240` or within `60d` of
//!   `retain_until_quarter` end, clients pre-allocate `gen + 1` on Relay A first and emit the
//!   baton hop carrying `NextAnchorPointer` on `gen` in a later update via Relay B.
//! - **Fail-closed expiry guard:** an expired anchor with an empty notary response MUST NEVER
//!   report `Synchronized` (returns `AnchorExpiredNeedsReconciliation`).

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{XChaCha20Poly1305, XNonce};
use ed25519_dalek::{Signer, SigningKey};
use hkdf::Hkdf;
use humoco_proto::causal::{
    CausalOutputProof, HOP_ENCRYPTED_PAYLOAD_LEN, HOP_PLAINTEXT_LEN, LockEntry,
    hash_encrypted_payload,
};
use humoco_proto::crypto::{compute_root_mig_auth_digest, derive_slot, hash_pubkey_sha3};
use humoco_proto::hmnn::http_wire::{AnchorLockSlotView, WireSlotStateTag};
use humoco_proto::hmnn::{CommitQc, HmnnAnchorParams, RosterCheckpoint};
use humoco_proto::retention::{bucket_purge_after_secs, decode_quarter, encode_quarter};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use zeroize::Zeroizing;

use crate::error::{ValidationError, VoucherCoreError};
use crate::models::profile::UserIdentity;
use crate::models::seal::LocalSealRecord;

/// Fixed 4-byte magic inside the decrypted `321B` HMNN hop payload.
pub const WALLET_STATE_HOP_MAGIC: [u8; 4] = *b"HMSA";

/// Current canonical `WalletStateHopPayload` format version.
pub const WALLET_STATE_HOP_VERSION: u8 = 1;

/// Fixed `initial_allowance` minted at `depth == 0` for `255` free linear hops.
pub const WALLET_STATE_INITIAL_ALLOWANCE: u8 = 255;

/// Depth threshold at which clients pre-allocate `gen + 1` (`2-step` rotation).
pub const WALLET_STATE_ROTATE_DEPTH_THRESHOLD: u32 = 240;

/// Seconds before `retain_until_quarter` purge boundary at which clients pre-allocate `gen + 1`.
pub const WALLET_STATE_ROTATE_GRACE_SECS: u64 = 60 * 86_400;

/// Flag bit: the remote epoch began via seed-only mnemonic recovery.
pub const HOP_FLAG_IS_SEED_RECOVERY: u8 = 0x01;

/// Flag bit: payload carries a 70-byte `NextAnchorPointer` baton to `gen + 1` (or replacement cell).
pub const HOP_FLAG_HAS_NEXT_PTR: u8 = 0x02;

const ROOT_KEY_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_ANCHOR_ROOT_V1";
const STEP_KEY_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_ANCHOR_STEP_V1";
const DS_TAG_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_ANCHOR_DSTAG_V1";
const AEAD_KEY_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_ANCHOR_AEAD_V1";
const AEAD_NONCE_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_ANCHOR_NONCE_V1";
const INSTANCE_HASH_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_INSTANCE_V1";
const HASH32_DOMAIN: &[u8] = b"HUMOCO_WALLET_STATE_HASH32_V1";

const NEXT_PTR_WIRE_LEN: usize = 32 + 4 + 4 + 2; // 42 bytes
const HOP_HEADER_LEN: usize = 4 + 1 + 1 + 4 + 8 + 32 + 32 + 16; // 98 bytes

fn anchor_err(msg: impl Into<String>) -> VoucherCoreError {
    VoucherCoreError::Validation(ValidationError::InvalidTransaction(msg.into()))
}

fn anchor_sec_err(msg: impl Into<String>) -> VoucherCoreError {
    VoucherCoreError::Validation(ValidationError::SecurityViolation(msg.into()))
}

/// Persistent HMNN virtual-voucher wallet state anchor state stored in `StorageTier::Sealed`
/// so restored backups know their exact anchor parameters, generation, and last confirmed depth.
#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct WalletStateAnchorState {
    pub active: Option<ActiveHmnnStateAnchor>,
    pub pending_next: Option<ActiveHmnnStateAnchor>,
}

/// One active (or pre-allocated `pending_next`) HMNN virtual-voucher state anchor chain.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct ActiveHmnnStateAnchor {
    pub params: HmnnAnchorParams,
    pub seal_epoch: u32,
    pub chain_gen: u32,
    pub last_confirmed_depth: Option<u32>,
    pub last_confirmed_seal_hash: Option<String>,
    pub last_commit_qc: Option<CommitQc>,
}

/// Baton pointer embedded in the terminal hop of `chain_gen` pointing to `chain_gen + 1`
/// (optionally across a cell migration when the old cell is `Draining`).
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct NextAnchorPointer {
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub next_network_id: [u8; 32],
    pub next_epoch: u32,
    pub next_gen: u32,
    pub next_retain_until_quarter: u16,
}

/// Decrypted `321B` payload carried inside `LockEntry.encrypted_payload`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalletStateHopPayload {
    pub is_seed_recovery: bool,
    pub seal_epoch: u32,
    pub tx_nonce: u64,
    pub seal_hash: [u8; 32],
    pub state_hash: [u8; 32],
    pub instance_id_hash: [u8; 16],
    pub next_ptr: Option<NextAnchorPointer>,
}

impl WalletStateHopPayload {
    /// Encodes into the fixed `321`-byte plaintext frame (`HOP_PLAINTEXT_LEN`).
    pub fn to_plaintext(&self) -> Result<[u8; HOP_PLAINTEXT_LEN], VoucherCoreError> {
        let mut buf = [0u8; HOP_PLAINTEXT_LEN];
        buf[0..4].copy_from_slice(&WALLET_STATE_HOP_MAGIC);
        buf[4] = WALLET_STATE_HOP_VERSION;
        let mut flags = 0u8;
        if self.is_seed_recovery {
            flags |= HOP_FLAG_IS_SEED_RECOVERY;
        }
        if self.next_ptr.is_some() {
            flags |= HOP_FLAG_HAS_NEXT_PTR;
        }
        buf[5] = flags;
        buf[6..10].copy_from_slice(&self.seal_epoch.to_le_bytes());
        buf[10..18].copy_from_slice(&self.tx_nonce.to_le_bytes());
        buf[18..50].copy_from_slice(&self.seal_hash);
        buf[50..82].copy_from_slice(&self.state_hash);
        buf[82..98].copy_from_slice(&self.instance_id_hash);
        if let Some(ref ptr) = self.next_ptr {
            decode_quarter(ptr.next_retain_until_quarter)
                .map_err(|e| anchor_err(format!("invalid next_retain_until_quarter: {e}")))?;
            let off = HOP_HEADER_LEN;
            buf[off..off + 32].copy_from_slice(&ptr.next_network_id);
            buf[off + 32..off + 36].copy_from_slice(&ptr.next_epoch.to_le_bytes());
            buf[off + 36..off + 40].copy_from_slice(&ptr.next_gen.to_le_bytes());
            buf[off + 40..off + 42].copy_from_slice(&ptr.next_retain_until_quarter.to_le_bytes());
        }
        Ok(buf)
    }

    /// Strictly decodes a `321`-byte plaintext frame.
    pub fn from_plaintext(buf: &[u8]) -> Result<Self, VoucherCoreError> {
        if buf.len() != HOP_PLAINTEXT_LEN {
            return Err(anchor_err("WalletStateHopPayload must be 321 bytes"));
        }
        if buf[0..4] != WALLET_STATE_HOP_MAGIC {
            return Err(anchor_err("Invalid WalletStateHopPayload magic"));
        }
        let version = buf[4];
        if version != WALLET_STATE_HOP_VERSION {
            return Err(anchor_err(format!(
                "Unsupported WalletStateHopPayload version: {version}"
            )));
        }
        let flags = buf[5];
        if flags & !(HOP_FLAG_IS_SEED_RECOVERY | HOP_FLAG_HAS_NEXT_PTR) != 0 {
            return Err(anchor_err("Unknown WalletStateHopPayload flags"));
        }
        let is_seed_recovery = (flags & HOP_FLAG_IS_SEED_RECOVERY) != 0;
        let has_next_ptr = (flags & HOP_FLAG_HAS_NEXT_PTR) != 0;
        let seal_epoch = u32::from_le_bytes([buf[6], buf[7], buf[8], buf[9]]);
        let tx_nonce = u64::from_le_bytes([
            buf[10], buf[11], buf[12], buf[13], buf[14], buf[15], buf[16], buf[17],
        ]);
        let mut seal_hash = [0u8; 32];
        seal_hash.copy_from_slice(&buf[18..50]);
        let mut state_hash = [0u8; 32];
        state_hash.copy_from_slice(&buf[50..82]);
        let mut instance_id_hash = [0u8; 16];
        instance_id_hash.copy_from_slice(&buf[82..98]);
        let next_ptr = if has_next_ptr {
            let off = HOP_HEADER_LEN;
            let mut next_network_id = [0u8; 32];
            next_network_id.copy_from_slice(&buf[off..off + 32]);
            let next_epoch =
                u32::from_le_bytes([buf[off + 32], buf[off + 33], buf[off + 34], buf[off + 35]]);
            let next_gen =
                u32::from_le_bytes([buf[off + 36], buf[off + 37], buf[off + 38], buf[off + 39]]);
            let next_retain_until_quarter = u16::from_le_bytes([buf[off + 40], buf[off + 41]]);
            decode_quarter(next_retain_until_quarter)
                .map_err(|e| anchor_err(format!("invalid next_retain_until_quarter: {e}")))?;
            if buf[off + NEXT_PTR_WIRE_LEN..].iter().any(|&b| b != 0) {
                return Err(anchor_err("non-zero padding in WalletStateHopPayload"));
            }
            Some(NextAnchorPointer {
                next_network_id,
                next_epoch,
                next_gen,
                next_retain_until_quarter,
            })
        } else {
            if buf[HOP_HEADER_LEN..].iter().any(|&b| b != 0) {
                return Err(anchor_err("non-zero padding in WalletStateHopPayload"));
            }
            None
        };
        Ok(Self {
            is_seed_recovery,
            seal_epoch,
            tx_nonce,
            seal_hash,
            state_hash,
            instance_id_hash,
            next_ptr,
        })
    }
}

/// Converts a seal/state hash string to a canonical 32-byte digest (decodes 32-byte hex if valid).
pub fn canonical_hash_32(raw: &str) -> [u8; 32] {
    if let Ok(decoded) = hex::decode(raw) {
        if decoded.len() == 32 {
            let mut out = [0u8; 32];
            out.copy_from_slice(&decoded);
            return out;
        }
    }
    let mut h = Sha256::new();
    h.update(HASH32_DOMAIN);
    h.update(raw.as_bytes());
    h.finalize().into()
}

/// Privacy-preserving 16-byte fingerprint of a device `instance_id` inside the encrypted hop payload.
pub fn hash_instance_id(instance_id: &str) -> [u8; 16] {
    let mut h = Sha256::new();
    h.update(INSTANCE_HASH_DOMAIN);
    h.update(instance_id.as_bytes());
    let digest: [u8; 32] = h.finalize().into();
    let mut out = [0u8; 16];
    out.copy_from_slice(&digest[..16]);
    out
}

/// Deterministic creator root Ed25519 key for `(network_id, seal_epoch, chain_gen)`.
/// Derived from `identity.signing_key` so it works identically in Quick-PIN sessions.
pub fn derive_anchor_creator_key(
    signing_key: &SigningKey,
    network_id: &[u8; 32],
    seal_epoch: u32,
    chain_gen: u32,
) -> SigningKey {
    let hk = Hkdf::<Sha256>::new(Some(ROOT_KEY_DOMAIN), &signing_key.to_bytes());
    let mut info = [0u8; 40];
    info[0..32].copy_from_slice(network_id);
    info[32..36].copy_from_slice(&seal_epoch.to_le_bytes());
    info[36..40].copy_from_slice(&chain_gen.to_le_bytes());
    let mut seed = Zeroizing::new([0u8; 32]);
    hk.expand(&info, seed.as_mut())
        .expect("32-byte HKDF expansion never fails");
    SigningKey::from_bytes(&seed)
}

/// Deterministic per-depth Ed25519 step key for `(anchor_id, depth)`.
pub fn derive_anchor_step_key(
    signing_key: &SigningKey,
    anchor_id: &[u8; 32],
    depth: u32,
) -> SigningKey {
    let hk = Hkdf::<Sha256>::new(Some(STEP_KEY_DOMAIN), &signing_key.to_bytes());
    let mut info = [0u8; 36];
    info[0..32].copy_from_slice(anchor_id);
    info[32..36].copy_from_slice(&depth.to_le_bytes());
    let mut seed = Zeroizing::new([0u8; 32]);
    hk.expand(&info, seed.as_mut())
        .expect("32-byte HKDF expansion never fails");
    SigningKey::from_bytes(&seed)
}

/// Deterministic slot DS tag for `(anchor_id, depth)`.
pub fn derive_anchor_ds_tag(anchor_id: &[u8; 32], depth: u32) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(DS_TAG_DOMAIN);
    h.update(anchor_id);
    h.update(depth.to_le_bytes());
    h.finalize().into()
}

/// Deterministic AEAD key for encrypting hop `(anchor_id, depth)` under `identity.signing_key`.
pub fn derive_anchor_aead_key(
    signing_key: &SigningKey,
    anchor_id: &[u8; 32],
    depth: u32,
) -> Zeroizing<[u8; 32]> {
    let hk = Hkdf::<Sha256>::new(Some(AEAD_KEY_DOMAIN), &signing_key.to_bytes());
    let mut info = [0u8; 36];
    info[0..32].copy_from_slice(anchor_id);
    info[32..36].copy_from_slice(&depth.to_le_bytes());
    let mut key = Zeroizing::new([0u8; 32]);
    hk.expand(&info, key.as_mut())
        .expect("32-byte HKDF expansion never fails");
    key
}

fn derive_anchor_aead_nonce(anchor_id: &[u8; 32], depth: u32) -> [u8; 24] {
    let mut h = Sha256::new();
    h.update(AEAD_NONCE_DOMAIN);
    h.update(anchor_id);
    h.update(depth.to_le_bytes());
    let d: [u8; 32] = h.finalize().into();
    let mut nonce = [0u8; 24];
    nonce.copy_from_slice(&d[..24]);
    nonce
}

fn derive_anchor_child_lock(anchor_id: &[u8; 32], depth: u32, seal_hash: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"HUMOCO_WALLET_STATE_CHILD_LOCK_V1");
    h.update(anchor_id);
    h.update(depth.to_le_bytes());
    h.update(seal_hash);
    h.finalize().into()
}

fn encrypt_hop_payload(
    signing_key: &SigningKey,
    anchor_id: &[u8; 32],
    depth: u32,
    payload: &WalletStateHopPayload,
) -> Result<[u8; HOP_ENCRYPTED_PAYLOAD_LEN], VoucherCoreError> {
    let plaintext = payload.to_plaintext()?;
    let key = derive_anchor_aead_key(signing_key, anchor_id, depth);
    let nonce_bytes = derive_anchor_aead_nonce(anchor_id, depth);
    let cipher = XChaCha20Poly1305::new(key.as_ref().into());
    let ct = cipher
        .encrypt(
            XNonce::from_slice(&nonce_bytes),
            Payload {
                msg: &plaintext,
                aad: anchor_id,
            },
        )
        .map_err(|_| anchor_sec_err("Failed to encrypt WalletStateHopPayload"))?;
    if ct.len() != HOP_PLAINTEXT_LEN + 16 {
        return Err(anchor_sec_err("Unexpected ciphertext length"));
    }
    let mut out = [0u8; HOP_ENCRYPTED_PAYLOAD_LEN];
    out[0..24].copy_from_slice(&nonce_bytes);
    out[24..].copy_from_slice(&ct);
    Ok(out)
}

fn decrypt_hop_payload(
    signing_key: &SigningKey,
    anchor_id: &[u8; 32],
    depth: u32,
    encrypted: &[u8; HOP_ENCRYPTED_PAYLOAD_LEN],
) -> Result<WalletStateHopPayload, VoucherCoreError> {
    let key = derive_anchor_aead_key(signing_key, anchor_id, depth);
    let cipher = XChaCha20Poly1305::new(key.as_ref().into());
    let pt = cipher
        .decrypt(
            XNonce::from_slice(&encrypted[0..24]),
            Payload {
                msg: &encrypted[24..],
                aad: anchor_id,
            },
        )
        .map_err(|_| anchor_sec_err("Failed to decrypt WalletStateHopPayload"))?;
    WalletStateHopPayload::from_plaintext(&pt)
}

/// Converts UTC Unix seconds to Gregorian year using Howard Hinnant's civil-from-days formula.
fn utc_year_from_secs(now_utc_secs: u64) -> Option<u16> {
    let days = i64::try_from(now_utc_secs / 86_400).ok()?;
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let m = mp + if mp < 10 { 3 } else { -9 };
    let year = y + if m <= 2 { 1 } else { 0 };
    u16::try_from(year).ok()
}

/// Selects the fixed annual grid retention quarter: `Q4` of `current_year + 2`.
/// Always sits `8..=12` quarters ahead (duration factor `T(q) = 1`), and keeps
/// seed-only recovery probing bounded to at most 3 candidate years.
pub fn select_grid_retain_until_quarter(now_utc_secs: u64) -> Result<u16, VoucherCoreError> {
    let year = utc_year_from_secs(now_utc_secs)
        .ok_or_else(|| anchor_err("invalid UTC timestamp for grid quarter"))?;
    encode_quarter(year.saturating_add(2), 4)
        .map_err(|e| anchor_err(format!("grid quarter out of range: {e}")))
}

/// Builds deterministic `HmnnAnchorParams` for `(network_id, seal_epoch, chain_gen, retain_until_quarter)`.
pub fn build_state_anchor_params(
    signing_key: &SigningKey,
    network_id: [u8; 32],
    seal_epoch: u32,
    chain_gen: u32,
    retain_until_quarter: u16,
) -> Result<HmnnAnchorParams, VoucherCoreError> {
    decode_quarter(retain_until_quarter)
        .map_err(|e| anchor_err(format!("invalid retain_until_quarter: {e}")))?;
    let creator_sk = derive_anchor_creator_key(signing_key, &network_id, seal_epoch, chain_gen);
    Ok(HmnnAnchorParams {
        network_id,
        creator_root_pub: creator_sk.verifying_key().to_bytes(),
        retain_until_quarter,
    })
}

/// Returns candidate `gen = 0` anchors for seed-only mnemonic recovery across `Q4` of `year, year+1, year+2`.
pub fn seed_recovery_candidate_anchors(
    signing_key: &SigningKey,
    network_id: [u8; 32],
    seal_epoch: u32,
    now_utc_secs: u64,
) -> Result<Vec<HmnnAnchorParams>, VoucherCoreError> {
    let year = utc_year_from_secs(now_utc_secs)
        .ok_or_else(|| anchor_err("invalid UTC timestamp for recovery candidates"))?;
    let mut out = Vec::with_capacity(3);
    for offset in 0..=2u16 {
        let q = encode_quarter(year.saturating_add(offset), 4)
            .map_err(|e| anchor_err(format!("recovery quarter out of range: {e}")))?;
        out.push(build_state_anchor_params(
            signing_key,
            network_id,
            seal_epoch,
            0,
            q,
        )?);
    }
    Ok(out)
}

/// Builds a short-probe `HmnnAnchorParams` for `(seal_epoch + 1, chain_gen = 0)` on conflict
/// so an old device can detect that a newer recovery/handover superseded it.
pub fn build_next_epoch_probe_params(
    signing_key: &SigningKey,
    network_id: [u8; 32],
    current_seal_epoch: u32,
    now_utc_secs: u64,
) -> Result<Vec<HmnnAnchorParams>, VoucherCoreError> {
    let next_epoch = current_seal_epoch
        .checked_add(1)
        .ok_or_else(|| anchor_err("seal_epoch overflow"))?;
    seed_recovery_candidate_anchors(signing_key, network_id, next_epoch, now_utc_secs)
}

/// Returns `true` when `active` should pre-allocate `gen + 1` (either `depth >= 240`
/// or within `60` days of the anchor's purge boundary).
pub fn should_pre_allocate_next_anchor(active: &ActiveHmnnStateAnchor, now_utc_secs: u64) -> bool {
    if active
        .last_confirmed_depth
        .is_some_and(|d| d >= WALLET_STATE_ROTATE_DEPTH_THRESHOLD)
    {
        return true;
    }
    let Ok(purge_after) = bucket_purge_after_secs(active.params.retain_until_quarter) else {
        return true;
    };
    now_utc_secs.saturating_add(WALLET_STATE_ROTATE_GRACE_SECS) >= purge_after
}

fn build_signed_state_lock_entry(
    identity: &UserIdentity,
    params: &HmnnAnchorParams,
    seal_epoch: u32,
    chain_gen: u32,
    depth: u32,
    payload: &WalletStateHopPayload,
) -> Result<LockEntry, VoucherCoreError> {
    if depth > humoco_proto::hmnn::MAX_PATH_DEPTH {
        return Err(anchor_err(format!(
            "state anchor depth {depth} exceeds max"
        )));
    }
    let anchor_id = params.anchor_id();
    let ds_tag = derive_anchor_ds_tag(&anchor_id, depth);
    let slot = derive_slot(&anchor_id, &ds_tag);
    let parent_slot = if depth == 0 {
        [0u8; 32]
    } else {
        let parent_ds = derive_anchor_ds_tag(&anchor_id, depth - 1);
        derive_slot(&anchor_id, &parent_ds)
    };
    let step_sk = derive_anchor_step_key(&identity.signing_key, &anchor_id, depth);
    let sender_pubkey = step_sk.verifying_key().to_bytes();
    let next_sk = derive_anchor_step_key(&identity.signing_key, &anchor_id, depth + 1);
    let receiver_pubkey_hash = hash_pubkey_sha3(&next_sk.verifying_key().to_bytes());
    let encrypted_payload = encrypt_hop_payload(&identity.signing_key, &anchor_id, depth, payload)?;
    let encrypted_payload_hash = hash_encrypted_payload(&encrypted_payload);
    let child_lock = derive_anchor_child_lock(&anchor_id, depth, &payload.seal_hash);

    let mut proof = CausalOutputProof {
        anchor_id,
        slot,
        parent_slot,
        output_branch: 0,
        depth,
        child_lock,
        sender_pubkey,
        receiver_pubkey_hash,
        change_pubkey_hash: None,
        encrypted_payload_hash,
        causal_sig: [0u8; 64],
    };
    let digest = proof
        .digest()
        .map_err(|e| anchor_err(format!("causal proof digest error: {e}")))?;
    proof.causal_sig = step_sk.sign(&digest).to_bytes();

    let root_mig_sig = if depth == 0 {
        let creator_sk = derive_anchor_creator_key(
            &identity.signing_key,
            &params.network_id,
            seal_epoch,
            chain_gen,
        );
        let root_digest = compute_root_mig_auth_digest(&anchor_id, &slot, &sender_pubkey);
        Some(creator_sk.sign(&root_digest).to_bytes())
    } else {
        None
    };

    Ok(LockEntry {
        slot,
        parent_slot,
        output_branch: 0,
        depth,
        child_lock,
        sender_pubkey,
        receiver_pubkey_hash,
        change_pubkey_hash: None,
        causal_sig: proof.causal_sig,
        root_mig_sig,
        encrypted_payload,
        pow_nonce: 0,
    })
}

/// Builds the genesis (`depth = 0`) canonical `701B LockEntry` for a virtual wallet state anchor.
pub fn build_genesis_state_anchor_entry(
    identity: &UserIdentity,
    params: &HmnnAnchorParams,
    seal_epoch: u32,
    chain_gen: u32,
    payload: &WalletStateHopPayload,
) -> Result<LockEntry, VoucherCoreError> {
    build_signed_state_lock_entry(identity, params, seal_epoch, chain_gen, 0, payload)
}

/// Builds the next linear (`depth = prev_depth + 1`, `has_change = 0`, `0` postage) `701B LockEntry`.
pub fn build_next_state_anchor_entry(
    identity: &UserIdentity,
    params: &HmnnAnchorParams,
    seal_epoch: u32,
    chain_gen: u32,
    prev_depth: u32,
    payload: &WalletStateHopPayload,
) -> Result<LockEntry, VoucherCoreError> {
    let next_depth = prev_depth
        .checked_add(1)
        .ok_or_else(|| anchor_err("state anchor depth overflow"))?;
    if next_depth > humoco_proto::hmnn::MAX_PATH_DEPTH {
        return Err(anchor_err(
            "state anchor chain reached MAX_PATH_DEPTH; rotation required",
        ));
    }
    build_signed_state_lock_entry(identity, params, seal_epoch, chain_gen, next_depth, payload)
}

/// Builds a `WalletStateHopPayload` directly from a local `WalletSeal` and device `instance_id`.
pub fn payload_from_seal(
    seal: &crate::models::seal::WalletSeal,
    instance_id: &str,
    is_seed_recovery: bool,
    next_ptr: Option<NextAnchorPointer>,
) -> WalletStateHopPayload {
    WalletStateHopPayload {
        is_seed_recovery,
        seal_epoch: seal.payload.epoch,
        tx_nonce: seal.payload.tx_nonce,
        seal_hash: canonical_hash_32(&seal.compute_hash().unwrap_or_default()),
        state_hash: canonical_hash_32(&seal.payload.state_hash),
        instance_id_hash: hash_instance_id(instance_id),
        next_ptr,
    }
}

/// Fail-closed outcome of verifying and classifying a `GET /v1/lock/{anchor_id}` response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HmnnStateAnchorOutcome {
    /// Local anchor matches highest verified notary hop (or notary empty while anchor is unexpired).
    Synchronized { highest_depth: Option<u32> },
    /// Local wallet is ahead of the highest confirmed notary hop.
    LocalIsNewer { highest_depth: Option<u32> },
    /// Verified baton pointer found: caller MUST follow `next_ptr` to the rotated anchor.
    FollowRotation(NextAnchorPointer),
    /// Same device (`instance_id_hash`), newer verified hop on quorum (`stale_local_backup`).
    StaleLocalBackup {
        remote_epoch: u32,
        remote_tx_nonce: u64,
        remote_depth: u32,
    },
    /// Different device (`instance_id_hash`) with higher `seal_epoch`: clean handover / seed recovery.
    SupersededByHandover {
        target_epoch: u32,
        is_seed_recovery: bool,
    },
    /// Different device (`instance_id_hash`) on the same `seal_epoch` (or conflict with foreign device).
    ConcurrentCloneDetected,
    /// Conflicting entries from the same device (or inconsistent epoch/chain).
    ForkDetected,
    /// Anchor's `retain_until_quarter` has expired and notary returned nothing newer (fail-closed!).
    AnchorExpiredNeedsReconciliation,
}

/// Strictly verifies `CommitQc`s (and competing conflict entries) against `roster`, decrypts
/// the wallet's own hops, checks fail-closed expiry, and runs the unified 4-way classification.
/// Prefer [`verify_and_classify_anchor_response_with_rosters`] when historical epochs are present.
pub fn verify_and_classify_anchor_response(
    identity: &UserIdentity,
    local_record: &LocalSealRecord,
    local_instance_id: &str,
    active: &ActiveHmnnStateAnchor,
    fetched_slots: &[AnchorLockSlotView],
    roster: &RosterCheckpoint,
    now_utc_secs: u64,
) -> Result<HmnnStateAnchorOutcome, VoucherCoreError> {
    verify_and_classify_anchor_response_with_rosters(
        identity,
        local_record,
        local_instance_id,
        active,
        fetched_slots,
        std::slice::from_ref(roster),
        now_utc_secs,
    )
}

/// Multi-epoch variant of [`verify_and_classify_anchor_response`] that checks expiry on the tip
/// roster and verifies each `Finalized` hop's `CommitQc` against the roster matching `qc.epoch_id`.
pub fn verify_and_classify_anchor_response_with_rosters(
    identity: &UserIdentity,
    local_record: &LocalSealRecord,
    local_instance_id: &str,
    active: &ActiveHmnnStateAnchor,
    fetched_slots: &[AnchorLockSlotView],
    rosters: &[RosterCheckpoint],
    now_utc_secs: u64,
) -> Result<HmnnStateAnchorOutcome, VoucherCoreError> {
    let tip_roster = rosters
        .iter()
        .max_by_key(|r| r.epoch_id)
        .ok_or_else(|| anchor_sec_err("State anchor rosters must not be empty"))?;
    for r in rosters {
        if r.network_id != active.params.network_id {
            return Err(anchor_sec_err(
                "Roster network_id mismatch for state anchor",
            ));
        }
    }
    if tip_roster.roster_valid_until <= now_utc_secs {
        return Err(anchor_sec_err("State anchor roster expired"));
    }
    let anchor_id = active.params.anchor_id();
    let local_epoch = local_record.seal.payload.epoch;
    let local_tx_nonce = local_record.seal.payload.tx_nonce;
    let local_inst_hash = hash_instance_id(local_instance_id);
    let local_depth = active.last_confirmed_depth;

    let mut verified_hops: Vec<(u32, WalletStateHopPayload, bool)> = Vec::new();
    let mut conflict_outcome: Option<HmnnStateAnchorOutcome> = None;

    for view in fetched_slots {
        let depth = view.entry_a.depth;
        if view.entry_a.slot != derive_slot(&anchor_id, &derive_anchor_ds_tag(&anchor_id, depth)) {
            return Err(anchor_sec_err(
                "State anchor slot does not match anchor_id/depth",
            ));
        }
        let expected_step_pub = derive_anchor_step_key(&identity.signing_key, &anchor_id, depth)
            .verifying_key()
            .to_bytes();
        let verify_state_entry = |entry: &LockEntry| -> Result<(), VoucherCoreError> {
            let expected_parent_slot = if depth == 0 {
                [0u8; 32]
            } else {
                derive_slot(&anchor_id, &derive_anchor_ds_tag(&anchor_id, depth - 1))
            };
            if entry.parent_slot != expected_parent_slot {
                return Err(anchor_sec_err("State anchor entry parent_slot mismatch"));
            }
            if entry.sender_pubkey != expected_step_pub {
                return Err(anchor_sec_err(
                    "State anchor entry sender_pubkey does not match derived step key",
                ));
            }
            let proof = CausalOutputProof {
                anchor_id,
                slot: entry.slot,
                parent_slot: entry.parent_slot,
                output_branch: entry.output_branch,
                depth: entry.depth,
                child_lock: entry.child_lock,
                sender_pubkey: entry.sender_pubkey,
                receiver_pubkey_hash: entry.receiver_pubkey_hash,
                change_pubkey_hash: entry.change_pubkey_hash,
                encrypted_payload_hash: hash_encrypted_payload(&entry.encrypted_payload),
                causal_sig: entry.causal_sig,
            };
            let digest = proof
                .digest()
                .map_err(|e| anchor_sec_err(format!("state anchor proof digest error: {e}")))?;
            if !humoco_proto::verify_ed25519_strict(
                &entry.sender_pubkey,
                &digest,
                &entry.causal_sig,
            ) {
                return Err(anchor_sec_err(
                    "State anchor entry causal_sig verification failed",
                ));
            }
            if depth == 0 {
                let root_sig = entry.root_mig_sig.as_ref().ok_or_else(|| {
                    anchor_sec_err("State anchor genesis entry missing root_mig_sig")
                })?;
                let root_digest =
                    compute_root_mig_auth_digest(&anchor_id, &entry.slot, &entry.sender_pubkey);
                if !humoco_proto::verify_ed25519_strict(
                    &active.params.creator_root_pub,
                    &root_digest,
                    root_sig,
                ) {
                    return Err(anchor_sec_err(
                        "State anchor genesis root_mig_sig verification failed",
                    ));
                }
            }
            Ok(())
        };
        match view.state {
            WireSlotStateTag::Finalized => {
                verify_state_entry(&view.entry_a)?;
                let qc = view.commit_qc.as_ref().ok_or_else(|| {
                    anchor_sec_err("Finalized state anchor slot missing CommitQc")
                })?;
                if qc.network_id != active.params.network_id
                    || qc.slot != view.entry_a.slot
                    || qc.entry_hash
                        != view
                            .entry_a
                            .entry_hash()
                            .map_err(|e| anchor_sec_err(format!("entry_hash error: {e}")))?
                {
                    return Err(anchor_sec_err("State anchor CommitQc binding mismatch"));
                }
                let hop_roster = rosters
                    .iter()
                    .find(|r| r.epoch_id == qc.epoch_id)
                    .ok_or_else(|| {
                        anchor_sec_err(format!(
                            "Missing RosterCheckpoint for state anchor CommitQc epoch {}",
                            qc.epoch_id
                        ))
                    })?;
                qc.verify_against_roster(hop_roster, &[])
                    .map_err(|e| anchor_sec_err(format!("Invalid state anchor CommitQc: {e}")))?;
                let payload = decrypt_hop_payload(
                    &identity.signing_key,
                    &anchor_id,
                    depth,
                    &view.entry_a.encrypted_payload,
                )?;
                verified_hops.push((depth, payload, true));
            }
            WireSlotStateTag::Conflict | WireSlotStateTag::DualQcLocked => {
                let eb = view.entry_b.as_ref().ok_or_else(|| {
                    anchor_sec_err("Conflict/DualQcLocked state anchor slot missing entry_b")
                })?;
                if eb.slot != view.entry_a.slot || eb.depth != view.entry_a.depth {
                    return Err(anchor_sec_err(
                        "Conflict/DualQcLocked entry_b slot/depth mismatch",
                    ));
                }
                let ha = view
                    .entry_a
                    .entry_hash()
                    .map_err(|e| anchor_sec_err(format!("entry_a hash error: {e}")))?;
                let hb = eb
                    .entry_hash()
                    .map_err(|e| anchor_sec_err(format!("entry_b hash error: {e}")))?;
                if ha == hb {
                    return Err(anchor_sec_err(
                        "Conflict/DualQcLocked entries must have distinct entry_hash",
                    ));
                }
                verify_state_entry(&view.entry_a)?;
                verify_state_entry(eb)?;
                let pa = decrypt_hop_payload(
                    &identity.signing_key,
                    &anchor_id,
                    depth,
                    &view.entry_a.encrypted_payload,
                )?;
                let pb = decrypt_hop_payload(
                    &identity.signing_key,
                    &anchor_id,
                    depth,
                    &eb.encrypted_payload,
                )?;
                let foreign_device = pa.instance_id_hash != local_inst_hash
                    || pb.instance_id_hash != local_inst_hash;
                let higher_epoch = [pa, pb]
                    .into_iter()
                    .find(|p| p.seal_epoch > local_epoch && p.instance_id_hash != local_inst_hash);
                conflict_outcome = Some(if let Some(p) = higher_epoch {
                    HmnnStateAnchorOutcome::SupersededByHandover {
                        target_epoch: p.seal_epoch,
                        is_seed_recovery: p.is_seed_recovery,
                    }
                } else if foreign_device {
                    HmnnStateAnchorOutcome::ConcurrentCloneDetected
                } else {
                    HmnnStateAnchorOutcome::ForkDetected
                });
            }
            WireSlotStateTag::FirstWrite => {
                // Unfinalized FirstWrite without CommitQc must still pass derived step/causal/root signature checks.
                if verify_state_entry(&view.entry_a).is_ok() {
                    if let Ok(payload) = decrypt_hop_payload(
                        &identity.signing_key,
                        &anchor_id,
                        depth,
                        &view.entry_a.encrypted_payload,
                    ) {
                        verified_hops.push((depth, payload, false));
                    }
                }
            }
        }
    }

    if let Some(outcome) = conflict_outcome {
        return Ok(outcome);
    }

    verified_hops.sort_by_key(|(depth, _, _)| *depth);

    // Fail-closed expiry guard: an expired anchor with no verified entries MUST NEVER report Synchronized!
    if verified_hops.is_empty() {
        let purge_after = bucket_purge_after_secs(active.params.retain_until_quarter)
            .map_err(|e| anchor_err(format!("invalid retain_until_quarter: {e}")))?;
        if now_utc_secs >= purge_after {
            return Ok(HmnnStateAnchorOutcome::AnchorExpiredNeedsReconciliation);
        }
        return Ok(match local_depth {
            Some(_) => HmnnStateAnchorOutcome::LocalIsNewer {
                highest_depth: None,
            },
            None => HmnnStateAnchorOutcome::Synchronized {
                highest_depth: None,
            },
        });
    }

    // Prefer CommitQc-finalized hops for state advancement; detect foreign-device hops immediately.
    for (depth, payload, _finalized) in &verified_hops {
        if payload.instance_id_hash != local_inst_hash {
            if payload.seal_epoch > local_epoch {
                return Ok(HmnnStateAnchorOutcome::SupersededByHandover {
                    target_epoch: payload.seal_epoch,
                    is_seed_recovery: payload.is_seed_recovery,
                });
            }
            if payload.seal_epoch == local_epoch {
                return Ok(HmnnStateAnchorOutcome::ConcurrentCloneDetected);
            }
            // payload.seal_epoch < local_epoch on an older anchor chain is fine only if local is ahead
            let _ = depth;
        }
    }

    let (highest_depth, highest_payload, _highest_finalized) =
        verified_hops.last().expect("verified_hops non-empty");

    // Follow baton pointer whenever rotated to a newer generation or cell.
    if let Some(ref ptr) = highest_payload.next_ptr {
        if ptr.next_network_id != active.params.network_id
            || ptr.next_epoch != active.seal_epoch
            || ptr.next_gen != active.chain_gen
        {
            return Ok(HmnnStateAnchorOutcome::FollowRotation(ptr.clone()));
        }
    }

    if highest_payload.seal_epoch > local_epoch {
        return Ok(HmnnStateAnchorOutcome::SupersededByHandover {
            target_epoch: highest_payload.seal_epoch,
            is_seed_recovery: highest_payload.is_seed_recovery,
        });
    }

    if highest_payload.seal_epoch < local_epoch {
        return Ok(HmnnStateAnchorOutcome::LocalIsNewer {
            highest_depth: Some(*highest_depth),
        });
    }

    if local_depth.is_some_and(|loc_d| *highest_depth > loc_d)
        || highest_payload.tx_nonce > local_tx_nonce
    {
        return Ok(HmnnStateAnchorOutcome::StaleLocalBackup {
            remote_epoch: highest_payload.seal_epoch,
            remote_tx_nonce: highest_payload.tx_nonce,
            remote_depth: *highest_depth,
        });
    }

    if local_depth.is_some_and(|loc_d| *highest_depth < loc_d)
        || highest_payload.tx_nonce < local_tx_nonce
    {
        return Ok(HmnnStateAnchorOutcome::LocalIsNewer {
            highest_depth: Some(*highest_depth),
        });
    }

    let local_seal_hash32 = canonical_hash_32(&local_record.seal.compute_hash()?);
    if highest_payload.seal_hash != local_seal_hash32 {
        return Ok(HmnnStateAnchorOutcome::ForkDetected);
    }

    Ok(HmnnStateAnchorOutcome::Synchronized {
        highest_depth: Some(*highest_depth),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::seal::{SyncStatus, WalletSeal};
    use crate::services::crypto::{create_user_id, generate_ed25519_keypair_for_tests, get_hash};
    use humoco_proto::hmnn::CellGenesis;
    use humoco_proto::hmnn::governance::OperatorEntry;
    use humoco_proto::hmnn::quorum::HmnnShardReceipt;

    const NOW_2026: u64 = 1_797_600_000; // Dec 2026

    fn test_identity(seed: &str) -> UserIdentity {
        let (public_key, signing_key) = generate_ed25519_keypair_for_tests(Some(seed));
        let user_id = create_user_id(&public_key).unwrap();
        UserIdentity {
            signing_key,
            public_key,
            user_id,
            mnemonic_entropy: None,
            mnemonic_language: None,
            has_bip39_passphrase: false,
            mnemonic_retained: false,
        }
    }

    fn test_roster_n7() -> (Vec<SigningKey>, RosterCheckpoint) {
        let mut pairs: Vec<(OperatorEntry, SigningKey)> = (0..7u8)
            .map(|i| {
                let gov_sk = SigningKey::from_bytes(&[0x10 + i; 32]);
                let lock_sk = SigningKey::from_bytes(&[0x30 + i; 32]);
                (
                    OperatorEntry {
                        gov_pub: gov_sk.verifying_key().to_bytes(),
                        lock_pub: lock_sk.verifying_key().to_bytes(),
                        base_url: format!("https://n{i}.example.org"),
                    },
                    lock_sk,
                )
            })
            .collect();
        pairs.sort_by_key(|(o, _)| o.gov_pub);
        let (ops, lock_sks): (Vec<OperatorEntry>, Vec<SigningKey>) = pairs.into_iter().unzip();
        let roster = RosterCheckpoint {
            network_id: [0x77; 32],
            epoch_id: 0,
            prev_roster_hash: [0u8; 32],
            protocol_version: 1,
            key_suite: 1,
            cell_mode: humoco_proto::hmnn::CellMode::Active,
            drain_until_quarter: 0,
            issued_at: NOW_2026,
            roster_valid_until: NOW_2026 + 180 * 86_400,
            notice_published_at: 0,
            root_stamp_pub: [0x88; 32],
            prev_root_stamp_pub: None,
            min_cert_seq: 1,
            max_retention_quarters: 44,
            snapshot_root: [0u8; 32],
            cell_daily_own_cap: 50_000,
            cell_global_foreign_cap: 50_000,
            custom_partner_caps: vec![],
            revoked_servers: vec![],
            revoked_roaming_origins: vec![],
            operators: ops,
            gov_quorum_sigs: humoco_proto::hmnn::QuorumSigBundle {
                signer_bitmap: 0,
                sigs: vec![],
            },
        };
        let _ = CellGenesis {
            protocol_version: 1,
            key_suite: 1,
            created_at: NOW_2026,
            genesis_nonce: [0x55; 32],
            cell_name: "Test".to_string(),
            initial_roster: roster.clone(),
        };
        (lock_sks, roster)
    }

    fn make_finalized_view(
        lock_sks: &[SigningKey],
        roster: &RosterCheckpoint,
        entry: LockEntry,
        branch_allowance: u8,
    ) -> AnchorLockSlotView {
        let entry_hash = entry.entry_hash().unwrap();
        let lock_pubs: Vec<[u8; 32]> = roster.operators.iter().map(|o| o.lock_pub).collect();
        let receipts: Vec<HmnnShardReceipt> = (0..5u16)
            .map(|idx| {
                HmnnShardReceipt::sign(
                    roster.network_id,
                    roster.epoch_id,
                    entry.slot,
                    entry_hash,
                    NOW_2026,
                    idx,
                    &lock_sks[usize::from(idx)],
                )
            })
            .collect();
        let qc = CommitQc::from_receipts(&lock_pubs, &receipts).unwrap();
        AnchorLockSlotView {
            state: WireSlotStateTag::Finalized,
            branch_allowance,
            entry_a: entry,
            entry_b: None,
            commit_qc: Some(qc),
        }
    }

    #[test]
    fn hop_entries_verify_with_humoco_proto_and_rotate_past_255() {
        let id = test_identity("hmnn_anchor_rot");
        let (lock_sks, roster) = test_roster_n7();
        let q = select_grid_retain_until_quarter(NOW_2026).unwrap();
        assert_eq!(q, encode_quarter(2028, 4).unwrap());

        let params =
            build_state_anchor_params(&id.signing_key, roster.network_id, 0, 0, q).unwrap();
        let anchor_id = params.anchor_id();
        let s0 = WalletSeal::create_initial(&id.user_id, &id, &get_hash("s0"), "dev-a").unwrap();
        let p0 = payload_from_seal(&s0, "dev-a", false, None);
        let e0 = build_genesis_state_anchor_entry(&id, &params, 0, 0, &p0).unwrap();
        e0.verify_entry(&anchor_id, &params.creator_root_pub, 0, None)
            .expect("depth 0 entry must satisfy humoco_proto::LockEntry::verify_entry");

        let s1 = s0.update(&id, &get_hash("s1"), "dev-a").unwrap();
        let p1 = payload_from_seal(&s1, "dev-a", false, None);
        let e1 = build_next_state_anchor_entry(&id, &params, 0, 0, 0, &p1).unwrap();
        e1.verify_entry(&anchor_id, &params.creator_root_pub, 0, Some(&e0))
            .expect("depth 1 linear hop must verify cleanly");

        let active_240 = ActiveHmnnStateAnchor {
            params: params.clone(),
            seal_epoch: 0,
            chain_gen: 0,
            last_confirmed_depth: Some(240),
            last_confirmed_seal_hash: Some(s1.compute_hash().unwrap()),
            last_commit_qc: None,
        };
        assert!(should_pre_allocate_next_anchor(&active_240, NOW_2026));

        let next_ptr = NextAnchorPointer {
            next_network_id: [0x99; 32],
            next_epoch: 0,
            next_gen: 1,
            next_retain_until_quarter: q,
        };
        let p_baton = payload_from_seal(&s1, "dev-a", false, Some(next_ptr.clone()));
        let e_baton = build_next_state_anchor_entry(&id, &params, 0, 0, 1, &p_baton).unwrap();
        let view_baton = make_finalized_view(&lock_sks, &roster, e_baton, 253);
        let local_rec = LocalSealRecord {
            seal: s0,
            sync_status: SyncStatus::PendingUpload,
            lock_reason: None,
            recent_seals: vec![],
            pinned_backup_hashes: vec![],
            pending_clock_advance: None,
        };
        let out = verify_and_classify_anchor_response(
            &id,
            &local_rec,
            "dev-a",
            &active_240,
            &[view_baton],
            &roster,
            NOW_2026,
        )
        .unwrap();
        assert_eq!(out, HmnnStateAnchorOutcome::FollowRotation(next_ptr));
    }

    #[test]
    fn expired_anchor_with_empty_notary_fails_closed() {
        let id = test_identity("hmnn_anchor_exp");
        let (_lock_sks, roster) = test_roster_n7();
        let q_old = encode_quarter(2023, 4).unwrap();
        let params =
            build_state_anchor_params(&id.signing_key, roster.network_id, 0, 0, q_old).unwrap();
        let s0 = WalletSeal::create_initial(&id.user_id, &id, &get_hash("s0"), "dev-a").unwrap();
        let active = ActiveHmnnStateAnchor {
            params,
            seal_epoch: 0,
            chain_gen: 0,
            last_confirmed_depth: Some(5),
            last_confirmed_seal_hash: Some(s0.compute_hash().unwrap()),
            last_commit_qc: None,
        };
        let rec = LocalSealRecord {
            seal: s0,
            sync_status: SyncStatus::Synced,
            lock_reason: None,
            recent_seals: vec![],
            pinned_backup_hashes: vec![],
            pending_clock_advance: None,
        };
        let out = verify_and_classify_anchor_response(
            &id,
            &rec,
            "dev-a",
            &active,
            &[],
            &roster,
            NOW_2026,
        )
        .unwrap();
        assert_eq!(
            out,
            HmnnStateAnchorOutcome::AnchorExpiredNeedsReconciliation
        );
    }

    #[test]
    fn classifies_handover_clone_and_same_device_stale_backup() {
        let id = test_identity("hmnn_anchor_cls");
        let (lock_sks, roster) = test_roster_n7();
        let q = select_grid_retain_until_quarter(NOW_2026).unwrap();
        let params =
            build_state_anchor_params(&id.signing_key, roster.network_id, 0, 0, q).unwrap();
        let s0 = WalletSeal::create_initial(&id.user_id, &id, &get_hash("s0"), "dev-a").unwrap();
        let s1_a = s0.update(&id, &get_hash("s1"), "dev-a").unwrap();
        let s1_b = s0.update(&id, &get_hash("s1b"), "dev-b").unwrap();
        let s_handover =
            WalletSeal::recover_epoch(Some(&s0), &id.user_id, &id, &get_hash("h1"), "dev-b")
                .unwrap();
        let local_rec = LocalSealRecord {
            seal: s0.clone(),
            sync_status: SyncStatus::Synced,
            lock_reason: None,
            recent_seals: vec![],
            pinned_backup_hashes: vec![],
            pending_clock_advance: None,
        };
        let active = ActiveHmnnStateAnchor {
            params: params.clone(),
            seal_epoch: 0,
            chain_gen: 0,
            last_confirmed_depth: Some(0),
            last_confirmed_seal_hash: Some(s0.compute_hash().unwrap()),
            last_commit_qc: None,
        };

        // Same device, depth 1 -> StaleLocalBackup
        let e_stale = build_next_state_anchor_entry(
            &id,
            &params,
            0,
            0,
            0,
            &payload_from_seal(&s1_a, "dev-a", false, None),
        )
        .unwrap();
        assert_eq!(
            verify_and_classify_anchor_response(
                &id,
                &local_rec,
                "dev-a",
                &active,
                &[make_finalized_view(&lock_sks, &roster, e_stale, 254)],
                &roster,
                NOW_2026,
            )
            .unwrap(),
            HmnnStateAnchorOutcome::StaleLocalBackup {
                remote_epoch: 0,
                remote_tx_nonce: 1,
                remote_depth: 1,
            }
        );

        // Same epoch, different device -> ConcurrentCloneDetected
        let e_clone = build_next_state_anchor_entry(
            &id,
            &params,
            0,
            0,
            0,
            &payload_from_seal(&s1_b, "dev-b", false, None),
        )
        .unwrap();
        assert_eq!(
            verify_and_classify_anchor_response(
                &id,
                &local_rec,
                "dev-a",
                &active,
                &[make_finalized_view(&lock_sks, &roster, e_clone, 254)],
                &roster,
                NOW_2026,
            )
            .unwrap(),
            HmnnStateAnchorOutcome::ConcurrentCloneDetected
        );

        // Higher epoch, different device -> SupersededByHandover
        let e_ho = build_next_state_anchor_entry(
            &id,
            &params,
            0,
            0,
            0,
            &payload_from_seal(&s_handover, "dev-b", false, None),
        )
        .unwrap();
        assert_eq!(
            verify_and_classify_anchor_response(
                &id,
                &local_rec,
                "dev-a",
                &active,
                &[make_finalized_view(&lock_sks, &roster, e_ho, 254)],
                &roster,
                NOW_2026,
            )
            .unwrap(),
            HmnnStateAnchorOutcome::SupersededByHandover {
                target_epoch: 1,
                is_seed_recovery: false,
            }
        );
    }

    #[test]
    fn same_depth_higher_local_tx_nonce_is_local_is_newer_while_same_nonce_hash_mismatch_is_fork() {
        let id = test_identity("hmnn_anchor_same_depth");
        let (lock_sks, roster) = test_roster_n7();
        let q = select_grid_retain_until_quarter(NOW_2026).unwrap();
        let params =
            build_state_anchor_params(&id.signing_key, roster.network_id, 0, 0, q).unwrap();
        let s0 = WalletSeal::create_initial(&id.user_id, &id, &get_hash("s0"), "dev-a").unwrap();
        let s1 = s0.update(&id, &get_hash("s1"), "dev-a").unwrap();
        let s1_fork = s0.update(&id, &get_hash("s1-fork"), "dev-a").unwrap();

        let active = ActiveHmnnStateAnchor {
            params: params.clone(),
            seal_epoch: 0,
            chain_gen: 0,
            last_confirmed_depth: Some(0),
            last_confirmed_seal_hash: Some(s0.compute_hash().unwrap()),
            last_commit_qc: None,
        };
        let remote_depth0 = build_genesis_state_anchor_entry(
            &id,
            &params,
            0,
            0,
            &payload_from_seal(&s0, "dev-a", false, None),
        )
        .unwrap();
        let local_newer_rec = LocalSealRecord {
            seal: s1.clone(),
            sync_status: SyncStatus::Synced,
            lock_reason: None,
            recent_seals: vec![],
            pinned_backup_hashes: vec![],
            pending_clock_advance: None,
        };
        assert_eq!(
            verify_and_classify_anchor_response(
                &id,
                &local_newer_rec,
                "dev-a",
                &active,
                &[make_finalized_view(&lock_sks, &roster, remote_depth0, 255)],
                &roster,
                NOW_2026,
            )
            .unwrap(),
            HmnnStateAnchorOutcome::LocalIsNewer {
                highest_depth: Some(0),
            }
        );

        let remote_fork_same_nonce = build_genesis_state_anchor_entry(
            &id,
            &params,
            0,
            0,
            &payload_from_seal(&s1_fork, "dev-a", false, None),
        )
        .unwrap();
        assert_eq!(
            verify_and_classify_anchor_response(
                &id,
                &local_newer_rec,
                "dev-a",
                &active,
                &[make_finalized_view(
                    &lock_sks,
                    &roster,
                    remote_fork_same_nonce,
                    255,
                )],
                &roster,
                NOW_2026,
            )
            .unwrap(),
            HmnnStateAnchorOutcome::ForkDetected
        );
    }

    #[test]
    fn p4_wallet_f3_rejects_expired_roster_and_forged_conflict_without_entry_b() {
        let id = test_identity("hmnn_anchor_f3");
        let (lock_sks, roster) = test_roster_n7();
        let q = select_grid_retain_until_quarter(NOW_2026).unwrap();
        let params =
            build_state_anchor_params(&id.signing_key, roster.network_id, 0, 0, q).unwrap();
        let s0 = WalletSeal::create_initial(&id.user_id, &id, &get_hash("s0"), "dev-a").unwrap();
        let active = ActiveHmnnStateAnchor {
            params: params.clone(),
            seal_epoch: 0,
            chain_gen: 0,
            last_confirmed_depth: Some(0),
            last_confirmed_seal_hash: Some(s0.compute_hash().unwrap()),
            last_commit_qc: None,
        };
        let rec = LocalSealRecord {
            seal: s0.clone(),
            sync_status: SyncStatus::Synced,
            lock_reason: None,
            recent_seals: vec![],
            pinned_backup_hashes: vec![],
            pending_clock_advance: None,
        };
        let e0 = build_genesis_state_anchor_entry(
            &id,
            &params,
            0,
            0,
            &payload_from_seal(&s0, "dev-a", false, None),
        )
        .unwrap();

        // Expired roster rejected
        let expired_err = verify_and_classify_anchor_response(
            &id,
            &rec,
            "dev-a",
            &active,
            &[make_finalized_view(&lock_sks, &roster, e0.clone(), 255)],
            &roster,
            roster.roster_valid_until,
        )
        .unwrap_err();
        assert!(matches!(
            expired_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("roster expired")
        ));

        // Conflict missing entry_b rejected
        let conflict_missing_b = AnchorLockSlotView {
            state: WireSlotStateTag::Conflict,
            branch_allowance: 255,
            entry_a: e0.clone(),
            entry_b: None,
            commit_qc: None,
        };
        let missing_b_err = verify_and_classify_anchor_response(
            &id,
            &rec,
            "dev-a",
            &active,
            &[conflict_missing_b],
            &roster,
            NOW_2026,
        )
        .unwrap_err();
        assert!(matches!(
            missing_b_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("missing entry_b")
        ));

        // Conflict with identical entry_a/entry_b hash rejected
        let conflict_same_hash = AnchorLockSlotView {
            state: WireSlotStateTag::Conflict,
            branch_allowance: 255,
            entry_a: e0.clone(),
            entry_b: Some(e0),
            commit_qc: None,
        };
        let same_hash_err = verify_and_classify_anchor_response(
            &id,
            &rec,
            "dev-a",
            &active,
            &[conflict_same_hash],
            &roster,
            NOW_2026,
        )
        .unwrap_err();
        assert!(matches!(
            same_hash_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("distinct entry_hash")
        ));
    }

    #[test]
    fn test_finalized_verifies_entry_signature_and_multi_epoch_rosters() {
        let id = test_identity("finalized_multi_epoch");
        let (lock_sks0, mut r0) = test_roster_n7();
        let q = select_grid_retain_until_quarter(NOW_2026).unwrap();
        let params = build_state_anchor_params(&id.signing_key, r0.network_id, 0, 0, q).unwrap();
        let s0 = WalletSeal::create_initial(&id.user_id, &id, &get_hash("s0"), "dev-a").unwrap();
        let p0 = payload_from_seal(&s0, "dev-a", false, None);
        let e0 = build_genesis_state_anchor_entry(&id, &params, 0, 0, &p0).unwrap();
        let s1 = s0.update(&id, &get_hash("s1"), "dev-a").unwrap();
        let p1 = payload_from_seal(&s1, "dev-a", false, None);
        let e1 = build_next_state_anchor_entry(&id, &params, 0, 0, 0, &p1).unwrap();
        let active = ActiveHmnnStateAnchor {
            params,
            seal_epoch: 0,
            chain_gen: 0,
            last_confirmed_depth: Some(1),
            last_confirmed_seal_hash: Some(s1.compute_hash().unwrap()),
            last_commit_qc: None,
        };
        let rec = LocalSealRecord {
            seal: s1,
            sync_status: SyncStatus::PendingUpload,
            lock_reason: None,
            recent_seals: vec![],
            pinned_backup_hashes: vec![],
            pending_clock_advance: None,
        };

        // Tampered causal_sig on Finalized entry_a (even with a matching QC) must be rejected
        let mut forged_e0 = e0.clone();
        forged_e0.causal_sig[0] ^= 0xFF;
        let forged_view = make_finalized_view(&lock_sks0, &r0, forged_e0, 255);
        let sig_err = verify_and_classify_anchor_response(
            &id,
            &rec,
            "dev-a",
            &active,
            &[forged_view],
            &r0,
            NOW_2026,
        )
        .unwrap_err();
        assert!(matches!(
            sig_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("causal_sig")
        ));

        // Multi-epoch: hop 0 finalized in epoch 0 (expired roster), hop 1 finalized in epoch 1 (active tip roster)
        let view0 = make_finalized_view(&lock_sks0, &r0, e0, 255);
        let r0_hash = r0.roster_hash().unwrap();
        r0.roster_valid_until = NOW_2026 - 10;
        let mut r1 = r0.clone();
        r1.epoch_id = 1;
        r1.prev_roster_hash = r0_hash;
        r1.issued_at = NOW_2026 - 5;
        r1.roster_valid_until = NOW_2026 + 86_400;
        let lock_sks1: Vec<SigningKey> = (0..7)
            .map(|i| SigningKey::from_bytes(&[80 + i as u8; 32]))
            .collect();
        for (op, sk) in r1.operators.iter_mut().zip(lock_sks1.iter()) {
            op.lock_pub = sk.verifying_key().to_bytes();
        }
        let view1 = make_finalized_view(&lock_sks1, &r1, e1, 254);

        let out = verify_and_classify_anchor_response_with_rosters(
            &id,
            &rec,
            "dev-a",
            &active,
            &[view0, view1],
            &[r0, r1],
            NOW_2026,
        )
        .unwrap();
        assert_eq!(
            out,
            HmnnStateAnchorOutcome::Synchronized {
                highest_depth: Some(1)
            }
        );
    }
}
