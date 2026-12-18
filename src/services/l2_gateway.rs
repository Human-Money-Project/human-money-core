//! # `src/services/l2_gateway.rs`
//!
//! Stateless business logic for HuMoCo Layer-2 Sync Locks (`humoco-sync` Lock Channel).
//!
//! ## Protocol Architecture (`SPEC.md` §6.3–6.6):
//! - **Voucher-Pinned Committees:** Each anchored voucher carries an immutable `anchor_id`
//!   (`voucher.layer2_anchor`) matching `AnchorManifest::rev1_anchor_id()`.
//! - **Pro-Hop AEAD (`XChaCha20-Poly1305`):** Sensitive per-hop metadata (`l2_voucher_id`,
//!   SST V5 proof `(commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h)`, `privacy_guard_hash`,
//!   `encrypted_timestamp`, `created_at_ms`, `deletable_at_ms`, `layer2_signature`) is encrypted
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
    LockReceipt, LockReceiptKind, NominatedBy, QuorumCertificate, ServerEntry,
    compute_root_mig_auth_digest, derive_anchor_mig_seed, derive_bucket, derive_hop_aead_aad,
    derive_hop_aead_key, derive_hop_aead_nonce, derive_slot, required_lock_pow_bits,
    retention_covers, solve_lock_pow, verify_lock_pow, verify_root_mig_auth,
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};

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
    if manifest.issued_at_ms > max_allowed_ms {
        return Err(invalid_l2(
            "incoming AnchorManifest issued_at_ms is too far in the future",
        ));
    }
    for cert in &manifest.migration_chain {
        if cert.proposal.proposed_at > max_allowed_secs_u64 {
            return Err(invalid_l2(
                "incoming AnchorManifest migration_chain proposed_at is too far in the future",
            ));
        }
    }
    if manifest.revision > 1
        && manifest
            .migration_chain
            .first()
            .and_then(|c| c.genesis_manifest.as_deref())
            .is_some_and(|g| g.issued_at_ms > max_allowed_ms)
    {
        return Err(invalid_l2(
            "incoming AnchorManifest genesis issued_at_ms is too far in the future",
        ));
    }
    Ok(())
}

/// Pure external `AnchorManifest` gatekeeper enforcing:
/// (a) `verify_anchor_id(anchor_id)` (returning `ChainVerificationReport`),
/// (b) `verify_incoming_manifest_not_future(manifest)`,
/// (d) `voucher.layer2_anchor == Some(*anchor_id)` and `verify_voucher_l2_retention_coverage` when `voucher` is `Some`.
pub(crate) fn validate_external_manifest(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    voucher: Option<&Voucher>,
) -> Result<humoco_proto::ChainVerificationReport, VoucherCoreError> {
    let report = manifest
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
    Ok(report)
}

/// Decoded 321-byte Pro-Hop AEAD plaintext payload (`SPEC.md` §6.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HopPlaintextPayload {
    pub is_genesis: bool,
    pub non_redeemable_test_voucher: bool,
    pub l2_voucher_id: [u8; 32],
    pub commitment_c: [u8; 32],
    pub trap_p: [u8; 32],
    pub sigma_c: [u8; 32],
    pub sigma_z_x: [u8; 32],
    pub sigma_z_h: [u8; 32],
    pub privacy_guard_hash: Option<[u8; 32]>,
    pub encrypted_timestamp: u128,
    pub created_at_ms: u64,
    pub deletable_at_ms: Option<u64>,
    pub layer2_signature: [u8; 64],
}

impl HopPlaintextPayload {
    /// Encodes this payload into the exact canonical 321-byte plaintext buffer (`SPEC.md` §6.4).
    pub fn to_bytes(&self) -> Result<[u8; HOP_PLAINTEXT_LEN], VoucherCoreError> {
        let all_zero_proof = self.commitment_c == [0u8; 32]
            && self.trap_p == [0u8; 32]
            && self.sigma_c == [0u8; 32]
            && self.sigma_z_x == [0u8; 32]
            && self.sigma_z_h == [0u8; 32];
        let any_zero_proof = self.commitment_c == [0u8; 32]
            || self.trap_p == [0u8; 32]
            || self.sigma_c == [0u8; 32]
            || self.sigma_z_x == [0u8; 32]
            || self.sigma_z_h == [0u8; 32];
        if self.is_genesis && !all_zero_proof {
            return Err(invalid_l2(
                "genesis hop plaintext must carry zero SST V5 proof",
            ));
        }
        if !self.is_genesis && any_zero_proof {
            return Err(invalid_l2(
                "non-genesis hop plaintext must carry non-zero SST V5 proof components",
            ));
        }
        if self.privacy_guard_hash == Some([0u8; 32]) {
            return Err(invalid_l2("privacy_guard_hash cannot be zero when flagged"));
        }
        if self.deletable_at_ms == Some(0) {
            return Err(invalid_l2("deletable_at_ms cannot be zero when Some"));
        }
        if !self.is_genesis && self.deletable_at_ms.is_some() {
            return Err(invalid_l2(
                "non-genesis hop plaintext must not carry deletable_at_ms",
            ));
        }
        let mut flags: u8 = 0;
        if self.is_genesis {
            flags |= 0x01;
        }
        if self.privacy_guard_hash.is_some() {
            flags |= 0x02;
        }
        if self.non_redeemable_test_voucher {
            flags |= 0x04;
        }

        let mut buf = [0u8; HOP_PLAINTEXT_LEN];
        buf[0] = flags;
        buf[1..33].copy_from_slice(&self.l2_voucher_id);
        buf[33..65].copy_from_slice(&self.commitment_c);
        buf[65..97].copy_from_slice(&self.trap_p);
        buf[97..129].copy_from_slice(&self.sigma_c);
        buf[129..161].copy_from_slice(&self.sigma_z_x);
        buf[161..193].copy_from_slice(&self.sigma_z_h);
        if let Some(pg) = self.privacy_guard_hash {
            buf[193..225].copy_from_slice(&pg);
        }
        buf[225..241].copy_from_slice(&self.encrypted_timestamp.to_le_bytes());
        buf[241..249].copy_from_slice(&self.created_at_ms.to_le_bytes());
        buf[249..257].copy_from_slice(&self.deletable_at_ms.unwrap_or(0).to_le_bytes());
        buf[257..321].copy_from_slice(&self.layer2_signature);
        Ok(buf)
    }

    /// Strictly decodes a 321-byte plaintext buffer and rejects unknown flag bits or zero padding errors.
    pub fn from_bytes(buf: &[u8]) -> Result<Self, VoucherCoreError> {
        if buf.len() != HOP_PLAINTEXT_LEN {
            return Err(invalid_l2("hop plaintext length must be 321 bytes"));
        }
        let flags = buf[0];
        if (flags & !0x07) != 0 {
            return Err(invalid_l2("hop plaintext carries unknown flag bits"));
        }
        let is_genesis = (flags & 0x01) != 0;
        let has_privacy_guard = (flags & 0x02) != 0;
        let non_redeemable_test_voucher = (flags & 0x04) != 0;

        let mut l2_voucher_id = [0u8; 32];
        l2_voucher_id.copy_from_slice(&buf[1..33]);

        let mut commitment_c = [0u8; 32];
        commitment_c.copy_from_slice(&buf[33..65]);
        let mut trap_p = [0u8; 32];
        trap_p.copy_from_slice(&buf[65..97]);
        let mut sigma_c = [0u8; 32];
        sigma_c.copy_from_slice(&buf[97..129]);
        let mut sigma_z_x = [0u8; 32];
        sigma_z_x.copy_from_slice(&buf[129..161]);
        let mut sigma_z_h = [0u8; 32];
        sigma_z_h.copy_from_slice(&buf[161..193]);

        let all_zero_proof = commitment_c == [0u8; 32]
            && trap_p == [0u8; 32]
            && sigma_c == [0u8; 32]
            && sigma_z_x == [0u8; 32]
            && sigma_z_h == [0u8; 32];
        let any_zero_proof = commitment_c == [0u8; 32]
            || trap_p == [0u8; 32]
            || sigma_c == [0u8; 32]
            || sigma_z_x == [0u8; 32]
            || sigma_z_h == [0u8; 32];
        if is_genesis && !all_zero_proof {
            return Err(invalid_l2(
                "genesis hop plaintext has non-zero SST V5 proof",
            ));
        }
        if !is_genesis && any_zero_proof {
            return Err(invalid_l2(
                "spend hop plaintext missing non-zero SST V5 proof components",
            ));
        }

        let mut pg_raw = [0u8; 32];
        pg_raw.copy_from_slice(&buf[193..225]);
        let privacy_guard_hash = if has_privacy_guard {
            if pg_raw == [0u8; 32] {
                return Err(invalid_l2(
                    "has_privacy_guard flag set with zero privacy_guard_hash",
                ));
            }
            Some(pg_raw)
        } else {
            if pg_raw != [0u8; 32] {
                return Err(invalid_l2(
                    "privacy_guard_hash non-zero when has_privacy_guard == 0",
                ));
            }
            None
        };

        let encrypted_timestamp = u128::from_le_bytes(
            buf[225..241]
                .try_into()
                .map_err(|_| invalid_l2("encrypted_timestamp slice"))?,
        );
        let created_at_ms = u64::from_le_bytes(
            buf[241..249]
                .try_into()
                .map_err(|_| invalid_l2("created_at_ms slice"))?,
        );
        let deletable_at_raw = u64::from_le_bytes(
            buf[249..257]
                .try_into()
                .map_err(|_| invalid_l2("deletable_at_ms slice"))?,
        );
        let deletable_at_ms = if deletable_at_raw == 0 {
            None
        } else {
            if !is_genesis {
                return Err(invalid_l2(
                    "non-genesis hop plaintext must not carry deletable_at_ms",
                ));
            }
            Some(deletable_at_raw)
        };
        let mut layer2_signature = [0u8; 64];
        layer2_signature.copy_from_slice(&buf[257..321]);

        Ok(Self {
            is_genesis,
            non_redeemable_test_voucher,
            l2_voucher_id,
            commitment_c,
            trap_p,
            sigma_c,
            sigma_z_x,
            sigma_z_h,
            privacy_guard_hash,
            encrypted_timestamp,
            created_at_ms,
            deletable_at_ms,
            layer2_signature,
        })
    }
}

/// Evaluates whether an HTTP status code indicates a successful transport write response.
pub fn is_l2_success_http_status(status_code: u16) -> bool {
    matches!(status_code, 200 | 201)
}

/// Calculates the canonical 32-byte lowercase-hex `layer2_voucher_id` from a genesis `init` tx.
pub fn calculate_layer2_voucher_id(transaction: &Transaction) -> Result<String, VoucherCoreError> {
    if transaction.t_type != "init" {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::OnlyInitTransactionsAllowed,
        ));
    }

    let t_id = crypto::decode_bs58_fixed::<32>(&transaction.t_id, "t_id")?;
    let sender_pub = match &transaction.sender_ephemeral_pub {
        Some(s) => crypto::decode_bs58_fixed::<32>(s, "sender_pub")?,
        None => {
            return Err(crate::Error::Validation(
                crate::error::ValidationError::InvalidTransaction(
                    "Missing sender_ephemeral_pub in init transaction".to_string(),
                ),
            ));
        }
    };
    let receiver_hash = transaction
        .receiver_ephemeral_pub_hash
        .as_deref()
        .map(|h| crypto::decode_bs58_fixed::<32>(h, "receiver_hash"))
        .transpose()?;

    let mut hasher = Sha256::new();
    hasher.update(t_id);
    hasher.update(sender_pub);
    if let Some(r) = receiver_hash {
        hasher.update(r);
    }
    if let Some(v) = &transaction.deletable_at {
        hasher.update(v.as_bytes());
    }

    Ok(hex::encode(hasher.finalize()))
}

/// Canonical commitment of a transaction's `privacy_guard` bound into the V5 payload digest.
pub fn privacy_guard_commitment(privacy_guard: Option<&str>) -> String {
    match privacy_guard {
        Some(guard) if !guard.is_empty() => crypto::get_hash(guard.as_bytes()),
        _ => String::new(),
    }
}

/// Inner canonical V5 digest for `HMC_TX_AUTH_V5` signatures across L1, Sync Locks, and Gossip.
#[allow(clippy::too_many_arguments)]
pub fn calculate_l2_payload_hash_raw(
    layer2_voucher_id: &str,
    challenge_ds_tag: &str,
    t_id_bytes: &[u8; 32],
    sender_pub_bytes: &[u8; 32],
    commitment_c_str: &str,
    trap_p_str: &str,
    sigma_c_str: &str,
    sigma_z_x_str: &str,
    sigma_z_h_str: &str,
    encrypted_timestamp: u128,
    created_at_ms: u64,
    deletable_at: Option<&str>,
    privacy_guard_commitment: &str,
    non_redeemable_test_voucher: bool,
) -> [u8; 32] {
    let domain = if non_redeemable_test_voucher {
        HMC_TX_AUTH_V5_TEST_DOMAIN
    } else {
        HMC_TX_AUTH_V5_DOMAIN
    };
    crypto::get_raw_hash_from_slices(&[
        domain,
        layer2_voucher_id.as_bytes(),
        challenge_ds_tag.as_bytes(),
        t_id_bytes,
        sender_pub_bytes,
        commitment_c_str.as_bytes(),
        trap_p_str.as_bytes(),
        sigma_c_str.as_bytes(),
        sigma_z_x_str.as_bytes(),
        sigma_z_h_str.as_bytes(),
        &encrypted_timestamp.to_le_bytes(),
        &created_at_ms.to_le_bytes(),
        deletable_at.unwrap_or("").as_bytes(),
        privacy_guard_commitment.as_bytes(),
    ])
}

/// Derives the Base58 challenge/slot `ds_tag` core for an L1 transaction (`init.t_id` or `tx.trap_data.ds_tag`).
pub fn derive_challenge_tag(tx: &Transaction) -> Result<String, VoucherCoreError> {
    if tx.t_type == "init" {
        Ok(tx.t_id.clone())
    } else {
        match &tx.trap_data {
            Some(td) => Ok(td.ds_tag.clone()),
            None => Err(VoucherCoreError::MissingTrapData),
        }
    }
}

/// Decodes the 32-byte raw `ds_tag` bytes for slot/AEAD derivation from a transaction.
pub fn derive_challenge_tag_bytes(tx: &Transaction) -> Result<[u8; 32], VoucherCoreError> {
    let tag = derive_challenge_tag(tx)?;
    crypto::decode_bs58_fixed::<32>(&tag, "ds_tag")
}

/// Extracts `calculate_layer2_voucher_id` from a voucher's `init` transaction.
pub fn extract_layer2_voucher_id(voucher: &Voucher) -> Result<String, VoucherCoreError> {
    let init = voucher.transactions.first().ok_or(crate::Error::Wallet(
        crate::error::WalletError::MissingTransactions,
    ))?;
    calculate_layer2_voucher_id(init)
}

/// Extracts the 32-byte raw `l2_voucher_id` from a voucher's `init` transaction.
pub fn extract_layer2_voucher_id_bytes(voucher: &Voucher) -> Result<[u8; 32], VoucherCoreError> {
    let hex_id = extract_layer2_voucher_id(voucher)?;
    humoco_proto::types::decode_hex_fixed::<32>(&hex_id).map_err(invalid_l2)
}

/// Checks if a voucher can skip online spend locking (`N == 0` offline unspent genesis only).
pub fn can_skip_l2_spend_lock(voucher: &Voucher) -> bool {
    voucher.transactions.len() <= 1 && voucher.layer2_anchor.is_none()
}

/// Derives the unlinkable Ed25519 migration keypair (`creator_mig_sk` / `guarantor_mig_sk`)
/// for an anchor set using `HMAC-SHA256("HUMOCO_ANCHOR_MIG_SEED_V1:" || anchor_nonce)`.
pub fn derive_anchor_mig_signing_key(
    identity: &UserIdentity,
    anchor_nonce: &[u8],
) -> Result<SigningKey, VoucherCoreError> {
    let seed = derive_anchor_mig_seed(&identity.signing_key.to_bytes(), anchor_nonce)
        .map_err(invalid_l2)?;
    Ok(SigningKey::from_bytes(&seed))
}

/// Signs the offline `depth == 0` root migration authorization (`HUMOCO_ROOT_MIG_AUTH_V1`).
pub fn sign_root_mig_auth(
    creator_mig_sk: &SigningKey,
    anchor_id: &[u8; 32],
    root_slot: &[u8; 32],
    genesis_pubkey: &[u8; 32],
) -> [u8; 64] {
    let digest = compute_root_mig_auth_digest(anchor_id, root_slot, genesis_pubkey);
    creator_mig_sk.sign(&digest).to_bytes()
}

/// Extracts the 32-byte L1 `voucher_secret` (`init.prev_hash`, Base58) for Zero-Knowledge Pro-Hop AEAD keys (#2).
///
/// `init.prev_hash` never leaves Layer 1 in plaintext over the Sync Lock wire protocol, so mixing it
/// into `derive_hop_aead_key` ensures Sync servers cannot decrypt hop payloads even though they see
/// `anchor_id`, `ds_tag`, and `sender_pubkey`.
pub fn extract_hop_aead_secret(voucher: &Voucher) -> Result<[u8; 32], VoucherCoreError> {
    let init = voucher.transactions.first().ok_or(crate::Error::Wallet(
        crate::error::WalletError::MissingTransactions,
    ))?;
    crypto::decode_bs58_fixed::<32>(&init.prev_hash, "init.prev_hash")
}

/// Encrypts a 321-byte `HopPlaintextPayload` into the canonical 361-byte Pro-Hop AEAD blob (`SPEC.md` §6.4).
pub fn encrypt_hop_payload(
    anchor_id: &[u8; 32],
    voucher_secret: &[u8; 32],
    ds_tag: &[u8; 32],
    slot: &[u8; 32],
    child_lock: &[u8; 32],
    sender_pubkey: &[u8; 32],
    plaintext: &HopPlaintextPayload,
) -> Result<[u8; HOP_ENCRYPTED_PAYLOAD_LEN], VoucherCoreError> {
    let expected_slot = derive_slot(anchor_id, ds_tag);
    if *slot != expected_slot {
        return Err(invalid_l2(
            "slot does not match derive_slot(anchor_id, ds_tag)",
        ));
    }
    let pt = plaintext.to_bytes()?;
    let key = derive_hop_aead_key(anchor_id, voucher_secret, ds_tag, sender_pubkey);
    let nonce = derive_hop_aead_nonce(anchor_id, ds_tag, child_lock, &plaintext.layer2_signature);
    let aad = derive_hop_aead_aad(slot, child_lock, sender_pubkey);

    let cipher = XChaCha20Poly1305::new(&key.into());
    let ct = cipher
        .encrypt(
            &nonce.into(),
            Payload {
                msg: &pt,
                aad: &aad,
            },
        )
        .map_err(|_| invalid_l2("hop AEAD encryption failed"))?;
    if ct.len() != HOP_PLAINTEXT_LEN + 16 {
        return Err(invalid_l2("unexpected hop AEAD ciphertext length"));
    }

    let mut out = [0u8; HOP_ENCRYPTED_PAYLOAD_LEN];
    out[..24].copy_from_slice(&nonce);
    out[24..].copy_from_slice(&ct);
    Ok(out)
}

/// Decrypts and verifies deterministic nonce binding on a 701-byte `LockEntry::encrypted_payload` (`SPEC.md` §6.4).
pub fn decrypt_hop_payload(
    anchor_id: &[u8; 32],
    voucher_secret: &[u8; 32],
    ds_tag: &[u8; 32],
    entry: &LockEntry,
) -> Result<HopPlaintextPayload, VoucherCoreError> {
    if entry.slot != derive_slot(anchor_id, ds_tag) {
        return Err(invalid_l2(
            "LockEntry slot mismatch for anchor_id and ds_tag",
        ));
    }
    let key = derive_hop_aead_key(anchor_id, voucher_secret, ds_tag, &entry.sender_pubkey);
    let aad = derive_hop_aead_aad(&entry.slot, &entry.child_lock, &entry.sender_pubkey);
    let nonce: [u8; 24] = entry.encrypted_payload[..24]
        .try_into()
        .map_err(|_| invalid_l2("AEAD nonce slice"))?;
    let ct = &entry.encrypted_payload[24..];

    let cipher = XChaCha20Poly1305::new(&key.into());
    let pt_bytes = cipher
        .decrypt(&nonce.into(), Payload { msg: ct, aad: &aad })
        .map_err(|_| invalid_l2("hop AEAD decryption or authentication failed"))?;
    let pt = HopPlaintextPayload::from_bytes(&pt_bytes)?;

    let expected_nonce =
        derive_hop_aead_nonce(anchor_id, ds_tag, &entry.child_lock, &pt.layer2_signature);
    if nonce != expected_nonce {
        return Err(invalid_l2(
            "hop AEAD nonce violates deterministic derivation invariant",
        ));
    }
    if pt.is_genesis != (entry.depth == 0) {
        return Err(invalid_l2(
            "hop plaintext is_genesis flag mismatches LockEntry depth",
        ));
    }
    Ok(pt)
}

/// Deterministically encrypts hop `tx_index`'s 361-byte AEAD payload strictly from the L1
/// `voucher` deed and `anchor_id` (used both when signing B1 `CausalOutputProof` and when
/// constructing `LockEntry` wire records).
pub fn encrypt_hop_payload_for_tx(
    voucher: &Voucher,
    tx_index: usize,
    anchor_id: &[u8; 32],
) -> Result<[u8; HOP_ENCRYPTED_PAYLOAD_LEN], VoucherCoreError> {
    let tx = voucher
        .transactions
        .get(tx_index)
        .ok_or_else(|| invalid_l2("hop transaction index out of range"))?;
    let ds_tag = derive_challenge_tag_bytes(tx)?;
    let slot = derive_slot(anchor_id, &ds_tag);
    let child_lock = crypto::decode_bs58_fixed::<32>(&tx.t_id, "tx.t_id")?;
    let sender_pubkey = crypto::decode_bs58_fixed::<32>(
        tx.sender_ephemeral_pub
            .as_deref()
            .ok_or_else(|| invalid_l2("hop transaction missing sender_ephemeral_pub"))?,
        "sender_ephemeral_pub",
    )?;
    let is_genesis = tx.t_type == "init";
    let voucher_secret = extract_hop_aead_secret(voucher)?;
    let l2_voucher_id = extract_layer2_voucher_id_bytes(voucher)?;

    let (commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h) = match &tx.trap_data {
        Some(td) => (
            crypto::decode_bs58_fixed::<32>(&td.commitment_c, "commitment_c")?,
            crypto::decode_bs58_fixed::<32>(&td.trap_p, "trap_p")?,
            crypto::decode_bs58_fixed::<32>(&td.sigma_c, "sigma_c")?,
            crypto::decode_bs58_fixed::<32>(&td.sigma_z_x, "sigma_z_x")?,
            crypto::decode_bs58_fixed::<32>(&td.sigma_z_h, "sigma_z_h")?,
        ),
        None => ([0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32]),
    };

    let pg_commit = privacy_guard_commitment(tx.privacy_guard.as_deref());
    let privacy_guard_hash = if pg_commit.is_empty() {
        None
    } else {
        Some(crypto::decode_bs58_fixed::<32>(
            &pg_commit,
            "privacy_guard_hash",
        )?)
    };

    let encrypted_timestamp = crate::services::conflict_manager::encrypt_transaction_timestamp(tx)?;
    let created_at_ms = crate::services::utils::parse_timestamp_ms(&tx.t_time)?;
    let deletable_at_ms = if is_genesis {
        tx.deletable_at
            .as_deref()
            .map(crate::services::utils::parse_timestamp_ms)
            .transpose()?
    } else {
        None
    };

    let layer2_sig_str = tx.layer2_signature.as_deref().ok_or(crate::Error::Wallet(
        crate::error::WalletError::MissingLayer2Signature,
    ))?;
    let layer2_signature = crypto::decode_bs58_fixed::<64>(layer2_sig_str, "layer2_signature")?;

    let plaintext = HopPlaintextPayload {
        is_genesis,
        non_redeemable_test_voucher: voucher.non_redeemable_test_voucher,
        l2_voucher_id,
        commitment_c,
        trap_p,
        sigma_c,
        sigma_z_x,
        sigma_z_h,
        privacy_guard_hash,
        encrypted_timestamp,
        created_at_ms,
        deletable_at_ms,
        layer2_signature,
    };

    encrypt_hop_payload(
        anchor_id,
        &voucher_secret,
        &ds_tag,
        &slot,
        &child_lock,
        &sender_pubkey,
        &plaintext,
    )
}

/// Deterministic Law-2 expected lock tuple for one hop in a voucher's `0..=k` chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpectedHopLock {
    pub slot: [u8; 32],
    pub child_lock: [u8; 32],
    pub expected_entry_hash: [u8; 32],
}

/// Converts verified `ExpectedHopLock` tuples into `l2_finalized_hops` storage entries.
pub fn expected_hops_to_finalized_map(
    expected_hops: &[ExpectedHopLock],
) -> BTreeMap<String, crate::models::profile::FinalizedHopEntry> {
    expected_hops
        .iter()
        .map(|h| {
            (
                hex::encode(h.slot),
                crate::models::profile::FinalizedHopEntry {
                    child_lock: hex::encode(h.child_lock),
                    entry_hash: hex::encode(h.expected_entry_hash),
                },
            )
        })
        .collect()
}

/// Builds a `LockEntry` with `pow_nonce = 0` (zero PoW cost) and returns its canonical
/// `ExpectedHopLock` `(slot, child_lock, expected_entry_hash)` for hop `tx_index`.
pub fn compute_expected_hop_lock(
    voucher: &Voucher,
    tx_index: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
) -> Result<ExpectedHopLock, VoucherCoreError> {
    let entry = build_hop_lock_entry_inner(voucher, tx_index, outputs, root_mig_sig, None)?;
    let expected_entry_hash = entry.entry_hash().map_err(invalid_l2)?;
    Ok(ExpectedHopLock {
        slot: entry.slot,
        child_lock: entry.child_lock,
        expected_entry_hash,
    })
}

/// Computes canonical `ExpectedHopLock` tuples for EVERY hop `0..=k` of an L2-anchored `Voucher`
/// without solving PoW (`entry_hash` excludes `pow_nonce`).
pub fn compute_voucher_expected_hop_locks(
    voucher: &Voucher,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
) -> Result<Vec<ExpectedHopLock>, VoucherCoreError> {
    if voucher.transactions.is_empty() {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ));
    }
    let mut expected = Vec::with_capacity(voucher.transactions.len());
    for idx in 0..voucher.transactions.len() {
        let rms = if idx == 0 { root_mig_sig } else { None };
        expected.push(compute_expected_hop_lock(voucher, idx, outputs, rms)?);
    }
    Ok(expected)
}

fn build_hop_lock_entry_inner(
    voucher: &Voucher,
    tx_index: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
    solve_pow_base_bits: Option<u32>,
) -> Result<LockEntry, VoucherCoreError> {
    let anchor_id = voucher
        .layer2_anchor
        .ok_or_else(|| invalid_l2("cannot build Sync Lock entry for offline N=0 voucher"))?;
    let tx = voucher
        .transactions
        .get(tx_index)
        .ok_or_else(|| invalid_l2("hop transaction index out of range"))?;

    let causal = outputs
        .get(&tx.t_id)
        .ok_or_else(|| invalid_l2(format!("missing CausalOutputProof for hop '{}'", tx.t_id)))?;
    crate::services::l2_causality::validate_output_proof(voucher, tx, causal)?;
    if causal.anchor_id != anchor_id {
        return Err(invalid_l2(
            "CausalOutputProof anchor_id mismatches voucher.layer2_anchor",
        ));
    }

    if causal.depth == 0 && root_mig_sig.is_none() {
        return Err(invalid_l2(
            "depth == 0 LockEntry requires creator root_mig_sig",
        ));
    }
    if causal.depth > 0 && root_mig_sig.is_some() {
        return Err(invalid_l2(
            "depth >= 1 LockEntry must not carry root_mig_sig",
        ));
    }

    let encrypted_payload = encrypt_hop_payload_for_tx(voucher, tx_index, &anchor_id)?;
    if humoco_proto::hash_encrypted_payload(&encrypted_payload) != causal.encrypted_payload_hash {
        return Err(invalid_l2(
            "CausalOutputProof encrypted_payload_hash mismatches deterministic hop payload",
        ));
    }

    let pow_nonce = match solve_pow_base_bits {
        Some(pow_base_bits) => {
            let req_bits = required_lock_pow_bits(pow_base_bits, causal.depth);
            solve_lock_pow(
                &causal.slot,
                &causal.child_lock,
                causal.depth,
                req_bits,
                0,
                MAX_CLIENT_POW_ITERS,
            )
            .ok_or_else(|| invalid_l2("failed to solve LockEntry proof-of-work within bound"))?
        }
        None => 0,
    };

    let entry = LockEntry {
        slot: causal.slot,
        parent_slot: causal.parent_slot,
        output_branch: causal.output_branch,
        depth: causal.depth,
        child_lock: causal.child_lock,
        sender_pubkey: causal.sender_pubkey,
        receiver_pubkey_hash: causal.receiver_pubkey_hash,
        change_pubkey_hash: causal.change_pubkey_hash,
        causal_sig: causal.causal_sig,
        root_mig_sig,
        encrypted_payload,
        pow_nonce,
    };
    let _ = entry.to_wire_bytes().map_err(invalid_l2)?;
    Ok(entry)
}

/// Builds a canonical 701-byte `LockEntry` for hop `tx_index` inside an L2-anchored `Voucher`.
pub fn build_hop_lock_entry(
    voucher: &Voucher,
    tx_index: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
    pow_base_bits: u32,
) -> Result<LockEntry, VoucherCoreError> {
    build_hop_lock_entry_inner(
        voucher,
        tx_index,
        outputs,
        root_mig_sig,
        Some(pow_base_bits),
    )
}

/// Builds an ordered Sync Lock batch for hops `first_unconfirmed_depth..=k` (`SPEC.md` §6.6).
/// Under Law 2 / B2, production callers ALWAYS start at hop `0` (`0..=k`) and chunk sequentially
/// in `<= 64`-entry waves via [`build_per_server_chunked_batch_requests`] or
/// [`build_chunked_committee_batch_requests`].
pub fn build_voucher_lock_batch(
    voucher: &Voucher,
    first_unconfirmed_depth: usize,
    outputs: &BTreeMap<String, CausalOutputProof>,
    root_mig_sig: Option<[u8; 64]>,
    pow_base_bits: u32,
) -> Result<Vec<LockEntry>, VoucherCoreError> {
    if voucher.transactions.is_empty() {
        return Err(crate::Error::Wallet(
            crate::error::WalletError::MissingTransactions,
        ));
    }
    if first_unconfirmed_depth >= voucher.transactions.len() {
        return Err(invalid_l2(
            "first_unconfirmed_depth exceeds transaction chain length",
        ));
    }
    let mut entries = Vec::with_capacity(voucher.transactions.len() - first_unconfirmed_depth);
    for idx in first_unconfirmed_depth..voucher.transactions.len() {
        let rms = if idx == 0 { root_mig_sig } else { None };
        entries.push(build_hop_lock_entry(
            voucher,
            idx,
            outputs,
            rms,
            pow_base_bits,
        )?);
    }
    Ok(entries)
}

/// Validates and merges distinct `FirstWrite` server receipts into `target` `QuorumCertificate`s
/// per `(slot, child_lock, manifest_revision)` up to `committee.members.len()`.
/// Promotes any group reaching `>= committee.threshold` into a verified `QuorumCertificate`
/// (capped at `max_certs`).
pub fn merge_quorum_certificates(
    target: &mut Vec<QuorumCertificate>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
) -> Result<bool, VoucherCoreError> {
    merge_quorum_certificates_inner(
        target,
        incoming_receipts,
        manifest,
        anchor_id,
        allowed_slots,
        max_certs,
        true,
    )
}

/// Merges receipts already verified as part of `QuorumCertificate::verify_for_manifest`,
/// avoiding redundant Ed25519 verifications across callers.
pub(crate) fn merge_preverified_quorum_certificates(
    target: &mut Vec<QuorumCertificate>,
    incoming_qcs: &[QuorumCertificate],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
) -> Result<bool, VoucherCoreError> {
    let mut receipts_to_merge: Vec<LockReceipt> = Vec::new();
    for qc in incoming_qcs {
        if let Some(slots) = allowed_slots
            && !slots.contains(&qc.slot)
        {
            continue;
        }
        receipts_to_merge.extend(qc.receipts.iter().cloned());
    }
    if receipts_to_merge.is_empty() {
        return Ok(false);
    }
    merge_quorum_certificates_inner(
        target,
        &receipts_to_merge,
        manifest,
        anchor_id,
        allowed_slots,
        max_certs,
        false,
    )
}

fn merge_quorum_certificates_inner(
    target: &mut Vec<QuorumCertificate>,
    incoming_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
    verify_receipt_sigs: bool,
) -> Result<bool, VoucherCoreError> {
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if humoco_proto::decode_quarter(manifest.retain_until_quarter).is_err() {
        return Err(invalid_l2("invalid retain_until_quarter in AnchorManifest"));
    }
    let mut changed = false;

    type QcMergeGroupKey = ([u8; 32], [u8; 32], u64, [u8; 32]);
    let mut grouped: BTreeMap<QcMergeGroupKey, Vec<LockReceipt>> = BTreeMap::new();
    for r in incoming_receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || r.write_seq == 0
            || r.manifest_revision == 0
            || r.recipient_nonce == [0u8; 32]
            || r.retain_until_quarter != manifest.retain_until_quarter
            || r.bucket != derive_bucket(anchor_id, &r.lock_pub)
        {
            continue;
        }
        if let Some(slots) = allowed_slots
            && !slots.contains(&r.slot)
        {
            continue;
        }
        grouped
            .entry((r.slot, r.child_lock, r.manifest_revision, r.entry_hash))
            .or_default()
            .push(r.clone());
    }

    // Per-server equivocation exclusion (#1): exclude any server that signed conflicting
    // FirstWrite claims on the same `(slot, manifest_revision)` rather than aborting the whole QC,
    // while still failing BEFORE mutating `target` if competing quorums (`quorum_groups > 1`) exist.
    type QcGroupKey = ([u8; 32], [u8; 32], u64, [u8; 32]);
    let mut receipts_by_slot_rev: BTreeMap<([u8; 32], u64), Vec<LockReceipt>> = BTreeMap::new();
    let mut verified_groups: Vec<(QcGroupKey, Vec<LockReceipt>)> =
        Vec::with_capacity(grouped.len());
    for ((slot, child_lock, rev, entry_hash), rs) in grouped {
        let Ok(committee) = manifest.committee_for_revision(rev) else {
            continue;
        };
        if committee.validate().is_err() {
            continue;
        }
        let mut valid_rs: Vec<LockReceipt> = Vec::new();
        let mut seen_pubs = std::collections::HashSet::new();
        for r in rs {
            if !committee.contains(&r.lock_pub) || (verify_receipt_sigs && !r.verify_signature()) {
                continue;
            }
            if !seen_pubs.insert(r.lock_pub) {
                continue;
            }
            valid_rs.push(r);
        }
        if valid_rs.is_empty() {
            continue;
        }
        receipts_by_slot_rev
            .entry((slot, rev))
            .or_default()
            .extend(valid_rs.iter().cloned());
        verified_groups.push(((slot, child_lock, rev, entry_hash), valid_rs));
    }
    let mut excluded_by_slot_rev: std::collections::HashSet<([u8; 32], u64, LockPubKey)> =
        std::collections::HashSet::new();
    for ((slot, rev), mut combined) in receipts_by_slot_rev {
        for existing_qc in target.iter() {
            if existing_qc.slot == slot && existing_qc.manifest_revision() == Ok(rev) {
                combined.extend(existing_qc.receipts.iter().cloned());
            }
        }
        for eq_pub in detect_all_equivocations(&combined) {
            excluded_by_slot_rev.insert((slot, rev, eq_pub));
        }
        if let Ok(committee) = manifest.committee_for_revision(rev) {
            let mut by_branch: std::collections::HashMap<
                ([u8; 32], [u8; 32]),
                std::collections::HashSet<LockPubKey>,
            > = std::collections::HashMap::new();
            for r in &combined {
                by_branch
                    .entry((r.child_lock, r.entry_hash))
                    .or_default()
                    .insert(r.lock_pub);
            }
            let quorum_groups = by_branch
                .values()
                .filter(|pubs| pubs.len() >= usize::from(committee.threshold))
                .count();
            if quorum_groups > 1 {
                return Err(VoucherCoreError::Validation(
                    crate::error::ValidationError::SecurityViolation(format!(
                        "Conflicting L2 quorum certificates on slot {} rev {}",
                        hex::encode(slot),
                        rev
                    )),
                ));
            }
        }
    }
    for ((slot, _, rev, _), rs) in &mut verified_groups {
        rs.retain(|r| !excluded_by_slot_rev.contains(&(*slot, *rev, r.lock_pub)));
    }
    verified_groups.retain(|(_, rs)| !rs.is_empty());

    // C3: Strip excluded equivocating server receipts symmetrically from existing `target` QCs
    // so merging order `[S0, S1]` then `[S0']` yields the same clean state as `[S0, S1, S0']`.
    if !excluded_by_slot_rev.is_empty() {
        for existing_qc in target.iter_mut() {
            if let Ok(rev) = existing_qc.manifest_revision() {
                let before_len = existing_qc.receipts.len();
                existing_qc.receipts.retain(|r| {
                    !excluded_by_slot_rev.contains(&(existing_qc.slot, rev, r.lock_pub))
                });
                if existing_qc.receipts.len() != before_len {
                    changed = true;
                }
            }
        }
        target.retain(|qc| {
            qc.manifest_revision()
                .ok()
                .and_then(|rev| manifest.committee_for_revision(rev).ok())
                .is_some_and(|c| qc.receipts.len() >= usize::from(c.threshold))
        });
    }

    // R1-F2: Reject competing quorum groups `(child_lock, entry_hash)` on the same slot ACROSS
    // revisions before mutating `target`.
    type SlotQuorumBranchesMap =
        std::collections::HashMap<[u8; 32], std::collections::HashSet<([u8; 32], [u8; 32])>>;
    let mut quorum_branches_by_slot: SlotQuorumBranchesMap = std::collections::HashMap::new();
    for existing_qc in target.iter() {
        if let Ok(rev) = existing_qc.manifest_revision()
            && let Ok(committee) = manifest.committee_for_revision(rev)
            && (rev == manifest.revision || committee.threshold >= 2)
            && existing_qc.receipts.len() >= usize::from(committee.threshold)
            && let Some(first) = existing_qc.receipts.first()
        {
            quorum_branches_by_slot
                .entry(existing_qc.slot)
                .or_default()
                .insert((first.child_lock, first.entry_hash));
        }
    }
    for ((slot, child_lock, rev, entry_hash), valid_rs) in &verified_groups {
        if let Ok(committee) = manifest.committee_for_revision(*rev)
            && (*rev == manifest.revision || committee.threshold >= 2)
            && valid_rs.len() >= usize::from(committee.threshold)
        {
            quorum_branches_by_slot
                .entry(*slot)
                .or_default()
                .insert((*child_lock, *entry_hash));
        }
    }
    for (slot, branches) in quorum_branches_by_slot {
        if branches.len() > 1 {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(format!(
                    "Conflicting L2 quorum certificates across revisions on slot {}",
                    hex::encode(slot)
                )),
            ));
        }
    }

    for ((slot, child_lock, rev, entry_hash), valid_rs) in verified_groups {
        let Ok(committee) = manifest.committee_for_revision(rev) else {
            continue;
        };
        if let Some(existing_idx) = target
            .iter()
            .position(|qc| qc.slot == slot && qc.child_lock == child_lock)
        {
            let existing_rev = target[existing_idx].manifest_revision().unwrap_or(0);
            if rev == existing_rev {
                let existing_eh = target[existing_idx].receipts.first().map(|r| r.entry_hash);
                if existing_eh == Some(entry_hash) {
                    let mut existing_pubs: std::collections::HashSet<LockPubKey> = target
                        [existing_idx]
                        .receipts
                        .iter()
                        .map(|r| r.lock_pub)
                        .collect();
                    for r in valid_rs {
                        if target[existing_idx].receipts.len() >= committee.members.len() {
                            break;
                        }
                        if existing_pubs.insert(r.lock_pub) {
                            target[existing_idx].receipts.push(r);
                            changed = true;
                        }
                    }
                } else if valid_rs.len() >= usize::from(committee.threshold) {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::SecurityViolation(format!(
                            "Conflicting L2 entry_hash quorum on slot {} rev {}",
                            hex::encode(slot),
                            rev
                        )),
                    ));
                } else {
                    log::warn!(
                        "merge_quorum_certificates: ignoring sub-quorum receipt with mismatched entry_hash on slot {:?} rev {}",
                        hex::encode(slot),
                        rev
                    );
                }
            } else if rev > existing_rev && valid_rs.len() >= usize::from(committee.threshold) {
                target[existing_idx] = QuorumCertificate {
                    slot,
                    child_lock,
                    receipts: valid_rs,
                };
                changed = true;
            }
        } else if valid_rs.len() >= usize::from(committee.threshold) && target.len() < max_certs {
            target.push(QuorumCertificate {
                slot,
                child_lock,
                receipts: valid_rs,
            });
            changed = true;
        }
    }

    Ok(changed)
}

/// Validates verified `QuorumCertificate`s against `manifest` and merges their `FirstWrite`
/// receipts cleanly into `target` (never dropping extra server receipts for an existing slot).
pub fn merge_existing_quorum_certificates(
    target: &mut Vec<QuorumCertificate>,
    incoming_qcs: &[QuorumCertificate],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    allowed_slots: Option<&std::collections::HashSet<[u8; 32]>>,
    max_certs: usize,
) -> Result<bool, VoucherCoreError> {
    let mut receipts_to_merge: Vec<LockReceipt> = Vec::new();
    for qc in incoming_qcs {
        if let Some(slots) = allowed_slots
            && !slots.contains(&qc.slot)
        {
            continue;
        }
        if qc
            .verify_for_historical_revision(manifest, anchor_id)
            .is_err()
        {
            continue;
        }
        receipts_to_merge.extend(qc.receipts.iter().cloned());
    }
    if receipts_to_merge.is_empty() {
        return Ok(false);
    }
    merge_quorum_certificates_inner(
        target,
        &receipts_to_merge,
        manifest,
        anchor_id,
        allowed_slots,
        max_certs,
        false,
    )
}

/// Returns `true` iff `voucher`'s terminal transaction is a `redeem` addressed to the voucher
/// creator matching `recipient_user_id` (works for Public, Flexible, and Stealth/`anonymous`).
pub fn is_creator_redeem_for_recipient(voucher: &Voucher, recipient_user_id: &str) -> bool {
    voucher
        .transactions
        .last()
        .is_some_and(|tx| tx.t_type == "redeem")
        && voucher.is_to_creator(recipient_user_id)
}

/// Returns `true` iff `voucher` is eligible for post-expiry settlement / L2 verification when
/// received by `recipient_user_id`: either a creator courtesy `redeem`, OR a timely guarantor
/// `claim` (full or partial, `transactions.len() >= 3`, `last_tx.t_time < valid_until`) addressed
/// to a guarantor matching `recipient_user_id` (`#4`).
pub fn is_post_expiry_settlement_eligible_for_recipient(
    voucher: &Voucher,
    recipient_user_id: &str,
) -> bool {
    if is_creator_redeem_for_recipient(voucher, recipient_user_id) {
        return true;
    }
    voucher.transactions.len() >= 3
        && voucher
            .transactions
            .last()
            .is_some_and(|tx| tx.t_type == "claim" && !voucher.is_expired(Some(&tx.t_time)))
        && voucher.is_guarantor_user_id(recipient_user_id)
}

/// Authoritative Layer-2 bucket retention cutoff in UTC milliseconds
/// (`bucket_purge_after_secs(manifest.retain_until_quarter) * 1000`), matching Sync Lock server
/// `410 retention_expired` windows. Falls back to `init.deletable_at` when no manifest exists.
pub fn l2_retention_deadline_ms(
    voucher: &Voucher,
    manifest: Option<&AnchorManifest>,
) -> Result<u64, VoucherCoreError> {
    if let Some(m) = manifest {
        let purge_secs =
            humoco_proto::bucket_purge_after_secs(m.retain_until_quarter).map_err(invalid_l2)?;
        return Ok(purge_secs.saturating_mul(1_000));
    }
    let init_del = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
        .ok_or_else(|| invalid_l2("init transaction missing deletable_at"))?;
    crate::services::utils::parse_timestamp_ms(init_del)
}

/// Computes the L2/checkout deadline in UTC milliseconds for `voucher` when received by
/// `recipient_user_id`: extends past `voucher.valid_until` (up to `min(retention, 180d courtesy)`)
/// strictly ONLY for L2-anchored post-expiry settlements (creator courtesy `redeem`s and timely
/// guarantor `claim`s so manual `force_accept` retains online L2 verification across the 180d window).
pub fn compute_l2_deadline_ms(
    voucher: &Voucher,
    recipient_user_id: &str,
    manifest: Option<&AnchorManifest>,
) -> Result<u64, VoucherCoreError> {
    let valid_until_ms = crate::services::utils::parse_timestamp_ms(&voucher.valid_until)?;
    if is_post_expiry_settlement_eligible_for_recipient(voucher, recipient_user_id)
        && voucher.layer2_anchor.is_some()
        && manifest.is_some()
    {
        let courtesy_ms = voucher
            .courtesy_redeem_deadline()
            .and_then(|dt| u64::try_from(dt.timestamp_millis()).ok())
            .ok_or_else(|| {
                invalid_l2("invalid voucher valid_until for courtesy redeem deadline")
            })?;
        let retention_ms = l2_retention_deadline_ms(voucher, manifest)?;
        return Ok(valid_until_ms.max(retention_ms.min(courtesy_ms)));
    }
    Ok(valid_until_ms)
}

/// Verifies that an L2-anchored voucher's `valid_until` and `init.deletable_at` are covered
/// by `manifest.retain_until_quarter` (`#2b`).
pub fn verify_voucher_l2_retention_coverage(
    voucher: &Voucher,
    manifest: &AnchorManifest,
) -> Result<(), VoucherCoreError> {
    if voucher.layer2_anchor.is_none() {
        return Ok(());
    }
    let valid_until_ms = crate::services::utils::parse_timestamp_ms(&voucher.valid_until)?;
    if !retention_covers(valid_until_ms, manifest.retain_until_quarter) {
        return Err(invalid_l2(
            "manifest retain_until_quarter does not cover voucher.valid_until",
        ));
    }
    let init_del_str = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
        .ok_or_else(|| invalid_l2("init transaction missing deletable_at"))?;
    let init_del_ms = crate::services::utils::parse_timestamp_ms(init_del_str)?;
    if init_del_ms < valid_until_ms {
        return Err(invalid_l2(
            "init.deletable_at must be >= voucher.valid_until",
        ));
    }
    if !retention_covers(init_del_ms, manifest.retain_until_quarter) {
        return Err(invalid_l2(
            "manifest retain_until_quarter does not cover init.deletable_at",
        ));
    }
    Ok(())
}

/// Returns `true` when `now_ms` has reached or passed the authoritative L2 retention cutoff.
/// Always returns `Ok(false)` for offline (`N = 0`) vouchers with `layer2_anchor == None`.
pub fn is_past_l2_retention_ms(
    voucher: &Voucher,
    manifest: Option<&AnchorManifest>,
    now_ms: u64,
) -> Result<bool, VoucherCoreError> {
    if voucher.layer2_anchor.is_none() {
        return Ok(false);
    }
    Ok(now_ms >= l2_retention_deadline_ms(voucher, manifest)?)
}

/// Maximum number of `LockEntry` items per single `POST /sync.php?lock` request (`SPEC.md` §6.6).
pub const MAX_SYNC_LOCK_ENTRIES_PER_REQUEST: usize = 64;

/// Returns `true` iff `r` is a cryptographically valid server receipt for `(srv_pub, srv_bucket)`
/// and `retain_until_quarter` that both Rust and PHP `POST ?lock` accept as `known_head_receipt`.
fn is_valid_known_head_receipt(
    r: &LockReceipt,
    srv_pub: &LockPubKey,
    srv_bucket: &[u8; 32],
    retain_until_quarter: u16,
) -> bool {
    r.lock_pub == *srv_pub
        && r.bucket == *srv_bucket
        && r.retain_until_quarter == retain_until_quarter
        && r.manifest_revision >= 1
        && r.recipient_nonce != [0u8; 32]
        && (r.kind != LockReceiptKind::FirstWrite || r.write_seq > 0)
        && r.verify_signature()
}

#[allow(clippy::too_many_arguments)]
fn build_server_batch_request_inner(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    server: &ServerEntry,
    genesis_tickets: &[GenesisTicket],
    root_slot: Option<[u8; 32]>,
    hex_entries: Vec<String>,
    recipient_nonce: &[u8; 32],
    known_head_receipt: Option<LockReceipt>,
    quorum_certificates: Vec<QuorumCertificate>,
) -> SyncLockBatchRequest {
    let bucket = derive_bucket(anchor_id, &server.lock_pub);
    // #14: Match bound GenesisTicket strictly by (anchor_id, lock_pub, bound_root_slot) so multi-voucher
    // bundles sharing an anchor never attach another voucher's bound ticket.
    let ticket = match root_slot {
        Some(rs) => genesis_tickets
            .iter()
            .find(|t| {
                t.lock_pub == server.lock_pub
                    && t.anchor_id == *anchor_id
                    && t.bound_root_slot == Some(rs)
            })
            .or_else(|| {
                genesis_tickets.iter().find(|t| {
                    t.lock_pub == server.lock_pub
                        && t.anchor_id == *anchor_id
                        && t.bound_root_slot.is_none()
                })
            })
            .cloned(),
        None => {
            let matches: Vec<&GenesisTicket> = genesis_tickets
                .iter()
                .filter(|t| t.lock_pub == server.lock_pub && t.anchor_id == *anchor_id)
                .collect();
            matches
                .iter()
                .find(|t| t.bound_root_slot.is_none())
                .copied()
                .or_else(|| (matches.len() == 1).then(|| matches[0]))
                .cloned()
        }
    };
    let known_head_receipt = known_head_receipt.filter(|r| {
        is_valid_known_head_receipt(r, &server.lock_pub, &bucket, manifest.retain_until_quarter)
    });
    SyncLockBatchRequest {
        anchor_id: *anchor_id,
        bucket,
        recipient_nonce: *recipient_nonce,
        entries: hex_entries,
        manifest: Some(manifest.clone()),
        genesis_ticket: ticket,
        known_head_receipt,
        quorum_certificates,
    }
}

/// Builds a single server's `SyncLockBatchRequest` payload for `1..=64` `LockEntry` records.
pub fn build_server_batch_request(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    server: &ServerEntry,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipt: Option<LockReceipt>,
) -> Result<SyncLockBatchRequest, VoucherCoreError> {
    build_server_batch_request_with_qcs(
        anchor_id,
        manifest,
        server,
        genesis_tickets,
        entries,
        recipient_nonce,
        known_head_receipt,
        Vec::new(),
    )
}

/// Builds a single server's `SyncLockBatchRequest` payload for `1..=64` `LockEntry` records
/// along with optional ancestor/conflict `QuorumCertificate`s for lagging-server self-healing.
#[allow(clippy::too_many_arguments)]
pub fn build_server_batch_request_with_qcs(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    server: &ServerEntry,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipt: Option<LockReceipt>,
    quorum_certificates: Vec<QuorumCertificate>,
) -> Result<SyncLockBatchRequest, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    if entries.len() > MAX_SYNC_LOCK_ENTRIES_PER_REQUEST {
        return Err(invalid_l2(
            "lock batch exceeds MAX_SYNC_LOCK_ENTRIES_PER_REQUEST (64); chunk via build_chunked_committee_batch_requests",
        ));
    }
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if *recipient_nonce == [0u8; 32] {
        return Err(invalid_l2("recipient_nonce must be non-zero"));
    }
    let root_slot = entries.first().filter(|e| e.depth == 0).map(|e| e.slot);
    let hex_entries: Vec<String> = entries
        .iter()
        .map(|e| e.to_wire_hex().map_err(invalid_l2))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(build_server_batch_request_inner(
        anchor_id,
        manifest,
        server,
        genesis_tickets,
        root_slot,
        hex_entries,
        recipient_nonce,
        known_head_receipt,
        quorum_certificates,
    ))
}

/// Prepares per-server `SyncLockBatchRequest` payloads for all committee members in `manifest`.
pub fn build_committee_batch_requests(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
) -> Result<Vec<(ServerEntry, SyncLockBatchRequest)>, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    if entries.len() > MAX_SYNC_LOCK_ENTRIES_PER_REQUEST {
        return Err(invalid_l2(
            "lock batch exceeds MAX_SYNC_LOCK_ENTRIES_PER_REQUEST (64); chunk via build_chunked_committee_batch_requests",
        ));
    }
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;
    if *recipient_nonce == [0u8; 32] {
        return Err(invalid_l2("recipient_nonce must be non-zero"));
    }
    let root_slot = entries.first().filter(|e| e.depth == 0).map(|e| e.slot);
    let hex_entries: Vec<String> = entries
        .iter()
        .map(|e| e.to_wire_hex().map_err(invalid_l2))
        .collect::<Result<Vec<_>, _>>()?;

    let mut out = Vec::with_capacity(manifest.servers.len());
    for server in &manifest.servers {
        let known_head = known_head_receipts.get(&server.lock_pub).cloned();
        let req = build_server_batch_request_inner(
            anchor_id,
            manifest,
            server,
            genesis_tickets,
            root_slot,
            hex_entries.clone(),
            recipient_nonce,
            known_head,
            Vec::new(),
        );
        out.push((server.clone(), req));
    }
    Ok(out)
}

/// Splits arbitrarily deep offline chains (up to `MAX_PATH_DEPTH + 1 = 257`) into sequential
/// waves of `<= 64` entries per `POST /sync.php?lock` packet (`SPEC.md` §6.6).
pub fn build_chunked_committee_batch_requests(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
) -> Result<Vec<Vec<(ServerEntry, SyncLockBatchRequest)>>, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    let mut waves = Vec::new();
    let empty_heads = HashMap::new();
    for (wave_idx, chunk) in entries
        .chunks(MAX_SYNC_LOCK_ENTRIES_PER_REQUEST)
        .enumerate()
    {
        let heads = if wave_idx == 0 {
            known_head_receipts
        } else {
            &empty_heads
        };
        waves.push(build_committee_batch_requests(
            anchor_id,
            manifest,
            genesis_tickets,
            chunk,
            recipient_nonce,
            heads,
        )?);
    }
    Ok(waves)
}

/// Validated, deduplicated Layer-2 sidecars for a single voucher resolved across local wallet
/// profile caches and an untrusted incoming `TransactionBundle`.
pub struct VerifiedVoucherL2Sidecars {
    pub init_mig_sig: Option<[u8; 64]>,
    pub causal_outputs: BTreeMap<String, CausalOutputProof>,
    pub quorum_certificates: Vec<QuorumCertificate>,
    pub genesis_tickets: Vec<GenesisTicket>,
    pub dual_qc_conflict_detected: bool,
    pub all_slot_receipts: Vec<LockReceipt>,
}

fn verified_root_mig_sig_for_voucher(
    voucher: &Voucher,
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    sig: [u8; 64],
) -> Option<[u8; 64]> {
    let init = voucher.transactions.first()?;
    let slot_ds = crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").ok()?;
    let sender_pub = init
        .sender_ephemeral_pub
        .as_deref()
        .and_then(|s| crypto::decode_bs58_fixed::<32>(s, "init.sender_ephemeral_pub").ok())?;
    let root_slot = derive_slot(anchor_id, &slot_ds);
    verify_root_mig_auth(
        anchor_id,
        &root_slot,
        &sender_pub,
        &manifest.authority.creator_mig_pub,
        &sig,
    )
    .then_some(sig)
}

/// Resolves and cryptographically validates voucher-scoped L2 sidecars across an untrusted
/// incoming `TransactionBundle` and local `UserProfile` caches so forged or stale bundle entries
/// cannot shadow cached data and unrelated-slot QCs under a shared series anchor cannot evict
/// this voucher's certificates.
pub fn merge_verified_voucher_l2_sidecars(
    voucher: &Voucher,
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    bundle: &crate::models::profile::TransactionBundle,
    profile: Option<&crate::models::profile::UserProfile>,
) -> VerifiedVoucherL2Sidecars {
    let anchor_hex = hex::encode(anchor_id);
    let init_tid = voucher.transactions.first().map(|t| t.t_id.as_str());
    let finalized_slots = profile.and_then(|p| init_tid.and_then(|id| p.l2_finalized_hops.get(id)));
    let hop_is_finalized = |tx: &crate::models::voucher::Transaction| -> bool {
        let Some(slots) = finalized_slots else {
            return false;
        };
        let Ok(ds) = derive_challenge_tag_bytes(tx) else {
            return false;
        };
        let Ok(child_bytes) = crypto::decode_bs58_fixed::<32>(&tx.t_id, "tx.t_id") else {
            return false;
        };
        let slot_hex = hex::encode(derive_slot(anchor_id, &ds));
        let child_hex = hex::encode(child_bytes);
        slots
            .get(&slot_hex)
            .is_some_and(|e| e.child_lock == child_hex)
    };
    let hop0_finalized = voucher.transactions.first().is_some_and(hop_is_finalized);
    let init_mig_sig = init_tid.and_then(|id| {
        let bundle_rms = || {
            bundle.root_mig_sig_for(id).and_then(|sig| {
                verified_root_mig_sig_for_voucher(voucher, anchor_id, manifest, sig)
            })
        };
        let profile_rms = || {
            profile
                .and_then(|p| p.l2_root_mig_sigs.get(id))
                .and_then(|h| humoco_proto::types::decode_hex_fixed::<64>(h).ok())
                .and_then(|sig| {
                    verified_root_mig_sig_for_voucher(voucher, anchor_id, manifest, sig)
                })
        };
        if hop0_finalized {
            profile_rms().or_else(bundle_rms)
        } else {
            bundle_rms().or_else(profile_rms)
        }
    });

    let mut causal_outputs = BTreeMap::new();
    for tx in &voucher.transactions {
        let bundle_co = bundle.causal_outputs.get(&tx.t_id);
        let profile_co = profile.and_then(|p| p.l2_causal_outputs.get(&tx.t_id));
        let chosen = if hop_is_finalized(tx) {
            profile_co.or(bundle_co)
        } else {
            bundle_co.or(profile_co)
        };
        if let Some(co) = chosen {
            causal_outputs.insert(tx.t_id.clone(), co.clone());
        }
    }
    for (k, v) in &bundle.causal_outputs {
        causal_outputs.entry(k.clone()).or_insert_with(|| v.clone());
    }

    let voucher_slots: std::collections::HashSet<[u8; 32]> = voucher
        .transactions
        .iter()
        .filter_map(|tx| {
            derive_challenge_tag_bytes(tx)
                .ok()
                .map(|ds| derive_slot(anchor_id, &ds))
        })
        .collect();
    let max_certs = crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER;
    let mut quorum_certificates = Vec::new();
    let mut all_slot_receipts: Vec<LockReceipt> = Vec::new();
    let mut dual_qc_conflict_detected = false;
    let profile_qcs_opt =
        profile.and_then(|p| init_tid.and_then(|id| p.l2_quorum_certificates.get(id)));
    if let Some(profile_qcs) = profile_qcs_opt {
        for qc in profile_qcs {
            if voucher_slots.contains(&qc.slot) {
                all_slot_receipts.extend(qc.receipts.iter().cloned());
            }
        }
        if merge_existing_quorum_certificates(
            &mut quorum_certificates,
            profile_qcs,
            manifest,
            anchor_id,
            Some(&voucher_slots),
            max_certs,
        )
        .is_err()
        {
            dual_qc_conflict_detected = true;
        }
    }
    for qc in &bundle.quorum_certificates {
        if voucher_slots.contains(&qc.slot) {
            all_slot_receipts.extend(qc.receipts.iter().cloned());
        }
    }
    if merge_existing_quorum_certificates(
        &mut quorum_certificates,
        &bundle.quorum_certificates,
        manifest,
        anchor_id,
        Some(&voucher_slots),
        max_certs,
    )
    .is_err()
    {
        dual_qc_conflict_detected = true;
    }
    let verified_slot_receipts: Vec<LockReceipt> =
        if let Ok((_, hop_expected_child)) = build_hop_expected_child_map(voucher, anchor_id) {
            filter_verified_all_revision_receipts(
                &all_slot_receipts,
                manifest,
                anchor_id,
                &hop_expected_child,
            )
            .into_iter()
            .filter(|r| {
                r.retain_until_quarter == manifest.retain_until_quarter
                    && r.recipient_nonce != [0u8; 32]
            })
            .collect()
        } else {
            dual_qc_conflict_detected = true;
            Vec::new()
        };
    if find_cross_revision_quorum_conflict_slot(&verified_slot_receipts, manifest).is_some() {
        dual_qc_conflict_detected = true;
    }

    let valid_tickets: Vec<GenesisTicket> = {
        let mut combined_candidates = Vec::new();
        if let Some(profile_tickets) = profile.and_then(|p| p.l2_genesis_tickets.get(&anchor_hex)) {
            combined_candidates.extend(profile_tickets.iter().cloned());
        }
        combined_candidates.extend(bundle.genesis_tickets.iter().cloned());
        filter_valid_genesis_tickets_for_voucher(&combined_candidates, voucher, anchor_id, manifest)
    };
    let genesis_tickets = valid_tickets;

    VerifiedVoucherL2Sidecars {
        init_mig_sig,
        causal_outputs,
        quorum_certificates,
        genesis_tickets,
        dual_qc_conflict_detected,
        all_slot_receipts: verified_slot_receipts,
    }
}

/// Collects verified ancestor/conflict `QuorumCertificate`s for `intent` across cached
/// `profile_qcs_map` entries and synthesizes missing QCs from `intent.collected_receipts`.
pub fn collect_verified_intent_heal_qcs(
    intent: &crate::models::l2_intent::L2SendIntent,
    profile_qcs_map: &BTreeMap<String, Vec<QuorumCertificate>>,
) -> Vec<QuorumCertificate> {
    let mut heal_qcs: Vec<QuorumCertificate> = Vec::new();
    let mut seen_qcs: std::collections::HashSet<([u8; 32], [u8; 32])> =
        std::collections::HashSet::new();
    let intent_slots: std::collections::HashSet<[u8; 32]> =
        intent.entries.iter().map(|e| e.slot).collect();
    if intent.manifest.verify_anchor_id(&intent.anchor_id).is_ok() {
        let mut push_if_valid = |qc: QuorumCertificate| {
            if seen_qcs.contains(&(qc.slot, qc.child_lock)) {
                return;
            }
            if qc
                .verify_for_historical_revision(&intent.manifest, &intent.anchor_id)
                .is_ok()
            {
                seen_qcs.insert((qc.slot, qc.child_lock));
                heal_qcs.push(qc);
            }
        };
        for qcs in profile_qcs_map.values() {
            for qc in qcs {
                if intent_slots.contains(&qc.slot)
                    || intent.entries.iter().any(|e| e.parent_slot == qc.slot)
                {
                    push_if_valid(qc.clone());
                }
            }
        }
        let _ = merge_quorum_certificates(
            &mut heal_qcs,
            &intent.collected_receipts,
            &intent.manifest,
            &intent.anchor_id,
            None,
            crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER,
        );
    }
    heal_qcs
}

/// Builds per-server chunked (`<= 64`-entry) `SyncLockBatchRequest` waves: advances `start`
/// strictly over any contiguous prefix from hop `0` confirmed on the server under the **active**
/// revision, while attaching verified `heal_qcs` (`1..=active_revision`) for server healing and
/// starting lagging or newly added `N - Q` servers at index `0`.
#[allow(clippy::too_many_arguments)]
pub fn build_per_server_chunked_batch_requests(
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    genesis_tickets: &[GenesisTicket],
    entries: &[LockEntry],
    recipient_nonce: &[u8; 32],
    known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
    heal_qcs: &[QuorumCertificate],
    collected_receipts: &[LockReceipt],
    only_missing_servers: bool,
    min_pow_base_bits: u32,
) -> Result<Vec<Vec<(ServerEntry, SyncLockBatchRequest)>>, VoucherCoreError> {
    if entries.is_empty() {
        return Err(invalid_l2("lock batch must contain at least one LockEntry"));
    }
    if *recipient_nonce == [0u8; 32] {
        return Err(invalid_l2("recipient_nonce must be non-zero"));
    }
    manifest.verify_anchor_id(anchor_id).map_err(invalid_l2)?;

    let active_revision = manifest.revision;
    let target_idx = entries.len() - 1;
    let target_slot = entries[target_idx].slot;
    let target_child = entries[target_idx].child_lock;

    let valid_heal_qcs: Vec<QuorumCertificate> = heal_qcs
        .iter()
        .filter(|qc| {
            qc.verify_for_historical_revision(manifest, anchor_id)
                .is_ok()
        })
        .cloned()
        .collect();

    let is_valid_first_write = |r: &LockReceipt, srv_pub: &LockPubKey, srv_bucket: &[u8; 32]| {
        r.kind == LockReceiptKind::FirstWrite
            && r.manifest_revision <= active_revision
            && is_valid_known_head_receipt(r, srv_pub, srv_bucket, manifest.retain_until_quarter)
    };

    struct ServerBatchPlan<'a> {
        srv: &'a ServerEntry,
        start: usize,
        best_head: Option<LockReceipt>,
    }

    let mut plans: Vec<ServerBatchPlan<'_>> = Vec::with_capacity(manifest.servers.len());
    for srv in &manifest.servers {
        let srv_bucket = derive_bucket(anchor_id, &srv.lock_pub);
        let target_eh = entries[target_idx].entry_hash().map_err(invalid_l2)?;
        let done_on_target = collected_receipts.iter().any(|r| {
            r.slot == target_slot
                && r.child_lock == target_child
                && r.entry_hash == target_eh
                && r.manifest_revision == active_revision
                && is_valid_first_write(r, &srv.lock_pub, &srv_bucket)
        });
        if only_missing_servers && done_on_target {
            continue;
        }

        // Law 2 / B2: Only advance `start` across a CONTIGUOUS active-revision prefix from hop 0
        // where EVERY skipped hop `0..start` already has a verified active-revision exact-`entry_hash`
        // receipt for `srv` in `valid_heal_qcs` or `collected_receipts`. Skipping over an uncached
        // earlier hop would starve `evaluate_voucher_chain_checkout` of that hop's receipt!
        let mut start = 0usize;
        for entry in &entries[..target_idx] {
            let Ok(expected_eh) = entry.entry_hash() else {
                break;
            };
            let qc_proven = valid_heal_qcs.iter().any(|qc| {
                qc.slot == entry.slot
                    && qc.child_lock == entry.child_lock
                    && qc.verify_active(manifest, anchor_id).is_ok()
                    && qc.receipts.iter().any(|r| {
                        r.lock_pub == srv.lock_pub
                            && r.entry_hash == expected_eh
                            && r.manifest_revision == active_revision
                    })
            });
            let receipt_proven = collected_receipts.iter().any(|r| {
                r.slot == entry.slot
                    && r.child_lock == entry.child_lock
                    && r.entry_hash == expected_eh
                    && r.manifest_revision == active_revision
                    && is_valid_first_write(r, &srv.lock_pub, &srv_bucket)
            });
            if qc_proven || receipt_proven {
                start += 1;
            } else {
                break;
            }
        }

        let best_collected_head = collected_receipts
            .iter()
            .filter(|r| {
                r.manifest_revision == active_revision
                    && is_valid_first_write(r, &srv.lock_pub, &srv_bucket)
            })
            .max_by_key(|r| r.write_seq)
            .cloned();
        let caller_known_head = known_head_receipts.get(&srv.lock_pub).filter(|r| {
            is_valid_known_head_receipt(
                r,
                &srv.lock_pub,
                &srv_bucket,
                manifest.retain_until_quarter,
            )
        });
        let best_head = match (caller_known_head, best_collected_head) {
            (Some(a), Some(b)) => Some(if a.write_seq >= b.write_seq {
                a.clone()
            } else {
                b
            }),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        plans.push(ServerBatchPlan {
            srv,
            start,
            best_head,
        });
    }

    if plans.is_empty() {
        return Ok(Vec::new());
    }

    let min_start = plans.iter().map(|p| p.start).min().unwrap_or(0);
    let mut upgraded_entries: Option<Vec<LockEntry>> = None;
    if min_pow_base_bits > 0 {
        for (idx, entry) in entries.iter().enumerate().skip(min_start) {
            let req_bits = required_lock_pow_bits(min_pow_base_bits, entry.depth);
            if !verify_lock_pow(
                &entry.slot,
                &entry.child_lock,
                entry.depth,
                entry.pow_nonce,
                req_bits,
            ) {
                let vec = upgraded_entries.get_or_insert_with(|| entries.to_vec());
                vec[idx].pow_nonce = solve_lock_pow(
                    &entry.slot,
                    &entry.child_lock,
                    entry.depth,
                    req_bits,
                    0,
                    1u64 << 24,
                )
                .ok_or_else(|| {
                    invalid_l2("failed to upgrade LockEntry proof-of-work within bound")
                })?;
            }
        }
    }
    let entries_ref: &[LockEntry] = upgraded_entries.as_deref().unwrap_or(entries);

    let mut per_server_waves: Vec<Vec<(ServerEntry, SyncLockBatchRequest)>> = Vec::new();
    for plan in plans {
        let mut srv_waves = Vec::new();
        for (wave_idx, chunk) in entries_ref[plan.start..]
            .chunks(MAX_SYNC_LOCK_ENTRIES_PER_REQUEST)
            .enumerate()
        {
            let chunk_parent_slot = chunk.first().map(|e| e.parent_slot);
            let chunk_qcs: Vec<QuorumCertificate> = valid_heal_qcs
                .iter()
                .filter(|qc| {
                    let Ok(rev) = qc.manifest_revision() else {
                        return false;
                    };
                    let rev_ok = if rev == active_revision {
                        true
                    } else if rev >= 1 && rev < active_revision {
                        manifest
                            .committee_for_revision(rev)
                            .is_ok_and(|c| c.threshold >= 2)
                    } else {
                        false
                    };
                    let slot_matches = chunk.iter().any(|e| e.slot == qc.slot)
                        || chunk_parent_slot == Some(qc.slot);
                    rev_ok && slot_matches
                })
                .cloned()
                .collect();
            let req = build_server_batch_request_with_qcs(
                anchor_id,
                manifest,
                plan.srv,
                genesis_tickets,
                chunk,
                recipient_nonce,
                if wave_idx == 0 {
                    plan.best_head.clone()
                } else {
                    None
                },
                chunk_qcs,
            )?;
            srv_waves.push((plan.srv.clone(), req));
        }
        per_server_waves.push(srv_waves);
    }

    let max_waves = per_server_waves.iter().map(Vec::len).max().unwrap_or(0);
    let mut grouped = Vec::with_capacity(max_waves);
    for wave_idx in 0..max_waves {
        let mut wave_reqs = Vec::new();
        for srv_waves in &per_server_waves {
            if let Some(pair) = srv_waves.get(wave_idx) {
                wave_reqs.push(pair.clone());
            }
        }
        if !wave_reqs.is_empty() {
            grouped.push(wave_reqs);
        }
    }
    Ok(grouped)
}

/// Strictly verifies a 701-byte `LockEntry` against `(anchor_id, ds_tag)`, PoW, `CausalOutputProof`,
/// optional `creator_mig_pub` (for `depth == 0`), Pro-Hop AEAD, parent Pedersen commitment hash
/// (`SHA3-256(pt.commitment_c)`), SST V5 Sigma proof, and inner V5 `layer2_signature`.
#[allow(clippy::too_many_arguments)]
pub fn verify_lock_entry_proof(
    lock_entry: &LockEntry,
    anchor_id: &[u8; 32],
    voucher_secret: &[u8; 32],
    ds_tag: &[u8; 32],
    expected_voucher_id: &str,
    creator_mig_pub: Option<&[u8; 32]>,
    expected_sender_pub: Option<&[u8; 32]>,
    pow_base_bits: u32,
    genesis_deletable_at: Option<&str>,
    expected_commitment_hash: Option<&str>,
    expected_non_redeemable_test_voucher: bool,
) -> Result<HopPlaintextPayload, VoucherCoreError> {
    let _ = lock_entry.to_wire_bytes().map_err(invalid_l2)?;

    if lock_entry.slot != derive_slot(anchor_id, ds_tag) {
        return Err(invalid_l2("LockEntry slot does not match derive_slot"));
    }

    if expected_commitment_hash.is_some() && lock_entry.depth == 0 {
        return Err(invalid_l2(
            "spend slot cannot be satisfied by a genesis (depth == 0) LockEntry",
        ));
    }

    let req_bits = required_lock_pow_bits(pow_base_bits, lock_entry.depth);
    if !humoco_proto::crypto::verify_lock_pow(
        &lock_entry.slot,
        &lock_entry.child_lock,
        lock_entry.depth,
        lock_entry.pow_nonce,
        req_bits,
    ) {
        return Err(invalid_l2("insufficient LockEntry proof-of-work"));
    }

    if !lock_entry.causal_proof(*anchor_id).verify() {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::InvalidL2Proof,
        ));
    }

    if lock_entry.depth == 0 {
        if lock_entry.child_lock != *ds_tag {
            return Err(invalid_l2(
                "depth == 0 LockEntry child_lock must match genesis init t_id",
            ));
        }
        let rms = lock_entry
            .root_mig_sig
            .ok_or_else(|| invalid_l2("depth == 0 LockEntry missing root_mig_sig"))?;
        let cmp = creator_mig_pub
            .ok_or_else(|| invalid_l2("depth == 0 LockEntry requires verified creator_mig_pub"))?;
        if !verify_root_mig_auth(
            anchor_id,
            &lock_entry.slot,
            &lock_entry.sender_pubkey,
            cmp,
            &rms,
        ) {
            return Err(invalid_l2("root_mig_sig invalid for creator_mig_pub"));
        }
    }

    let pt = decrypt_hop_payload(anchor_id, voucher_secret, ds_tag, lock_entry)?;
    if pt.non_redeemable_test_voucher != expected_non_redeemable_test_voucher {
        return Err(invalid_l2(
            "hop plaintext non_redeemable_test_voucher flag mismatches expected voucher classification",
        ));
    }
    if expected_commitment_hash.is_some() && pt.is_genesis {
        return Err(invalid_l2(
            "spend slot plaintext cannot carry is_genesis == true",
        ));
    }
    if hex::encode(pt.l2_voucher_id) != expected_voucher_id {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::VoucherIdMixup {
                found: hex::encode(pt.l2_voucher_id),
                expected: expected_voucher_id.to_string(),
            },
        ));
    }

    if let Some(expected_pk) = expected_sender_pub
        && lock_entry.sender_pubkey != *expected_pk
    {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::ForeignKeyProof {
                actual: bs58::encode(&lock_entry.sender_pubkey).into_string(),
                expected: bs58::encode(expected_pk).into_string(),
            },
        ));
    }

    let ephem_key =
        ed25519_dalek::VerifyingKey::from_bytes(&lock_entry.sender_pubkey).map_err(|_| {
            VoucherCoreError::Validation(
                crate::error::ValidationError::InvalidEphemeralKeyInLockEntry,
            )
        })?;
    let sig = ed25519_dalek::Signature::from_bytes(&pt.layer2_signature);

    let challenge_bs58 = bs58::encode(ds_tag).into_string();
    let child_t_id_bs58 = bs58::encode(&lock_entry.child_lock).into_string();
    let pg_bs58 = pt
        .privacy_guard_hash
        .map(|h| bs58::encode(h).into_string())
        .unwrap_or_default();

    let sig_valid = if pt.is_genesis {
        if let Some(del_str) = genesis_deletable_at {
            let payload_hash = calculate_l2_payload_hash_raw(
                TRAP_NONE_PLACEHOLDER,
                &child_t_id_bs58,
                &lock_entry.child_lock,
                &lock_entry.sender_pubkey,
                TRAP_NONE_PLACEHOLDER,
                TRAP_NONE_PLACEHOLDER,
                TRAP_NONE_PLACEHOLDER,
                TRAP_NONE_PLACEHOLDER,
                TRAP_NONE_PLACEHOLDER,
                pt.encrypted_timestamp,
                pt.created_at_ms,
                Some(del_str),
                &pg_bs58,
                pt.non_redeemable_test_voucher,
            );
            #[cfg(feature = "test-utils")]
            {
                crypto::verify_ed25519(&ephem_key, &payload_hash, &sig)
                    || crate::is_signature_bypass_active()
            }
            #[cfg(not(feature = "test-utils"))]
            {
                crypto::verify_ed25519(&ephem_key, &payload_hash, &sig)
            }
        } else {
            // Without exact ISO string representation at depth 0, causal_sig + root_mig_sig + AEAD hold.
            true
        }
    } else {
        // Review Addition #5: verify SHA3-256(pt.commitment_c) == parent.{receiver|change}_commitment_hash
        let exp_commit_hash = expected_commitment_hash.ok_or_else(|| {
            crate::error::ValidationError::CommitmentHashMismatch {
                t_id: child_t_id_bs58.clone(),
                reason: "Missing parent commitment hash anchor for non-genesis LockEntry"
                    .to_string(),
            }
        })?;
        let actual_commit_hash = crypto::get_hash(pt.commitment_c);
        if actual_commit_hash != exp_commit_hash {
            return Err(crate::error::ValidationError::CommitmentHashMismatch {
                t_id: child_t_id_bs58.clone(),
                reason: format!(
                    "L2 decrypted commitment_c hash mismatch: expected {}, got {}",
                    exp_commit_hash, actual_commit_hash
                ),
            }
            .into());
        }

        let commitment_c_bs58 = bs58::encode(pt.commitment_c).into_string();
        let trap_p_bs58 = bs58::encode(pt.trap_p).into_string();
        let sigma_c_bs58 = bs58::encode(pt.sigma_c).into_string();
        let sigma_z_x_bs58 = bs58::encode(pt.sigma_z_x).into_string();
        let sigma_z_h_bs58 = bs58::encode(pt.sigma_z_h).into_string();

        let l2_trap = crate::models::voucher::TrapData {
            ds_tag: challenge_bs58.clone(),
            commitment_c: commitment_c_bs58.clone(),
            trap_p: trap_p_bs58.clone(),
            sigma_c: sigma_c_bs58.clone(),
            sigma_z_x: sigma_z_x_bs58.clone(),
            sigma_z_h: sigma_z_h_bs58.clone(),
        };
        crate::services::trap_manager::verify_sst_v5_proof(
            &l2_trap,
            &lock_entry.sender_pubkey,
            &challenge_bs58,
            &child_t_id_bs58,
            &pg_bs58,
        )?;

        let payload_hash = calculate_l2_payload_hash_raw(
            expected_voucher_id,
            &challenge_bs58,
            &lock_entry.child_lock,
            &lock_entry.sender_pubkey,
            &commitment_c_bs58,
            &trap_p_bs58,
            &sigma_c_bs58,
            &sigma_z_x_bs58,
            &sigma_z_h_bs58,
            pt.encrypted_timestamp,
            pt.created_at_ms,
            None,
            &pg_bs58,
            pt.non_redeemable_test_voucher,
        );
        #[cfg(feature = "test-utils")]
        {
            crypto::verify_ed25519(&ephem_key, &payload_hash, &sig)
                || crate::is_signature_bypass_active()
        }
        #[cfg(not(feature = "test-utils"))]
        {
            crypto::verify_ed25519(&ephem_key, &payload_hash, &sig)
        }
    };

    if !sig_valid {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::InvalidL2Proof,
        ));
    }

    Ok(pt)
}

/// Resolves `(expected_output_branch, expected_commitment_hash)` from a parent transaction and
/// the spending input's canonical 32-byte ephemeral public key `E`.
pub(crate) fn resolve_parent_output_branch_and_commitment<'a>(
    parent: &'a Transaction,
    sender_pub_32: &[u8; 32],
) -> Result<(u8, Option<&'a str>), VoucherCoreError> {
    let sender_pub_hash = crypto::get_hash(sender_pub_32);
    if parent.receiver_ephemeral_pub_hash.as_deref() == Some(sender_pub_hash.as_str()) {
        Ok((0u8, parent.receiver_commitment_hash.as_deref()))
    } else if parent.change_ephemeral_pub_hash.as_deref() == Some(sender_pub_hash.as_str()) {
        Ok((1u8, parent.change_commitment_hash.as_deref()))
    } else {
        Err(invalid_l2(
            "sender_ephemeral_pub does not match parent output anchors",
        ))
    }
}

/// Cryptographically verified Tier-1 causal conflict on a voucher hop (NO AEAD decryption).
///
/// Sufficient to immediately mark an L2 send intent / voucher as `Conflicted` / `Quarantined`
/// even when the conflicting sender deliberately wrote undecryptable garbage into
/// `encrypted_payload` (#2b) or signed two differing payloads for the same `child_lock` (B1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCausalConflict {
    pub hop_index: usize,
    pub slot: [u8; 32],
    pub child_lock: [u8; 32],
    pub entry_hash: [u8; 32],
    pub sender_pubkey: [u8; 32],
    pub depth: u32,
    pub output_branch: u8,
}

/// Tier-1 competing-entry verifier (Law 2 / #2b / B1, ZERO AEAD decryption).
///
/// Proves that the authentic hop author (`sender_pubkey`) signed a competing `LockEntry`
/// (`entry_hash != expected_local_entry_hash`, or `child_lock != local_tx.t_id` when
/// `expected_local_entry_hash` is omitted) on the exact `(anchor_id, slot, parent_slot, depth,
/// output_branch)` with valid PoW, B1 `CausalOutputProof` (including `SHA-256(encrypted_payload)`),
/// and `root_mig_sig` (at `depth == 0`).
#[allow(clippy::too_many_arguments)]
pub fn verify_competing_causal_conflict(
    anchor_id: &[u8; 32],
    ds_tag: &[u8; 32],
    conflicting_entry: &LockEntry,
    local_voucher: &Voucher,
    expected_local_entry_hash: Option<&[u8; 32]>,
    creator_mig_pub: Option<&[u8; 32]>,
    pow_base_bits: u32,
) -> Result<VerifiedCausalConflict, VoucherCoreError> {
    let _ = conflicting_entry.to_wire_bytes().map_err(invalid_l2)?;
    if local_voucher.layer2_anchor != Some(*anchor_id) {
        return Err(invalid_l2(
            "local voucher layer2_anchor mismatches anchor_id",
        ));
    }
    let expected_slot = derive_slot(anchor_id, ds_tag);
    if conflicting_entry.slot != expected_slot {
        return Err(invalid_l2(
            "competing LockEntry slot does not match derive_slot(anchor_id, ds_tag)",
        ));
    }

    let (hop_idx, matching_hop) = local_voucher
        .transactions
        .iter()
        .enumerate()
        .find(|(_, hop_tx)| derive_challenge_tag_bytes(hop_tx).ok().as_ref() == Some(ds_tag))
        .ok_or_else(|| invalid_l2("competing ds_tag does not match any hop in local voucher"))?;
    let expected_depth =
        u32::try_from(hop_idx).map_err(|_| invalid_l2("hop index overflows u32"))?;
    if conflicting_entry.depth != expected_depth {
        return Err(invalid_l2(
            "competing LockEntry depth mismatches local voucher hop index",
        ));
    }

    let entry_hash = conflicting_entry.entry_hash().map_err(invalid_l2)?;
    let differs = match expected_local_entry_hash {
        Some(exp_eh) => entry_hash != *exp_eh,
        None => !local_hop_matches_l2_entry(
            local_voucher,
            hop_idx,
            &std::collections::BTreeMap::new(),
            None,
            conflicting_entry,
        ),
    };
    if !differs {
        return Err(invalid_l2(
            "competing LockEntry is identical to local transaction lock entry",
        ));
    }

    let expected_sender_pub_str = matching_hop
        .sender_ephemeral_pub
        .as_deref()
        .ok_or_else(|| invalid_l2("matching hop missing sender_ephemeral_pub"))?;
    let expected_sender_pub =
        crypto::decode_bs58_fixed::<32>(expected_sender_pub_str, "sender_ephemeral_pub")?;
    if conflicting_entry.sender_pubkey != expected_sender_pub {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::ForeignKeyProof {
                actual: bs58::encode(&conflicting_entry.sender_pubkey).into_string(),
                expected: bs58::encode(&expected_sender_pub).into_string(),
            },
        ));
    }

    if hop_idx == 0 {
        if conflicting_entry.parent_slot != [0u8; 32] || conflicting_entry.output_branch != 0 {
            return Err(invalid_l2(
                "depth == 0 competing LockEntry has invalid parent_slot or output_branch",
            ));
        }
        let rms = conflicting_entry
            .root_mig_sig
            .ok_or_else(|| invalid_l2("depth == 0 LockEntry missing root_mig_sig"))?;
        let cmp = creator_mig_pub
            .ok_or_else(|| invalid_l2("depth == 0 LockEntry requires verified creator_mig_pub"))?;
        if !verify_root_mig_auth(
            anchor_id,
            &conflicting_entry.slot,
            &conflicting_entry.sender_pubkey,
            cmp,
            &rms,
        ) {
            return Err(invalid_l2("root_mig_sig invalid for creator_mig_pub"));
        }
    } else {
        let parent = local_voucher
            .transactions
            .get(hop_idx - 1)
            .ok_or_else(|| invalid_l2("missing parent transaction for competing hop"))?;
        let parent_ds_tag = derive_challenge_tag_bytes(parent)?;
        let expected_parent_slot = derive_slot(anchor_id, &parent_ds_tag);
        if conflicting_entry.parent_slot != expected_parent_slot {
            return Err(invalid_l2(
                "competing LockEntry parent_slot mismatches local parent slot",
            ));
        }
        let (expected_branch, _) =
            resolve_parent_output_branch_and_commitment(parent, &expected_sender_pub)?;
        if conflicting_entry.output_branch != expected_branch {
            return Err(invalid_l2(
                "competing LockEntry output_branch mismatches spent parent output",
            ));
        }
    }

    let req_bits = required_lock_pow_bits(pow_base_bits, conflicting_entry.depth);
    if !humoco_proto::crypto::verify_lock_pow(
        &conflicting_entry.slot,
        &conflicting_entry.child_lock,
        conflicting_entry.depth,
        conflicting_entry.pow_nonce,
        req_bits,
    ) {
        return Err(invalid_l2("insufficient LockEntry proof-of-work"));
    }

    if !conflicting_entry.causal_proof(*anchor_id).verify() {
        return Err(VoucherCoreError::Validation(
            crate::error::ValidationError::InvalidL2Proof,
        ));
    }

    Ok(VerifiedCausalConflict {
        hop_index: hop_idx,
        slot: conflicting_entry.slot,
        child_lock: conflicting_entry.child_lock,
        entry_hash,
        sender_pubkey: conflicting_entry.sender_pubkey,
        depth: conflicting_entry.depth,
        output_branch: conflicting_entry.output_branch,
    })
}

/// Verifies a `ConflictSeen` competing 701-byte `LockEntry` and extracts a full SST V5
/// `TransactionFingerprint` for autonomous offender identification (`ProofOfDoubleSpend`).
pub fn verify_competing_entry_and_build_fingerprint(
    anchor_id: &[u8; 32],
    ds_tag: &[u8; 32],
    conflicting_entry: &LockEntry,
    local_voucher: &Voucher,
    creator_mig_pub: Option<&[u8; 32]>,
    pow_base_bits: u32,
) -> Result<TransactionFingerprint, VoucherCoreError> {
    let expected_voucher_id = extract_layer2_voucher_id(local_voucher)?;
    let (hop_idx, matching_hop) = local_voucher
        .transactions
        .iter()
        .enumerate()
        .find(|(_, hop_tx)| derive_challenge_tag_bytes(hop_tx).ok().as_ref() == Some(ds_tag))
        .ok_or_else(|| invalid_l2("competing ds_tag does not match any hop in local voucher"))?;
    let expected_depth =
        u32::try_from(hop_idx).map_err(|_| invalid_l2("hop index overflows u32"))?;
    if conflicting_entry.depth != expected_depth {
        return Err(invalid_l2(
            "competing LockEntry depth mismatches local voucher hop index",
        ));
    }
    let matching_hop_t_id =
        crypto::decode_bs58_fixed::<32>(&matching_hop.t_id, "matching_hop.t_id")?;
    if conflicting_entry.child_lock == matching_hop_t_id {
        return Err(invalid_l2(
            "competing LockEntry child_lock matches local transaction id",
        ));
    }
    let expected_sender_pub_str = matching_hop
        .sender_ephemeral_pub
        .as_deref()
        .ok_or_else(|| invalid_l2("matching hop missing sender_ephemeral_pub"))?;
    let expected_sender_pub =
        crypto::decode_bs58_fixed::<32>(expected_sender_pub_str, "sender_ephemeral_pub")?;
    let genesis_del = local_voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref());
    let expected_commitment_hash = if hop_idx == 0 {
        None
    } else {
        let parent = local_voucher
            .transactions
            .get(hop_idx - 1)
            .ok_or_else(|| invalid_l2("missing parent transaction for competing hop"))?;
        let (expected_branch, commit_opt) =
            resolve_parent_output_branch_and_commitment(parent, &expected_sender_pub)?;
        if conflicting_entry.output_branch != expected_branch {
            return Err(invalid_l2(
                "competing LockEntry output_branch mismatches spent parent output",
            ));
        }
        commit_opt
    };

    let voucher_secret = extract_hop_aead_secret(local_voucher)?;
    let pt = verify_lock_entry_proof(
        conflicting_entry,
        anchor_id,
        &voucher_secret,
        ds_tag,
        &expected_voucher_id,
        creator_mig_pub,
        Some(&expected_sender_pub),
        pow_base_bits,
        genesis_del,
        expected_commitment_hash,
        local_voucher.non_redeemable_test_voucher,
    )?;

    Ok(build_fingerprint_from_verified_hop_payload(
        ds_tag,
        conflicting_entry,
        pt,
        &expected_voucher_id,
        genesis_del,
        &local_voucher.valid_until,
    ))
}

/// Converts an already-verified 701-byte `LockEntry` and its decrypted `HopPlaintextPayload`
/// into a canonical `TransactionFingerprint` for SST V5 promotion and conflict extraction (`#5`).
pub(crate) fn build_fingerprint_from_verified_hop_payload(
    ds_tag: &[u8; 32],
    entry: &LockEntry,
    pt: HopPlaintextPayload,
    expected_voucher_id: &str,
    genesis_del: Option<&str>,
    fallback_valid_until: &str,
) -> TransactionFingerprint {
    let (commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h) = if pt.is_genesis {
        (
            TRAP_NONE_PLACEHOLDER.to_string(),
            TRAP_NONE_PLACEHOLDER.to_string(),
            TRAP_NONE_PLACEHOLDER.to_string(),
            TRAP_NONE_PLACEHOLDER.to_string(),
            TRAP_NONE_PLACEHOLDER.to_string(),
        )
    } else {
        (
            bs58::encode(pt.commitment_c).into_string(),
            bs58::encode(pt.trap_p).into_string(),
            bs58::encode(pt.sigma_c).into_string(),
            bs58::encode(pt.sigma_z_x).into_string(),
            bs58::encode(pt.sigma_z_h).into_string(),
        )
    };
    let deletable_at = if pt.is_genesis
        && let Some(del_str) = genesis_del
    {
        del_str.to_string()
    } else if let Some(ms) = pt.deletable_at_ms {
        i64::try_from(ms)
            .ok()
            .and_then(chrono::DateTime::<chrono::Utc>::from_timestamp_millis)
            .map(|dt| dt.to_rfc3339_opts(chrono::SecondsFormat::Secs, true))
            .unwrap_or_else(|| fallback_valid_until.to_string())
    } else {
        fallback_valid_until.to_string()
    };

    TransactionFingerprint {
        ds_tag: bs58::encode(ds_tag).into_string(),
        t_id: bs58::encode(entry.child_lock).into_string(),
        encrypted_timestamp: pt.encrypted_timestamp,
        layer2_signature: bs58::encode(pt.layer2_signature).into_string(),
        sender_ephemeral_pub: bs58::encode(entry.sender_pubkey).into_string(),
        deletable_at,
        commitment_c,
        trap_p,
        sigma_c,
        sigma_z_x,
        sigma_z_h,
        layer2_voucher_id: if pt.is_genesis {
            TRAP_NONE_PLACEHOLDER.to_string()
        } else {
            expected_voucher_id.to_string()
        },
        privacy_guard_hash: pt
            .privacy_guard_hash
            .map(|h| bs58::encode(h).into_string())
            .unwrap_or_default(),
        created_at_ms: pt.created_at_ms,
        non_redeemable_test_voucher: pt.non_redeemable_test_voucher,
    }
}

/// Caller-supplied trust policy governing L2 Green-Rule & `LÜCKE-03` server verification.
#[derive(Debug, Clone, Copy, Default)]
pub struct CheckoutTrustPolicy<'a> {
    pub merchant_id: &'a str,
    pub base_trusted_keys: &'a [LockPubKey],
    pub independently_pinned_creator_keys: &'a [LockPubKey],
    /// Local identity IDs of voucher guarantors trusted by this wallet/merchant (`M1`).
    /// Only when the voucher carries a guarantor signature from one of these IDs do
    /// `NominatedBy::Cosigner(_)` committee seats count without `independently_pinned_creator_keys`.
    pub trusted_guarantor_ids: &'a [String],
}

/// Enforces Concept §5.3 / §7.4 (`LÜCKE-03`):
/// `NominatedBy::Creator` servers are NEVER automatically trusted at foreign merchants
/// (`merchant_id != creator_id`) via creator contact-cards alone; they count as trusted ONLY
/// if explicitly pinned in `independently_pinned_creator_keys`.
pub fn is_server_trusted_for_checkout(
    server: &ServerEntry,
    voucher_creator_id: Option<&str>,
    merchant_id: &str,
    base_trusted_keys: &[LockPubKey],
    independently_pinned_creator_keys: &[LockPubKey],
) -> bool {
    match server.nominated_by {
        NominatedBy::Creator if voucher_creator_id != Some(merchant_id) => {
            independently_pinned_creator_keys.contains(&server.lock_pub)
        }
        _ => base_trusted_keys.contains(&server.lock_pub),
    }
}

// DESIGN INTENT (#1a): Launch-Sync treats a voucher with at least one trusted guarantor as sharing
// one voucher-level guarantor trust gate (`has_trusted_guarantor`), keeping `VoucherSignature`
// schema-pure (`CORE-019`); intentional multi-server/strawman collusion is deterred via SST V5.
fn effective_trusted_servers_for_entries(
    voucher: &Voucher,
    servers: &[ServerEntry],
    policy: CheckoutTrustPolicy<'_>,
) -> Vec<LockPubKey> {
    let creator_id = voucher.creator_profile.id.as_deref();
    let has_trusted_guarantor = voucher.signatures.iter().any(|s| {
        crate::models::signature::KnownSignatureRole::parse(&s.role)
            == Some(crate::models::signature::KnownSignatureRole::Guarantor)
            && policy
                .trusted_guarantor_ids
                .iter()
                .any(|id| id == &s.signer_id)
    });
    servers
        .iter()
        .filter(|s| {
            let mut adjusted = (*s).clone();
            if !has_trusted_guarantor && matches!(adjusted.nominated_by, NominatedBy::Cosigner(_)) {
                adjusted.nominated_by = NominatedBy::Creator;
            }
            is_server_trusted_for_checkout(
                &adjusted,
                creator_id,
                policy.merchant_id,
                policy.base_trusted_keys,
                policy.independently_pinned_creator_keys,
            )
        })
        .map(|s| s.lock_pub)
        .collect()
}

/// Filters caller-supplied trusted server keys according to the manifest's `nominated_by` roles,
/// `LÜCKE-03` stranger-merchant isolation, and `M1` guarantor trust.
pub fn effective_trusted_servers_for_voucher(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    policy: CheckoutTrustPolicy<'_>,
) -> Vec<LockPubKey> {
    let reduced = manifest.has_reduced_cosigner_protection().unwrap_or(true);
    let effective_policy = if reduced {
        CheckoutTrustPolicy {
            trusted_guarantor_ids: &[],
            ..policy
        }
    } else {
        policy
    };
    effective_trusted_servers_for_entries(voucher, &manifest.servers, effective_policy)
}

/// Derives the root-slot identifier `[u8; 32]` from a voucher's `init` transaction and `anchor_id`.
pub fn voucher_root_slot(voucher: &Voucher, anchor_id: &[u8; 32]) -> Option<[u8; 32]> {
    let init = voucher.transactions.first()?;
    let ds = crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").ok()?;
    Some(derive_slot(anchor_id, &ds))
}

/// Validates a `GenesisTicket` against an active `AnchorManifest` and set of allowed root slots.
pub fn is_valid_genesis_ticket_for_manifest_and_slots(
    ticket: &GenesisTicket,
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    allowed_root_slots: &[[u8; 32]],
) -> bool {
    let is_active_member = manifest
        .servers
        .iter()
        .any(|s| s.lock_pub == ticket.lock_pub);
    let slot_ok = match ticket.bound_root_slot {
        Some(slot) => allowed_root_slots.contains(&slot),
        None => manifest.authority.cosigner_mig_pubs.is_empty(),
    };
    is_active_member
        && slot_ok
        && ticket.anchor_id == *anchor_id
        && ticket.retain_until_quarter == manifest.retain_until_quarter
        && ticket.verify()
}

/// Selects valid `GenesisTicket`s for `manifest.servers` keyed by `(lock_pub, bound_root_slot)`:
/// on creator-only anchors, an unbound (`None`) ticket covers all vouchers sharing the anchor;
/// otherwise retains the newest valid bound ticket for every `(server.lock_pub, Some(root_slot))`
/// matching `allowed_root_slots` (#14).
pub fn select_outbound_tickets_for_manifest_and_slots(
    tickets: &[GenesisTicket],
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    allowed_root_slots: &[[u8; 32]],
) -> Vec<GenesisTicket> {
    let creator_only = manifest.authority.cosigner_mig_pubs.is_empty();
    let mut best_by_key: std::collections::HashMap<(LockPubKey, Option<[u8; 32]>), GenesisTicket> =
        std::collections::HashMap::new();
    for ticket in tickets {
        if !is_valid_genesis_ticket_for_manifest_and_slots(
            ticket,
            anchor_id,
            manifest,
            allowed_root_slots,
        ) {
            continue;
        }
        match best_by_key.entry((ticket.lock_pub, ticket.bound_root_slot)) {
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(ticket.clone());
            }
            std::collections::hash_map::Entry::Occupied(mut e) => {
                if ticket.issued_at > e.get().issued_at {
                    e.insert(ticket.clone());
                }
            }
        }
    }
    let mut unique_slots: Vec<[u8; 32]> = Vec::with_capacity(allowed_root_slots.len());
    for slot in allowed_root_slots {
        if !unique_slots.contains(slot) {
            unique_slots.push(*slot);
        }
    }
    let mut selected = Vec::new();
    for srv in &manifest.servers {
        if creator_only && let Some(unbound) = best_by_key.remove(&(srv.lock_pub, None)) {
            selected.push(unbound);
            continue;
        }
        for slot in &unique_slots {
            if let Some(bound) = best_by_key.remove(&(srv.lock_pub, Some(*slot))) {
                selected.push(bound);
            }
        }
    }
    selected
}

/// Filters `GenesisTicket`s down to at most one valid ticket per active server matching `voucher`.
pub fn filter_valid_genesis_tickets_for_voucher(
    tickets: &[GenesisTicket],
    voucher: &Voucher,
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
) -> Vec<GenesisTicket> {
    let Some(root_slot) = voucher_root_slot(voucher, anchor_id) else {
        return Vec::new();
    };
    select_outbound_tickets_for_manifest_and_slots(tickets, anchor_id, manifest, &[root_slot])
}

/// Scans verified receipts across all manifest revisions for any `slot` that achieved
/// quorum for two distinct `(child_lock, entry_hash)` pairs across active or historical revisions.
pub(crate) fn find_cross_revision_quorum_conflict_slot(
    all_revision_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
) -> Option<[u8; 32]> {
    type RevBranchKey = (u64, [u8; 32], [u8; 32]);
    type RevBranchPubsMap =
        std::collections::HashMap<RevBranchKey, std::collections::HashSet<LockPubKey>>;
    let mut by_slot_rev_branch: std::collections::BTreeMap<[u8; 32], RevBranchPubsMap> =
        std::collections::BTreeMap::new();
    for r in all_revision_receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || r.write_seq == 0
            || r.recipient_nonce == [0u8; 32]
            || r.retain_until_quarter != manifest.retain_until_quarter
        {
            continue;
        }
        let Ok(rev_comm) = manifest.committee_for_revision(r.manifest_revision) else {
            continue;
        };
        if !rev_comm.contains(&r.lock_pub) {
            continue;
        }
        by_slot_rev_branch
            .entry(r.slot)
            .or_default()
            .entry((r.manifest_revision, r.child_lock, r.entry_hash))
            .or_default()
            .insert(r.lock_pub);
    }
    by_slot_rev_branch
        .into_iter()
        .find_map(|(slot, rev_branches)| {
            let mut distinct_quorum_pairs: std::collections::HashSet<([u8; 32], [u8; 32])> =
                std::collections::HashSet::new();
            for ((rev, child_lock, entry_hash), pubs) in rev_branches {
                if let Ok(committee) = manifest.committee_for_revision(rev)
                    && (rev == manifest.revision || committee.threshold >= 2)
                    && pubs.len() >= usize::from(committee.threshold)
                {
                    distinct_quorum_pairs.insert((child_lock, entry_hash));
                }
            }
            (distinct_quorum_pairs.len() > 1).then_some(slot)
        })
}

/// Trust-independent proven conflict detector shared by checkout (`#11b`) and intent receipt
/// recording (`#12a`). Returns `Some((hop_idx, observed_child_lock, reason))`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn detect_proven_chain_conflict(
    expected_hops: &[ExpectedHopLock],
    manifest: &AnchorManifest,
    init_del_ms: u64,
    all_revision_receipts: &[LockReceipt],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    excluded_pubs: &std::collections::HashSet<LockPubKey>,
    include_active_conflict_quorum: bool,
) -> Option<(usize, [u8; 32], String)> {
    let expected_slots: std::collections::HashSet<[u8; 32]> =
        expected_hops.iter().map(|h| h.slot).collect();
    let chain_receipts: Vec<LockReceipt> = all_revision_receipts
        .iter()
        .filter(|r| expected_slots.contains(&r.slot))
        .cloned()
        .collect();

    if let Some(conflict_slot) = find_cross_revision_quorum_conflict_slot(&chain_receipts, manifest)
        && let Some(hop_idx) = expected_hops.iter().position(|h| h.slot == conflict_slot)
    {
        let observed_child = chain_receipts
            .iter()
            .find(|r| {
                r.kind == LockReceiptKind::FirstWrite
                    && r.slot == conflict_slot
                    && (r.child_lock != expected_hops[hop_idx].child_lock
                        || r.entry_hash != expected_hops[hop_idx].expected_entry_hash)
            })
            .map(|r| r.child_lock)
            .unwrap_or(expected_hops[hop_idx].child_lock);
        return Some((
            hop_idx,
            observed_child,
            "competing quorum detected across manifest revisions during checkout".to_string(),
        ));
    }

    for (hop_idx, hop) in expected_hops.iter().enumerate() {
        let mut by_rev_branch: std::collections::HashMap<
            (u64, [u8; 32], [u8; 32]),
            std::collections::HashSet<LockPubKey>,
        > = std::collections::HashMap::new();
        for r in &chain_receipts {
            if r.kind == LockReceiptKind::FirstWrite
                && r.slot == hop.slot
                && r.recipient_nonce != [0u8; 32]
                && r.retain_until_quarter == manifest.retain_until_quarter
                && retention_covers(init_del_ms, r.retain_until_quarter)
                && manifest
                    .committee_for_revision(r.manifest_revision)
                    .is_ok_and(|c| c.contains(&r.lock_pub))
            {
                by_rev_branch
                    .entry((r.manifest_revision, r.child_lock, r.entry_hash))
                    .or_default()
                    .insert(r.lock_pub);
            }
        }
        for ((rev, child_lock, entry_hash), pubs) in by_rev_branch {
            if let Ok(rev_comm) = manifest.committee_for_revision(rev)
                && (rev == manifest.revision || rev_comm.threshold >= 2)
                && pubs.len() >= usize::from(rev_comm.threshold)
                && (child_lock != hop.child_lock || entry_hash != hop.expected_entry_hash)
            {
                return Some((
                    hop_idx,
                    child_lock,
                    "competing quorum detected on voucher slot".to_string(),
                ));
            }
        }
    }

    for (hop_idx, hop) in expected_hops.iter().enumerate() {
        let slot_hex = hex::encode(hop.slot);
        let expected_finalized = crate::models::profile::FinalizedHopEntry {
            child_lock: hex::encode(hop.child_lock),
            entry_hash: hex::encode(hop.expected_entry_hash),
        };
        if let Some(existing) = already_finalized_hops.and_then(|m| m.get(&slot_hex))
            && *existing != expected_finalized
        {
            let observed = humoco_proto::types::decode_hex_fixed::<32>(&existing.child_lock)
                .unwrap_or(hop.child_lock);
            return Some((
                hop_idx,
                observed,
                "hop mismatches locally Green-finalized entry_hash or child_lock".to_string(),
            ));
        }
    }

    if include_active_conflict_quorum && let Ok(committee) = manifest.committee() {
        let threshold = usize::from(committee.threshold);
        for (hop_idx, hop) in expected_hops.iter().enumerate() {
            let mut conflict_pubs: std::collections::HashSet<LockPubKey> =
                std::collections::HashSet::new();
            let mut observed_child = hop.child_lock;
            for r in all_revision_receipts {
                if r.manifest_revision != manifest.revision
                    || r.slot != hop.slot
                    || excluded_pubs.contains(&r.lock_pub)
                    || !committee.contains(&r.lock_pub)
                    || r.retain_until_quarter != manifest.retain_until_quarter
                    || !retention_covers(init_del_ms, r.retain_until_quarter)
                {
                    continue;
                }
                if r.kind == LockReceiptKind::ConflictSeen
                    || r.child_lock != hop.child_lock
                    || r.entry_hash != hop.expected_entry_hash
                {
                    if conflict_pubs.insert(r.lock_pub) {
                        observed_child = r.child_lock;
                    }
                }
            }
            if conflict_pubs.len() >= threshold {
                return Some((
                    hop_idx,
                    observed_child,
                    "quorum of conflict receipts detected on voucher slot".to_string(),
                ));
            }
        }
    }

    None
}

/// Collects one verified [`EquivocationProof`] per server `LockPubKey` that equivocated on
/// any `(bucket, slot, manifest_revision)` in `receipts` (two validly signed `FirstWrite` claims
/// committing distinct `(child_lock, entry_hash)`), running in O(R) time via keyed grouping (`#2`).
pub fn collect_equivocation_proofs(receipts: &[LockReceipt]) -> Vec<EquivocationProof> {
    type EquivocationSlotKey = (LockPubKey, [u8; 32], [u8; 32], u64);
    let mut first_by_key: std::collections::HashMap<EquivocationSlotKey, &LockReceipt> =
        std::collections::HashMap::new();
    let mut seen_pubs = std::collections::HashSet::new();
    let mut proofs = Vec::new();
    for r in receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || seen_pubs.contains(&r.lock_pub)
            || !r.verify_signature()
        {
            continue;
        }
        let key = (r.lock_pub, r.bucket, r.slot, r.manifest_revision);
        match first_by_key.get(&key) {
            None => {
                first_by_key.insert(key, r);
            }
            Some(prev) => {
                if prev.child_lock == r.child_lock && prev.entry_hash == r.entry_hash {
                    continue;
                }
                let proof = EquivocationProof {
                    receipt_a: (*prev).clone(),
                    receipt_b: r.clone(),
                };
                if proof.verify().is_ok() {
                    seen_pubs.insert(r.lock_pub);
                    proofs.push(proof);
                }
            }
        }
    }
    proofs
}

/// Bucket-scoped O(R) equivocation proof collector for a specific `anchor_id` (`#2`).
/// Only considers receipts whose `bucket == derive_bucket(anchor_id, &r.lock_pub)`.
pub fn collect_equivocation_proofs_for_anchor(
    anchor_id: &[u8; 32],
    receipts: &[LockReceipt],
) -> Vec<EquivocationProof> {
    let scoped: Vec<LockReceipt> = receipts
        .iter()
        .filter(|r| r.bucket == derive_bucket(anchor_id, &r.lock_pub))
        .cloned()
        .collect();
    collect_equivocation_proofs(&scoped)
}

/// Returns the set of all server `LockPubKey`s that equivocated on any `(bucket, slot, manifest_revision)`
/// in `receipts` (two validly signed `FirstWrite` claims committing distinct `(child_lock, entry_hash)`),
/// running in O(R) time via keyed grouping (`#2a`).
pub fn detect_all_equivocations(receipts: &[LockReceipt]) -> std::collections::HashSet<LockPubKey> {
    collect_equivocation_proofs(receipts)
        .into_iter()
        .map(|p| p.receipt_a.lock_pub)
        .collect()
}

/// Bucket-scoped O(R) equivocation detection for a specific `anchor_id` (`#2a`).
/// Only considers receipts whose `bucket == derive_bucket(anchor_id, &r.lock_pub)`.
pub fn detect_equivocations_for_anchor(
    anchor_id: &[u8; 32],
    receipts: &[LockReceipt],
) -> std::collections::HashSet<LockPubKey> {
    collect_equivocation_proofs_for_anchor(anchor_id, receipts)
        .into_iter()
        .map(|p| p.receipt_a.lock_pub)
        .collect()
}

/// Checks whether local hop `hop_index` of `voucher` matches a concrete L2 lock claim
/// `(child_lock, entry_hash)` using locally cached `causal_outputs`.
pub fn local_hop_matches_lock_claim(
    voucher: &Voucher,
    hop_index: usize,
    causal_outputs: &BTreeMap<String, CausalOutputProof>,
    init_mig_sig: Option<[u8; 64]>,
    claimed_child_lock: &[u8; 32],
    claimed_entry_hash: &[u8; 32],
) -> bool {
    let Some(hop_tx) = voucher.transactions.get(hop_index) else {
        return false;
    };
    let Ok(local_t_id) = crypto::decode_bs58_fixed::<32>(&hop_tx.t_id, "hop.t_id") else {
        return false;
    };
    if local_t_id != *claimed_child_lock {
        return false;
    }
    compute_expected_hop_lock(voucher, hop_index, causal_outputs, init_mig_sig)
        .is_ok_and(|exp| exp.expected_entry_hash == *claimed_entry_hash)
}

/// Checks whether local hop `hop_index` of `voucher` matches a winning 701-byte L2 `LockEntry`
/// (`#8a`/`#8b`), including an uncached fallback comparing the deterministic AEAD payload directly.
pub fn local_hop_matches_l2_entry(
    voucher: &Voucher,
    hop_index: usize,
    causal_outputs: &BTreeMap<String, CausalOutputProof>,
    init_mig_sig: Option<[u8; 64]>,
    entry: &LockEntry,
) -> bool {
    let Ok(entry_eh) = entry.entry_hash() else {
        return false;
    };
    let Some(hop_tx) = voucher.transactions.get(hop_index) else {
        return false;
    };
    let Ok(local_t_id) = crypto::decode_bs58_fixed::<32>(&hop_tx.t_id, "hop.t_id") else {
        return false;
    };
    if local_t_id != entry.child_lock {
        return false;
    }
    if causal_outputs.contains_key(&hop_tx.t_id) && (hop_index > 0 || init_mig_sig.is_some()) {
        return compute_expected_hop_lock(voucher, hop_index, causal_outputs, init_mig_sig)
            .is_ok_and(|exp| {
                exp.slot == entry.slot
                    && exp.child_lock == entry.child_lock
                    && exp.expected_entry_hash == entry_eh
            });
    }
    let Some(anchor_id) = voucher.layer2_anchor else {
        return false;
    };
    let causal = entry.causal_proof(anchor_id);
    if let Some(cached_causal) = causal_outputs.get(&hop_tx.t_id)
        && *cached_causal != causal
    {
        return false;
    }
    if crate::services::l2_causality::validate_output_proof(voucher, hop_tx, &causal).is_err() {
        return false;
    }
    if hop_index == 0 {
        if let Some(rms) = init_mig_sig {
            if entry.root_mig_sig != Some(rms) {
                return false;
            }
        } else if entry.root_mig_sig.is_none() {
            return false;
        }
    } else if entry.root_mig_sig.is_some() {
        return false;
    }
    encrypt_hop_payload_for_tx(voucher, hop_index, &anchor_id)
        .is_ok_and(|local_payload| local_payload == entry.encrypted_payload)
}

/// Scans `receipts` for two validly signed `FirstWrite` claims by the same `lock_pub` on the
/// same `slot` and `manifest_revision` committing distinct `(child_lock, entry_hash)` values.
pub fn detect_equivocation(receipts: &[LockReceipt]) -> Option<EquivocationProof> {
    for i in 0..receipts.len() {
        let a = &receipts[i];
        if a.kind != LockReceiptKind::FirstWrite || !a.verify_signature() {
            continue;
        }
        for b in &receipts[i + 1..] {
            if b.kind != LockReceiptKind::FirstWrite
                || b.lock_pub != a.lock_pub
                || b.bucket != a.bucket
                || b.slot != a.slot
                || b.manifest_revision != a.manifest_revision
                || (b.child_lock == a.child_lock && b.entry_hash == a.entry_hash)
            {
                continue;
            }
            let proof = EquivocationProof {
                receipt_a: a.clone(),
                receipt_b: b.clone(),
            };
            if proof.verify().is_ok() {
                return Some(proof);
            }
        }
    }
    None
}

type SlotChildPair = ([u8; 32], [u8; 32]);
type HopChildIndex = (
    Vec<SlotChildPair>,
    std::collections::HashMap<[u8; 32], [u8; 32]>,
);

fn build_hop_expected_child_map(
    voucher: &Voucher,
    anchor_id: &[u8; 32],
) -> Result<HopChildIndex, String> {
    let mut ordered = Vec::with_capacity(voucher.transactions.len());
    let mut map = std::collections::HashMap::with_capacity(voucher.transactions.len());
    for tx in &voucher.transactions {
        let ds_tag = derive_challenge_tag_bytes(tx)
            .map_err(|_| "failed to derive challenge ds_tag for voucher hop".to_string())?;
        let child_lock = crypto::decode_bs58_fixed::<32>(&tx.t_id, "tx.t_id")
            .map_err(|_| "invalid tx.t_id in voucher chain".to_string())?;
        let slot = derive_slot(anchor_id, &ds_tag);
        ordered.push((slot, child_lock));
        map.insert(slot, child_lock);
    }
    Ok((ordered, map))
}

fn filter_verified_all_revision_receipts(
    receipts: &[LockReceipt],
    manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    hop_expected_child: &std::collections::HashMap<[u8; 32], [u8; 32]>,
) -> Vec<LockReceipt> {
    receipts
        .iter()
        .filter(|r| {
            r.manifest_revision >= 1
                && r.manifest_revision <= manifest.revision
                && hop_expected_child.contains_key(&r.slot)
                && r.bucket == derive_bucket(anchor_id, &r.lock_pub)
                && (r.kind != LockReceiptKind::FirstWrite || r.write_seq > 0)
                && manifest
                    .committee_for_revision(r.manifest_revision)
                    .is_ok_and(|c| c.contains(&r.lock_pub))
                && r.verify_signature()
        })
        .cloned()
        .collect()
}

/// Single canonical Law-2 chain checkout verifier (`CORE_STABILITY_SPEC.md` §2.2, #1, #2a, B2).
///
/// Checks EVERY unfinalized hop `0..=k` of `voucher` (any hop not already matching an exact
/// `(slot, child_lock, expected_entry_hash)` entry in `already_finalized_hops`) under the SAME
/// full Green-Rule (`#FirstWrite >= Q`, `#trusted >= N - Q + 1`, exact deterministic
/// `expected_entry_hash`, `0` Dual-QC, `retention_covers`, plus per-server Byzantine exclusion)
/// strictly against the active manifest revision (`manifest.revision`).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_voucher_chain_checkout(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    expected_hops: &[ExpectedHopLock],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    expected_recipient_nonce: &[u8; 32],
    receipts: &[LockReceipt],
    competing_entries: &[LockEntry],
    policy: CheckoutTrustPolicy<'_>,
) -> L2ProcessingOutcome {
    evaluate_voucher_chain_checkout_with_nonce(
        voucher,
        manifest,
        expected_hops,
        already_finalized_hops,
        Some(expected_recipient_nonce),
        receipts,
        competing_entries,
        policy,
        None,
    )
    .0
}

/// Variant of [`evaluate_voucher_chain_checkout`] accepting caller-supplied bucket-scoped
/// equivocating server keys (`#2a`) discovered on sibling receipts in the same bundle.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_voucher_chain_checkout_with_excluded(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    expected_hops: &[ExpectedHopLock],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    expected_recipient_nonce: &[u8; 32],
    receipts: &[LockReceipt],
    competing_entries: &[LockEntry],
    policy: CheckoutTrustPolicy<'_>,
    extra_excluded_pubs: Option<&std::collections::HashSet<LockPubKey>>,
) -> L2ProcessingOutcome {
    evaluate_voucher_chain_checkout_with_nonce(
        voucher,
        manifest,
        expected_hops,
        already_finalized_hops,
        Some(expected_recipient_nonce),
        receipts,
        competing_entries,
        policy,
        extra_excluded_pubs,
    )
    .0
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_voucher_chain_checkout_with_nonce(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    expected_hops: &[ExpectedHopLock],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    expected_recipient_nonce: Option<&[u8; 32]>,
    receipts: &[LockReceipt],
    competing_entries: &[LockEntry],
    policy: CheckoutTrustPolicy<'_>,
    extra_excluded_pubs: Option<&std::collections::HashSet<LockPubKey>>,
) -> (L2ProcessingOutcome, Option<usize>) {
    let Some(anchor_id) = voucher.layer2_anchor else {
        return (L2ProcessingOutcome::OfflineOnly, None);
    };
    let chain_report = match validate_external_manifest(&anchor_id, manifest, Some(voucher)) {
        Ok(report) => report,
        Err(err) => {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: err.to_string(),
                },
                None,
            );
        }
    };
    let Ok(committee) = manifest.committee() else {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "invalid AnchorManifest committee".to_string(),
            },
            None,
        );
    };
    let Some(init_del_str) = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
    else {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "init transaction missing deletable_at".to_string(),
            },
            None,
        );
    };
    let Ok(init_del_ms) = crate::services::utils::parse_timestamp_ms(init_del_str) else {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "invalid init.deletable_at timestamp".to_string(),
            },
            None,
        );
    };
    if expected_recipient_nonce.is_some_and(|n| *n == [0u8; 32]) {
        return (
            L2ProcessingOutcome::Yellow {
                reason: "missing non-zero recipient_nonce".to_string(),
            },
            None,
        );
    }

    let (ordered_hops, hop_expected_child) = match build_hop_expected_child_map(voucher, &anchor_id)
    {
        Ok(res) => res,
        Err(reason) => return (L2ProcessingOutcome::Quarantined { reason }, None),
    };
    if expected_hops.is_empty() || expected_hops.len() != ordered_hops.len() {
        return (
            L2ProcessingOutcome::Quarantined {
                reason: "expected_hops length mismatches voucher transaction chain".to_string(),
            },
            None,
        );
    }
    for (hop, &(exp_slot, exp_child)) in expected_hops.iter().zip(ordered_hops.iter()) {
        if hop.slot != exp_slot || hop.child_lock != exp_child {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: "expected_hops slot/child_lock mismatches voucher transaction chain"
                        .to_string(),
                },
                None,
            );
        }
    }

    let all_revision_receipts =
        filter_verified_all_revision_receipts(receipts, manifest, &anchor_id, &hop_expected_child);
    let empty_excluded = std::collections::HashSet::new();
    if let Some((conflict_hop_idx, _, reason)) = detect_proven_chain_conflict(
        expected_hops,
        manifest,
        init_del_ms,
        &all_revision_receipts,
        already_finalized_hops,
        &empty_excluded,
        false,
    ) {
        return (
            L2ProcessingOutcome::Quarantined { reason },
            Some(conflict_hop_idx),
        );
    }

    let active_receipts: Vec<LockReceipt> = all_revision_receipts
        .iter()
        .filter(|r| r.manifest_revision == manifest.revision)
        .cloned()
        .collect();

    // Per-server Byzantine exclusion (#1a/#1c): exclude ONLY servers that signed wrong
    // retain_until_quarter or true FirstWrite equivocations (`detect_all_equivocations`).
    // Honest servers legitimately emit FirstWrite(B) + ConflictSeen(B) or multiple ConflictSeen
    // claims across locked branches; those must NEVER trigger exclusion.
    let mut excluded_pubs = detect_equivocations_for_anchor(&anchor_id, receipts);
    if let Some(extra) = extra_excluded_pubs {
        excluded_pubs.extend(extra.iter().copied());
    }
    for r in &active_receipts {
        if r.retain_until_quarter != manifest.retain_until_quarter
            || !retention_covers(init_del_ms, r.retain_until_quarter)
        {
            excluded_pubs.insert(r.lock_pub);
        }
    }

    let effective_policy = if chain_report.cosigner_protection_reduced {
        CheckoutTrustPolicy {
            trusted_guarantor_ids: &[],
            ..policy
        }
    } else {
        policy
    };
    let trusted =
        effective_trusted_servers_for_entries(voucher, &manifest.servers, effective_policy);
    let trusted_set: std::collections::HashSet<LockPubKey> = trusted.iter().copied().collect();
    let needed_trusted = committee.needed_trusted();
    let threshold = usize::from(committee.threshold);

    let mut yellow_reason: Option<String> = None;
    // CommitSigGreenRule (#1 / RotationTrustChain.tla): EVERY historical committee rotation step
    // must carry >= prev_comm.needed_trusted() commit_sigs from servers trusted under that
    // predecessor committee (`prev_servers`). Set `yellow_reason` before the hop loop so any Red
    // (`Quarantined`) conflict still takes precedence over Yellow.
    for cert in &manifest.migration_chain {
        let prev_rev = cert.proposal.from_rev;
        let Some(prev_idx) = usize::try_from(prev_rev.saturating_sub(1)).ok() else {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: "historical committee revision overflow".to_string(),
                },
                None,
            );
        };
        let (Some(prev_comm), Ok(prev_servers)) = (
            chain_report.historical_committees.get(prev_idx),
            manifest.servers_for_revision(prev_rev),
        ) else {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: format!(
                        "missing verified committee for historical revision {prev_rev}"
                    ),
                },
                None,
            );
        };
        let prev_trusted_set: std::collections::HashSet<LockPubKey> =
            effective_trusted_servers_for_entries(voucher, prev_servers, effective_policy)
                .into_iter()
                .collect();
        let trusted_commit_sigs: std::collections::HashSet<LockPubKey> = cert
            .commit_sigs
            .iter()
            .filter(|cs| {
                prev_trusted_set.contains(&cs.lock_pub) && !excluded_pubs.contains(&cs.lock_pub)
            })
            .map(|cs| cs.lock_pub)
            .collect();
        let needed_prev_trusted = prev_comm.needed_trusted();
        if trusted_commit_sigs.len() < needed_prev_trusted {
            yellow_reason.get_or_insert_with(|| {
                format!(
                    "Historical committee rotation {}->{} trusted commit signatures ({}/{}) below threshold",
                    cert.proposal.from_rev,
                    cert.proposal.to_rev,
                    trusted_commit_sigs.len(),
                    needed_prev_trusted
                )
            });
            break;
        }
    }
    let target_idx = expected_hops.len() - 1;
    let mut confirmed_hop_qcs: Vec<QuorumCertificate> = Vec::new();

    for (idx, hop) in expected_hops.iter().enumerate() {
        let is_target = idx == target_idx;
        let slot_hex = hex::encode(hop.slot);
        let expected_finalized = crate::models::profile::FinalizedHopEntry {
            child_lock: hex::encode(hop.child_lock),
            entry_hash: hex::encode(hop.expected_entry_hash),
        };
        if let Some(existing) = already_finalized_hops.and_then(|m| m.get(&slot_hex))
            && *existing != expected_finalized
        {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: "hop mismatches locally Green-finalized entry_hash or child_lock"
                        .to_string(),
                },
                Some(idx),
            );
        }

        let hop_ds_tag = voucher
            .transactions
            .get(idx)
            .and_then(|tx| derive_challenge_tag_bytes(tx).ok());
        let has_verified_competing_entry = hop_ds_tag.is_some_and(|ds_tag| {
            competing_entries.iter().any(|entry| {
                entry.slot == hop.slot
                    && verify_competing_causal_conflict(
                        &anchor_id,
                        &ds_tag,
                        entry,
                        voucher,
                        Some(&hop.expected_entry_hash),
                        Some(&manifest.authority.creator_mig_pub),
                        0,
                    )
                    .is_ok()
            })
        });

        let mut matching_receipts: Vec<LockReceipt> = Vec::new();
        let mut matching_pubs: std::collections::HashSet<LockPubKey> =
            std::collections::HashSet::new();
        let mut conflicting_pubs: std::collections::HashSet<LockPubKey> =
            std::collections::HashSet::new();

        for r in &active_receipts {
            if r.slot != hop.slot || excluded_pubs.contains(&r.lock_pub) {
                continue;
            }
            if r.kind == LockReceiptKind::ConflictSeen
                || r.child_lock != hop.child_lock
                || r.entry_hash != hop.expected_entry_hash
            {
                conflicting_pubs.insert(r.lock_pub);
                continue;
            }
            let nonce_ok = if is_target {
                match expected_recipient_nonce {
                    Some(exp_nonce) => r.recipient_nonce == *exp_nonce,
                    None => r.recipient_nonce != [0u8; 32],
                }
            } else {
                r.recipient_nonce != [0u8; 32]
            };
            if nonce_ok && matching_pubs.insert(r.lock_pub) {
                matching_receipts.push(r.clone());
            }
        }
        matching_receipts.retain(|r| !conflicting_pubs.contains(&r.lock_pub));
        matching_pubs.retain(|pk| !conflicting_pubs.contains(pk));

        let trusted_matching = matching_pubs
            .iter()
            .filter(|pk| trusted_set.contains(*pk))
            .count();
        let hop_passes_green =
            matching_pubs.len() >= threshold && trusted_matching >= needed_trusted;
        let has_trusted_or_quorum_conflict = conflicting_pubs.len() >= threshold
            || conflicting_pubs.iter().any(|pk| trusted_set.contains(pk));

        if is_target {
            if has_verified_competing_entry || has_trusted_or_quorum_conflict {
                return (
                    L2ProcessingOutcome::Quarantined {
                        reason:
                            "ConflictSeen, equivocation, wrong child_lock, or retention violation"
                                .to_string(),
                    },
                    Some(idx),
                );
            }
            if !hop_passes_green {
                yellow_reason.get_or_insert_with(|| {
                    format!(
                        "Quorum ({}/{}) or trusted server requirement ({}) not met",
                        committee.threshold,
                        committee.members.len(),
                        needed_trusted
                    )
                });
                continue;
            }
        } else {
            // Law 2: Ancestor hop must pass the EXACT same active-revision Green-Rule + exact
            // `expected_entry_hash`. A minority server conflict/stale entry is healed ONLY when
            // the active revision achieves full Green-Rule for `expected_entry_hash`.
            if !hop_passes_green && (has_verified_competing_entry || has_trusted_or_quorum_conflict)
            {
                return (
                    L2ProcessingOutcome::Quarantined {
                        reason:
                            "ConflictSeen, equivocation, wrong child_lock, or retention violation"
                                .to_string(),
                    },
                    Some(idx),
                );
            }
            if !hop_passes_green {
                yellow_reason.get_or_insert_with(|| {
                    format!(
                        "Ancestor hop {idx} quorum ({}/{}) or trusted server requirement ({}) not met",
                        committee.threshold,
                        committee.members.len(),
                        needed_trusted
                    )
                });
                continue;
            }
        }

        let qc = QuorumCertificate {
            slot: hop.slot,
            child_lock: hop.child_lock,
            receipts: matching_receipts,
        };
        if let Err(err) = qc.verify_with_anchor_and_revision(
            &committee,
            &anchor_id,
            manifest.retain_until_quarter,
            manifest.revision,
        ) {
            return (
                L2ProcessingOutcome::Quarantined {
                    reason: format!("QuorumCertificate verification failed: {err}"),
                },
                Some(idx),
            );
        }
        confirmed_hop_qcs.push(qc);
    }

    if let Some(reason) = yellow_reason {
        return (L2ProcessingOutcome::Yellow { reason }, None);
    }

    // Place target hop QC first (canonical tip priority) and cap to MAX_QUORUM_CERTIFICATES_PER_VOUCHER.
    confirmed_hop_qcs.reverse();
    confirmed_hop_qcs
        .truncate(crate::services::bundle_processor::MAX_QUORUM_CERTIFICATES_PER_VOUCHER);
    (
        L2ProcessingOutcome::Confirmed {
            quorum_certificates: confirmed_hop_qcs,
        },
        None,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::ValidationError;
    use crate::models::profile::PublicProfile;
    use crate::models::voucher::{NewVoucherData, ValueDefinition};
    use crate::test_utils::ACTORS;
    use humoco_proto::{AnchorAuthority, encode_quarter, quarter_of_timestamp_ms};

    fn attach_guarantor_sig(voucher: &mut Voucher) {
        voucher
            .signatures
            .push(crate::models::voucher::VoucherSignature {
                voucher_id: voucher.voucher_id.clone(),
                signature_id: "test-guarantor-sig-1".to_string(),
                signer_id: ACTORS.guarantor1.identity.user_id.clone(),
                signature: "test-guarantor-sig".to_string(),
                signature_time: voucher.creation_date.clone(),
                role: "guarantor".to_string(),
                details: None,
                statement: None,
            });
    }

    fn sample_manifest_with_keys(
        creator_sk: &SigningKey,
        g_sk: &SigningKey,
        server_sks: &[(SigningKey, NominatedBy)],
        threshold: u8,
        retain_q: u16,
    ) -> AnchorManifest {
        AnchorManifest {
            revision: 1,
            threshold,
            servers: server_sks
                .iter()
                .enumerate()
                .map(|(i, (sk, role))| {
                    crate::test_utils::signed_server_entry(
                        format!("https://s{i}.example/sync.php"),
                        format!("https://s{i}.example/locks"),
                        sk,
                        sk.verifying_key().to_bytes(),
                        *role,
                    )
                })
                .collect(),
            authority: AnchorAuthority {
                creator_mig_pub: creator_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![g_sk.verifying_key().to_bytes()],
            },
            migration_chain: vec![],
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: retain_q,
        }
    }

    fn sign_receipt(
        sk: &SigningKey,
        kind: LockReceiptKind,
        anchor_id: &[u8; 32],
        slot_lock_hash: ([u8; 32], [u8; 32], [u8; 32]),
        retain_q: u16,
        recipient_nonce: [u8; 32],
    ) -> LockReceipt {
        let (slot, child_lock, entry_hash) = slot_lock_hash;
        let lock_pub = sk.verifying_key().to_bytes();
        let mut r = LockReceipt {
            kind,
            lock_pub,
            bucket: derive_bucket(anchor_id, &lock_pub),
            slot,
            child_lock,
            entry_hash,
            retain_until_quarter: retain_q,
            manifest_revision: 1,
            write_seq: 1,
            bucket_head: [0x22; 32],
            recipient_nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        r
    }

    #[test]
    fn test_hop_aead_roundtrip_and_tamper_rejected() {
        let anchor_id = [0x11; 32];
        let voucher_secret = [0x19; 32];
        let ds_tag = [0x22; 32];
        let slot = derive_slot(&anchor_id, &ds_tag);
        let child_lock = [0x33; 32];
        let sender_pub = [0x44; 32];

        let pt = HopPlaintextPayload {
            is_genesis: false,
            non_redeemable_test_voucher: false,
            l2_voucher_id: [0x55; 32],
            commitment_c: [0x66; 32],
            trap_p: [0x77; 32],
            sigma_c: [0x78; 32],
            sigma_z_x: [0x79; 32],
            sigma_z_h: [0x7A; 32],
            privacy_guard_hash: Some([0x88; 32]),
            encrypted_timestamp: 123_456_789,
            created_at_ms: 1_760_000_000_000,
            deletable_at_ms: None,
            layer2_signature: [0x99; 64],
        };

        let blob = encrypt_hop_payload(
            &anchor_id,
            &voucher_secret,
            &ds_tag,
            &slot,
            &child_lock,
            &sender_pub,
            &pt,
        )
        .expect("AEAD encrypt must succeed");
        let entry = LockEntry {
            slot,
            parent_slot: [0xAA; 32],
            output_branch: 0,
            depth: 1,
            child_lock,
            sender_pubkey: sender_pub,
            receiver_pubkey_hash: [0xBB; 32],
            change_pubkey_hash: None,
            causal_sig: [0xCC; 64],
            root_mig_sig: None,
            encrypted_payload: blob,
            pow_nonce: 0,
        };
        let dec = decrypt_hop_payload(&anchor_id, &voucher_secret, &ds_tag, &entry)
            .expect("AEAD decrypt must pass");
        assert_eq!(dec, pt);

        // Invariant: wrong L1 voucher_secret fails AEAD decryption even with identical L2 wire metadata.
        let mut wrong_secret = voucher_secret;
        wrong_secret[0] ^= 0x01;
        assert!(matches!(
            decrypt_hop_payload(&anchor_id, &wrong_secret, &ds_tag, &entry),
            Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(ref msg)
            )) if msg.contains("hop AEAD decryption or authentication failed")
        ));

        // Invariant: ciphertext bit-flips and AAD (`child_lock`) tampering must fail AEAD authentication.
        let mut tampered = entry.clone();
        tampered.encrypted_payload[30] ^= 0x01;
        assert!(matches!(
            decrypt_hop_payload(&anchor_id, &voucher_secret, &ds_tag, &tampered),
            Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(ref msg)
            )) if msg.contains("hop AEAD decryption or authentication failed")
        ));

        // Deterministic nonce check: mutating child_lock in AAD or using wrong slot fails.
        let mut wrong_child = entry.clone();
        wrong_child.child_lock[0] ^= 0xFF;
        assert!(matches!(
            decrypt_hop_payload(&anchor_id, &voucher_secret, &ds_tag, &wrong_child),
            Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(ref msg)
            )) if msg.contains("hop AEAD decryption or authentication failed")
        ));
    }

    #[test]
    fn test_evaluate_bundle_checkout_retention_and_lucke03_creator_isolation() {
        let creator_mig_sk = SigningKey::from_bytes(&[10; 32]);
        let g_mig_sk = SigningKey::from_bytes(&[11; 32]);
        let s1 = SigningKey::from_bytes(&[1; 32]);
        let s2 = SigningKey::from_bytes(&[2; 32]);
        let s3 = SigningKey::from_bytes(&[3; 32]);

        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_mig_sk,
            &g_mig_sk,
            &[
                (s1.clone(), NominatedBy::Creator),
                (s2.clone(), NominatedBy::Cosigner(0)),
                (s3.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();

        let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".to_string(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".to_string()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();
        attach_guarantor_sig(&mut voucher);

        let init = &voucher.transactions[0];
        let del_ms =
            crate::services::utils::parse_timestamp_ms(init.deletable_at.as_deref().unwrap())
                .unwrap();
        assert!(quarter_of_timestamp_ms(del_ms).unwrap() <= retain_q);

        let slot = derive_slot(
            &anchor_id,
            &crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap(),
        );
        let child_lock = crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap();
        let nonce = [0x42; 32];
        let eh = [0x77; 32];

        // s1 (Creator-nominated) + s2 (Guarantor-nominated):
        // Under LÜCKE-03, foreign merchant (Bob) trusting s1+s2 via contact cards does NOT auto-trust s1!
        // With only s2 trusted (1 < needed_trusted = 2 for 2/3), checkout MUST yield Yellow!
        let r1 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );
        let r2 = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );
        let r3 = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );

        let base_trusted = vec![
            s1.verifying_key().to_bytes(),
            s2.verifying_key().to_bytes(),
            s3.verifying_key().to_bytes(),
        ];
        let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
        let expected_hops = vec![ExpectedHopLock {
            slot,
            child_lock,
            expected_entry_hash: eh,
        }];
        let out_yellow = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r1.clone(), r2.clone()],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &base_trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &trusted_g,
            },
        );
        assert!(matches!(out_yellow, L2ProcessingOutcome::Yellow { .. }));

        // Independently pinning s1 OR receiving s2+s3 (both Guarantor) yields Green!
        let out_green = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r2, r3],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &base_trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &trusted_g,
            },
        );
        assert!(matches!(out_green, L2ProcessingOutcome::Confirmed { .. }));
    }

    #[test]
    fn test_detect_equivocation_extracts_proof() {
        let sk = SigningKey::from_bytes(&[9; 32]);
        let anchor_id = [0x01; 32];
        let slot = [0x02; 32];
        let r_a = sign_receipt(
            &sk,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, [0xAA; 32], [0x10; 32]),
            8159,
            [0x31; 32],
        );
        let r_b = sign_receipt(
            &sk,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, [0xBB; 32], [0x20; 32]),
            8159,
            [0x32; 32],
        );
        let proof = detect_equivocation(&[r_a, r_b]).expect("must detect equivocation");
        assert_eq!(proof.verify().unwrap(), sk.verifying_key().to_bytes());
    }

    #[test]
    fn test_detect_equivocation_ignores_cross_revision_first_writes() {
        let sk = SigningKey::from_bytes(&[9; 32]);
        let anchor_id = [0x01; 32];
        let slot = [0x02; 32];
        let r_rev1 = sign_receipt(
            &sk,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, [0xAA; 32], [0x10; 32]),
            8159,
            [0x31; 32],
        );
        let lock_pub = sk.verifying_key().to_bytes();
        let mut r_rev2 = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub,
            bucket: derive_bucket(&anchor_id, &lock_pub),
            slot,
            child_lock: [0xBB; 32],
            entry_hash: [0x20; 32],
            retain_until_quarter: 8159,
            manifest_revision: 2,
            write_seq: 1,
            bucket_head: [0x22; 32],
            recipient_nonce: [0x32; 32],
            sig: [0; 64],
        };
        r_rev2.sig = sk.sign(&r_rev2.digest()).to_bytes();
        assert!(
            detect_equivocation(&[r_rev1, r_rev2]).is_none(),
            "cross-revision FirstWrite receipts cannot form an equivocation proof"
        );
    }

    #[test]
    fn test_hop_plaintext_payload_genesis_partial_proof_rejected() {
        let base_genesis = HopPlaintextPayload {
            is_genesis: true,
            non_redeemable_test_voucher: false,
            l2_voucher_id: [0x11; 32],
            commitment_c: [0u8; 32],
            trap_p: [0u8; 32],
            sigma_c: [0u8; 32],
            sigma_z_x: [0u8; 32],
            sigma_z_h: [0u8; 32],
            privacy_guard_hash: None,
            encrypted_timestamp: 42,
            created_at_ms: 1_700_000_000_000,
            deletable_at_ms: Some(1_800_000_000_000),
            layer2_signature: [0x55; 64],
        };
        let encoded_ok = base_genesis.to_bytes().expect("all-zero genesis passes");
        assert_eq!(
            HopPlaintextPayload::from_bytes(&encoded_ok)
                .expect("decode ok")
                .l2_voucher_id,
            [0x11; 32]
        );

        // Set exactly one field non-zero (and also test 1 zero + 4 non-zero) across all 5 proof slots.
        for idx in 0..5 {
            let mut single_nonzero = base_genesis.clone();
            match idx {
                0 => single_nonzero.commitment_c = [1u8; 32],
                1 => single_nonzero.trap_p = [1u8; 32],
                2 => single_nonzero.sigma_c = [1u8; 32],
                3 => single_nonzero.sigma_z_x = [1u8; 32],
                _ => single_nonzero.sigma_z_h = [1u8; 32],
            }
            assert!(matches!(
                single_nonzero.to_bytes(),
                Err(VoucherCoreError::Validation(
                    ValidationError::SecurityViolation(_)
                ))
            ));

            let mut raw = encoded_ok;
            let offset = 33 + idx * 32;
            raw[offset..offset + 32].fill(1u8);
            assert!(matches!(
                HopPlaintextPayload::from_bytes(&raw),
                Err(VoucherCoreError::Validation(
                    ValidationError::SecurityViolation(_)
                ))
            ));
        }
    }

    #[test]
    fn test_hop_plaintext_payload_spend_partial_zero_proof_rejected() {
        let base_spend = HopPlaintextPayload {
            is_genesis: false,
            non_redeemable_test_voucher: false,
            l2_voucher_id: [0x22; 32],
            commitment_c: [1u8; 32],
            trap_p: [2u8; 32],
            sigma_c: [3u8; 32],
            sigma_z_x: [4u8; 32],
            sigma_z_h: [5u8; 32],
            privacy_guard_hash: Some([9u8; 32]),
            encrypted_timestamp: 99,
            created_at_ms: 1_700_000_000_000,
            deletable_at_ms: None,
            layer2_signature: [0x66; 64],
        };
        let encoded_ok = base_spend.to_bytes().expect("all-nonzero spend passes");
        assert_eq!(
            HopPlaintextPayload::from_bytes(&encoded_ok)
                .expect("decode ok")
                .privacy_guard_hash,
            Some([9u8; 32])
        );

        for idx in 0..5 {
            let mut single_zero = base_spend.clone();
            match idx {
                0 => single_zero.commitment_c = [0u8; 32],
                1 => single_zero.trap_p = [0u8; 32],
                2 => single_zero.sigma_c = [0u8; 32],
                3 => single_zero.sigma_z_x = [0u8; 32],
                _ => single_zero.sigma_z_h = [0u8; 32],
            }
            assert!(matches!(
                single_zero.to_bytes(),
                Err(VoucherCoreError::Validation(
                    ValidationError::SecurityViolation(_)
                ))
            ));

            let mut raw = encoded_ok;
            let offset = 33 + idx * 32;
            raw[offset..offset + 32].fill(0u8);
            assert!(matches!(
                HopPlaintextPayload::from_bytes(&raw),
                Err(VoucherCoreError::Validation(
                    ValidationError::SecurityViolation(_)
                ))
            ));
        }
    }

    #[test]
    fn test_calculate_l2_payload_hash_raw_kat_and_field_sensitivity() {
        use sha3::{Digest, Sha3_256};

        let digest = calculate_l2_payload_hash_raw(
            "vid-01",
            "ds-02",
            &[0x11u8; 32],
            &[0x22u8; 32],
            "c-03",
            "p-04",
            "sc-05",
            "zx-06",
            "zh-07",
            123_456_789,
            1_700_000_000_000,
            Some("2099-01-01T00:00:00Z"),
            "pg-08",
            false,
        );

        let ts_bytes = 123_456_789u128.to_le_bytes();
        let ms_bytes = 1_700_000_000_000u64.to_le_bytes();
        let slices: &[&[u8]] = &[
            b"HMC_TX_AUTH_V5",
            b"vid-01",
            b"ds-02",
            &[0x11u8; 32],
            &[0x22u8; 32],
            b"c-03",
            b"p-04",
            b"sc-05",
            b"zx-06",
            b"zh-07",
            &ts_bytes,
            &ms_bytes,
            b"2099-01-01T00:00:00Z",
            b"pg-08",
        ];
        let mut ref_hasher = Sha3_256::new();
        for s in slices {
            ref_hasher.update((s.len() as u32).to_le_bytes());
            ref_hasher.update(s);
        }
        let expected: [u8; 32] = ref_hasher.finalize().into();
        assert_eq!(digest, expected);
        assert_ne!(digest, [0u8; 32]);
        assert_ne!(digest, [1u8; 32]);
    }

    #[test]
    fn test_hop_plaintext_payload_rejects_spend_deletable_at_ms() {
        let mut payload = HopPlaintextPayload {
            is_genesis: false,
            non_redeemable_test_voucher: false,
            l2_voucher_id: [0x22; 32],
            commitment_c: [1u8; 32],
            trap_p: [2u8; 32],
            sigma_c: [3u8; 32],
            sigma_z_x: [4u8; 32],
            sigma_z_h: [5u8; 32],
            privacy_guard_hash: None,
            encrypted_timestamp: 99,
            created_at_ms: 1_700_000_000_000,
            deletable_at_ms: None,
            layer2_signature: [0x66; 64],
        };
        let ok_bytes = payload
            .to_bytes()
            .expect("spend with None deletable_at_ms passes");

        payload.deletable_at_ms = Some(1_800_000_000_000);
        assert!(matches!(
            payload.to_bytes(),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        let mut raw = ok_bytes;
        raw[249..257].copy_from_slice(&1_800_000_000_000u64.to_le_bytes());
        assert!(matches!(
            HopPlaintextPayload::from_bytes(&raw),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }

    #[test]
    fn test_is_past_l2_retention_ms_offline_n0_and_l2_cutoff() {
        let mut v = Voucher {
            layer2_anchor: None,
            transactions: vec![Transaction {
                t_type: "init".into(),
                deletable_at: Some("2026-06-01T00:00:00Z".into()),
                ..Transaction::default()
            }],
            ..Voucher::default()
        };
        let late_ms = 2_000_000_000_000u64; // year 2033, far past 2026 deletable_at
        assert!(
            !is_past_l2_retention_ms(&v, None, late_ms).unwrap(),
            "offline N=0 voucher must never report past L2 retention"
        );
        v.layer2_anchor = Some([0xAB; 32]);
        assert!(
            is_past_l2_retention_ms(&v, None, late_ms).unwrap(),
            "anchored voucher past deletable_at cutoff must report past retention"
        );
        assert!(
            !is_past_l2_retention_ms(&v, None, 1_767_225_600_000).unwrap(),
            "anchored voucher before deletable_at must report false"
        );
    }

    fn dummy_lock_entry(anchor_id: &[u8; 32], ds_seed: u8) -> LockEntry {
        LockEntry {
            slot: derive_slot(anchor_id, &[ds_seed; 32]),
            parent_slot: [0u8; 32],
            output_branch: 0,
            depth: 0,
            child_lock: [ds_seed; 32],
            sender_pubkey: [0x44; 32],
            receiver_pubkey_hash: [0x55; 32],
            change_pubkey_hash: None,
            causal_sig: [0x66; 64],
            root_mig_sig: Some([0x77; 64]),
            encrypted_payload: [0u8; 361],
            pow_nonce: 0,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_custom_receipt(
        sk: &SigningKey,
        kind: LockReceiptKind,
        lock_pub: LockPubKey,
        bucket: [u8; 32],
        slot_lock_hash: ([u8; 32], [u8; 32], [u8; 32]),
        retain_until_quarter: u16,
        manifest_revision: u64,
        write_seq: u64,
        recipient_nonce: [u8; 32],
    ) -> LockReceipt {
        let (slot, child_lock, entry_hash) = slot_lock_hash;
        let mut r = LockReceipt {
            kind,
            lock_pub,
            bucket,
            slot,
            child_lock,
            entry_hash,
            retain_until_quarter,
            manifest_revision,
            write_seq,
            bucket_head: [0x22; 32],
            recipient_nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        r
    }

    #[test]
    fn test_build_per_server_chunked_batch_requests_filters_cross_anchor_and_preserves_collected_head()
     {
        let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
        let g_sk = SigningKey::from_bytes(&[0x22; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let m_a = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1_sk.clone(), NominatedBy::Creator),
                (s2_sk.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_a = m_a.rev1_anchor_id().unwrap();
        let anchor_b = [0xEE; 32];
        let s1_pub = s1_sk.verifying_key().to_bytes();
        let s2_pub = s2_sk.verifying_key().to_bytes();

        let entry_0 = dummy_lock_entry(&anchor_a, 0x01);
        let entry_1 = dummy_lock_entry(&anchor_a, 0x02);
        let slot_tuple_0 = (
            entry_0.slot,
            entry_0.child_lock,
            entry_0.entry_hash().unwrap(),
        );
        let nonce = [0x99; 32];

        let r_cross_b_99 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            derive_bucket(&anchor_b, &s1_pub),
            slot_tuple_0,
            retain_q,
            1,
            99,
            nonce,
        );
        let r_s2_a_7 = sign_custom_receipt(
            &s2_sk,
            LockReceiptKind::FirstWrite,
            s2_pub,
            derive_bucket(&anchor_a, &s2_pub),
            slot_tuple_0,
            retain_q,
            1,
            7,
            nonce,
        );
        let r_s1_a_5 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            derive_bucket(&anchor_a, &s1_pub),
            slot_tuple_0,
            retain_q,
            1,
            5,
            nonce,
        );

        let mut known_heads = HashMap::new();
        known_heads.insert(s1_pub, r_cross_b_99);
        known_heads.insert(s2_pub, r_s2_a_7.clone());

        // 1. With no collected receipts, cross-anchor known_head for S1 must become None, while S2 stays.
        let waves = build_per_server_chunked_batch_requests(
            &anchor_a,
            &m_a,
            &[],
            &[entry_0.clone(), entry_1.clone()],
            &nonce,
            &known_heads,
            &[],
            &[],
            false,
            0,
        )
        .unwrap();
        let s1_req = waves[0]
            .iter()
            .find(|(s, _)| s.lock_pub == s1_pub)
            .unwrap()
            .1
            .clone();
        let s2_req = waves[0]
            .iter()
            .find(|(s, _)| s.lock_pub == s2_pub)
            .unwrap()
            .1
            .clone();
        assert_eq!(s1_req.known_head_receipt, None);
        assert_eq!(s2_req.known_head_receipt, Some(r_s2_a_7));

        // 2. Shadowing guard: higher-seq cross-anchor S1 head must NOT discard valid same-anchor collected head (seq 5).
        let waves2 = build_per_server_chunked_batch_requests(
            &anchor_a,
            &m_a,
            &[],
            &[entry_0.clone(), entry_1.clone()],
            &nonce,
            &known_heads,
            &[],
            std::slice::from_ref(&r_s1_a_5),
            false,
            0,
        )
        .unwrap();
        let s1_req2 = waves2[0]
            .iter()
            .find(|(s, _)| s.lock_pub == s1_pub)
            .unwrap()
            .1
            .clone();
        assert_eq!(s1_req2.known_head_receipt, Some(r_s1_a_5.clone()));

        // 3. Valid caller known_head vs collected head: picks whichever has higher write_seq.
        let r_s1_a_9 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            derive_bucket(&anchor_a, &s1_pub),
            slot_tuple_0,
            retain_q,
            1,
            9,
            nonce,
        );
        known_heads.insert(s1_pub, r_s1_a_9.clone());
        let waves3 = build_per_server_chunked_batch_requests(
            &anchor_a,
            &m_a,
            &[],
            &[entry_0.clone(), entry_1.clone()],
            &nonce,
            &known_heads,
            &[],
            std::slice::from_ref(&r_s1_a_5),
            false,
            0,
        )
        .unwrap();
        let s1_req3 = waves3[0]
            .iter()
            .find(|(s, _)| s.lock_pub == s1_pub)
            .unwrap()
            .1
            .clone();
        assert_eq!(s1_req3.known_head_receipt, Some(r_s1_a_9));

        let r_s1_a_3 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            derive_bucket(&anchor_a, &s1_pub),
            slot_tuple_0,
            retain_q,
            1,
            3,
            nonce,
        );
        known_heads.insert(s1_pub, r_s1_a_3);
        let waves4 = build_per_server_chunked_batch_requests(
            &anchor_a,
            &m_a,
            &[],
            &[entry_0, entry_1],
            &nonce,
            &known_heads,
            &[],
            std::slice::from_ref(&r_s1_a_5),
            false,
            0,
        )
        .unwrap();
        let s1_req4 = waves4[0]
            .iter()
            .find(|(s, _)| s.lock_pub == s1_pub)
            .unwrap()
            .1
            .clone();
        assert_eq!(s1_req4.known_head_receipt, Some(r_s1_a_5));
    }

    #[test]
    fn test_known_head_receipt_field_validation_matrix_matches_sync_lock_servers() {
        let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
        let g_sk = SigningKey::from_bytes(&[0x22; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[(s1_sk.clone(), NominatedBy::Creator)],
            1,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let s1_pub = s1_sk.verifying_key().to_bytes();
        let s2_pub = s2_sk.verifying_key().to_bytes();
        let s1_bucket = derive_bucket(&anchor_id, &s1_pub);
        let entry = dummy_lock_entry(&anchor_id, 0x03);
        let slot_tuple = (entry.slot, entry.child_lock, entry.entry_hash().unwrap());
        let nonce = [0x77; 32];

        let run_with_head = |r: LockReceipt| {
            let mut m = HashMap::new();
            m.insert(s1_pub, r);
            let waves = build_per_server_chunked_batch_requests(
                &anchor_id,
                &manifest,
                &[],
                std::slice::from_ref(&entry),
                &nonce,
                &m,
                &[],
                &[],
                false,
                0,
            )
            .unwrap();
            waves[0][0].1.known_head_receipt.clone()
        };

        // Accepted cases (including positive controls & S09-F2 / rotation parity)
        let ok_fw_1 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            1,
            nonce,
        );
        assert_eq!(run_with_head(ok_fw_1.clone()), Some(ok_fw_1));

        let ok_fw_rev2 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            2,
            4,
            nonce,
        );
        assert_eq!(run_with_head(ok_fw_rev2.clone()), Some(ok_fw_rev2));

        let ok_cs_0 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::ConflictSeen,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            0,
            nonce,
        );
        assert_eq!(run_with_head(ok_cs_0.clone()), Some(ok_cs_0));

        let ok_cs_5 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::ConflictSeen,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            5,
            nonce,
        );
        assert_eq!(run_with_head(ok_cs_5.clone()), Some(ok_cs_5));

        // Rejected cases (single-field isolated mutations)
        let bad_cases = [
            (
                "wrong_bucket",
                sign_custom_receipt(
                    &s1_sk,
                    LockReceiptKind::FirstWrite,
                    s1_pub,
                    [0xFA; 32],
                    slot_tuple,
                    retain_q,
                    1,
                    2,
                    nonce,
                ),
            ),
            (
                "wrong_lock_pub_same_bucket",
                sign_custom_receipt(
                    &s2_sk,
                    LockReceiptKind::FirstWrite,
                    s2_pub,
                    s1_bucket,
                    slot_tuple,
                    retain_q,
                    1,
                    2,
                    nonce,
                ),
            ),
            (
                "wrong_quarter",
                sign_custom_receipt(
                    &s1_sk,
                    LockReceiptKind::FirstWrite,
                    s1_pub,
                    s1_bucket,
                    slot_tuple,
                    retain_q + 1,
                    1,
                    2,
                    nonce,
                ),
            ),
            (
                "rev_zero",
                sign_custom_receipt(
                    &s1_sk,
                    LockReceiptKind::FirstWrite,
                    s1_pub,
                    s1_bucket,
                    slot_tuple,
                    retain_q,
                    0,
                    2,
                    nonce,
                ),
            ),
            (
                "zero_nonce",
                sign_custom_receipt(
                    &s1_sk,
                    LockReceiptKind::FirstWrite,
                    s1_pub,
                    s1_bucket,
                    slot_tuple,
                    retain_q,
                    1,
                    2,
                    [0u8; 32],
                ),
            ),
            (
                "first_write_seq_zero",
                sign_custom_receipt(
                    &s1_sk,
                    LockReceiptKind::FirstWrite,
                    s1_pub,
                    s1_bucket,
                    slot_tuple,
                    retain_q,
                    1,
                    0,
                    nonce,
                ),
            ),
            ("tampered_sig", {
                let mut r = sign_custom_receipt(
                    &s1_sk,
                    LockReceiptKind::FirstWrite,
                    s1_pub,
                    s1_bucket,
                    slot_tuple,
                    retain_q,
                    1,
                    2,
                    nonce,
                );
                r.sig[0] ^= 0x01;
                r
            }),
        ];
        for (label, bad) in bad_cases {
            assert_eq!(
                run_with_head(bad),
                None,
                "expected None for invalid {label}"
            );
        }
    }

    #[test]
    fn test_all_batch_builders_filter_invalid_known_head_receipt_symmetrically() {
        let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
        let g_sk = SigningKey::from_bytes(&[0x22; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1_sk.clone(), NominatedBy::Creator),
                (s2_sk.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_a = manifest.rev1_anchor_id().unwrap();
        let s1_pub = s1_sk.verifying_key().to_bytes();
        let s2_pub = s2_sk.verifying_key().to_bytes();
        let entry = dummy_lock_entry(&anchor_a, 0x04);
        let slot_tuple = (entry.slot, entry.child_lock, entry.entry_hash().unwrap());
        let nonce = [0x55; 32];

        let bad_s1 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            derive_bucket(&[0xBB; 32], &s1_pub),
            slot_tuple,
            retain_q,
            1,
            3,
            nonce,
        );
        let good_s2 = sign_custom_receipt(
            &s2_sk,
            LockReceiptKind::FirstWrite,
            s2_pub,
            derive_bucket(&anchor_a, &s2_pub),
            slot_tuple,
            retain_q,
            1,
            3,
            nonce,
        );

        let r1 = build_server_batch_request(
            &anchor_a,
            &manifest,
            &manifest.servers[0],
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            Some(bad_s1.clone()),
        )
        .unwrap();
        assert_eq!(r1.known_head_receipt, None);

        let r2 = build_server_batch_request_with_qcs(
            &anchor_a,
            &manifest,
            &manifest.servers[1],
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            Some(good_s2.clone()),
            vec![],
        )
        .unwrap();
        assert_eq!(r2.known_head_receipt, Some(good_s2.clone()));

        let mut map = HashMap::new();
        map.insert(s1_pub, bad_s1);
        map.insert(s2_pub, good_s2.clone());

        let comm = build_committee_batch_requests(
            &anchor_a,
            &manifest,
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            &map,
        )
        .unwrap();
        assert_eq!(comm[0].1.known_head_receipt, None);
        assert_eq!(comm[1].1.known_head_receipt, Some(good_s2.clone()));

        let chunked = build_chunked_committee_batch_requests(
            &anchor_a,
            &manifest,
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            &map,
        )
        .unwrap();
        assert_eq!(chunked[0][0].1.known_head_receipt, None);
        assert_eq!(chunked[0][1].1.known_head_receipt, Some(good_s2));
    }

    #[test]
    fn test_build_per_server_chunked_batch_requests_ignores_invalid_collected_first_write_receipts()
    {
        let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
        let g_sk = SigningKey::from_bytes(&[0x22; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[(s1_sk.clone(), NominatedBy::Creator)],
            1,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let s1_pub = s1_sk.verifying_key().to_bytes();
        let s1_bucket = derive_bucket(&anchor_id, &s1_pub);
        let entry = dummy_lock_entry(&anchor_id, 0x05);
        let slot_tuple = (entry.slot, entry.child_lock, entry.entry_hash().unwrap());
        let nonce = [0x66; 32];

        let bad_seq0 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            0,
            nonce,
        );
        let bad_nonce0 = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            2,
            [0u8; 32],
        );
        let bad_wrong_rev = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            2,
            9,
            nonce,
        );
        let bad_conflict_same_rev = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::ConflictSeen,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            9,
            nonce,
        );
        let waves_bad = build_per_server_chunked_batch_requests(
            &anchor_id,
            &manifest,
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            &HashMap::new(),
            &[],
            &[bad_seq0, bad_nonce0, bad_wrong_rev, bad_conflict_same_rev],
            true,
            0,
        )
        .unwrap();
        assert_eq!(waves_bad.len(), 1);
        assert_eq!(waves_bad[0][0].1.known_head_receipt, None);

        // Positive control: valid FirstWrite on target slot skips server when only_missing_servers = true.
        let valid = sign_custom_receipt(
            &s1_sk,
            LockReceiptKind::FirstWrite,
            s1_pub,
            s1_bucket,
            slot_tuple,
            retain_q,
            1,
            1,
            nonce,
        );
        let waves_ok = build_per_server_chunked_batch_requests(
            &anchor_id,
            &manifest,
            &[],
            std::slice::from_ref(&entry),
            &nonce,
            &HashMap::new(),
            &[],
            &[valid],
            true,
            0,
        )
        .unwrap();
        assert!(waves_ok.is_empty());
    }

    #[test]
    fn test_evaluate_bundle_checkout_quarantines_conflict_seen_with_write_seq_zero() {
        let creator_sk = SigningKey::from_bytes(&[10; 32]);
        let g_sk = SigningKey::from_bytes(&[11; 32]);
        let s1 = SigningKey::from_bytes(&[1; 32]);
        let s2 = SigningKey::from_bytes(&[2; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1.clone(), NominatedBy::Cosigner(0)),
                (s2.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".to_string(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".to_string()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();
        attach_guarantor_sig(&mut voucher);
        let init = &voucher.transactions[0];
        let child_lock = crypto::decode_bs58_fixed::<32>(&init.t_id, "id").unwrap();
        let slot = derive_slot(&anchor_id, &child_lock);
        let eh = [0x77; 32];
        let nonce = [0x42; 32];
        let trusted = vec![s1.verifying_key().to_bytes(), s2.verifying_key().to_bytes()];

        let r1 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );
        let r2 = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );
        let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
        let expected_hops = vec![ExpectedHopLock {
            slot,
            child_lock,
            expected_entry_hash: eh,
        }];
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &nonce,
                &[r1.clone(), r2],
                &[],
                CheckoutTrustPolicy {
                    merchant_id: &ACTORS.bob.identity.user_id,
                    base_trusted_keys: &trusted,
                    independently_pinned_creator_keys: &[],
                    trusted_guarantor_ids: &trusted_g,
                },
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));

        let c_seq0 = sign_custom_receipt(
            &s2,
            LockReceiptKind::ConflictSeen,
            s2.verifying_key().to_bytes(),
            derive_bucket(&anchor_id, s2.verifying_key().as_bytes()),
            (slot, [0x99; 32], eh),
            retain_q,
            1,
            0,
            nonce,
        );
        let out = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r1, c_seq0],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &trusted_g,
            },
        );
        assert!(
            matches!(out, L2ProcessingOutcome::Quarantined { .. }),
            "ConflictSeen with write_seq == 0 must quarantine, got: {out:?}"
        );
    }

    #[test]
    fn test_evaluate_bundle_checkout_quarantines_any_wrong_entry_hash_including_untrusted() {
        let creator_sk = SigningKey::from_bytes(&[10; 32]);
        let g_sk = SigningKey::from_bytes(&[11; 32]);
        let s1 = SigningKey::from_bytes(&[1; 32]);
        let s2 = SigningKey::from_bytes(&[2; 32]);
        let s3 = SigningKey::from_bytes(&[3; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1.clone(), NominatedBy::Cosigner(0)),
                (s2.clone(), NominatedBy::Cosigner(0)),
                (s3.clone(), NominatedBy::Creator),
            ],
            2,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".to_string(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".to_string()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();
        attach_guarantor_sig(&mut voucher);
        let child_lock =
            crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "id").unwrap();
        let slot = derive_slot(&anchor_id, &child_lock);
        let eh = [0x77; 32];
        let nonce = [0x42; 32];
        // Trust only s1 + s2; s3 is untrusted creator server!
        let trusted = vec![s1.verifying_key().to_bytes(), s2.verifying_key().to_bytes()];
        let r1 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );
        let r2 = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, eh),
            retain_q,
            nonce,
        );
        let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
        let expected_hops = vec![ExpectedHopLock {
            slot,
            child_lock,
            expected_entry_hash: eh,
        }];
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &nonce,
                &[r1.clone(), r2.clone()],
                &[],
                CheckoutTrustPolicy {
                    merchant_id: &ACTORS.bob.identity.user_id,
                    base_trusted_keys: &trusted,
                    independently_pinned_creator_keys: &[],
                    trusted_guarantor_ids: &trusted_g,
                },
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));

        let r3_wrong_eh = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_lock, [0x99; 32]),
            retain_q,
            nonce,
        );
        let out_untrusted_bare = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r1.clone(), r2.clone(), r3_wrong_eh.clone()],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &trusted_g,
            },
        );
        assert!(
            matches!(out_untrusted_bare, L2ProcessingOutcome::Confirmed { .. }),
            "#1: untrusted server wrong entry_hash without competing_entry must yield Confirmed against 2/3 trusted quorum, got: {out_untrusted_bare:?}"
        );
        let trusted_all = vec![
            s1.verifying_key().to_bytes(),
            s2.verifying_key().to_bytes(),
            s3.verifying_key().to_bytes(),
        ];
        let out_trusted_wrong_eh = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce,
            &[r1, r2, r3_wrong_eh],
            &[],
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &trusted_all,
                independently_pinned_creator_keys: &trusted_all,
                trusted_guarantor_ids: &trusted_g,
            },
        );
        assert!(
            matches!(
                out_trusted_wrong_eh,
                L2ProcessingOutcome::Quarantined { .. }
            ),
            "trusted server wrong entry_hash must quarantine, got: {out_trusted_wrong_eh:?}"
        );
    }

    fn build_two_hop_ancestor_checkout_fixture() -> (
        Voucher,
        AnchorManifest,
        [u8; 32],
        u16,
        Vec<ExpectedHopLock>,
        [SigningKey; 3],
    ) {
        let creator_sk = SigningKey::from_bytes(&[10; 32]);
        let g_sk = SigningKey::from_bytes(&[11; 32]);
        let s1 = SigningKey::from_bytes(&[1; 32]);
        let s2 = SigningKey::from_bytes(&[2; 32]);
        let s3 = SigningKey::from_bytes(&[3; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1.clone(), NominatedBy::Cosigner(0)),
                (s2.clone(), NominatedBy::Cosigner(0)),
                (s3.clone(), NominatedBy::Creator),
            ],
            2,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".to_string(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".to_string()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();
        let holder_key =
            crate::test_utils::derive_holder_key(&voucher, &ACTORS.alice.identity.signing_key);
        voucher = Voucher::create_transaction(
            &voucher,
            &std_def,
            &ACTORS.alice.identity.user_id,
            &ACTORS.alice.identity.signing_key,
            &holder_key,
            &ACTORS.bob.identity.user_id,
            "50.00",
            None,
        )
        .unwrap()
        .0;
        attach_guarantor_sig(&mut voucher);
        let hop0_child =
            crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "id0").unwrap();
        let slot0 = derive_slot(&anchor_id, &hop0_child);
        let hop1_ds = derive_challenge_tag_bytes(&voucher.transactions[1]).unwrap();
        let slot1 = derive_slot(&anchor_id, &hop1_ds);
        let hop1_child =
            crypto::decode_bs58_fixed::<32>(&voucher.transactions[1].t_id, "id1").unwrap();
        let expected_hops = vec![
            ExpectedHopLock {
                slot: slot0,
                child_lock: hop0_child,
                expected_entry_hash: [0x31; 32],
            },
            ExpectedHopLock {
                slot: slot1,
                child_lock: hop1_child,
                expected_entry_hash: [0x32; 32],
            },
        ];
        (
            voucher,
            manifest,
            anchor_id,
            retain_q,
            expected_hops,
            [s1, s2, s3],
        )
    }

    #[test]
    fn test_law2_ancestor_minority_conflict_heals_only_on_full_green_rule() {
        let (voucher, manifest, anchor_id, retain_q, expected_hops, [s1, s2, s3]) =
            build_two_hop_ancestor_checkout_fixture();
        let nonce_tgt = [0x42; 32];
        let nonce_anc = [0x51; 32];
        let trusted_all = vec![
            s1.verifying_key().to_bytes(),
            s2.verifying_key().to_bytes(),
            s3.verifying_key().to_bytes(),
        ];
        let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
        let pol_all = CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted_all,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        };
        let (h0, h1) = (&expected_hops[0], &expected_hops[1]);
        let r1_t = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h1.slot, h1.child_lock, h1.expected_entry_hash),
            retain_q,
            nonce_tgt,
        );
        let r2_t = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h1.slot, h1.child_lock, h1.expected_entry_hash),
            retain_q,
            nonce_tgt,
        );
        let qc_a1 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce_anc,
        );
        let qc_a2 = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce_anc,
        );
        let c3_anc = sign_receipt(
            &s3,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h0.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );

        // Positive control: minority s3 ConflictSeen on hop 0 healed by full Green s1+s2 on hop 0 & hop 1 -> Confirmed
        let out_ok = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[
                r1_t.clone(),
                r2_t.clone(),
                c3_anc.clone(),
                qc_a1.clone(),
                qc_a2.clone(),
            ],
            &[],
            pol_all,
        );
        assert!(
            matches!(out_ok, L2ProcessingOutcome::Confirmed { .. }),
            "got: {out_ok:?}"
        );

        // Negative: unhealed ancestor conflict from trusted server -> Quarantined
        // (untrusted bare s3 without quorum yields Yellow; pinned s3 or guarantor s2 yields Quarantined)
        let pol_pinned = CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted_all,
            independently_pinned_creator_keys: &trusted_all,
            trusted_guarantor_ids: &trusted_g,
        };
        let out_unhealed = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[r1_t.clone(), r2_t.clone(), c3_anc.clone()],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_unhealed, L2ProcessingOutcome::Quarantined { .. }),
            "got: {out_unhealed:?}"
        );

        // Negative: ancestor QC relies on unpinned creator server s3 (fails LÜCKE-03) -> Quarantined
        let qc_a3 = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce_anc,
        );
        let c2_anc = sign_receipt(
            &s2,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h0.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let out_lucke03 = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[r1_t, r2_t, c2_anc, qc_a1, qc_a3],
            &[],
            pol_all,
        );
        assert!(
            matches!(out_lucke03, L2ProcessingOutcome::Quarantined { .. }),
            "got: {out_lucke03:?}"
        );
    }

    #[test]
    fn test_law2_target_conflict_self_contradiction_and_zero_nonce_quarantine() {
        let (voucher, manifest, anchor_id, retain_q, expected_hops, [s1, s2, s3]) =
            build_two_hop_ancestor_checkout_fixture();
        let nonce_tgt = [0x42; 32];
        let nonce_anc = [0x51; 32];
        let trusted_all = vec![
            s1.verifying_key().to_bytes(),
            s2.verifying_key().to_bytes(),
            s3.verifying_key().to_bytes(),
        ];
        let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
        let pol_all = CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted_all,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        };
        let (h0, h1) = (&expected_hops[0], &expected_hops[1]);
        let r1_t = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h1.slot, h1.child_lock, h1.expected_entry_hash),
            retain_q,
            nonce_tgt,
        );
        let r2_t = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h1.slot, h1.child_lock, h1.expected_entry_hash),
            retain_q,
            nonce_tgt,
        );
        let r3_t = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h1.slot, h1.child_lock, h1.expected_entry_hash),
            retain_q,
            nonce_tgt,
        );
        let qc_a1 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce_anc,
        );
        let qc_a2 = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce_anc,
        );
        let qc_a3 = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce_anc,
        );

        // Honest s1 on hop 0 reporting FirstWrite(expected) + ConflictSeen(competing) removes s1 from matching_pubs:
        // without s3 -> Quarantined (s1 trusted conflict + h0 fails green); with honest quorum s2+s3 -> heals h0 to Confirmed!
        let c1_anc = sign_receipt(
            &s1,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h0.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let out_unhealed_conflict = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[
                r1_t.clone(),
                r2_t.clone(),
                c1_anc.clone(),
                qc_a1.clone(),
                qc_a2.clone(),
            ],
            &[],
            pol_all,
        );
        assert!(
            matches!(
                out_unhealed_conflict,
                L2ProcessingOutcome::Quarantined { .. }
            ),
            "got: {out_unhealed_conflict:?}"
        );
        let pol_pinned = CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: &trusted_all,
            independently_pinned_creator_keys: &trusted_all,
            trusted_guarantor_ids: &trusted_g,
        };
        let out_ancestor_healed = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[
                r1_t.clone(),
                r2_t.clone(),
                r3_t.clone(),
                c1_anc,
                qc_a1.clone(),
                qc_a2.clone(),
                qc_a3.clone(),
            ],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_ancestor_healed, L2ProcessingOutcome::Confirmed { .. }),
            "got: {out_ancestor_healed:?}"
        );

        // C1: True FirstWrite equivocation on s1 (same slot, distinct branches) excludes ONLY s1 ->
        // Yellow when s2 alone confirms, Confirmed when s2+s3 confirm!
        let eq1_h0 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let out_equiv_yellow = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[
                r1_t.clone(),
                r2_t.clone(),
                eq1_h0.clone(),
                qc_a1.clone(),
                qc_a2.clone(),
            ],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_equiv_yellow, L2ProcessingOutcome::Yellow { .. }),
            "got: {out_equiv_yellow:?}"
        );
        let out_equiv_confirmed = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[
                r1_t.clone(),
                r2_t.clone(),
                r3_t.clone(),
                eq1_h0,
                qc_a1.clone(),
                qc_a2.clone(),
                qc_a3.clone(),
            ],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_equiv_confirmed, L2ProcessingOutcome::Confirmed { .. }),
            "got: {out_equiv_confirmed:?}"
        );

        // C1 CRITICAL REGRESSION: Honest trusted s1 returning FirstWrite(B) + ConflictSeen(B) on target
        // h1 MUST NOT be excluded as self-contradicting -> Quarantined (never Confirmed)!
        let fw1_b = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h1.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let cs1_b = sign_receipt(
            &s1,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h1.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let out_honest_fw_cs = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[
                r2_t.clone(),
                r3_t.clone(),
                fw1_b,
                cs1_b,
                qc_a1.clone(),
                qc_a2.clone(),
                qc_a3,
            ],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_honest_fw_cs, L2ProcessingOutcome::Quarantined { .. }),
            "C1 CRITICAL: honest trusted FirstWrite(B)+ConflictSeen(B) must Quarantine, got: {out_honest_fw_cs:?}"
        );

        // Target-slot ConflictSeen from trusted server is NEVER healed -> Quarantined
        let c3_tgt = sign_receipt(
            &s3,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h1.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let out_tgt = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[r1_t.clone(), r2_t.clone(), c3_tgt, qc_a1, qc_a2],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_tgt, L2ProcessingOutcome::Quarantined { .. }),
            "got: {out_tgt:?}"
        );

        // Ancestor FirstWrite with zero recipient_nonce cannot heal trusted conflict -> Quarantined
        let c3_anc = sign_receipt(
            &s3,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h0.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            nonce_tgt,
        );
        let qc_a1_zero = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            [0u8; 32],
        );
        let qc_a2_zero = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            [0u8; 32],
        );
        let out_zero = evaluate_voucher_chain_checkout(
            &voucher,
            &manifest,
            &expected_hops,
            None,
            &nonce_tgt,
            &[r1_t, r2_t, c3_anc, qc_a1_zero, qc_a2_zero],
            &[],
            pol_pinned,
        );
        assert!(
            matches!(out_zero, L2ProcessingOutcome::Quarantined { .. }),
            "got: {out_zero:?}"
        );
    }

    #[test]
    fn test_build_per_server_chunked_batch_requests_only_attaches_active_revision_qcs() {
        let creator_sk = SigningKey::from_bytes(&[0x11; 32]);
        let g_sk = SigningKey::from_bytes(&[0x22; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x31; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x32; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x33; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let mut rev1 = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1_sk.clone(), NominatedBy::Cosigner(0)),
                (s2_sk.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_id = rev1.rev1_anchor_id().unwrap();
        let s1 = rev1.servers[0].clone();
        let s2 = rev1.servers[1].clone();
        let s3 = crate::test_utils::signed_server_entry(
            "https://s3.example/sync.php",
            "https://s3.example/locks",
            &s3_sk,
            s3_sk.verifying_key().to_bytes(),
            NominatedBy::Creator,
        );
        let mut prop = humoco_proto::MigrationProposal {
            anchor_id,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: vec![s1, s2, s3],
            retain_until_quarter: retain_q,
            proposed_at: 1_760_050_000,
            initiator: humoco_proto::ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        let pd = prop.core_digest().unwrap();
        prop.proposer_sig = creator_sk.sign(&pd).to_bytes();
        prop.cosigner_cosigs = vec![humoco_proto::CosignerCosig {
            cosigner_index: 0,
            sig: g_sk.sign(&pd).to_bytes(),
        }];
        let state_h =
            humoco_proto::compute_import_union_state_hash(&anchor_id, 2, None, &Default::default())
                .unwrap();
        let acks: Vec<_> = [&s1_sk, &s2_sk, &s3_sk]
            .iter()
            .map(|sk| {
                let mut ack = humoco_proto::ImportAck {
                    anchor_id,
                    proposal_hash: pd,
                    to_rev: 2,
                    imported_state_hash: state_h,
                    retain_until_quarter: retain_q,
                    acked_at: 1_760_050_050,
                    lock_pub: sk.verifying_key().to_bytes(),
                    sig: [0; 64],
                };
                ack.sig = sk.sign(&ack.digest()).to_bytes();
                ack
            })
            .collect();
        let commit_d = humoco_proto::MigrationCert::commit_digest(&anchor_id, &pd, 2, &state_h);
        let cert = humoco_proto::MigrationCert {
            anchor_id,
            proposal: prop,
            genesis_manifest: Some(Box::new(rev1.clone())),
            imported_state_hash: state_h,
            import_acks: acks,
            commit_sigs: [&s1_sk, &s2_sk]
                .iter()
                .map(|sk| humoco_proto::CommitteeSignature {
                    lock_pub: sk.verifying_key().to_bytes(),
                    committed_at: 1_760_050_100,
                    sig: sk.sign(&commit_d).to_bytes(),
                })
                .collect(),
        };
        rev1.issued_at_ms = 1_760_000_000_000;
        let (rev2, _) = cert.verify_step(&anchor_id, &rev1).unwrap();

        let e0 = dummy_lock_entry(&anchor_id, 0x01);
        let e1 = dummy_lock_entry(&anchor_id, 0x02);
        let e2 = dummy_lock_entry(&anchor_id, 0x03);
        let nonce = [0x99; 32];
        let qc_rev1 = QuorumCertificate {
            slot: e0.slot,
            child_lock: e0.child_lock,
            receipts: [&s1_sk, &s2_sk]
                .iter()
                .map(|sk| {
                    sign_custom_receipt(
                        sk,
                        LockReceiptKind::FirstWrite,
                        sk.verifying_key().to_bytes(),
                        derive_bucket(&anchor_id, sk.verifying_key().as_bytes()),
                        (e0.slot, e0.child_lock, e0.entry_hash().unwrap()),
                        retain_q,
                        1,
                        1,
                        nonce,
                    )
                })
                .collect(),
        };
        let qc_rev2 = QuorumCertificate {
            slot: e1.slot,
            child_lock: e1.child_lock,
            receipts: [&s1_sk, &s2_sk]
                .iter()
                .map(|sk| {
                    sign_custom_receipt(
                        sk,
                        LockReceiptKind::FirstWrite,
                        sk.verifying_key().to_bytes(),
                        derive_bucket(&anchor_id, sk.verifying_key().as_bytes()),
                        (e1.slot, e1.child_lock, e1.entry_hash().unwrap()),
                        retain_q,
                        2,
                        1,
                        nonce,
                    )
                })
                .collect(),
        };
        let waves = build_per_server_chunked_batch_requests(
            &anchor_id,
            &rev2,
            &[],
            &[e0.clone(), e1.clone(), e2.clone()],
            &nonce,
            &HashMap::new(),
            &[qc_rev1, qc_rev2],
            &[],
            false,
            0,
        )
        .unwrap();
        // #14b: Historical rev=1 threshold>=2 QC for e0 does NOT skip e0 (so wave starts at e0
        // because start advances only over contiguous active-revision confirmations from hop 0),
        // while valid rev=1/rev=2 QCs are attached for server healing.
        let req0 = &waves[0][0].1;
        assert!(
            req0.quorum_certificates
                .iter()
                .all(|qc| qc.manifest_revision().is_ok_and(|r| (1..=2).contains(&r))),
            "wire request must attach active rev=2 and valid historical threshold>=2 QCs: {:?}",
            req0.quorum_certificates
        );
    }

    #[test]
    fn test_5a_evaluate_voucher_chain_checkout_requires_active_revision_for_ancestor_hops() {
        let creator_sk = SigningKey::from_bytes(&[0x41; 32]);
        let g_sk = SigningKey::from_bytes(&[0x42; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x43; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x44; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x45; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let mut rev1 = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1_sk.clone(), NominatedBy::Cosigner(0)),
                (s2_sk.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_id = rev1.rev1_anchor_id().unwrap();
        let s1 = rev1.servers[0].clone();
        let s2 = rev1.servers[1].clone();
        let s3 = crate::test_utils::signed_server_entry(
            "https://s3.example/sync.php",
            "https://s3.example/locks",
            &s3_sk,
            s3_sk.verifying_key().to_bytes(),
            NominatedBy::Creator,
        );
        let mut prop = humoco_proto::MigrationProposal {
            anchor_id,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: vec![s1, s2, s3],
            retain_until_quarter: retain_q,
            proposed_at: 1_760_050_000,
            initiator: humoco_proto::ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        let pd = prop.core_digest().unwrap();
        prop.proposer_sig = creator_sk.sign(&pd).to_bytes();
        prop.cosigner_cosigs = vec![humoco_proto::CosignerCosig {
            cosigner_index: 0,
            sig: g_sk.sign(&pd).to_bytes(),
        }];
        let state_h =
            humoco_proto::compute_import_union_state_hash(&anchor_id, 2, None, &Default::default())
                .unwrap();
        let acks: Vec<_> = [&s1_sk, &s2_sk, &s3_sk]
            .iter()
            .map(|sk| {
                let mut ack = humoco_proto::ImportAck {
                    anchor_id,
                    proposal_hash: pd,
                    to_rev: 2,
                    imported_state_hash: state_h,
                    retain_until_quarter: retain_q,
                    acked_at: 1_760_050_050,
                    lock_pub: sk.verifying_key().to_bytes(),
                    sig: [0; 64],
                };
                ack.sig = sk.sign(&ack.digest()).to_bytes();
                ack
            })
            .collect();
        let commit_d = humoco_proto::MigrationCert::commit_digest(&anchor_id, &pd, 2, &state_h);
        let cert = humoco_proto::MigrationCert {
            anchor_id,
            proposal: prop,
            genesis_manifest: Some(Box::new(rev1.clone())),
            imported_state_hash: state_h,
            import_acks: acks,
            commit_sigs: [&s1_sk, &s2_sk]
                .iter()
                .map(|sk| humoco_proto::CommitteeSignature {
                    lock_pub: sk.verifying_key().to_bytes(),
                    committed_at: 1_760_050_100,
                    sig: sk.sign(&commit_d).to_bytes(),
                })
                .collect(),
        };
        rev1.issued_at_ms = 1_760_000_000_000;
        let (rev2, _) = cert.verify_step(&anchor_id, &rev1).unwrap();

        let (std_def, std_hash) = (
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            &crate::test_utils::REGULAR_TEST_STANDARD.1,
        );
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let hk = crate::test_utils::derive_holder_key(&voucher, &alice.signing_key);
        voucher = Voucher::create_transaction(
            &voucher,
            std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &bob.user_id,
            "50.00",
            Some(false),
        )
        .unwrap()
        .0;
        attach_guarantor_sig(&mut voucher);
        let ds0 = derive_challenge_tag_bytes(&voucher.transactions[0]).unwrap();
        let slot0 = derive_slot(&anchor_id, &ds0);
        let child0 =
            crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "t_id").unwrap();
        let ds1 = derive_challenge_tag_bytes(&voucher.transactions[1]).unwrap();
        let slot1 = derive_slot(&anchor_id, &ds1);
        let child1 =
            crypto::decode_bs58_fixed::<32>(&voucher.transactions[1].t_id, "t_id").unwrap();
        let expected_hops = vec![
            ExpectedHopLock {
                slot: slot0,
                child_lock: child0,
                expected_entry_hash: [0x11; 32],
            },
            ExpectedHopLock {
                slot: slot1,
                child_lock: child1,
                expected_entry_hash: [0x12; 32],
            },
        ];
        let nonce_tgt = [0x33; 32];
        let mk_r = |sk: &SigningKey, hop: &ExpectedHopLock, rev: u64, nonce: [u8; 32]| {
            sign_custom_receipt(
                sk,
                LockReceiptKind::FirstWrite,
                sk.verifying_key().to_bytes(),
                derive_bucket(&anchor_id, sk.verifying_key().as_bytes()),
                (hop.slot, hop.child_lock, hop.expected_entry_hash),
                retain_q,
                rev,
                1,
                nonce,
            )
        };
        let r0_rev1: Vec<_> = [&s1_sk, &s2_sk]
            .iter()
            .map(|sk| mk_r(sk, &expected_hops[0], 1, [0x22; 32]))
            .collect();
        let r1_rev2: Vec<_> = [&s1_sk, &s2_sk]
            .iter()
            .map(|sk| mk_r(sk, &expected_hops[1], 2, nonce_tgt))
            .collect();
        let trusted = vec![
            s1_sk.verifying_key().to_bytes(),
            s2_sk.verifying_key().to_bytes(),
        ];
        let trusted_g = vec![ACTORS.guarantor1.identity.user_id.clone()];
        let pol = CheckoutTrustPolicy {
            merchant_id: &bob.user_id,
            base_trusted_keys: &trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: &trusted_g,
        };

        // Historical rev=1 receipts on hop 0 MUST NOT confirm hop 0 on active rev=2 manifest (B2 / test_5a).
        let mut hist_receipts = r0_rev1;
        hist_receipts.extend(r1_rev2.clone());
        let out_hist = evaluate_voucher_chain_checkout(
            &voucher,
            &rev2,
            &expected_hops,
            None,
            &nonce_tgt,
            &hist_receipts,
            &[],
            pol,
        );
        assert!(
            matches!(out_hist, L2ProcessingOutcome::Yellow { .. }),
            "Historical rev=1 hop-0 receipts must yield Yellow on rev=2 manifest, got: {out_hist:?}"
        );

        // Positive control: active rev=2 receipts on both hop 0 and hop 1 confirm Green.
        let mut active_receipts: Vec<_> = [&s1_sk, &s2_sk]
            .iter()
            .map(|sk| mk_r(sk, &expected_hops[0], 2, [0x22; 32]))
            .collect();
        active_receipts.extend(r1_rev2);
        let out_active = evaluate_voucher_chain_checkout(
            &voucher,
            &rev2,
            &expected_hops,
            None,
            &nonce_tgt,
            &active_receipts,
            &[],
            pol,
        );
        assert!(
            matches!(out_active, L2ProcessingOutcome::Confirmed { .. }),
            "Active rev=2 receipts on all hops must yield Confirmed, got: {out_active:?}"
        );
    }

    #[test]
    fn test_s3_10_zero_guarantor_cosigner_servers_isolated_like_creator_under_lucke_03() {
        let creator_sk = SigningKey::from_bytes(&[0x51; 32]);
        let g_sk = SigningKey::from_bytes(&[0x52; 32]);
        let s_cos_sk = SigningKey::from_bytes(&[0x53; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[(s_cos_sk.clone(), NominatedBy::Cosigner(0))],
            1,
            retain_q,
        );
        let aid = manifest.rev1_anchor_id().unwrap();
        let alice = &ACTORS.alice.identity;
        let (std_def, std_hash) = (
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            &crate::test_utils::REGULAR_TEST_STANDARD.1,
        );
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(aid),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
        .unwrap();
        // Zero guarantor signatures on the voucher: creator-only endorsement!
        voucher.signatures.retain(|s| s.role != "guarantor");

        let cos_pub = s_cos_sk.verifying_key().to_bytes();
        let trusted = effective_trusted_servers_for_voucher(
            &voucher,
            &manifest,
            CheckoutTrustPolicy {
                merchant_id: &ACTORS.bob.identity.user_id,
                base_trusted_keys: &[cos_pub],
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &[],
            },
        );
        assert!(
            trusted.is_empty(),
            "S3-10: Cosigner-nominated servers on a 0-guarantor voucher MUST be isolated like Creator servers under LÜCKE-03, got: {trusted:?}"
        );
    }

    #[test]
    fn test_2b_l2_anchored_init_deletable_at_before_valid_until_rejected() {
        let (std_def, std_hash) = (
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            &crate::test_utils::REGULAR_TEST_STANDARD.1,
        );
        let alice = &ACTORS.alice.identity;
        let anchor_id = [0x61; 32];
        let mut voucher = Voucher::create_with_key(
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
        .unwrap();

        // Shorten init.deletable_at before voucher.valid_until
        voucher.transactions[0].deletable_at = Some("2020-01-01T00:00:00Z".into());
        let err = crate::services::voucher_validation::verify_transaction_basics(
            &voucher.transactions[0],
            &voucher,
            true,
        )
        .unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(
                    crate::error::ValidationError::InvalidDateLogic { .. }
                )
            ),
            "#2b: L2-anchored voucher init.deletable_at < valid_until must fail with InvalidDateLogic, got: {err:?}"
        );
    }

    #[test]
    fn test_14b_chunked_batch_requests_and_checkout_preserve_historical_qcs() {
        let creator_sk = SigningKey::from_bytes(&[0x61; 32]);
        let g_sk = SigningKey::from_bytes(&[0x62; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x63; 32]);
        let s2_sk = SigningKey::from_bytes(&[0x64; 32]);
        let s3_sk = SigningKey::from_bytes(&[0x65; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let mut rev1 = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[
                (s1_sk.clone(), NominatedBy::Cosigner(0)),
                (s2_sk.clone(), NominatedBy::Cosigner(0)),
            ],
            2,
            retain_q,
        );
        let anchor_id = rev1.rev1_anchor_id().unwrap();
        let s1 = rev1.servers[0].clone();
        let s2 = rev1.servers[1].clone();
        let s3 = crate::test_utils::signed_server_entry(
            "https://s3b.example/sync.php",
            "https://s3b.example/locks",
            &s3_sk,
            s3_sk.verifying_key().to_bytes(),
            NominatedBy::Creator,
        );
        let mut prop = humoco_proto::MigrationProposal {
            anchor_id,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: vec![s1, s2, s3],
            retain_until_quarter: retain_q,
            proposed_at: 1_760_050_000,
            initiator: humoco_proto::ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        let pd = prop.core_digest().unwrap();
        prop.proposer_sig = creator_sk.sign(&pd).to_bytes();
        prop.cosigner_cosigs = vec![humoco_proto::CosignerCosig {
            cosigner_index: 0,
            sig: g_sk.sign(&pd).to_bytes(),
        }];
        let state_h =
            humoco_proto::compute_import_union_state_hash(&anchor_id, 2, None, &Default::default())
                .unwrap();
        let acks: Vec<_> = [&s1_sk, &s2_sk, &s3_sk]
            .iter()
            .map(|sk| {
                let mut ack = humoco_proto::ImportAck {
                    anchor_id,
                    proposal_hash: pd,
                    to_rev: 2,
                    imported_state_hash: state_h,
                    retain_until_quarter: retain_q,
                    acked_at: 1_760_050_050,
                    lock_pub: sk.verifying_key().to_bytes(),
                    sig: [0; 64],
                };
                ack.sig = sk.sign(&ack.digest()).to_bytes();
                ack
            })
            .collect();
        let commit_d = humoco_proto::MigrationCert::commit_digest(&anchor_id, &pd, 2, &state_h);
        let cert = humoco_proto::MigrationCert {
            anchor_id,
            proposal: prop,
            genesis_manifest: Some(Box::new(rev1.clone())),
            imported_state_hash: state_h,
            import_acks: acks,
            commit_sigs: [&s1_sk, &s2_sk]
                .iter()
                .map(|sk| humoco_proto::CommitteeSignature {
                    lock_pub: sk.verifying_key().to_bytes(),
                    committed_at: 1_760_050_100,
                    sig: sk.sign(&commit_d).to_bytes(),
                })
                .collect(),
        };
        rev1.issued_at_ms = 1_760_000_000_000;
        let (rev2, _) = cert.verify_step(&anchor_id, &rev1).unwrap();

        // Build 66 linked entries across wave 1 (0..64) and wave 2 (64..66), with rev=1 QC on e63!
        let mut entries: Vec<LockEntry> = Vec::with_capacity(66);
        for i in 0..66usize {
            let mut e = dummy_lock_entry(&anchor_id, (i + 1) as u8);
            e.depth = i as u32;
            e.parent_slot = if i == 0 { [0; 32] } else { entries[i - 1].slot };
            if i > 0 {
                e.root_mig_sig = None;
            }
            entries.push(e);
        }
        let nonce = [0x88; 32];
        let qc_rev1_e63 = QuorumCertificate {
            slot: entries[63].slot,
            child_lock: entries[63].child_lock,
            receipts: [&s1_sk, &s2_sk]
                .iter()
                .map(|sk| {
                    sign_custom_receipt(
                        sk,
                        LockReceiptKind::FirstWrite,
                        sk.verifying_key().to_bytes(),
                        derive_bucket(&anchor_id, sk.verifying_key().as_bytes()),
                        (
                            entries[63].slot,
                            entries[63].child_lock,
                            entries[63].entry_hash().unwrap(),
                        ),
                        retain_q,
                        1,
                        1,
                        nonce,
                    )
                })
                .collect(),
        };
        let waves = build_per_server_chunked_batch_requests(
            &anchor_id,
            &rev2,
            &[],
            &entries,
            &nonce,
            &HashMap::new(),
            std::slice::from_ref(&qc_rev1_e63),
            &[],
            false,
            0,
        )
        .unwrap();
        assert_eq!(waves.len(), 2, "66 entries must split into 2 waves");
        assert_eq!(
            waves[0][0].1.entries.len(),
            64,
            "#14b: rev=1 QC must NOT skip ancestor entries on active rev=2 committee"
        );
        assert!(
            waves[1][0]
                .1
                .quorum_certificates
                .iter()
                .any(|qc| qc.slot == entries[63].slot),
            "#14b: wave 2 (starting at e64) MUST include historical threshold>=2 QC for parent_slot e63"
        );
    }

    #[test]
    fn verify_voucher_l2_retention_coverage_rejects_init_deletable_at_before_valid_until() {
        let (std_def, std_hash) = (
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            &crate::test_utils::REGULAR_TEST_STANDARD.1,
        );
        let alice = &ACTORS.alice.identity;
        let creator_sk = SigningKey::from_bytes(&[0x71; 32]);
        let g_sk = SigningKey::from_bytes(&[0x72; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x73; 32]);
        let future_q = encode_quarter(2099, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[(s1_sk, NominatedBy::Creator)],
            1,
            future_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let mut voucher = Voucher::create_with_key(
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
        .unwrap();

        voucher.valid_until = "2035-06-01T00:00:00Z".into();
        voucher.transactions[0].deletable_at = Some("2035-06-01T00:00:00Z".into());
        assert!(
            verify_voucher_l2_retention_coverage(&voucher, &manifest).is_ok(),
            "positive baseline: init.deletable_at == valid_until covered by 2099-Q4 must succeed"
        );

        voucher.transactions[0].deletable_at = Some("2030-01-01T00:00:00Z".into());
        let err = verify_voucher_l2_retention_coverage(&voucher, &manifest).unwrap_err();
        assert!(
            matches!(
                err,
                VoucherCoreError::Validation(crate::error::ValidationError::SecurityViolation(
                    ref msg
                )) if msg.contains("init.deletable_at must be >= voucher.valid_until")
            ),
            "#2b: init.deletable_at < valid_until must fail even when retain_until_quarter covers both, got: {err:?}"
        );
    }

    #[test]
    fn e1_compute_l2_deadline_ms_caps_creator_redeem_at_180d_even_when_manifest_retention_longer() {
        let (std_def, std_hash) = (
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            &crate::test_utils::REGULAR_TEST_STANDARD.1,
        );
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let creator_sk = SigningKey::from_bytes(&[0x75; 32]);
        let g_sk = SigningKey::from_bytes(&[0x76; 32]);
        let s1_sk = SigningKey::from_bytes(&[0x77; 32]);
        let long_q = encode_quarter(2040, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_sk,
            &g_sk,
            &[(s1_sk, NominatedBy::Creator)],
            1,
            long_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let v0 = Voucher::create_with_key(
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    unit: std_def.immutable.blueprint.unit.clone(),
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            std_def,
            std_hash,
            &alice.signing_key,
        )
        .unwrap();
        let hk = crate::test_utils::derive_holder_key(&v0, &alice.signing_key);
        let (v1, _) = Voucher::create_transaction(
            &v0,
            std_def,
            &alice.user_id,
            &alice.signing_key,
            &hk,
            &bob.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();
        let bob_hk = crate::test_utils::setup_in_memory_wallet(bob)
            .rederive_secret_seed(&v1, bob)
            .unwrap();
        let (v2, _) = Voucher::create_redeem_transaction(
            &v1,
            std_def,
            &bob.user_id,
            &bob.signing_key,
            bob_hk,
            &alice.user_id,
            "50.00",
            Some(false),
        )
        .unwrap();

        let expected_grace_ms = crate::services::utils::parse_timestamp_ms(&v2.valid_until)
            .unwrap()
            + (crate::models::voucher::COURTESY_REDEEM_GRACE_DAYS as u64) * 86_400_000;
        let deadline_ms = compute_l2_deadline_ms(&v2, &alice.user_id, Some(&manifest)).unwrap();
        assert_eq!(
            deadline_ms, expected_grace_ms,
            "E1: creator courtesy redeem L2 deadline must be capped at valid_until + 180d even when manifest retention is 2040-Q4"
        );
    }

    #[allow(clippy::type_complexity)]
    fn issue1_byzantine_fixture() -> (
        SigningKey,
        SigningKey,
        SigningKey,
        AnchorManifest,
        [u8; 32],
        Voucher,
        Vec<ExpectedHopLock>,
        u16,
        LockReceipt,
        LockReceipt,
        CheckoutTrustPolicy<'static>,
    ) {
        let creator_mig_sk = SigningKey::from_bytes(&[0x31; 32]);
        let g_mig_sk = SigningKey::from_bytes(&[0x32; 32]);
        let s1 = SigningKey::from_bytes(&[0x41; 32]);
        let s2 = SigningKey::from_bytes(&[0x42; 32]);
        let s3 = SigningKey::from_bytes(&[0x43; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = sample_manifest_with_keys(
            &creator_mig_sk,
            &g_mig_sk,
            &[
                (s1.clone(), NominatedBy::Cosigner(0)),
                (s2.clone(), NominatedBy::Cosigner(0)),
                (s3.clone(), NominatedBy::Creator),
            ],
            2,
            retain_q,
        );
        let anchor_id = manifest.rev1_anchor_id().unwrap();
        let (std_def, std_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let mut voucher = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                layer2_anchor: Some(anchor_id),
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();
        attach_guarantor_sig(&mut voucher);
        let child_lock =
            crypto::decode_bs58_fixed::<32>(&voucher.transactions[0].t_id, "id").unwrap();
        let slot = derive_slot(
            &anchor_id,
            &derive_challenge_tag_bytes(&voucher.transactions[0]).unwrap(),
        );
        let expected_hops = vec![ExpectedHopLock {
            slot,
            child_lock,
            expected_entry_hash: [0x77; 32],
        }];
        let h0 = &expected_hops[0];
        let nonce = [0x44; 32];
        let trusted: &'static [LockPubKey] = Box::leak(Box::new([
            s1.verifying_key().to_bytes(),
            s2.verifying_key().to_bytes(),
        ]));
        let trusted_g: &'static [String] =
            Box::leak(Box::new([ACTORS.guarantor1.identity.user_id.clone()]));
        let pol = CheckoutTrustPolicy {
            merchant_id: &ACTORS.bob.identity.user_id,
            base_trusted_keys: trusted,
            independently_pinned_creator_keys: &[],
            trusted_guarantor_ids: trusted_g,
        };
        let r1 = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce,
        );
        let r2 = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            nonce,
        );
        (
            s1,
            s2,
            s3,
            manifest,
            anchor_id,
            voucher,
            expected_hops,
            retain_q,
            r1,
            r2,
            pol,
        )
    }

    #[test]
    fn issue1a_wrong_quarter_untrusted_server_excluded_green() {
        let (_s1, _s2, s3, manifest, anchor_id, voucher, expected_hops, _q, r1, r2, pol) =
            issue1_byzantine_fixture();
        let h0 = &expected_hops[0];
        let r3_wrong_q = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            encode_quarter(2035, 3).unwrap(),
            [0x44; 32],
        );
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &[0x44; 32],
                &[r1, r2, r3_wrong_q],
                &[],
                pol
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));
    }

    #[test]
    fn issue1b_untrusted_bare_or_forged_conflict_does_not_dos_trusted_green() {
        let (_s1, _s2, s3, manifest, anchor_id, voucher, expected_hops, retain_q, r1, r2, pol) =
            issue1_byzantine_fixture();
        let h0 = &expected_hops[0];
        let c3_bare = sign_receipt(
            &s3,
            LockReceiptKind::ConflictSeen,
            &anchor_id,
            (h0.slot, [0x99; 32], [0x98; 32]),
            retain_q,
            [0x44; 32],
        );
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &[0x44; 32],
                &[r1.clone(), r2.clone(), c3_bare.clone()],
                &[],
                pol
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &[0x44; 32],
                &[r1.clone(), c3_bare.clone()],
                &[],
                pol
            ),
            L2ProcessingOutcome::Yellow { .. }
        ));
        let forged_comp = humoco_proto::LockEntry {
            slot: h0.slot,
            parent_slot: [0u8; 32],
            output_branch: 0,
            depth: 0,
            child_lock: [0x99; 32],
            sender_pubkey: [0x11; 32],
            receiver_pubkey_hash: [0x12; 32],
            change_pubkey_hash: None,
            causal_sig: [0x13; 64],
            root_mig_sig: None,
            encrypted_payload: [0xAA; 361],
            pow_nonce: 0,
        };
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &[0x44; 32],
                &[r1, r2, c3_bare],
                &[forged_comp],
                pol
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));
    }

    #[test]
    fn issue1c_self_equivocator_excluded_green() {
        let (_s1, _s2, s3, manifest, anchor_id, voucher, expected_hops, retain_q, r1, r2, pol) =
            issue1_byzantine_fixture();
        let h0 = &expected_hops[0];
        let eq3_a = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, h0.child_lock, h0.expected_entry_hash),
            retain_q,
            [0x44; 32],
        );
        let eq3_b = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (h0.slot, [0x97; 32], [0x96; 32]),
            retain_q,
            [0x44; 32],
        );
        assert!(matches!(
            evaluate_voucher_chain_checkout(
                &voucher,
                &manifest,
                &expected_hops,
                None,
                &[0x44; 32],
                &[r1, r2, eq3_a, eq3_b],
                &[],
                pol
            ),
            L2ProcessingOutcome::Confirmed { .. }
        ));
    }

    #[test]
    fn c2_local_hop_matches_l2_entry_rejects_tampered_receiver_hash_cached_and_uncached() {
        let (voucher, _manifest, anchor_id, _retain_q, _expected_hops, _servers) =
            build_two_hop_ancestor_checkout_fixture();
        // Hop 0 check (root_mig_sig positive & mismatch controls):
        let mut v0 = voucher.clone();
        v0.transactions.truncate(1);
        let nonce = bs58::decode(&v0.voucher_nonce).into_vec().unwrap();
        let (gen_key, _) = crypto::derive_ephemeral_key_pair(
            &ACTORS.alice.identity.signing_key,
            &nonce,
            "genesis",
        )
        .unwrap();
        let c0 = crate::services::l2_causality::create_output_proof(&v0, &gen_key).unwrap();
        let mut c0_map = BTreeMap::new();
        c0_map.insert(v0.transactions[0].t_id.clone(), c0);
        let init_tid = crypto::decode_bs58_fixed::<32>(&v0.transactions[0].t_id, "tid0").unwrap();
        let gen_pub = crypto::decode_bs58_fixed::<32>(
            v0.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
            "gp0",
        )
        .unwrap();
        let rms = sign_root_mig_auth(
            &SigningKey::from_bytes(&[72u8; 32]),
            &anchor_id,
            &derive_slot(&anchor_id, &init_tid),
            &gen_pub,
        );
        let valid_h0 = build_hop_lock_entry(&v0, 0, &c0_map, Some(rms), 0).unwrap();
        assert!(local_hop_matches_l2_entry(
            &v0,
            0,
            &BTreeMap::new(),
            Some(rms),
            &valid_h0
        ));
        assert!(!local_hop_matches_l2_entry(
            &v0,
            0,
            &BTreeMap::new(),
            Some([0x45; 64]),
            &valid_h0
        ));
        let mut h0_no_rms = valid_h0.clone();
        h0_no_rms.root_mig_sig = None;
        assert!(!local_hop_matches_l2_entry(
            &v0,
            0,
            &BTreeMap::new(),
            None,
            &h0_no_rms
        ));

        let holder_key =
            crate::test_utils::derive_holder_key(&voucher, &ACTORS.alice.identity.signing_key);
        let c1 = crate::services::l2_causality::create_output_proof(&voucher, holder_key).unwrap();
        let mut c_map = BTreeMap::new();
        c_map.insert(voucher.transactions[1].t_id.clone(), c1);
        let valid_entry = build_hop_lock_entry(&voucher, 1, &c_map, None, 0).unwrap();

        assert!(local_hop_matches_l2_entry(
            &voucher,
            1,
            &c_map,
            None,
            &valid_entry
        ));
        assert!(local_hop_matches_l2_entry(
            &voucher,
            1,
            &BTreeMap::new(),
            None,
            &valid_entry
        ));

        // Poisoned B1 entry: identical child_lock & encrypted_payload, tampered receiver_pubkey_hash.
        let mut tampered_receiver = valid_entry.clone();
        tampered_receiver.receiver_pubkey_hash = [0xAA; 32];
        assert!(
            !local_hop_matches_l2_entry(&voucher, 1, &c_map, None, &tampered_receiver),
            "C2 cached: altered receiver_pubkey_hash MUST return false"
        );
        assert!(
            !local_hop_matches_l2_entry(&voucher, 1, &BTreeMap::new(), None, &tampered_receiver),
            "C2 uncached: altered receiver_pubkey_hash MUST return false"
        );

        // Poisoned payload / slot / child_lock / spurious root_mig_sig on hop > 0.
        let mut tampered_payload = valid_entry.clone();
        tampered_payload.encrypted_payload[0] ^= 0xFF;
        assert!(!local_hop_matches_l2_entry(
            &voucher,
            1,
            &c_map,
            None,
            &tampered_payload
        ));
        assert!(!local_hop_matches_l2_entry(
            &voucher,
            1,
            &BTreeMap::new(),
            None,
            &tampered_payload
        ));

        let mut tampered_slot = valid_entry.clone();
        tampered_slot.slot = [0xEF; 32];
        assert!(!local_hop_matches_l2_entry(
            &voucher,
            1,
            &c_map,
            None,
            &tampered_slot
        ));

        let mut tampered_child = valid_entry.clone();
        tampered_child.child_lock = [0xEE; 32];
        assert!(!local_hop_matches_l2_entry(
            &voucher,
            1,
            &c_map,
            None,
            &tampered_child
        ));

        let mut spurious_rms = valid_entry;
        spurious_rms.root_mig_sig = Some([0xBB; 64]);
        assert!(!local_hop_matches_l2_entry(
            &voucher,
            1,
            &BTreeMap::new(),
            None,
            &spurious_rms
        ));
    }

    #[test]
    fn c3_merge_quorum_certificates_strips_equivocator_from_existing_target_commutatively() {
        let (_voucher, manifest, anchor_id, retain_q, expected_hops, [s1, s2, s3]) =
            build_two_hop_ancestor_checkout_fixture();
        let slot = expected_hops[0].slot;
        let child_a = expected_hops[0].child_lock;
        let eh_a = expected_hops[0].expected_entry_hash;
        let child_b = [0x54; 32];
        let eh_b = [0x55; 32];
        let nonce = [0x56; 32];

        let r1_a = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_a, eh_a),
            retain_q,
            nonce,
        );
        let r2_a = sign_receipt(
            &s2,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_a, eh_a),
            retain_q,
            nonce,
        );
        let r3_a = sign_receipt(
            &s3,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_a, eh_a),
            retain_q,
            nonce,
        );
        let r1_b = sign_receipt(
            &s1,
            LockReceiptKind::FirstWrite,
            &anchor_id,
            (slot, child_b, eh_b),
            retain_q,
            nonce,
        );

        // Subcase 1: Merge [r1_a, r2_a] first -> target holds 1 QC.
        let mut target: Vec<QuorumCertificate> = Vec::new();
        assert!(
            merge_quorum_certificates(
                &mut target,
                &[r1_a.clone(), r2_a.clone()],
                &manifest,
                &anchor_id,
                None,
                16
            )
            .unwrap()
        );
        assert_eq!(target.len(), 1);

        // Now merge s1's equivocating [r1_b]: must strip s1 from existing target QC and drop sub-quorum target!
        let changed = merge_quorum_certificates(
            &mut target,
            std::slice::from_ref(&r1_b),
            &manifest,
            &anchor_id,
            None,
            16,
        )
        .unwrap();
        assert!(
            changed,
            "C3: removing equivocating server from existing target QC must report changed = true"
        );
        assert!(
            target.is_empty(),
            "C3: target QC dropping below threshold after equivocator removal must be evicted"
        );

        // Subcase 2: 3-of-3 receipts -> stripping equivocator s1 retains [s2, s3] above threshold 2.
        let mut target3: Vec<QuorumCertificate> = Vec::new();
        assert!(
            merge_quorum_certificates(
                &mut target3,
                &[r1_a, r2_a, r3_a],
                &manifest,
                &anchor_id,
                None,
                16
            )
            .unwrap()
        );
        let changed3 =
            merge_quorum_certificates(&mut target3, &[r1_b], &manifest, &anchor_id, None, 16)
                .unwrap();
        assert!(changed3);
        assert_eq!(target3.len(), 1);
        let remaining_pubs: Vec<LockPubKey> =
            target3[0].receipts.iter().map(|r| r.lock_pub).collect();
        assert_eq!(
            remaining_pubs,
            vec![s2.verifying_key().to_bytes(), s3.verifying_key().to_bytes()],
            "C3: must strip exact equivocator s1 while keeping honest [s2, s3]"
        );
    }
}
