use super::*;

/// Decoded 321-byte Pro-Hop AEAD plaintext payload (`SPEC.md` §6.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HopPlaintextPayload {
    pub is_genesis: bool,
    pub non_redeemable_test_voucher: bool,
    /// Per-hop blinded binding `SHA3-256("HMC_VOUCHER_HOP_BIND_V1" || l2_voucher_id || ds_tag)`
    /// (`VoucherIdMixup` protection without cross-hop voucher linkage in gossip).
    pub voucher_hop_binding: [u8; 32],
    pub commitment_c: [u8; 32],
    pub trap_p: [u8; 32],
    pub sigma_c: [u8; 32],
    pub sigma_z_x: [u8; 32],
    pub sigma_z_h: [u8; 32],
    pub privacy_guard_hash: Option<[u8; 32]>,
    pub encrypted_timestamp: u128,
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
        buf[1..33].copy_from_slice(&self.voucher_hop_binding);
        buf[33..65].copy_from_slice(&self.commitment_c);
        buf[65..97].copy_from_slice(&self.trap_p);
        buf[97..129].copy_from_slice(&self.sigma_c);
        buf[129..161].copy_from_slice(&self.sigma_z_x);
        buf[161..193].copy_from_slice(&self.sigma_z_h);
        if let Some(pg) = self.privacy_guard_hash {
            buf[193..225].copy_from_slice(&pg);
        }
        buf[225..241].copy_from_slice(&self.encrypted_timestamp.to_le_bytes());
        // Bytes 241..249 are reserved zeroed padding (cleartext created_at_ms removed for stealth privacy).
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

        let mut voucher_hop_binding = [0u8; 32];
        voucher_hop_binding.copy_from_slice(&buf[1..33]);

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
        if buf[241..249] != [0u8; 8] {
            return Err(invalid_l2(
                "hop plaintext reserved bytes 241..249 must be zero",
            ));
        }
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
            voucher_hop_binding,
            commitment_c,
            trap_p,
            sigma_c,
            sigma_z_x,
            sigma_z_h,
            privacy_guard_hash,
            encrypted_timestamp,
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

/// Domain-separation prefix for per-hop blinded voucher binding (`SHA3-256`).
pub const HMC_VOUCHER_HOP_BIND_DOMAIN: &[u8] = b"HMC_VOUCHER_HOP_BIND_V1";

/// Computes the per-hop blinded 32-byte voucher binding
/// `SHA3-256("HMC_VOUCHER_HOP_BIND_V1" || l2_voucher_id || challenge_ds_tag)`.
///
/// Prevents cross-hop voucher clustering in offline gossip while retaining
/// `VoucherIdMixup` binding on isolated L2 slots and transactions.
pub fn calculate_voucher_hop_binding_bytes(
    l2_voucher_id: &str,
    challenge_ds_tag: &str,
) -> [u8; 32] {
    crypto::get_raw_hash_from_slices(&[
        HMC_VOUCHER_HOP_BIND_DOMAIN,
        l2_voucher_id.as_bytes(),
        challenge_ds_tag.as_bytes(),
    ])
}

/// Computes the lowercase-hex per-hop blinded voucher binding string.
pub fn calculate_voucher_hop_binding(l2_voucher_id: &str, challenge_ds_tag: &str) -> String {
    hex::encode(calculate_voucher_hop_binding_bytes(
        l2_voucher_id,
        challenge_ds_tag,
    ))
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
    voucher_hop_binding: &str,
    challenge_ds_tag: &str,
    t_id_bytes: &[u8; 32],
    sender_pub_bytes: &[u8; 32],
    commitment_c_str: &str,
    trap_p_str: &str,
    sigma_c_str: &str,
    sigma_z_x_str: &str,
    sigma_z_h_str: &str,
    encrypted_timestamp: u128,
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
        voucher_hop_binding.as_bytes(),
        challenge_ds_tag.as_bytes(),
        t_id_bytes,
        sender_pub_bytes,
        commitment_c_str.as_bytes(),
        trap_p_str.as_bytes(),
        sigma_c_str.as_bytes(),
        sigma_z_x_str.as_bytes(),
        sigma_z_h_str.as_bytes(),
        &encrypted_timestamp.to_le_bytes(),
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

/// Derives the unlinkable Ed25519 root authorization keypair (`creator_root_sk`)
/// for an anchor set using `HMAC-SHA256("HUMOCO_ANCHOR_ROOT_SEED_V1:" || anchor_nonce)`.
pub fn derive_anchor_root_signing_key(
    identity: &UserIdentity,
    anchor_nonce: &[u8],
) -> Result<SigningKey, VoucherCoreError> {
    let seed = derive_anchor_root_seed(&identity.signing_key.to_bytes(), anchor_nonce)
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
    let l2_voucher_id = extract_layer2_voucher_id(voucher)?;
    let ds_tag_bs58 = bs58::encode(ds_tag).into_string();
    let voucher_hop_binding = calculate_voucher_hop_binding_bytes(&l2_voucher_id, &ds_tag_bs58);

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
        voucher_hop_binding,
        commitment_c,
        trap_p,
        sigma_c,
        sigma_z_x,
        sigma_z_h,
        privacy_guard_hash,
        encrypted_timestamp,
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
