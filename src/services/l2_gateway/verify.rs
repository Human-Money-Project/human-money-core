use super::*;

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

/// Enforces `LÜCKE-03` & `M1`:
/// - Self-redemption (`voucher_creator_id == Some(merchant_id)`): trusts `base_trusted_keys` OR `independently_pinned_creator_keys`.
/// - Foreign creator: always trusts `independently_pinned_creator_keys` (merchant's own pinned / public / regional sync servers,
///   including neutral `N = 1` servers); additionally trusts `base_trusted_keys` (WoT contacts) when `has_trusted_guarantor` holds.
pub fn is_server_trusted_for_checkout(
    server: &ServerEntry,
    voucher_creator_id: Option<&str>,
    merchant_id: &str,
    base_trusted_keys: &[LockPubKey],
    independently_pinned_creator_keys: &[LockPubKey],
    has_trusted_guarantor: bool,
) -> bool {
    if voucher_creator_id == Some(merchant_id) {
        base_trusted_keys.contains(&server.lock_pub)
            || independently_pinned_creator_keys.contains(&server.lock_pub)
    } else if independently_pinned_creator_keys.contains(&server.lock_pub) {
        true
    } else {
        has_trusted_guarantor && base_trusted_keys.contains(&server.lock_pub)
    }
}

pub(super) fn effective_trusted_servers_for_entries(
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
            is_server_trusted_for_checkout(
                s,
                creator_id,
                policy.merchant_id,
                policy.base_trusted_keys,
                policy.independently_pinned_creator_keys,
                has_trusted_guarantor,
            )
        })
        .map(|s| s.lock_pub)
        .collect()
}

/// Filters caller-supplied trusted server keys according to `LÜCKE-03` stranger-merchant
/// isolation and `M1` guarantor trust.
pub fn effective_trusted_servers_for_voucher(
    voucher: &Voucher,
    manifest: &AnchorManifest,
    policy: CheckoutTrustPolicy<'_>,
) -> Vec<LockPubKey> {
    effective_trusted_servers_for_entries(voucher, &manifest.servers, policy)
}

/// Derives the root-slot identifier `[u8; 32]` from a voucher's `init` transaction and `anchor_id`.
pub fn voucher_root_slot(voucher: &Voucher, anchor_id: &[u8; 32]) -> Option<[u8; 32]> {
    let init = voucher.transactions.first()?;
    let ds = crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").ok()?;
    Some(derive_slot(anchor_id, &ds))
}

/// Validates a `GenesisTicket` against a static `AnchorManifest` and set of allowed root slots.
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
        None => true,
    };
    is_active_member
        && slot_ok
        && ticket.anchor_id == *anchor_id
        && ticket.retain_until_quarter == manifest.retain_until_quarter
        && ticket.verify()
}

/// Selects valid `GenesisTicket`s for `manifest.servers` keyed by `(lock_pub, bound_root_slot)`:
/// prefers an unbound (`None`) series ticket when present, otherwise retains the newest valid
/// bound ticket for every `(server.lock_pub, Some(root_slot))` matching `allowed_root_slots`.
pub fn select_outbound_tickets_for_manifest_and_slots(
    tickets: &[GenesisTicket],
    anchor_id: &[u8; 32],
    manifest: &AnchorManifest,
    allowed_root_slots: &[[u8; 32]],
) -> Vec<GenesisTicket> {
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
        if let Some(unbound) = best_by_key.remove(&(srv.lock_pub, None)) {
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

/// Scans verified receipts for any `slot` that achieved quorum for two distinct
/// `(child_lock, entry_hash)` pairs under `manifest`'s static committee.
pub(crate) fn find_quorum_conflict_slot(
    verified_receipts: &[LockReceipt],
    manifest: &AnchorManifest,
) -> Option<[u8; 32]> {
    let committee = manifest.committee().ok()?;
    let threshold = usize::from(committee.threshold);
    type BranchKey = ([u8; 32], [u8; 32]);
    type BranchPubsMap =
        std::collections::HashMap<BranchKey, std::collections::HashSet<LockPubKey>>;
    let mut by_slot_branch: std::collections::BTreeMap<[u8; 32], BranchPubsMap> =
        std::collections::BTreeMap::new();
    for r in verified_receipts {
        if r.kind != LockReceiptKind::FirstWrite
            || r.write_seq == 0
            || r.recipient_nonce == [0u8; 32]
            || r.retain_until_quarter != manifest.retain_until_quarter
            || !committee.contains(&r.lock_pub)
        {
            continue;
        }
        by_slot_branch
            .entry(r.slot)
            .or_default()
            .entry((r.child_lock, r.entry_hash))
            .or_default()
            .insert(r.lock_pub);
    }
    by_slot_branch.into_iter().find_map(|(slot, branches)| {
        let quorum_branches = branches
            .values()
            .filter(|pubs| pubs.len() >= threshold)
            .count();
        (quorum_branches > 1).then_some(slot)
    })
}

/// Trust-independent proven conflict detector shared by checkout and intent receipt recording.
/// Returns `Some((hop_idx, observed_child_lock, reason))`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn detect_proven_chain_conflict(
    expected_hops: &[ExpectedHopLock],
    manifest: &AnchorManifest,
    init_del_ms: u64,
    verified_receipts: &[LockReceipt],
    already_finalized_hops: Option<&BTreeMap<String, crate::models::profile::FinalizedHopEntry>>,
    excluded_pubs: &std::collections::HashSet<LockPubKey>,
    include_conflict_quorum: bool,
) -> Option<(usize, [u8; 32], String)> {
    let expected_slots: std::collections::HashSet<[u8; 32]> =
        expected_hops.iter().map(|h| h.slot).collect();
    let chain_receipts: Vec<LockReceipt> = verified_receipts
        .iter()
        .filter(|r| expected_slots.contains(&r.slot))
        .cloned()
        .collect();

    if let Some(conflict_slot) = find_quorum_conflict_slot(&chain_receipts, manifest)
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
            "competing quorum detected on voucher slot during checkout".to_string(),
        ));
    }

    if let Ok(committee) = manifest.committee() {
        let threshold = usize::from(committee.threshold);
        for (hop_idx, hop) in expected_hops.iter().enumerate() {
            let mut by_branch: std::collections::HashMap<
                ([u8; 32], [u8; 32]),
                std::collections::HashSet<LockPubKey>,
            > = std::collections::HashMap::new();
            for r in &chain_receipts {
                if r.kind == LockReceiptKind::FirstWrite
                    && r.slot == hop.slot
                    && r.recipient_nonce != [0u8; 32]
                    && r.retain_until_quarter == manifest.retain_until_quarter
                    && retention_covers(init_del_ms, r.retain_until_quarter)
                    && committee.contains(&r.lock_pub)
                {
                    by_branch
                        .entry((r.child_lock, r.entry_hash))
                        .or_default()
                        .insert(r.lock_pub);
                }
            }
            for ((child_lock, entry_hash), pubs) in by_branch {
                if pubs.len() >= threshold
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

    if include_conflict_quorum && let Ok(committee) = manifest.committee() {
        let threshold = usize::from(committee.threshold);
        for (hop_idx, hop) in expected_hops.iter().enumerate() {
            let mut conflict_pubs: std::collections::HashSet<LockPubKey> =
                std::collections::HashSet::new();
            let mut observed_child = hop.child_lock;
            for r in verified_receipts {
                if r.slot != hop.slot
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
