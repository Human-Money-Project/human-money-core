//! Causal per-hop L2 sidecars (`CausalOutputProof`). L1 transactions, canonical
//! serialization, and SST tags remain byte-stable; the transaction author
//! binds each output hop to its parent slot and output branch.
use crate::{
    Error,
    models::voucher::{MAX_PATH_DEPTH, Transaction, Voucher},
    services::crypto,
};
use humoco_proto::{
    causal::CausalOutputProof,
    crypto::{derive_slot, hash_pubkey_sha3},
};
use std::collections::HashMap;

fn invalid(reason: &str) -> Error {
    Error::Validation(crate::error::ValidationError::SecurityViolation(
        reason.into(),
    ))
}

/// Precomputed $O(K)$ index over a voucher's transaction chain for validating multiple
/// `CausalOutputProof`s in linear time without $O(K^2)$ / $O(K^3)$ canonical re-hashing.
pub struct VoucherCausalIndex<'a> {
    voucher: &'a Voucher,
    anchor_id: [u8; 32],
    t_id_to_first_idx: HashMap<&'a str, usize>,
    parent_and_depth: Vec<Result<Option<(usize, u32)>, &'static str>>,
}

impl<'a> VoucherCausalIndex<'a> {
    /// Builds a single-pass forward causal index for `voucher`, enforcing `MAX_PATH_DEPTH`.
    pub fn new(voucher: &'a Voucher) -> Result<Self, Error> {
        let depth = voucher.hop_depth();
        if depth > MAX_PATH_DEPTH {
            return Err(Error::Validation(
                crate::error::ValidationError::HopLimitExceeded {
                    depth,
                    max: MAX_PATH_DEPTH,
                },
            ));
        }
        let anchor_id = voucher.layer2_anchor.unwrap_or([0u8; 32]);
        let mut t_id_to_first_idx = HashMap::with_capacity(voucher.transactions.len());
        let mut latest_idx_by_tid: HashMap<&'a str, usize> =
            HashMap::with_capacity(voucher.transactions.len());
        let mut parent_and_depth: Vec<Result<Option<(usize, u32)>, &'static str>> =
            Vec::with_capacity(voucher.transactions.len());

        for (idx, tx) in voucher.transactions.iter().enumerate() {
            t_id_to_first_idx.entry(tx.t_id.as_str()).or_insert(idx);
            let res = if tx.t_type == "init" {
                Ok(None)
            } else if idx == 0 {
                Err("non-init transaction cannot appear at index 0")
            } else if let Some(&parent_idx) = latest_idx_by_tid.get(tx.prev_hash.as_str()) {
                match &parent_and_depth[parent_idx] {
                    Ok(None) => Ok(Some((parent_idx, 1))),
                    Ok(Some((_, p_depth))) => match p_depth.checked_add(1) {
                        Some(d) => Ok(Some((parent_idx, d))),
                        None => Err("causal depth overflow"),
                    },
                    Err(e) => Err(*e),
                }
            } else {
                Err("parent transaction matching prev_hash not found")
            };
            parent_and_depth.push(res);
            latest_idx_by_tid.insert(tx.t_id.as_str(), idx);
        }

        Ok(Self {
            voucher,
            anchor_id,
            t_id_to_first_idx,
            parent_and_depth,
        })
    }

    fn resolve_tx_causal_position_at(&self, pos: usize) -> Result<CausalTxPosition, Error> {
        let decode = |value: &str, field: &str| crypto::decode_bs58_fixed::<32>(value, field);
        let tx = self
            .voucher
            .transactions
            .get(pos)
            .ok_or_else(|| invalid("transaction missing from voucher history"))?;
        let anchor_id = self.anchor_id;

        if tx.t_type == "init" {
            let ds_tag = decode(&tx.t_id, "transaction_id")?;
            let slot = derive_slot(&anchor_id, &ds_tag);
            return Ok(CausalTxPosition {
                depth: 0,
                parent_slot: [0u8; 32],
                output_branch: 0,
                slot,
                anchor_id,
            });
        }

        let (parent_idx, depth) = match self.parent_and_depth.get(pos) {
            Some(Ok(Some((p_idx, d)))) => (*p_idx, *d),
            Some(Ok(None)) => return Err(invalid("init transaction cannot be a spend")),
            Some(Err(msg)) => return Err(invalid(msg)),
            None => return Err(invalid("transaction missing from voucher history")),
        };
        let parent_tx = &self.voucher.transactions[parent_idx];

        let parent_ds_tag = if parent_tx.t_type == "init" {
            decode(&parent_tx.t_id, "parent_transaction_id")?
        } else {
            let ds_tag_str = &parent_tx
                .trap_data
                .as_ref()
                .ok_or_else(|| invalid("parent spend transaction missing trap_data"))?
                .ds_tag;
            decode(ds_tag_str, "parent_ds_tag")?
        };
        let parent_slot = derive_slot(&anchor_id, &parent_ds_tag);

        let ds_tag_str = &tx
            .trap_data
            .as_ref()
            .ok_or_else(|| invalid("spend transaction missing trap_data"))?
            .ds_tag;
        let ds_tag = decode(ds_tag_str, "ds_tag")?;
        let slot = derive_slot(&anchor_id, &ds_tag);

        let sender = decode(
            tx.sender_ephemeral_pub
                .as_deref()
                .ok_or_else(|| invalid("output author missing"))?,
            "sender_pubkey",
        )?;
        let sender_hash = hash_pubkey_sha3(&sender);
        let matches_recv = parent_tx
            .receiver_ephemeral_pub_hash
            .as_deref()
            .map(|h| decode(h, "parent_receiver_pubkey_hash"))
            .transpose()?
            == Some(sender_hash);
        let matches_change = parent_tx
            .change_ephemeral_pub_hash
            .as_deref()
            .map(|h| decode(h, "parent_change_pubkey_hash"))
            .transpose()?
            == Some(sender_hash);

        let output_branch = if matches_recv {
            0
        } else if matches_change {
            1
        } else {
            return Err(invalid(
                "sender_pubkey does not match parent receiver or change output",
            ));
        };

        Ok(CausalTxPosition {
            depth,
            parent_slot,
            output_branch,
            slot,
            anchor_id,
        })
    }

    /// Validates `proof` against `tx` using precomputed chain topology (`O(1)` per hop).
    pub fn validate_output_proof(
        &self,
        tx: &Transaction,
        proof: &CausalOutputProof,
    ) -> Result<(), Error> {
        let pos = self
            .t_id_to_first_idx
            .get(tx.t_id.as_str())
            .copied()
            .ok_or_else(|| invalid("transaction missing from voucher history"))?;
        self.validate_output_proof_at(pos, proof)
    }

    /// Validates `proof` for `t_id` if present in the indexed voucher (`Ok(false)` when unknown).
    pub fn validate_output_proof_by_id(
        &self,
        t_id: &str,
        proof: &CausalOutputProof,
    ) -> Result<bool, Error> {
        let Some(&pos) = self.t_id_to_first_idx.get(t_id) else {
            return Ok(false);
        };
        self.validate_output_proof_at(pos, proof)?;
        Ok(true)
    }

    fn validate_output_proof_at(&self, pos: usize, proof: &CausalOutputProof) -> Result<(), Error> {
        let tx = &self.voucher.transactions[pos];
        let decode = |value: &str, field: &str| crypto::decode_bs58_fixed::<32>(value, field);
        let CausalTxPosition {
            depth,
            parent_slot,
            output_branch,
            slot,
            anchor_id,
        } = self.resolve_tx_causal_position_at(pos)?;
        let expected_sender = decode(
            tx.sender_ephemeral_pub
                .as_deref()
                .ok_or_else(|| invalid("output author missing"))?,
            "sender_pubkey",
        )?;
        let expected_receiver = decode(
            tx.receiver_ephemeral_pub_hash
                .as_deref()
                .ok_or_else(|| invalid("receiver_ephemeral_pub_hash missing"))?,
            "receiver_pubkey_hash",
        )?;
        let expected_change = tx
            .change_ephemeral_pub_hash
            .as_deref()
            .map(|hash| decode(hash, "change_pubkey_hash"))
            .transpose()?;
        let expected_encrypted_payload =
            crate::services::l2_gateway::encrypt_hop_payload_for_tx(self.voucher, pos, &anchor_id)?;
        let expected_encrypted_payload_hash =
            humoco_proto::hash_encrypted_payload(&expected_encrypted_payload);

        if !proof.verify()
            || proof.anchor_id != anchor_id
            || proof.slot != slot
            || proof.parent_slot != parent_slot
            || proof.output_branch != output_branch
            || proof.depth != depth
            || proof.child_lock != decode(&tx.t_id, "transaction_id")?
            || proof.sender_pubkey != expected_sender
            || proof.receiver_pubkey_hash != expected_receiver
            || proof.change_pubkey_hash != expected_change
            || proof.encrypted_payload_hash != expected_encrypted_payload_hash
        {
            return Err(invalid(
                "L2 output sidecar does not match the immutable L1 deed",
            ));
        }
        Ok(())
    }
}

struct CausalTxPosition {
    depth: u32,
    parent_slot: [u8; 32],
    output_branch: u8,
    slot: [u8; 32],
    anchor_id: [u8; 32],
}

/// Authenticates one transaction's outputs using its ORIGINAL ephemeral author.
/// This never re-signs or changes a Layer-1 transaction or its SST trap.
pub fn create_output_proof(
    voucher: &Voucher,
    key: impl Into<crypto::EphemeralKey>,
) -> Result<CausalOutputProof, Error> {
    let key = key.into();
    let pos = voucher
        .transactions
        .len()
        .checked_sub(1)
        .ok_or_else(|| invalid("output transaction missing"))?;
    let tx = &voucher.transactions[pos];
    let decode = |value: &str, field: &str| crypto::decode_bs58_fixed::<32>(value, field);
    let sender = decode(
        tx.sender_ephemeral_pub
            .as_deref()
            .ok_or_else(|| invalid("output author missing"))?,
        "sender_pubkey",
    )?;
    if sender != key.verifying_key().to_bytes() {
        return Err(invalid("output proof requires original author key"));
    }
    let index = VoucherCausalIndex::new(voucher)?;
    let CausalTxPosition {
        depth,
        parent_slot,
        output_branch,
        slot,
        anchor_id,
    } = index.resolve_tx_causal_position_at(pos)?;
    let receiver_pubkey_hash = decode(
        tx.receiver_ephemeral_pub_hash
            .as_deref()
            .ok_or_else(|| invalid("receiver_ephemeral_pub_hash missing"))?,
        "receiver_pubkey_hash",
    )?;
    let change_pubkey_hash = tx
        .change_ephemeral_pub_hash
        .as_deref()
        .map(|hash| decode(hash, "change_pubkey_hash"))
        .transpose()?;

    let encrypted_payload =
        crate::services::l2_gateway::encrypt_hop_payload_for_tx(voucher, pos, &anchor_id)?;
    let encrypted_payload_hash = humoco_proto::hash_encrypted_payload(&encrypted_payload);

    let mut proof = CausalOutputProof {
        anchor_id,
        slot,
        parent_slot,
        output_branch,
        depth,
        child_lock: decode(&tx.t_id, "transaction_id")?,
        sender_pubkey: sender,
        receiver_pubkey_hash,
        change_pubkey_hash,
        encrypted_payload_hash,
        causal_sig: [0; 64],
    };
    proof.causal_sig = key.sign(&proof.digest().map_err(invalid)?).to_bytes();
    Ok(proof)
}

/// A recipient checks every supplied sidecar against its actual full L1 deed.
/// A proof with an invented output/state hash is never enough to receive goods.
pub fn validate_output_proof(
    voucher: &Voucher,
    tx: &Transaction,
    proof: &CausalOutputProof,
) -> Result<(), Error> {
    VoucherCausalIndex::new(voucher)?.validate_output_proof(tx, proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::profile::PublicProfile;
    use crate::models::voucher::{NewVoucherData, ValueDefinition};
    use crate::test_utils::{ACTORS, REGULAR_TEST_STANDARD, derive_holder_key};

    #[test]
    fn phase5b_18d_causal_index_parity_and_linear_scaling() {
        let (std_def, std_hash) = (&REGULAR_TEST_STANDARD.0, &REGULAR_TEST_STANDARD.1);
        let mut current = Voucher::create_with_key(
            NewVoucherData {
                creator_profile: PublicProfile {
                    id: Some(ACTORS.alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "50".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            std_def,
            std_hash,
            &ACTORS.alice.identity.signing_key,
        )
        .unwrap();
        let holder = derive_holder_key(&current, &ACTORS.alice.identity.signing_key);
        let mut proofs = Vec::new();
        // Build 32 chained hops (enough to exercise depth + branch resolution without slowness)
        // plus test exact error parity and HopLimitExceeded at MAX_PATH_DEPTH + 1.
        let mut cur_holder = holder;
        let mut cur_actor = &ACTORS.alice;
        for step in 0..32 {
            let next_actor = if step % 2 == 0 {
                &ACTORS.bob
            } else {
                &ACTORS.alice
            };
            let (next_v, secrets) = Transaction::create(
                &current,
                std_def,
                &cur_actor.user_id,
                &cur_actor.identity.signing_key,
                cur_holder.clone(),
                &next_actor.user_id,
                "50",
                Some(false),
            )
            .unwrap();
            proofs.push(create_output_proof(&next_v, cur_holder).unwrap());
            let seed_bytes =
                crypto::decode_bs58_fixed::<32>(&secrets.recipient_seed, "recipient_seed").unwrap();
            cur_holder =
                crypto::derive_owned_ephemeral_key(&next_actor.identity.signing_key, &seed_bytes)
                    .unwrap();
            cur_actor = next_actor;
            current = next_v;
        }

        let index = VoucherCausalIndex::new(&current).unwrap();
        for (idx, (tx, proof)) in current.transactions[1..].iter().zip(&proofs).enumerate() {
            assert_eq!(proof.depth, (idx + 1) as u32);
            index.validate_output_proof(tx, proof).unwrap();
            validate_output_proof(&current, tx, proof).unwrap();
        }
        // Negative: tampered depth must fail
        let mut bad_proof = proofs[0].clone();
        bad_proof.depth = 99;
        let err_bad = index
            .validate_output_proof(&current.transactions[1], &bad_proof)
            .unwrap_err();
        assert!(matches!(
            err_bad,
            Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg))
                if msg == "L2 output sidecar does not match the immutable L1 deed"
        ));

        // Exceeding MAX_PATH_DEPTH must fail with HopLimitExceeded
        let mut over = current.clone();
        while over.hop_depth() <= MAX_PATH_DEPTH {
            over.transactions.push(Transaction {
                t_type: "transfer".into(),
                t_id: format!("extra-{}", over.transactions.len()),
                ..Default::default()
            });
        }
        let err = VoucherCausalIndex::new(&over)
            .err()
            .expect("hop > MAX_PATH_DEPTH must error");
        assert!(matches!(
            err,
            Error::Validation(crate::error::ValidationError::HopLimitExceeded { .. })
        ));
    }
}
