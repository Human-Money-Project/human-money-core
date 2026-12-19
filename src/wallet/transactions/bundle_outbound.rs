use crate::error::VoucherCoreError;
use crate::models::profile::{TransactionBundleHeader, TransactionDirection, UserIdentity};
use crate::models::voucher::Voucher;
use crate::services::bundle_processor;
use crate::wallet::Wallet;
use crate::wallet::instance::VoucherStatus;

impl Wallet {
    /// Creates a `TransactionBundle`, packages it, and updates the wallet state.
    /// This is now a private helper method.
    #[allow(clippy::too_many_arguments)]
    pub fn create_and_encrypt_transaction_bundle(
        &mut self,
        identity: &UserIdentity,
        vouchers: Vec<Voucher>,
        recipient_id: &str,
        notes: Option<String>,
        forwarded_fingerprints: Vec<crate::models::conflict::TransactionFingerprint>,
        quarantine_pairs: Vec<[crate::models::conflict::TransactionFingerprint; 2]>,
        sender_profile_name: Option<String>,
    ) -> Result<(Vec<u8>, TransactionBundleHeader), VoucherCoreError> {
        self.create_and_encrypt_transaction_bundle_with_wot(
            identity,
            vouchers,
            recipient_id,
            notes,
            forwarded_fingerprints,
            quarantine_pairs,
            sender_profile_name,
            None,
            None,
        )
    }

    /// Creates a `TransactionBundle` with optional piggybacked WOT sync package and contact card, packages it, and updates the wallet state.
    #[allow(clippy::too_many_arguments)]
    pub fn create_and_encrypt_transaction_bundle_with_wot(
        &mut self,
        identity: &UserIdentity,
        vouchers: Vec<Voucher>,
        recipient_id: &str,
        notes: Option<String>,
        forwarded_fingerprints: Vec<crate::models::conflict::TransactionFingerprint>,
        quarantine_pairs: Vec<[crate::models::conflict::TransactionFingerprint; 2]>,
        sender_profile_name: Option<String>,
        wot_sync_json: Option<String>,
        contact_card_json: Option<String>,
    ) -> Result<(Vec<u8>, TransactionBundleHeader), VoucherCoreError> {
        for v in &vouchers {
            let local_id = Self::calculate_local_instance_id(v, &identity.user_id)?;
            if let Some(instance) = self.voucher_store.vouchers.get(&local_id)
                && matches!(instance.status, VoucherStatus::Quarantined { .. })
            {
                return Err(VoucherCoreError::VoucherInQuarantine);
            }
        }
        let validated_recipient = crate::services::crypto::ValidatedUserId::parse(recipient_id)?;
        let recipient_id = validated_recipient.as_str();

        let causal_outputs: std::collections::BTreeMap<String, humoco_proto::CausalOutputProof> =
            vouchers
                .iter()
                .flat_map(|voucher| voucher.transactions.iter())
                .filter_map(|tx| {
                    self.profile
                        .l2_causal_outputs
                        .get(&tx.t_id)
                        .cloned()
                        .map(|proof| (tx.t_id.clone(), proof))
                })
                .collect();
        let mut anchor_manifests = std::collections::BTreeMap::new();
        let mut genesis_tickets = Vec::new();
        let mut root_mig_sigs = std::collections::BTreeMap::new();
        let mut lock_receipts = Vec::new();
        let mut seen_receipts = std::collections::HashSet::new();
        let mut slots_by_anchor: std::collections::BTreeMap<[u8; 32], Vec<[u8; 32]>> =
            std::collections::BTreeMap::new();
        let mut hmnn_anchor_params = std::collections::BTreeMap::new();
        let mut hmnn_commit_qcs = Vec::new();
        let mut seen_hmnn_qc_slots = std::collections::HashSet::new();
        let mut hmnn_roster_chain = Vec::new();
        let mut seen_roster_epochs = std::collections::HashSet::new();
        let mut saw_non_hmnn_anchored = false;

        for v in &vouchers {
            if let Some(aid) = v.layer2_anchor {
                let anchor_hex = hex::encode(aid);
                if let Some(params) = self.profile.l2_hmnn_anchor_params.get(&anchor_hex) {
                    hmnn_anchor_params.insert(anchor_hex.clone(), params.clone());
                    let net_hex = hex::encode(params.network_id);
                    if let Some(rosters) = self.profile.l2_hmnn_rosters.get(&net_hex) {
                        for r in rosters {
                            if seen_roster_epochs.insert((r.network_id, r.epoch_id)) {
                                hmnn_roster_chain.push(r.clone());
                            }
                        }
                    }
                    if let Some(init) = v.transactions.first()
                        && let Some(sig_hex) = self.profile.l2_root_mig_sigs.get(&init.t_id)
                        && humoco_proto::types::decode_hex_fixed::<64>(sig_hex).is_ok()
                    {
                        root_mig_sigs.insert(init.t_id.clone(), sig_hex.clone());
                    }
                    if let Some(tx) = v.transactions.last()
                        && let Some(qc) = self.profile.l2_hmnn_commit_qcs.get(&tx.t_id)
                        && seen_hmnn_qc_slots.insert((qc.slot, qc.entry_hash))
                    {
                        hmnn_commit_qcs.push(qc.clone());
                    }
                    continue;
                }
                saw_non_hmnn_anchored = true;
                if let Some(manifest) = self.profile.l2_anchor_manifests.get(&anchor_hex) {
                    anchor_manifests.insert(anchor_hex.clone(), manifest.clone());
                }
                if let Some(slot) = crate::services::l2_gateway::voucher_root_slot(v, &aid) {
                    slots_by_anchor.entry(aid).or_default().push(slot);
                }
                if let Some(init) = v.transactions.first() {
                    if let Some(sig_hex) = self.profile.l2_root_mig_sigs.get(&init.t_id)
                        && humoco_proto::types::decode_hex_fixed::<64>(sig_hex).is_ok()
                    {
                        root_mig_sigs.insert(init.t_id.clone(), sig_hex.clone());
                    }
                    if let Some(receipts) = self.profile.l2_lock_receipts.get(&init.t_id) {
                        let voucher_slots: std::collections::HashSet<[u8; 32]> = v
                            .transactions
                            .iter()
                            .filter_map(|tx| {
                                crate::services::l2_gateway::derive_challenge_tag_bytes(tx)
                                    .ok()
                                    .map(|ds| humoco_proto::derive_slot(&aid, &ds))
                            })
                            .collect();
                        if let Some(manifest) = self.profile.l2_anchor_manifests.get(&anchor_hex) {
                            let _ = crate::services::l2_gateway::merge_lock_receipts(
                                &mut lock_receipts,
                                receipts,
                                manifest,
                                &aid,
                                Some(&voucher_slots),
                                usize::MAX,
                            );
                        } else {
                            for r in receipts {
                                if voucher_slots.contains(&r.slot)
                                    && seen_receipts.insert((r.slot, r.child_lock, r.entry_hash))
                                {
                                    lock_receipts.push(r.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
        if (saw_non_hmnn_anchored || !anchor_manifests.is_empty()) && !hmnn_anchor_params.is_empty()
        {
            return Err(VoucherCoreError::Wallet(
                crate::error::WalletError::MixedOnlineBackendsNotAllowed,
            ));
        }
        if !hmnn_anchor_params.is_empty() {
            let (container_bytes, bundle) = bundle_processor::create_and_encrypt_bundle_with_hmnn(
                identity,
                vouchers,
                recipient_id,
                notes,
                forwarded_fingerprints,
                quarantine_pairs,
                sender_profile_name,
                causal_outputs,
                root_mig_sigs,
                hmnn_anchor_params,
                hmnn_commit_qcs,
                hmnn_roster_chain,
                wot_sync_json,
                contact_card_json,
            )?;
            let header = bundle.to_header(TransactionDirection::Sent);
            self.bundle_meta_store.insert(header.clone());
            return Ok((container_bytes, header));
        }
        for (aid, allowed_slots) in &slots_by_anchor {
            let anchor_hex = hex::encode(aid);
            if let Some(tickets) = self.profile.l2_genesis_tickets.get(&anchor_hex)
                && let Some(manifest) = anchor_manifests.get(&anchor_hex)
            {
                genesis_tickets.extend(
                    crate::services::l2_gateway::select_outbound_tickets_for_manifest_and_slots(
                        tickets,
                        aid,
                        manifest,
                        allowed_slots,
                    ),
                );
            }
        }
        let make_bundle = |receipts_to_use: Vec<humoco_proto::LockReceipt>| {
            bundle_processor::create_and_encrypt_bundle_with_sync_locks(
                identity,
                vouchers.clone(),
                recipient_id,
                notes.clone(),
                forwarded_fingerprints.clone(),
                quarantine_pairs.clone(),
                sender_profile_name.clone(),
                causal_outputs.clone(),
                anchor_manifests.clone(),
                genesis_tickets.clone(),
                root_mig_sigs.clone(),
                receipts_to_use,
                wot_sync_json.clone(),
                contact_card_json.clone(),
            )
        };
        let (container_bytes, bundle) = match make_bundle(lock_receipts.clone()) {
            Ok(res) => res,
            Err(VoucherCoreError::Validation(
                crate::error::ValidationError::BundleSizeExceeded {
                    actual_bytes,
                    max_bytes,
                },
            )) if !lock_receipts.is_empty() => {
                // Strip optional non-tip LockReceipts first to free space within the 2 MiB budget (`A9`).
                let tip_slots: std::collections::HashSet<[u8; 32]> = vouchers
                    .iter()
                    .filter_map(|v| {
                        let aid = v.layer2_anchor?;
                        let tx = v.transactions.last()?;
                        let ds =
                            crate::services::l2_gateway::derive_challenge_tag_bytes(tx).ok()?;
                        Some(humoco_proto::derive_slot(&aid, &ds))
                    })
                    .collect();
                let original_len = lock_receipts.len();
                let tip_only_receipts: Vec<humoco_proto::LockReceipt> = lock_receipts
                    .into_iter()
                    .filter(|r| tip_slots.contains(&r.slot))
                    .collect();
                if tip_only_receipts.len() < original_len {
                    make_bundle(tip_only_receipts)?
                } else {
                    return Err(VoucherCoreError::Validation(
                        crate::error::ValidationError::BundleSizeExceeded {
                            actual_bytes,
                            max_bytes,
                        },
                    ));
                }
            }
            Err(other) => return Err(other),
        };

        let header = bundle.to_header(TransactionDirection::Sent);
        self.bundle_meta_store.insert(header.clone());

        Ok((container_bytes, header))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::WalletError;

    #[test]
    fn bundle_outbound_blocks_uncached_sync_lock_mixed_with_hmnn() {
        let alice = &crate::test_utils::ACTORS.alice;
        let bob = &crate::test_utils::ACTORS.bob;
        let mut wallet = crate::test_utils::setup_in_memory_wallet(&alice.identity);

        let hmnn_params = humoco_proto::hmnn::HmnnAnchorParams {
            network_id: [0x11; 32],
            creator_root_pub: [0x22; 32],
            retain_until_quarter: humoco_proto::encode_quarter(2030, 1).unwrap(),
        };
        let hmnn_aid = hmnn_params.anchor_id();
        wallet
            .profile
            .l2_hmnn_anchor_params
            .insert(hex::encode(hmnn_aid), hmnn_params);

        let v_data_1 =
            crate::test_utils::create_minuto_voucher_data(crate::models::profile::PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            });
        let mut v_hmnn = crate::test_utils::create_voucher_for_manipulation(
            v_data_1,
            &crate::test_utils::MINUTO_STANDARD.0,
            &crate::test_utils::MINUTO_STANDARD.1,
            &alice.identity.signing_key,
        );
        v_hmnn.layer2_anchor = Some(hmnn_aid);

        let mut v_sync_uncached = v_hmnn.clone();
        v_sync_uncached.layer2_anchor = Some([0x99; 32]); // anchored, NOT in l2_anchor_manifests or l2_hmnn_anchor_params

        let err = wallet
            .create_and_encrypt_transaction_bundle(
                &alice.identity,
                vec![v_hmnn, v_sync_uncached],
                &bob.user_id,
                None,
                Vec::new(),
                Vec::new(),
                None,
            )
            .unwrap_err();
        assert_eq!(
            err,
            VoucherCoreError::Wallet(WalletError::MixedOnlineBackendsNotAllowed)
        );
    }
}
