//! # src/wallet/conflicts/gossip.rs
//!
//! Gossip-related Wallet methods for fingerprint exchange.
//! Contains export and selection logic for forwarding fingerprints in bundles.

use super::super::Wallet;
use crate::error::VoucherCoreError;
use crate::models::conflict::TransactionFingerprint;
use crate::models::voucher::Voucher;
use crate::services::conflict_manager;
use crate::services::crypto::get_short_hash_from_user_id;
use rand::Rng;
use std::collections::{HashSet, VecDeque};

impl Wallet {
    /// Serializes own fingerprints for export.
    pub fn export_own_fingerprints(&self) -> Result<Vec<u8>, VoucherCoreError> {
        conflict_manager::export_own_fingerprints(&self.own_fingerprints)
    }

    /// Selects fingerprints and quarantine pairs for forwarding in a bundle,
    /// according to the proportional 30/70 KISS-Gossip protocol.
    ///
    /// # Proportional Budget
    /// - Standard fingerprints budget $M = V \times 10$ (30% direct tips + 70% fresh gossip pool).
    /// - Emergency quarantine pairs budget = Max $V \times 3$ pairs on-top.
    ///
    /// # Returns
    /// A tuple of (`Vec<TransactionFingerprint>`, `Vec<[TransactionFingerprint; 2]>`) for the bundle.
    pub fn select_fingerprints_for_bundle(
        &mut self,
        recipient_id: &str,
        vouchers_in_bundle: &[Voucher],
    ) -> Result<
        (
            Vec<TransactionFingerprint>,
            Vec<[TransactionFingerprint; 2]>,
        ),
        VoucherCoreError,
    > {
        let v_count = vouchers_in_bundle.len();
        if v_count == 0 {
            return Ok((Vec::new(), Vec::new()));
        }

        let m_standard = v_count * 10;
        let m_direct = v_count * 3;
        let m_quarantine = v_count * 3;

        let recipient_short_hash = get_short_hash_from_user_id(recipient_id);

        // Collect all ds_tags of vouchers in the current bundle
        let mut bundle_ds_tags = HashSet::new();
        for voucher in vouchers_in_bundle {
            for tx in &voucher.transactions {
                let fingerprint =
                    conflict_manager::create_fingerprint_for_transaction(tx, voucher)?;
                bundle_ds_tags.insert(fingerprint.ds_tag);
            }
        }

        // --- Step 1: DirectQueue (Direct tips, up to 30% / m_direct) ---
        let mut selected_direct = Vec::new();
        for entry in self.active_gossip.direct_queue.iter_mut() {
            if selected_direct.len() >= m_direct {
                break;
            }
            if bundle_ds_tags.contains(&entry.fingerprint.ds_tag) {
                continue;
            }
            if entry.sent_to.contains(&recipient_short_hash) {
                continue;
            }
            let mut fp = entry.fingerprint.clone();
            fp.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
            selected_direct.push(fp);
            entry.sent_to.push(recipient_short_hash);
        }
        self.active_gossip
            .direct_queue
            .retain(|entry| entry.sent_to.len() < 3);

        // --- Step 2: Fresh Gossip Pool (FIFO drain lottery with preservation) ---
        let target_gossip_slots = m_standard.saturating_sub(selected_direct.len());
        let mut selected_gossip = Vec::new();
        let mut remaining_pool = VecDeque::new();
        let mut rng = rand::thread_rng();

        while let Some(fp) = self.active_gossip.fresh_gossip_pool.pop_front() {
            if bundle_ds_tags.contains(&fp.ds_tag) {
                // Preservation: do not roll coin, preserve chance for later transfers!
                remaining_pool.push_back(fp);
                continue;
            }

            if selected_gossip.len() >= target_gossip_slots {
                // Budget full: stays untouched in pool
                remaining_pool.push_back(fp);
                continue;
            }

            if rng.gen_bool(0.70) {
                let mut fp_out = fp;
                fp_out.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
                selected_gossip.push(fp_out);
            }
        }
        self.active_gossip.fresh_gossip_pool = remaining_pool;

        let mut all_standard_fingerprints = selected_direct;
        all_standard_fingerprints.extend(selected_gossip);

        // --- Step 3: Quarantine Pairs on-top (Max m_quarantine) ---
        let mut selected_quarantine = Vec::new();
        let mut emitted_q_keys = std::collections::HashSet::new();

        // 3a. Origin direct queue (3x guaranteed delivery to distinct peers; Live before Test)
        for pass_is_test in [false, true] {
            for q_entry in self.active_gossip.quarantine_direct_queue.iter_mut() {
                if selected_quarantine.len() >= m_quarantine {
                    break;
                }
                let entry_is_test = q_entry.pair[0].non_redeemable_test_voucher
                    || q_entry.pair[1].non_redeemable_test_voucher;
                if entry_is_test != pass_is_test {
                    continue;
                }
                if !q_entry.sent_to.contains(&recipient_short_hash) {
                    if bundle_ds_tags.contains(&q_entry.pair[0].ds_tag)
                        || bundle_ds_tags.contains(&q_entry.pair[1].ds_tag)
                    {
                        continue;
                    }
                    let key = crate::wallet::transactions::quarantine_pair_key(
                        &q_entry.pair[0],
                        &q_entry.pair[1],
                    );
                    if emitted_q_keys.insert(key) {
                        let mut p0 = q_entry.pair[0].clone();
                        let mut p1 = q_entry.pair[1].clone();
                        p0.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
                        p1.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
                        selected_quarantine.push([p0, p1]);
                    }
                    q_entry.sent_to.push(recipient_short_hash);
                }
            }
        }
        self.active_gossip
            .quarantine_direct_queue
            .retain(|q| q.sent_to.len() < 3);

        // 3b. Relay pool (70% one-shot lottery; deduplicated against 3a; Live before Test)
        let mut live_relay = VecDeque::new();
        let mut test_relay = VecDeque::new();
        while let Some(pair) = self.active_gossip.quarantine_relay_pool.pop_front() {
            if pair[0].non_redeemable_test_voucher || pair[1].non_redeemable_test_voucher {
                test_relay.push_back(pair);
            } else {
                live_relay.push_back(pair);
            }
        }
        let mut remaining_relay = VecDeque::new();
        for mut partition in [live_relay, test_relay] {
            while let Some(pair) = partition.pop_front() {
                if bundle_ds_tags.contains(&pair[0].ds_tag)
                    || bundle_ds_tags.contains(&pair[1].ds_tag)
                {
                    remaining_relay.push_back(pair);
                    continue;
                }
                if selected_quarantine.len() >= m_quarantine {
                    remaining_relay.push_back(pair);
                    continue;
                }
                let key = crate::wallet::transactions::quarantine_pair_key(&pair[0], &pair[1]);
                if !emitted_q_keys.insert(key) {
                    continue;
                }
                if rng.gen_bool(0.70) {
                    let mut p0 = pair[0].clone();
                    let mut p1 = pair[1].clone();
                    p0.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
                    p1.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
                    selected_quarantine.push([p0, p1]);
                }
            }
        }
        self.active_gossip.quarantine_relay_pool = remaining_relay;

        Ok((all_standard_fingerprints, selected_quarantine))
    }
}

#[cfg(test)]
mod tests {
    use crate::services::conflict_manager;
    use crate::test_utils::{
        ACTORS, REGULAR_TEST_STANDARD, create_voucher_for_manipulation,
        make_conflicting_fingerprint_pair, setup_in_memory_wallet,
    };

    #[test]
    fn test_14c_gossip_select_filters_bundle_ds_tags_in_quarantine_queues() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        let v = create_voucher_for_manipulation(
            crate::models::voucher::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                ..Default::default()
            },
            &REGULAR_TEST_STANDARD.0,
            &REGULAR_TEST_STANDARD.1,
            &alice.signing_key,
        );
        let init_fp =
            conflict_manager::create_fingerprint_for_transaction(&v.transactions[0], &v).unwrap();

        let mut pair_direct = make_conflicting_fingerprint_pair(&alice.signing_key, 201, 1, 2);
        pair_direct[0].ds_tag = init_fp.ds_tag.clone();
        pair_direct[1].ds_tag = init_fp.ds_tag.clone();

        let mut pair_relay = make_conflicting_fingerprint_pair(&alice.signing_key, 202, 1, 2);
        pair_relay[0].ds_tag = init_fp.ds_tag.clone();
        pair_relay[1].ds_tag = init_fp.ds_tag.clone();

        wallet.enqueue_quarantine_direct_pair(pair_direct[0].clone(), pair_direct[1].clone());
        wallet
            .active_gossip
            .quarantine_relay_pool
            .push_back(pair_relay);

        let (_, selected_q) = wallet
            .select_fingerprints_for_bundle(&bob.user_id, std::slice::from_ref(&v))
            .unwrap();
        assert!(
            selected_q.is_empty(),
            "#14c: select_fingerprints_for_bundle MUST NOT attach quarantine pairs for bundle_ds_tags, got: {selected_q:?}"
        );
        // Must preserve them in queues for subsequent unrelated bundles!
        assert_eq!(wallet.active_gossip.quarantine_direct_queue.len(), 1);
        assert_eq!(wallet.active_gossip.quarantine_relay_pool.len(), 1);
    }
}
