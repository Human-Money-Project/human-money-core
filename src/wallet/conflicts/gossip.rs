//! # src/wallet/conflicts/gossip.rs
//!
//! Single-pot offline gossip selection ("Ein-Topf-Offline-Gossip", Law 1).
//!
//! - When `gossip_cache` is empty (normal online life), attaches **0 bytes**.
//! - Otherwise attaches up to `MAX_OUTBOUND_GOSSIP_TOTAL` (8) Live non-genesis traces
//!   using the novelty mix (`3` fresh local offline tips + `3` random from newest `~50` foreign
//!   + `2` random from the full foreign cache, excluding tags of the current bundle)
//!   plus at most `1` already SST-V5-proven Live conflict pair.
//!
//! DESIGN INTENT (Gossip pair amplification): Outbound `push_proven_live_pair` attaches at most 1
//! proven pair per bundle; inbound `process_bundle` limits ingress to at most 8 gossip traces per
//! bundle (<= 4 newly combinable pairs) + 1 proven pair. An extra stateful pair-dedup quota across
//! inbound traces is intentionally omitted by KISS because `WitnessProofStore` is bounded (100 FIFO).

use super::super::Wallet;
use crate::error::VoucherCoreError;
use crate::models::conflict::{
    ForkKey, MAX_OUTBOUND_GOSSIP_TOTAL, MAX_OUTBOUND_LOCAL_TIPS, MAX_OUTBOUND_RECENT_FOREIGN,
    MAX_PROVEN_PAIRS_PER_BUNDLE, RECENT_FOREIGN_WINDOW, TransactionFingerprint,
};
use crate::models::voucher::Voucher;
use crate::services::conflict_manager;
use rand::seq::SliceRandom;
use std::collections::HashSet;

impl Wallet {
    /// Selects up to 8 Live offline-gossip traces (novelty mix 3+3+2) and up to 1 proven Live
    /// conflict pair for piggybacking on an outgoing payment bundle (Law 1).
    ///
    /// Returns empty vectors (0 bytes overhead) whenever `vouchers_in_bundle` or `gossip_cache`
    /// is empty.
    pub fn select_fingerprints_for_bundle(
        &mut self,
        _recipient_id: &str,
        vouchers_in_bundle: &[Voucher],
    ) -> Result<
        (
            Vec<TransactionFingerprint>,
            Vec<[TransactionFingerprint; 2]>,
        ),
        VoucherCoreError,
    > {
        if !crate::services::bundle_processor::bundle_allows_live_gossip(vouchers_in_bundle)
            || self.gossip_cache.is_empty()
        {
            return Ok((Vec::new(), Vec::new()));
        }

        // Exclude all ds_tags & ForkKeys belonging to vouchers in the current bundle.
        let mut bundle_ds_tags = HashSet::new();
        let mut bundle_fork_keys = HashSet::new();
        for voucher in vouchers_in_bundle {
            for tx in &voucher.transactions {
                let fp = conflict_manager::create_fingerprint_for_transaction(tx, voucher)?;
                bundle_ds_tags.insert(fp.ds_tag.clone());
                bundle_fork_keys.insert(ForkKey::from_fingerprint(&fp));
            }
        }

        let mut selected: Vec<TransactionFingerprint> =
            Vec::with_capacity(MAX_OUTBOUND_GOSSIP_TOTAL);
        let mut picked_keys: HashSet<ForkKey> = HashSet::new();

        let is_eligible = |fp: &TransactionFingerprint, picked: &HashSet<ForkKey>| -> bool {
            if fp.non_redeemable_test_voucher || conflict_manager::is_init_fingerprint(fp) {
                return false;
            }
            let key = ForkKey::from_fingerprint(fp);
            key.is_valid_spend_key()
                && !bundle_ds_tags.contains(&fp.ds_tag)
                && !bundle_fork_keys.contains(&key)
                && !picked.contains(&key)
        };

        let neutralize = |fp: &TransactionFingerprint| -> TransactionFingerprint {
            let mut out = fp.clone();
            out.deletable_at = conflict_manager::NEUTRAL_WIRE_DEADLINE.to_string();
            out
        };

        // 1. Up to 3 freshest own local offline tips (newest at back).
        for fp in self.gossip_cache.local_tips.iter().rev() {
            if selected.len() >= MAX_OUTBOUND_LOCAL_TIPS {
                break;
            }
            if is_eligible(fp, &picked_keys) {
                picked_keys.insert(ForkKey::from_fingerprint(fp));
                selected.push(neutralize(fp));
            }
        }

        let mut rng = rand::thread_rng();

        // 2. Up to 3 random traces from the newest ~50 foreign traces.
        let f_len = self.gossip_cache.foreign_traces.len();
        let recent_start = f_len.saturating_sub(RECENT_FOREIGN_WINDOW);
        let mut recent_candidates: Vec<&TransactionFingerprint> = self.gossip_cache.foreign_traces
            [recent_start..]
            .iter()
            .filter(|fp| is_eligible(fp, &picked_keys))
            .collect();
        recent_candidates.shuffle(&mut rng);
        for fp in recent_candidates
            .into_iter()
            .take(MAX_OUTBOUND_RECENT_FOREIGN)
        {
            if selected.len() >= MAX_OUTBOUND_GOSSIP_TOTAL {
                break;
            }
            picked_keys.insert(ForkKey::from_fingerprint(fp));
            selected.push(neutralize(fp));
        }

        // 3. Fill remaining slots up to MAX_OUTBOUND_GOSSIP_TOTAL (at least 2 when 3+3 were picked)
        //    randomly from the entire foreign cache.
        if selected.len() < MAX_OUTBOUND_GOSSIP_TOTAL {
            let mut full_candidates: Vec<&TransactionFingerprint> = self
                .gossip_cache
                .foreign_traces
                .iter()
                .filter(|fp| is_eligible(fp, &picked_keys))
                .collect();
            full_candidates.shuffle(&mut rng);
            let remaining = MAX_OUTBOUND_GOSSIP_TOTAL.saturating_sub(selected.len());
            for fp in full_candidates.into_iter().take(remaining) {
                picked_keys.insert(ForkKey::from_fingerprint(fp));
                selected.push(neutralize(fp));
            }
        }

        // 4. Up to 1 already SST-V5-proven Live conflict pair (never matching current bundle tags).
        let mut selected_pairs: Vec<[TransactionFingerprint; 2]> =
            Vec::with_capacity(MAX_PROVEN_PAIRS_PER_BUNDLE);
        let eligible_pairs: Vec<&[TransactionFingerprint; 2]> = self
            .gossip_cache
            .proven_live_pairs
            .iter()
            .filter(|pair| {
                !pair[0].non_redeemable_test_voucher
                    && !pair[1].non_redeemable_test_voucher
                    && !bundle_ds_tags.contains(&pair[0].ds_tag)
                    && !bundle_ds_tags.contains(&pair[1].ds_tag)
                    && !bundle_fork_keys.contains(&ForkKey::from_fingerprint(&pair[0]))
                    && !bundle_fork_keys.contains(&ForkKey::from_fingerprint(&pair[1]))
            })
            .collect();
        if let Some(pair) = eligible_pairs.choose(&mut rng) {
            selected_pairs.push([neutralize(&pair[0]), neutralize(&pair[1])]);
        }

        // Mix own local offline tips with foreign traces so local tips never sit
        // deterministically at indices 0..3 as a sender timing/origin side-channel.
        selected.shuffle(&mut rng);

        Ok((selected, selected_pairs))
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
    fn empty_gossip_cache_attaches_zero_bytes() {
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
        let (fps, pairs) = wallet
            .select_fingerprints_for_bundle(&bob.user_id, std::slice::from_ref(&v))
            .unwrap();
        assert!(fps.is_empty());
        assert!(pairs.is_empty());
    }

    #[test]
    fn gossip_select_filters_bundle_ds_tags_in_proven_pairs() {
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

        let mut pair = make_conflicting_fingerprint_pair(&alice.signing_key, 201, 1, 2);
        pair[0].ds_tag = init_fp.ds_tag.clone();
        pair[1].ds_tag = init_fp.ds_tag.clone();
        wallet.gossip_cache.push_proven_live_pair(pair);

        let (_, selected_q) = wallet
            .select_fingerprints_for_bundle(&bob.user_id, std::slice::from_ref(&v))
            .unwrap();
        assert!(
            selected_q.is_empty(),
            "select_fingerprints_for_bundle MUST NOT attach proven pairs for bundle_ds_tags"
        );
        assert_eq!(wallet.gossip_cache.proven_live_pairs.len(), 1);
    }
}
