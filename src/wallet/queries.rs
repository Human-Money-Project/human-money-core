//! # src/wallet/queries.rs
//!
//! Contains the implementation of `Wallet` methods that serve as "view-models".
//! They prepare data for display in client applications.

use super::types::format_bff_name;
use super::{AggregatedBalance, AssetClass, VoucherDetails, VoucherSummary, Wallet};
use crate::error::VoucherCoreError;
use crate::wallet::instance::VoucherStatus;
use rust_decimal::Decimal;
use rust_decimal::prelude::Zero;
use std::collections::HashMap;
use std::str::FromStr;

/// Result of the single canonical voucher spendability evaluator (`#20` / Law 4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpendabilityEvaluation {
    /// Resolved spendable decimal amount (`> 0`).
    pub amount: Decimal,
    /// Parsed `valid_until` UTC instant (`> now`).
    pub valid_until: chrono::DateTime<chrono::Utc>,
    /// `true` iff the voucher was created by the wallet owner.
    pub is_eigen: bool,
    /// `true` iff the voucher is in the consolidation zone or standard time firewall.
    pub in_firewall: bool,
}

/// View-model / convenience functions for client applications.
impl Wallet {
    /// Returns a list of summaries of all vouchers in the wallet.
    ///
    /// This method is ideal for displaying an overview of all balances in a UI.
    ///
    /// # Returns
    /// A `Vec<VoucherSummary>` containing the key data of each voucher.
    pub fn list_vouchers(
        &self,
        identity: &crate::models::profile::UserIdentity,
        voucher_standard_uuid_filter: Option<&[String]>,
        status_filter: Option<&[VoucherStatus]>,
        test_filter: Option<bool>,
    ) -> Vec<VoucherSummary> {
        let now = crate::services::utils::now_utc();
        self.voucher_store
            .vouchers
            .iter()
            .filter(|(_, instance)| {
                let uuid_match = match voucher_standard_uuid_filter {
                    // If a list of UUIDs is present and not empty, check if the voucher's UUID is contained.
                    Some(uuids) if !uuids.is_empty() => {
                        uuids.contains(&instance.voucher.voucher_standard.uuid)
                    }
                    // If no list or an empty list is passed, the filter is considered satisfied.
                    _ => true,
                };

                let effective_status = instance.effective_status(None);

                let status_match = match status_filter {
                    // Same logic for the status filter.
                    Some(statuses) if !statuses.is_empty() => statuses.contains(&effective_status),
                    _ => true,
                };

                let test_match = match test_filter {
                    Some(is_test) => instance.voucher.non_redeemable_test_voucher == is_test,
                    None => true,
                };

                uuid_match && status_match && test_match
            })
            .map(|(local_id, instance)| {
                let voucher = &instance.voucher;
                let effective_status = instance.effective_status(None);

                // --- Balance calculation ---
                // S3-6a: Unredeemed expired vouchers preserve their real remaining spendable balance
                // in list_vouchers; only Archived/Endorsed or already redeemed/claimed vouchers show "0".
                let current_amount = if matches!(effective_status, VoucherStatus::Archived)
                    || matches!(effective_status, VoucherStatus::Endorsed { .. })
                    || voucher
                        .transactions
                        .iter()
                        .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim")
                {
                    "0".to_string()
                } else {
                    self.resolve_last_tx_spendable_amount(identity, voucher)
                        .unwrap_or_else(|| "0".to_string())
                };

                VoucherSummary {
                    local_instance_id: local_id.clone(),
                    status: effective_status,
                    creator_id: voucher.creator_profile.id.clone().unwrap_or_default(),
                    valid_until: voucher.valid_until.clone(),
                    current_amount,
                    unit: voucher
                        .nominal_value
                        .abbreviation
                        .clone()
                        .unwrap_or_default(),
                    raw_standard_name: voucher.voucher_standard.name.clone(),
                    voucher_standard_uuid: voucher.voucher_standard.uuid.clone(),
                    // Count transactions excluding initial "init" transaction.
                    transaction_count: (voucher.transactions.len() as u32).saturating_sub(1),
                    signatures_count: voucher.signatures.len() as u32,
                    // A voucher is considered collateralized if `collateral` exists and has a non-empty `collateral_type`.
                    has_collateral: voucher
                        .collateral
                        .as_ref()
                        .and_then(|c| c.collateral_type.as_deref())
                        .is_some_and(|t| !t.trim().is_empty()),
                    creator_first_name: voucher
                        .creator_profile
                        .first_name
                        .clone()
                        .unwrap_or_default(),
                    creator_last_name: voucher
                        .creator_profile
                        .last_name
                        .clone()
                        .unwrap_or_default(),
                    creator_geo: voucher.creator_profile.geo.clone(),
                    is_test_voucher: voucher.non_redeemable_test_voucher,
                    display_currency: format_bff_name(
                        voucher
                            .nominal_value
                            .abbreviation
                            .as_deref()
                            .unwrap_or(&voucher.nominal_value.unit),
                        voucher.non_redeemable_test_voucher,
                    ),
                    display_standard_name: format_bff_name(
                        &voucher.voucher_standard.name,
                        voucher.non_redeemable_test_voucher,
                    ),
                    parent_l2_intent_pending: self.has_pending_parent_l2_intent(local_id),
                    unspendable_reason: self
                        .diagnose_unspendable_reason(local_id, instance, identity, now),
                }
            })
            .collect()
    }

    fn diagnose_unspendable_reason(
        &self,
        local_id: &str,
        inst: &crate::wallet::instance::VoucherInstance,
        identity: &crate::models::profile::UserIdentity,
        now: chrono::DateTime<chrono::Utc>,
    ) -> Option<super::types::UnspendableReason> {
        use super::types::UnspendableReason;
        let now_str = now.to_rfc3339();
        match inst.effective_status(Some(&now_str)) {
            VoucherStatus::Expired => return Some(UnspendableReason::Expired),
            VoucherStatus::Active => {}
            _ => return Some(UnspendableReason::InactiveStatus),
        }
        if inst
            .voucher
            .transactions
            .iter()
            .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim")
        {
            return Some(UnspendableReason::InactiveStatus);
        }
        if let Some(intent) = self.profile.l2_send_intents.get(local_id) {
            if matches!(
                intent.terminal_resolution,
                Some(crate::models::l2_intent::IntentTerminalResolution::Conflicted { .. })
            ) {
                return Some(UnspendableReason::ConflictedL2Intent);
            }
            if intent.terminal_resolution.is_none() {
                return Some(UnspendableReason::PendingL2Intent);
            }
        }
        if self.assert_no_blocking_l2_intent(local_id).is_err() {
            return Some(UnspendableReason::ConflictedL2Intent);
        }
        if self.assert_no_upstream_conflict(&inst.voucher).is_err() {
            return Some(UnspendableReason::UpstreamConflict);
        }
        if self
            .find_verified_own_spend_evidence(&inst.voucher, identity)
            .ok()
            .flatten()
            .is_some()
        {
            return Some(UnspendableReason::AlreadySpentLocally);
        }
        if inst
            .voucher
            .creator_profile
            .id
            .as_deref()
            .is_some_and(|cid| {
                matches!(
                    self.check_reputation(cid),
                    crate::models::conflict::TrustStatus::KnownOffender(_)
                )
            })
        {
            return Some(UnspendableReason::CreatorKnownOffender);
        }
        if inst.voucher.hop_depth() >= crate::models::voucher::MAX_PATH_DEPTH {
            return Some(UnspendableReason::MaxPathDepthReached);
        }
        let Ok(vu) = crate::services::utils::parse_rfc3339_utc(&inst.voucher.valid_until) else {
            return Some(UnspendableReason::Expired);
        };
        if vu <= now {
            return Some(UnspendableReason::Expired);
        }
        if let Some(last_tx) = inst.voucher.transactions.last()
            && let Ok(last_tx_dt) = crate::services::voucher_validation::parse_rfc3339_instant(
                &last_tx.t_time,
                "Transaction",
                &last_tx.t_id,
            )
            && last_tx_dt.with_timezone(&chrono::Utc)
                > now + chrono::Duration::seconds(crate::wallet::MAX_BACKWARD_NTP_DRIFT_SECS)
        {
            return Some(UnspendableReason::TimeLockedUntil {
                until: last_tx.t_time.clone(),
            });
        }
        None
    }

    /// Retrieves a detailed view for a single voucher by its local ID.
    ///
    /// # Arguments
    /// * `local_instance_id` - The local ID of the voucher in the wallet.
    ///
    /// # Returns
    /// A `Result` with `VoucherDetails` on success, or `VoucherCoreError` if
    /// the voucher is not found.
    pub fn get_voucher_details(
        &self,
        local_instance_id: &str,
    ) -> Result<VoucherDetails, VoucherCoreError> {
        // 1. Direct lookup (performance path)
        let instance = if let Some(inst) = self.voucher_store.vouchers.get(local_instance_id) {
            inst
        } else {
            // 2. Fuzzy search (fallback for historical IDs from logs)
            // Iterate over all existing vouchers and check whether the searched ID
            // could be a historical 'local_instance_id' of this voucher.
            self.voucher_store
                .vouchers
                .values()
                .find(|inst| {
                    inst.voucher.transactions.iter().any(|tx| {
                        // Check whether the user participated in this transaction
                        if tx.recipient_id == self.profile.user_id
                            || tx.recipient_id == crate::models::voucher::ANONYMOUS_ID
                            || tx.sender_id.as_deref() == Some(&self.profile.user_id)
                        {
                            // Calculate the historical ID that would have corresponded to this transaction.
                            // The ID is based on voucher_id + transaction_id + user_id.
                            let historical_id = crate::services::crypto::get_hash(format!(
                                "{}{}{}",
                                inst.voucher.voucher_id, tx.t_id, self.profile.user_id
                            ));
                            historical_id == local_instance_id
                        } else {
                            false
                        }
                    })
                })
                .ok_or_else(|| {
                    crate::error::VoucherCoreError::VoucherNotFound(local_instance_id.to_string())
                })?
        };

        Ok(VoucherDetails {
            local_instance_id: instance.local_instance_id.clone(),
            status: instance.effective_status(None),
            voucher: instance.voucher.clone(),
            display_currency: format_bff_name(
                instance
                    .voucher
                    .nominal_value
                    .abbreviation
                    .as_deref()
                    .unwrap_or(&instance.voucher.nominal_value.unit),
                instance.voucher.non_redeemable_test_voucher,
            ),
            display_standard_name: format_bff_name(
                &instance.voucher.voucher_standard.name,
                instance.voucher.non_redeemable_test_voucher,
            ),
            is_test_voucher: instance.voucher.non_redeemable_test_voucher,
        })
    }

    /// Determines the identity of the sender from whom we received this voucher.
    /// Iterates backward through all transactions and finds the first transaction
    /// whose actual sender is not the current user.
    pub fn get_voucher_source_sender(
        &self,
        local_instance_id: &str,
        identity: &crate::models::profile::UserIdentity,
    ) -> Result<Option<String>, VoucherCoreError> {
        let instance = self
            .voucher_store
            .vouchers
            .get(local_instance_id)
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(local_instance_id.to_string()))?;

        // Iterate backward through all transactions of the voucher
        for tx in instance.voucher.transactions.iter().rev() {
            // Determine the actual sender of this transaction
            let actual_sender = if let Some(guard_base64) = &tx.privacy_guard {
                // Case A: privacy_guard present
                // Attempt to decrypt. If successful, use payload.sender_permanent_did.
                // If decryption fails (e.g. key unavailable), abort and return Ok(None)!
                match crate::services::crypto::decrypt_recipient_payload(
                    guard_base64,
                    &identity.signing_key,
                ) {
                    Ok(decrypted_payload_bytes) => {
                        match serde_json::from_slice::<crate::models::voucher::RecipientPayload>(
                            &decrypted_payload_bytes,
                        ) {
                            Ok(payload) => payload.sender_permanent_did.clone(),
                            Err(_) => {
                                // JSON parsing failed - insecure state
                                return Ok(None);
                            }
                        }
                    }
                    Err(_) => {
                        // SECURITY CHECK: Distinguish between outbound and inbound.
                        // If we are the SENDER (public or private split change), it is expected
                        // that we cannot read the recipient's privacy_guard.
                        let is_public_sender = tx.sender_id.as_deref() == Some(&identity.user_id);
                        let is_private_change_sender = tx.sender_id.is_none()
                            && tx.sender_remaining_amount.is_some()
                            && tx.change_ephemeral_pub_hash.as_deref().is_some_and(|exp| {
                                crate::wallet::transactions::derive_deterministic_change_key(
                                    identity,
                                    &tx.prev_hash,
                                    tx.sender_ephemeral_pub.as_deref().unwrap_or(""),
                                )
                                .is_ok_and(|k| {
                                    let eph_ok = crate::services::crypto::get_hash(
                                        k.verifying_key().to_bytes(),
                                    ) == exp;
                                    let commit_ok =
                                        tx.change_commitment_hash.as_deref().is_some_and(|exp_c| {
                                            k.commitment_bytes()
                                                .map(|c| {
                                                    crate::services::crypto::get_hash(c) == exp_c
                                                })
                                                .unwrap_or(false)
                                        });
                                    eph_ok && commit_ok
                                })
                            });

                        // If we are the RECIPIENT (explicit or anonymous) but cannot decrypt,
                        // there is a data/key issue with a transaction addressed to us.
                        let is_recipient = tx.recipient_id == identity.user_id
                            || tx.recipient_id == crate::models::voucher::ANONYMOUS_ID;

                        if is_public_sender || is_private_change_sender {
                            continue; // Outbound -> Continue search
                        } else if is_recipient {
                            // Inbound, but unreadable -> Abort (spoofing protection)
                            return Ok(None);
                        } else {
                            // Neither (e.g. a historical intermediate transaction) -> Continue search
                            continue;
                        }
                    }
                }
            } else {
                // Case B: No guard present (Public Mode)
                // Use plaintext tx.sender_id ONLY if sender_identity_signature is present
                if tx.sender_identity_signature.is_none() {
                    continue;
                }
                match &tx.sender_id {
                    Some(sender) => sender.clone(),
                    None => continue, // No sender_id, skip this transaction
                }
            };

            // If the actual sender is not the current user, we have found our source
            if actual_sender != identity.user_id {
                return Ok(Some(actual_sender));
            }
        }

        // No matching transaction found
        Ok(None)
    }

    /// Resolves the spendable amount represented by the last transaction on a voucher.
    ///
    /// Returns `None` if `voucher.transactions` is empty so callers can decide whether to
    /// default to `"0"` or the voucher's nominal value.
    pub fn resolve_last_tx_spendable_amount(
        &self,
        identity: &crate::models::profile::UserIdentity,
        voucher: &crate::models::voucher::Voucher,
    ) -> Option<String> {
        let tx = voucher.transactions.last()?;

        match self.rederive_secret_seed(voucher, identity) {
            Ok(key) => {
                let hash = crate::services::crypto::get_hash(key.verifying_key().to_bytes());
                if Some(&hash) == tx.receiver_ephemeral_pub_hash.as_ref() {
                    Some(tx.amount.clone())
                } else if Some(&hash) == tx.change_ephemeral_pub_hash.as_ref() {
                    Some(
                        tx.sender_remaining_amount
                            .clone()
                            .unwrap_or_else(|| "0".to_string()),
                    )
                } else {
                    // Identity derived an active key that matches neither output: fail closed.
                    Some("0".to_string())
                }
            }
            Err(_) => Some("0".to_string()),
        }
    }

    /// Single canonical voucher spendability evaluator (`#20` / Law 4).
    ///
    /// Shared across balance aggregation (`queries.rs` & App `balance_service`), coin selection
    /// (`coin_selection.rs`), and aligned with transfer execution (`transfer.rs`). Enforces:
    /// - `Active` status and `valid_until > now` (fail-closed on unparseable timestamps)
    /// - no terminal `"redeem"` or `"claim"` transaction
    /// - no blocking L2 send intent and no upstream conflict
    /// - creator not marked `KnownOffender`
    /// - `hop_depth < MAX_PATH_DEPTH`, and at `hop_depth + 1 == MAX_PATH_DEPTH` only selectable
    ///   for a creator `redeem` when `recipient_id` is specified
    /// - `last_tx.t_time <= now` (**fail-closed** on parse error)
    /// - own circulation firewall (`is_eigen`: consolidation zone OR standard time firewall)
    /// - positive resolved spendable amount (`>= min_transfer_amount` when configured)
    pub fn evaluate_voucher_spendability(
        &self,
        local_id: &str,
        inst: &crate::wallet::instance::VoucherInstance,
        identity: &crate::models::profile::UserIdentity,
        recipient_id: Option<&str>,
        rule: Option<&crate::wallet::coin_selection::StandardSelectionRules>,
        now: chrono::DateTime<chrono::Utc>,
    ) -> Option<SpendabilityEvaluation> {
        let now_str = now.to_rfc3339();
        if !matches!(inst.effective_status(Some(&now_str)), VoucherStatus::Active) {
            return None;
        }
        if inst
            .voucher
            .transactions
            .iter()
            .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim")
        {
            return None;
        }
        if self.assert_no_blocking_l2_intent(local_id).is_err()
            || self.assert_no_upstream_conflict(&inst.voucher).is_err()
            || self
                .find_verified_own_spend_evidence(&inst.voucher, identity)
                .ok()
                .flatten()
                .is_some()
        {
            return None;
        }
        let is_redeem_to_creator = recipient_id.is_some_and(|rid| inst.voucher.is_to_creator(rid));
        if !is_redeem_to_creator
            && inst
                .voucher
                .creator_profile
                .id
                .as_deref()
                .is_some_and(|cid| {
                    matches!(
                        self.check_reputation(cid),
                        crate::models::conflict::TrustStatus::KnownOffender(_)
                    )
                })
        {
            return None;
        }

        let hop_depth = inst.voucher.hop_depth();
        if hop_depth >= crate::models::voucher::MAX_PATH_DEPTH {
            return None;
        }
        if let Some(rid) = recipient_id
            && hop_depth + 1 == crate::models::voucher::MAX_PATH_DEPTH
            && (rid.is_empty() || !inst.voucher.is_to_creator(rid))
        {
            return None;
        }

        let vu = crate::services::utils::parse_rfc3339_utc(&inst.voucher.valid_until).ok()?;
        if vu <= now {
            return None;
        }

        let last_tx = inst.voucher.transactions.last()?;
        let last_tx_dt = crate::services::voucher_validation::parse_rfc3339_instant(
            &last_tx.t_time,
            "Transaction",
            &last_tx.t_id,
        )
        .ok()?
        .with_timezone(&chrono::Utc);
        if last_tx_dt > now + chrono::Duration::seconds(crate::wallet::MAX_BACKWARD_NTP_DRIFT_SECS)
        {
            return None;
        }

        let is_eigen = inst.voucher.is_to_creator(&self.profile.user_id);
        let in_consolidation_zone =
            inst.voucher.transactions.len() >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD;
        let in_time_firewall = rule
            .and_then(|r| r.issuance_minimum_validity_duration.as_deref())
            .is_some_and(|dur| {
                crate::services::utils::add_iso8601_duration(now, dur)
                    .ok()
                    .is_some_and(|req_end| vu < req_end)
            });
        let in_firewall = in_consolidation_zone || in_time_firewall;
        if is_eigen && in_firewall {
            return None;
        }

        let amount_str = self.resolve_last_tx_spendable_amount(identity, &inst.voucher)?;
        let amount =
            crate::services::voucher_validation::parse_canonical_decimal_amount(&amount_str)
                .ok()?;
        if amount <= Decimal::ZERO {
            return None;
        }
        if let Some(min_amt) = rule.and_then(|r| r.min_transfer_amount)
            && amount < min_amt
        {
            return None;
        }

        Some(SpendabilityEvaluation {
            amount,
            valid_until: vu,
            is_eigen,
            in_firewall,
        })
    }

    /// Returns `true` when `inst` is eligible for an explicit full-balance courtesy `redeem`
    /// directly back to the creator under the same structural guards as `transfer.rs` (`F18`).
    pub fn can_courtesy_redeem_voucher(
        &self,
        local_id: &str,
        inst: &crate::wallet::instance::VoucherInstance,
        identity: &crate::models::profile::UserIdentity,
        now: chrono::DateTime<chrono::Utc>,
    ) -> bool {
        if !matches!(
            inst.status,
            crate::wallet::instance::VoucherStatus::Active
                | crate::wallet::instance::VoucherStatus::Expired
        ) {
            return false;
        }
        let now_str = now.to_rfc3339();
        let is_expired = matches!(inst.status, crate::wallet::instance::VoucherStatus::Expired)
            || inst.voucher.is_expired(Some(&now_str));
        if !is_expired || inst.voucher.is_past_courtesy_redeem_grace(Some(&now_str)) {
            return false;
        }
        if inst.voucher.is_to_creator(&identity.user_id) {
            return false;
        }
        if inst
            .voucher
            .transactions
            .iter()
            .any(|tx| tx.t_type == "redeem" || tx.t_type == "claim")
        {
            return false;
        }
        if inst.voucher.hop_depth() >= crate::models::voucher::MAX_PATH_DEPTH {
            return false;
        }
        if self.assert_no_blocking_l2_intent(local_id).is_err()
            || self.assert_no_upstream_conflict(&inst.voucher).is_err()
            || self
                .find_verified_own_spend_evidence(&inst.voucher, identity)
                .ok()
                .flatten()
                .is_some()
        {
            return false;
        }
        let Some(last_tx) = inst.voucher.transactions.last() else {
            return false;
        };
        let Ok(last_tx_dt) = crate::services::voucher_validation::parse_rfc3339_instant(
            &last_tx.t_time,
            "Transaction",
            &last_tx.t_id,
        ) else {
            return false;
        };
        if last_tx_dt.with_timezone(&chrono::Utc) > now {
            return false;
        }
        let Some(amount_str) = self.resolve_last_tx_spendable_amount(identity, &inst.voucher)
        else {
            return false;
        };
        crate::services::voucher_validation::parse_canonical_decimal_amount(&amount_str)
            .is_ok_and(|amount| amount > Decimal::ZERO)
    }

    /// Aggregates the spendable balances of all active vouchers, grouped by currency/unit.
    pub fn get_total_balance_by_currency(
        &self,
        identity: &crate::models::profile::UserIdentity,
    ) -> Vec<AggregatedBalance> {
        self.get_total_balance_by_currency_with_rules(identity, None)
    }

    /// Aggregates spendable balances enforcing per-standard `StandardSelectionRules`
    /// (own time firewall and `min_transfer_amount`) via [`Wallet::evaluate_voucher_spendability`].
    pub fn get_total_balance_by_currency_with_rules(
        &self,
        identity: &crate::models::profile::UserIdentity,
        standard_rules: Option<
            &HashMap<String, crate::wallet::coin_selection::StandardSelectionRules>,
        >,
    ) -> Vec<AggregatedBalance> {
        let now = crate::services::utils::now_utc();
        let mut balances: HashMap<AssetClass, (Decimal, String)> = HashMap::new();

        for (local_id, instance) in &self.voucher_store.vouchers {
            let rule = standard_rules.and_then(|m| m.get(&instance.voucher.voucher_standard.uuid));
            let Some(eval) =
                self.evaluate_voucher_spendability(local_id, instance, identity, None, rule, now)
            else {
                continue;
            };
            let voucher = &instance.voucher;
            let asset_class = AssetClass {
                standard_uuid: voucher.voucher_standard.uuid.clone(),
                unit: voucher
                    .nominal_value
                    .abbreviation
                    .clone()
                    .unwrap_or_else(|| voucher.nominal_value.unit.clone()),
                is_test_voucher: voucher.non_redeemable_test_voucher,
            };

            let entry = balances
                .entry(asset_class)
                .or_insert_with(|| (Decimal::zero(), voucher.voucher_standard.name.clone()));
            entry.0 =
                crate::services::voucher_validation::exact_add_nonneg_decimal(entry.0, eval.amount)
                    .unwrap_or(Decimal::MAX);
        }

        balances
            .into_iter()
            .map(|(key, (total, standard_name))| {
                let display_currency = format_bff_name(&key.unit, key.is_test_voucher);
                let display_standard_name = format_bff_name(&standard_name, key.is_test_voucher);

                AggregatedBalance {
                    standard_uuid: key.standard_uuid,
                    standard_name,
                    unit: key.unit,
                    total_amount: total.to_string(),
                    display_currency,
                    display_standard_name,
                    is_test_voucher: key.is_test_voucher,
                }
            })
            .collect()
    }

    /// Determines all active, spendable asset classes in the wallet (standard + test status)
    /// using the unified [`Wallet::evaluate_voucher_spendability`] rules (`#17a.2`).
    pub fn get_active_asset_classes(
        &self,
        identity: &crate::models::profile::UserIdentity,
        standard_rules: Option<
            &HashMap<String, crate::wallet::coin_selection::StandardSelectionRules>,
        >,
    ) -> Vec<super::types::AssetClassSummary> {
        let now = crate::services::utils::now_utc();
        let mut classes = std::collections::HashSet::new();

        for (local_id, instance) in &self.voucher_store.vouchers {
            let rule = standard_rules.and_then(|m| m.get(&instance.voucher.voucher_standard.uuid));
            if self
                .evaluate_voucher_spendability(local_id, instance, identity, None, rule, now)
                .is_none()
            {
                continue;
            }
            let voucher = &instance.voucher;
            let unit = voucher
                .nominal_value
                .abbreviation
                .clone()
                .unwrap_or_else(|| voucher.nominal_value.unit.clone());

            let is_test = voucher.non_redeemable_test_voucher;

            classes.insert(super::types::AssetClassSummary {
                standard_uuid: voucher.voucher_standard.uuid.clone(),
                is_test_voucher: is_test,
                display_standard_name: super::format_bff_name(
                    &voucher.voucher_standard.name,
                    is_test,
                ),
                display_currency: super::format_bff_name(&unit, is_test),
            });
        }

        classes.into_iter().collect()
    }

    /// Returns the user ID of the wallet owner.
    ///
    /// # Returns
    /// A reference to the user ID string.
    pub fn get_user_id(&self) -> &str {
        &self.profile.user_id
    }

    // DESIGN INTENT (#9): `human-money-core` stays below `humoco-wot`; double-spend reputation is
    // queried here over local `proof_store` / `witness_proof_store` and optional external
    // `TrustProvider`, never wired back into `conflict_manager`.
    /// Checks the reputation of a user ID based on locally stored proofs.
    ///
    /// This function implements the implicit Web-of-Trust. It searches the
    /// `proof_store` for unresolved conflicts caused by `user_id`.
    pub fn check_reputation(&self, offender_id: &str) -> crate::models::conflict::TrustStatus {
        self.check_reputation_with_provider(offender_id, None)
    }

    /// Checks reputation with an optional external [`crate::services::trust_provider::TrustProvider`].
    ///
    /// Evaluation order (local-first, proof-scoped overrides):
    /// 1. Scan `proof_store` for unresolved conflicts (returns `KnownOffender` immediately).
    /// 2. If a provider is supplied, query `provider.check_reputation(offender_id)` even when
    ///    prior local conflicts were overridden (`Resolved`), so a *newer* external proof ID is
    ///    not silently masked by an override for an *older* proof ID. An external
    ///    `KnownOffender(ext_proof_id)` is suppressed to `Resolved` only when that exact
    ///    `ext_proof_id` is overridden locally.
    /// 3. Otherwise return the latest local `Resolved` override or `Clean`.
    ///
    /// This keeps the core WASM-compatible and dependency-free while allowing
    /// the `humoco-web-of-trust` crate to plug in graph-based scoring without
    /// modifying core.
    pub fn check_reputation_with_provider(
        &self,
        offender_id: &str,
        provider: Option<&dyn crate::services::trust_provider::TrustProvider>,
    ) -> crate::models::conflict::TrustStatus {
        use crate::models::conflict::TrustStatus;

        let mut resolved_overrides: Vec<(&str, Option<String>)> = Vec::new();

        let target_offender = offender_id.trim();
        for entry in self.proof_store.proofs.values() {
            if entry.proof.non_redeemable_test_voucher {
                continue;
            }
            if entry.proof.offender_id.trim() == target_offender {
                if entry.local_override {
                    resolved_overrides.push((&entry.proof.proof_id, entry.local_note.clone()));
                } else {
                    // As soon as ONE unresolved proof is found, status is "KnownOffender".
                    // Foreign resolution endorsements never automatically override KnownOffender.
                    return TrustStatus::KnownOffender(entry.proof.proof_id.clone());
                }
            }
        }

        // 1b. Check separated `DeviceState` witness proof store across ALL matching offender proofs
        //     (never overriding sealed `local_override` decisions!) (#2, #9).
        for witness in self.non_overridden_witness_proofs() {
            if !witness.non_redeemable_test_voucher && witness.offender_id.trim() == target_offender
            {
                return TrustStatus::KnownOffender(witness.proof_id.clone());
            }
        }

        resolved_overrides.sort_by(|a, b| a.0.cmp(b.0));
        let latest_resolved =
            resolved_overrides
                .last()
                .map(|(proof_id, note)| TrustStatus::Resolved {
                    proof_id: (*proof_id).to_string(),
                    note: note.clone(),
                });

        if let Some(p) = provider {
            return match p.check_reputation(offender_id) {
                TrustStatus::KnownOffender(ext_proof_id) => {
                    if let Some((pid, note)) = resolved_overrides
                        .iter()
                        .find(|(pid, _)| *pid == ext_proof_id.as_str())
                    {
                        TrustStatus::Resolved {
                            proof_id: (*pid).to_string(),
                            note: note.clone(),
                        }
                    } else {
                        TrustStatus::KnownOffender(ext_proof_id)
                    }
                }
                ext_status => latest_resolved.unwrap_or(ext_status),
            };
        }

        latest_resolved.unwrap_or(TrustStatus::Clean)
    }

    /// Loads the event history of the wallet, combining persistent and RAM-based events.
    ///
    /// # Arguments
    /// * `storage` - The storage backend.
    /// * `auth` - The authentication method.
    /// * `offset` - The offset for pagination.
    /// * `limit` - The maximum number of events to return.
    ///
    /// # Returns
    /// A chronologically descending sorted list of `WalletEvent` objects.
    pub fn get_event_history(
        &self,
        storage: &crate::storage::FileStorage,
        auth: &crate::storage::AuthMethod,
        offset: usize,
        limit: usize,
    ) -> Result<Vec<crate::models::wallet_event::WalletEvent>, VoucherCoreError> {
        let pending_len = self.pending_events.len();
        let mut result = Vec::with_capacity(limit);

        // 1. Fetch newest events first from RAM (pending_events are ascending, so rev())
        if offset < pending_len {
            let to_take = std::cmp::min(limit, pending_len - offset);
            let pending_page = self
                .pending_events
                .iter()
                .rev() // Converts ascending -> descending (newest first)
                .skip(offset)
                .take(to_take)
                .cloned();
            result.extend(pending_page);
        }

        // 2. If we haven't reached the limit, populate with storage events
        if result.len() < limit {
            let remaining_limit = limit - result.len();

            // Calculate the correct offset for storage.
            // If user offset is larger than what we have in RAM,
            // subtract the RAM size from the offset.
            let storage_offset = offset.saturating_sub(pending_len);

            // Here we pass the ACTUAL limit and offset! Chunking is optimally utilized.
            let persisted_page = storage
                .load_events(auth, storage_offset, remaining_limit)
                .map_err(VoucherCoreError::Storage)?;

            result.extend(persisted_page);
        }

        Ok(result)
    }

    /// Ranks all active vouchers for a transfer target using gravitational scoring.
    ///
    /// Deterministic scoring components:
    /// - Bumerang +10000 (returning voucher to its previous sender)
    /// - Eigen -2500 (self-issued penalty)
    /// - Relativer FEFO AgeRatio*1000
    /// - S_chain only for own
    /// - S_fit Exact Match +300 / Split -100
    ///
    /// Returns ranked list sorted descending with identity, test-realm filter, and WoT bonuses.
    pub fn rank_vouchers_with_context(
        &self,
        identity: &crate::models::profile::UserIdentity,
        target_amount: &str,
        standard_uuid_filter: Option<&str>,
        is_test_filter: Option<bool>,
        recipient_id: &str,
        wot_bonuses: Option<&HashMap<String, i64>>,
    ) -> Result<Vec<crate::wallet::coin_selection::RankedVoucher>, VoucherCoreError> {
        self.rank_vouchers_with_rules(
            identity,
            target_amount,
            standard_uuid_filter,
            is_test_filter,
            recipient_id,
            wot_bonuses,
            None,
            None,
        )
    }

    /// Returns ranked list sorted descending enforcing optional per-standard rules and recipient geo.
    #[allow(clippy::too_many_arguments)]
    pub fn rank_vouchers_with_rules(
        &self,
        identity: &crate::models::profile::UserIdentity,
        target_amount: &str,
        standard_uuid_filter: Option<&str>,
        is_test_filter: Option<bool>,
        recipient_id: &str,
        wot_bonuses: Option<&HashMap<String, i64>>,
        standard_rules: Option<
            &HashMap<String, crate::wallet::coin_selection::StandardSelectionRules>,
        >,
        recipient_geo: Option<&[String]>,
    ) -> Result<Vec<crate::wallet::coin_selection::RankedVoucher>, VoucherCoreError> {
        let target =
            crate::services::voucher_validation::parse_canonical_decimal_amount(target_amount)
                .map_err(|e| {
                    crate::error::VoucherCoreError::Wallet(
                        crate::error::WalletError::InvalidAmount {
                            reason: format!("Invalid target amount '{}': {}", target_amount, e),
                        },
                    )
                })?;
        let ranked = crate::wallet::coin_selection::rank_vouchers_with_rules(
            self,
            identity,
            target,
            standard_uuid_filter,
            is_test_filter,
            recipient_id,
            wot_bonuses,
            standard_rules,
            recipient_geo,
        );
        Ok(ranked)
    }

    /// Prepares a gravitational transfer plan with identity, test-realm filter, and WoT bonuses.
    pub fn prepare_transfer_with_context(
        &self,
        identity: &crate::models::profile::UserIdentity,
        target_amount: &str,
        standard_uuid_filter: Option<&str>,
        is_test_filter: Option<bool>,
        recipient_id: &str,
        wot_bonuses: Option<&HashMap<String, i64>>,
    ) -> Result<crate::wallet::coin_selection::TransferPlan, VoucherCoreError> {
        self.prepare_transfer_with_rules(
            identity,
            target_amount,
            standard_uuid_filter,
            is_test_filter,
            recipient_id,
            wot_bonuses,
            None,
            None,
        )
    }

    /// Prepares a gravitational transfer plan enforcing optional per-standard rules and recipient geo.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_transfer_with_rules(
        &self,
        identity: &crate::models::profile::UserIdentity,
        target_amount: &str,
        standard_uuid_filter: Option<&str>,
        is_test_filter: Option<bool>,
        recipient_id: &str,
        wot_bonuses: Option<&HashMap<String, i64>>,
        standard_rules: Option<
            &HashMap<String, crate::wallet::coin_selection::StandardSelectionRules>,
        >,
        recipient_geo: Option<&[String]>,
    ) -> Result<crate::wallet::coin_selection::TransferPlan, VoucherCoreError> {
        let target =
            crate::services::voucher_validation::parse_canonical_decimal_amount(target_amount)
                .map_err(|e| {
                    crate::error::VoucherCoreError::Wallet(
                        crate::error::WalletError::InvalidAmount {
                            reason: format!("Invalid target amount '{}': {}", target_amount, e),
                        },
                    )
                })?;
        let plan = crate::wallet::coin_selection::prepare_transfer_with_rules(
            self,
            identity,
            target,
            standard_uuid_filter,
            is_test_filter,
            recipient_id,
            wot_bonuses,
            standard_rules,
            recipient_geo,
        )?;
        Ok(plan)
    }

    /// Computes a deduplicated, exact-decimal overview of all given and received co-signatures
    /// grouped strictly by `(standard_uuid, is_test_voucher, role)`.
    pub fn get_endorsement_overview(
        &self,
        now_rfc3339: &str,
    ) -> Result<super::types::EndorsementOverview, VoucherCoreError> {
        use super::types::{
            EndorsementCounterpartySummary, EndorsementDirection, EndorsementGroup,
            EndorsementOverview, EndorsementStatus, EndorsementVoucherEntry,
        };
        use crate::models::signature::SignatureRoleMetadata;
        use crate::models::voucher::VoucherSignature;
        use std::collections::{BTreeMap, BTreeSet};

        let _now_dt = chrono::DateTime::parse_from_rfc3339(now_rfc3339)
            .map_err(|e| {
                VoucherCoreError::Validation(crate::error::ValidationError::InvalidTransaction(
                    format!("Invalid reference timestamp '{}': {}", now_rfc3339, e),
                ))
            })?
            .with_timezone(&chrono::Utc);

        let own_uid = crate::services::crypto::ValidatedUserId::parse_exact(&self.profile.user_id)?;
        let own_pk_bytes = own_uid.public_key().to_bytes();

        // 1. Group all wallet instances deterministically by `voucher_id`.
        let mut buckets: BTreeMap<&str, Vec<&crate::wallet::instance::VoucherInstance>> =
            BTreeMap::new();
        for inst in self.voucher_store.vouchers.values() {
            buckets
                .entry(inst.voucher.voucher_id.as_str())
                .or_default()
                .push(inst);
        }

        struct CounterpartyAccum {
            did: String,
            name: Option<String>,
            given_active: Decimal,
            given_active_count: u32,
            received_active: Decimal,
            received_active_count: u32,
            given_all: Decimal,
            given_all_count: u32,
            received_all: Decimal,
            received_all_count: u32,
            draft_count: u32,
            earliest_active_valid_until: Option<String>,
            latest_active_valid_until: Option<String>,
            entries: Vec<EndorsementVoucherEntry>,
        }

        struct GroupAccum {
            standard_uuid: String,
            display_standard_name: String,
            display_currency: String,
            is_test_voucher: bool,
            role: String,
            given_active: Decimal,
            given_active_count: u32,
            received_active: Decimal,
            received_active_count: u32,
            given_all: Decimal,
            given_all_count: u32,
            received_all: Decimal,
            received_all_count: u32,
            draft_count: u32,
            received_active_voucher_ids: BTreeSet<String>,
            received_all_voucher_ids: BTreeSet<String>,
            draft_voucher_ids: BTreeSet<String>,
            counterparties: BTreeMap<String, CounterpartyAccum>,
            all_entries: Vec<EndorsementVoucherEntry>,
        }

        let mut group_accums: BTreeMap<(String, bool, String), GroupAccum> = BTreeMap::new();
        let mut own_incomplete_drafts_count: u32 = 0;

        for instances in buckets.into_values() {
            let Some(rep) = pick_representative_instance(&instances) else {
                continue;
            };
            let is_quarantined = instances
                .iter()
                .any(|inst| matches!(inst.status, VoucherStatus::Quarantined { .. }));
            let voucher = &rep.voucher;
            let nominal = crate::services::voucher_validation::parse_canonical_decimal_amount(
                &voucher.nominal_value.amount,
            )
            .unwrap_or(Decimal::ZERO);
            let is_expired = voucher.is_expired(Some(now_rfc3339));

            // Deduplicate terminal outflow transactions across non-quarantined instances of the same voucher_id.
            let mut terminal_txs: BTreeMap<&str, Decimal> = BTreeMap::new();
            for inst in &instances {
                if matches!(inst.status, VoucherStatus::Quarantined { .. }) {
                    continue;
                }
                for tx in &inst.voucher.transactions {
                    if tx.t_type == "redeem" || tx.t_type == "claim" {
                        if let Ok(amt) =
                            crate::services::voucher_validation::parse_canonical_decimal_amount(
                                &tx.amount,
                            )
                        {
                            terminal_txs.entry(tx.t_id.as_str()).or_insert(amt);
                        }
                    }
                }
            }
            let redeemed_sum = terminal_txs
                .values()
                .copied()
                .fold(Decimal::ZERO, |acc, v| {
                    crate::services::voucher_validation::exact_add_nonneg_decimal(acc, v)
                        .unwrap_or(Decimal::MAX)
                });
            let is_fully_redeemed = nominal > Decimal::ZERO && redeemed_sum >= nominal;

            let creator_id_opt = voucher.creator_profile.id.as_deref().or_else(|| {
                voucher
                    .transactions
                    .first()
                    .and_then(|tx| tx.sender_id.as_deref())
            });
            let creator_pk = creator_id_opt.and_then(resolve_pubkey_bytes);
            let is_own_voucher = creator_id_opt == Some(own_uid.as_str());

            let mut pending_entries: Vec<(String, String, EndorsementVoucherEntry)> = Vec::new();

            if is_own_voucher {
                let has_circulated_or_active = instances.iter().any(|inst| {
                    !matches!(
                        inst.status,
                        VoucherStatus::Incomplete { .. } | VoucherStatus::Quarantined { .. }
                    ) || inst.voucher.transactions.len() > 1
                });
                if matches!(rep.status, VoucherStatus::Incomplete { .. })
                    && !has_circulated_or_active
                    && !is_quarantined
                    && !is_expired
                {
                    own_incomplete_drafts_count += 1;
                }

                let entry_status = if is_expired || is_fully_redeemed {
                    EndorsementStatus::ExpiredOrSettled
                } else if !has_circulated_or_active {
                    EndorsementStatus::Draft
                } else {
                    EndorsementStatus::Active
                };

                // Deduplicate non-creator signatures across instances by `(signer_key_hex, role)`.
                let mut seen_sigs: BTreeSet<(String, String)> = BTreeSet::new();
                for inst in &instances {
                    for sig in &inst.voucher.signatures {
                        if sig.role.eq_ignore_ascii_case("creator") {
                            continue;
                        }
                        let Some(signer_pk) = resolve_pubkey_bytes(&sig.signer_id) else {
                            continue;
                        };
                        if signer_pk == own_pk_bytes {
                            continue;
                        }
                        let key_hex = hex::encode(signer_pk);
                        let role = sig.role.trim().to_ascii_lowercase();
                        if role.is_empty() || role == "creator" {
                            continue;
                        }
                        if !seen_sigs.insert((key_hex.clone(), role.clone())) {
                            continue;
                        }
                        let counterparty_name =
                            sig.details.as_ref().and_then(format_public_profile_name);
                        pending_entries.push((
                            key_hex,
                            role.clone(),
                            EndorsementVoucherEntry {
                                local_instance_id: rep.local_instance_id.clone(),
                                voucher_id: voucher.voucher_id.clone(),
                                direction: EndorsementDirection::Received,
                                status: entry_status,
                                role,
                                nominal_amount: nominal.normalize().to_string(),
                                valid_until: voucher.valid_until.clone(),
                                signature_time: Some(sig.signature_time.clone()),
                                statement: sig.statement.clone(),
                                counterparty_did: sig.signer_id.clone(),
                                counterparty_name,
                                is_fully_redeemed,
                                is_quarantined,
                            },
                        ));
                    }
                }
            } else {
                // Foreign voucher: collect roles signed by own identity (either Endorsed instance or attached sig).
                let mut own_roles: BTreeMap<String, Option<&VoucherSignature>> = BTreeMap::new();
                for inst in &instances {
                    if let VoucherStatus::Endorsed { role } = &inst.status {
                        let role_key = role.trim().to_ascii_lowercase();
                        if !role_key.is_empty() && role_key != "creator" {
                            own_roles.entry(role_key).or_insert(None);
                        }
                    }
                    for sig in &inst.voucher.signatures {
                        if sig.role.eq_ignore_ascii_case("creator") {
                            continue;
                        }
                        if sig.signer_id == own_uid.as_str() {
                            let role_key = sig.role.trim().to_ascii_lowercase();
                            if role_key.is_empty() {
                                continue;
                            }
                            if let Some(slot) = own_roles.get_mut(&role_key) {
                                if slot.is_none() {
                                    *slot = Some(sig);
                                }
                            } else {
                                own_roles.insert(role_key, Some(sig));
                            }
                        }
                    }
                }
                if own_roles.is_empty() {
                    continue;
                }

                let (counterparty_key_hex, counterparty_did) = match (creator_pk, creator_id_opt) {
                    (Some(pk), Some(did)) => (hex::encode(pk), did.to_string()),
                    _ => (
                        "unknown".to_string(),
                        creator_id_opt.unwrap_or("unknown").to_string(),
                    ),
                };
                let counterparty_name = format_public_profile_name(&voucher.creator_profile);
                let entry_status = if is_expired || is_fully_redeemed {
                    EndorsementStatus::ExpiredOrSettled
                } else {
                    EndorsementStatus::Active
                };

                for (role, sig_opt) in own_roles {
                    pending_entries.push((
                        counterparty_key_hex.clone(),
                        role.clone(),
                        EndorsementVoucherEntry {
                            local_instance_id: rep.local_instance_id.clone(),
                            voucher_id: voucher.voucher_id.clone(),
                            direction: EndorsementDirection::Given,
                            status: entry_status,
                            role,
                            nominal_amount: nominal.normalize().to_string(),
                            valid_until: voucher.valid_until.clone(),
                            signature_time: sig_opt.map(|s| s.signature_time.clone()),
                            statement: sig_opt.and_then(|s| s.statement.clone()),
                            counterparty_did: counterparty_did.clone(),
                            counterparty_name: counterparty_name.clone(),
                            is_fully_redeemed,
                            is_quarantined,
                        },
                    ));
                }
            }

            if pending_entries.is_empty() {
                continue;
            }

            let raw_unit = voucher
                .nominal_value
                .abbreviation
                .as_deref()
                .filter(|s| !s.is_empty())
                .unwrap_or(&voucher.nominal_value.unit);
            let display_currency = format_bff_name(raw_unit, voucher.non_redeemable_test_voucher);
            let display_standard_name = format_bff_name(
                &voucher.voucher_standard.name,
                voucher.non_redeemable_test_voucher,
            );

            for (cp_key_hex, role, entry) in pending_entries {
                let group_key = (
                    voucher.voucher_standard.uuid.clone(),
                    voucher.non_redeemable_test_voucher,
                    role.clone(),
                );
                let group = group_accums.entry(group_key).or_insert_with(|| GroupAccum {
                    standard_uuid: voucher.voucher_standard.uuid.clone(),
                    display_standard_name: display_standard_name.clone(),
                    display_currency: display_currency.clone(),
                    is_test_voucher: voucher.non_redeemable_test_voucher,
                    role,
                    given_active: Decimal::ZERO,
                    given_active_count: 0,
                    received_active: Decimal::ZERO,
                    received_active_count: 0,
                    given_all: Decimal::ZERO,
                    given_all_count: 0,
                    received_all: Decimal::ZERO,
                    received_all_count: 0,
                    draft_count: 0,
                    received_active_voucher_ids: BTreeSet::new(),
                    received_all_voucher_ids: BTreeSet::new(),
                    draft_voucher_ids: BTreeSet::new(),
                    counterparties: BTreeMap::new(),
                    all_entries: Vec::new(),
                });

                let cp =
                    group
                        .counterparties
                        .entry(cp_key_hex)
                        .or_insert_with(|| CounterpartyAccum {
                            did: entry.counterparty_did.clone(),
                            name: entry.counterparty_name.clone(),
                            given_active: Decimal::ZERO,
                            given_active_count: 0,
                            received_active: Decimal::ZERO,
                            received_active_count: 0,
                            given_all: Decimal::ZERO,
                            given_all_count: 0,
                            received_all: Decimal::ZERO,
                            received_all_count: 0,
                            draft_count: 0,
                            earliest_active_valid_until: None,
                            latest_active_valid_until: None,
                            entries: Vec::new(),
                        });
                if cp.name.is_none() && entry.counterparty_name.is_some() {
                    cp.name = entry.counterparty_name.clone();
                }

                let sat_add = |a: Decimal, b: Decimal| {
                    crate::services::voucher_validation::exact_add_nonneg_decimal(a, b)
                        .unwrap_or(Decimal::MAX)
                };
                match entry.direction {
                    EndorsementDirection::Given => {
                        group.given_all = sat_add(group.given_all, nominal);
                        group.given_all_count += 1;
                        cp.given_all = sat_add(cp.given_all, nominal);
                        cp.given_all_count += 1;
                    }
                    EndorsementDirection::Received => {
                        if group
                            .received_all_voucher_ids
                            .insert(entry.voucher_id.clone())
                        {
                            group.received_all = sat_add(group.received_all, nominal);
                            group.received_all_count += 1;
                        }
                        cp.received_all = sat_add(cp.received_all, nominal);
                        cp.received_all_count += 1;
                    }
                }

                match entry.status {
                    EndorsementStatus::Active => {
                        match entry.direction {
                            EndorsementDirection::Given => {
                                group.given_active = sat_add(group.given_active, nominal);
                                group.given_active_count += 1;
                                cp.given_active = sat_add(cp.given_active, nominal);
                                cp.given_active_count += 1;
                            }
                            EndorsementDirection::Received => {
                                if group
                                    .received_active_voucher_ids
                                    .insert(entry.voucher_id.clone())
                                {
                                    group.received_active = sat_add(group.received_active, nominal);
                                    group.received_active_count += 1;
                                }
                                cp.received_active = sat_add(cp.received_active, nominal);
                                cp.received_active_count += 1;
                            }
                        }
                        update_valid_until_bounds(
                            &mut cp.earliest_active_valid_until,
                            &mut cp.latest_active_valid_until,
                            &entry.valid_until,
                        );
                    }
                    EndorsementStatus::Draft => {
                        let count_draft_in_group = match entry.direction {
                            EndorsementDirection::Given => true,
                            EndorsementDirection::Received => {
                                group.draft_voucher_ids.insert(entry.voucher_id.clone())
                            }
                        };
                        if count_draft_in_group {
                            group.draft_count += 1;
                        }
                        cp.draft_count += 1;
                    }
                    EndorsementStatus::ExpiredOrSettled => {}
                }

                cp.entries.push(entry.clone());
                group.all_entries.push(entry);
            }
        }

        let mut groups: Vec<EndorsementGroup> = group_accums
            .into_values()
            .map(|mut g| {
                let role_meta = SignatureRoleMetadata::for_role(&g.role);
                let mut name_by_pk: BTreeMap<[u8; 32], String> = BTreeMap::new();
                for cp in g.counterparties.values() {
                    if let (Some(name), Some(pk)) = (&cp.name, resolve_pubkey_bytes(&cp.did)) {
                        name_by_pk.entry(pk).or_insert_with(|| name.clone());
                    }
                }
                for entry in &mut g.all_entries {
                    if entry.counterparty_name.is_none() {
                        if let Some(pk) = resolve_pubkey_bytes(&entry.counterparty_did) {
                            if let Some(name) = name_by_pk.get(&pk) {
                                entry.counterparty_name = Some(name.clone());
                            }
                        }
                    }
                }
                sort_endorsement_entries(&mut g.all_entries);
                let mut counterparties: Vec<EndorsementCounterpartySummary> = g
                    .counterparties
                    .into_iter()
                    .map(|(key_hex, mut cp)| {
                        for entry in &mut cp.entries {
                            if entry.counterparty_name.is_none() {
                                entry.counterparty_name = cp.name.clone();
                            }
                        }
                        sort_endorsement_entries(&mut cp.entries);
                        let net = cp.received_active.saturating_sub(cp.given_active);
                        let net_all = cp.received_all.saturating_sub(cp.given_all);
                        EndorsementCounterpartySummary {
                            counterparty_key_hex: key_hex,
                            counterparty_did: cp.did,
                            counterparty_name: cp.name,
                            given_active_amount: cp.given_active.normalize().to_string(),
                            given_active_count: cp.given_active_count,
                            received_active_amount: cp.received_active.normalize().to_string(),
                            received_active_count: cp.received_active_count,
                            net_active_balance: net.normalize().to_string(),
                            given_all_amount: cp.given_all.normalize().to_string(),
                            given_all_count: cp.given_all_count,
                            received_all_amount: cp.received_all.normalize().to_string(),
                            received_all_count: cp.received_all_count,
                            net_all_balance: net_all.normalize().to_string(),
                            draft_count: cp.draft_count,
                            earliest_active_valid_until: cp.earliest_active_valid_until,
                            latest_active_valid_until: cp.latest_active_valid_until,
                            entries: cp.entries,
                        }
                    })
                    .collect();

                counterparties.sort_by(|a, b| {
                    let vol_a = Decimal::from_str(&a.given_active_amount)
                        .unwrap_or(Decimal::ZERO)
                        .saturating_add(
                            Decimal::from_str(&a.received_active_amount).unwrap_or(Decimal::ZERO),
                        );
                    let vol_b = Decimal::from_str(&b.given_active_amount)
                        .unwrap_or(Decimal::ZERO)
                        .saturating_add(
                            Decimal::from_str(&b.received_active_amount).unwrap_or(Decimal::ZERO),
                        );
                    vol_b
                        .cmp(&vol_a)
                        .then_with(|| b.draft_count.cmp(&a.draft_count))
                        .then_with(|| a.counterparty_did.cmp(&b.counterparty_did))
                });

                EndorsementGroup {
                    standard_uuid: g.standard_uuid,
                    display_standard_name: g.display_standard_name,
                    display_currency: g.display_currency,
                    is_test_voucher: g.is_test_voucher,
                    role: g.role,
                    role_category: role_meta.category,
                    carries_liability: role_meta.carries_liability,
                    given_active_total: g.given_active.normalize().to_string(),
                    given_active_count: g.given_active_count,
                    received_active_total: g.received_active.normalize().to_string(),
                    received_active_count: g.received_active_count,
                    given_all_total: g.given_all.normalize().to_string(),
                    given_all_count: g.given_all_count,
                    received_all_total: g.received_all.normalize().to_string(),
                    received_all_count: g.received_all_count,
                    draft_count: g.draft_count,
                    counterparties,
                    all_entries: g.all_entries,
                }
            })
            .collect();

        groups.sort_by(|a, b| {
            a.is_test_voucher
                .cmp(&b.is_test_voucher)
                .then_with(|| a.display_standard_name.cmp(&b.display_standard_name))
                .then_with(|| (a.role != "guarantor").cmp(&(b.role != "guarantor")))
                .then_with(|| a.role.cmp(&b.role))
        });

        Ok(EndorsementOverview {
            groups,
            own_incomplete_drafts_count,
        })
    }
}

fn pick_representative_instance<'a>(
    instances: &[&'a crate::wallet::instance::VoucherInstance],
) -> Option<&'a crate::wallet::instance::VoucherInstance> {
    let status_prio = |s: &VoucherStatus| -> u8 {
        match s {
            VoucherStatus::Active => 0,
            VoucherStatus::PendingReconciliation { .. } => 1,
            VoucherStatus::Incomplete { .. } => 2,
            VoucherStatus::Endorsed { .. } => 3,
            VoucherStatus::Archived => 4,
            VoucherStatus::Expired => 5,
            VoucherStatus::Quarantined { .. } => 6,
        }
    };
    instances.iter().copied().min_by(|a, b| {
        status_prio(&a.status)
            .cmp(&status_prio(&b.status))
            .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
    })
}

fn resolve_pubkey_bytes(user_id: &str) -> Option<[u8; 32]> {
    crate::services::crypto::ValidatedUserId::parse_exact(user_id)
        .map(|v| v.public_key().to_bytes())
        .ok()
}

fn format_public_profile_name(profile: &crate::models::profile::PublicProfile) -> Option<String> {
    let first = profile.first_name.as_deref().unwrap_or("").trim();
    let last = profile.last_name.as_deref().unwrap_or("").trim();
    let full = match (first.is_empty(), last.is_empty()) {
        (false, false) => format!("{first} {last}"),
        (false, true) => first.to_string(),
        (true, false) => last.to_string(),
        (true, true) => String::new(),
    };
    if !full.is_empty() {
        return Some(full);
    }
    let org = profile.organization.as_deref().unwrap_or("").trim();
    if !org.is_empty() {
        return Some(org.to_string());
    }
    None
}

fn update_valid_until_bounds(
    earliest: &mut Option<String>,
    latest: &mut Option<String>,
    candidate: &str,
) {
    let cand_dt = chrono::DateTime::parse_from_rfc3339(candidate)
        .ok()
        .map(|dt| dt.with_timezone(&chrono::Utc));
    match earliest {
        None => *earliest = Some(candidate.to_string()),
        Some(curr) => {
            let curr_dt = chrono::DateTime::parse_from_rfc3339(curr)
                .ok()
                .map(|dt| dt.with_timezone(&chrono::Utc));
            if matches!((cand_dt, curr_dt), (Some(a), Some(b)) if a < b)
                || (cand_dt.is_none() && candidate < curr.as_str())
            {
                *earliest = Some(candidate.to_string());
            }
        }
    }
    match latest {
        None => *latest = Some(candidate.to_string()),
        Some(curr) => {
            let curr_dt = chrono::DateTime::parse_from_rfc3339(curr)
                .ok()
                .map(|dt| dt.with_timezone(&chrono::Utc));
            if matches!((cand_dt, curr_dt), (Some(a), Some(b)) if a > b)
                || (cand_dt.is_none() && candidate > curr.as_str())
            {
                *latest = Some(candidate.to_string());
            }
        }
    }
}

fn sort_endorsement_entries(entries: &mut [super::types::EndorsementVoucherEntry]) {
    use super::types::EndorsementStatus;
    let status_prio = |s: EndorsementStatus| -> u8 {
        match s {
            EndorsementStatus::Active => 0,
            EndorsementStatus::Draft => 1,
            EndorsementStatus::ExpiredOrSettled => 2,
        }
    };
    entries.sort_by(|a, b| {
        status_prio(a.status)
            .cmp(&status_prio(b.status))
            .then_with(|| {
                let da = chrono::DateTime::parse_from_rfc3339(&a.valid_until)
                    .ok()
                    .map(|dt| dt.with_timezone(&chrono::Utc));
                let db = chrono::DateTime::parse_from_rfc3339(&b.valid_until)
                    .ok()
                    .map(|dt| dt.with_timezone(&chrono::Utc));
                da.cmp(&db).then_with(|| a.valid_until.cmp(&b.valid_until))
            })
            .then_with(|| a.voucher_id.cmp(&b.voucher_id))
    });
}

#[cfg(test)]
mod block_3d2_tests {
    use crate::models::conflict::{
        ConflictRole, ProofOfDoubleSpend, ProofOrigin, ProofStoreEntry, TrustStatus,
    };
    use crate::models::voucher::{Transaction, ValueDefinition, Voucher};
    use crate::test_utils::{
        ACTORS, REGULAR_TEST_STANDARD, create_custom_standard, setup_in_memory_wallet,
    };
    use crate::wallet::instance::VoucherStatus;

    #[test]
    fn test_17a_test_voucher_proof_ignored_by_check_reputation() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        let proof_id = "proof-test-voucher-17a".to_string();
        let proof = ProofOfDoubleSpend {
            schema_version: crate::models::conflict::CURRENT_PROOF_SCHEMA_VERSION,
            proof_id: proof_id.clone(),
            offender_id: bob.user_id.clone(),
            fork_point_prev_hash: "prev".into(),
            ds_tag: "ds-17a".into(),
            conflicting_transactions: vec![],
            fingerprints: vec![],
            relay_evidence: None,
            deletable_at: "2099-01-01T00:00:00Z".into(),
            reporter_id: alice.user_id.clone(),
            report_timestamp: "2026-01-01T00:00:00Z".into(),
            reporter_signature: "sig".into(),
            affected_voucher_name: None,
            voucher_standard_uuid: None,
            resolutions: None,
            non_redeemable_test_voucher: true,
        };
        wallet.proof_store.proofs.insert(
            proof_id,
            ProofStoreEntry {
                proof,
                local_override: false,
                local_note: None,
                conflict_role: ConflictRole::Witness,
                origin: ProofOrigin::Local,
            },
        );

        assert_eq!(
            wallet.check_reputation(&bob.user_id),
            TrustStatus::Clean,
            "Double-spend proof from a test voucher MUST NOT mark an identity as KnownOffender"
        );
    }

    #[test]
    fn test_10_asset_classes_and_balances_separate_colliding_units_by_standard_uuid_and_test_flag()
    {
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        let nonce_bytes = [7u8; 32];
        let nonce_b58 = bs58::encode(nonce_bytes).into_string();
        let holder_key =
            crate::services::crypto::derive_holder_ephemeral_key(&alice.signing_key, &nonce_bytes)
                .unwrap();
        let holder_pub_hash =
            crate::services::crypto::get_hash(holder_key.verifying_key().to_bytes());

        for (id, uuid, name, unit) in [
            (
                "v-std-a",
                "11111111-1111-1111-1111-111111111111",
                "Minuto",
                "Min",
            ),
            (
                "v-std-b",
                "22222222-2222-2222-2222-222222222222",
                "Minuto",
                "Min",
            ),
        ] {
            let mut v = Voucher::default();
            v.voucher_id = id.into();
            v.voucher_nonce = nonce_b58.clone();
            v.voucher_standard.uuid = uuid.into();
            v.voucher_standard.name = name.into();
            v.nominal_value = ValueDefinition {
                unit: unit.into(),
                abbreviation: Some(unit.into()),
                amount: "25.00".into(),
                description: None,
            };
            v.valid_until = "2099-01-01T00:00:00Z".into();
            v.transactions.push(Transaction {
                t_type: "init".into(),
                t_time: "2024-01-01T00:00:00Z".into(),
                amount: "25.00".into(),
                sender_id: Some(alice.user_id.clone()),
                recipient_id: alice.user_id.clone(),
                receiver_ephemeral_pub_hash: Some(holder_pub_hash.clone()),
                ..Default::default()
            });
            wallet.add_voucher_instance(id.into(), v, VoucherStatus::Active);
        }

        // Same standard UUID & same test flag with mismatched stored unit label must aggregate into ONE AssetClass.
        let mut v_same_std = Voucher::default();
        v_same_std.voucher_id = "v-std-a-2".into();
        v_same_std.voucher_nonce = nonce_b58;
        v_same_std.voucher_standard.uuid = "11111111-1111-1111-1111-111111111111".into();
        v_same_std.voucher_standard.name = "Minuto".into();
        v_same_std.nominal_value = ValueDefinition {
            unit: "OtherUnitLabel".into(),
            abbreviation: Some("OtherUnitLabel".into()),
            amount: "10.00".into(),
            description: None,
        };
        v_same_std.valid_until = "2099-01-01T00:00:00Z".into();
        v_same_std.transactions.push(Transaction {
            t_type: "init".into(),
            t_time: "2024-01-01T00:00:00Z".into(),
            amount: "10.00".into(),
            sender_id: Some(alice.user_id.clone()),
            recipient_id: alice.user_id.clone(),
            receiver_ephemeral_pub_hash: Some(holder_pub_hash),
            ..Default::default()
        });
        wallet.add_voucher_instance("v-std-a-2".into(), v_same_std, VoucherStatus::Active);

        let balances = wallet.get_total_balance_by_currency(alice);
        assert_eq!(
            balances.len(),
            2,
            "AssetClass key must group strictly by (standard_uuid, is_test_voucher), yielding 2 balances, got: {balances:?}"
        );
        let std_a_bal = balances
            .iter()
            .find(|b| b.standard_uuid == "11111111-1111-1111-1111-111111111111")
            .expect("std A balance");
        assert_eq!(std_a_bal.total_amount, "35.00");
    }

    #[test]
    fn test_19_and_s3_6a_effective_status_and_unredeemed_expired_balance() {
        let alice = &ACTORS.alice.identity;
        let mut wallet = setup_in_memory_wallet(alice);

        let nonce_bytes = [8u8; 32];
        let holder_key =
            crate::services::crypto::derive_holder_ephemeral_key(&alice.signing_key, &nonce_bytes)
                .unwrap();
        let holder_pub_hash =
            crate::services::crypto::get_hash(holder_key.verifying_key().to_bytes());

        let (std_def, _) = create_custom_standard(&REGULAR_TEST_STANDARD.0, |_| {});
        let mut stale_expired = Voucher::default();
        stale_expired.voucher_id = "stale-exp-1".into();
        stale_expired.voucher_nonce = bs58::encode(nonce_bytes).into_string();
        stale_expired.voucher_standard.uuid = std_def.immutable.identity.uuid.clone();
        stale_expired.voucher_standard.name = std_def.immutable.identity.name.clone();
        stale_expired.nominal_value = ValueDefinition {
            unit: "Min".into(),
            abbreviation: Some("Min".into()),
            amount: "50.00".into(),
            description: None,
        };
        stale_expired.creation_date = "2020-01-01T00:00:00Z".into();
        stale_expired.valid_until = "2022-01-01T00:00:00Z".into();
        stale_expired.transactions.push(Transaction {
            t_type: "init".into(),
            amount: "50.00".into(),
            sender_id: Some(alice.user_id.clone()),
            recipient_id: alice.user_id.clone(),
            receiver_ephemeral_pub_hash: Some(holder_pub_hash),
            ..Default::default()
        });

        // Stored status is still Active (e.g. sweep skipped during clock drift or long-running session).
        wallet.add_voucher_instance("stale-exp-1".into(), stale_expired, VoucherStatus::Active);

        let details = wallet.get_voucher_details("stale-exp-1").unwrap();
        assert_eq!(
            details.status,
            VoucherStatus::Expired,
            "get_voucher_details must report effective status Expired"
        );

        let list = wallet.list_vouchers(alice, None, None, None);
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].status, VoucherStatus::Expired);
        assert_eq!(
            list[0].current_amount, "50.00",
            "S3-6a: unredeemed Expired voucher must preserve its real remaining amount in list_vouchers"
        );

        let expired_filtered =
            wallet.list_vouchers(alice, None, Some(&[VoucherStatus::Expired]), None);
        assert_eq!(expired_filtered.len(), 1);

        assert!(
            wallet.get_total_balance_by_currency(alice).is_empty(),
            "Spendable balance must exclude effectively expired vouchers"
        );
        assert!(
            wallet.get_active_asset_classes(alice, None).is_empty(),
            "Active asset classes must exclude effectively expired vouchers"
        );
    }

    #[test]
    fn test_19_forward_clock_drift_40d_runs_sweep_while_6y_skips_cleanup_on_login() {
        use crate::app_service::AppService;
        use crate::models::profile::PublicProfile;
        use crate::models::seal::{ProfileCreationOrigin, WalletSeal};
        use crate::models::storage_integrity::StorageIntegrityRecord;
        use crate::models::voucher::NewVoucherData;
        use crate::storage::{AuthMethod, FileStorage, seal_service::SealService};
        use crate::test_utils::create_voucher_for_manipulation;
        use crate::wallet::Wallet;

        let dir = tempfile::tempdir().unwrap();
        let mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
        let pw = "test-pass";

        let setup_sealed_profile = |subdir: &str, seal_ts: chrono::DateTime<chrono::Utc>| {
            let root = dir.path().join(subdir);
            std::fs::create_dir_all(&root).unwrap();
            let mut svc = AppService::new(&root).unwrap();
            svc.create_profile(
                "Alice",
                mnemonic,
                None,
                pw,
                crate::MnemonicLanguage::English,
                format!("dev-{subdir}"),
                false,
                ProfileCreationOrigin::Fresh,
            )
            .unwrap();
            let prof = svc.list_profiles().unwrap().into_iter().next().unwrap();
            svc.login(&prof.folder_name, pw, false, format!("dev-{subdir}"))
                .unwrap();
            let dev_id = svc.with_wallet(|w| w.local_instance_id.clone()).unwrap();
            svc.logout();

            let profile_dir = root.join(&prof.folder_name);
            let mut storage = FileStorage::new(&profile_dir);
            let auth = AuthMethod::Password(pw);
            let (mut wallet, identity) = Wallet::load(&storage, &auth, dev_id.clone()).unwrap();

            let mut v_exp = create_voucher_for_manipulation(
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(identity.user_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "10.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P1Y".into()),
                    ..Default::default()
                },
                &REGULAR_TEST_STANDARD.0,
                &REGULAR_TEST_STANDARD.1,
                &identity.signing_key,
            );
            v_exp.creation_date = "2020-01-01T00:00:00Z".into();
            v_exp.valid_until = "2021-01-01T00:00:00Z".into();
            wallet.add_voucher_instance("v-exp".into(), v_exp, VoucherStatus::Active);

            let mut v_old_arch = create_voucher_for_manipulation(
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(identity.user_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "10.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P1Y".into()),
                    ..Default::default()
                },
                &REGULAR_TEST_STANDARD.0,
                &REGULAR_TEST_STANDARD.1,
                &identity.signing_key,
            );
            v_old_arch.creation_date = "2018-01-01T00:00:00Z".into();
            v_old_arch.valid_until = "2020-01-01T00:00:00Z".into();
            wallet.add_voucher_instance("v-old-arch".into(), v_old_arch, VoucherStatus::Archived);

            wallet.save(&mut storage, &identity, &auth).unwrap();
            SealService::persist_seal_for_wallet_state(&mut storage, &identity, &auth, &wallet)
                .unwrap();

            // Backdate seal payload timestamp and re-sign seal + integrity record cleanly.
            let mut record = storage.load_seal(&auth).unwrap().unwrap();
            let mut payload = record.seal.payload.clone();
            payload.timestamp = seal_ts.to_rfc3339_opts(chrono::SecondsFormat::Secs, true);
            let canonical = crate::services::utils::to_canonical_json(&payload).unwrap();
            let digest = crate::services::crypto::get_hash(canonical.as_bytes());
            let sig = crate::services::crypto::sign_ed25519_domain(
                &identity.signing_key,
                crate::services::crypto::SIG_DOMAIN_SEAL,
                digest.as_bytes(),
            );
            let resigned_seal = WalletSeal {
                payload,
                signature: bs58::encode(sig.to_bytes()).into_string(),
            };
            record.seal = resigned_seal.clone();
            record.recent_seals.clear();
            record.push_seal(resigned_seal.clone());
            storage.save_seal(&auth, &record).unwrap();
            let item_hashes = storage.get_all_item_hashes().unwrap();
            let integrity =
                StorageIntegrityRecord::create_record(&identity, &resigned_seal, item_hashes)
                    .unwrap();
            storage.save_integrity(&integrity).unwrap();

            (root, prof.folder_name, dev_id)
        };

        // Case A: 40 days forward (> old 30d limit, <= new 5Y limit) -> sweep AND cleanup MUST run!
        let (root_40d, folder_40d, dev_40d) =
            setup_sealed_profile("p40d", chrono::Utc::now() - chrono::Duration::days(40));
        let mut svc_40d = AppService::new(&root_40d).unwrap();
        svc_40d.login(&folder_40d, pw, true, dev_40d).unwrap();
        let (exp_status, has_arch) = svc_40d
            .with_wallet(|w| {
                (
                    w.voucher_store
                        .vouchers
                        .get("v-exp")
                        .unwrap()
                        .status
                        .clone(),
                    w.voucher_store.vouchers.contains_key("v-old-arch"),
                )
            })
            .unwrap();
        assert_eq!(
            exp_status,
            VoucherStatus::Expired,
            "40-day offline gap must NOT skip the expiration sweep"
        );
        assert!(
            !has_arch,
            "40-day offline gap must still run normal cleanup_on_login"
        );
        svc_40d.logout();

        // Case B: 6 years forward (> 5Y limit) -> clock drift detected, sweep AND cleanup_on_login skipped!
        let (root_6y, folder_6y, dev_6y) =
            setup_sealed_profile("p6y", chrono::Utc::now() - chrono::Duration::days(365 * 6));
        let mut svc_6y = AppService::new(&root_6y).unwrap();
        svc_6y.login(&folder_6y, pw, true, dev_6y).unwrap();
        let (exp_status_6y, has_arch_6y) = svc_6y
            .with_wallet(|w| {
                (
                    w.voucher_store
                        .vouchers
                        .get("v-exp")
                        .unwrap()
                        .status
                        .clone(),
                    w.voucher_store.vouchers.contains_key("v-old-arch"),
                )
            })
            .unwrap();
        assert_eq!(
            exp_status_6y,
            VoucherStatus::Active,
            "6-year forward clock drift (> 5Y) MUST skip stored status expiration sweep"
        );
        assert!(
            has_arch_6y,
            "6-year forward clock drift (> 5Y) MUST skip cleanup_on_login to protect valid data"
        );
        svc_6y.logout();
    }

    #[test]
    fn f18_can_courtesy_redeem_voucher_mirrors_transfer_guards() {
        let alice = &crate::test_utils::ACTORS.alice.identity;
        let bob = &crate::test_utils::ACTORS.bob.identity;
        let mut bob_wallet = crate::test_utils::setup_in_memory_wallet(bob);
        let (std_def, std_hash) = crate::test_utils::create_custom_standard(
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            |s| {
                s.immutable.issuance.additional_signatures_range = vec![0, 5];
                s.immutable.features.privacy_mode =
                    crate::models::voucher_standard_definition::PrivacyMode::Public;
            },
        );
        let alice_wallet = crate::test_utils::setup_in_memory_wallet(alice);
        let mut voucher = crate::test_utils::create_voucher_for_manipulation(
            crate::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "20.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P1Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        );
        let eph = crate::test_utils::derive_holder_key(&voucher, &alice.signing_key);
        let (transferred_voucher, _) = crate::Voucher::create_transaction(
            &voucher,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            eph,
            &bob.user_id,
            "20.00",
            None,
        )
        .unwrap();
        voucher = transferred_voucher;
        let lid = crate::Wallet::calculate_local_instance_id(&voucher, &bob.user_id).unwrap();
        let inst = crate::VoucherInstance {
            voucher: voucher.clone(),
            status: VoucherStatus::Active,
            local_instance_id: lid.clone(),
        };
        bob_wallet
            .voucher_store
            .vouchers
            .insert(lid.clone(), inst.clone());
        let vu = chrono::DateTime::parse_from_rfc3339(&voucher.valid_until)
            .unwrap()
            .with_timezone(&chrono::Utc);

        // Before expiry: false (not expired yet).
        assert!(!bob_wallet.can_courtesy_redeem_voucher(
            &lid,
            &inst,
            bob,
            vu - chrono::Duration::days(1),
        ));
        // After expiry within grace: true!
        assert!(bob_wallet.can_courtesy_redeem_voucher(
            &lid,
            &inst,
            bob,
            vu + chrono::Duration::days(1),
        ));
        // Past courtesy grace (> 90d default / > MAX): false!
        assert!(!bob_wallet.can_courtesy_redeem_voucher(
            &lid,
            &inst,
            bob,
            vu + chrono::Duration::days(400),
        ));
        // Creator self: false!
        assert!(!alice_wallet.can_courtesy_redeem_voucher(
            &lid,
            &inst,
            alice,
            vu + chrono::Duration::days(1),
        ));
    }

    #[test]
    fn test_evaluate_voucher_spendability_consolidation_32_boundary_and_6_split_voucher() {
        let alice = &crate::test_utils::ACTORS.alice.identity;
        let bob = &crate::test_utils::ACTORS.bob.identity;
        let (std_def, std_hash) = crate::test_utils::create_custom_standard(
            &crate::test_utils::REGULAR_TEST_STANDARD.0,
            |s| {
                s.immutable.features.privacy_mode =
                    crate::models::voucher_standard_definition::PrivacyMode::Public;
            },
        );
        let v_base = crate::test_utils::create_voucher_for_manipulation(
            crate::NewVoucherData {
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(alice.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: crate::models::voucher::ValueDefinition {
                    amount: "50.00".into(),
                    ..Default::default()
                },
                validity_duration: Some("P2Y".into()),
                non_redeemable_test_voucher: true,
                ..Default::default()
            },
            &std_def,
            &std_hash,
            &alice.signing_key,
        );
        let eph = crate::test_utils::derive_holder_key(&v_base, &alice.signing_key);
        let (v_transferred, s_bob) = crate::Voucher::create_transaction(
            &v_base,
            &std_def,
            &alice.user_id,
            &alice.signing_key,
            eph,
            &bob.user_id,
            "50.00",
            None,
        )
        .unwrap();
        let bob_seed =
            crate::services::crypto::decode_bs58_fixed::<32>(&s_bob.recipient_seed, "seed")
                .unwrap();
        let bob_eph =
            crate::services::crypto::derive_owned_ephemeral_key(&bob.signing_key, &bob_seed)
                .unwrap();
        let (mut v_eigen, _) = crate::Voucher::create_transaction(
            &v_transferred,
            &std_def,
            &bob.user_id,
            &bob.signing_key,
            bob_eph,
            &alice.user_id,
            "50.00",
            None,
        )
        .unwrap();
        // Set up creator's own voucher at len == 31 (< CONSOLIDATION_ZONE_THRESHOLD = 32) vs len == 32.
        let last_tx = v_transferred.transactions.last().unwrap().clone();
        while v_eigen.transactions.len() < crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD - 1
        {
            let mut pad = last_tx.clone();
            pad.t_type = "transfer".to_string();
            v_eigen.transactions.insert(1, pad);
        }
        assert_eq!(
            v_eigen.transactions.len(),
            crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD - 1
        );

        let now = chrono::Utc::now();
        let mut alice_wallet = crate::test_utils::setup_in_memory_wallet(alice);
        let a_lid = "eigen-31".to_string();
        let a_inst_31 = crate::VoucherInstance {
            voucher: v_eigen.clone(),
            status: VoucherStatus::Active,
            local_instance_id: a_lid.clone(),
        };
        alice_wallet
            .voucher_store
            .vouchers
            .insert(a_lid.clone(), a_inst_31.clone());
        let eval_31 = alice_wallet
            .evaluate_voucher_spendability(&a_lid, &a_inst_31, alice, None, None, now)
            .expect("Creator voucher at len=31 (< 32) must remain spendable");
        assert!(eval_31.is_eigen);
        assert!(!eval_31.in_firewall);

        v_eigen.transactions.insert(1, last_tx.clone());
        assert_eq!(
            v_eigen.transactions.len(),
            crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD
        );
        let a_inst_32 = crate::VoucherInstance {
            voucher: v_eigen,
            status: VoucherStatus::Active,
            local_instance_id: a_lid.clone(),
        };
        assert!(
            alice_wallet
                .evaluate_voucher_spendability(&a_lid, &a_inst_32, alice, None, None, now)
                .is_none(),
            "Creator voucher at len=32 (>= CONSOLIDATION_ZONE_THRESHOLD) must be blocked by firewall"
        );

        // Non-creator voucher at len == 32 and with 6 splits MUST remain spendable for Bob.
        let mut v_bob = v_transferred;
        for idx in 0..crate::models::voucher::MAX_SPLITS_PER_PATH {
            let mut stx = last_tx.clone();
            stx.t_type = "split".to_string();
            stx.t_id = format!("split-{idx}");
            v_bob.transactions.insert(1, stx);
        }
        while v_bob.transactions.len() < crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD {
            let mut pad = last_tx.clone();
            pad.t_type = "transfer".to_string();
            v_bob.transactions.insert(1, pad);
        }
        assert!(v_bob.transactions.len() >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD);
        assert_eq!(
            v_bob.split_count(),
            crate::models::voucher::MAX_SPLITS_PER_PATH
        );
        let mut bob_wallet = crate::test_utils::setup_in_memory_wallet(bob);
        let b_lid = "bob-32-6splits".to_string();
        let b_inst = crate::VoucherInstance {
            voucher: v_bob,
            status: VoucherStatus::Active,
            local_instance_id: b_lid.clone(),
        };
        bob_wallet
            .voucher_store
            .vouchers
            .insert(b_lid.clone(), b_inst.clone());
        let eval_bob = bob_wallet
            .evaluate_voucher_spendability(&b_lid, &b_inst, bob, None, None, now)
            .expect("Non-creator voucher at len >= 32 with 6 splits must remain spendable");
        assert!(!eval_bob.is_eigen);
        assert!(eval_bob.in_firewall);
        assert_eq!(eval_bob.amount, rust_decimal::Decimal::from(50));
    }
}
