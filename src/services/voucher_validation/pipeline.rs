//! # src/services/voucher_validation/pipeline.rs
//!
//! Centralized standard caching and linear validation pipeline for incoming bundles.
//!
//! **`StandardRegistry`** — pure lookup structure / cache for verified standards per call/batch.
//! **`ValidationPipeline`** — executes the 4 audited checks in strict linearized order on an
//! already-decrypted `TransactionBundle`, reusing the result of `open_and_verify_bundle`
//! and avoiding repeated TOML deserialization and repeated signature verifications of the
//! same standard.
//!
//! ## Audited order
//! 1. Standard-Definition & Nominalwerte (`ValidationError::*` — identity, hash, nominal, duration, rules, signatures)
//! 2. Zeitgrenzen & Epoch-Zonen (`verify_not_far_in_future` / Epoch-Zone)
//! 3. Privacy-Modus & Empfänger-Identität (`validate_privacy_mode` + `verify_incoming_voucher_security` recipient/privacy-guard checks)
//! 4. SST-V5-Sigma-Beweis & Commitment-Struktur (`verify_sst_v5_proof`)

use std::collections::HashMap;

use crate::error::{StandardDefinitionError, ValidationError, VoucherCoreError};
use crate::models::profile::{TransactionBundle, UserIdentity};
use crate::models::voucher::ANONYMOUS_ID;
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::services::crypto::decrypt_recipient_payload;
use crate::services::utils::verify_not_far_in_future;

// ---------------------------------------------------------------------------
// StandardRegistry
// ---------------------------------------------------------------------------

/// Pure lookup/cache for verified standards per call or batch.
///
/// Constructed from a caller-supplied `HashMap<uuid, toml>` via
/// [`StandardRegistry::from_toml_map`] or from parsed definitions via
/// [`StandardRegistry::from_definitions`] — every entry is UUID-matched,
/// invariant-checked, and issuer-signature verified upon ingest.
#[derive(Debug, Clone, Default)]
pub struct StandardRegistry {
    verified: HashMap<String, VoucherStandardDefinition>,
}

impl StandardRegistry {
    /// Creates an empty registry.
    pub fn new() -> Self {
        Self {
            verified: HashMap::new(),
        }
    }

    /// Builds a registry from a `uuid -> TOML` map, parsing and verifying each
    /// standard **once**.
    ///
    /// Duplicate `uuid` keys are naturally deduplicated by the `HashMap`.
    pub fn from_toml_map(toml_map: &HashMap<String, String>) -> Result<Self, VoucherCoreError> {
        let mut verified = HashMap::with_capacity(toml_map.len());
        for (uuid, toml_str) in toml_map {
            let (def, _) = VoucherStandardDefinition::from_toml(toml_str)?;
            if def.immutable.identity.uuid != *uuid {
                return Err(ValidationError::StandardUuidMismatch {
                    expected: uuid.clone(),
                    found: def.immutable.identity.uuid.clone(),
                }
                .into());
            }
            verified.insert(uuid.clone(), def);
        }
        Ok(Self { verified })
    }

    /// Builds a registry from an in-memory map of standard definitions, enforcing
    /// UUID consistency, structural invariants, and valid issuer signatures on ingest.
    pub fn from_definitions(
        map: &HashMap<String, VoucherStandardDefinition>,
    ) -> Result<Self, VoucherCoreError> {
        let mut registry = Self {
            verified: HashMap::with_capacity(map.len()),
        };
        for (uuid, def) in map {
            registry.insert(uuid.clone(), def.clone())?;
        }
        Ok(registry)
    }

    /// Returns the verified definition for `uuid`, if present.
    pub fn get(&self, uuid: &str) -> Option<&VoucherStandardDefinition> {
        self.verified.get(uuid)
    }

    /// Validates UUID consistency, structural invariants, and issuer signature
    /// before inserting a standard definition into the registry.
    pub fn insert(
        &mut self,
        uuid: String,
        def: VoucherStandardDefinition,
    ) -> Result<(), VoucherCoreError> {
        if def.immutable.identity.uuid != uuid {
            return Err(ValidationError::StandardUuidMismatch {
                expected: uuid,
                found: def.immutable.identity.uuid,
            }
            .into());
        }
        def.validate_invariants()?;
        if !def.verify_signature()? {
            return Err(VoucherCoreError::Standard(
                StandardDefinitionError::InvalidSignature,
            ));
        }
        self.verified.insert(uuid, def);
        Ok(())
    }

    /// Number of cached standards.
    pub fn len(&self) -> usize {
        self.verified.len()
    }

    /// True if no standards are cached.
    pub fn is_empty(&self) -> bool {
        self.verified.is_empty()
    }

    /// Iterates over cached entries.
    pub fn iter(&self) -> impl Iterator<Item = (&String, &VoucherStandardDefinition)> {
        self.verified.iter()
    }
}

// ---------------------------------------------------------------------------
// ValidationPipeline
// ---------------------------------------------------------------------------

/// Linear validation pipeline for incoming bundles.
///
/// All four checks are executed in the exact audited order on the **already
/// decrypted** `TransactionBundle` (result of `open_and_verify_bundle` is
/// reused, no second decryption).
pub struct ValidationPipeline;

impl ValidationPipeline {
    /// Validates an incoming `TransactionBundle` against the cached registry
    /// and the recipient identity, in the exact 4-step audited order.
    ///
    /// * `bundle` — already decrypted and container/bundle-signature-verified
    ///               `TransactionBundle` (reuse `open_and_verify_bundle` result).
    /// * `identity` — recipient identity (own `user_id` + `signing_key` for
    ///                privacy-guard decryption).
    /// * `registry` — verified standards cache (avoids repeated TOML parsing
    ///                and repeated issuer-signature verification per `uuid`).
    /// * `epoch_start_time` / `epoch` / `force_accept` — epoch-zone parameters;
    ///                when `epoch_start_time` is `None` or `epoch == 0` the
    ///                epoch-zone sub-check is skipped. `force_accept`
    ///                corresponds to the `force_accept_tolerance_bundle` flag
    ///                (zones 1/2 become soft-overrideable, zone 3 stays hard).
    pub fn validate_incoming_bundle(
        bundle: &TransactionBundle,
        identity: &UserIdentity,
        registry: &StandardRegistry,
        epoch_start_time: Option<&str>,
        epoch: u32,
        force_accept: bool,
    ) -> Result<(), VoucherCoreError> {
        Self::step1_standard_and_nominal(bundle, registry)?;
        Self::step2_time_and_epoch(bundle, epoch_start_time, epoch, force_accept)?;
        let decrypted_payloads =
            Self::step3_privacy_and_recipient(bundle, identity, registry, force_accept)?;
        Self::step4_sst_witness_and_shard(bundle, &decrypted_payloads)?;
        Ok(())
    }

    /// Step 1: Standard-Definition & Nominalwerte.
    ///
    /// Checks per voucher:
    /// - standard existence & `StandardNotFound`
    /// - `StandardUuidMismatch` / `StandardHashMismatch` (signature is verified
    ///   upon ingest into `StandardRegistry` — no per-voucher re-verification)
    /// - nominal unit, voucher hash, anti-spoofing, date order, validity
    ///   duration, transaction types, custom CEL rules, and additional
    ///   signatures (all `ValidationError::*`).
    fn step1_standard_and_nominal(
        bundle: &TransactionBundle,
        registry: &StandardRegistry,
    ) -> Result<(), VoucherCoreError> {
        for voucher in &bundle.vouchers {
            let uuid = &voucher.voucher_standard.uuid;
            let std = registry.get(uuid).ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::StandardNotFound {
                    uuid: uuid.clone(),
                })
            })?;

            // Standard identity (signature and invariants already verified upon registry ingest)
            if voucher.voucher_standard.uuid != std.immutable.identity.uuid {
                return Err(ValidationError::StandardUuidMismatch {
                    expected: std.immutable.identity.uuid.clone(),
                    found: voucher.voucher_standard.uuid.clone(),
                }
                .into());
            }
            let expected_hash = std.compute_logic_hash()?;
            if voucher.voucher_standard.standard_definition_hash != expected_hash {
                return Err(VoucherCoreError::Standard(
                    StandardDefinitionError::StandardHashMismatch,
                ));
            }

            // Deduplicated common structural checks (Nominal, Hash, Anti-Spoofing,
            // Date Logic, Validity Duration, Transaction Types, Rules,
            // Signatures, Privacy Mode, Transactions) — shared kernel with
            // `validate_voucher_against_standard`.
            crate::services::voucher_validation::validate_voucher_structure(voucher, std)?;
        }
        Ok(())
    }

    /// Step 2: Zeitgrenzen & Epoch-Zonen.
    ///
    /// - `verify_not_far_in_future` for the bundle's max transaction time
    ///   (last `t_time` across vouchers) and for every additional signature.
    /// - Epoch-Zone on `bundle_max_dt < epoch_start_time` with 15 min / 24 h /
    ///   28 d thresholds (hard vs. soft).
    fn step2_time_and_epoch(
        bundle: &TransactionBundle,
        epoch_start_time: Option<&str>,
        epoch: u32,
        force_accept: bool,
    ) -> Result<(), VoucherCoreError> {
        // Per-voucher future check (no bundle_max shortcut — see AUDIT-00-WILDCARD-21)
        for voucher in &bundle.vouchers {
            if let Some(last_tx) = voucher.transactions.last() {
                verify_not_far_in_future(&last_tx.t_time, "Transaction", &last_tx.t_id)?;
            }
            for sig in &voucher.signatures {
                verify_not_far_in_future(&sig.signature_time, "Signature", &sig.signature_id)?;
            }
        }

        // Epoch-Zone (only when wallet has a non-genesis epoch)
        // SECURITY (AUDIT-00-WILDCARD-21/23): fail-closed on malformed
        // epoch_start_time — previously `if let Ok` silently disabled zone
        // enforcement, allowing pre-epoch replays.
        if let Some(epoch_start) = epoch_start_time {
            if epoch > 0 {
                let epoch_dt = chrono::DateTime::parse_from_rfc3339(epoch_start)
                    .map(|dt| dt.with_timezone(&chrono::Utc))
                    .map_err(|e| {
                        crate::Error::Wallet(crate::error::WalletError::InvalidTimestamp {
                            reason: format!("Malformed epoch_start_time '{}': {}", epoch_start, e),
                        })
                    })?;

                let mut max_pre_epoch_delta: Option<chrono::Duration> = None;
                for voucher in &bundle.vouchers {
                    if let Some(last_tx) = voucher.transactions.last() {
                        let tx_dt = chrono::DateTime::parse_from_rfc3339(&last_tx.t_time)
                            .map(|dt| dt.with_timezone(&chrono::Utc))
                            .map_err(|e| {
                                crate::Error::Wallet(crate::error::WalletError::InvalidTimestamp {
                                    reason: format!("Failed to parse transaction time: {}", e),
                                })
                            })?;
                        if tx_dt < epoch_dt {
                            let delta = epoch_dt - tx_dt;
                            max_pre_epoch_delta = Some(match max_pre_epoch_delta {
                                Some(prev) => prev.max(delta),
                                None => delta,
                            });
                        }
                    }
                }
                if let Some(delta) = max_pre_epoch_delta {
                    const ZONE_2_LIMIT_HOURS: i64 = 24;
                    const ZONE_3_LIMIT_DAYS: i64 = 28;

                    let epoch_is_in_future = epoch_dt
                        > crate::services::utils::now_utc()
                            + chrono::Duration::seconds(
                                crate::services::utils::MAX_FUTURE_GRACE_PERIOD_SECONDS,
                            );
                    if delta > chrono::Duration::days(ZONE_3_LIMIT_DAYS) && !epoch_is_in_future {
                        return Err(crate::Error::BundlePredatesCurrentEpoch);
                    } else if delta > chrono::Duration::hours(ZONE_2_LIMIT_HOURS) {
                        if !force_accept {
                            return Err(crate::Error::BundleInExtendedRecoveryToleranceZone);
                        }
                    } else if !force_accept {
                        return Err(crate::Error::BundleInRecoveryToleranceZone);
                    }
                }
            }
        }

        Ok(())
    }

    /// Step 3: Empfänger-Identität, Privacy-Guard & Role/Consolidation Gates.
    ///
    /// - Recipient match (including `ANONYMOUS_ID` with mandatory successful
    ///   privacy-guard decryption — decrypted once with zeroization).
    /// - R5 fail-closed: `trap_data` without `privacy_guard` is rejected.
    /// - Privacy-guard strict decryption, `sender_permanent_did` binding &
    ///   mandatory `receiver_ephemeral_pub_hash` stealth key seed verification.
    /// - `claim`, `redeem`, creator-consolidation/expired-issuance &
    ///   issuer-recirculation checks for both transparent and anonymous hops.
    fn step3_privacy_and_recipient(
        bundle: &TransactionBundle,
        identity: &UserIdentity,
        registry: &StandardRegistry,
        force_accept: bool,
    ) -> Result<Vec<Option<crate::models::voucher::RecipientPayload>>, VoucherCoreError> {
        let mut payloads = Vec::with_capacity(bundle.vouchers.len());
        for voucher in &bundle.vouchers {
            let std = registry
                .get(&voucher.voucher_standard.uuid)
                .ok_or_else(|| {
                    crate::Error::Wallet(crate::error::WalletError::StandardNotFound {
                        uuid: voucher.voucher_standard.uuid.clone(),
                    })
                })?;

            let last_tx = voucher.transactions.last().ok_or_else(|| {
                VoucherCoreError::Validation(ValidationError::ReceivedVoucherHasNoTransactions)
            })?;

            let own_user_id = &identity.user_id;

            if last_tx.recipient_id != *own_user_id && last_tx.recipient_id != ANONYMOUS_ID {
                return Err(VoucherCoreError::BundleRecipientMismatch {
                    expected: own_user_id.clone(),
                    found: last_tx.recipient_id.clone(),
                });
            }

            let decoded_payload = if let Some(guard_base64) = &last_tx.privacy_guard {
                let decrypted_payload_bytes =
                    match decrypt_recipient_payload(guard_base64, &identity.signing_key) {
                        Ok(bytes) => bytes,
                        Err(e) => {
                            if last_tx.recipient_id == ANONYMOUS_ID {
                                return Err(VoucherCoreError::BundleRecipientMismatch {
                                    expected: own_user_id.clone(),
                                    found: "anonymous_but_payload_decryption_failed".to_string(),
                                });
                            }
                            return Err(VoucherCoreError::Validation(
                                ValidationError::PrivacyGuardDecryptionFailed(format!(
                                    "Decryption failed: {}",
                                    e
                                )),
                            ));
                        }
                    };

                let payload = serde_json::from_slice::<crate::models::voucher::RecipientPayload>(
                    &decrypted_payload_bytes,
                )
                .map_err(|e| {
                    VoucherCoreError::Validation(ValidationError::PrivacyGuardDecryptionFailed(
                        format!("JSON parsing failed: {}", e),
                    ))
                })?;

                // Must precede receiver_ephemeral_pub_hash check (`privacy_traceability` test)
                if payload.sender_permanent_did != bundle.sender_id {
                    return Err(ValidationError::MismatchedPrivacySenderId {
                        declared: payload.sender_permanent_did.clone(),
                        actual: bundle.sender_id.clone(),
                    }
                    .into());
                }

                #[cfg(feature = "test-utils")]
                let bypass_missing_anchor = crate::is_signature_bypass_active();
                #[cfg(not(feature = "test-utils"))]
                let bypass_missing_anchor = false;

                if let Some(expected_recv_hash) = last_tx.receiver_ephemeral_pub_hash.as_deref() {
                    let expected_commit_hash = last_tx
                        .receiver_commitment_hash
                        .as_deref()
                        .ok_or_else(|| ValidationError::MissingReceiverCommitmentHash {
                            t_id: last_tx.t_id.clone(),
                        })?;
                    let seed_arr =
                        zeroize::Zeroizing::new(crate::services::crypto::decode_bs58_fixed::<32>(
                            &payload.next_key_seed,
                            "next_key_seed",
                        )?);
                    let mut matched = false;
                    if let Ok((p_eph, c_eph)) = crate::services::crypto::derive_stealth_output_pair(
                        &identity.public_key,
                        &seed_arr,
                    ) {
                        let candidate_hash =
                            crate::services::crypto::get_hash(p_eph.compress().as_bytes());
                        let candidate_commit_hash =
                            crate::services::crypto::get_hash(c_eph.compress().as_bytes());
                        if candidate_hash == expected_recv_hash
                            && candidate_commit_hash == expected_commit_hash
                        {
                            matched = true;
                        }
                    }
                    if !matched {
                        return Err(VoucherCoreError::Validation(
                            ValidationError::SecurityViolation(
                                "Decrypted recipient key seed does not match receiver_ephemeral_pub_hash / receiver_commitment_hash"
                                    .to_string(),
                            ),
                        ));
                    }
                } else if !bypass_missing_anchor {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::SecurityViolation(
                            "Missing receiver_ephemeral_pub_hash for encrypted privacy_guard handover"
                                .to_string(),
                        ),
                    ));
                }

                Some(payload)
            } else {
                if last_tx.recipient_id == ANONYMOUS_ID {
                    return Err(VoucherCoreError::BundleRecipientMismatch {
                        expected: own_user_id.clone(),
                        found: "anonymous_but_payload_decryption_failed".to_string(),
                    });
                }
                // R5: trap without guard is fail-closed
                if last_tx.trap_data.is_some() {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::TrapWithoutPrivacyGuard,
                    ));
                }
                if let Some(ref tx_sender) = last_tx.sender_id
                    && tx_sender != &bundle.sender_id
                {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::InvalidTransaction(
                            "Public transaction sender_id does not match bundle.sender_id".into(),
                        ),
                    ));
                }
                None
            };

            // #6: Reject foreign split transactions whose change anchor collides with this
            // recipient's own deterministic change key (self-splits keep sender_id == own_user_id).
            if last_tx.t_type == "split"
                && bundle.sender_id != *own_user_id
                && let Ok(own_chg_key) = crate::services::crypto::derive_deterministic_change_key(
                    &identity.signing_key,
                    &last_tx.prev_hash,
                    last_tx.sender_ephemeral_pub.as_deref().unwrap_or(""),
                )
            {
                let own_chg_pub_hash =
                    crate::services::crypto::get_hash(own_chg_key.verifying_key().to_bytes());
                let own_chg_commit_hash = own_chg_key
                    .commitment_bytes()
                    .ok()
                    .map(crate::services::crypto::get_hash);
                let collides = last_tx.change_ephemeral_pub_hash.as_deref()
                    == Some(own_chg_pub_hash.as_str())
                    || (own_chg_commit_hash.is_some()
                        && last_tx.change_commitment_hash == own_chg_commit_hash);
                if collides {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::SecurityViolation(
                            "Foreign split change anchor collides with recipient deterministic change key"
                                .to_string(),
                        ),
                    ));
                }
            }

            if last_tx.t_type == "claim" {
                if voucher.is_to_creator(&bundle.sender_id)
                    || voucher
                        .transactions
                        .first()
                        .is_some_and(|init| last_tx.prev_hash == init.t_id)
                {
                    return Err(ValidationError::CreatorClaimForbidden.into());
                }
                if bundle.sender_id == *own_user_id {
                    return Err(ValidationError::InvalidClaimRecipient {
                        recipient: own_user_id.clone(),
                    }
                    .into());
                }
                if !voucher.is_guarantor_user_id(own_user_id) {
                    return Err(ValidationError::InvalidClaimRecipient {
                        recipient: own_user_id.clone(),
                    }
                    .into());
                }
            }

            if last_tx.t_type == "redeem" && !voucher.is_to_creator(own_user_id) {
                return Err(ValidationError::InvalidRedeemRecipient {
                    recipient: own_user_id.clone(),
                    creator: voucher.creator_profile.id.clone().unwrap_or_default(),
                }
                .into());
            }

            // #16 & Wave-8 #4: Receive-side async transit tolerance (72h).
            const RECEIVE_FIREWALL_TRANSIT_TOLERANCE_SECONDS: i64 = 72 * 3600;

            let is_valid_courtesy_redeem = last_tx.t_type == "redeem"
                && voucher.is_to_creator(own_user_id)
                && !voucher.is_past_courtesy_redeem_grace(None);
            let is_timely_guarantor_claim = voucher
                .is_incoming_guarantor_claim_for(own_user_id, &bundle.sender_id)
                && crate::services::l2_gateway::is_post_expiry_settlement_eligible_for_recipient(
                    voucher,
                    own_user_id,
                )
                && !voucher.is_past_courtesy_redeem_grace(None);

            if voucher.is_expired(None) && !is_valid_courtesy_redeem {
                if is_timely_guarantor_claim {
                    let within_auto_grace =
                        chrono::DateTime::parse_from_rfc3339(&voucher.valid_until)
                            .ok()
                            .and_then(|vu| {
                                vu.with_timezone(&chrono::Utc).checked_add_signed(
                                    chrono::Duration::seconds(
                                        RECEIVE_FIREWALL_TRANSIT_TOLERANCE_SECONDS,
                                    ),
                                )
                            })
                            .is_some_and(|grace_end| crate::services::utils::now_utc() < grace_end);
                    if !within_auto_grace && !force_accept {
                        return Err(ValidationError::DelayedGuarantorClaimPastExpiry {
                            valid_until: voucher.valid_until.clone(),
                            tx_time: last_tx.t_time.clone(),
                        }
                        .into());
                    }
                } else {
                    return Err(ValidationError::VoucherExpired {
                        valid_until: voucher.valid_until.clone(),
                        tx_time: last_tx.t_time.clone(),
                    }
                    .into());
                }
            }

            let effective_firewall_time = if force_accept {
                last_tx.t_time.clone()
            } else {
                let last_tx_dt = crate::services::voucher_validation::parse_rfc3339_instant(
                    &last_tx.t_time,
                    "Transaction",
                    &last_tx.t_id,
                )?
                .with_timezone(&chrono::Utc);
                let receiver_floor_dt = crate::services::utils::now_utc()
                    - chrono::Duration::seconds(RECEIVE_FIREWALL_TRANSIT_TOLERANCE_SECONDS);
                if receiver_floor_dt > last_tx_dt {
                    receiver_floor_dt.to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
                } else {
                    last_tx.t_time.clone()
                }
            };

            let last_tx_idx = voucher.transactions.len() - 1;
            if matches!(last_tx.t_type.as_str(), "transfer" | "split")
                && voucher.is_to_creator(own_user_id)
            {
                if last_tx_idx + 1 >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD {
                    return Err(ValidationError::RedeemRequiredInConsolidationZone {
                        depth: last_tx_idx,
                        threshold: crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD,
                    }
                    .into());
                }
                if let Some(min_required) =
                    crate::services::voucher_validation::chain::check_min_issuance_validity(
                        &effective_firewall_time,
                        &last_tx.t_id,
                        &voucher.valid_until,
                        &voucher.creation_date,
                        &std.immutable.issuance.issuance_minimum_validity_duration,
                    )?
                {
                    return Err(ValidationError::RedeemRequiredForExpiredIssuance {
                        valid_until: voucher.valid_until.clone(),
                        min_required,
                    }
                    .into());
                }
            }

            if last_tx_idx >= crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD
                && voucher.is_to_creator(&bundle.sender_id)
            {
                return Err(ValidationError::IssuerRecirculationForbidden {
                    depth: last_tx_idx,
                    threshold: crate::models::voucher::CONSOLIDATION_ZONE_THRESHOLD,
                }
                .into());
            }

            if matches!(last_tx.t_type.as_str(), "transfer" | "split")
                && voucher.is_to_creator(&bundle.sender_id)
                && let Some(min_required) =
                    crate::services::voucher_validation::chain::check_min_issuance_validity(
                        &effective_firewall_time,
                        &last_tx.t_id,
                        &voucher.valid_until,
                        &voucher.creation_date,
                        &std.immutable.issuance.issuance_minimum_validity_duration,
                    )?
            {
                return Err(ValidationError::IssuanceMinimumValidityViolated {
                    valid_until: voucher.valid_until.clone(),
                    min_required,
                }
                .into());
            }

            payloads.push(decoded_payload);
        }
        Ok(payloads)
    }

    /// Step 4: SST V5 Verification & Input Seed Opening Check.
    ///
    /// Historical and tip Sigma proofs (`verify_sst_v5_proof`) already run on every hop `1..=k`
    /// in Step 1 (`chain::verify_transactions`). For encrypted handovers with `privacy_guard`,
    /// Step 4 additionally binds `payload.input_key_seed` + `bundle.sender_id` to `(E_last, C_last)`
    /// for WoT authorization consistency.
    fn step4_sst_witness_and_shard(
        bundle: &TransactionBundle,
        decrypted_payloads: &[Option<crate::models::voucher::RecipientPayload>],
    ) -> Result<(), VoucherCoreError> {
        for (voucher, maybe_payload) in bundle.vouchers.iter().zip(decrypted_payloads.iter()) {
            if let Some(last_tx) = voucher.transactions.last() {
                if let Some(trap) = &last_tx.trap_data {
                    let eph_pub_bytes = match crate::services::crypto::decode_bs58_fixed::<32>(
                        last_tx
                            .sender_ephemeral_pub
                            .as_deref()
                            .ok_or(ValidationError::MissingSenderEphemeralPubForSst)?,
                        "sender_ephemeral_pub",
                    ) {
                        Ok(arr) => arr,
                        Err(e) => {
                            let msg = e.to_string();
                            if msg.contains("must be 32 bytes") || msg.contains("exceeds maximum") {
                                return Err(ValidationError::SenderEphemeralPubWrongLength.into());
                            } else {
                                return Err(
                                    ValidationError::InvalidSenderEphemeralPubEncoding.into()
                                );
                            }
                        }
                    };

                    crate::services::trap_manager::verify_sst_v5_proof(
                        trap,
                        &eph_pub_bytes,
                        &trap.ds_tag,
                        &last_tx.t_id,
                        &crate::services::l2_gateway::privacy_guard_commitment(
                            last_tx.privacy_guard.as_deref(),
                        ),
                    )?;

                    if let Some(payload) = maybe_payload {
                        let input_seed_b58 = payload
                            .input_key_seed
                            .as_deref()
                            .ok_or(ValidationError::IncompleteSstWitness)?;
                        let input_seed = zeroize::Zeroizing::new(
                            crate::services::crypto::decode_bs58_fixed::<32>(
                                input_seed_b58,
                                "input_key_seed",
                            )
                            .map_err(|_| ValidationError::IncompleteSstWitness)?,
                        );
                        let sender_pk = crate::services::crypto::get_pubkey_from_user_id(
                            &payload.sender_permanent_did,
                        )
                        .map_err(|e| {
                            ValidationError::SstWitnessVerificationFailed {
                                reason: e.to_string(),
                            }
                        })?;
                        let (expected_e, expected_c) =
                            crate::services::crypto::derive_stealth_output_pair(
                                &sender_pk,
                                &input_seed,
                            )
                            .map_err(|e| {
                                ValidationError::SstWitnessVerificationFailed {
                                    reason: e.to_string(),
                                }
                            })?;
                        let actual_c = crate::services::trap_manager::parse_point_bs58(
                            &trap.commitment_c,
                            "commitment_c",
                        )
                        .map_err(|e| ValidationError::SstWitnessVerificationFailed {
                            reason: e.to_string(),
                        })?
                        .compress()
                        .to_bytes();
                        if expected_e.compress().to_bytes() != eph_pub_bytes
                            || expected_c.compress().to_bytes() != actual_c
                        {
                            return Err(ValidationError::SstWitnessVerificationFailed {
                                reason: "input_key_seed does not open (E, C) under claimed sender_permanent_did".to_string(),
                            }.into());
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
