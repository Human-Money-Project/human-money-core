//! Backend-owned recipient challenges and atomic L1/purchase completion via Sync Locks.
use super::{AppService, TransactionOutcome};
use crate::{
    Error,
    models::layer2_api::{
        AnchorManifest, CheckoutReleaseVerdict, DurablePurchaseBinding, L2ProcessingOutcome,
        LockEntry, LockPubKey, LockReceipt, ServerEntry, SyncLockBatchRequest,
    },
    services::{bundle_processor, l2_gateway, voucher_validation::StandardRegistry},
};
use humoco_proto::derive_slot;
use rand_core::{OsRng, RngCore};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

const MAX_ACTIVE_CHECKOUT_PURCHASES: usize = 256;
const CHECKOUT_CHALLENGE_TTL_MS: u64 = 30_000;

/// Single wave of `SyncLockBatchRequest` payload for the pinned Sync Lock server (bounded to `<= 64` entries).
pub type CheckoutRequestWave = (ServerEntry, SyncLockBatchRequest);

struct PreparedCheckoutEntries {
    context: CheckoutChallengeContext,
    genesis_tickets: Vec<humoco_proto::GenesisTicket>,
    entries: Vec<humoco_proto::LockEntry>,
    merged_receipts: Vec<humoco_proto::LockReceipt>,
}

/// Authoritative recipient-owned Sync Lock challenge context (`CORE-020`).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct CheckoutChallengeContext {
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub anchor_id: [u8; 32],
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub target_slot: [u8; 32],
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub target_child_lock: [u8; 32],
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub target_entry_hash: [u8; 32],
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub recipient_nonce: [u8; 32],
    pub init_deletable_at_ms: u64,
    pub manifest: AnchorManifest,
    /// L2/checkout validity deadline in UTC ms (`valid_until`, or bucket retention cutoff for creator courtesy `redeem`).
    pub l2_deadline_ms: u64,
}

/// Private purchase binding. Never accepted from a proof or IPC outcome string.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CheckoutPurchase {
    pub bundle_hash: [u8; 32],
    pub contexts: Vec<Option<CheckoutChallengeContext>>,
    pub expires_at_ms: u64,
    pub completed: bool,
    pub imported_local_instance_ids: Vec<String>,
}

impl CheckoutPurchase {
    pub fn min_l2_deadline_ms(&self) -> u64 {
        self.contexts
            .iter()
            .flatten()
            .map(|c| c.l2_deadline_ms)
            .min()
            .unwrap_or(0)
    }

    pub fn max_l2_deadline_ms(&self) -> u64 {
        self.contexts
            .iter()
            .flatten()
            .map(|c| c.l2_deadline_ms)
            .max()
            .unwrap_or(0)
    }
}

/// Stable purchase identity lets a PoS distinguish idempotent completion from a
/// new release event. Only an installed wallet commit can produce this result.
#[derive(Debug)]
pub struct CheckoutCompletion {
    pub purchase_id: String,
    pub newly_committed: bool,
    pub verdict: CheckoutReleaseVerdict,
}

/// Per-voucher L2 trust policy for multi-voucher checkout (`CORE_STABILITY_SPEC` §2.2 / #16).
/// Ensures each voucher is evaluated strictly under its own independently pinned creator keys
/// and trusted guarantors without cross-voucher trust leakage (LÜCKE-03).
#[derive(Clone, Debug)]
pub struct VoucherCheckoutTrustPolicy<'a> {
    pub base_trusted_servers: &'a [LockPubKey],
    pub independently_pinned_creator_keys: &'a [LockPubKey],
    pub trusted_guarantor_ids: &'a [String],
}

fn invalid(reason: &str) -> Error {
    Error::Validation(crate::error::ValidationError::SecurityViolation(
        reason.into(),
    ))
}

fn generate_recipient_nonce(previous: Option<[u8; 32]>) -> Result<[u8; 32], Error> {
    loop {
        let mut nonce = [0; 32];
        OsRng
            .try_fill_bytes(&mut nonce)
            .map_err(|_| invalid("challenge entropy unavailable"))?;
        if nonce != [0; 32] && previous != Some(nonce) {
            return Ok(nonce);
        }
    }
}

fn completed_checkout_completion(
    purchase_id: &str,
    has_offline_vouchers: bool,
) -> CheckoutCompletion {
    let outcome = if has_offline_vouchers {
        L2ProcessingOutcome::Yellow {
            reason: "Mixed Tier-2 bundle contains unanchored offline (N=0) voucher(s); L2-anchored vouchers verified.".into(),
        }
    } else {
        L2ProcessingOutcome::Confirmed {
            receipts: Vec::new(),
        }
    };
    CheckoutCompletion {
        purchase_id: purchase_id.into(),
        newly_committed: false,
        verdict: CheckoutReleaseVerdict::new(outcome, false)
            .with_durable_purchase_binding(DurablePurchaseBinding::backend_verified()),
    }
}

/// Prepared request waves for a single L2-anchored voucher in a multi-voucher bundle.
pub type PreparedVoucherRequestChunks = (CheckoutChallengeContext, Vec<CheckoutRequestWave>);

impl AppService {
    /// Checks if a purchase ID has already been completed with the specified bundle.
    pub fn is_checkout_purchase_completed(
        &self,
        purchase_id: &str,
        bundle_data: &[u8],
    ) -> Result<bool, Error> {
        let bundle_hash = *blake3::hash(bundle_data).as_bytes();
        self.with_wallet(|wallet| {
            if let Some(purchase) = wallet.profile.l2_checkout_purchases.get(purchase_id) {
                if purchase.bundle_hash != bundle_hash {
                    return Err(invalid("purchase ID already binds another bundle"));
                }
                Ok(purchase.completed)
            } else {
                Ok(false)
            }
        })?
    }

    /// Evaluates replay of an already completed purchase without network dependency.
    pub fn replay_checkout_purchase(
        &self,
        purchase_id: &str,
        bundle_data: &[u8],
    ) -> Result<Option<CheckoutCompletion>, Error> {
        let bundle_hash = *blake3::hash(bundle_data).as_bytes();
        self.with_unlocked_ref(|wallet, identity, storage| {
            if let Some(record) =
                storage.load_seal(&crate::storage::AuthMethod::RecoveryIdentity(identity))?
                && let Some(reason) = &record.lock_reason
            {
                return Err(reason.to_error());
            }
            if let Some(purchase) = wallet.profile.l2_checkout_purchases.get(purchase_id) {
                if purchase.bundle_hash != bundle_hash {
                    return Err(invalid("purchase ID already binds another bundle"));
                }
                if purchase.completed {
                    if purchase.imported_local_instance_ids.iter().any(|local_id| {
                        wallet
                            .voucher_store
                            .vouchers
                            .get(local_id)
                            .is_some_and(|instance| {
                                matches!(
                                    instance.status,
                                    crate::wallet::instance::VoucherStatus::Quarantined { .. }
                                )
                            })
                    }) {
                        return Err(invalid("imported purchase voucher was quarantined"));
                    }
                    let has_offline = purchase.contexts.iter().any(Option::is_none);
                    return Ok(Some(completed_checkout_completion(
                        purchase_id,
                        has_offline,
                    )));
                }
            }
            Ok(None)
        })
    }

    /// Creates and durably installs one unpredictable recipient challenge bound to
    /// the single-voucher encrypted L1 bundle, its `AnchorManifest`, and purchase ID.
    pub fn begin_checkout_purchase(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<CheckoutChallengeContext, Error> {
        let mut contexts =
            self.begin_multi_checkout_purchase(purchase_id, bundle_data, now_ms, password)?;
        if contexts.len() != 1 {
            return Err(invalid(
                "automatic checkout requires one voucher addressed to this recipient",
            ));
        }
        contexts
            .remove(0)
            .ok_or_else(|| invalid("offline voucher (N=0) cannot use automatic online checkout"))
    }

    /// Creates and durably installs unpredictable recipient challenges bound to all
    /// vouchers (`1..=N`) in an encrypted L1 bundle (`None` for offline `N=0` vouchers in a
    /// Tier-2 mixed bundle), their manifests, and purchase ID.
    pub fn begin_multi_checkout_purchase(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<Vec<Option<CheckoutChallengeContext>>, Error> {
        self.require_access_mode(crate::storage::AccessMode::ReceiveOnly, password)?;
        if purchase_id.is_empty()
            || purchase_id.len() > 128
            || bundle_data.len() > crate::services::bundle_processor::MAX_CONTAINER_BYTES
        {
            return Err(invalid("invalid purchase bounds"));
        }
        let bundle_hash = *blake3::hash(bundle_data).as_bytes();
        self.with_transactional_mut(password, |wallet, identity, _, _| {
            let mut pruned = false;
            let mut mutated = false;
            let result = (|| {
                if let Some(purchase) = wallet
                    .profile
                    .l2_checkout_purchases
                    .get(purchase_id)
                    .cloned()
                {
                    if purchase.bundle_hash != bundle_hash {
                        return Err(invalid("purchase ID already binds another bundle"));
                    }
                    if purchase.completed {
                        return Ok(purchase.contexts);
                    }
                    let mut contexts = purchase.contexts;
                    let mut upgraded_any = false;
                    for ctx in contexts.iter_mut().flatten() {
                        let anchor_hex = hex::encode(ctx.anchor_id);
                        let cached_manifest = wallet
                            .profile
                            .l2_anchor_manifests
                            .get(&anchor_hex)
                            .cloned();
                        if let Some(cached) = cached_manifest {
                            let merged = AnchorManifest::merge_verified_locators(
                                &ctx.anchor_id,
                                Some(&ctx.manifest),
                                Some(&cached),
                            )
                            .map_err(|e| invalid(&format!("conflicting AnchorManifest: {e}")))?;
                            if let Some(newer) = merged.filter(|m| m != &ctx.manifest) {
                                ctx.manifest = newer;
                                upgraded_any = true;
                            }
                        }
                    }

                    let min_deadline = contexts
                        .iter()
                        .flatten()
                        .map(|c| c.l2_deadline_ms)
                        .min()
                        .unwrap_or(0);
                    if now_ms < purchase.expires_at_ms && now_ms < min_deadline {
                        if upgraded_any {
                            let stored = wallet
                                .profile
                                .l2_checkout_purchases
                                .get_mut(purchase_id)
                                .ok_or_else(|| invalid("purchase disappeared"))?;
                            stored.contexts = contexts.clone();
                            mutated = true;
                        }
                        return Ok(contexts);
                    }
                    if now_ms >= min_deadline {
                        return Err(invalid("purchase root expired"));
                    }
                    for ctx in contexts.iter_mut().flatten() {
                        ctx.recipient_nonce = generate_recipient_nonce(Some(ctx.recipient_nonce))?;
                    }
                    let expires_at_ms = now_ms
                        .saturating_add(CHECKOUT_CHALLENGE_TTL_MS)
                        .min(min_deadline);
                    let stored = wallet
                        .profile
                        .l2_checkout_purchases
                        .get_mut(purchase_id)
                        .ok_or_else(|| invalid("purchase disappeared"))?;
                    stored.contexts = contexts.clone();
                    stored.expires_at_ms = expires_at_ms;
                    mutated = true;
                    return Ok(contexts);
                }
                // Keep capacity evaluation against caller `now_ms` (unclamped) so 30s TTL
                // challenges never deadlock, while deferring durable storage pruning until after
                // validation succeeds under `conservative_cleanup_now_ms()` (#9).
                if wallet.profile.active_checkout_purchase_count(now_ms)
                    >= MAX_ACTIVE_CHECKOUT_PURCHASES
                {
                    return Err(invalid("purchase capacity exhausted"));
                }
                let bundle = bundle_processor::open_and_verify_bundle(identity, bundle_data)?;
                if bundle.recipient_id != identity.user_id || bundle.vouchers.is_empty() {
                    return Err(invalid(
                        "automatic checkout requires one or more vouchers addressed to this recipient",
                    ));
                }
                if let crate::models::conflict::TrustStatus::KnownOffender(proof_id) =
                    wallet.check_reputation(&bundle.sender_id)
                {
                    return Err(Error::KnownOffenderTransactionBlocked {
                        id: bundle.sender_id.clone(),
                        proof_id,
                    });
                }

                let has_online_voucher = bundle.vouchers.iter().any(|v| v.layer2_anchor.is_some());
                if !has_online_voucher {
                    return Err(invalid(
                        "offline voucher (N=0) cannot use automatic online checkout",
                    ));
                }
                let mut causal_indices = Vec::with_capacity(bundle.vouchers.len());
                let mut manifests_by_anchor: HashMap<[u8; 32], AnchorManifest> = HashMap::new();
                let mut missing_manifest = false;
                for voucher in &bundle.vouchers {
                    // DESIGN INTENT (not a vulnerability): Like ingress, checkout hard-blocks KnownOffender
                    // sender/creator while leaving secondary guarantor reputation as a social WoT warning.
                    if !voucher
                        .is_incoming_guarantor_claim_for(&wallet.profile.user_id, &bundle.sender_id)
                        && let Some(creator_id) = &voucher.creator_profile.id
                        && let crate::models::conflict::TrustStatus::KnownOffender(proof_id) =
                            wallet.check_reputation(creator_id)
                    {
                        return Err(Error::KnownOffenderTransactionBlocked {
                            id: creator_id.clone(),
                            proof_id,
                        });
                    }
                    let Some(anchor_id) = voucher.layer2_anchor else {
                        causal_indices.push(crate::services::l2_causality::VoucherCausalIndex::new(
                            voucher,
                        )?);
                        continue;
                    };
                    let anchor_hex = hex::encode(anchor_id);
                    if bundle.anchor_manifests.contains_key(&anchor_hex)
                        && bundle.anchor_manifest_for(&anchor_id).is_none()
                    {
                        return Err(invalid("bundle contains invalid AnchorManifest sidecar"));
                    }
                    let sidecar_manifest = bundle.anchor_manifest_for(&anchor_id).cloned();
                    let mut best_known = wallet.resolve_and_verify_voucher_manifest(
                        voucher,
                        sidecar_manifest.as_ref(),
                        false,
                    )?;
                    // #9: Also include active incomplete checkout purchases for this anchor so
                    // parallel checkouts on a brand-new anchor never split-brain revisions.
                    for purchase in wallet.profile.l2_checkout_purchases.values() {
                        if purchase.completed {
                            continue;
                        }
                        for ctx in purchase.contexts.iter().flatten() {
                            if ctx.anchor_id == anchor_id
                                && ctx.manifest.verify_anchor_id(&anchor_id).is_ok()
                            {
                                best_known = AnchorManifest::merge_verified_locators(
                                    &anchor_id,
                                    best_known.as_ref(),
                                    Some(&ctx.manifest),
                                )
                                .map_err(|e| invalid(&format!("conflicting AnchorManifest: {e}")))?;
                            }
                        }
                    }
                    if let Some(merged) = best_known {
                        if let Some(prev) = manifests_by_anchor.get(&anchor_id) {
                            let combined = AnchorManifest::merge_verified_locators(
                                &anchor_id,
                                Some(prev),
                                Some(&merged),
                            )
                            .map_err(|e| invalid(&format!("conflicting AnchorManifest: {e}")))?
                            .unwrap_or(merged);
                            manifests_by_anchor.insert(anchor_id, combined);
                        } else {
                            manifests_by_anchor.insert(anchor_id, merged);
                        }
                    } else {
                        missing_manifest = true;
                    }
                    causal_indices.push(crate::services::l2_causality::VoucherCausalIndex::new(
                        voucher,
                    )?);
                }

                // Validate every CausalOutputProof in the bundle against at least one voucher before
                // asking callers for any missing AnchorManifest (`F13`).
                for (t_id, proof) in &bundle.causal_outputs {
                    let mut validated = false;
                    for causal_index in &causal_indices {
                        if causal_index.validate_output_proof_by_id(t_id, proof)? {
                            validated = true;
                            break;
                        }
                    }
                    if !validated {
                        return Err(invalid("bundle contains unknown CausalOutputProof"));
                    }
                }

                if missing_manifest {
                    return Err(Error::Validation(
                        crate::error::ValidationError::MissingAnchorManifest,
                    ));
                }

                // Validate every LockReceipt in the bundle against at least one voucher's anchor manifest.
                for r in &bundle.lock_receipts {
                    if !manifests_by_anchor.iter().any(|(aid, manifest)| {
                        r.kind == humoco_proto::LockReceiptKind::FirstWrite
                            && r.lock_pub == manifest.server.lock_pub
                            && r.bucket == humoco_proto::derive_bucket(aid, &r.lock_pub)
                            && r.retain_until_quarter == manifest.retain_until_quarter
                            && r.write_seq > 0
                            && r.recipient_nonce != [0u8; 32]
                            && r.verify_signature()
                    }) {
                        return Err(invalid("LockReceipt invalid for declared Sync Lock server"));
                    }
                }

                let mut contexts = Vec::with_capacity(bundle.vouchers.len());
                let mut tracked_propagations: HashMap<[u8; 32], AnchorManifest> = HashMap::new();
                for (voucher, causal_index) in bundle.vouchers.iter().zip(causal_indices.iter()) {
                    let Some(anchor_id) = voucher.layer2_anchor else {
                        contexts.push(None);
                        continue;
                    };
                    let manifest = manifests_by_anchor[&anchor_id].clone();
                    l2_gateway::verify_voucher_l2_retention_coverage(voucher, &manifest)?;
                    let init = voucher
                        .transactions
                        .first()
                        .ok_or_else(|| invalid("purchase root missing"))?;
                    let init_deletable_at_ms = crate::services::utils::parse_timestamp_ms(
                        init.deletable_at
                            .as_deref()
                            .ok_or_else(|| invalid("init transaction missing deletable_at"))?,
                    )?;
                    let last = voucher
                        .transactions
                        .last()
                        .ok_or_else(|| invalid("purchase transaction missing"))?;

                    let sidecars = l2_gateway::merge_verified_voucher_l2_sidecars(
                        voucher,
                        &anchor_id,
                        &manifest,
                        &bundle,
                        Some(&wallet.profile),
                    );
                    // B2: Every hop `0..=k` must carry a verified `CausalOutputProof`.
                    for tx in &voucher.transactions {
                        let proof = sidecars
                            .causal_outputs
                            .get(&tx.t_id)
                            .ok_or_else(|| invalid("bundle missing CausalOutputProof for hop"))?;
                        if bundle.causal_outputs.get(&tx.t_id) == Some(proof) {
                            continue;
                        }
                        causal_index.validate_output_proof(tx, proof)?;
                    }

                    let expected_hops = l2_gateway::compute_voucher_expected_hop_locks(
                        voucher,
                        &sidecars.causal_outputs,
                        sidecars.init_mig_sig,
                    )?;
                    let target_hop = expected_hops
                        .last()
                        .ok_or_else(|| invalid("purchase transaction missing"))?;
                    let target_slot = target_hop.slot;
                    let target_child_lock = target_hop.child_lock;
                    let target_entry_hash = target_hop.expected_entry_hash;
                    let _ = last;
                    let l2_deadline_ms = l2_gateway::compute_l2_deadline_ms(
                        voucher,
                        &identity.user_id,
                        Some(&manifest),
                    )?;
                    if l2_deadline_ms <= now_ms {
                        return Err(invalid("purchase root expired"));
                    }

                    let nonce = generate_recipient_nonce(None)?;
                    let context = CheckoutChallengeContext {
                        anchor_id,
                        target_slot,
                        target_child_lock,
                        target_entry_hash,
                        recipient_nonce: nonce,
                        init_deletable_at_ms,
                        manifest,
                        l2_deadline_ms,
                    };
                    let anchor_hex = hex::encode(anchor_id);
                    let cached_manifest = wallet.profile.l2_anchor_manifests.get(&anchor_hex);
                    let anchor_already_tracked = cached_manifest.is_some()
                        || wallet
                            .profile
                            .l2_send_intents
                            .values()
                            .any(|i| i.anchor_id == anchor_id)
                        || wallet
                            .voucher_store
                            .vouchers
                            .values()
                            .any(|v| v.voucher.layer2_anchor == Some(anchor_id));
                    if anchor_already_tracked && Some(&context.manifest) != cached_manifest {
                        tracked_propagations.insert(anchor_id, context.manifest.clone());
                    }
                    // #9: Upgrade any incomplete checkout purchase contexts on this anchor
                    // even when the anchor is not yet cached in `l2_anchor_manifests`.
                    for purchase in wallet.profile.l2_checkout_purchases.values_mut() {
                        if purchase.completed {
                            continue;
                        }
                        for ctx in purchase.contexts.iter_mut().flatten() {
                            if ctx.anchor_id == anchor_id
                                && let Ok(Some(upgraded)) = AnchorManifest::merge_verified_locators(
                                    &anchor_id,
                                    Some(&ctx.manifest),
                                    Some(&context.manifest),
                                )
                            {
                                ctx.manifest = upgraded;
                            }
                        }
                    }
                    contexts.push(Some(context));
                }

                for (anchor_id, prop_manifest) in tracked_propagations {
                    wallet.propagate_l2_anchor_manifest(anchor_id, prop_manifest)?;
                }
                let min_deadline = contexts
                    .iter()
                    .flatten()
                    .map(|c| c.l2_deadline_ms)
                    .min()
                    .unwrap_or(0);
                wallet.profile.l2_checkout_purchases.insert(
                    purchase_id.into(),
                    CheckoutPurchase {
                        bundle_hash,
                        contexts: contexts.clone(),
                        expires_at_ms: now_ms
                            .saturating_add(CHECKOUT_CHALLENGE_TTL_MS)
                            .min(min_deadline),
                        completed: false,
                        imported_local_instance_ids: Vec::new(),
                    },
                );
                if let Some(bound_ms) = wallet.conservative_cleanup_now_ms() {
                    pruned = wallet
                        .profile
                        .prune_expired_checkout_purchases(now_ms.min(bound_ms));
                }
                mutated = true;
                Ok(contexts)
            })();
            match result {
                Ok(contexts) if mutated || pruned => TransactionOutcome::Commit(contexts),
                Ok(contexts) => TransactionOutcome::Abort(contexts),
                Err(error) => TransactionOutcome::Rollback(error),
            }
        })
    }

    fn prepare_multi_checkout_entries(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        pow_base_bits: u32,
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<Vec<Option<PreparedCheckoutEntries>>, Error> {
        self.require_access_mode(crate::storage::AccessMode::ReceiveOnly, password)?;
        let contexts =
            self.begin_multi_checkout_purchase(purchase_id, bundle_data, now_ms, password)?;
        let prepared_sidecars = self.with_unlocked_ref(|wallet, identity, _storage| {
            let bundle = bundle_processor::open_and_verify_bundle(identity, bundle_data)?;
            if bundle.vouchers.len() != contexts.len() {
                return Err(invalid("purchase context count mismatch"));
            }
            let mut sidecars = Vec::with_capacity(contexts.len());
            for (voucher, ctx_opt) in bundle.vouchers.iter().zip(contexts.iter()) {
                sidecars.push(ctx_opt.as_ref().map(|context| {
                    l2_gateway::merge_verified_voucher_l2_sidecars(
                        voucher,
                        &context.anchor_id,
                        &context.manifest,
                        &bundle,
                        Some(&wallet.profile),
                    )
                }));
            }
            Ok((bundle, sidecars))
        })?;
        let (bundle, sidecars_list) = prepared_sidecars;
        let mut out = Vec::with_capacity(contexts.len());
        for ((voucher, ctx_opt), sidecars_opt) in
            bundle.vouchers.iter().zip(contexts).zip(sidecars_list)
        {
            let (Some(context), Some(sidecars)) = (ctx_opt, sidecars_opt) else {
                out.push(None);
                continue;
            };
            let entries = l2_gateway::build_voucher_lock_batch(
                voucher,
                0,
                &sidecars.causal_outputs,
                sidecars.init_mig_sig,
                pow_base_bits,
            )?;
            out.push(Some(PreparedCheckoutEntries {
                context,
                genesis_tickets: sidecars.genesis_tickets,
                entries,
                merged_receipts: sidecars.lock_receipts,
            }));
        }
        Ok(out)
    }

    /// Prepares `SyncLockBatchRequest` payloads (starting at hop 0 or earliest unconfirmed hop)
    /// bound to `CheckoutChallengeContext`.
    pub fn prepare_checkout_requests(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        pow_base_bits: u32,
        now_ms: u64,
        known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
        password: Option<&str>,
    ) -> Result<
        (
            CheckoutChallengeContext,
            Vec<(ServerEntry, SyncLockBatchRequest)>,
        ),
        Error,
    > {
        let (context, waves) = self.prepare_checkout_request_chunks(
            purchase_id,
            bundle_data,
            pow_base_bits,
            now_ms,
            known_head_receipts,
            password,
        )?;
        if waves.len() > 1 {
            return Err(invalid(
                "lock batch exceeds MAX_SYNC_LOCK_ENTRIES_PER_REQUEST (64); chunk via prepare_checkout_request_chunks",
            ));
        }
        Ok((context, waves))
    }

    /// Prepares sequential `<= 64`-entry `SyncLockBatchRequest` waves for deep offline
    /// chains exceeding one single HTTP batch packet (`SPEC.md` §6.6).
    pub fn prepare_checkout_request_chunks(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        pow_base_bits: u32,
        now_ms: u64,
        known_head_receipts: &HashMap<LockPubKey, LockReceipt>,
        password: Option<&str>,
    ) -> Result<(CheckoutChallengeContext, Vec<CheckoutRequestWave>), Error> {
        let _single_ctx =
            self.begin_checkout_purchase(purchase_id, bundle_data, now_ms, password)?;
        let prepared_list = self.prepare_multi_checkout_entries(
            purchase_id,
            bundle_data,
            pow_base_bits,
            now_ms,
            password,
        )?;
        if prepared_list.len() != 1 {
            return Err(invalid(
                "automatic checkout requires one voucher addressed to this recipient",
            ));
        }
        let prepared = prepared_list
            .into_iter()
            .next()
            .expect("len checked == 1")
            .ok_or_else(|| invalid("offline voucher (N=0) cannot use automatic online checkout"))?;
        let known_head = known_head_receipts.get(&prepared.context.manifest.server.lock_pub);
        let waves = l2_gateway::build_chunked_batch_requests(
            &prepared.context.anchor_id,
            &prepared.context.manifest,
            &prepared.genesis_tickets,
            &prepared.entries,
            &prepared.context.recipient_nonce,
            known_head,
            &prepared.merged_receipts,
            &[],
            false,
            0,
        )?;
        Ok((prepared.context, waves))
    }

    /// Prepares sequential `<= 64`-entry `SyncLockBatchRequest` waves for every voucher (`1..=N`)
    /// in an encrypted bundle, preserving 1:1 per-voucher order (`None` for offline `N=0` vouchers).
    pub fn prepare_multi_checkout_request_chunks(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        pow_base_bits: u32,
        now_ms: u64,
        known_head_receipts_by_anchor: &HashMap<[u8; 32], HashMap<LockPubKey, LockReceipt>>,
        password: Option<&str>,
    ) -> Result<Vec<Option<PreparedVoucherRequestChunks>>, Error> {
        let prepared_list = self.prepare_multi_checkout_entries(
            purchase_id,
            bundle_data,
            pow_base_bits,
            now_ms,
            password,
        )?;
        let empty_heads = HashMap::new();
        let mut out = Vec::with_capacity(prepared_list.len());
        for prepared_opt in prepared_list {
            let Some(prepared) = prepared_opt else {
                out.push(None);
                continue;
            };
            let known_heads = known_head_receipts_by_anchor
                .get(&prepared.context.anchor_id)
                .unwrap_or(&empty_heads);
            let known_head = known_heads.get(&prepared.context.manifest.server.lock_pub);
            let waves = l2_gateway::build_chunked_batch_requests(
                &prepared.context.anchor_id,
                &prepared.context.manifest,
                &prepared.genesis_tickets,
                &prepared.entries,
                &prepared.context.recipient_nonce,
                known_head,
                &prepared.merged_receipts,
                &[],
                false,
                0,
            )?;
            out.push(Some((prepared.context, waves)));
        }
        Ok(out)
    }

    /// Evaluates committee receipts under the Green-Rule and retention policy (`evaluate_checkout_with_policy`),
    /// then imports the L1 voucher and marks the purchase complete in ONE atomic transaction (Z01/Z08).
    #[allow(clippy::too_many_arguments)]
    pub fn complete_checkout_purchase(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        receipts: &[LockReceipt],
        competing_entries: &[humoco_proto::LockEntry],
        base_trusted_servers: &[LockPubKey],
        independently_pinned_creator_keys: &[LockPubKey],
        trusted_guarantor_ids: &[String],
        standards: &HashMap<String, String>,
        now_ms: u64,
        password: Option<&str>,
    ) -> Result<CheckoutCompletion, Error> {
        self.complete_checkout_purchase_with_companions(
            purchase_id,
            bundle_data,
            receipts,
            competing_entries,
            base_trusted_servers,
            independently_pinned_creator_keys,
            trusted_guarantor_ids,
            standards,
            now_ms,
            false,
            &[],
            password,
            |_, _| Ok(Vec::new()),
        )
    }

    /// Evaluates committee receipts under the Green-Rule and retention policy (`evaluate_checkout_with_policy`),
    /// then atomically commits the L1 voucher import, purchase completion, quorum certificates, and
    /// host-supplied companion encrypted blobs (e.g., `transaction_history`) in ONE undo-journaled transaction.
    #[allow(clippy::too_many_arguments)]
    pub fn complete_checkout_purchase_with_companions<F>(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        receipts: &[LockReceipt],
        competing_entries: &[humoco_proto::LockEntry],
        base_trusted_servers: &[LockPubKey],
        independently_pinned_creator_keys: &[LockPubKey],
        trusted_guarantor_ids: &[String],
        standards: &HashMap<String, String>,
        now_ms: u64,
        force_accept_tolerance_bundle: bool,
        outgoing_slot_states: &[(String, crate::models::layer2_api::ObservedSlotState<'_>)],
        password: Option<&str>,
        build_companions: F,
    ) -> Result<CheckoutCompletion, Error>
    where
        F: FnOnce(
            &crate::wallet::ProcessBundleResult,
            &crate::wallet::Wallet,
        ) -> Result<Vec<(String, Vec<u8>)>, Error>,
    {
        let single_policy = [VoucherCheckoutTrustPolicy {
            base_trusted_servers,
            independently_pinned_creator_keys,
            trusted_guarantor_ids,
        }];
        self.complete_multi_checkout_purchase_with_companions_inner(
            purchase_id,
            bundle_data,
            receipts,
            competing_entries,
            &single_policy,
            standards,
            now_ms,
            force_accept_tolerance_bundle,
            outgoing_slot_states,
            true,
            password,
            build_companions,
        )
    }

    /// Evaluates committee receipts across ALL vouchers (`1..=N`) in an encrypted bundle under each
    /// voucher's own isolated Green-Rule trust policy (`#16`) and retention policy, then atomically
    /// imports ALL vouchers, purchase completion, quorum certificates, and companion blobs in ONE
    /// transaction (rolling back everything on any failure).
    #[allow(clippy::too_many_arguments)]
    pub fn complete_multi_checkout_purchase_with_companions<F>(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        receipts: &[LockReceipt],
        competing_entries: &[humoco_proto::LockEntry],
        voucher_trust_policies: &[VoucherCheckoutTrustPolicy<'_>],
        standards: &HashMap<String, String>,
        now_ms: u64,
        force_accept_tolerance_bundle: bool,
        outgoing_slot_states: &[(String, crate::models::layer2_api::ObservedSlotState<'_>)],
        password: Option<&str>,
        build_companions: F,
    ) -> Result<CheckoutCompletion, Error>
    where
        F: FnOnce(
            &crate::wallet::ProcessBundleResult,
            &crate::wallet::Wallet,
        ) -> Result<Vec<(String, Vec<u8>)>, Error>,
    {
        self.complete_multi_checkout_purchase_with_companions_inner(
            purchase_id,
            bundle_data,
            receipts,
            competing_entries,
            voucher_trust_policies,
            standards,
            now_ms,
            force_accept_tolerance_bundle,
            outgoing_slot_states,
            false,
            password,
            build_companions,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn complete_multi_checkout_purchase_with_companions_inner<F>(
        &mut self,
        purchase_id: &str,
        bundle_data: &[u8],
        receipts: &[LockReceipt],
        competing_entries: &[humoco_proto::LockEntry],
        voucher_trust_policies: &[VoucherCheckoutTrustPolicy<'_>],
        standards: &HashMap<String, String>,
        now_ms: u64,
        force_accept_tolerance_bundle: bool,
        outgoing_slot_states: &[(String, crate::models::layer2_api::ObservedSlotState<'_>)],
        require_single_voucher: bool,
        password: Option<&str>,
        build_companions: F,
    ) -> Result<CheckoutCompletion, Error>
    where
        F: FnOnce(
            &crate::wallet::ProcessBundleResult,
            &crate::wallet::Wallet,
        ) -> Result<Vec<(String, Vec<u8>)>, Error>,
    {
        self.require_access_mode(
            if force_accept_tolerance_bundle {
                crate::storage::AccessMode::Full
            } else {
                crate::storage::AccessMode::ReceiveOnly
            },
            password,
        )?;
        if bundle_data.len() > crate::services::bundle_processor::MAX_CONTAINER_BYTES {
            return Err(invalid("purchase bundle too large"));
        }
        let hash = *blake3::hash(bundle_data).as_bytes();
        let registry = StandardRegistry::from_toml_map(standards)?;
        let bundle = self.with_unlocked_ref(|_wallet, identity, _storage| {
            bundle_processor::open_and_verify_bundle(identity, bundle_data)
        })?;
        if require_single_voucher && bundle.vouchers.len() != 1 {
            return Err(invalid("automatic checkout requires one voucher"));
        }
        if bundle.vouchers.is_empty() {
            return Err(invalid("automatic checkout requires at least one voucher"));
        }
        if voucher_trust_policies.len() != bundle.vouchers.len() {
            return Err(invalid("checkout trust policy count mismatch"));
        }

        let (newly_committed, confirmed_outcome) =
            self.with_transactional_mut(password, |wallet, identity, storage, auth| {
                let (epoch_start_time, epoch) = match storage.load_seal(auth) {
                    Ok(Some(r)) => (Some(r.seal.payload.epoch_start_time), r.seal.payload.epoch),
                    Ok(None) => (None, 0),
                    Err(e) => return TransactionOutcome::Rollback(e.into()),
                };
                let purchase = match wallet.profile.l2_checkout_purchases.get(purchase_id) {
                    Some(p) => p.clone(),
                    None => {
                        return TransactionOutcome::Rollback(invalid("purchase challenge missing"));
                    }
                };
                if purchase.bundle_hash != hash {
                    return TransactionOutcome::Rollback(invalid("purchase bundle mismatch"));
                }
                if purchase.contexts.len() != bundle.vouchers.len() {
                    return TransactionOutcome::Rollback(invalid("purchase context count mismatch"));
                }
                if bundle
                    .vouchers
                    .iter()
                    .zip(purchase.contexts.iter())
                    .any(|(v, c)| v.layer2_anchor.is_some() != c.is_some())
                {
                    return TransactionOutcome::Rollback(invalid("purchase context L2 anchor mismatch"));
                }
                let has_offline_vouchers = purchase.contexts.iter().any(Option::is_none);
                if purchase.completed {
                    if purchase.imported_local_instance_ids.iter().any(|local_id| {
                        wallet
                            .voucher_store
                            .vouchers
                            .get(local_id)
                            .is_some_and(|instance| {
                                matches!(
                                    instance.status,
                                    crate::wallet::instance::VoucherStatus::Quarantined { .. }
                                )
                            })
                    }) {
                        return TransactionOutcome::Rollback(invalid(
                            "imported purchase voucher was quarantined",
                        ));
                    }
                    let replay_outcome = if has_offline_vouchers {
                        L2ProcessingOutcome::Yellow {
                            reason: "Mixed Tier-2 bundle contains unanchored offline (N=0) voucher(s); L2-anchored vouchers verified.".into(),
                        }
                    } else {
                        L2ProcessingOutcome::Confirmed {
                            receipts: Vec::new(),
                        }
                    };
                    return TransactionOutcome::Abort((false, replay_outcome));
                }
                if now_ms >= purchase.expires_at_ms || now_ms >= purchase.min_l2_deadline_ms() {
                    return TransactionOutcome::Rollback(invalid("purchase challenge expired"));
                }

                let mut all_new_receipts = Vec::new();
                let mut new_receipts_by_tip: HashMap<String, Vec<humoco_proto::LockReceipt>> =
                    HashMap::with_capacity(purchase.contexts.len());
                let mut extra_finalized: std::collections::BTreeMap<
                    String,
                    std::collections::BTreeMap<String, crate::models::profile::FinalizedHopEntry>,
                > = std::collections::BTreeMap::new();
                let mut manifests_to_propagate: HashMap<[u8; 32], AnchorManifest> = HashMap::new();
                let mut context_by_tip: HashMap<String, &CheckoutChallengeContext> =
                    HashMap::with_capacity(purchase.contexts.len());

                // #2a: Pre-collect raw receipts per anchor_id BEFORE slot-filtering so bucket-scoped
                // equivocations on sibling vouchers/slots exclude the equivocator across the bundle.
                let mut raw_receipts_by_anchor: HashMap<[u8; 32], Vec<LockReceipt>> =
                    HashMap::new();
                for ((voucher_for_eval, ctx_opt), _) in bundle
                    .vouchers
                    .iter()
                    .zip(purchase.contexts.iter())
                    .zip(voucher_trust_policies.iter())
                {
                    let Some(ctx) = ctx_opt else {
                        continue;
                    };
                    if let Ok(Some(resolved_manifest)) = wallet.resolve_and_verify_voucher_manifest(
                        voucher_for_eval,
                        Some(&ctx.manifest),
                        true,
                    ) {
                        let anchor_receipts = raw_receipts_by_anchor
                            .entry(ctx.anchor_id)
                            .or_insert_with(|| receipts.to_vec());
                        let sc = l2_gateway::merge_verified_voucher_l2_sidecars(
                            voucher_for_eval,
                            &ctx.anchor_id,
                            &resolved_manifest,
                            &bundle,
                            Some(&wallet.profile),
                        );
                        anchor_receipts.extend(sc.all_slot_receipts);
                        anchor_receipts.extend(sc.lock_receipts);
                    }
                }
                let excluded_by_anchor: HashMap<[u8; 32], std::collections::HashSet<humoco_proto::LockPubKey>> =
                    raw_receipts_by_anchor
                        .iter()
                        .map(|(aid, rs)| (*aid, l2_gateway::detect_equivocations_for_anchor(aid, rs)))
                        .collect();

                for ((voucher_for_eval, ctx_opt), v_policy) in bundle
                    .vouchers
                    .iter()
                    .zip(purchase.contexts.iter())
                    .zip(voucher_trust_policies.iter())
                {
                    let Some(ctx) = ctx_opt else {
                        continue;
                    };
                    let resolved_manifest = match wallet.resolve_and_verify_voucher_manifest(
                        voucher_for_eval,
                        Some(&ctx.manifest),
                        true,
                    ) {
                        Ok(Some(m)) => m,
                        Ok(None) => {
                            return TransactionOutcome::Rollback(invalid(
                                "offline voucher cannot complete online checkout",
                            ));
                        }
                        Err(e) => return TransactionOutcome::Rollback(e),
                    };
                    let tip_tid = bs58::encode(ctx.target_child_lock).into_string();
                    context_by_tip.insert(tip_tid.clone(), ctx);
                    let mut voucher_slots =
                        std::collections::HashSet::with_capacity(voucher_for_eval.transactions.len());
                    for tx in &voucher_for_eval.transactions {
                        if let Ok(ds) = l2_gateway::derive_challenge_tag_bytes(tx) {
                            voucher_slots.insert(derive_slot(&ctx.anchor_id, &ds));
                        }
                    }

                    let sidecars = l2_gateway::merge_verified_voucher_l2_sidecars(
                        voucher_for_eval,
                        &ctx.anchor_id,
                        &resolved_manifest,
                        &bundle,
                        Some(&wallet.profile),
                    );
                    if sidecars.equivocation_detected {
                        return TransactionOutcome::Rollback(invalid(
                            "conflicting L2 lock receipts detected in voucher sidecars",
                        ));
                    }
                    let expected_hops = match l2_gateway::compute_voucher_expected_hop_locks(
                        voucher_for_eval,
                        &sidecars.causal_outputs,
                        sidecars.init_mig_sig,
                    ) {
                        Ok(h) => h,
                        Err(e) => return TransactionOutcome::Rollback(e),
                    };
                    let Some(target_hop) = expected_hops.last() else {
                        return TransactionOutcome::Rollback(invalid("purchase transaction missing"));
                    };
                    if target_hop.slot != ctx.target_slot
                        || target_hop.child_lock != ctx.target_child_lock
                        || target_hop.expected_entry_hash != ctx.target_entry_hash
                    {
                        return TransactionOutcome::Rollback(invalid(
                            "purchase challenge target diverges from deterministic voucher hop lock",
                        ));
                    }
                    let mut eval_receipts: Vec<LockReceipt> = receipts
                        .iter()
                        .filter(|r| voucher_slots.contains(&r.slot))
                        .cloned()
                        .collect();
                    eval_receipts.extend(sidecars.all_slot_receipts);
                    eval_receipts.extend(sidecars.lock_receipts);

                    let init_t_id = voucher_for_eval
                        .transactions
                        .first()
                        .map(|t| t.t_id.clone());
                    let already_finalized = init_t_id
                        .as_deref()
                        .and_then(|id| wallet.profile.l2_finalized_hops.get(id));
                    let policy = l2_gateway::CheckoutTrustPolicy {
                        merchant_id: &identity.user_id,
                        base_trusted_keys: v_policy.base_trusted_servers,
                        independently_pinned_creator_keys: v_policy
                            .independently_pinned_creator_keys,
                        trusted_guarantor_ids: v_policy.trusted_guarantor_ids,
                    };
                    let eval_outcome = l2_gateway::evaluate_voucher_chain_checkout_with_excluded(
                        voucher_for_eval,
                        &resolved_manifest,
                        &expected_hops,
                        already_finalized,
                        &ctx.recipient_nonce,
                        &eval_receipts,
                        competing_entries,
                        policy,
                        excluded_by_anchor.get(&ctx.anchor_id),
                    );
                    let new_receipts = match eval_outcome {
                        L2ProcessingOutcome::Confirmed { receipts } => receipts,
                        L2ProcessingOutcome::Yellow { reason }
                        | L2ProcessingOutcome::Quarantined { reason } => {
                            return TransactionOutcome::Rollback(invalid(&reason));
                        }
                        L2ProcessingOutcome::OfflineOnly => {
                            return TransactionOutcome::Rollback(invalid(
                                "offline voucher cannot complete online checkout",
                            ));
                        }
                    };
                    all_new_receipts.extend(new_receipts.clone());
                    new_receipts_by_tip.insert(tip_tid, new_receipts);
                    if let Some(init_t_id) = init_t_id {
                        let hop_map = l2_gateway::expected_hops_to_finalized_map(&expected_hops);
                        if !hop_map.is_empty() {
                            extra_finalized
                                .entry(init_t_id)
                                .or_default()
                                .extend(hop_map);
                        }
                    }
                    manifests_to_propagate.insert(ctx.anchor_id, resolved_manifest);
                }

                for (anchor_id, manifest) in manifests_to_propagate {
                    if let Err(e) = wallet.propagate_l2_anchor_manifest(anchor_id, manifest) {
                        return TransactionOutcome::Rollback(e);
                    }
                }

                let outcome = match wallet.process_bundle_with_registry_inner_with_l2(
                    identity,
                    bundle_data,
                    None,
                    &registry,
                    epoch_start_time.as_deref(),
                    epoch,
                    force_accept_tolerance_bundle,
                    &all_new_receipts,
                    (!extra_finalized.is_empty()).then_some(&extra_finalized),
                    &[],
                ) {
                    Ok(o) => o,
                    Err(e) => return TransactionOutcome::Rollback(e),
                };
                let unique_involved: std::collections::HashSet<&str> = outcome
                    .involved_vouchers
                    .iter()
                    .map(String::as_str)
                    .collect();
                if outcome.involved_vouchers.len() != bundle.vouchers.len()
                    || unique_involved.len() != bundle.vouchers.len()
                {
                    return TransactionOutcome::Rollback(invalid(
                        "purchase did not import distinct vouchers for all bundle entries",
                    ));
                }
                // #6 / Law 1: Match unconfirmed hops by exact ForkKey (ds_tag, sender_ephemeral_pub,
                // commitment_c, is_test). Unverified gossip warnings never exist and never block Online-Green.
                let mut unconfirmed_fork_keys = std::collections::HashSet::new();
                for voucher_for_eval in &bundle.vouchers {
                    for (hop_pos, tx) in voucher_for_eval.transactions.iter().enumerate() {
                        if let Some(fk) =
                            crate::services::conflict_manager::fork_key_for_transaction(
                                tx,
                                voucher_for_eval.non_redeemable_test_voucher,
                            )
                            && !wallet.is_hop_locally_final(voucher_for_eval, hop_pos)
                        {
                            unconfirmed_fork_keys.insert(fk);
                        }
                    }
                }
                let has_unconfirmed_conflict = outcome
                    .check_result
                    .verifiable_conflicts
                    .keys()
                    .any(|fk| unconfirmed_fork_keys.contains(fk));
                if has_unconfirmed_conflict {
                    return TransactionOutcome::Rollback(invalid(
                        "imported purchase bundle has verifiable conflicts on unconfirmed hops",
                    ));
                }
                if let Err(e) = super::transactions::apply_pre_epoch_outgoing_slot_guard(
                    wallet,
                    identity,
                    &outcome.involved_vouchers,
                    epoch,
                    epoch_start_time.as_deref(),
                    outgoing_slot_states,
                ) {
                    return TransactionOutcome::Rollback(e);
                }

                type ReceiptMergeItem = (
                    String,
                    AnchorManifest,
                    [u8; 32],
                    Vec<humoco_proto::LockReceipt>,
                );
                let mut receipt_merges: Vec<ReceiptMergeItem> = Vec::new();
                for imported_id in &outcome.involved_vouchers {
                    let Some(voucher_instance) = wallet.voucher_store.vouchers.get(imported_id)
                    else {
                        return TransactionOutcome::Rollback(invalid(
                            "imported purchase voucher missing from store",
                        ));
                    };
                    let is_valid_terminal_archive = voucher_instance.status
                        == crate::wallet::instance::VoucherStatus::Archived
                        && voucher_instance
                            .voucher
                            .transactions
                            .last()
                            .is_some_and(|tx| tx.t_type == "redeem" || tx.t_type == "claim");
                    if voucher_instance.status != crate::wallet::instance::VoucherStatus::Active
                        && !is_valid_terminal_archive
                    {
                        return TransactionOutcome::Rollback(invalid(
                            "imported purchase voucher is not active",
                        ));
                    }
                    let tip_tid_opt = voucher_instance
                        .voucher
                        .transactions
                        .last()
                        .map(|t| t.t_id.as_str());
                    if let Some(init_tx) = voucher_instance.voucher.transactions.first()
                        && let Some(tip_tid) = tip_tid_opt
                        && let Some(ctx) = context_by_tip.get(tip_tid)
                    {
                        let voucher_receipts =
                            new_receipts_by_tip.get(tip_tid).cloned().unwrap_or_default();
                        receipt_merges.push((
                            init_tx.t_id.clone(),
                            ctx.manifest.clone(),
                            ctx.anchor_id,
                            voucher_receipts,
                        ));
                    }
                }
                for (init_t_id, manifest, anchor_id, voucher_receipts) in receipt_merges {
                    if let Err(err) = wallet.merge_and_prune_l2_receipts(
                        &init_t_id,
                        &voucher_receipts,
                        &manifest,
                        &anchor_id,
                        None,
                    ) {
                        return TransactionOutcome::Rollback(err);
                    }
                }

                if !wallet.profile.mark_checkout_purchase_completed(purchase_id) {
                    return TransactionOutcome::Rollback(invalid("purchase disappeared"));
                }
                if let Some(purchase_mut) =
                    wallet.profile.l2_checkout_purchases.get_mut(purchase_id)
                {
                    purchase_mut.imported_local_instance_ids = outcome.involved_vouchers.clone();
                }

                let final_outcome = if has_offline_vouchers {
                    L2ProcessingOutcome::Yellow {
                        reason: "Mixed Tier-2 bundle contains unanchored offline (N=0) voucher(s); L2-anchored vouchers verified.".into(),
                    }
                } else {
                    L2ProcessingOutcome::Confirmed {
                        receipts: all_new_receipts,
                    }
                };
                match build_companions(&outcome, wallet) {
                    Ok(companions) if companions.is_empty() => {
                        TransactionOutcome::Commit((true, final_outcome))
                    }
                    Ok(companions) => TransactionOutcome::CommitWithCompanionChanges {
                        value: (true, final_outcome),
                        writes: companions,
                        deletes: Vec::new(),
                    },
                    Err(e) => TransactionOutcome::Rollback(e),
                }
            })?;

        Ok(CheckoutCompletion {
            purchase_id: purchase_id.into(),
            newly_committed,
            verdict: CheckoutReleaseVerdict::new(confirmed_outcome, false)
                .with_durable_purchase_binding(DurablePurchaseBinding::backend_verified()),
        })
    }

    /// Verifies and durably records an upstream double-spend conflict (`ConflictSeen` competing
    /// 701B `LockEntry`), quarantining affected local vouchers and performing SST V5 identity extraction.
    pub fn record_checkout_upstream_conflict(
        &mut self,
        bundle_data: &[u8],
        conflicting_entry: &LockEntry,
        pow_base_bits: u32,
        password: Option<&str>,
    ) -> Result<bool, Error> {
        self.require_access_mode(crate::storage::AccessMode::ReceiveOnly, password)?;
        let bundle = self.with_unlocked_ref(|_wallet, identity, _storage| {
            bundle_processor::open_and_verify_bundle(identity, bundle_data)
        })?;
        self.with_transactional_mut(password, move |wallet, identity, _, _| {
            match wallet.verify_and_apply_competing_l2_entry_on_bundle(
                identity,
                &bundle,
                conflicting_entry,
                pow_base_bits,
            ) {
                Ok(true) => TransactionOutcome::Commit(true),
                Ok(false) => TransactionOutcome::Abort(false),
                Err(e) => TransactionOutcome::Rollback(e),
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        models::profile::PublicProfile,
        models::voucher::{NewVoucherData, ValueDefinition},
        storage::AuthMethod,
        test_utils::{ACTORS, setup_service_with_profile},
    };
    use ed25519_dalek::{Signer, SigningKey};
    use humoco_proto::{
        AnchorManifest, GenesisTicket, LockReceiptKind, derive_slot, encode_quarter,
    };
    use tempfile::tempdir;

    struct CheckoutFixture {
        _dir: tempfile::TempDir,
        sender: AppService,
        receiver: AppService,
        guarantor: AppService,
        sender_id: String,
        receiver_id: String,
        guarantor_id: String,
        sender_pw: &'static str,
        receiver_pw: &'static str,
        guarantor_pw: &'static str,
        standards: HashMap<String, String>,
        standard: crate::models::voucher_standard_definition::VoucherStandardDefinition,
        standard_hash: String,
        manifest: AnchorManifest,
        anchor_id: [u8; 32],
        creator_mig_sk: SigningKey,
        server_keys: [SigningKey; 3],
        tickets: Vec<GenesisTicket>,
    }

    fn checkout_fixture() -> CheckoutFixture {
        crate::set_signature_bypass(false);
        let dir = tempdir().unwrap();
        let (standard, standard_hash) = (*crate::test_utils::REGULAR_TEST_STANDARD).clone();
        let toml = toml::to_string(&standard).unwrap();
        let mut standards = HashMap::new();
        standards.insert(standard.immutable.identity.uuid.clone(), toml);

        let sender_pw = "sender-pass";
        let receiver_pw = "receiver-pass";
        let guarantor_pw = "guarantor-pass";
        let (mut sender, _) = setup_service_with_profile(
            &dir.path().join("sender"),
            &ACTORS.alice,
            "Alice",
            sender_pw,
        );
        let (receiver, _) = setup_service_with_profile(
            &dir.path().join("receiver"),
            &ACTORS.bob,
            "Bob",
            receiver_pw,
        );
        let (guarantor, _) = setup_service_with_profile(
            &dir.path().join("guarantor"),
            &ACTORS.guarantor1,
            "Guarantor",
            guarantor_pw,
        );
        let sender_id = sender.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let receiver_id = receiver
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();
        let guarantor_id = guarantor
            .with_wallet(|w| w.get_user_id().to_string())
            .unwrap();

        let server_keys = [
            SigningKey::from_bytes(&[31; 32]),
            SigningKey::from_bytes(&[32; 32]),
            SigningKey::from_bytes(&[33; 32]),
        ];
        let creator_mig_sk = SigningKey::from_bytes(&[41; 32]);
        let retain_q = encode_quarter(2035, 4).unwrap();
        let manifest = AnchorManifest {
            server: crate::test_utils::signed_server_entry(
                "https://s1.example/sync.php",
                "https://s1.example/locks",
                &server_keys[0],
                server_keys[0].verifying_key().to_bytes(),
            ),
            creator_root_pub: creator_mig_sk.verifying_key().to_bytes(),
            issued_at_ms: 1_760_000_000_000,
            retain_until_quarter: retain_q,
        };
        let anchor_id = manifest.anchor_id().unwrap();
        let mut t = GenesisTicket {
            anchor_id,
            retain_until_quarter: retain_q,
            issued_at: 1_760_000_000,
            lock_pub: server_keys[0].verifying_key().to_bytes(),
            bound_root_slot: None,
            sig: [0; 64],
        };
        t.sig = server_keys[0].sign(&t.digest()).to_bytes();
        let tickets = vec![t];

        sender
            .register_l2_anchor_template(manifest.clone(), tickets.clone(), Some(sender_pw))
            .unwrap();

        CheckoutFixture {
            _dir: dir,
            sender,
            receiver,
            guarantor,
            sender_id,
            receiver_id,
            guarantor_id,
            sender_pw,
            receiver_pw,
            guarantor_pw,
            standards,
            standard,
            standard_hash,
            manifest,
            anchor_id,
            creator_mig_sk,
            server_keys,
            tickets,
        }
    }

    fn sign_and_attach_guarantor(
        fix: &mut CheckoutFixture,
        voucher: &crate::Voucher,
    ) -> (String, crate::Voucher) {
        let g_details = fix
            .guarantor
            .with_wallet(|w| w.profile.to_public_profile_with_id(false))
            .unwrap();
        let sig_bytes = fix
            .guarantor
            .create_detached_signature_response_bundle(
                voucher,
                "guarantor",
                &fix.standards[&voucher.voucher_standard.uuid],
                None,
                Some(g_details),
                crate::models::secure_container::ContainerConfig::TargetDid(
                    fix.sender_id.clone(),
                    crate::models::secure_container::PrivacyMode::TrialDecryption,
                ),
                Some(fix.guarantor_pw),
            )
            .unwrap();
        let local_id = fix
            .sender
            .process_and_attach_signature(&sig_bytes, &fix.standards, None, Some(fix.sender_pw))
            .unwrap();
        let updated = fix
            .sender
            .with_wallet(|w| w.voucher_store.vouchers[&local_id].voucher.clone())
            .unwrap();
        (local_id, updated)
    }

    fn create_anchored_bundle(fix: &mut CheckoutFixture) -> Vec<u8> {
        let toml = fix.standards.values().next().unwrap().clone();
        let voucher = fix
            .sender
            .create_new_voucher(
                &toml,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(fix.sender_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "50.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    layer2_anchor: Some(fix.anchor_id),
                    ..Default::default()
                },
                Some(fix.sender_pw),
            )
            .unwrap();

        let init = &voucher.transactions[0];
        let ds_tag =
            crate::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
        let root_slot = derive_slot(&fix.anchor_id, &ds_tag);
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            init.sender_ephemeral_pub.as_deref().unwrap(),
            "gen_pub",
        )
        .unwrap();
        let root_mig_sig = l2_gateway::sign_root_mig_auth(
            &fix.creator_mig_sk,
            &fix.anchor_id,
            &root_slot,
            &gen_pub,
        );
        fix.sender
            .register_l2_root_mig_sig(&init.t_id, root_mig_sig, Some(fix.sender_pw))
            .unwrap();

        let (local_id, _) = sign_and_attach_guarantor(fix, &voucher);

        let req = crate::wallet::types::MultiTransferRequest {
            recipient_id: fix.receiver_id.clone(),
            sources: vec![crate::wallet::types::SourceTransfer {
                local_instance_id: local_id,
                amount_to_send: "50.00".into(),
            }],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: Some(false),
            wot_sync_json: None,
            contact_card_json: None,
            allow_known_offender_recipient: false,
        };
        fix.sender
            .create_transfer_bundle_with_l2_intents(
                req,
                &fix.standards,
                None,
                Some(fix.sender_pw),
                0,
            )
            .unwrap()
            .bundle_bytes
    }

    fn sign_chain_receipts_for_app(
        fix: &CheckoutFixture,
        app: &AppService,
        bundle_data: &[u8],
        voucher_idx: usize,
        ctx: &CheckoutChallengeContext,
    ) -> Vec<LockReceipt> {
        let expected_hops = app
            .with_unlocked_ref(|wallet, identity, _| {
                let opened = bundle_processor::open_and_verify_bundle(identity, bundle_data)?;
                let voucher = &opened.vouchers[voucher_idx];
                let sidecars = l2_gateway::merge_verified_voucher_l2_sidecars(
                    voucher,
                    &ctx.anchor_id,
                    &ctx.manifest,
                    &opened,
                    Some(&wallet.profile),
                );
                l2_gateway::compute_voucher_expected_hop_locks(
                    voucher,
                    &sidecars.causal_outputs,
                    sidecars.init_mig_sig,
                )
            })
            .unwrap();
        let mut out = Vec::new();
        let sk = &fix.server_keys[0];
        let lock_pub = sk.verifying_key().to_bytes();
        for hop in &expected_hops {
            let mut r = LockReceipt {
                kind: LockReceiptKind::FirstWrite,
                lock_pub,
                bucket: humoco_proto::derive_bucket(&ctx.anchor_id, &lock_pub),
                slot: hop.slot,
                child_lock: hop.child_lock,
                entry_hash: hop.expected_entry_hash,
                retain_until_quarter: ctx.manifest.retain_until_quarter,
                write_seq: 1,
                bucket_head: [0x66; 32],
                recipient_nonce: ctx.recipient_nonce,
                sig: [0; 64],
            };
            r.sig = sk.sign(&r.digest()).to_bytes();
            out.push(r);
        }
        out
    }

    fn sign_receipts(fix: &CheckoutFixture, ctx: &CheckoutChallengeContext) -> Vec<LockReceipt> {
        let sk = &fix.server_keys[0];
        let lock_pub = sk.verifying_key().to_bytes();
        let mut r = LockReceipt {
            kind: LockReceiptKind::FirstWrite,
            lock_pub,
            bucket: humoco_proto::derive_bucket(&ctx.anchor_id, &lock_pub),
            slot: ctx.target_slot,
            child_lock: ctx.target_child_lock,
            entry_hash: ctx.target_entry_hash,
            retain_until_quarter: ctx.manifest.retain_until_quarter,
            write_seq: 1,
            bucket_head: [0x66; 32],
            recipient_nonce: ctx.recipient_nonce,
            sig: [0; 64],
        };
        r.sig = sk.sign(&r.digest()).to_bytes();
        vec![r]
    }

    #[test]
    fn z01_z08_checkout_completion_replay_and_lucke03_creator_isolation() {
        let mut fix = checkout_fixture();
        let bundle = create_anchored_bundle(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let all_trusted = vec![fix.server_keys[0].verifying_key().to_bytes()];

        // Unpinned creator server without a trusted guarantor fails Yellow under LÜCKE-03 / M1.
        let (ctx, batch_reqs) = fix
            .receiver
            .prepare_checkout_requests(
                "purchase-0",
                &bundle,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert_eq!(batch_reqs.len(), 1);
        let valid_receipts = sign_chain_receipts_for_app(&fix, &fix.receiver, &bundle, 0, &ctx);
        match fix.receiver.complete_checkout_purchase(
            "purchase-0",
            &bundle,
            &valid_receipts,
            &[],
            &all_trusted,
            &[],
            &[],
            &fix.standards,
            now_ms + 100,
            Some(fix.receiver_pw),
        ) {
            Err(Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg)))
                if msg.contains("trusted") => {}
            other => panic!(
                "Expected SecurityViolation trusted server check, got: {:?}",
                other
            ),
        }

        // With trusted guarantor across all hops 0..=k -> Green, atomically commits & lifts Z01!
        let comp = fix
            .receiver
            .complete_checkout_purchase(
                "purchase-0",
                &bundle,
                &valid_receipts,
                &[],
                &all_trusted,
                &[],
                std::slice::from_ref(&fix.guarantor_id),
                &fix.standards,
                now_ms + 200,
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert!(comp.newly_committed);
        assert!(comp.verdict.is_goods_release_authorized);
        assert!(comp.verdict.can_release_goods_automatically);

        // Idempotent replay without network succeeds with newly_committed = false.
        let replay = fix
            .receiver
            .replay_checkout_purchase("purchase-0", &bundle)
            .unwrap()
            .unwrap();
        assert!(!replay.newly_committed);
        assert!(replay.verdict.is_goods_release_authorized);
        let _ = (
            &fix.standard,
            &fix.standard_hash,
            &fix.manifest,
            &fix.tickets,
        );
    }

    #[test]
    fn expired_challenge_renewal_rotates_nonce() {
        let mut fix = checkout_fixture();
        let bundle = create_anchored_bundle(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let ctx1 = fix
            .receiver
            .begin_checkout_purchase("purchase-renew", &bundle, now_ms, Some(fix.receiver_pw))
            .unwrap();
        let ctx2 = fix
            .receiver
            .begin_checkout_purchase(
                "purchase-renew",
                &bundle,
                now_ms + CHECKOUT_CHALLENGE_TTL_MS + 1,
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert_ne!(ctx1.recipient_nonce, ctx2.recipient_nonce);
    }

    /// Shared test fixture helper: mints an anchored voucher under `fix.sender`,
    /// creates a forked offline transfer to Charlie (`competing_entry`) and an
    /// L2-intended transfer bundle to `fix.receiver` (`bundle_bob`) spending the same root.
    fn create_forked_bundle_and_competing_entry(
        fix: &mut CheckoutFixture,
    ) -> (Vec<u8>, crate::models::layer2_api::LockEntry) {
        let toml = fix.standards.values().next().unwrap().clone();
        let voucher = fix
            .sender
            .create_new_voucher(
                &toml,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(fix.sender_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "50.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    layer2_anchor: Some(fix.anchor_id),
                    ..Default::default()
                },
                Some(fix.sender_pw),
            )
            .unwrap();
        let init = &voucher.transactions[0];
        let ds_tag =
            crate::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
        let root_slot = derive_slot(&fix.anchor_id, &ds_tag);
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            init.sender_ephemeral_pub.as_deref().unwrap(),
            "gen_pub",
        )
        .unwrap();
        let root_mig_sig = l2_gateway::sign_root_mig_auth(
            &fix.creator_mig_sk,
            &fix.anchor_id,
            &root_slot,
            &gen_pub,
        );
        fix.sender
            .register_l2_root_mig_sig(&init.t_id, root_mig_sig, Some(fix.sender_pw))
            .unwrap();

        let (local_id, voucher) = sign_and_attach_guarantor(fix, &voucher);

        let (_, sender_sk) = crate::services::crypto::derive_ed25519_keypair(
            &ACTORS.alice.mnemonic,
            ACTORS.alice.passphrase,
            crate::services::mnemonic::MnemonicLanguage::English,
        )
        .unwrap();
        let holder_key = crate::test_utils::derive_holder_key(&voucher, &sender_sk);
        let (v_charlie, _) = voucher
            .create_transaction(
                &fix.standard,
                &fix.sender_id,
                &sender_sk,
                &holder_key,
                &ACTORS.charlie.identity.user_id,
                "50.00",
                None,
            )
            .unwrap();
        let c_proof =
            crate::services::l2_causality::create_output_proof(&v_charlie, &holder_key).unwrap();
        let mut c_outputs = std::collections::BTreeMap::new();
        c_outputs.insert(v_charlie.transactions.last().unwrap().t_id.clone(), c_proof);
        let competing_entry =
            l2_gateway::build_hop_lock_entry(&v_charlie, 1, &c_outputs, None, 0).unwrap();

        let bundle_bob = fix
            .sender
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: fix.receiver_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: local_id,
                        amount_to_send: "50.00".into(),
                    }],
                    notes: None,
                    sender_profile_name: None,
                    use_privacy_mode: Some(false),
                    wot_sync_json: None,
                    contact_card_json: None,
                    allow_known_offender_recipient: false,
                },
                &fix.standards,
                None,
                Some(fix.sender_pw),
                0,
            )
            .unwrap()
            .bundle_bytes;
        (bundle_bob, competing_entry)
    }

    #[test]
    fn conflict_seen_competing_entry_extracts_sst_v4_offender() {
        let mut fix = checkout_fixture();
        let (bundle_bob, competing_entry) = create_forked_bundle_and_competing_entry(&mut fix);

        let recorded = fix
            .receiver
            .record_checkout_upstream_conflict(
                &bundle_bob,
                &competing_entry,
                0,
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert!(recorded);
        assert!(matches!(
            fix.receiver.check_reputation(&fix.sender_id).unwrap(),
            crate::models::conflict::TrustStatus::KnownOffender(_)
        ));
    }

    #[test]
    fn unexpired_active_reservations_bounded_to_256() {
        let mut fix = checkout_fixture();
        let bundle = create_anchored_bundle(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        for i in 0..MAX_ACTIVE_CHECKOUT_PURCHASES {
            fix.receiver
                .begin_checkout_purchase(&format!("p-{i}"), &bundle, now_ms, Some(fix.receiver_pw))
                .unwrap();
        }
        match fix.receiver.begin_checkout_purchase(
            "p-overflow",
            &bundle,
            now_ms,
            Some(fix.receiver_pw),
        ) {
            Err(Error::Validation(crate::error::ValidationError::SecurityViolation(ref msg)))
                if msg.contains("purchase capacity exhausted") => {}
            other => panic!(
                "Expected SecurityViolation('purchase capacity exhausted'), got: {:?}",
                other
            ),
        }
        // After expiry window, pruning recovers capacity cleanly.
        fix.receiver
            .begin_checkout_purchase(
                "p-after-expiry",
                &bundle,
                now_ms + CHECKOUT_CHALLENGE_TTL_MS + 1,
                Some(fix.receiver_pw),
            )
            .unwrap();
        let _ = AuthMethod::Password;
    }

    #[test]
    fn test_k2_upstream_conflict_quarantines_active_voucher_and_blocks_spend_and_claim() {
        let mut fix = checkout_fixture();
        let (bundle_bob, competing_entry) = create_forked_bundle_and_competing_entry(&mut fix);

        // Receiver first receives bundle as Active (like PoST before L2 check), then records upstream conflict.
        let recv = fix
            .receiver
            .receive_bundle(
                &bundle_bob,
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                false,
            )
            .unwrap();
        let recv_local_id = recv.involved_vouchers[0].clone();
        assert_eq!(
            fix.receiver
                .with_wallet(|w| w
                    .get_voucher_instance(&recv_local_id)
                    .unwrap()
                    .status
                    .clone())
                .unwrap(),
            crate::wallet::instance::VoucherStatus::Active
        );

        let recorded = fix
            .receiver
            .record_checkout_upstream_conflict(
                &bundle_bob,
                &competing_entry,
                0,
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert!(recorded);

        // Quarantined immediately, cannot spend, and Victim proof also blocks spend directly.
        let status_after = fix
            .receiver
            .with_wallet(|w| {
                w.get_voucher_instance(&recv_local_id)
                    .unwrap()
                    .status
                    .clone()
            })
            .unwrap();
        assert!(matches!(
            status_after,
            crate::wallet::instance::VoucherStatus::Quarantined { .. }
        ));
        let spend_err = fix
            .receiver
            .create_transfer_bundle(
                crate::wallet::types::MultiTransferRequest {
                    recipient_id: ACTORS.charlie.identity.user_id.clone(),
                    sources: vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: recv_local_id.clone(),
                        amount_to_send: "10.00".into(),
                    }],
                    ..Default::default()
                },
                &fix.standards,
                None,
                Some(fix.receiver_pw),
            )
            .unwrap_err();
        assert!(matches!(
            spend_err,
            crate::Error::VoucherNotActive(
                crate::wallet::instance::VoucherStatus::Quarantined { .. }
            )
        ));

        // Defense-in-depth gate: even if status were forced Active, Victim proof blocks spend.
        let gate_err = fix
            .receiver
            .with_wallet(|w| {
                let inst = w.get_voucher_instance(&recv_local_id).unwrap();
                w.assert_no_upstream_conflict(&inst.voucher)
            })
            .unwrap()
            .unwrap_err();
        assert!(matches!(gate_err, crate::Error::VoucherInQuarantine));

        // H13: KnownOffender guarantor must be blocked by guarantor claim as well.
        let claim_err = fix
            .receiver
            .with_wallet_and_identity(|w, id| {
                let mut w_clone = w.clone();
                w_clone
                    .voucher_store
                    .vouchers
                    .get_mut(&recv_local_id)
                    .unwrap()
                    .status = crate::wallet::instance::VoucherStatus::Active;
                w_clone.execute_guarantor_claim(
                    id,
                    &fix.standard,
                    &recv_local_id,
                    &fix.sender_id,
                    "10.00",
                    None,
                    None,
                    crate::wallet::L2TransferMode::Offline,
                    None,
                )
            })
            .unwrap()
            .unwrap_err();
        assert!(matches!(claim_err, crate::Error::VoucherInQuarantine));
    }

    #[test]
    fn test_k2_k3_receive_bundle_with_companions_atomic_quarantine_and_rollback() {
        let mut fix = checkout_fixture();
        let (bundle_bob, competing_entry) = create_forked_bundle_and_competing_entry(&mut fix);

        // 1. Companion failure must roll back the wallet receive completely.
        let rollback_err = fix
            .receiver
            .receive_bundle_with_companions(
                &bundle_bob,
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                false,
                None,
                |_, _| {
                    Err(Error::Storage(crate::StorageError::InvalidDataBlockName {
                        name: "fail".into(),
                    }))
                },
            )
            .unwrap_err();
        assert!(matches!(
            rollback_err,
            Error::Storage(crate::StorageError::InvalidDataBlockName { ref name }) if name == "fail"
        ));
        assert!(
            fix.receiver
                .with_wallet(|w| w.voucher_store.vouchers.is_empty())
                .unwrap()
        );

        // 1b. K1: Unmatched / bogus competing L2 evidence (Ok(false)) must NEVER be swallowed;
        // it must roll back both the voucher and companion writes.
        let mut bogus_entry = competing_entry.clone();
        bogus_entry.slot = [0xAA; 32];
        let bogus_competing = [(bogus_entry, 0)];
        let bogus_ev = crate::models::layer2_api::ReceiveL2Evidence {
            lock_receipts: &[],
            competing_entries: &bogus_competing,
            outgoing_slot_states: &[],
            ..Default::default()
        };
        let bogus_err = fix
            .receiver
            .receive_bundle_with_companions(
                &bundle_bob,
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                false,
                Some(&bogus_ev),
                |res, _| {
                    Ok(vec![(
                        "recv_hist".to_string(),
                        res.header.bundle_id.as_bytes().to_vec(),
                    )])
                },
            )
            .unwrap_err();
        assert!(matches!(
            bogus_err,
            Error::Validation(crate::error::ValidationError::InvalidL2Proof)
        ));
        assert!(
            fix.receiver
                .with_wallet(|w| w.voucher_store.vouchers.is_empty())
                .unwrap()
        );
        assert!(matches!(
            fix.receiver.load_blob(
                crate::StorageTier::Sealed,
                "recv_hist",
                Some(fix.receiver_pw)
            ),
            Err(Error::Storage(crate::StorageError::NotFound))
        ));

        // 2. Receive with competing L2 evidence commits Quarantined + Proof + Companion atomically (never Active).
        let competing = [(competing_entry, 0)];
        let ev = crate::models::layer2_api::ReceiveL2Evidence {
            lock_receipts: &[],
            competing_entries: &competing,
            outgoing_slot_states: &[],
            ..Default::default()
        };
        let proc = fix
            .receiver
            .receive_bundle_with_companions(
                &bundle_bob,
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                false,
                Some(&ev),
                |res, _| {
                    Ok(vec![(
                        "recv_hist".to_string(),
                        res.header.bundle_id.as_bytes().to_vec(),
                    )])
                },
            )
            .unwrap();
        let recv_id = &proc.involved_vouchers[0];
        let status = fix
            .receiver
            .with_wallet(|w| w.get_voucher_instance(recv_id).unwrap().status.clone())
            .unwrap();
        assert!(matches!(
            status,
            crate::wallet::instance::VoucherStatus::Quarantined { .. }
        ));
        assert_eq!(
            fix.receiver
                .load_blob(
                    crate::StorageTier::Sealed,
                    "recv_hist",
                    Some(fix.receiver_pw)
                )
                .unwrap(),
            proc.header.bundle_id.as_bytes()
        );
    }

    fn setup_recorded_receipts_for_bind_test(
        fix: &mut CheckoutFixture,
        entries: &[LockEntry],
        init_t_id: &str,
    ) {
        let sk = &fix.server_keys[0];
        let lp = sk.verifying_key().to_bytes();
        let receipts_sender: Vec<LockReceipt> = entries
            .iter()
            .map(|e| {
                let eh = e.entry_hash().unwrap();
                let mut r = LockReceipt {
                    kind: LockReceiptKind::FirstWrite,
                    lock_pub: lp,
                    bucket: humoco_proto::derive_bucket(&fix.anchor_id, &lp),
                    slot: e.slot,
                    child_lock: e.child_lock,
                    entry_hash: eh,
                    retain_until_quarter: fix.manifest.retain_until_quarter,
                    write_seq: 1,
                    bucket_head: [0x11; 32],
                    recipient_nonce: [0x21; 32],
                    sig: [0; 64],
                };
                r.sig = sk.sign(&r.digest()).to_bytes();
                r
            })
            .collect();
        fix.sender
            .record_l2_lock_receipts(init_t_id, receipts_sender, Some(fix.sender_pw))
            .unwrap();
    }

    #[test]
    fn complete_checkout_purchase_binds_target_entry_hash_and_rejects_mismatch() {
        let mut fix = checkout_fixture();
        let tx_res1 = create_anchored_bundle(&mut fix);
        let intent = fix
            .sender
            .unresolved_l2_send_intents()
            .unwrap()
            .pop()
            .unwrap();
        let init_t_id = fix
            .sender
            .with_wallet(|w| {
                w.voucher_store
                    .vouchers
                    .values()
                    .next()
                    .unwrap()
                    .voucher
                    .transactions[0]
                    .t_id
                    .clone()
            })
            .unwrap();
        setup_recorded_receipts_for_bind_test(&mut fix, &intent.entries[..2], &init_t_id);

        let rec1 = fix
            .receiver
            .receive_bundle(&tx_res1, &fix.standards, None, Some(fix.receiver_pw), false)
            .unwrap();
        let tx_res2 = fix
            .receiver
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest::new(
                    fix.sender_id.clone(),
                    vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: rec1.involved_vouchers[0].clone(),
                        amount_to_send: "50.00".into(),
                    }],
                ),
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                0,
            )
            .unwrap();

        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let (ctx_pow0, _) = fix
            .sender
            .prepare_checkout_requests(
                "p-bind-0",
                &tx_res2.bundle_bytes,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.sender_pw),
            )
            .unwrap();
        let (ctx_pow8, _) = fix
            .sender
            .prepare_checkout_requests(
                "p-bind-8",
                &tx_res2.bundle_bytes,
                8,
                now_ms,
                &HashMap::new(),
                Some(fix.sender_pw),
            )
            .unwrap();
        assert_eq!(
            ctx_pow0.target_entry_hash, ctx_pow8.target_entry_hash,
            "target_entry_hash must be PoW-invariant"
        );

        let all_trusted = vec![fix.server_keys[0].verifying_key().to_bytes()];
        let mut wrong_eh = sign_receipts(&fix, &ctx_pow0);
        wrong_eh[0].entry_hash = [0x99; 32];
        wrong_eh[0].sig = fix.server_keys[0].sign(&wrong_eh[0].digest()).to_bytes();
        assert!(matches!(
            fix.sender.complete_checkout_purchase(
                "p-bind-0",
                &tx_res2.bundle_bytes,
                &wrong_eh,
                &[],
                &all_trusted,
                &[],
                std::slice::from_ref(&fix.guarantor_id),
                &fix.standards,
                now_ms + 50,
                Some(fix.sender_pw)
            ),
            Err(Error::Validation(
                crate::error::ValidationError::SecurityViolation(_)
            ))
        ));

        let full_chain_receipts =
            sign_chain_receipts_for_app(&fix, &fix.sender, &tx_res2.bundle_bytes, 0, &ctx_pow0);
        let comp = fix
            .sender
            .complete_checkout_purchase(
                "p-bind-0",
                &tx_res2.bundle_bytes,
                &full_chain_receipts,
                &[],
                &all_trusted,
                &[],
                std::slice::from_ref(&fix.guarantor_id),
                &fix.standards,
                now_ms + 60,
                Some(fix.sender_pw),
            )
            .expect("full-chain valid N=1 receipts must commit cleanly");
        assert!(comp.newly_committed);
    }

    #[test]
    fn test_s3_13_5_replay_checkout_purchase_preserves_seed_recovery_flag() {
        let mut fix = checkout_fixture();
        fix.sender
            .persist_seal_lock_reason(
                crate::models::seal::SealLockReason::SupersededByHandover {
                    target_epoch: 5,
                    is_seed_recovery: true,
                    detected_at: crate::services::utils::get_current_timestamp(),
                },
                Some(fix.sender_pw),
            )
            .unwrap();
        let err = fix
            .sender
            .replay_checkout_purchase("p-any", b"bundle-bytes")
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::WalletSupersededByHandover {
                    target_epoch: 5,
                    is_seed_recovery: true
                }
            ),
            "replay_checkout_purchase must delegate to reason.to_error() and preserve is_seed_recovery: true, got: {err:?}"
        );
    }

    #[test]
    fn test_14c_checkout_and_downstream_merchant_succeed_with_active_qc_despite_loser_gossip() {
        let mut fix = checkout_fixture();
        // Record an unresolved loser Witness conflict proof AND competing gossip_cache.foreign_traces
        // entry for the exact hop 1 ds_tag on Bob's merchant wallet BEFORE checkout completes.
        let (bundle_bob, competing_entry) = create_forked_bundle_and_competing_entry(&mut fix);
        let bundle_opened = fix
            .receiver
            .with_wallet_and_identity(|_, id| {
                crate::services::bundle_processor::open_and_verify_bundle(id, &bundle_bob)
            })
            .unwrap()
            .unwrap();
        let v_win = &bundle_opened.vouchers[0];
        let ds1 = crate::services::l2_gateway::derive_challenge_tag_bytes(&v_win.transactions[1])
            .unwrap();
        let competing_fp =
            crate::services::l2_gateway::verify_competing_entry_and_build_fingerprint(
                &fix.anchor_id,
                &ds1,
                &competing_entry,
                v_win,
                Some(&fix.manifest.creator_root_pub),
                0,
            )
            .unwrap();
        let win_fp = crate::services::conflict_manager::create_fingerprint_for_transaction(
            &v_win.transactions[1],
            v_win,
        )
        .unwrap();

        let proof = crate::models::conflict::ProofOfDoubleSpend {
            schema_version: crate::models::conflict::CURRENT_PROOF_SCHEMA_VERSION,
            proof_id: "loser-proof-14c".into(),
            offender_id: format!("ephemeral:{}", win_fp.sender_ephemeral_pub),
            fork_point_prev_hash: v_win.transactions[1].prev_hash.clone(),
            ds_tag: win_fp.ds_tag.clone(),
            conflicting_transactions: vec![v_win.transactions[1].clone()],
            fingerprints: vec![win_fp.clone(), competing_fp.clone()],
            relay_evidence: None,
            deletable_at: v_win.valid_until.clone(),
            reporter_id: ACTORS.charlie.user_id.clone(),
            report_timestamp: "2026-01-01T00:00:00Z".into(),
            reporter_signature: "sig".into(),
            affected_voucher_name: None,
            voucher_standard_uuid: None,
            resolutions: None,
            non_redeemable_test_voucher: v_win.non_redeemable_test_voucher,
        };

        // Inject Witness conflict proof + competing foreign trace directly into Bob's merchant wallet.
        fix.receiver
            .with_transactional_mut(Some(fix.receiver_pw), |w, _, _, _| {
                w.gossip_cache.foreign_traces.push(competing_fp.clone());
                w.proof_store.proofs.insert(
                    "loser-proof-14c".into(),
                    crate::models::conflict::ProofStoreEntry {
                        proof: proof.clone(),
                        local_override: false,
                        local_note: None,
                        conflict_role: crate::models::conflict::ConflictRole::Witness,
                        origin: crate::models::conflict::ProofOrigin::Local,
                    },
                );
                TransactionOutcome::Commit(())
            })
            .unwrap();

        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let (ctx, _) = fix
            .receiver
            .prepare_checkout_requests(
                "p-14c",
                &bundle_bob,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.receiver_pw),
            )
            .unwrap();
        let green_receipts = sign_chain_receipts_for_app(&fix, &fix.receiver, &bundle_bob, 0, &ctx);
        let all_trusted: Vec<LockPubKey> = fix
            .server_keys
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();

        // Bob's checkout MUST succeed cleanly because live Green receipts produce an active QC for hop 1!
        let completed = fix
            .receiver
            .complete_checkout_purchase(
                "p-14c",
                &bundle_bob,
                &green_receipts,
                &[],
                &all_trusted,
                &[],
                std::slice::from_ref(&fix.guarantor_id),
                &fix.standards,
                now_ms + 50,
                Some(fix.receiver_pw),
            )
            .expect("#14c: L2 checkout with active QC must succeed despite loser Witness proof and gossip");
        assert!(completed.newly_committed);
        fix.receiver
            .with_wallet(|w| {
                let bob_lid = w.profile.l2_checkout_purchases["p-14c"]
                    .imported_local_instance_ids
                    .first()
                    .expect("imported local instance id");
                assert_eq!(
                    w.voucher_store.vouchers[bob_lid].status,
                    crate::wallet::instance::VoucherStatus::Active,
                    "#14c: Purchased winner voucher must stay Active"
                );
            })
            .unwrap();
    }

    fn mint_guaranteed_anchored_local_id(fix: &mut CheckoutFixture, amount: &str) -> String {
        let toml = fix.standards.values().next().unwrap().clone();
        let voucher = fix
            .sender
            .create_new_voucher(
                &toml,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(fix.sender_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: amount.into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    layer2_anchor: Some(fix.anchor_id),
                    ..Default::default()
                },
                Some(fix.sender_pw),
            )
            .unwrap();
        let init = &voucher.transactions[0];
        let ds_tag =
            crate::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
        let root_slot = derive_slot(&fix.anchor_id, &ds_tag);
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            init.sender_ephemeral_pub.as_deref().unwrap(),
            "gen_pub",
        )
        .unwrap();
        let rms = l2_gateway::sign_root_mig_auth(
            &fix.creator_mig_sk,
            &fix.anchor_id,
            &root_slot,
            &gen_pub,
        );
        fix.sender
            .register_l2_root_mig_sig(&init.t_id, rms, Some(fix.sender_pw))
            .unwrap();
        sign_and_attach_guarantor(fix, &voucher).0
    }

    fn create_two_voucher_anchored_bundle(fix: &mut CheckoutFixture) -> Vec<u8> {
        let lid1 = mint_guaranteed_anchored_local_id(fix, "50.00");
        let lid2 = mint_guaranteed_anchored_local_id(fix, "30.00");
        let req = crate::wallet::types::MultiTransferRequest {
            recipient_id: fix.receiver_id.clone(),
            sources: vec![
                crate::wallet::types::SourceTransfer {
                    local_instance_id: lid1,
                    amount_to_send: "50.00".into(),
                },
                crate::wallet::types::SourceTransfer {
                    local_instance_id: lid2,
                    amount_to_send: "30.00".into(),
                },
            ],
            notes: None,
            sender_profile_name: None,
            use_privacy_mode: Some(false),
            wot_sync_json: None,
            contact_card_json: None,
            allow_known_offender_recipient: false,
        };
        fix.sender
            .create_transfer_bundle_with_l2_intents(
                req,
                &fix.standards,
                None,
                Some(fix.sender_pw),
                0,
            )
            .unwrap()
            .bundle_bytes
    }

    #[test]
    fn k2_multi_voucher_checkout_imports_two_vouchers_atomically() {
        let mut fix = checkout_fixture();
        let bundle = create_two_voucher_anchored_bundle(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let prepared = fix
            .receiver
            .prepare_multi_checkout_request_chunks(
                "k2-multi-ok",
                &bundle,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert_eq!(prepared.len(), 2);
        let p0 = prepared[0].as_ref().unwrap();
        let p1 = prepared[1].as_ref().unwrap();
        assert_ne!(p0.0.recipient_nonce, p1.0.recipient_nonce);
        let mut receipts = sign_chain_receipts_for_app(&fix, &fix.receiver, &bundle, 0, &p0.0);
        receipts.extend(sign_chain_receipts_for_app(
            &fix,
            &fix.receiver,
            &bundle,
            1,
            &p1.0,
        ));
        let trusted: Vec<LockPubKey> = fix
            .server_keys
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();
        let guarantors = [fix.guarantor_id.clone()];
        let policies = [
            VoucherCheckoutTrustPolicy {
                base_trusted_servers: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &guarantors,
            },
            VoucherCheckoutTrustPolicy {
                base_trusted_servers: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &guarantors,
            },
        ];
        let comp = fix
            .receiver
            .complete_multi_checkout_purchase_with_companions(
                "k2-multi-ok",
                &bundle,
                &receipts,
                &[],
                &policies,
                &fix.standards,
                now_ms + 50,
                false,
                &[],
                Some(fix.receiver_pw),
                |_, _| Ok(Vec::new()),
            )
            .unwrap();
        assert!(comp.newly_committed);
        fix.receiver
            .with_wallet(|w| {
                assert_eq!(w.voucher_store.vouchers.len(), 2);
                assert!(
                    w.voucher_store
                        .vouchers
                        .values()
                        .all(|v| { v.status == crate::wallet::instance::VoucherStatus::Active })
                );
                assert_eq!(
                    w.profile.l2_checkout_purchases["k2-multi-ok"]
                        .imported_local_instance_ids
                        .len(),
                    2
                );
            })
            .unwrap();
        assert!(
            fix.receiver
                .replay_checkout_purchase("k2-multi-ok", &bundle)
                .unwrap()
                .is_some()
        );
    }

    #[test]
    fn k2_multi_voucher_checkout_rolls_back_all_if_second_voucher_not_confirmed() {
        let mut fix = checkout_fixture();
        let bundle = create_two_voucher_anchored_bundle(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let contexts = fix
            .receiver
            .begin_multi_checkout_purchase("k2-multi-rb", &bundle, now_ms, Some(fix.receiver_pw))
            .unwrap();
        assert_eq!(contexts.len(), 2);
        // Only voucher #0 has quorum receipts; voucher #1 stays unconfirmed -> ALL must roll back.
        let receipts = sign_chain_receipts_for_app(
            &fix,
            &fix.receiver,
            &bundle,
            0,
            contexts[0].as_ref().expect("anchored voucher context"),
        );
        let trusted: Vec<LockPubKey> = fix
            .server_keys
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();
        let guarantors = [fix.guarantor_id.clone()];
        let policies = [
            VoucherCheckoutTrustPolicy {
                base_trusted_servers: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &guarantors,
            },
            VoucherCheckoutTrustPolicy {
                base_trusted_servers: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &guarantors,
            },
        ];
        let err = fix
            .receiver
            .complete_multi_checkout_purchase_with_companions(
                "k2-multi-rb",
                &bundle,
                &receipts,
                &[],
                &policies,
                &fix.standards,
                now_ms + 50,
                false,
                &[],
                Some(fix.receiver_pw),
                |_, _| Ok(Vec::new()),
            )
            .unwrap_err();
        assert!(matches!(
            err,
            Error::Validation(crate::error::ValidationError::SecurityViolation(_))
        ));
        fix.receiver
            .with_wallet(|w| {
                assert!(
                    w.voucher_store.vouchers.is_empty(),
                    "K2 atomicity: voucher #0 must NOT be imported when voucher #1 fails checkout"
                );
                assert!(!w.profile.l2_checkout_purchases["k2-multi-rb"].completed);
            })
            .unwrap();
    }

    #[test]
    fn k2_multi_voucher_checkout_does_not_cross_pollinate_qcs() {
        let mut fix = checkout_fixture();
        let bundle = create_two_voucher_anchored_bundle(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let prepared = fix
            .receiver
            .prepare_multi_checkout_request_chunks(
                "k2-multi-iso",
                &bundle,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.receiver_pw),
            )
            .unwrap();
        assert_eq!(prepared.len(), 2);
        let p0 = prepared[0].as_ref().unwrap();
        let p1 = prepared[1].as_ref().unwrap();
        let mut receipts = sign_chain_receipts_for_app(&fix, &fix.receiver, &bundle, 0, &p0.0);
        receipts.extend(sign_chain_receipts_for_app(
            &fix,
            &fix.receiver,
            &bundle,
            1,
            &p1.0,
        ));
        let trusted: Vec<LockPubKey> = fix
            .server_keys
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();
        let guarantors = [fix.guarantor_id.clone()];
        let policies = [
            VoucherCheckoutTrustPolicy {
                base_trusted_servers: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &guarantors,
            },
            VoucherCheckoutTrustPolicy {
                base_trusted_servers: &trusted,
                independently_pinned_creator_keys: &[],
                trusted_guarantor_ids: &guarantors,
            },
        ];
        let comp = fix
            .receiver
            .complete_multi_checkout_purchase_with_companions(
                "k2-multi-iso",
                &bundle,
                &receipts,
                &[],
                &policies,
                &fix.standards,
                now_ms + 50,
                false,
                &[],
                Some(fix.receiver_pw),
                |_, _| Ok(Vec::new()),
            )
            .unwrap();
        assert!(comp.newly_committed);

        fix.receiver
            .with_wallet(|w| {
                assert_eq!(w.voucher_store.vouchers.len(), 2);
                for inst in w.voucher_store.vouchers.values() {
                    let anchor_id = inst.voucher.layer2_anchor.expect("anchored voucher");
                    let init_t_id = &inst.voucher.transactions[0].t_id;
                    let expected_slots: std::collections::BTreeSet<[u8; 32]> = inst
                        .voucher
                        .transactions
                        .iter()
                        .map(|tx| {
                            let ds = l2_gateway::derive_challenge_tag_bytes(tx).unwrap();
                            derive_slot(&anchor_id, &ds)
                        })
                        .collect();
                    let stored_receipts = w
                        .profile
                        .l2_lock_receipts
                        .get(init_t_id)
                        .expect("stored lock receipts for voucher");
                    let stored_slots: std::collections::BTreeSet<[u8; 32]> =
                        stored_receipts.iter().map(|r| r.slot).collect();
                    assert_eq!(
                        stored_slots, expected_slots,
                        "voucher {init_t_id} must store only its own slot receipts without sibling cross-pollination"
                    );
                    assert_eq!(stored_receipts.len(), expected_slots.len());
                }
            })
            .unwrap();
    }

    fn sign_randomized_ed25519(sk: &SigningKey, msg: &[u8], seed: [u8; 32]) -> [u8; 64] {
        use curve25519_dalek::{constants::ED25519_BASEPOINT_TABLE, scalar::Scalar};
        use sha2::{Digest, Sha512};
        let a = sk.to_scalar();
        let r = Scalar::from_bytes_mod_order(seed);
        let r_point = (&r * ED25519_BASEPOINT_TABLE).compress().to_bytes();
        let k_hash: [u8; 64] = Sha512::new()
            .chain_update(r_point)
            .chain_update(sk.verifying_key().as_bytes())
            .chain_update(msg)
            .finalize()
            .into();
        let k = Scalar::from_bytes_mod_order_wide(&k_hash);
        let s = r + k * a;
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(&r_point);
        sig[32..].copy_from_slice(&s.to_bytes());
        sig
    }

    fn reseal_bundle_with_mutated_root_mig_sig(
        sender_id: &crate::UserIdentity,
        recipient_id: &crate::UserIdentity,
        recipient_did: &str,
        orig_bundle_bytes: &[u8],
        init_t_id: &str,
        rms_hex: String,
    ) -> Vec<u8> {
        let mut bundle =
            bundle_processor::open_and_verify_bundle(recipient_id, orig_bundle_bytes).unwrap();
        bundle.root_mig_sigs.insert(init_t_id.to_string(), rms_hex);
        bundle.bundle_id.clear();
        bundle.sender_signature.clear();
        bundle.bundle_id = crate::services::crypto::get_hash(
            crate::services::utils::to_canonical_json(&bundle).unwrap(),
        );
        let sig = crate::services::crypto::sign_ed25519_domain(
            &sender_id.signing_key,
            crate::services::crypto::SIG_DOMAIN_BUNDLE,
            bundle.bundle_id.as_bytes(),
        );
        bundle.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        let container = crate::SecureContainer::seal(
            sender_id,
            &crate::ContainerConfig::TargetDid(
                recipient_did.to_string(),
                crate::models::secure_container::PrivacyMode::TrialDecryption,
            ),
            &serde_json::to_vec(&bundle).unwrap(),
            crate::models::secure_container::PayloadType::TransactionBundle,
        )
        .unwrap();
        serde_json::to_vec(&container).unwrap()
    }

    fn create_anchored_100_voucher_and_split_pair(fix: &mut CheckoutFixture) -> (Vec<u8>, Vec<u8>) {
        let toml = fix.standards.values().next().unwrap().clone();
        let voucher = fix
            .sender
            .create_new_voucher(
                &toml,
                NewVoucherData {
                    creator_profile: PublicProfile {
                        id: Some(fix.sender_id.clone()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        amount: "100.00".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P2Y".into()),
                    layer2_anchor: Some(fix.anchor_id),
                    ..Default::default()
                },
                Some(fix.sender_pw),
            )
            .unwrap();
        let init = &voucher.transactions[0];
        let ds_tag =
            crate::services::crypto::decode_bs58_fixed::<32>(&init.t_id, "init.t_id").unwrap();
        let root_slot = derive_slot(&fix.anchor_id, &ds_tag);
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            init.sender_ephemeral_pub.as_deref().unwrap(),
            "gen_pub",
        )
        .unwrap();
        let root_mig_sig = l2_gateway::sign_root_mig_auth(
            &fix.creator_mig_sk,
            &fix.anchor_id,
            &root_slot,
            &gen_pub,
        );
        fix.sender
            .register_l2_root_mig_sig(&init.t_id, root_mig_sig, Some(fix.sender_pw))
            .unwrap();
        let (local_id, _) = sign_and_attach_guarantor(fix, &voucher);
        let bundle_1 = fix
            .sender
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest::new(
                    fix.receiver_id.clone(),
                    vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: local_id.clone(),
                        amount_to_send: "50.00".into(),
                    }],
                ),
                &fix.standards,
                None,
                Some(fix.sender_pw),
                0,
            )
            .unwrap()
            .bundle_bytes;
        // Unlock the sender's remaining 50.00 split change cleanly so a second real transfer sharing `init` can be sent.
        fix.sender
            .abandon_unreachable_l2_intent(
                &local_id,
                crate::services::utils::current_unix_timestamp_ms(),
                Some(fix.sender_pw),
            )
            .unwrap();
        let change_lid = fix
            .sender
            .with_wallet(|w| {
                w.voucher_store
                    .vouchers
                    .values()
                    .find(|i| i.status == crate::VoucherStatus::Active)
                    .unwrap()
                    .local_instance_id
                    .clone()
            })
            .unwrap();
        let bundle_2 = fix
            .sender
            .create_transfer_bundle_with_l2_intents(
                crate::wallet::types::MultiTransferRequest::new(
                    fix.receiver_id.clone(),
                    vec![crate::wallet::types::SourceTransfer {
                        local_instance_id: change_lid,
                        amount_to_send: "25.00".into(),
                    }],
                ),
                &fix.standards,
                None,
                Some(fix.sender_pw),
                0,
            )
            .unwrap()
            .bundle_bytes;
        (bundle_1, bundle_2)
    }

    #[test]
    fn k1_two_way_finalized_sidecars_immune_to_randomized_offline_sig_and_quarantine() {
        let mut fix = checkout_fixture();
        let (bundle_1, bundle_2_raw) = create_anchored_100_voucher_and_split_pair(&mut fix);
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let all_trusted: Vec<LockPubKey> = fix
            .server_keys
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();

        // Bob finalizes V1 (50.00) via genuine Online-Green checkout.
        let (ctx, _) = fix
            .receiver
            .prepare_checkout_requests(
                "k1-dir-a",
                &bundle_1,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.receiver_pw),
            )
            .unwrap();
        let receipts_1 = sign_chain_receipts_for_app(&fix, &fix.receiver, &bundle_1, 0, &ctx);
        fix.receiver
            .complete_checkout_purchase(
                "k1-dir-a",
                &bundle_1,
                &receipts_1,
                &[],
                &all_trusted,
                &[],
                std::slice::from_ref(&fix.guarantor_id),
                &fix.standards,
                now_ms + 50,
                Some(fix.receiver_pw),
            )
            .unwrap();

        let (v1, init_t_id, rms_1_hex, sender_ident, receiver_ident) = (
            fix.receiver
                .with_wallet(|w| {
                    w.voucher_store
                        .vouchers
                        .values()
                        .next()
                        .unwrap()
                        .voucher
                        .clone()
                })
                .unwrap(),
            fix.receiver
                .with_wallet(|w| {
                    w.voucher_store
                        .vouchers
                        .values()
                        .next()
                        .unwrap()
                        .voucher
                        .transactions[0]
                        .t_id
                        .clone()
                })
                .unwrap(),
            fix.receiver
                .with_wallet(|w| w.profile.l2_root_mig_sigs.values().next().unwrap().clone())
                .unwrap(),
            fix.sender.get_identity().unwrap().clone(),
            fix.receiver.get_identity().unwrap().clone(),
        );
        assert!(
            fix.receiver
                .with_wallet(|w| w.is_hop_locally_final(&v1, 0))
                .unwrap(),
            "K1-a precondition: hop 0 of V1 must start locally finalized"
        );

        let ds0 = l2_gateway::derive_challenge_tag_bytes(&v1.transactions[0]).unwrap();
        let slot0 = derive_slot(&fix.anchor_id, &ds0);
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            v1.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
            "gen_pub",
        )
        .unwrap();
        let digest = humoco_proto::compute_root_mig_auth_digest(&fix.anchor_id, &slot0, &gen_pub);
        let rms_2 = sign_randomized_ed25519(&fix.creator_mig_sk, &digest, [0x77; 32]);
        let rms_2_hex = hex::encode(rms_2);
        assert_ne!(rms_2_hex, rms_1_hex);
        assert!(humoco_proto::verify_root_mig_auth(
            &fix.anchor_id,
            &slot0,
            &gen_pub,
            &fix.creator_mig_sk.verifying_key().to_bytes(),
            &rms_2
        ));

        let bundle_2_mutated = reseal_bundle_with_mutated_root_mig_sig(
            &sender_ident,
            &receiver_ident,
            &fix.receiver_id,
            &bundle_2_raw,
            &init_t_id,
            rms_2_hex,
        );

        fix.receiver
            .receive_bundle(
                &bundle_2_mutated,
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                false,
            )
            .unwrap();

        // K1 invariant: finalized `l2_root_mig_sigs` & Online-Green finality on V1 MUST remain immutable!
        fix.receiver
            .with_wallet(|w| {
                assert_eq!(
                    w.profile.l2_root_mig_sigs.get(&init_t_id).map(String::as_str),
                    Some(rms_1_hex.as_str()),
                    "K1-a: finalized root_mig_sig must never be overwritten by incoming offline signature variant"
                );
                assert!(
                    w.is_hop_locally_final(&v1, 0),
                    "K1-a: Online-Green hop 0 finality must remain intact after offline signature variant ingress"
                );
            })
            .unwrap();
    }

    #[test]
    fn k1_unfinalized_offline_sidecars_do_not_block_later_online_green_checkout() {
        let mut fix = checkout_fixture();
        let (bundle_1, bundle_off_raw) = create_anchored_100_voucher_and_split_pair(&mut fix);
        let sender_ident = fix.sender.get_identity().unwrap().clone();
        let receiver_ident = fix.receiver.get_identity().unwrap().clone();
        let opened_1 =
            bundle_processor::open_and_verify_bundle(&receiver_ident, &bundle_1).unwrap();
        let v1 = opened_1.vouchers[0].clone();
        let init_t_id = v1.transactions[0].t_id.clone();
        let orig_rms_hex = opened_1.root_mig_sigs.get(&init_t_id).unwrap().clone();
        let ds0 = l2_gateway::derive_challenge_tag_bytes(&v1.transactions[0]).unwrap();
        let slot0 = derive_slot(&fix.anchor_id, &ds0);
        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
            v1.transactions[0].sender_ephemeral_pub.as_deref().unwrap(),
            "gen_pub",
        )
        .unwrap();
        let digest = humoco_proto::compute_root_mig_auth_digest(&fix.anchor_id, &slot0, &gen_pub);
        let rms_2 = sign_randomized_ed25519(&fix.creator_mig_sk, &digest, [0x88; 32]);
        let rms_2_hex = hex::encode(rms_2);
        assert_ne!(rms_2_hex, orig_rms_hex);
        let bundle_off_mut = reseal_bundle_with_mutated_root_mig_sig(
            &sender_ident,
            &receiver_ident,
            &fix.receiver_id,
            &bundle_off_raw,
            &init_t_id,
            rms_2_hex.clone(),
        );
        fix.receiver
            .receive_bundle(
                &bundle_off_mut,
                &fix.standards,
                None,
                Some(fix.receiver_pw),
                false,
            )
            .unwrap();

        // Bob now holds unfinalized `rms_2` in cache. Later genuine Online-Green checkout for `bundle_1` (carrying `orig_rms_hex`) MUST succeed!
        let now_ms = crate::services::utils::current_unix_timestamp_ms();
        let all_trusted: Vec<LockPubKey> = fix
            .server_keys
            .iter()
            .map(|k| k.verifying_key().to_bytes())
            .collect();
        let (ctx, _) = fix
            .receiver
            .prepare_checkout_requests(
                "k1-dir-b",
                &bundle_1,
                0,
                now_ms,
                &HashMap::new(),
                Some(fix.receiver_pw),
            )
            .unwrap();
        let receipts_1 = sign_chain_receipts_for_app(&fix, &fix.receiver, &bundle_1, 0, &ctx);
        let comp = fix
            .receiver
            .complete_checkout_purchase(
                "k1-dir-b",
                &bundle_1,
                &receipts_1,
                &[],
                &all_trusted,
                &[],
                std::slice::from_ref(&fix.guarantor_id),
                &fix.standards,
                now_ms + 50,
                Some(fix.receiver_pw),
            )
            .expect("K1-b: unfinalized offline signature variant must never block genuine Online-Green checkout");
        assert!(comp.verdict.is_goods_release_authorized);
        fix.receiver
            .with_wallet(|w| {
                assert_eq!(
                    w.profile.l2_root_mig_sigs.get(&init_t_id).map(String::as_str),
                    Some(orig_rms_hex.as_str()),
                    "K1-b: fresh Online-Green checkout must supersede unfinalized offline cache with confirmed rms_1"
                );
                assert!(
                    w.is_hop_locally_final(&v1, 0),
                    "K1-b: freshly confirmed hop 0 must be recognized as locally final"
                );
            })
            .unwrap();
    }

    #[test]
    fn m3_begin_multi_checkout_skips_pruning_under_clock_drift() {
        let mut fix = checkout_fixture();
        fix.receiver
            .with_transactional_mut(Some(fix.receiver_pw), |wallet, _, _, _| {
                wallet.clock_drift_detected = true;
                wallet.profile.l2_checkout_purchases.insert(
                    "keep-under-drift".into(),
                    super::CheckoutPurchase {
                        bundle_hash: [0x11; 32],
                        contexts: vec![],
                        expires_at_ms: 1000,
                        completed: false,
                        imported_local_instance_ids: vec![],
                    },
                );
                crate::app_service::TransactionOutcome::Commit(())
            })
            .unwrap();

        // Trigger begin_multi_checkout_purchase with a malformed bundle far in the future (`now_ms = 9_999_999`):
        // without the drift check, line 299 + `CommitAndReturnError` would wipe `keep-under-drift`.
        let err = fix
            .receiver
            .begin_multi_checkout_purchase(
                "bad-bundle",
                b"not-a-bundle",
                9_999_999,
                Some(fix.receiver_pw),
            )
            .unwrap_err();
        assert!(!matches!(err, crate::Error::Storage(_)));
        let remaining = fix
            .receiver
            .with_wallet(|w| {
                w.profile
                    .l2_checkout_purchases
                    .contains_key("keep-under-drift")
            })
            .unwrap();
        assert!(
            remaining,
            "M3: clock drift must prevent begin_multi_checkout_purchase from pruning stored purchases"
        );
    }

    #[test]
    fn f13_multi_checkout_reports_known_offender_before_missing_manifest() {
        let mut fix = checkout_fixture();
        let bundle_bytes_0 = create_anchored_bundle(&mut fix);
        let bundle_bytes_1 = create_anchored_bundle(&mut fix);

        // Open both real distinct bundles on receiver, combine them so Voucher 0 has no local
        // or sidecar manifest and Voucher 1 lists Charlie as creator.
        fix.receiver
            .with_transactional_mut(Some(fix.receiver_pw), |wallet, _, _, _| {
                wallet.profile.l2_anchor_manifests.clear();
                TransactionOutcome::Commit(())
            })
            .unwrap();
        let mut opened = fix
            .receiver
            .with_unlocked_ref(|_, id, _| {
                crate::services::bundle_processor::open_and_verify_bundle(id, &bundle_bytes_0)
            })
            .unwrap();
        let opened_1 = fix
            .receiver
            .with_unlocked_ref(|_, id, _| {
                crate::services::bundle_processor::open_and_verify_bundle(id, &bundle_bytes_1)
            })
            .unwrap();
        let mut v1 = opened_1.vouchers[0].clone();
        v1.creator_profile.id = Some(ACTORS.charlie.user_id.clone());
        opened.vouchers.push(v1);
        for (k, v) in opened_1.causal_outputs {
            opened.causal_outputs.insert(k, v);
        }
        opened.anchor_manifests.clear();
        opened.bundle_id = String::new();
        opened.sender_signature = String::new();
        opened.bundle_id = crate::services::crypto::get_hash(
            crate::services::utils::to_canonical_json(&opened).unwrap(),
        );
        {
            let sig = crate::services::crypto::sign_ed25519_domain(
                &fix.sender.get_unlocked_for_test().1.signing_key,
                crate::services::crypto::SIG_DOMAIN_BUNDLE,
                opened.bundle_id.as_bytes(),
            );
            opened.sender_signature = bs58::encode(sig.to_bytes()).into_string();
        }

        let raw_json = serde_json::to_vec(&opened).unwrap();
        let resealed = crate::models::secure_container::SecureContainer::seal(
            &fix.sender.get_unlocked_for_test().1.clone(),
            &crate::models::secure_container::ContainerConfig::TargetDid(
                fix.receiver_id.clone(),
                crate::models::secure_container::PrivacyMode::TrialDecryption,
            ),
            &raw_json,
            crate::models::secure_container::PayloadType::TransactionBundle,
        )
        .unwrap();
        let tampered_bytes = serde_json::to_vec(&resealed).unwrap();

        let err_missing = fix
            .receiver
            .begin_multi_checkout_purchase(
                "p-missing",
                &tampered_bytes,
                1_800_000_000_000,
                Some(fix.receiver_pw),
            )
            .unwrap_err();
        assert!(
            matches!(
                err_missing,
                Error::Validation(crate::error::ValidationError::MissingAnchorManifest)
            ),
            "clean missing-manifest bundle must yield MissingAnchorManifest, got: {err_missing:?}"
        );

        // Now mark Charlie (creator of Voucher 1) as KnownOffender while Alice (sender) stays clean:
        // Voucher 0's missing manifest MUST NOT mask Voucher 1's KnownOffender!
        let proof = crate::test_utils::make_conflicting_fingerprint_pair(
            &ACTORS.charlie.identity.signing_key,
            999,
            1,
            2,
        );
        let ds_proof = fix
            .receiver
            .with_wallet_and_identity(|w, id| {
                w.verify_and_create_proof(id, &proof, None)
                    .unwrap()
                    .unwrap()
            })
            .unwrap();
        fix.receiver
            .import_proof(ds_proof, Some(fix.receiver_pw))
            .unwrap();
        let err_off = fix
            .receiver
            .begin_multi_checkout_purchase(
                "p-off",
                &tampered_bytes,
                1_800_000_000_000,
                Some(fix.receiver_pw),
            )
            .unwrap_err();
        assert!(
            matches!(
                err_off,
                Error::KnownOffenderTransactionBlocked { ref id, .. }
                    if id == &ACTORS.charlie.user_id
            ),
            "KnownOffender on Voucher 1 must preempt MissingAnchorManifest on Voucher 0, got: {err_off:?}"
        );
    }
}
