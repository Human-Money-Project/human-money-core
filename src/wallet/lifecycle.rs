//! # src/wallet/lifecycle.rs
//!
//! Contains all methods dealing with the wallet "lifecycle"
//! (creation, loading, saving) and the creation of new vouchers.

use crate::error::{ValidationError, VoucherCoreError};
use crate::models::voucher_standard_definition::VoucherStandardDefinition;
use crate::models::{
    conflict::{
        KnownFingerprints, OfflineGossipCache, OwnFingerprints, ProofStore, WitnessProofStore,
    },
    profile::{BundleMetadataStore, UserIdentity, UserProfile, VoucherStore},
    voucher::NewVoucherData,
};
use crate::services::conflict_manager;
use crate::services::crypto::create_user_id;
use crate::services::voucher_validation;
use crate::storage::{AuthMethod, FileStorage, StorageError};
use crate::wallet::Wallet;
use crate::wallet::instance::{ValidationFailureReason, VoucherStatus};

/// Maximum number of unconsumed wallet events retained in memory before FIFO eviction.
pub const MAX_PENDING_EVENTS: usize = 256;

impl Wallet {
    /// Helper method to create a new event and add it to the RAM buffer.
    pub fn emit_event(
        &mut self,
        event_type: crate::models::wallet_event::WalletEventType,
        local_instance_id: &str,
        voucher_id: &str,
        bff_data: crate::models::wallet_event::EventBffData,
    ) {
        if self.pending_events.len() >= MAX_PENDING_EVENTS {
            self.pending_events.remove(0);
        }
        let event = crate::models::wallet_event::WalletEvent::new(
            local_instance_id.to_string(),
            voucher_id.to_string(),
            event_type,
            bff_data,
        );
        self.pending_events.push(event);
    }

    /// Creates a brand-new, empty wallet from a mnemonic phrase.
    ///
    /// # ⚠️ CRITICAL SECURITY REQUIREMENT: `local_instance_id`
    /// The `local_instance_id` prevents users from accidentally cloning their wallet
    /// folder to another device, which would cause state forks and double-spends.
    ///
    /// **AS AN APP DEVELOPER, YOU MUST NOT STORE THIS ID IN THE WALLET DIRECTORY!**
    /// If you store the ID next to the wallet files, a user copying the folder will
    /// also copy the ID, completely bypassing the cloning protection.
    ///
    /// **Correct Usage:** Store this ID in the OS Keychain (e.g., via the `keyring` crate),
    /// or derive it deterministically from hardware (e.g., `/etc/machine-id`).
    pub fn new_from_mnemonic(
        mnemonic_phrase: &str,
        passphrase: Option<&str>,
        language: crate::services::mnemonic::MnemonicLanguage,
        local_instance_id: String,
        retain_mnemonic: bool,
    ) -> Result<(Self, UserIdentity), VoucherCoreError> {
        let (public_key, signing_key) =
            crate::services::crypto::derive_ed25519_keypair(mnemonic_phrase, passphrase, language)?;

        let user_id =
            create_user_id(&public_key).map_err(|e| VoucherCoreError::Crypto(e.to_string()))?;

        let (mnemonic_entropy, mnemonic_language) = if retain_mnemonic {
            let entropy = crate::services::mnemonic::MnemonicProcessor::to_entropy(
                mnemonic_phrase,
                language,
            )?;
            (Some(entropy), Some(language))
        } else {
            (None, None)
        };
        let has_bip39_passphrase = passphrase.is_some_and(|p| !p.is_empty());

        let identity = UserIdentity {
            signing_key,
            public_key,
            user_id: user_id.clone(),
            mnemonic_entropy,
            mnemonic_language,
            has_bip39_passphrase,
            mnemonic_retained: retain_mnemonic,
        };

        let profile = UserProfile {
            user_id,
            first_name: None,
            last_name: None,
            organization: None,
            community: None,
            address: None,
            gender: None,
            email: None,
            phone: None,
            coordinates: None,
            geo: Vec::new(),
            url: None,
            service_offer: None,
            needs: None,
            picture_url: None,
            l2_send_intents: std::collections::HashMap::new(),
            l2_checkout_purchases: std::collections::HashMap::new(),
            l2_causal_outputs: std::collections::BTreeMap::new(),
            l2_anchor_manifests: std::collections::BTreeMap::new(),
            l2_anchor_nonces: std::collections::BTreeMap::new(),
            l2_genesis_tickets: std::collections::BTreeMap::new(),
            l2_root_mig_sigs: std::collections::BTreeMap::new(),
            l2_lock_receipts: std::collections::BTreeMap::new(),
            l2_finalized_hops: std::collections::BTreeMap::new(),
            l2_hmnn_anchor_params: std::collections::BTreeMap::new(),
            l2_hmnn_commit_qcs: std::collections::BTreeMap::new(),
            l2_hmnn_rosters: std::collections::BTreeMap::new(),
        };

        let voucher_store = VoucherStore::default();
        let bundle_meta_store = BundleMetadataStore::default();
        let known_fingerprints = KnownFingerprints::default();
        let own_fingerprints = OwnFingerprints::default();
        let proof_store = ProofStore::default();
        let gossip_cache = OfflineGossipCache::default();
        let witness_proof_store = WitnessProofStore::default();

        let wallet = Wallet {
            profile,
            voucher_store,
            bundle_meta_store,
            known_fingerprints,
            own_fingerprints,
            proof_store,
            gossip_cache,
            witness_proof_store,
            local_instance_id,
            pending_events: Vec::new(),
            loaded_generation: 0,
            needs_lifecycle_persist: false,
            clock_drift_detected: false,
            last_seal_timestamp: None,
        };

        Ok((wallet, identity))
    }

    /// Loads an existing wallet from a `Storage` backend.
    /// Returns the wallet and the decrypted UserIdentity.
    pub fn load(
        storage: &FileStorage,
        auth: &AuthMethod,
        local_instance_id: String,
    ) -> Result<(Self, UserIdentity), VoucherCoreError> {
        let (profile, voucher_store, identity) = storage.load_wallet(auth)?;

        if let AuthMethod::Mnemonic(..) = auth {
            log::debug!(
                "[Wallet::load] Recovery successful! Decrypted identity with Mnemonic. User ID: {}",
                identity.user_id
            );
        }

        let bundle_meta_store = storage.load_bundle_metadata(auth)?;
        let known_fingerprints = storage.load_known_fingerprints(auth)?;
        let own_fingerprints = storage.load_own_fingerprints(auth)?;
        let proof_store = storage.load_proofs(auth)?;
        let gossip_cache = storage.load_gossip_cache(auth)?;
        let witness_proof_store = storage.load_witness_proofs(auth)?;
        let seal_record = storage.load_seal(auth)?;

        // Security check to ensure that the decrypted identity
        // matches the profile data.
        if profile.user_id != identity.user_id {
            return Err(StorageError::AuthenticationFailed.into());
        }

        let loaded_generation = storage.read_generation()?;

        let mut wallet = Wallet {
            profile,
            voucher_store,
            bundle_meta_store,
            known_fingerprints,
            own_fingerprints,
            proof_store,
            gossip_cache,
            witness_proof_store,
            local_instance_id,
            pending_events: Vec::new(),
            loaded_generation,
            needs_lifecycle_persist: false,
            clock_drift_detected: false,
            last_seal_timestamp: None,
        };

        // --- EXPIRATION SWEEP ---
        // After deserialization, but before returning: Check all vouchers
        // for expiration and generate VoucherExpired events.
        // SECURITY (AUDIT-00-WILDCARD-12): use `Voucher::is_expired` uniformly
        // so unparseable or expired vouchers are consistently marked/handled
        // (fail-closed). Previously `is_expired` treated unparseable as expired
        // while the load sweep left it Active, yielding never-expiring vouchers.
        let now = crate::services::utils::now_utc();
        let now_str = now.to_rfc3339_opts(chrono::SecondsFormat::Secs, true);

        // Sanity-check system time against existing seal to prevent clock drift from
        // irreversibly invalidating active vouchers or triggering premature cleanup.
        let mut skip_expiration_sweep = false;
        if let Some(record) = &seal_record {
            match crate::services::utils::parse_rfc3339_utc(&record.seal.payload.timestamp) {
                Ok(seal_utc) => {
                    wallet.last_seal_timestamp = Some(seal_utc);
                    if Self::is_clock_drift_at(now, seal_utc) {
                        log::warn!(
                            "System clock drift detected; skipping voucher expiration sweep and cleanup to prevent irreversible invalidation (seal ts: {}, current ts: {})",
                            record.seal.payload.timestamp,
                            now_str
                        );
                        skip_expiration_sweep = true;
                        wallet.clock_drift_detected = true;
                    }
                }
                Err(_) => {
                    log::warn!(
                        "Unparseable WalletSeal timestamp '{}'; treating as clock drift fail-closed",
                        record.seal.payload.timestamp
                    );
                    skip_expiration_sweep = true;
                    wallet.clock_drift_detected = true;
                }
            }
        }

        if !skip_expiration_sweep {
            wallet.run_expiration_sweep(&identity, now);
        }
        // --- END EXPIRATION SWEEP ---

        // --- PROTOCOL-EPOCH SWEEP (WH3-00-901) ---
        // DESIGN DECISION (documented per design-intent triage): instances
        // whose chain fails the CURRENT protocol's transaction authentication
        // (V5 t_id preimage + HMC_TX_AUTH_V5 digest — every pre-V5 legacy
        // chain fails here) are marked distinctly NON-SPENDABLE
        // (`Incomplete` + reason) instead of hard-failing the whole load.
        // Rationale: this is offline cash — bricking the entire wallet login
        // because ONE voucher was written by a legacy client would strand all
        // other funds (worst possible outcome for the offline-first model).
        // Leaving them `Active` is equally forbidden: every spend attempt
        // fails with generic validation noise while the UI reports spendable
        // value (permanent silent stranding, K1 paradox). The explicit
        // status marker keeps the affected funds visible/forensic-addressable
        // and tells the user exactly why they cannot spend them.
        //
        // Note: `verify_transaction_integrity_and_signature` short-circuits
        // Ok under the test-utils signature bypass, mirroring production
        // semantics for test setups.
        for instance in wallet.voucher_store.vouchers.values_mut() {
            if !matches!(instance.status, VoucherStatus::Active) {
                continue;
            }
            let layer2_voucher_id =
                crate::services::l2_gateway::extract_layer2_voucher_id(&instance.voucher)
                    .unwrap_or_default();
            let chain_broken = instance.voucher.transactions.iter().any(|tx| {
                crate::services::voucher_validation::verify_transaction_integrity_and_signature(
                    tx,
                    &layer2_voucher_id,
                    instance.voucher.non_redeemable_test_voucher,
                )
                .is_err()
            });
            if chain_broken {
                log::warn!(
                    "Wallet::load: voucher '{}' carries a transaction that fails \
                     current protocol authentication (legacy pre-V4 chain); marking \
                     it non-spendable instead of leaving it silently stranded as Active.",
                    instance.local_instance_id
                );
                instance.status = VoucherStatus::Incomplete {
                    reasons: vec![ValidationFailureReason::BusinessRule {
                        message: "Protocol epoch mismatch: this voucher chain was \
                                  created by a legacy (< V4) client and fails current \
                                  transaction authentication. The funds are not lost, \
                                  but this client version cannot spend them."
                            .to_string(),
                    }],
                };
                wallet.needs_lifecycle_persist = true;
            }
        }
        // --- END PROTOCOL-EPOCH SWEEP ---

        Ok((wallet, identity))
    }

    /// Writes wallet containers and advances their optimistic concurrency token.
    ///
    /// This low-level facade delegates to `FileStorage::commit_wallet_atomic`.
    /// It does not include seal/integrity updates or provide crash atomicity by
    /// itself. AppService's full mutation orchestrator provides the surrounding
    /// authenticated undo transaction and durable commit acknowledgment.
    pub fn save(
        &mut self,
        storage: &mut FileStorage,
        identity: &UserIdentity,
        auth: &AuthMethod,
    ) -> Result<(), StorageError> {
        storage.commit_wallet_atomic(self, identity, auth)?;
        storage.persist_non_sealed_tiers(auth, self)?;
        self.needs_lifecycle_persist = false;
        Ok(())
    }

    /// Sweeps `Active` <-> `Expired` voucher statuses at `now`, emitting `VoucherExpired` events
    /// and healing non-terminal `Expired` vouchers whose `valid_until` is still in the future.
    pub(crate) fn run_expiration_sweep(
        &mut self,
        identity: &UserIdentity,
        now: chrono::DateTime<chrono::Utc>,
    ) {
        let now_str = now.to_rfc3339_opts(chrono::SecondsFormat::Secs, true);
        let expired_local_ids: Vec<(String, String, crate::models::wallet_event::EventBffData)> = {
            let mut expired = Vec::new();
            for instance in self.voucher_store.vouchers.values() {
                if matches!(instance.status, VoucherStatus::Active)
                    && instance.voucher.is_expired(Some(&now_str))
                {
                    let bff_data = crate::models::wallet_event::EventBffData {
                        display_currency: crate::wallet::format_bff_name(
                            instance
                                .voucher
                                .nominal_value
                                .abbreviation
                                .as_deref()
                                .unwrap_or(&instance.voucher.nominal_value.unit),
                            instance.voucher.non_redeemable_test_voucher,
                        ),
                        amount: self
                            .resolve_last_tx_spendable_amount(identity, &instance.voucher)
                            .unwrap_or_else(|| "0".to_string()),
                        is_test_voucher: instance.voucher.non_redeemable_test_voucher,
                        counterparty_id: None,
                        counterparty_name: None,
                    };
                    expired.push((
                        instance.local_instance_id.clone(),
                        instance.voucher.voucher_id.clone(),
                        bff_data,
                    ));
                }
            }
            expired
        };

        for (local_id, voucher_id, bff_data) in expired_local_ids {
            if let Some(instance) = self.voucher_store.vouchers.get_mut(&local_id) {
                instance.status = VoucherStatus::Expired;
                self.needs_lifecycle_persist = true;
            }
            self.emit_event(
                crate::models::wallet_event::WalletEventType::VoucherExpired,
                &local_id,
                &voucher_id,
                bff_data,
            );
        }

        // #4 (Law 4): Self-heal non-terminal `Expired` vouchers if the system clock
        // returned from an earlier moderate forward jump before actual `valid_until`.
        let healed_local_ids: Vec<String> = self
            .voucher_store
            .vouchers
            .iter()
            .filter(|(_, instance)| {
                matches!(instance.status, VoucherStatus::Expired)
                    && !instance.voucher.is_expired(Some(&now_str))
                    && !instance
                        .voucher
                        .transactions
                        .last()
                        .is_some_and(|tx| matches!(tx.t_type.as_str(), "redeem" | "claim"))
            })
            .map(|(local_id, _)| local_id.clone())
            .collect();
        for local_id in healed_local_ids {
            if let Some(instance) = self.voucher_store.vouchers.get_mut(&local_id) {
                instance.status = VoucherStatus::Active;
                self.needs_lifecycle_persist = true;
            }
        }
    }

    /// Resets the password for a wallet in a `Storage` backend.
    pub fn reset_password(
        storage: &mut FileStorage,
        identity: &UserIdentity,
        new_password: &str,
    ) -> Result<(), StorageError> {
        storage.reset_password(identity, new_password)
    }

    /// Creates a brand-new voucher and adds it directly to the wallet.
    ///
    /// This method orchestrates the creation of a new voucher based on
    /// a standard, signs it with the creator's identity, and stores
    /// it immediately in the `VoucherStore` with `Active` status.
    ///
    /// # Arguments
    /// * `identity` - The identity of the creator, containing the signing key.
    /// * `verified_standard` - The rules and templates of the voucher standard.
    /// * `standard_hash` - The hash of the standard.
    /// * `data` - Specific data for the new voucher (e.g. amount).
    ///
    /// # Returns
    /// A `Result` containing the fully created `Voucher` on success.
    pub fn create_new_voucher(
        &mut self,
        identity: &UserIdentity,
        // The signature is expanded to preserve the verified data
        verified_standard: &VoucherStandardDefinition,
        standard_hash: &str,
        data: NewVoucherData,
    ) -> Result<crate::models::voucher::Voucher, VoucherCoreError> {
        let new_voucher = crate::models::voucher::Voucher::create(
            identity,
            verified_standard,
            standard_hash,
            data,
        )?;

        // CORRECT STATE MANAGEMENT LOGIC:
        // 1. Calculate the correct local ID based on the `init` transaction.
        let local_id = Self::calculate_local_instance_id(&new_voucher, &identity.user_id)?;

        // 2. Determine the initial status through immediate validation.
        let initial_status = match voucher_validation::validate_voucher_against_standard(
            &new_voucher,
            verified_standard,
        ) {
            Ok(_) => VoucherStatus::Active,

            // Case 1: Missing signatures (Incomplete)
            Err(VoucherCoreError::Validation(
                ref validation_err @ ValidationError::CountOutOfBounds { found, min, .. },
            )) if found < (min as usize) => VoucherStatus::Incomplete {
                reasons: vec![ValidationFailureReason::RequiredSignatureMissing {
                    role_description: validation_err.to_string(),
                }],
            },

            // Case 2: Business rules violated (Incomplete)
            Err(VoucherCoreError::Validation(ValidationError::BusinessRuleViolated(msg))) => {
                VoucherStatus::Incomplete {
                    reasons: vec![ValidationFailureReason::BusinessRule { message: msg }],
                }
            }
            // Any other validation error during creation is a fatal error.
            Err(e) => return Err(e),
        };

        // The genesis author signs a separate L2 output descriptor. Genesis
        // remains solely a Root Anchor; the L1 voucher and SST stay byte-stable.
        let nonce = crate::services::crypto::decode_bs58_fixed::<16>(
            &new_voucher.voucher_nonce,
            "voucher_nonce",
        )?;
        let (key, _) = crate::services::crypto::derive_ephemeral_key_pair(
            &identity.signing_key,
            &nonce,
            "genesis",
        )?;
        let proof = crate::services::l2_causality::create_output_proof(&new_voucher, &key)?;
        let init_t_id = new_voucher.transactions[0].t_id.clone();
        self.profile
            .l2_causal_outputs
            .insert(init_t_id.clone(), proof);

        if let Some(anchor_id) = new_voucher.layer2_anchor {
            // #18: Whenever the voucher's AnchorManifest is registered locally, verify its
            // migration chain and retention coverage immediately upon voucher creation.
            let resolved_manifest =
                self.resolve_and_verify_voucher_manifest(&new_voucher, None, false)?;
            let anchor_hex = hex::encode(anchor_id);
            if let (Some(nonce_hex), Some(manifest)) = (
                self.profile.l2_anchor_nonces.get(&anchor_hex),
                resolved_manifest.as_ref(),
            ) {
                if let Ok(nonce_bytes) = hex::decode(nonce_hex) {
                    let mig_sk = crate::services::l2_gateway::derive_anchor_root_signing_key(
                        identity,
                        &nonce_bytes,
                    )?;
                    if mig_sk.verifying_key().to_bytes() == manifest.creator_root_pub {
                        let ds_tag = crate::services::crypto::decode_bs58_fixed::<32>(
                            &init_t_id,
                            "init.t_id",
                        )?;
                        let root_slot = humoco_proto::derive_slot(&anchor_id, &ds_tag);
                        let gen_pub = crate::services::crypto::decode_bs58_fixed::<32>(
                            new_voucher.transactions[0]
                                .sender_ephemeral_pub
                                .as_deref()
                                .unwrap_or(""),
                            "init.sender_ephemeral_pub",
                        )?;
                        let root_sig = crate::services::l2_gateway::sign_root_mig_auth(
                            &mig_sk, &anchor_id, &root_slot, &gen_pub,
                        );
                        self.profile
                            .l2_root_mig_sigs
                            .insert(init_t_id, hex::encode(root_sig));
                    }
                }
            }
        }

        // 3. Add the instance with the correct ID and status.
        self.add_voucher_instance(local_id.clone(), new_voucher.clone(), initial_status);

        // 4. Generate event for the UI history.
        let bff_data = crate::models::wallet_event::EventBffData {
            display_currency: crate::wallet::format_bff_name(
                new_voucher
                    .nominal_value
                    .abbreviation
                    .as_deref()
                    .unwrap_or(&new_voucher.nominal_value.unit),
                new_voucher.non_redeemable_test_voucher,
            ),
            amount: new_voucher.nominal_value.amount.clone(),
            is_test_voucher: new_voucher.non_redeemable_test_voucher,
            counterparty_id: None,
            counterparty_name: None,
        };
        self.emit_event(
            crate::models::wallet_event::WalletEventType::VoucherCreated,
            &local_id,
            &new_voucher.voucher_id,
            bff_data,
        );

        // 5. Persist the genesis init fingerprint incrementally without rebuilding the whole store.
        if let Some(init_tx) = new_voucher.transactions.first() {
            let fp = conflict_manager::create_fingerprint_for_transaction(init_tx, &new_voucher)?;
            let own_bucket = self
                .own_fingerprints
                .history
                .entry(fp.ds_tag.clone())
                .or_default();
            if !own_bucket
                .iter()
                .any(|e| conflict_manager::same_spend_evidence(e, &fp))
            {
                own_bucket.push(fp.clone());
            }
            conflict_manager::sort_and_dedup_fingerprints(own_bucket);

            let local_bucket = self
                .known_fingerprints
                .local_history
                .entry(fp.ds_tag.clone())
                .or_default();
            if !local_bucket
                .iter()
                .any(|e| conflict_manager::same_spend_evidence(e, &fp))
            {
                local_bucket.push(fp);
            }
            conflict_manager::sort_and_dedup_fingerprints(local_bucket);
        }

        Ok(new_voucher)
    }

    /// Deletes an unused own voucher (draft, active, or expired) from the wallet.
    ///
    /// This operation is only permitted if:
    /// - The voucher exists in `voucher_store.vouchers`.
    /// - The voucher status is `Incomplete`, `Active`, or `Expired`.
    /// - Only the `init` transaction exists (`transactions.len() == 1`).
    /// - The requesting `user_id` matches the voucher creator ID.
    /// - No unresolved L2 send intent references this instance or its `init` transaction.
    pub fn delete_incomplete_voucher(
        &mut self,
        local_instance_id: &str,
        user_id: &str,
    ) -> Result<(), VoucherCoreError> {
        let instance = match self.voucher_store.vouchers.get(local_instance_id) {
            Some(inst) => inst,
            None => {
                return Err(VoucherCoreError::Validation(
                    ValidationError::InvalidTransaction(
                        "Cannot delete circulating, endorsed, quarantined, or foreign voucher"
                            .into(),
                    ),
                ));
            }
        };

        // #7: Permit creator cleanup for unspent single-`init` vouchers even if already `Active`
        // (e.g., if an unsolicited signature flipped an unused draft from Incomplete -> Active)
        // or `Expired` (never circulated, safe for the creator to remove).
        let is_deletable_status = matches!(
            instance.status,
            VoucherStatus::Incomplete { .. } | VoucherStatus::Active | VoucherStatus::Expired
        );
        let has_single_init = instance.voucher.transactions.len() == 1
            && instance
                .voucher
                .transactions
                .first()
                .is_some_and(|tx| tx.t_type == "init");
        let is_creator = instance.voucher.creator_profile.id.as_deref() == Some(user_id);

        if !is_deletable_status || !has_single_init || !is_creator {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(
                    "Cannot delete circulating, endorsed, quarantined, or foreign voucher".into(),
                ),
            ));
        }

        let init_t_id_ref = instance
            .voucher
            .transactions
            .first()
            .map(|tx| tx.t_id.as_str());
        let has_unresolved_l2_intent = self.profile.l2_send_intents.values().any(|intent| {
            intent.terminal_resolution.is_none()
                && (intent.local_instance_id == local_instance_id
                    || intent.created_change_local_id.as_deref() == Some(local_instance_id)
                    || init_t_id_ref.is_some_and(|tid| {
                        intent
                            .entries
                            .iter()
                            .any(|e| bs58::encode(e.child_lock).into_string() == tid)
                    }))
        });
        if has_unresolved_l2_intent {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(
                    "Cannot delete voucher referenced by an unresolved L2 send intent".into(),
                ),
            ));
        }

        let init_cleanup_info = instance.voucher.transactions.first().map(|tx| {
            let ds = crate::services::crypto::get_ds_tag(
                &tx.prev_hash,
                tx.sender_ephemeral_pub.as_deref().unwrap_or(""),
            )
            .ok();
            (tx.t_id.clone(), ds)
        });

        self.voucher_store.vouchers.remove(local_instance_id);
        if let Some((init_t_id, init_ds_tag)) = init_cleanup_info {
            self.profile.l2_causal_outputs.remove(&init_t_id);
            self.profile.l2_root_mig_sigs.remove(&init_t_id);
            if let Some(ds_tag) = init_ds_tag {
                if let Some(bucket) = self.own_fingerprints.history.get_mut(&ds_tag) {
                    bucket.retain(|fp| fp.t_id != init_t_id);
                    if bucket.is_empty() {
                        self.own_fingerprints.history.remove(&ds_tag);
                    }
                }
                if let Some(bucket) = self.known_fingerprints.local_history.get_mut(&ds_tag) {
                    bucket.retain(|fp| fp.t_id != init_t_id);
                    if bucket.is_empty() {
                        self.known_fingerprints.local_history.remove(&ds_tag);
                    }
                }
            }
        }
        self.scan_and_rebuild_fingerprints()?;
        Ok(())
    }
}
