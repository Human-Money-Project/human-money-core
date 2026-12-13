use crate::error::{ValidationError, VoucherCoreError};
use crate::models::profile::UserIdentity;
use crate::models::secure_container::{ContainerConfig, PayloadType, SecureContainer};
use crate::models::signature::DetachedSignature;
use crate::models::voucher::Voucher;
use crate::services::utils::to_canonical_json;
use crate::wallet::Wallet;
use crate::wallet::instance::VoucherStatus;

/// Controls whether detached signatures may attach new signatures to already `Active` or
/// `Endorsed` vouchers (`#8` / Law 4).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignatureAttachPolicy {
    /// Explicit user-initiated manual import: allows optional additional signatures on
    /// uncirculated (`transactions.len() == 1`) `Active` creator vouchers (plus `Incomplete`
    /// and `Endorsed`), subject to future-time, `valid_until`, and standard signature bounds.
    ManualImport,
    /// Unattended background inbox polling: strictly allows NEW signatures ONLY on
    /// `VoucherStatus::Incomplete`. Late `GenesisTicket` delivery for an already-attached
    /// signature remains allowed regardless of status.
    BackgroundInboxOnlyIncomplete,
}

impl Wallet {
    /// Creates a `SecureContainer` to send a voucher for signing.
    ///
    /// Creates an encrypted `SecureContainer` (`PayloadType::VoucherForSigning`) carrying
    /// a canonical [`SigningRequestBundle`] with the voucher and, for anchored vouchers
    /// (`layer2_anchor.is_some()`), the verified local `AnchorManifest` and optional opaque
    /// `anchor_delegations_json` sidecar.
    ///
    /// This function does not modify wallet state. It only serves to package a request.
    ///
    /// # Arguments
    /// * `identity` - The identity of the requesting voucher owner.
    /// * `local_instance_id` - The ID of the voucher in the local `voucher_store`.
    /// * `config` - The encryption configuration (TargetDid, Password, or Cleartext).
    /// * `anchor_delegations_json` - Optional opaque JSON array of signed server delegations
    ///   (must be `None`/empty for `N=0` unanchored vouchers and `<= 65_536` bytes).
    ///
    /// # Returns
    /// The serialized bytes of the `SecureContainer`.
    pub fn create_signing_request(
        &self,
        identity: &UserIdentity,
        local_instance_id: &str,
        config: ContainerConfig,
        anchor_delegations_json: Option<&str>,
    ) -> Result<Vec<u8>, VoucherCoreError> {
        let instance = self.voucher_store.vouchers.get(local_instance_id).ok_or(
            VoucherCoreError::VoucherNotFound(local_instance_id.to_string()),
        )?;

        // BUGFIX: Add missing status check. A signature request is
        // only meaningful for active or incomplete vouchers.
        if !matches!(
            instance.status,
            VoucherStatus::Active | VoucherStatus::Incomplete { .. }
        ) {
            return Err(VoucherCoreError::VoucherNotActive(instance.status.clone()));
        }
        crate::services::voucher_validation::verify_signing_request_voucher_integrity(
            &instance.voucher,
        )?;

        let delegations =
            crate::models::signature::normalize_anchor_delegations_json(anchor_delegations_json)?;

        let (anchor_manifest, anchor_delegations_json) = match instance.voucher.layer2_anchor {
            None => {
                if delegations.is_some() {
                    return Err(VoucherCoreError::Validation(
                        ValidationError::InvalidTransaction(
                            "Cannot attach anchor_delegations_json to an unanchored (N=0) voucher"
                                .to_string(),
                        ),
                    ));
                }
                (None, None)
            }
            Some(_) => {
                let manifest =
                    self.resolve_and_verify_voucher_manifest(&instance.voucher, None, false)?;
                (manifest, delegations)
            }
        };

        let mut bundle = crate::models::signature::SigningRequestBundle {
            voucher: instance.voucher.clone(),
            anchor_manifest,
            anchor_delegations_json,
        };
        bundle.validate_and_normalize()?;

        let payload = to_canonical_json(&bundle)?;
        if payload.len() > crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Signing request payload exceeds maximum size ({} > {} bytes)",
                    payload.len(),
                    crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
                )),
            ));
        }

        let container = SecureContainer::seal(
            identity,
            &config,
            payload.as_bytes(),
            PayloadType::VoucherForSigning,
        )?;
        let container_bytes = serde_json::to_vec(&container)?;
        if container_bytes.len() > crate::services::bundle_processor::MAX_CONTAINER_BYTES {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Signing request container exceeds maximum size ({} > {} bytes)",
                    container_bytes.len(),
                    crate::services::bundle_processor::MAX_CONTAINER_BYTES
                )),
            ));
        }

        Ok(container_bytes)
    }

    /// Creates a `DetachedSignature` for a voucher and packages it in a
    /// `SecureContainer` for return transmission.
    ///
    /// # Arguments
    /// * `identity` - The identity of the signer.
    /// * `voucher_to_sign` - The voucher to be signed (validated by client).
    /// * `signature_data` - Signature metadata prepared by the client.
    /// * `signer_details` - Optional caller-selected `PublicProfile` fields to embed.
    /// * `config` - The encryption configuration (TargetDid, Password, or Cleartext).
    ///
    /// # Returns
    /// The serialized bytes of the `SecureContainer` containing the signature.
    pub fn create_detached_signature_response(
        &self,
        identity: &UserIdentity,
        voucher_to_sign: &Voucher,
        standard: &crate::models::voucher_standard_definition::VoucherStandardDefinition,
        signature_data: DetachedSignature,
        signer_details: Option<crate::models::profile::PublicProfile>,
        config: ContainerConfig,
    ) -> Result<Vec<u8>, VoucherCoreError> {
        let (bytes, _) = self.create_detached_signature_response_inner(
            identity,
            voucher_to_sign,
            standard,
            signature_data,
            signer_details,
            config,
            None,
        )?;
        Ok(bytes)
    }

    /// Validates attached `GenesisTicket`s for a `DetachedSignature` against the
    /// voucher's optional Layer-2 `anchor_id` and `root_slot`.
    pub(crate) fn validate_detached_genesis_tickets(
        tickets: &[humoco_proto::GenesisTicket],
        layer2_anchor: Option<[u8; 32]>,
        init_t_id: &str,
    ) -> Result<(), VoucherCoreError> {
        if tickets.is_empty() {
            return Ok(());
        }
        crate::models::signature::validate_ticket_committee_bounds(tickets)?;
        let Some(anchor_id) = layer2_anchor else {
            return Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(
                    "Cannot attach GenesisTickets to an unanchored (N=0) voucher".into(),
                ),
            ));
        };
        let ds = crate::services::crypto::decode_bs58_fixed::<32>(init_t_id, "init.t_id")?;
        let expected_root_slot = humoco_proto::derive_slot(&anchor_id, &ds);
        for ticket in tickets {
            if ticket.anchor_id != anchor_id {
                return Err(VoucherCoreError::Validation(
                    ValidationError::SecurityViolation(
                        "DetachedSignature GenesisTicket anchor_id mismatches voucher".into(),
                    ),
                ));
            }
            if ticket.bound_root_slot != Some(expected_root_slot) {
                return Err(VoucherCoreError::Validation(
                    ValidationError::SecurityViolation(
                        "DetachedSignature GenesisTicket must bind strictly to voucher root_slot"
                            .into(),
                    ),
                ));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn create_detached_signature_response_inner(
        &self,
        identity: &UserIdentity,
        voucher_to_sign: &Voucher,
        standard: &crate::models::voucher_standard_definition::VoucherStandardDefinition,
        signature_data: DetachedSignature,
        signer_details: Option<crate::models::profile::PublicProfile>,
        config: ContainerConfig,
        existing_sig: Option<crate::models::voucher::VoucherSignature>,
    ) -> Result<(Vec<u8>, crate::models::voucher::VoucherSignature), VoucherCoreError> {
        self.assert_not_known_offender(&identity.user_id)?;
        if let Some(creator_id) = voucher_to_sign.creator_profile.id.as_deref() {
            self.assert_not_known_offender(creator_id)?;
        }
        crate::services::voucher_validation::validate_voucher_draft_against_standard(
            voucher_to_sign,
            standard,
        )?;
        if !standard
            .immutable
            .issuance
            .allowed_signature_roles
            .iter()
            .any(|allowed| allowed == &signature_data.signature.role)
        {
            return Err(VoucherCoreError::Validation(
                ValidationError::DisallowedSignatureRole {
                    role: signature_data.signature.role.clone(),
                },
            ));
        }
        if existing_sig.is_none() {
            let additional_sig_count = voucher_to_sign
                .signatures
                .iter()
                .filter(|s| s.role != "creator")
                .count();
            let max_sigs = *standard
                .immutable
                .issuance
                .additional_signatures_range
                .get(1)
                .unwrap_or(&0);
            if additional_sig_count >= max_sigs as usize {
                return Err(VoucherCoreError::Validation(
                    ValidationError::CountOutOfBounds {
                        field: "additional_signatures".to_string(),
                        min: *standard
                            .immutable
                            .issuance
                            .additional_signatures_range
                            .first()
                            .unwrap_or(&0),
                        max: max_sigs,
                        found: additional_sig_count + 1,
                    },
                ));
            }
        }
        if voucher_to_sign.is_to_creator(&identity.user_id) {
            return Err(ValidationError::DuplicateIdentityDetected {
                signer_id: identity.user_id.clone(),
            }
            .into());
        }

        // Normalize caller-selected profile details (clears redundant id, drops empty payloads).
        let details =
            signer_details.and_then(crate::models::profile::PublicProfile::normalize_for_signature);

        // HMC-SEC-06-04: The voucher originates from an external signing
        // request. Indexing `transactions[0]` directly on unvalidated remote
        // input is a remotely reachable panic that aborts the host process.
        let init_t_id = &voucher_to_sign
            .transactions
            .first()
            .ok_or_else(|| VoucherCoreError::Validation(ValidationError::VoucherHasNoTransactions))?
            .t_id;

        Self::validate_detached_genesis_tickets(
            &signature_data.genesis_tickets,
            voucher_to_sign.layer2_anchor,
            init_t_id,
        )?;

        let signed_signature = if let Some(reused) = existing_sig {
            let detached =
                DetachedSignature::new(reused).with_genesis_tickets(signature_data.genesis_tickets);
            detached.validate(init_t_id)?;
            detached
        } else {
            signature_data.complete_and_sign_with_bounds(
                identity,
                details,
                &voucher_to_sign.voucher_id,
                init_t_id,
                &voucher_to_sign.creation_date,
                &voucher_to_sign.valid_until,
            )?
        };

        let payload = to_canonical_json(&signed_signature)?;
        if payload.len() > crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Detached signature payload exceeds maximum size ({} > {} bytes)",
                    payload.len(),
                    crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
                )),
            ));
        }

        let container = SecureContainer::seal(
            identity,
            &config,
            payload.as_bytes(),
            PayloadType::DetachedSignature,
        )?;
        let container_bytes = serde_json::to_vec(&container)?;
        if container_bytes.len() > crate::services::bundle_processor::MAX_CONTAINER_BYTES {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Detached signature container exceeds maximum size ({} > {} bytes)",
                    container_bytes.len(),
                    crate::services::bundle_processor::MAX_CONTAINER_BYTES
                )),
            ));
        }

        Ok((container_bytes, signed_signature.into_inner()))
    }

    /// Processes a `SecureContainer` containing a `DetachedSignature`
    /// and attaches it to the corresponding local voucher.
    ///
    /// # Arguments
    /// * `identity` - The identity of the recipient.
    /// * `container_bytes` - The received container data.
    /// * `password` - Optional password for symmetric encryption.
    ///
    /// # Returns
    /// A `Result` containing the updated instance ID on success.
    pub fn process_and_attach_signature(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        password: Option<&str>,
    ) -> Result<String, VoucherCoreError> {
        self.process_and_attach_signature_with_policy(
            identity,
            container_bytes,
            password,
            SignatureAttachPolicy::ManualImport,
        )
    }

    /// Processes a `SecureContainer` containing a `DetachedSignature` and attaches it
    /// to the corresponding local voucher under the specified [`SignatureAttachPolicy`] (`#8`).
    pub fn process_and_attach_signature_with_policy(
        &mut self,
        identity: &UserIdentity,
        container_bytes: &[u8],
        password: Option<&str>,
        policy: SignatureAttachPolicy,
    ) -> Result<String, VoucherCoreError> {
        let container = SecureContainer::from_json_bytes(container_bytes)?;
        let payload = container.open(Some(identity), password)?;
        if payload.len() > crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(format!(
                    "Detached signature payload exceeds maximum size ({} > {} bytes)",
                    payload.len(),
                    crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES
                )),
            ));
        }

        // HMSEC-SA06-09: Rebind the integrity id `i` to the received bytes
        // before acting on the payload. Placed AFTER decryption so AEAD
        // authentication errors keep precedence (established error contract);
        // for validly encrypted containers this is the gate that rejects
        // stolen `(i, signature)` pairs and mutated AEAD-exempt envelope
        // fields (`unprotected`, `salt`, `et`, `c`).
        container.verify_integrity()?;

        if !matches!(container.c, PayloadType::DetachedSignature) {
            return Err(VoucherCoreError::InvalidPayloadType);
        }

        let signature: DetachedSignature = serde_json::from_slice(&payload)?;
        let signature_obj_inner = signature.inner();

        // P2-OP-05: Symmetric with open_voucher_signing_request — DetachedSignature envelopes
        // must carry a valid outer SecureContainer.signature signed by signer_id.
        if container.signature.is_empty() {
            return Err(VoucherCoreError::Validation(
                ValidationError::InvalidContainerSignature,
            ));
        }
        container.verify_container_signature(&signature_obj_inner.signer_id)?;
        self.assert_not_known_offender(&signature_obj_inner.signer_id)?;

        // SECURITY (AUDIT-00-WILDCARD-21): voucher_id alone is NOT a unique
        // instance key — after a split the same voucher_id exists twice
        // (Archived change copy + Incomplete/Active spend copy) under different
        // local_instance_ids. HashMap iteration order is randomized, so
        // deterministically select and guard the receiving candidate BEFORE
        // reading `transactions[0]` and validating `init_t_id`.
        let (target_local_id, voucher_layer2_anchor, init_t_id) = {
            let mut candidates: Vec<&mut crate::wallet::instance::VoucherInstance> = self
                .voucher_store
                .vouchers
                .values_mut()
                .filter(|instance| instance.voucher.voucher_id == signature_obj_inner.voucher_id)
                .collect();
            if candidates.is_empty() {
                return Err(VoucherCoreError::VoucherNotFound(format!(
                    "No voucher found matching signature's voucher_id: {}",
                    signature_obj_inner.voucher_id
                )));
            }
            // Sort by status priority: Incomplete (0) < Active (1) < Endorsed (2) < others (3)
            // then by local_instance_id for determinism.
            candidates.sort_by(|a, b| {
                let prio = |s: &VoucherStatus| match s {
                    VoucherStatus::Incomplete { .. } => 0,
                    VoucherStatus::Active => 1,
                    VoucherStatus::Endorsed { .. } => 2,
                    _ => 3,
                };
                prio(&a.status)
                    .cmp(&prio(&b.status))
                    .then_with(|| a.local_instance_id.cmp(&b.local_instance_id))
            });
            let best = candidates.into_iter().next().unwrap();
            if !matches!(
                best.status,
                VoucherStatus::Incomplete { .. }
                    | VoucherStatus::Active
                    | VoucherStatus::Endorsed { .. }
            ) {
                return Err(VoucherCoreError::VoucherNotActive(best.status.clone()));
            }
            if best.voucher.transactions.len() > 1 {
                return Err(VoucherCoreError::VoucherAlreadyInCirculation);
            }
            if matches!(best.status, VoucherStatus::Active)
                && !best.voucher.is_to_creator(&identity.user_id)
            {
                return Err(VoucherCoreError::NotTheCreator);
            }
            // HMC-SEC-06-04: Graceful error instead of an index panic if the
            // stored voucher has an empty transaction chain.
            let init_t_id = best
                .voucher
                .transactions
                .first()
                .ok_or_else(|| {
                    VoucherCoreError::Validation(ValidationError::VoucherHasNoTransactions)
                })?
                .t_id
                .clone();
            signature.validate(&init_t_id)?;

            // #15: Reject creator self-signatures attached as detached non-creator signatures.
            if best.voucher.is_to_creator(&signature_obj_inner.signer_id) {
                return Err(VoucherCoreError::Validation(
                    ValidationError::DuplicateIdentityDetected {
                        signer_id: signature_obj_inner.signer_id.clone(),
                    },
                ));
            }

            // #8 + #15 (Law 4): Detached signatures must satisfy
            // `voucher.creation_date <= signature_time <= voucher.valid_until`.
            let sig_dt =
                crate::services::utils::parse_rfc3339_utc(&signature_obj_inner.signature_time)
                    .map_err(|_| {
                        VoucherCoreError::Validation(ValidationError::InvalidDateLogic {
                            creation: signature_obj_inner.signature_time.clone(),
                            valid_until: best.voucher.valid_until.clone(),
                        })
                    })?;
            let creation_dt = crate::services::utils::parse_rfc3339_utc(
                &best.voucher.creation_date,
            )
            .map_err(|_| {
                VoucherCoreError::Validation(ValidationError::InvalidDateLogic {
                    creation: best.voucher.creation_date.clone(),
                    valid_until: best.voucher.valid_until.clone(),
                })
            })?;
            if sig_dt < creation_dt {
                return Err(VoucherCoreError::Validation(
                    ValidationError::InvalidTimeOrder {
                        entity: "VoucherSignature".to_string(),
                        id: signature_obj_inner.signature_id.clone(),
                        time1: best.voucher.creation_date.clone(),
                        time2: signature_obj_inner.signature_time.clone(),
                    },
                ));
            }
            let valid_until_dt = crate::services::utils::parse_rfc3339_utc(
                &best.voucher.valid_until,
            )
            .map_err(|_| {
                VoucherCoreError::Validation(ValidationError::InvalidDateLogic {
                    creation: signature_obj_inner.signature_time.clone(),
                    valid_until: best.voucher.valid_until.clone(),
                })
            })?;
            if sig_dt > valid_until_dt {
                return Err(VoucherCoreError::Validation(
                    ValidationError::InvalidDateLogic {
                        creation: signature_obj_inner.signature_time.clone(),
                        valid_until: best.voucher.valid_until.clone(),
                    },
                ));
            }
            if best.voucher.is_expired(None) {
                return Err(VoucherCoreError::VoucherNotActive(VoucherStatus::Expired));
            }
            (
                best.local_instance_id.clone(),
                best.voucher.layer2_anchor,
                init_t_id,
            )
        };

        let mut incoming_tickets = signature.genesis_tickets.clone();
        if !incoming_tickets.is_empty() {
            Self::validate_detached_genesis_tickets(
                &incoming_tickets,
                voucher_layer2_anchor,
                &init_t_id,
            )?;
            let anchor_id = voucher_layer2_anchor.ok_or_else(|| {
                VoucherCoreError::Validation(ValidationError::SecurityViolation(
                    "Cannot attach GenesisTickets to an unanchored (N=0) voucher".into(),
                ))
            })?;
            let anchor_hex = hex::encode(anchor_id);
            let manifest_opt = self.profile.l2_anchor_manifests.get(&anchor_hex);
            let committee_opt = manifest_opt.and_then(|m| m.committee().ok());

            for ticket in &incoming_tickets {
                if manifest_opt.is_some() {
                    let in_committee = committee_opt
                        .as_ref()
                        .is_some_and(|c| c.members.contains(&ticket.lock_pub));
                    if !in_committee {
                        return Err(VoucherCoreError::Validation(
                            ValidationError::SecurityViolation(
                                "DetachedSignature GenesisTicket lock_pub is not in voucher committee"
                                    .into(),
                            ),
                        ));
                    }
                }
            }
            if let Some(manifest) = manifest_opt
                && manifest.verify_anchor_id(&anchor_id).is_ok()
            {
                let ds = crate::services::crypto::decode_bs58_fixed::<32>(&init_t_id, "init.t_id")?;
                let root_slot = humoco_proto::derive_slot(&anchor_id, &ds);
                incoming_tickets.retain(|ticket| {
                    crate::services::l2_gateway::is_valid_genesis_ticket_for_manifest_and_slots(
                        ticket,
                        &anchor_id,
                        manifest,
                        &[root_slot],
                    )
                });
            } else {
                // Offline L1 fallback: without a verified local AnchorManifest, never persist
                // unverified GenesisTickets into profile.enc while still attaching the L1 signature.
                incoming_tickets.clear();
            }
        }

        let signature_obj = signature.into_inner();
        let target_instance = self
            .voucher_store
            .vouchers
            .get_mut(&target_local_id)
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(target_local_id.clone()))?;

        let already_attached = target_instance
            .voucher
            .signatures
            .iter()
            .any(|sig| sig.signature_id == signature_obj.signature_id);

        if already_attached {
            if incoming_tickets.is_empty() {
                return Err(VoucherCoreError::MismatchedSignatureData(format!(
                    "Signature {} already attached to voucher {} [LOCAL_ID:{}]",
                    signature_obj.signature_id,
                    signature_obj.voucher_id,
                    target_instance.local_instance_id
                )));
            }
        } else {
            // #15: Reject duplicate non-creator signer on the same voucher in public L1 API.
            if target_instance
                .voucher
                .signatures
                .iter()
                .any(|sig| sig.signer_id == signature_obj.signer_id)
            {
                return Err(VoucherCoreError::Validation(
                    ValidationError::DuplicateIdentityDetected {
                        signer_id: signature_obj.signer_id,
                    },
                ));
            }
            // #8 (Law 4): Unattended background inbox polling must never attach a NEW signature
            // to an already `Active` or `Endorsed` voucher (late GenesisTicket delivery for an
            // already-attached signature is handled by the branch above).
            // DESIGN INTENT (#7): `Incomplete` drafts intentionally continue accepting background
            // signatures because offline QR signing requests do not pre-bind target signer DIDs;
            // unsolicited hijacking is neutralized because the creator can always remove unwanted
            // signatures or delete an unspent single-`init` voucher even after it turns `Active`.
            if policy == SignatureAttachPolicy::BackgroundInboxOnlyIncomplete
                && !matches!(target_instance.status, VoucherStatus::Incomplete { .. })
            {
                return Err(VoucherCoreError::VoucherNotActive(
                    target_instance.status.clone(),
                ));
            }
            target_instance.voucher.signatures.push(signature_obj);
        }

        if let Some(anchor_id) = voucher_layer2_anchor
            && !incoming_tickets.is_empty()
        {
            let anchor_hex = hex::encode(anchor_id);
            let stored = self
                .profile
                .l2_genesis_tickets
                .entry(anchor_hex)
                .or_default();
            for ticket in incoming_tickets {
                if let Some(existing) = stored.iter_mut().find(|e| {
                    e.anchor_id == ticket.anchor_id
                        && e.lock_pub == ticket.lock_pub
                        && e.bound_root_slot == ticket.bound_root_slot
                }) {
                    if ticket.issued_at >= existing.issued_at {
                        *existing = ticket;
                    }
                } else {
                    stored.push(ticket);
                }
            }
        }

        Ok(target_local_id)
    }

    /// Removes an additional signature (e.g. from guarantors or witnesses) from a voucher.
    ///
    /// This operation may only be performed by the voucher creator and only
    /// while the voucher is not yet in circulation (only one init transaction present).
    ///
    /// # Arguments
    /// * `identity` - The identity of the requesting user (must be the creator).
    /// * `local_instance_id` - The ID of the voucher in the local `voucher_store`.
    /// * `signature_id` - The ID of the signature to be removed.
    ///
    /// # Returns
    /// A `Result` returning `Ok(())` on success.
    ///
    /// # Errors
    /// * `VoucherNotFound` - The voucher was not found.
    /// * `SignatureRemovalRequiresIncomplete` - Removal only allowed in 'Incomplete' or uncirculated creator 'Active' status (#7).
    /// * `NotTheCreator` - The requesting identity is not the voucher creator.
    /// * `VoucherAlreadyInCirculation` - The voucher already has more than one transaction (is in circulation).
    /// * `CannotRemoveCreatorSignature` - An attempt was made to remove the creator's core signature.
    pub fn remove_signature(
        &mut self,
        identity: &UserIdentity,
        local_instance_id: &str,
        signature_id: &str,
    ) -> Result<(), VoucherCoreError> {
        self.remove_signature_preserving_status(identity, local_instance_id, signature_id)?;

        // 6. Status re-evaluation: Removing a signature from an Active unspent voucher conservatively
        // marks it Incomplete (full standard revalidation happens in AppService::remove_voucher_signature).
        if let Some(instance) = self.voucher_store.vouchers.get_mut(local_instance_id)
            && matches!(instance.status, VoucherStatus::Active)
        {
            instance.status = VoucherStatus::Incomplete {
                reasons: vec![
                    crate::wallet::instance::ValidationFailureReason::BusinessRule {
                        message: "Signature removed; standard revalidation required".to_string(),
                    },
                ],
            };
        }

        Ok(())
    }

    pub(crate) fn remove_signature_preserving_status(
        &mut self,
        identity: &UserIdentity,
        local_instance_id: &str,
        signature_id: &str,
    ) -> Result<(), VoucherCoreError> {
        let instance = self
            .voucher_store
            .vouchers
            .get_mut(local_instance_id)
            .ok_or_else(|| VoucherCoreError::VoucherNotFound(local_instance_id.to_string()))?;

        // 1. Status check: Incomplete or unspent creator Active allowed (#7)
        if !matches!(
            instance.status,
            VoucherStatus::Incomplete { .. } | VoucherStatus::Active
        ) {
            return Err(VoucherCoreError::SignatureRemovalRequiresIncomplete(
                instance.status.clone(),
            ));
        }

        // 2. History check: Only one init transaction allowed
        if instance.voucher.transactions.len() != 1 {
            return Err(VoucherCoreError::VoucherAlreadyInCirculation);
        }
        let first_transaction = &instance.voucher.transactions[0];
        if first_transaction.t_type != "init" {
            return Err(VoucherCoreError::VoucherAlreadyInCirculation);
        }

        // 3. Identity check: Only the creator may remove signatures
        let creator_id = instance
            .voucher
            .creator_profile
            .id
            .as_ref()
            .ok_or_else(|| crate::Error::Wallet(crate::error::WalletError::MissingCreatorId))?;
        let is_creator = match (
            crate::services::crypto::ValidatedUserId::parse_exact(&identity.user_id),
            crate::services::crypto::ValidatedUserId::parse_exact(creator_id),
        ) {
            (Ok(vi), Ok(vc)) => vi.as_str() == vc.as_str(),
            _ => false,
        };
        if !is_creator {
            return Err(VoucherCoreError::NotTheCreator);
        }

        // 4. Role check: Find signature and check if it is allowed to be removed
        let signature_to_remove = instance
            .voucher
            .signatures
            .iter()
            .find(|sig| sig.signature_id == signature_id)
            .ok_or_else(|| {
                crate::Error::Wallet(crate::error::WalletError::SignatureNotFound {
                    signature_id: signature_id.to_string(),
                })
            })?;

        if signature_to_remove.role == "creator" {
            return Err(VoucherCoreError::CannotRemoveCreatorSignature);
        }
        // #1b: L2 committee co-signer seats and L1 liability are anchored together in `layer2_anchor`.
        // Removing a guarantor from an already activated (`Active`+) voucher decouples L1 liability from
        // the frozen L2 committee without invalidating `voucher_id`, while uncirculated `Incomplete`
        // drafts still permit guarantor swaps (#7 / F01).
        if !matches!(instance.status, VoucherStatus::Incomplete { .. })
            && instance.voucher.layer2_anchor.is_some()
            && crate::models::signature::KnownSignatureRole::parse(&signature_to_remove.role)
                == Some(crate::models::signature::KnownSignatureRole::Guarantor)
        {
            return Err(VoucherCoreError::Validation(
                crate::error::ValidationError::SecurityViolation(
                    "Cannot remove guarantor signature from an L2-anchored voucher (L1 liability is bound to the frozen L2 committee)".to_string(),
                ),
            ));
        }

        // 5. Remove signature
        instance
            .voucher
            .signatures
            .retain(|sig| sig.signature_id != signature_id);

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::models::secure_container::{ContainerConfig, PrivacyMode};
    use crate::models::signature::DetachedSignature;
    use crate::models::voucher::{ValueDefinition, VoucherSignature};
    use crate::test_utils::{
        ACTORS, MINUTO_STANDARD, create_voucher_for_manipulation, setup_in_memory_wallet,
    };
    use crate::{Error, NewVoucherData, ValidationError, VoucherInstance, VoucherStatus, Wallet};
    use ed25519_dalek::{Signer, SigningKey};

    fn make_anchored_voucher_in_wallet(
        wallet: &mut Wallet,
        identity: &crate::models::profile::UserIdentity,
        anchor_id: [u8; 32],
    ) -> (crate::models::voucher::Voucher, String, [u8; 32]) {
        let voucher = create_voucher_for_manipulation(
            NewVoucherData {
                validity_duration: Some("P3Y".to_string()),
                non_redeemable_test_voucher: true,
                layer2_anchor: Some(anchor_id),
                creator_profile: crate::models::profile::PublicProfile {
                    id: Some(identity.user_id.clone()),
                    ..Default::default()
                },
                nominal_value: ValueDefinition {
                    amount: "60".to_string(),
                    ..Default::default()
                },
                ..Default::default()
            },
            &MINUTO_STANDARD.0,
            &MINUTO_STANDARD.1,
            &identity.signing_key,
        );
        let init_t_id = voucher.transactions[0].t_id.clone();
        let ds = crate::services::crypto::decode_bs58_fixed::<32>(&init_t_id, "init.t_id").unwrap();
        let root_slot = humoco_proto::derive_slot(&anchor_id, &ds);
        let local_id = Wallet::calculate_local_instance_id(&voucher, &identity.user_id).unwrap();
        wallet.voucher_store.vouchers.insert(
            local_id.clone(),
            VoucherInstance {
                voucher: voucher.clone(),
                status: VoucherStatus::Incomplete { reasons: vec![] },
                local_instance_id: local_id.clone(),
            },
        );
        (voucher, local_id, root_slot)
    }

    fn sign_ticket(
        anchor_id: [u8; 32],
        root_slot: [u8; 32],
        lock_seed: u8,
    ) -> humoco_proto::GenesisTicket {
        let sk = SigningKey::from_bytes(&[lock_seed; 32]);
        let mut ticket = humoco_proto::GenesisTicket {
            anchor_id,
            retain_until_quarter: humoco_proto::encode_quarter(2030, 1).unwrap(),
            issued_at: 1_700_000_000,
            lock_pub: sk.verifying_key().to_bytes(),
            bound_root_slot: Some(root_slot),
            sig: [0u8; 64],
        };
        let digest = ticket.digest();
        ticket.sig = sk.sign(&digest).to_bytes();
        assert!(ticket.verify());
        ticket
    }

    fn make_guarantor_detached(tickets: Vec<humoco_proto::GenesisTicket>) -> DetachedSignature {
        DetachedSignature::new(VoucherSignature {
            role: "guarantor".to_string(),
            ..Default::default()
        })
        .with_genesis_tickets(tickets)
    }

    #[test]
    fn test_process_and_attach_signature_drops_tickets_without_local_manifest_and_rejects_oversized_tickets()
     {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let anchor_id = [0x42u8; 32];

        let mut alice_wallet = setup_in_memory_wallet(alice);
        let (voucher, _local_id, root_slot) =
            make_anchored_voucher_in_wallet(&mut alice_wallet, alice, anchor_id);
        let bob_wallet = setup_in_memory_wallet(bob);
        let cfg = ContainerConfig::TargetDid(alice.user_id.clone(), PrivacyMode::TrialDecryption);

        // 1. Single cryptographically valid GenesisTicket when Alice has NO l2_anchor_manifests entry:
        //    L1 signature succeeds offline, but unverified ticket must NOT be stored into profile.enc.
        let valid_ticket = sign_ticket(anchor_id, root_slot, 7);
        let detached = make_guarantor_detached(vec![valid_ticket]);
        let container_bytes = bob_wallet
            .create_detached_signature_response(
                bob,
                &voucher,
                &MINUTO_STANDARD.0,
                detached,
                None,
                cfg.clone(),
            )
            .unwrap();
        alice_wallet
            .process_and_attach_signature(alice, &container_bytes, None)
            .expect("L1 signature must attach even without local AnchorManifest");
        assert!(
            alice_wallet.profile.l2_genesis_tickets.is_empty(),
            "unverified genesis_tickets must be dropped when local AnchorManifest is missing"
        );

        // 2. More than MAX_COMMITTEE_SIZE (5) tickets must fail closed with SecurityViolation.
        let too_many = make_guarantor_detached(
            (1u8..=6)
                .map(|seed| sign_ticket(anchor_id, root_slot, seed))
                .collect(),
        );
        let err = bob_wallet
            .create_detached_signature_response(
                bob,
                &voucher,
                &MINUTO_STANDARD.0,
                too_many,
                None,
                cfg.clone(),
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::Validation(ValidationError::SecurityViolation(_))
            ),
            "more than MAX_COMMITTEE_SIZE tickets must fail SecurityViolation, got: {err:?}"
        );

        // 3. Duplicate lock_pub across tickets must fail closed with SecurityViolation.
        let dup_ticket = sign_ticket(anchor_id, root_slot, 9);
        let dup = make_guarantor_detached(vec![dup_ticket.clone(), dup_ticket]);
        let err_dup = bob_wallet
            .create_detached_signature_response(
                bob,
                &voucher,
                &MINUTO_STANDARD.0,
                dup,
                None,
                cfg.clone(),
            )
            .unwrap_err();
        assert!(
            matches!(
                err_dup,
                Error::Validation(ValidationError::SecurityViolation(_))
            ),
            "duplicate lock_pub tickets must fail SecurityViolation, got: {err_dup:?}"
        );

        // 4. Decrypted DetachedSignature payload > MAX_DECRYPTED_BUNDLE_BYTES whose compressed
        //    container stays <= MAX_CONTAINER_BYTES must be rejected cleanly.
        let oversized_plain =
            vec![b' '; crate::services::bundle_processor::MAX_DECRYPTED_BUNDLE_BYTES + 128];
        let oversized_container = crate::models::secure_container::SecureContainer::seal(
            bob,
            &cfg,
            &oversized_plain,
            crate::models::secure_container::PayloadType::DetachedSignature,
        )
        .unwrap();
        let oversized_bytes = serde_json::to_vec(&oversized_container).unwrap();
        assert!(oversized_bytes.len() <= crate::services::bundle_processor::MAX_CONTAINER_BYTES);
        let size_err = alice_wallet
            .process_and_attach_signature(alice, &oversized_bytes, None)
            .unwrap_err();
        assert!(
            matches!(
                size_err,
                Error::Validation(ValidationError::InvalidTransaction(_))
            ),
            "oversized decrypted DetachedSignature payload must fail InvalidTransaction before JSON parse, got: {size_err:?}"
        );
    }

    #[test]
    fn test_11c_detached_signature_rejects_known_offender_signer() {
        let alice = &ACTORS.alice.identity;
        let bob = &ACTORS.bob.identity;
        let anchor_id = [0x43u8; 32];

        let mut alice_wallet = setup_in_memory_wallet(alice);
        let (voucher, _local_id, root_slot) =
            make_anchored_voucher_in_wallet(&mut alice_wallet, alice, anchor_id);
        let bob_wallet = setup_in_memory_wallet(bob);
        let cfg = ContainerConfig::TargetDid(alice.user_id.clone(), PrivacyMode::TrialDecryption);

        let detached = make_guarantor_detached(vec![sign_ticket(anchor_id, root_slot, 1)]);
        let container_bytes = bob_wallet
            .create_detached_signature_response(
                bob,
                &voucher,
                &MINUTO_STANDARD.0,
                detached,
                None,
                cfg,
            )
            .unwrap();

        // Now mark Bob (detached signer) as a KnownOffender in Alice's wallet BEFORE attaching.
        let proof_pair =
            crate::test_utils::make_conflicting_fingerprint_pair(&bob.signing_key, 991, 1, 2);
        let proof = alice_wallet
            .verify_and_create_proof(alice, &proof_pair, None)
            .unwrap()
            .unwrap();
        let proof_id = proof.proof_id.clone();
        alice_wallet
            .insert_or_merge_local_proof(
                crate::models::conflict::ProofStoreEntry {
                    proof,
                    local_override: false,
                    local_note: None,
                    conflict_role: crate::models::conflict::ConflictRole::Witness,
                    origin: crate::models::conflict::ProofOrigin::Local,
                },
                Some(alice),
            )
            .unwrap();

        let err = alice_wallet
            .process_and_attach_signature(alice, &container_bytes, None)
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::KnownOffenderTransactionBlocked { ref id, ref proof_id }
                    if id == &bob.user_id && !proof_id.is_empty()
            ),
            "KnownOffender detached signer must be rejected, got: {err:?} (expected proof {proof_id})"
        );
    }

    #[test]
    fn f03_detached_signature_enforces_role_and_max_sigs_except_idempotent_resend() {
        let dir = tempfile::tempdir().unwrap();
        let pw = "pw-f03";
        let (mut alice, _) =
            crate::test_utils::setup_service_with_profile(dir.path(), &ACTORS.alice, "Alice", pw);
        let (mut bob, _) =
            crate::test_utils::setup_service_with_profile(dir.path(), &ACTORS.bob, "Bob", pw);
        let (charlie, _) = crate::test_utils::setup_service_with_profile(
            dir.path(),
            &ACTORS.charlie,
            "Charlie",
            pw,
        );
        let alice_uid = alice.with_wallet(|w| w.get_user_id().to_string()).unwrap();
        let (capped_std, _capped_hash) =
            crate::test_utils::create_custom_standard(&MINUTO_STANDARD.0, |s| {
                s.immutable.issuance.allowed_signature_roles = vec!["guarantor".to_string()];
                s.immutable.issuance.additional_signatures_range = vec![1, 1];
            });
        let capped_toml = toml::to_string(&capped_std).unwrap();
        let draft = alice
            .create_new_voucher(
                &capped_toml,
                NewVoucherData {
                    creator_profile: crate::models::profile::PublicProfile {
                        id: Some(alice_uid.clone()),
                        first_name: Some("Alice".into()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        unit: capped_std.immutable.blueprint.unit.clone(),
                        amount: "60".into(),
                        ..Default::default()
                    },
                    validity_duration: Some("P3Y".into()),
                    non_redeemable_test_voucher: true,
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();

        let role_err = bob
            .create_detached_signature_response_bundle(
                &draft,
                "notary",
                &capped_toml,
                None,
                None,
                ContainerConfig::Cleartext,
                Some(pw),
            )
            .unwrap_err();
        assert!(matches!(
            role_err,
            Error::Validation(ValidationError::DisallowedSignatureRole { ref role }) if role == "notary"
        ));

        let anchor_id = [0x44u8; 32];
        let mut anchored_draft = alice
            .create_new_voucher(
                &capped_toml,
                NewVoucherData {
                    layer2_anchor: Some(anchor_id),
                    validity_duration: Some("P3Y".into()),
                    non_redeemable_test_voucher: true,
                    creator_profile: crate::models::profile::PublicProfile {
                        id: Some(alice_uid.clone()),
                        first_name: Some("Alice".into()),
                        ..Default::default()
                    },
                    nominal_value: ValueDefinition {
                        unit: capped_std.immutable.blueprint.unit.clone(),
                        amount: "60".into(),
                        ..Default::default()
                    },
                    ..Default::default()
                },
                Some(pw),
            )
            .unwrap();
        let init_ds = crate::services::crypto::decode_bs58_fixed::<32>(
            &anchored_draft.transactions[0].t_id,
            "t_id",
        )
        .unwrap();
        let root_slot = humoco_proto::derive_slot(&anchor_id, &init_ds);
        let bob_bundle = bob
            .create_detached_signature_response_bundle(
                &anchored_draft,
                "guarantor",
                &capped_toml,
                None,
                None,
                ContainerConfig::Cleartext,
                Some(pw),
            )
            .unwrap();
        let bob_sig: DetachedSignature = serde_json::from_slice(
            &crate::models::secure_container::SecureContainer::from_json_bytes(&bob_bundle)
                .unwrap()
                .open(Some(&ACTORS.alice.identity), None)
                .unwrap(),
        )
        .unwrap();
        anchored_draft.signatures.push(bob_sig.signature);

        let max_err = charlie
            .get_unlocked_for_test()
            .0
            .create_detached_signature_response(
                &ACTORS.charlie.identity,
                &anchored_draft,
                &capped_std,
                make_guarantor_detached(vec![]),
                None,
                ContainerConfig::Cleartext,
            )
            .unwrap_err();
        assert!(matches!(
            max_err,
            Error::Validation(ValidationError::CountOutOfBounds {
                ref field,
                max: 1,
                found: 2,
                ..
            }) if field == "additional_signatures"
        ));

        bob.create_detached_signature_response_bundle_with_tickets(
            &anchored_draft,
            "guarantor",
            &capped_toml,
            None,
            None,
            vec![sign_ticket(anchor_id, root_slot, 3)],
            ContainerConfig::Cleartext,
            Some(pw),
        )
        .expect("idempotent re-delivery by existing signer at max_sigs must still succeed");
    }
}
