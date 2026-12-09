//! Stateless authority, proposal, veto, heartbeat, and manifest-assembly helpers
//! for `humoco-sync` Sync Lock committee rotation (`CORE-021`, Concept §5.4–§5.6).

use crate::error::{ValidationError, VoucherCoreError};
use crate::models::profile::UserIdentity;
use ed25519_dalek::{Signer, SigningKey};
use humoco_proto::{
    AnchorManifest, CREATOR_INACTIVITY_TAKEOVER_SECS, CommitteeSignature, CosignerCosig,
    CreatorHeartbeat, ImportAck, MigrationCert, MigrationProposal, MigrationVeto, NominatedBy,
    ProposalInitiator, ServerEntry, verify_nomination_binding,
};

fn rot_err(msg: impl Into<String>) -> VoucherCoreError {
    VoucherCoreError::Validation(ValidationError::SecurityViolation(msg.into()))
}

/// Derives an unlinkable Ed25519 co-signer migration/veto keypair (`cosigner_mig_sk`) from the
/// co-signer's identity secret key and a per-context nonce.
pub fn derive_cosigner_mig_signing_key(
    identity: &UserIdentity,
    context_nonce: &[u8],
) -> Result<SigningKey, VoucherCoreError> {
    if context_nonce.is_empty() {
        return Err(rot_err(
            "cosigner migration context_nonce must not be empty",
        ));
    }
    let mut prefixed = Vec::with_capacity(9 + context_nonce.len());
    prefixed.extend_from_slice(b"cosigner:");
    prefixed.extend_from_slice(context_nonce);
    let seed = humoco_proto::derive_anchor_mig_seed(&identity.signing_key.to_bytes(), &prefixed)
        .map_err(rot_err)?;
    Ok(SigningKey::from_bytes(&seed))
}

fn make_unsigned_rotation_proposal(
    anchor_id: [u8; 32],
    prev_manifest: &AnchorManifest,
    new_threshold: u8,
    new_servers: Vec<ServerEntry>,
    proposed_at: u64,
    initiator: ProposalInitiator,
    signer_sk: &SigningKey,
) -> Result<MigrationProposal, VoucherCoreError> {
    let mut proposal = MigrationProposal {
        anchor_id,
        from_rev: prev_manifest.revision,
        to_rev: prev_manifest
            .revision
            .checked_add(1)
            .ok_or_else(|| rot_err("manifest revision overflow"))?,
        new_threshold,
        new_servers,
        retain_until_quarter: prev_manifest.retain_until_quarter,
        proposed_at,
        initiator,
        proposer_sig: [0u8; 64],
        cosigner_cosigs: Vec::new(),
    };
    let digest = proposal.core_digest().map_err(rot_err)?;
    proposal.proposer_sig = signer_sk.sign(&digest).to_bytes();
    Ok(proposal)
}

/// Builds and signs a `Creator`-initiated committee rotation proposal and validates it against
/// `prev_manifest` (requiring unanimity — use [`build_creator_rotation_draft`] for multi-cosigner flows).
#[allow(clippy::too_many_arguments)]
pub fn build_creator_rotation_proposal(
    anchor_id: [u8; 32],
    prev_manifest: &AnchorManifest,
    new_threshold: u8,
    new_servers: Vec<ServerEntry>,
    proposed_at: u64,
    creator_mig_sk: &SigningKey,
) -> Result<MigrationProposal, VoucherCoreError> {
    let proposal = make_unsigned_rotation_proposal(
        anchor_id,
        prev_manifest,
        new_threshold,
        new_servers,
        proposed_at,
        ProposalInitiator::Creator,
        creator_mig_sk,
    )?;
    proposal
        .verify_against_manifest(&anchor_id, prev_manifest)
        .map_err(rot_err)?;
    Ok(proposal)
}

/// Builds and signs a `Creator`-initiated committee rotation draft for multi-cosigner
/// co-signing (#10a), validating draft invariants without yet requiring co-signer unanimity.
#[allow(clippy::too_many_arguments)]
pub fn build_creator_rotation_draft(
    anchor_id: [u8; 32],
    prev_manifest: &AnchorManifest,
    new_threshold: u8,
    new_servers: Vec<ServerEntry>,
    proposed_at: u64,
    creator_mig_sk: &SigningKey,
) -> Result<MigrationProposal, VoucherCoreError> {
    let proposal = make_unsigned_rotation_proposal(
        anchor_id,
        prev_manifest,
        new_threshold,
        new_servers,
        proposed_at,
        ProposalInitiator::Creator,
        creator_mig_sk,
    )?;
    proposal
        .verify_draft_against_manifest(&anchor_id, prev_manifest)
        .map_err(rot_err)?;
    Ok(proposal)
}

/// Builds and signs a `Cosigner`-initiated committee takeover proposal after confirming that the
/// 30-day (`2_592_000 s`) creator inactivity window has elapsed.
#[allow(clippy::too_many_arguments)]
pub fn build_cosigner_takeover_proposal(
    anchor_id: [u8; 32],
    prev_manifest: &AnchorManifest,
    new_threshold: u8,
    new_servers: Vec<ServerEntry>,
    proposed_at: u64,
    cosigner_index: u8,
    cosigner_mig_sk: &SigningKey,
    last_creator_activity_secs: u64,
    now_secs: u64,
) -> Result<MigrationProposal, VoucherCoreError> {
    let threshold = last_creator_activity_secs.saturating_add(CREATOR_INACTIVITY_TAKEOVER_SECS);
    if now_secs < threshold {
        return Err(rot_err(format!(
            "creator 30-day inactivity period has not elapsed ({now_secs} < {threshold})"
        )));
    }
    let proposal = make_unsigned_rotation_proposal(
        anchor_id,
        prev_manifest,
        new_threshold,
        new_servers,
        proposed_at,
        ProposalInitiator::Cosigner { cosigner_index },
        cosigner_mig_sk,
    )?;
    proposal
        .verify_against_manifest(&anchor_id, prev_manifest)
        .map_err(rot_err)?;
    Ok(proposal)
}

/// Builds and signs a `Cosigner`-initiated committee takeover draft for multi-cosigner co-signing
/// after confirming the 30-day (`2_592_000 s`) creator inactivity window has elapsed (#10a).
#[allow(clippy::too_many_arguments)]
pub fn build_cosigner_takeover_draft(
    anchor_id: [u8; 32],
    prev_manifest: &AnchorManifest,
    new_threshold: u8,
    new_servers: Vec<ServerEntry>,
    proposed_at: u64,
    cosigner_index: u8,
    cosigner_mig_sk: &SigningKey,
    last_creator_activity_secs: u64,
    now_secs: u64,
) -> Result<MigrationProposal, VoucherCoreError> {
    let threshold = last_creator_activity_secs.saturating_add(CREATOR_INACTIVITY_TAKEOVER_SECS);
    if now_secs < threshold {
        return Err(rot_err(format!(
            "creator 30-day inactivity period has not elapsed ({now_secs} < {threshold})"
        )));
    }
    let proposal = make_unsigned_rotation_proposal(
        anchor_id,
        prev_manifest,
        new_threshold,
        new_servers,
        proposed_at,
        ProposalInitiator::Cosigner { cosigner_index },
        cosigner_mig_sk,
    )?;
    proposal
        .verify_draft_against_manifest(&anchor_id, prev_manifest)
        .map_err(rot_err)?;
    Ok(proposal)
}

/// Appends a co-signer co-signature to an existing `MigrationProposal` draft and validates draft invariants (#10a).
pub fn cosign_proposal_as_cosigner(
    proposal: &mut MigrationProposal,
    prev_manifest: &AnchorManifest,
    cosigner_index: u8,
    cosigner_mig_sk: &SigningKey,
) -> Result<(), VoucherCoreError> {
    let expected_anchor_id = prev_manifest.effective_anchor_id().map_err(rot_err)?;
    let expected_pub = prev_manifest
        .authority
        .cosigner_mig_pubs
        .get(usize::from(cosigner_index))
        .ok_or_else(|| rot_err("cosigner_index out of range in manifest authority"))?;
    if cosigner_mig_sk.verifying_key().to_bytes() != *expected_pub {
        return Err(rot_err(
            "cosigner_mig_sk does not match manifest.authority.cosigner_mig_pubs[cosigner_index]",
        ));
    }
    let mut candidate = proposal.clone();
    if !candidate
        .cosigner_cosigs
        .iter()
        .any(|c| c.cosigner_index == cosigner_index)
    {
        let digest = candidate.core_digest().map_err(rot_err)?;
        candidate.cosigner_cosigs.push(CosignerCosig {
            cosigner_index,
            sig: cosigner_mig_sk.sign(&digest).to_bytes(),
        });
    }
    candidate
        .verify_draft_against_manifest(&expected_anchor_id, prev_manifest)
        .map_err(rot_err)?;
    *proposal = candidate;
    Ok(())
}

/// Signs a `CreatorHeartbeat` (`HUMOCO_CREATOR_HB_V1`) proving live creator activity.
pub fn build_creator_heartbeat(
    anchor_id: [u8; 32],
    timestamp_secs: u64,
    creator_mig_sk: &SigningKey,
) -> Result<CreatorHeartbeat, VoucherCoreError> {
    if timestamp_secs == 0 {
        return Err(rot_err("heartbeat timestamp must be positive"));
    }
    let mut hb = CreatorHeartbeat {
        anchor_id,
        timestamp_secs,
        sig: [0; 64],
    };
    hb.sig = creator_mig_sk.sign(&hb.digest()).to_bytes();
    Ok(hb)
}

/// Evaluates whether an online co-signer app must automatically veto `proposal`.
///
/// Returns `Some(reason)` if `proposal` fails nomination/authority checks, reduces co-signer
/// protection without consent, or drops/alters `Cosigner(cosigner_index)` seats without that
/// co-signer's consent.
pub fn evaluate_cosigner_veto_reason(
    prev_manifest: &AnchorManifest,
    proposal: &MigrationProposal,
    cosigner_index: u8,
) -> Option<&'static str> {
    let expected_anchor_id = match prev_manifest.effective_anchor_id() {
        Ok(aid) => aid,
        Err(reason) => return Some(reason),
    };
    let outcome = match proposal.verify_against_manifest(&expected_anchor_id, prev_manifest) {
        Ok(o) => o,
        Err(reason) => return Some(reason),
    };
    // #3: Explicit self-consent (proposer or co-signer) MUST be checked BEFORE
    // `cosigner_protection_reduced` so a surviving co-signer who co-signed a dead co-signer's
    // seat removal does not trigger an automatic self-veto against their own signature.
    if matches!(
        proposal.initiator,
        ProposalInitiator::Cosigner {
            cosigner_index: idx
        } if idx == cosigner_index
    ) || proposal
        .cosigner_cosigs
        .iter()
        .any(|c| c.cosigner_index == cosigner_index)
    {
        return None;
    }
    if outcome.cosigner_protection_reduced {
        return Some("proposal reduces cosigner protection without co-signature");
    }

    if proposal.new_threshold != prev_manifest.threshold {
        return Some("proposal alters committee threshold without cosigner co-signature");
    }

    if verify_nomination_binding(prev_manifest, proposal).is_err() {
        return Some("nomination binding violation or unconsented seat expansion");
    }

    let role = NominatedBy::Cosigner(cosigner_index);
    let prev_seats: Vec<&ServerEntry> = prev_manifest
        .servers
        .iter()
        .filter(|s| s.nominated_by == role)
        .collect();
    let next_seats: Vec<&ServerEntry> = proposal
        .new_servers
        .iter()
        .filter(|s| s.nominated_by == role)
        .collect();
    let seats_unchanged = prev_seats.len() == next_seats.len()
        && next_seats
            .iter()
            .all(|ns| prev_seats.iter().any(|ps| ps.same_identity(ns)));
    if !seats_unchanged {
        return Some("unauthorized modification of cosigner-nominated server seat");
    }

    // #12 (Law 3): Auto-veto any unconsented seat-count expansion by another nominator role
    // (1-for-1 self-replacement of a foreign role's own seat keeps count <= prev and is allowed).
    for srv in &proposal.new_servers {
        if srv.nominated_by != role {
            let prev_cnt = prev_manifest
                .servers
                .iter()
                .filter(|ps| ps.nominated_by == srv.nominated_by)
                .count();
            let next_cnt = proposal
                .new_servers
                .iter()
                .filter(|ns| ns.nominated_by == srv.nominated_by)
                .count();
            if next_cnt > prev_cnt {
                return Some("unconsented expansion or addition of foreign server seat");
            }
        }
    }
    None
}

/// Signs a `MigrationVeto` (`HUMOCO_MIGRATION_VETO_V1`) cancelling an active proposal during timelock.
pub fn sign_migration_veto(
    authority_sk: &SigningKey,
    anchor_id: [u8; 32],
    from_rev: u64,
    proposal_hash: [u8; 32],
    vetoed_at: u64,
) -> Result<MigrationVeto, VoucherCoreError> {
    if vetoed_at == 0 {
        return Err(rot_err("vetoed_at timestamp must be positive"));
    }
    let mut veto = MigrationVeto {
        anchor_id,
        from_rev,
        proposal_hash,
        vetoer_pub: authority_sk.verifying_key().to_bytes(),
        vetoed_at,
        sig: [0; 64],
    };
    veto.sig = authority_sk.sign(&veto.digest()).to_bytes();
    Ok(veto)
}

/// Assembles and strictly verifies the next-revision [`AnchorManifest`] from completed Phase 2/3 artifacts.
///
/// Returns `(next_manifest, guarantor_protection_reduced)`.
pub fn assemble_migrated_manifest(
    prev_manifest: &AnchorManifest,
    anchor_id: &[u8; 32],
    proposal: MigrationProposal,
    imported_state_hash: [u8; 32],
    import_acks: Vec<ImportAck>,
    commit_sigs: Vec<CommitteeSignature>,
) -> Result<(AnchorManifest, bool), VoucherCoreError> {
    let cert = MigrationCert {
        anchor_id: *anchor_id,
        genesis_manifest: if prev_manifest.revision == 1 {
            Some(Box::new(prev_manifest.clone()))
        } else {
            None
        },
        proposal,
        imported_state_hash,
        import_acks,
        commit_sigs,
    };
    let (next_manifest, reduced) = cert
        .verify_step(anchor_id, prev_manifest)
        .map_err(rot_err)?;
    next_manifest.verify_anchor_id(anchor_id).map_err(rot_err)?;
    Ok((next_manifest, reduced))
}

#[cfg(test)]
mod tests {
    use super::*;
    use humoco_proto::AnchorAuthority;

    fn mk_srv(seed: u8, write_url: &str, nom: NominatedBy) -> ServerEntry {
        let admin_sk = SigningKey::from_bytes(&[seed; 32]);
        let lock_sk = SigningKey::from_bytes(&[seed + 100; 32]);
        let admin_pub = admin_sk.verifying_key().to_bytes();
        let lock_pub = lock_sk.verifying_key().to_bytes();
        let read_url = "https://read.example/data";
        let msg = format!(
            "HUMOCO-LOCK-DELEGATE-V1\n{}\n{}\n{}\n{}\n1795000000",
            hex::encode(admin_pub),
            hex::encode(lock_pub),
            write_url,
            read_url
        );
        let locator_sig = admin_sk.sign(msg.as_bytes()).to_bytes();
        ServerEntry {
            write_url: write_url.into(),
            read_url: read_url.into(),
            admin_pub,
            lock_pub,
            locator_issued_at: 1_795_000_000,
            locator_sig,
            nominated_by: nom,
        }
    }

    #[test]
    fn test_evaluate_cosigner_veto_reason_same_identity_handles_relocation_and_reorder() {
        let creator_sk = SigningKey::from_bytes(&[1; 32]);
        let cosigner_sk = SigningKey::from_bytes(&[2; 32]);
        let s1 = mk_srv(10, "https://s1.example/sync.php", NominatedBy::Creator);
        let s2 = mk_srv(
            11,
            "https://s2-old.example/sync.php",
            NominatedBy::Cosigner(0),
        );
        let s3 = mk_srv(12, "https://s3.example/sync.php", NominatedBy::Cosigner(0));
        let s4_hijack = mk_srv(13, "https://s4.example/sync.php", NominatedBy::Cosigner(0));

        let quarter = humoco_proto::encode_quarter(2035, 1).unwrap();
        let prev = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![s1.clone(), s2.clone(), s3.clone()],
            authority: AnchorAuthority {
                creator_mig_pub: creator_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![cosigner_sk.verifying_key().to_bytes()],
            },
            migration_chain: Vec::new(),
            issued_at_ms: 1_795_000_000_000,
            retain_until_quarter: quarter,
        };
        let aid = prev.rev1_anchor_id().unwrap();

        // Locator-URL update + seat order swap keeps identical server identities -> NO veto
        let s2_moved = mk_srv(
            11,
            "https://s2-new.example/sync.php",
            NominatedBy::Cosigner(0),
        );
        let mut prop_reloc = MigrationProposal {
            anchor_id: aid,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: vec![s1.clone(), s3.clone(), s2_moved],
            retain_until_quarter: quarter,
            proposed_at: 1_795_000_100,
            initiator: ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: Vec::new(),
        };
        prop_reloc.proposer_sig = creator_sk
            .sign(&prop_reloc.core_digest().unwrap())
            .to_bytes();
        assert_eq!(evaluate_cosigner_veto_reason(&prev, &prop_reloc, 0), None);

        // Unauthorized replacement of cosigner seat without cosigner sig -> exact VETO reason
        let mut prop_hijack = prop_reloc;
        prop_hijack.new_servers = vec![s1, s2, s4_hijack];
        prop_hijack.proposer_sig = creator_sk
            .sign(&prop_hijack.core_digest().unwrap())
            .to_bytes();
        assert_eq!(
            evaluate_cosigner_veto_reason(&prev, &prop_hijack, 0),
            Some("cannot replace seat of an un-signed nominator")
        );
    }

    #[test]
    fn test_12_evaluate_cosigner_veto_reason_vetoes_threshold_increase_and_foreign_seat_expansion()
    {
        let creator_sk = SigningKey::from_bytes(&[11; 32]);
        let g_sk = SigningKey::from_bytes(&[12; 32]);
        let s1 = mk_srv(20, "https://s1.example/sync.php", NominatedBy::Creator);
        let s2 = mk_srv(21, "https://s2.example/sync.php", NominatedBy::Cosigner(0));
        let s3_creator = mk_srv(22, "https://s3.example/sync.php", NominatedBy::Creator);
        let quarter = humoco_proto::encode_quarter(2035, 1).unwrap();
        let prev = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![s1.clone(), s2.clone()],
            authority: AnchorAuthority {
                creator_mig_pub: creator_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![g_sk.verifying_key().to_bytes()],
            },
            migration_chain: Vec::new(),
            issued_at_ms: 1_795_000_000_000,
            retain_until_quarter: quarter,
        };
        let aid = prev.rev1_anchor_id().unwrap();

        // Creator adds a foreign Creator seat without cosigner consent -> MUST auto-veto!
        let mut prop_expand_creator = MigrationProposal {
            anchor_id: aid,
            from_rev: 1,
            to_rev: 2,
            new_threshold: 2,
            new_servers: vec![s1.clone(), s2.clone(), s3_creator.clone()],
            retain_until_quarter: quarter,
            proposed_at: 1_795_000_100,
            initiator: ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: Vec::new(),
        };
        prop_expand_creator.proposer_sig = creator_sk
            .sign(&prop_expand_creator.core_digest().unwrap())
            .to_bytes();
        assert_eq!(
            evaluate_cosigner_veto_reason(&prev, &prop_expand_creator, 0),
            Some("cannot expand creator-nominated seats without all active cosigners co-signing"),
            "#12: Unconsented foreign Creator seat expansion MUST trigger cosigner auto-veto"
        );

        // Threshold increase (2 -> 3) on an existing 3-server committee without cosigner consent MUST also auto-veto!
        let prev_3 = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![s1, s2, s3_creator],
            authority: prev.authority.clone(),
            migration_chain: Vec::new(),
            issued_at_ms: 1_795_000_000_000,
            retain_until_quarter: quarter,
        };
        let mut prop_raise_thresh = MigrationProposal {
            anchor_id: prev_3.rev1_anchor_id().unwrap(),
            from_rev: 1,
            to_rev: 2,
            new_threshold: 3,
            new_servers: prev_3.servers.clone(),
            retain_until_quarter: quarter,
            proposed_at: 1_795_000_200,
            initiator: ProposalInitiator::Creator,
            proposer_sig: [0u8; 64],
            cosigner_cosigs: vec![],
        };
        prop_raise_thresh.proposer_sig = creator_sk
            .sign(&prop_raise_thresh.core_digest().unwrap())
            .to_bytes();
        assert_eq!(
            evaluate_cosigner_veto_reason(&prev_3, &prop_raise_thresh, 0),
            Some(
                "cannot alter committee threshold without creator and all active cosigners signing"
            ),
            "#12: Unconsented threshold change (!=) MUST trigger cosigner auto-veto"
        );
    }

    #[test]
    fn test_cosigner_auto_veto_allows_creator_one_for_one_own_seat_replacement() {
        let quarter = humoco_proto::encode_quarter(2030, 4).unwrap();
        let creator_sk = SigningKey::from_bytes(&[91u8; 32]);
        let g_sk = SigningKey::from_bytes(&[92u8; 32]);
        let s1 = mk_srv(93, "https://s1.example/sync.php", NominatedBy::Creator);
        let s2 = mk_srv(94, "https://s2.example/sync.php", NominatedBy::Cosigner(0));
        let s3_replacement = mk_srv(95, "https://s3.example/sync.php", NominatedBy::Creator);

        let prev = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![s1, s2.clone()],
            authority: AnchorAuthority {
                creator_mig_pub: creator_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![g_sk.verifying_key().to_bytes()],
            },
            migration_chain: Vec::new(),
            issued_at_ms: 1_795_000_000_000,
            retain_until_quarter: quarter,
        };
        let aid = prev.rev1_anchor_id().unwrap();
        let prop_swap = build_creator_rotation_proposal(
            aid,
            &prev,
            2,
            vec![s3_replacement, s2],
            1_795_000_100,
            &creator_sk,
        )
        .unwrap();
        assert_eq!(
            evaluate_cosigner_veto_reason(&prev, &prop_swap, 0),
            None,
            "Law 3: 1-for-1 self-replacement of Creator's own seat must NOT trigger cosigner auto-veto"
        );
    }

    #[test]
    fn issue3_cosigner_co_signed_dead_shrink_does_not_auto_veto() {
        let quarter = humoco_proto::encode_quarter(2030, 4).unwrap();
        let creator_sk = SigningKey::from_bytes(&[101u8; 32]);
        let g0_sk = SigningKey::from_bytes(&[102u8; 32]);
        let g1_sk = SigningKey::from_bytes(&[103u8; 32]);
        let s1 = mk_srv(104, "https://s1.example/sync.php", NominatedBy::Creator);
        let s2 = mk_srv(105, "https://s2.example/sync.php", NominatedBy::Cosigner(0));
        let s3_dead = mk_srv(106, "https://s3.example/sync.php", NominatedBy::Cosigner(1));

        let prev = AnchorManifest {
            revision: 1,
            threshold: 2,
            servers: vec![s1.clone(), s2.clone(), s3_dead],
            authority: AnchorAuthority {
                creator_mig_pub: creator_sk.verifying_key().to_bytes(),
                cosigner_mig_pubs: vec![
                    g0_sk.verifying_key().to_bytes(),
                    g1_sk.verifying_key().to_bytes(),
                ],
            },
            migration_chain: Vec::new(),
            issued_at_ms: 1_795_000_000_000,
            retain_until_quarter: quarter,
        };
        let aid = prev.rev1_anchor_id().unwrap();
        let mut shrink_prop = build_creator_rotation_proposal(
            aid,
            &prev,
            2,
            vec![s1, s2],
            1_795_000_100,
            &creator_sk,
        )
        .unwrap();
        cosign_proposal_as_cosigner(&mut shrink_prop, &prev, 0, &g0_sk).unwrap();

        assert_eq!(
            evaluate_cosigner_veto_reason(&prev, &shrink_prop, 0),
            None,
            "#3: co-signing Cosigner(0) must NOT auto-veto a shrink proposal it co-signed"
        );
        assert_eq!(
            evaluate_cosigner_veto_reason(&prev, &shrink_prop, 1),
            Some("proposal reduces cosigner protection without co-signature"),
            "non-signing Cosigner(1) whose protection/seat is reduced MUST still auto-veto"
        );
    }
}
