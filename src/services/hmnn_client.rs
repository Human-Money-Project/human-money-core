//! WASM-safe HMNN v2+ client protocol primitives, onboarding verification,
//! `humoco://cell` URI parsing, encrypted `DeviceState` account/roaming structs,
//! and `Tip-Only CommitQc` `0-RTT` offline verification (`WP-4.1` / `ADR-001`).
//!
//! Zero network I/O runs inside this module; host layers (`humoco-node` CLI/client,
//! Tauri backend, or WASM host) execute HTTP/2 transport calls and feed responses
//! into these pure verification & cryptographic state helpers.

use std::collections::BTreeSet;

use ed25519_dalek::{SigningKey, VerifyingKey};
use humoco_proto::hmnn::{
    BlindSigningState, BlindedClauseResponse, CellGenesis, ClauseCommitmentSet, CommitQc,
    DelegationCert, HmnnAnchorParams, HmnnErrorBody, OnboardingIssuerEntry, OnboardingManifest,
    OnboardingResponse, RoamingDebitReceipt, RoamingIssuerCert, RoamingPass, RosterCheckpoint,
    StampAttachment, StampAuth, StampChallengeRequest, StampChallengeResponse, StampIssueRequest,
    StampIssueResponse, StampPurpose, StampTrustPolicy, client_blind_message, client_unblind_stamp,
    compute_stamp_message, derive_tweaked_pubkey, verify_cell_stamp, verify_roster_chain,
};
use rand_core::OsRng;
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::error::{ValidationError, VoucherCoreError};
use crate::models::layer2_api::L2ProcessingOutcome;
use crate::models::voucher::Voucher;
use crate::services::l2_gateway::derive_challenge_tag_bytes;

/// Maximum clock skew tolerated in client-side HMNN `RosterCheckpoint` & `OnboardingManifest` checks.
pub const MAX_HMNN_CLOCK_SKEW_SECS: u64 = 60;

/// Maximum offline offender list age (`24h`) permitted for automatic `0-RTT` Tip-Only Green (`SPEC.md`).
pub const MAX_OFFLINE_OFFENDER_AGE_SECS: u64 = 86_400;

/// Threshold (`20%`) below `initial_granted_units` that triggers a calm low-stamp notice.
pub const LOW_STAMP_WARNING_BPS: u64 = 2_000;

fn hmnn_err(msg: impl Into<String>) -> VoucherCoreError {
    VoucherCoreError::Validation(ValidationError::InvalidTransaction(msg.into()))
}

fn hmnn_sec_err(msg: impl Into<String>) -> VoucherCoreError {
    VoucherCoreError::Validation(ValidationError::SecurityViolation(msg.into()))
}

/// Parsed 1-scan `humoco://cell?...` cell onboarding link (`WP-4.2`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ParsedCellJoinUri {
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub network_id: [u8; 32],
    pub bootstrap_url: String,
    pub claim_code: Option<String>,
    pub preferred_server_id: Option<u16>,
    pub cell_name_hint: Option<String>,
}

fn validate_cell_http_url(raw: &str) -> Result<String, VoucherCoreError> {
    let trimmed = raw.trim().trim_end_matches('/');
    if trimmed.is_empty()
        || trimmed.len() > 512
        || trimmed.contains('?')
        || trimmed.contains('#')
        || trimmed.chars().any(|c| c.is_control() || c.is_whitespace())
    {
        return Err(hmnn_err("invalid cell bootstrap URL"));
    }
    if !humoco_proto::is_valid_locator_url(trimmed) {
        return Err(hmnn_sec_err(
            "cell bootstrap URL failed locator validation (must be valid https:// or loopback http://)",
        ));
    }
    Ok(trimmed.to_string())
}

/// Parses a `humoco://cell?...` deep-link / QR URI into a `network_id`-pinned join request.
///
/// Expected parameters:
/// - `net=<64-hex>` (or `network_id=<64-hex>`)
/// - `url=<https://...>` (bootstrap lock-node URL)
/// - optional `claim=<code_str>`, `server=<u16>`, `name=<label>`
pub fn parse_cell_join_uri(input: &str) -> Result<ParsedCellJoinUri, VoucherCoreError> {
    let trimmed = input.trim();
    let rest = trimmed
        .strip_prefix("humoco://cell?")
        .ok_or_else(|| hmnn_err("URI must start with humoco://cell?"))?;

    let mut network_id: Option<[u8; 32]> = None;
    let mut bootstrap_url: Option<String> = None;
    let mut claim_code: Option<String> = None;
    let mut preferred_server_id: Option<u16> = None;
    let mut cell_name_hint: Option<String> = None;

    for pair in rest.split('&') {
        if pair.is_empty() {
            continue;
        }
        let (k, raw_v) = pair
            .split_once('=')
            .ok_or_else(|| hmnn_err("malformed humoco://cell query parameter"))?;
        let val = percent_decode_basic(raw_v)?;
        match k {
            "net" | "network_id" => {
                let parsed = humoco_proto::decode_hex_fixed::<32>(val.trim())
                    .map_err(|e| hmnn_err(format!("invalid cell network_id: {e}")))?;
                network_id = Some(parsed);
            }
            "url" => {
                bootstrap_url = Some(validate_cell_http_url(&val)?);
            }
            "claim" | "code" => {
                let c = val.trim();
                if !c.is_empty() {
                    if c.len() > 128 || c.chars().any(|ch| ch.is_control()) {
                        return Err(hmnn_err("invalid claim code in humoco://cell URI"));
                    }
                    claim_code = Some(c.to_string());
                }
            }
            "server" | "server_id" => {
                let sid: u16 = val
                    .trim()
                    .parse()
                    .map_err(|_| hmnn_err("invalid server_id in humoco://cell URI"))?;
                if sid == 0 {
                    return Err(hmnn_err("server_id must be >= 1"));
                }
                preferred_server_id = Some(sid);
            }
            "name" => {
                let n = val.trim();
                if !n.is_empty() {
                    let clean: String = n.chars().filter(|c| !c.is_control()).take(80).collect();
                    if !clean.is_empty() {
                        cell_name_hint = Some(clean);
                    }
                }
            }
            _ => {}
        }
    }

    Ok(ParsedCellJoinUri {
        network_id: network_id.ok_or_else(|| hmnn_err("humoco://cell missing net parameter"))?,
        bootstrap_url: bootstrap_url
            .ok_or_else(|| hmnn_err("humoco://cell missing url parameter"))?,
        claim_code,
        preferred_server_id,
        cell_name_hint,
    })
}

fn percent_decode_basic(s: &str) -> Result<String, VoucherCoreError> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b'%' => {
                if i + 2 >= bytes.len() {
                    return Err(hmnn_err("truncated percent encoding"));
                }
                let hi = (bytes[i + 1] as char)
                    .to_digit(16)
                    .ok_or_else(|| hmnn_err("invalid percent hex"))?;
                let lo = (bytes[i + 2] as char)
                    .to_digit(16)
                    .ok_or_else(|| hmnn_err("invalid percent hex"))?;
                out.push(((hi << 4) | lo) as u8);
                i += 3;
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8(out).map_err(|_| hmnn_err("invalid UTF-8 in humoco://cell parameter"))
}

/// Verified snapshot of `GET /v1/onboarding` after checking genesis pinning & cold signatures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCellOnboarding {
    pub network_id: [u8; 32],
    pub genesis: CellGenesis,
    pub active_roster: RosterCheckpoint,
    pub manifest: OnboardingManifest,
}

/// Verifies `GET /v1/onboarding` response against the `humoco://cell`-pinned `expected_network_id`
/// and checks cold `OnboardingManifest` signature against `root_stamp_pub` (plus overlap key) to
/// block compromised lock-node phishing redirects.
pub fn verify_onboarding_response(
    expected_network_id: &[u8; 32],
    resp: &OnboardingResponse,
    now_utc_secs: u64,
) -> Result<VerifiedCellOnboarding, VoucherCoreError> {
    let actual_net = resp
        .genesis
        .verify()
        .map_err(|e| hmnn_sec_err(format!("invalid CellGenesis in onboarding: {e}")))?;
    if actual_net != *expected_network_id {
        return Err(hmnn_sec_err(
            "onboarding CellGenesis network_id does not match scanned humoco://cell link",
        ));
    }
    if resp.active_roster.network_id != *expected_network_id {
        return Err(hmnn_sec_err("onboarding active_roster network_id mismatch"));
    }
    let verified_tip = verify_roster_chain(&resp.genesis.initial_roster, &resp.roster_chain)
        .map_err(|e| hmnn_sec_err(format!("onboarding roster_chain failed verification: {e}")))?;
    if verified_tip != resp.active_roster {
        return Err(hmnn_sec_err(
            "onboarding active_roster does not match verified roster_chain tip",
        ));
    }
    if resp.active_roster.roster_valid_until <= now_utc_secs {
        return Err(hmnn_sec_err("onboarding active_roster has already expired"));
    }
    let manifest = resp.manifest.as_ref().ok_or_else(|| {
        hmnn_err("notary cell did not advertise a cold-signed OnboardingManifest")
    })?;
    if manifest.network_id != *expected_network_id {
        return Err(hmnn_sec_err("OnboardingManifest network_id mismatch"));
    }
    let trust_policy = StampTrustPolicy::from_roster(&resp.active_roster);
    manifest.verify(&trust_policy, now_utc_secs).map_err(|e| {
        hmnn_sec_err(format!(
            "OnboardingManifest failed root_stamp_pub signature check (phishing blocked): {e}"
        ))
    })?;
    if manifest.stamp_issuers.is_empty() {
        return Err(hmnn_err("OnboardingManifest lists zero stamp issuers"));
    }
    Ok(VerifiedCellOnboarding {
        network_id: actual_net,
        genesis: resp.genesis.clone(),
        active_roster: resp.active_roster.clone(),
        manifest: manifest.clone(),
    })
}

/// Authorized blind stamp issuer endpoint inside a joined HMNN cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct HmnnIssuerEndpoint {
    pub server_id: u16,
    pub issuer_url: String,
    pub topup_url: Option<String>,
    pub register_url: Option<String>,
}

impl From<&OnboardingIssuerEntry> for HmnnIssuerEndpoint {
    fn from(value: &OnboardingIssuerEntry) -> Self {
        Self {
            server_id: value.server_id,
            issuer_url: value.issuer_url.clone(),
            topup_url: value.topup_url.clone(),
            register_url: value.register_url.clone(),
        }
    }
}

/// Device-local stored server-pinned `RoamingPass` + client monotonic debit counter (`DeviceState`).
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Zeroize, ZeroizeOnDrop)]
#[serde(rename_all = "camelCase")]
pub struct StoredRoamingPass {
    #[zeroize(skip)]
    pub origin_roam_cert_hex: String,
    #[zeroize(skip)]
    pub pass: RoamingPass,
    /// Ephemeral 32-byte Ed25519 signing seed paired with `pass.holder_pub`.
    pub holder_sk_bytes: [u8; 32],
    #[zeroize(skip)]
    pub last_debit_seq: u32,
    #[zeroize(skip)]
    pub last_cumulative_spent: u32,
    #[zeroize(skip)]
    pub voided: bool,
}

impl std::fmt::Debug for StoredRoamingPass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StoredRoamingPass")
            .field("target_server_id", &self.pass.target_server_id)
            .field("last_debit_seq", &self.last_debit_seq)
            .field("last_cumulative_spent", &self.last_cumulative_spent)
            .field("max_units", &self.pass.max_units)
            .field("voided", &self.voided)
            .finish()
    }
}

impl StoredRoamingPass {
    /// Remaining spendable stamp units tracked locally on this pass.
    pub fn remaining_units(&self) -> u32 {
        if self.voided {
            return 0;
        }
        self.pass
            .max_units
            .saturating_sub(self.last_cumulative_spent)
    }

    /// Reconstructs the signing key for this pass's `RoamingDebitReceipt`s.
    pub fn holder_signing_key(&self) -> SigningKey {
        SigningKey::from_bytes(&self.holder_sk_bytes)
    }
}

/// Crash-safe persistent record of an in-flight Round-2 stamp issue retry (`session_id` cache).
#[deprecated(note = "unused write-only field; remove in P5 once human-money-app drops it")]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PendingStampRetry {
    pub issuer_url: String,
    pub session_id_hex: String,
    pub pass_id_hex: Option<String>,
    pub debit_seq: Option<u32>,
    pub cumulative_spent: Option<u32>,
    pub weight_class: u16,
    pub created_at_utc: u64,
}

/// Device-local HMNN v2+ cell account, stamp budget, and roaming pass inventory (`DeviceState`).
#[allow(deprecated)]
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Zeroize, ZeroizeOnDrop)]
#[serde(rename_all = "camelCase")]
pub struct HmnnCellAccount {
    #[zeroize(skip)]
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub network_id: [u8; 32],
    #[zeroize(skip)]
    pub cell_name: String,
    #[zeroize(skip)]
    pub cell_tier: u8,
    #[zeroize(skip)]
    #[serde(with = "humoco_proto::types::serde_hex_32")]
    pub root_stamp_pub: [u8; 32],
    #[zeroize(skip)]
    pub prev_root_stamp_pub: Option<([u8; 32], u16)>,
    #[zeroize(skip)]
    pub notary_urls: Vec<String>,
    #[zeroize(skip)]
    pub primary_server_id: u16,
    #[zeroize(skip)]
    pub issuers: Vec<HmnnIssuerEndpoint>,
    /// Secret member bearer token for primary issuer #1 (zeroized on drop; DeviceState-only).
    pub auth_token: String,
    #[zeroize(skip)]
    pub initial_granted_units: u64,
    #[zeroize(skip)]
    pub total_available_units: u64,
    #[zeroize(skip)]
    pub escrowed_units: u64,
    #[zeroize(skip)]
    pub overdraft_debt_units: u64,
    #[zeroize(skip)]
    pub cert_valid_until_month: u16,
    #[zeroize(skip)]
    pub roaming_passes: Vec<StoredRoamingPass>,
    #[zeroize(skip)]
    #[allow(deprecated)]
    pub pending_retry: Option<PendingStampRetry>,
    #[zeroize(skip)]
    pub active_roster: Option<RosterCheckpoint>,
    #[zeroize(skip)]
    pub joined_at_utc: u64,
    #[zeroize(skip)]
    pub last_quota_refresh_utc: u64,
}

impl std::fmt::Debug for HmnnCellAccount {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HmnnCellAccount")
            .field("network_id", &hex::encode(self.network_id))
            .field("cell_name", &self.cell_name)
            .field("primary_server_id", &self.primary_server_id)
            .field("total_available_units", &self.total_available_units)
            .field("roaming_passes", &self.roaming_passes.len())
            .finish()
    }
}

/// Collection of joined HMNN v2+ cell accounts stored in encrypted `DeviceState`.
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq, Zeroize, ZeroizeOnDrop)]
#[serde(rename_all = "camelCase")]
pub struct HmnnDeviceState {
    pub cells: Vec<HmnnCellAccount>,
}

/// Ordered candidate issuer choice for silent failover (`#1` direct -> `#2` -> `#3` roaming).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrderedIssuerCandidate {
    Primary {
        server_id: u16,
        issuer_url: String,
    },
    Roaming {
        pass_index: usize,
        server_id: u16,
        issuer_url: String,
    },
}

impl HmnnCellAccount {
    /// Returns the currently selected primary issuer endpoint, if configured.
    pub fn primary_issuer(&self) -> Option<&HmnnIssuerEndpoint> {
        self.issuers
            .iter()
            .find(|e| e.server_id == self.primary_server_id)
            .or_else(|| self.issuers.first())
    }

    /// Returns `true` when remaining stamp units fell below 20% of the initial/granted budget
    /// (with a calm minimum floor so tiny top-ups do not false-alarm constantly).
    pub fn low_balance_warning(&self) -> bool {
        if self.total_available_units == 0 {
            return true;
        }
        if self.initial_granted_units > 0 {
            return self.total_available_units.saturating_mul(10_000)
                < self
                    .initial_granted_units
                    .saturating_mul(LOW_STAMP_WARNING_BPS);
        }
        self.total_available_units < 64
    }

    /// Returns `#1` direct issuer (only when `auth_token` is non-empty) followed by valid,
    /// non-voided server-pinned roaming passes (`#2`, `#3`).
    pub fn ordered_issuer_candidates(
        &self,
        now_month: u16,
        purpose: StampPurpose,
        needed_units: u32,
    ) -> Vec<OrderedIssuerCandidate> {
        let mut out = Vec::new();
        let has_primary_token = !self.auth_token.trim().is_empty();
        if has_primary_token {
            if let Some(primary) = self.primary_issuer() {
                out.push(OrderedIssuerCandidate::Primary {
                    server_id: primary.server_id,
                    issuer_url: primary.issuer_url.clone(),
                });
            }
        }
        let purpose_bit = match purpose {
            StampPurpose::Postage => humoco_proto::hmnn::ROAMING_PURPOSE_POSTAGE,
            StampPurpose::Create => humoco_proto::hmnn::ROAMING_PURPOSE_CREATE,
        };
        for (idx, sp) in self.roaming_passes.iter().enumerate() {
            if sp.voided
                || (has_primary_token && sp.pass.target_server_id == self.primary_server_id)
                || (sp.pass.allowed_purpose_mask & purpose_bit) == 0
                || now_month < sp.pass.valid_from_month
                || now_month > sp.pass.valid_until_month
                || sp.remaining_units() < needed_units
            {
                continue;
            }
            if let Some(ep) = self
                .issuers
                .iter()
                .find(|e| e.server_id == sp.pass.target_server_id)
            {
                out.push(OrderedIssuerCandidate::Roaming {
                    pass_index: idx,
                    server_id: ep.server_id,
                    issuer_url: ep.issuer_url.clone(),
                });
            }
        }
        out
    }

    /// Synchronizes local pass counters after `409 roaming_seq_mismatch` from a second device,
    /// requiring a client-signed `RoamingDebitReceipt` whenever `last_debit_seq > 0`.
    pub fn apply_roaming_seq_resync(
        &mut self,
        pass_id: &[u8; 16],
        err_body: &HmnnErrorBody,
        weight_class: u16,
    ) -> Result<(), VoucherCoreError> {
        let Some(entry) = self
            .roaming_passes
            .iter_mut()
            .find(|p| &p.pass.pass_id == pass_id)
        else {
            return Err(hmnn_err("unknown roaming pass_id"));
        };
        let (Some(srv_seq), Some(srv_spent)) =
            (err_body.last_debit_seq, err_body.last_cumulative_spent)
        else {
            return Err(hmnn_sec_err(
                "409 roaming_seq_mismatch missing sequence or cumulative spent",
            ));
        };
        match &err_body.last_debit_receipt {
            None => {
                if srv_seq != 0 || srv_spent != 0 || entry.last_debit_seq != 0 {
                    return Err(hmnn_sec_err(
                        "409 roaming_seq_mismatch missing signed last_debit_receipt",
                    ));
                }
            }
            Some(receipt) => {
                if srv_seq == 0 {
                    return Err(hmnn_sec_err(
                        "409 roaming_seq_mismatch receipt invalid for seq 0",
                    ));
                }
                receipt.verify(&entry.pass).map_err(|e| {
                    hmnn_sec_err(format!("409 roaming_seq_mismatch invalid receipt: {e}"))
                })?;
                if receipt.debit_seq != srv_seq || receipt.cumulative_spent != srv_spent {
                    return Err(hmnn_sec_err(
                        "409 roaming_seq_mismatch receipt fields mismatch error body",
                    ));
                }
                if srv_seq <= entry.last_debit_seq || srv_spent < entry.last_cumulative_spent {
                    return Err(hmnn_sec_err(
                        "409 roaming_seq_mismatch non-monotonic resync rejected",
                    ));
                }
            }
        }
        if srv_spent.saturating_add(u32::from(weight_class)) > entry.pass.max_units {
            return Err(hmnn_err(
                "roaming pass remaining units exhausted after resync",
            ));
        }
        entry.last_debit_seq = srv_seq;
        entry.last_cumulative_spent = srv_spent;
        Ok(())
    }

    /// Switches primary issuer to `new_server_id` when provider `#1` exits permanently (`WP-4.2`).
    /// No-op when `new_server_id == self.primary_server_id`; otherwise clears/zeroizes the old
    /// issuer's bearer token and balance state so stale credentials are never sent to the new server.
    pub fn switch_primary_issuer(&mut self, new_server_id: u16) -> Result<(), VoucherCoreError> {
        if !self.issuers.iter().any(|e| e.server_id == new_server_id) {
            return Err(hmnn_err(format!(
                "unknown stamp issuer server_id={new_server_id} in cell {}",
                self.cell_name
            )));
        }
        if self.primary_server_id == new_server_id {
            return Ok(());
        }
        self.primary_server_id = new_server_id;
        self.auth_token.zeroize();
        self.auth_token.clear();
        self.initial_granted_units = 0;
        self.total_available_units = 0;
        self.escrowed_units = 0;
        self.overdraft_debt_units = 0;
        self.cert_valid_until_month = 0;
        self.last_quota_refresh_utc = 0;
        Ok(())
    }
}

/// Client-side unblinding secret retained between Round 1 (`/challenge`) and Round 2 (`/issue`).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct BlindStampUnblindState {
    #[zeroize(skip)]
    pub delegation_cert: DelegationCert,
    #[zeroize(skip)]
    pub epoch_month: u16,
    #[zeroize(skip)]
    pub purpose: StampPurpose,
    #[zeroize(skip)]
    pub weight_class: u16,
    #[zeroize(skip)]
    pub target_cell_id: [u8; 32],
    pub bundle_root: [u8; 32],
    pub session_id: [u8; 16],
    /// `BlindSigningState` implements its own `Drop` zeroization in `humoco-proto`.
    #[zeroize(skip)]
    pub blind_state: BlindSigningState,
}

/// Builds a Round-1 `StampChallengeRequest` for either an `AccountToken` or a `RoamingPass`.
pub fn build_stamp_challenge_request(
    auth: StampAuth,
    purpose: StampPurpose,
    epoch_month: u16,
    weight_class: u16,
) -> StampChallengeRequest {
    StampChallengeRequest {
        auth,
        purpose: purpose as u8,
        epoch_month,
        weight_class,
    }
}

/// Verifies returned `RoamingPass`es and their origin `RoamingIssuerCert` against a full
/// [`StampTrustPolicy`], rejecting duplicate `holder_pub` values and enforcing expiry bounds.
pub fn verify_and_extract_roaming_passes_with_policy(
    origin_roam_cert_hex: Option<&str>,
    passes: &[RoamingPass],
    holder_pairs: &[([u8; 32], [u8; 32])],
    policy: &StampTrustPolicy<'_>,
    primary_server_id: u16,
    now_utc_secs: u64,
) -> Result<Vec<StoredRoamingPass>, VoucherCoreError> {
    if passes.is_empty() {
        return Ok(Vec::new());
    }
    let cert_hex = origin_roam_cert_hex
        .ok_or_else(|| hmnn_sec_err("roaming_passes returned without origin_roam_cert_hex"))?;
    let cert_bytes = hex::decode(cert_hex)
        .map_err(|e| hmnn_sec_err(format!("invalid origin_roam_cert_hex: {e}")))?;
    let origin_cert = RoamingIssuerCert::from_bytes(&cert_bytes)
        .map_err(|e| hmnn_sec_err(format!("malformed RoamingIssuerCert: {e}")))?;
    if origin_cert.issuer_cell_id != policy.cell_id {
        return Err(hmnn_sec_err(
            "RoamingIssuerCert issuer_cell_id mismatches home cell",
        ));
    }
    if origin_cert.server_id != primary_server_id {
        return Err(hmnn_sec_err(
            "RoamingIssuerCert server_id mismatches primary_server_id",
        ));
    }
    origin_cert
        .verify_with_policy(policy, true, now_utc_secs)
        .map_err(|e| {
            hmnn_sec_err(format!(
                "RoamingIssuerCert failed StampTrustPolicy verification: {e}"
            ))
        })?;

    let mut seen_holders = BTreeSet::new();
    let mut out = Vec::with_capacity(passes.len());
    for pass in passes {
        if !seen_holders.insert(pass.holder_pub) {
            return Err(hmnn_sec_err("duplicate RoamingPass holder_pub rejected"));
        }
        pass.verify(&origin_cert)
            .map_err(|e| hmnn_sec_err(format!("RoamingPass failed origin signature check: {e}")))?;
        let Some((sk_bytes, _)) = holder_pairs.iter().find(|(_, pk)| *pk == pass.holder_pub) else {
            return Err(hmnn_sec_err(
                "RoamingPass holder_pub does not match locally generated holder key",
            ));
        };
        out.push(StoredRoamingPass {
            origin_roam_cert_hex: cert_hex.to_string(),
            pass: pass.clone(),
            holder_sk_bytes: *sk_bytes,
            last_debit_seq: 0,
            last_cumulative_spent: 0,
            voided: false,
        });
    }
    Ok(out)
}

/// Verifies returned `RoamingPass`es and their origin `RoamingIssuerCert` against the cell's
/// `root_stamp_pub`, `home_cell_id`, `primary_server_id`, and locally generated ephemeral `holder_pairs`.
/// Prefer [`verify_and_extract_roaming_passes_with_policy`] when full revocation lists are available.
pub fn verify_and_extract_roaming_passes(
    origin_roam_cert_hex: Option<&str>,
    passes: &[RoamingPass],
    holder_pairs: &[([u8; 32], [u8; 32])],
    root_stamp_pub: &[u8; 32],
    prev_root_stamp_pub: Option<([u8; 32], u16)>,
    home_cell_id: &[u8; 32],
    primary_server_id: u16,
) -> Result<Vec<StoredRoamingPass>, VoucherCoreError> {
    let policy = StampTrustPolicy {
        cell_id: *home_cell_id,
        root_stamp_pub: *root_stamp_pub,
        prev_root_stamp_pub,
        min_cert_seq: 1,
        revoked_servers: &[],
        revoked_roaming_origins: &[],
    };
    let now_utc_secs = chrono::Utc::now().timestamp().max(0) as u64;
    verify_and_extract_roaming_passes_with_policy(
        origin_roam_cert_hex,
        passes,
        holder_pairs,
        &policy,
        primary_server_id,
        now_utc_secs,
    )
}

/// Verifies `DelegationCert` strictly against a full [`StampTrustPolicy`] (including optional
/// `expected_server_id`) BEFORE generating Round-2 blinded challenges & debit receipts (`WP-4.1`).
#[allow(clippy::too_many_arguments)]
pub fn prepare_blind_stamp_issue_request_with_policy(
    challenge_resp: &StampChallengeResponse,
    policy: &StampTrustPolicy<'_>,
    expected_server_id: Option<u16>,
    target_cell_id: &[u8; 32],
    bundle_root: &[u8; 32],
    purpose: StampPurpose,
    epoch_month: u16,
    weight_class: u16,
    now_utc_secs: u64,
    roaming_ctx: Option<(&StoredRoamingPass, u32, u32)>,
    auth_token: Option<&str>,
) -> Result<(StampIssueRequest, BlindStampUnblindState), VoucherCoreError> {
    let session_id = humoco_proto::decode_hex_fixed::<16>(&challenge_resp.session_id)
        .map_err(|e| hmnn_err(format!("invalid challenge session_id: {e}")))?;
    let mut commitments = [[0u8; 32]; 4];
    for (idx, c_hex) in challenge_resp.commitments.iter().enumerate() {
        commitments[idx] = humoco_proto::decode_hex_fixed::<32>(c_hex)
            .map_err(|e| hmnn_err(format!("invalid challenge commitment {idx}: {e}")))?;
    }

    let cert_bytes = hex::decode(&challenge_resp.delegation_cert)
        .map_err(|e| hmnn_err(format!("invalid delegation_cert hex: {e}")))?;
    let cert = DelegationCert::from_bytes(&cert_bytes)
        .map_err(|e| hmnn_sec_err(format!("malformed DelegationCert: {e}")))?;
    let effective_server_id = roaming_ctx
        .map(|(p, _, _)| p.pass.target_server_id)
        .or(expected_server_id);
    cert.verify_for_stamp_request_with_policy(
        policy,
        target_cell_id,
        purpose,
        epoch_month,
        effective_server_id,
        now_utc_secs,
    )
    .map_err(|e| {
        hmnn_sec_err(format!(
            "DelegationCert verification failed before Round 2: {e}"
        ))
    })?;

    let p_attr = derive_tweaked_pubkey(&cert.server_base_pub, purpose, epoch_month, weight_class)
        .map_err(|e| hmnn_sec_err(format!("invalid server_base_pub tweak: {e}")))?;
    let msg_h = compute_stamp_message(
        target_cell_id,
        bundle_root,
        purpose,
        epoch_month,
        weight_class,
    );
    let mut rng = OsRng;
    let (blind_req, blind_state) = client_blind_message(
        &mut rng,
        &ClauseCommitmentSet {
            session_id,
            commitments,
        },
        p_attr,
        msg_h,
    )
    .map_err(|e| hmnn_sec_err(format!("client blinding failed: {e}")))?;
    let blinded_hex = hex::encode(blind_req.to_bytes());

    let auth = if let Some((stored_pass, debit_seq, cumulative_spent)) = roaming_ctx {
        if stored_pass.voided {
            return Err(hmnn_err("cannot use a voided RoamingPass"));
        }
        if stored_pass.pass.target_server_id != cert.server_id {
            return Err(hmnn_sec_err(
                "RoamingPass target_server_id mismatches Challenge DelegationCert server_id",
            ));
        }
        let holder_sk = stored_pass.holder_signing_key();
        let debit = RoamingDebitReceipt::create_signed(
            stored_pass.pass.pass_id,
            stored_pass.pass.target_server_id,
            debit_seq,
            cumulative_spent,
            session_id,
            &holder_sk,
        );
        StampAuth::RoamingPass {
            origin_roam_cert_hex: stored_pass.origin_roam_cert_hex.clone(),
            pass: Box::new(stored_pass.pass.clone()),
            debit: Some(Box::new(debit)),
        }
    } else {
        let token = auth_token
            .filter(|t| !t.trim().is_empty())
            .ok_or_else(|| hmnn_err("missing account auth_token for primary stamp issue"))?;
        StampAuth::AccountToken {
            auth_token: token.to_string(),
        }
    };

    Ok((
        StampIssueRequest {
            auth,
            purpose: purpose as u8,
            epoch_month,
            weight_class,
            blinded_msg: blinded_hex,
        },
        BlindStampUnblindState {
            delegation_cert: cert,
            epoch_month,
            purpose,
            weight_class,
            target_cell_id: *target_cell_id,
            bundle_root: *bundle_root,
            session_id,
            blind_state,
        },
    ))
}

/// Compatibility wrapper calling [`prepare_blind_stamp_issue_request_with_policy`].
#[allow(clippy::too_many_arguments)]
pub fn prepare_blind_stamp_issue_request(
    challenge_resp: &StampChallengeResponse,
    root_stamp_pub: &[u8; 32],
    prev_root_stamp_pub: Option<([u8; 32], u16)>,
    home_cell_id: &[u8; 32],
    target_cell_id: &[u8; 32],
    bundle_root: &[u8; 32],
    purpose: StampPurpose,
    epoch_month: u16,
    weight_class: u16,
    now_utc_secs: u64,
    roaming_ctx: Option<(&StoredRoamingPass, u32, u32)>,
    auth_token: Option<&str>,
) -> Result<(StampIssueRequest, BlindStampUnblindState), VoucherCoreError> {
    let policy = StampTrustPolicy {
        cell_id: *home_cell_id,
        root_stamp_pub: *root_stamp_pub,
        prev_root_stamp_pub,
        min_cert_seq: 1,
        revoked_servers: &[],
        revoked_roaming_origins: &[],
    };
    prepare_blind_stamp_issue_request_with_policy(
        challenge_resp,
        &policy,
        None,
        target_cell_id,
        bundle_root,
        purpose,
        epoch_month,
        weight_class,
        now_utc_secs,
        roaming_ctx,
        auth_token,
    )
}

/// Unblinds a Round-2 `StampIssueResponse` into a verified [`StampAttachment`].
pub fn finalize_blind_stamp_response(
    state: &BlindStampUnblindState,
    resp: &StampIssueResponse,
) -> Result<StampAttachment, VoucherCoreError> {
    let raw = hex::decode(&resp.blind_sig)
        .map_err(|e| hmnn_err(format!("invalid blind_sig hex: {e}")))?;
    let blind_resp = BlindedClauseResponse::from_bytes(&raw)
        .map_err(|e| hmnn_sec_err(format!("malformed BlindedClauseResponse: {e}")))?;
    let cell_stamp = client_unblind_stamp(&state.blind_state, &blind_resp)
        .map_err(|e| hmnn_sec_err(format!("blind signature failed unblinding/verify: {e}")))?;

    let p_attr = derive_tweaked_pubkey(
        &state.delegation_cert.server_base_pub,
        state.purpose,
        state.epoch_month,
        state.weight_class,
    )
    .map_err(|e| hmnn_sec_err(format!("tweak error: {e}")))?;
    let msg_h = compute_stamp_message(
        &state.target_cell_id,
        &state.bundle_root,
        state.purpose,
        state.epoch_month,
        state.weight_class,
    );
    verify_cell_stamp(p_attr, &msg_h, &cell_stamp)
        .map_err(|e| hmnn_sec_err(format!("unblinded stamp verification failed: {e}")))?;

    Ok(StampAttachment {
        purpose: state.purpose,
        epoch_month: state.epoch_month,
        weight_class: state.weight_class,
        cert: state.delegation_cert.clone(),
        cell_stamp,
    })
}

/// Outcome of evaluating one HMNN `Tip-Only CommitQc` at `0-RTT` offline POS checkout (`SPEC.md`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HmnnTipCheckoutVerdict {
    pub outcome: L2ProcessingOutcome,
    pub verified_epoch_id: Option<u32>,
    pub signer_count: usize,
}

/// Evaluates `Tip-Only CommitQc` for a received HMNN voucher without network access:
/// - **Quarantined**: anchor mismatch, invalid/forged `CommitQc`, missing/invalid roster chain,
///   wrong slot binding, or any signer present in `revoked_lock_pubs` (`ServerOffenderList`).
/// - **Yellow**: cryptographically valid `CommitQc`, but local `offender_list_age_secs > 24h` or
///   `roster_valid_until <= now_utc_secs` (stale security window -> honest Yellow instead of Green).
/// - **Confirmed**: fresh `0-RTT` Green checkout (`<= 24h` offender list + valid non-revoked quorum).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_hmnn_tip_only_checkout(
    voucher: &Voucher,
    anchor_params: &HmnnAnchorParams,
    commit_qc: &CommitQc,
    trusted_anchor_roster: &RosterCheckpoint,
    roster_chain: &[RosterCheckpoint],
    expected_tip_entry_hash: &[u8; 32],
    revoked_lock_pubs: &BTreeSet<[u8; 32]>,
    offender_list_age_secs: u64,
    now_utc_secs: u64,
) -> HmnnTipCheckoutVerdict {
    let aid = anchor_params.anchor_id();
    if voucher.layer2_anchor != Some(aid) {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "HMNN anchor_id does not match voucher.layer2_anchor".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }
    if anchor_params.network_id != trusted_anchor_roster.network_id {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Yellow {
                reason: "HMNN voucher cell is not pinned as a locally trusted cell".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }
    if commit_qc.network_id != anchor_params.network_id {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "CommitQc network_id mismatches HmnnAnchorParams".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }

    // Bind CommitQc.slot strictly to the voucher's tip transaction (`last()`), never historical ones.
    let Some(tip_tx) = voucher.transactions.last() else {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "HMNN voucher has no transactions for tip-only slot binding".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    };
    let Ok(tip_ds) = derive_challenge_tag_bytes(tip_tx) else {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "HMNN tip transaction missing valid challenge tag".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    };
    let tip_slot = humoco_proto::derive_slot(&aid, &tip_ds);
    if commit_qc.slot != tip_slot {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "CommitQc slot is not bound to the voucher tip transaction".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }
    if commit_qc.entry_hash != *expected_tip_entry_hash {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "CommitQc entry_hash does not match presented tip transaction".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }

    if verify_roster_chain(trusted_anchor_roster, roster_chain).is_err() {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "RosterCheckpoint chain failed cryptographic verification against trusted anchor"
                    .to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }

    let target_roster = if commit_qc.epoch_id == trusted_anchor_roster.epoch_id {
        Some(trusted_anchor_roster)
    } else {
        roster_chain.iter().find(|r| {
            r.network_id == trusted_anchor_roster.network_id && r.epoch_id == commit_qc.epoch_id
        })
    };
    let Some(target_roster) = target_roster else {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Yellow {
                reason: format!(
                    "missing RosterCheckpoint epoch {} for offline 0-RTT CommitQc verification",
                    commit_qc.epoch_id
                ),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    };

    let valid_until_ms = match crate::services::utils::parse_timestamp_ms(&voucher.valid_until) {
        Ok(ms) => ms,
        Err(e) => {
            return HmnnTipCheckoutVerdict {
                outcome: L2ProcessingOutcome::Quarantined {
                    reason: format!("HMNN voucher valid_until invalid: {e}"),
                },
                verified_epoch_id: None,
                signer_count: 0,
            };
        }
    };
    let Some(init_del_str) = voucher
        .transactions
        .first()
        .and_then(|t| t.deletable_at.as_deref())
    else {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "HMNN init transaction missing deletable_at".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    };
    let deletable_at_ms = match crate::services::utils::parse_timestamp_ms(init_del_str) {
        Ok(ms) => ms,
        Err(e) => {
            return HmnnTipCheckoutVerdict {
                outcome: L2ProcessingOutcome::Quarantined {
                    reason: format!("HMNN init deletable_at invalid: {e}"),
                },
                verified_epoch_id: None,
                signer_count: 0,
            };
        }
    };
    if deletable_at_ms < valid_until_ms {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "HMNN init deletable_at precedes voucher valid_until".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }
    if let Err(e) = anchor_params.validate_retention(
        now_utc_secs,
        Some(deletable_at_ms),
        target_roster.max_retention_quarters,
        voucher.transactions.len() <= 1,
    ) {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: format!("HMNN anchor retention invalid: {e}"),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }

    let lock_pubkeys: Vec<[u8; 32]> = target_roster.operators.iter().map(|o| o.lock_pub).collect();
    if commit_qc.verify_against_roster(target_roster, &[]).is_err() {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Quarantined {
                reason: "Tip-Only CommitQc failed 2/3 quorum signature verification".to_string(),
            },
            verified_epoch_id: None,
            signer_count: 0,
        };
    }

    let mut signer_count = 0usize;
    for (idx, pk) in lock_pubkeys.iter().enumerate() {
        if idx < 64 && (commit_qc.quorum_sigs.signer_bitmap & (1u64 << idx)) != 0 {
            signer_count += 1;
            if revoked_lock_pubs.contains(pk) {
                return HmnnTipCheckoutVerdict {
                    outcome: L2ProcessingOutcome::Quarantined {
                        reason: format!(
                            "CommitQc signed by revoked equivocating notary {}",
                            hex::encode(pk)
                        ),
                    },
                    verified_epoch_id: Some(commit_qc.epoch_id),
                    signer_count,
                };
            }
        }
    }

    if target_roster.roster_valid_until <= now_utc_secs {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Yellow {
                reason: "RosterCheckpoint validity window expired; online notary check needed"
                    .to_string(),
            },
            verified_epoch_id: Some(commit_qc.epoch_id),
            signer_count,
        };
    }
    if offender_list_age_secs > MAX_OFFLINE_OFFENDER_AGE_SECS {
        return HmnnTipCheckoutVerdict {
            outcome: L2ProcessingOutcome::Yellow {
                reason:
                    "Local offender/revocation list is older than 24h; cannot grant 0-RTT Green"
                        .to_string(),
            },
            verified_epoch_id: Some(commit_qc.epoch_id),
            signer_count,
        };
    }

    HmnnTipCheckoutVerdict {
        outcome: L2ProcessingOutcome::Confirmed {
            receipts: Vec::new(),
        },
        verified_epoch_id: Some(commit_qc.epoch_id),
        signer_count,
    }
}

/// Validates a cold `SigningKey` bytes pair from `StoredRoamingPass` without panicking.
pub fn verify_roaming_holder_match(pass: &RoamingPass, holder_sk_bytes: &[u8; 32]) -> bool {
    let sk = SigningKey::from_bytes(holder_sk_bytes);
    let vk: VerifyingKey = sk.verifying_key();
    vk.to_bytes() == pass.holder_pub
}

#[cfg(test)]
mod tests {
    use super::*;
    use curve25519_dalek::{constants::RISTRETTO_BASEPOINT_POINT, scalar::Scalar};
    use ed25519_dalek::Signer;
    use humoco_proto::encode_quarter;
    use humoco_proto::hmnn::{
        BlindedClauseRequest, CellMode, HmnnShardReceipt, IssuerSessionNonces, OperatorEntry,
        QuorumSigBundle, ROAMING_ISSUER_CERT_LEN, ROAMING_PURPOSE_BOTH, RoamingIssuerCert,
        epoch_month_of_utc_secs, issuer_sign_blinded_clause,
    };

    #[test]
    fn test_parse_cell_join_uri_and_rejects_plaintext_non_loopback() {
        let net = [0x42u8; 32];
        let uri = format!(
            "humoco://cell?net={}&url=https%3A%2F%2Fn1.example%3A8443&claim=club-01&server=2&name=DorfMark",
            hex::encode(net)
        );
        let parsed = parse_cell_join_uri(&uri).unwrap();
        assert_eq!(parsed.network_id, net);
        assert_eq!(parsed.bootstrap_url, "https://n1.example:8443");
        assert_eq!(parsed.claim_code.as_deref(), Some("club-01"));
        assert_eq!(parsed.preferred_server_id, Some(2));
        assert_eq!(parsed.cell_name_hint.as_deref(), Some("DorfMark"));

        let bad_http = format!(
            "humoco://cell?net={}&url=http%3A%2F%2Fevil.example",
            hex::encode(net)
        );
        assert!(matches!(
            parse_cell_join_uri(&bad_http),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }

    #[test]
    fn test_verify_onboarding_response_blocks_forged_manifest() {
        let now = 1_795_000_000u64;
        let gov_sk = SigningKey::from_bytes(&[11; 32]);
        let lock_sk = SigningKey::from_bytes(&[21; 32]);
        let root_sk = SigningKey::from_bytes(&[31; 32]);
        let mut r0 = RosterCheckpoint {
            network_id: [0u8; 32],
            epoch_id: 0,
            prev_roster_hash: [0u8; 32],
            protocol_version: 1,
            key_suite: 1,
            cell_mode: CellMode::Active,
            drain_until_quarter: 0,
            issued_at: now,
            roster_valid_until: now + 86_400,
            notice_published_at: 0,
            root_stamp_pub: root_sk.verifying_key().to_bytes(),
            prev_root_stamp_pub: None,
            min_cert_seq: 1,
            max_retention_quarters: 44,
            cell_daily_own_cap: 16_384,
            cell_global_foreign_cap: 8_192,
            custom_partner_caps: Vec::new(),
            revoked_servers: Vec::new(),
            revoked_roaming_origins: Vec::new(),
            snapshot_root: [0u8; 32],
            operators: vec![OperatorEntry {
                gov_pub: gov_sk.verifying_key().to_bytes(),
                lock_pub: lock_sk.verifying_key().to_bytes(),
                base_url: "https://n1.example".to_string(),
            }],
            gov_quorum_sigs: QuorumSigBundle {
                signer_bitmap: 0,
                sigs: Vec::new(),
            },
        };
        let genesis =
            CellGenesis::create_signed(now, [7; 32], "Verein".to_string(), r0, &[&gov_sk]).unwrap();
        let net_id = genesis.verify().unwrap();
        r0 = genesis.initial_roster.clone();

        let manifest = OnboardingManifest::create_signed(
            net_id,
            1,
            now,
            0,
            "Verein".to_string(),
            vec![OnboardingIssuerEntry {
                server_id: 1,
                issuer_url: "https://i1.example".to_string(),
                topup_url: Some("https://i1.example/topup".to_string()),
                register_url: None,
            }],
            &root_sk,
        )
        .unwrap();

        let good_resp = OnboardingResponse {
            genesis: genesis.clone(),
            active_roster: r0.clone(),
            roster_chain: Vec::new(),
            latest_heartbeat: None,
            manifest: Some(manifest.clone()),
        };
        assert_eq!(
            verify_onboarding_response(&net_id, &good_resp, now)
                .unwrap()
                .network_id,
            net_id
        );

        let mut phish = manifest;
        phish.stamp_issuers[0].issuer_url = "https://phishing.example".to_string();
        let bad_resp = OnboardingResponse {
            genesis: genesis.clone(),
            active_roster: r0.clone(),
            roster_chain: Vec::new(),
            latest_heartbeat: None,
            manifest: Some(phish),
        };
        assert!(matches!(
            verify_onboarding_response(&net_id, &bad_resp, now),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Epoch-0 attacker-replaced active_roster with attacker's root_stamp_pub MUST be blocked!
        let attacker_gov = SigningKey::from_bytes(&[77; 32]);
        let attacker_root = SigningKey::from_bytes(&[78; 32]);
        let mut rogue_r0 = r0.clone();
        rogue_r0.root_stamp_pub = attacker_root.verifying_key().to_bytes();
        rogue_r0.operators = vec![OperatorEntry {
            gov_pub: attacker_gov.verifying_key().to_bytes(),
            lock_pub: lock_sk.verifying_key().to_bytes(),
            base_url: "https://evil.example".to_string(),
        }];
        let rogue_hash = rogue_r0.roster_hash().unwrap();
        rogue_r0.gov_quorum_sigs = QuorumSigBundle::from_indexed_sigs(
            1,
            vec![(0, attacker_gov.sign(&rogue_hash).to_bytes())],
        )
        .unwrap();
        let rogue_manifest = OnboardingManifest::create_signed(
            net_id,
            1,
            now,
            0,
            "Evil".to_string(),
            vec![OnboardingIssuerEntry {
                server_id: 1,
                issuer_url: "https://phishing.example".to_string(),
                topup_url: None,
                register_url: None,
            }],
            &attacker_root,
        )
        .unwrap();
        let rogue_resp = OnboardingResponse {
            genesis,
            active_roster: rogue_r0,
            roster_chain: Vec::new(),
            latest_heartbeat: None,
            manifest: Some(rogue_manifest),
        };
        assert!(matches!(
            verify_onboarding_response(&net_id, &rogue_resp, now),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }

    fn make_test_roaming_pass(
        cell_id: [u8; 32],
        m0: u16,
        root_sk: &SigningKey,
    ) -> StoredRoamingPass {
        let roam_sk = SigningKey::from_bytes(&[52; 32]);
        let rcert = RoamingIssuerCert::create_signed(
            cell_id,
            1,
            1,
            m0,
            m0 + 2,
            25_000,
            roam_sk.verifying_key().to_bytes(),
            root_sk,
        )
        .unwrap();
        assert_eq!(rcert.to_bytes().unwrap().len(), ROAMING_ISSUER_CERT_LEN);
        let holder_sk = SigningKey::from_bytes(&[66; 32]);
        let pass = RoamingPass::create_signed(
            cell_id,
            1,
            2,
            1,
            [0x19; 16],
            256,
            ROAMING_PURPOSE_BOTH,
            m0,
            m0,
            holder_sk.verifying_key().to_bytes(),
            &roam_sk,
        )
        .unwrap();
        StoredRoamingPass {
            origin_roam_cert_hex: hex::encode(rcert.to_bytes().unwrap()),
            pass,
            holder_sk_bytes: [66; 32],
            last_debit_seq: 0,
            last_cumulative_spent: 0,
            voided: false,
        }
    }

    #[test]
    fn test_blind_stamp_client_and_roaming_helper_roundtrip() {
        let now = 1_795_000_000u64;
        let m0 = epoch_month_of_utc_secs(now).unwrap();
        let root_sk = SigningKey::from_bytes(&[91; 32]);
        let root_pub = root_sk.verifying_key().to_bytes();
        let cell_id = [0xAA; 32];
        let base_sk = Scalar::from(7_777u64);
        let base_pub = (base_sk * RISTRETTO_BASEPOINT_POINT).compress().to_bytes();
        let cert =
            DelegationCert::create_signed(cell_id, 2, 1, m0, m0 + 2, 2_500, base_pub, &root_sk)
                .unwrap();
        let stored_pass = make_test_roaming_pass(cell_id, m0, &root_sk);
        assert!(verify_roaming_holder_match(
            &stored_pass.pass,
            &stored_pass.holder_sk_bytes
        ));

        let x_attr =
            humoco_proto::hmnn::derive_tweaked_secret(&base_sk, StampPurpose::Postage, m0, 16);
        let mut nonces = [Scalar::ZERO; 4];
        let mut comm_hex = [String::new(), String::new(), String::new(), String::new()];
        for i in 0..4 {
            nonces[i] = Scalar::from(100u64 + i as u64);
            comm_hex[i] = hex::encode(
                (nonces[i] * RISTRETTO_BASEPOINT_POINT)
                    .compress()
                    .to_bytes(),
            );
        }
        let sid = [0x33u8; 16];
        let chal_resp = StampChallengeResponse {
            session_id: hex::encode(sid),
            commitments: comm_hex,
            delegation_cert: hex::encode(cert.to_bytes().unwrap()),
        };

        let (issue_req, unblind) = prepare_blind_stamp_issue_request(
            &chal_resp,
            &root_pub,
            None,
            &cell_id,
            &cell_id,
            &[0x55; 32],
            StampPurpose::Postage,
            m0,
            16,
            now,
            Some((&stored_pass, 1, 16)),
            None,
        )
        .unwrap();
        let req_raw = hex::decode(&issue_req.blinded_msg).unwrap();
        let blinded_req = BlindedClauseRequest::from_bytes(&req_raw).unwrap();
        let resp = issuer_sign_blinded_clause(
            &mut OsRng,
            IssuerSessionNonces {
                nonces,
                epoch_month: m0,
                purpose: StampPurpose::Postage,
                weight_class: 16,
            },
            &x_attr,
            &blinded_req,
        )
        .unwrap();
        let att = finalize_blind_stamp_response(
            &unblind,
            &StampIssueResponse {
                delegation_cert: chal_resp.delegation_cert,
                blind_sig: hex::encode(resp.to_bytes()),
            },
        )
        .unwrap();
        assert_eq!(att.weight_class, 16);
    }

    #[test]
    fn test_blind_stamp_prepare_rejects_bad_root_expired_cert_and_clock_window() {
        let now = 1_795_000_000u64;
        let m0 = epoch_month_of_utc_secs(now).unwrap();
        let root_sk = SigningKey::from_bytes(&[91; 32]);
        let root_pub = root_sk.verifying_key().to_bytes();
        let cell_id = [0xAA; 32];
        let base_sk = Scalar::from(7_777u64);
        let base_pub = (base_sk * RISTRETTO_BASEPOINT_POINT).compress().to_bytes();
        let cert =
            DelegationCert::create_signed(cell_id, 2, 1, m0, m0 + 2, 2_500, base_pub, &root_sk)
                .unwrap();
        let comm_hex = [
            hex::encode([1u8; 32]),
            hex::encode([2u8; 32]),
            hex::encode([3u8; 32]),
            hex::encode([4u8; 32]),
        ];
        let sid = [0x33u8; 16];
        let chal_resp = StampChallengeResponse {
            session_id: hex::encode(sid),
            commitments: comm_hex.clone(),
            delegation_cert: hex::encode(cert.to_bytes().unwrap()),
        };

        assert!(matches!(
            prepare_blind_stamp_issue_request(
                &chal_resp,
                &[0xFF; 32],
                None,
                &cell_id,
                &cell_id,
                &[0x55; 32],
                StampPurpose::Postage,
                m0,
                16,
                now,
                None,
                None,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        let expired_cert =
            DelegationCert::create_signed(cell_id, 2, 1, m0, m0, 2_500, base_pub, &root_sk)
                .unwrap();
        let expired_chal = StampChallengeResponse {
            session_id: hex::encode(sid),
            commitments: comm_hex,
            delegation_cert: hex::encode(expired_cert.to_bytes().unwrap()),
        };
        assert!(matches!(
            prepare_blind_stamp_issue_request(
                &expired_chal,
                &root_pub,
                None,
                &cell_id,
                &cell_id,
                &[0x55; 32],
                StampPurpose::Postage,
                m0 + 1,
                16,
                now + 35 * 86_400,
                None,
                None,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        assert!(matches!(
            prepare_blind_stamp_issue_request(
                &chal_resp,
                &root_pub,
                None,
                &cell_id,
                &cell_id,
                &[0x55; 32],
                StampPurpose::Postage,
                m0 + 2,
                16,
                now,
                None,
                None,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // prev_root_stamp_pub MUST reject a DelegationCert valid past `until_m`
        let rotated_pub = [0xEE; 32];
        assert!(matches!(
            prepare_blind_stamp_issue_request(
                &chal_resp,
                &rotated_pub,
                Some((root_pub, m0)),
                &cell_id,
                &cell_id,
                &[0x55; 32],
                StampPurpose::Postage,
                m0,
                16,
                now,
                None,
                None,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }

    fn build_tip_checkout_fixture(
        now: u64,
    ) -> (
        RosterCheckpoint,
        SigningKey,
        Voucher,
        HmnnAnchorParams,
        CommitQc,
        [u8; 32],
        [u8; 32],
    ) {
        let gov_sk = SigningKey::from_bytes(&[11; 32]);
        let lock_sk = SigningKey::from_bytes(&[21; 32]);
        let root_sk = SigningKey::from_bytes(&[31; 32]);
        let r0_raw = RosterCheckpoint {
            network_id: [0u8; 32],
            epoch_id: 0,
            prev_roster_hash: [0u8; 32],
            protocol_version: 1,
            key_suite: 1,
            cell_mode: CellMode::Active,
            drain_until_quarter: 0,
            issued_at: now,
            roster_valid_until: now + 86_400,
            notice_published_at: 0,
            root_stamp_pub: root_sk.verifying_key().to_bytes(),
            prev_root_stamp_pub: None,
            min_cert_seq: 1,
            max_retention_quarters: 44,
            cell_daily_own_cap: 16_384,
            cell_global_foreign_cap: 8_192,
            custom_partner_caps: Vec::new(),
            revoked_servers: Vec::new(),
            revoked_roaming_origins: Vec::new(),
            snapshot_root: [0u8; 32],
            operators: vec![OperatorEntry {
                gov_pub: gov_sk.verifying_key().to_bytes(),
                lock_pub: lock_sk.verifying_key().to_bytes(),
                base_url: "https://n1.example".to_string(),
            }],
            gov_quorum_sigs: QuorumSigBundle {
                signer_bitmap: 0,
                sigs: Vec::new(),
            },
        };
        let genesis =
            CellGenesis::create_signed(now, [8; 32], "Cell".to_string(), r0_raw, &[&gov_sk])
                .unwrap();
        let net_id = genesis.verify().unwrap();
        let r0 = genesis.initial_roster;

        let creator_id = SigningKey::from_bytes(&[41; 32]);
        let alice = &crate::test_utils::ACTORS.alice;
        let bob = &crate::test_utils::ACTORS.bob;
        let v_data =
            crate::test_utils::create_minuto_voucher_data(crate::models::profile::PublicProfile {
                id: Some(alice.user_id.clone()),
                ..Default::default()
            });
        let mut v = crate::test_utils::create_voucher_for_manipulation(
            v_data,
            &crate::test_utils::MINUTO_STANDARD.0,
            &crate::test_utils::MINUTO_STANDARD.1,
            &alice.identity.signing_key,
        );
        let mut tip_tx = v.transactions[0].clone();
        tip_tx.t_id = bs58::encode([0x77; 32]).into_string();
        tip_tx.prev_hash = bs58::encode([0x78; 32]).into_string();
        tip_tx.sender_ephemeral_pub = Some(
            bs58::encode(SigningKey::from_bytes(&[88; 32]).verifying_key().to_bytes())
                .into_string(),
        );
        tip_tx.recipient_id = bob.user_id.clone();
        v.transactions.push(tip_tx);
        let del_ms = v
            .transactions
            .first()
            .and_then(|t| t.deletable_at.as_deref())
            .and_then(|s| crate::services::utils::parse_timestamp_ms(s).ok())
            .unwrap();
        let retain_q = humoco_proto::quarter_of_timestamp_ms(del_ms).unwrap() + 1;
        let anchor_params = HmnnAnchorParams {
            network_id: net_id,
            creator_root_pub: creator_id.verifying_key().to_bytes(),
            retain_until_quarter: retain_q,
        };
        let aid = anchor_params.anchor_id();
        v.layer2_anchor = Some(aid);
        let tip_ds = derive_challenge_tag_bytes(v.transactions.last().unwrap()).unwrap();
        let tip_slot = humoco_proto::derive_slot(&aid, &tip_ds);
        let hist_ds = derive_challenge_tag_bytes(&v.transactions[0]).unwrap();
        let hist_slot = humoco_proto::derive_slot(&aid, &hist_ds);
        let tip_entry = humoco_proto::LockEntry {
            slot: tip_slot,
            parent_slot: [0u8; 32],
            output_branch: 0,
            depth: 0,
            child_lock: [0x11; 32],
            sender_pubkey: creator_id.verifying_key().to_bytes(),
            receiver_pubkey_hash: [0x22; 32],
            change_pubkey_hash: None,
            causal_sig: [0xAA; 64],
            root_mig_sig: Some([0xBB; 64]),
            encrypted_payload: [0xCC; humoco_proto::HOP_ENCRYPTED_PAYLOAD_LEN],
            pow_nonce: 0,
        };
        let entry_hash = tip_entry.entry_hash().unwrap();
        let rec = HmnnShardReceipt::sign(net_id, 0, tip_slot, entry_hash, now, 0, &lock_sk);
        let qc = CommitQc::from_receipts(&[lock_sk.verifying_key().to_bytes()], &[rec]).unwrap();
        (r0, lock_sk, v, anchor_params, qc, entry_hash, hist_slot)
    }

    #[test]
    fn test_tip_only_0rtt_checkout_fresh_stale_and_revoked_signer() {
        let now = 1_795_000_000u64;
        let (r0, lock_sk, v, anchor_params, qc, entry_hash, _) = build_tip_checkout_fixture(now);
        let empty_revoked = BTreeSet::new();

        let green = evaluate_hmnn_tip_only_checkout(
            &v,
            &anchor_params,
            &qc,
            &r0,
            std::slice::from_ref(&r0),
            &entry_hash,
            &empty_revoked,
            3_600,
            now,
        );
        assert!(matches!(
            green.outcome,
            L2ProcessingOutcome::Confirmed { .. }
        ));
        assert_eq!(green.signer_count, 1);

        // Under-retained anchor_params (< init.deletable_at) MUST be quarantined (WALLET-F1)
        let mut short_params = anchor_params.clone();
        short_params.retain_until_quarter = encode_quarter(2027, 1).unwrap();
        let short_aid = short_params.anchor_id();
        let mut short_v = v.clone();
        short_v.layer2_anchor = Some(short_aid);
        let short_tip_ds =
            derive_challenge_tag_bytes(short_v.transactions.last().unwrap()).unwrap();
        let short_tip_slot = humoco_proto::derive_slot(&short_aid, &short_tip_ds);
        let short_entry = humoco_proto::LockEntry {
            slot: short_tip_slot,
            parent_slot: [0u8; 32],
            output_branch: 0,
            depth: 0,
            child_lock: [0x11; 32],
            sender_pubkey: SigningKey::from_bytes(&[41; 32]).verifying_key().to_bytes(),
            receiver_pubkey_hash: [0x22; 32],
            change_pubkey_hash: None,
            causal_sig: [0xAA; 64],
            root_mig_sig: Some([0xBB; 64]),
            encrypted_payload: [0xCC; humoco_proto::HOP_ENCRYPTED_PAYLOAD_LEN],
            pow_nonce: 0,
        };
        let short_hash = short_entry.entry_hash().unwrap();
        let short_rec = HmnnShardReceipt::sign(
            r0.network_id,
            0,
            short_tip_slot,
            short_hash,
            now,
            0,
            &lock_sk,
        );
        let short_qc =
            CommitQc::from_receipts(&[lock_sk.verifying_key().to_bytes()], &[short_rec]).unwrap();
        let short_verdict = evaluate_hmnn_tip_only_checkout(
            &short_v,
            &short_params,
            &short_qc,
            &r0,
            std::slice::from_ref(&r0),
            &short_hash,
            &empty_revoked,
            3_600,
            now,
        );
        assert!(matches!(
            short_verdict.outcome,
            L2ProcessingOutcome::Quarantined { ref reason }
                if reason.contains("retention invalid")
        ));

        let mut no_del_v = v.clone();
        no_del_v.transactions[0].deletable_at = None;
        let no_del_verdict = evaluate_hmnn_tip_only_checkout(
            &no_del_v,
            &anchor_params,
            &qc,
            &r0,
            std::slice::from_ref(&r0),
            &entry_hash,
            &empty_revoked,
            60,
            now,
        );
        assert!(matches!(
            no_del_verdict.outcome,
            L2ProcessingOutcome::Quarantined { ref reason }
                if reason.contains("missing deletable_at")
        ));

        let mut early_del_v = v.clone();
        early_del_v.transactions[0].deletable_at = Some("2020-01-01T00:00:00Z".to_string());
        let early_del_verdict = evaluate_hmnn_tip_only_checkout(
            &early_del_v,
            &anchor_params,
            &qc,
            &r0,
            std::slice::from_ref(&r0),
            &entry_hash,
            &empty_revoked,
            60,
            now,
        );
        assert!(matches!(
            early_del_verdict.outcome,
            L2ProcessingOutcome::Quarantined { ref reason }
                if reason.contains("precedes voucher valid_until")
        ));

        let stale = evaluate_hmnn_tip_only_checkout(
            &v,
            &anchor_params,
            &qc,
            &r0,
            std::slice::from_ref(&r0),
            &entry_hash,
            &empty_revoked,
            86_401,
            now,
        );
        assert!(matches!(stale.outcome, L2ProcessingOutcome::Yellow { .. }));

        let mut revoked = BTreeSet::new();
        revoked.insert(lock_sk.verifying_key().to_bytes());
        let quar = evaluate_hmnn_tip_only_checkout(
            &v,
            &anchor_params,
            &qc,
            &r0,
            std::slice::from_ref(&r0),
            &entry_hash,
            &revoked,
            60,
            now,
        );
        assert!(matches!(
            quar.outcome,
            L2ProcessingOutcome::Quarantined { .. }
        ));
    }

    #[test]
    fn test_tip_only_0rtt_checkout_blocks_mismatched_hash_hist_slot_and_forged_chain() {
        let now = 1_795_000_000u64;
        let (r0, lock_sk, v, anchor_params, qc, entry_hash, hist_slot) =
            build_tip_checkout_fixture(now);
        let empty_revoked = BTreeSet::new();

        let bad_hash = evaluate_hmnn_tip_only_checkout(
            &v,
            &anchor_params,
            &qc,
            &r0,
            std::slice::from_ref(&r0),
            &[0x44; 32],
            &empty_revoked,
            60,
            now,
        );
        assert!(matches!(
            bad_hash.outcome,
            L2ProcessingOutcome::Quarantined { .. }
        ));

        let hist_rec =
            HmnnShardReceipt::sign(r0.network_id, 0, hist_slot, entry_hash, now, 0, &lock_sk);
        let hist_qc =
            CommitQc::from_receipts(&[lock_sk.verifying_key().to_bytes()], &[hist_rec]).unwrap();
        let bad_hist = evaluate_hmnn_tip_only_checkout(
            &v,
            &anchor_params,
            &hist_qc,
            &r0,
            std::slice::from_ref(&r0),
            &entry_hash,
            &empty_revoked,
            60,
            now,
        );
        assert!(matches!(
            bad_hist.outcome,
            L2ProcessingOutcome::Quarantined { .. }
        ));

        let attacker_gov = SigningKey::from_bytes(&[73; 32]);
        let mut forged_r0 = r0.clone();
        forged_r0.operators = vec![OperatorEntry {
            gov_pub: attacker_gov.verifying_key().to_bytes(),
            lock_pub: lock_sk.verifying_key().to_bytes(),
            base_url: "https://forged.example".to_string(),
        }];
        let fd = forged_r0.roster_hash().unwrap();
        forged_r0.gov_quorum_sigs =
            QuorumSigBundle::from_indexed_sigs(1, vec![(0, attacker_gov.sign(&fd).to_bytes())])
                .unwrap();
        let bad_chain = evaluate_hmnn_tip_only_checkout(
            &v,
            &anchor_params,
            &qc,
            &r0,
            &[forged_r0],
            &entry_hash,
            &empty_revoked,
            60,
            now,
        );
        assert!(matches!(
            bad_chain.outcome,
            L2ProcessingOutcome::Quarantined { .. }
        ));
    }

    #[test]
    fn test_verify_onboarding_epoch_1_chain_and_forged_jump() {
        let now = 1_795_000_000u64;
        let gov0 = SigningKey::from_bytes(&[11; 32]);
        let gov_swap = SigningKey::from_bytes(&[12; 32]);
        let lock_sk = SigningKey::from_bytes(&[21; 32]);
        let root_sk = SigningKey::from_bytes(&[31; 32]);
        let r0_raw = RosterCheckpoint {
            network_id: [0u8; 32],
            epoch_id: 0,
            prev_roster_hash: [0u8; 32],
            protocol_version: 1,
            key_suite: 1,
            cell_mode: CellMode::Active,
            drain_until_quarter: 0,
            issued_at: now,
            roster_valid_until: now + 86_400,
            notice_published_at: 0,
            root_stamp_pub: root_sk.verifying_key().to_bytes(),
            prev_root_stamp_pub: None,
            min_cert_seq: 1,
            max_retention_quarters: 44,
            cell_daily_own_cap: 16_384,
            cell_global_foreign_cap: 8_192,
            custom_partner_caps: Vec::new(),
            revoked_servers: Vec::new(),
            revoked_roaming_origins: Vec::new(),
            snapshot_root: [0u8; 32],
            operators: vec![OperatorEntry {
                gov_pub: gov0.verifying_key().to_bytes(),
                lock_pub: lock_sk.verifying_key().to_bytes(),
                base_url: "https://n1.example".to_string(),
            }],
            gov_quorum_sigs: QuorumSigBundle {
                signer_bitmap: 0,
                sigs: Vec::new(),
            },
        };
        let genesis =
            CellGenesis::create_signed(now, [7; 32], "Verein".to_string(), r0_raw, &[&gov0])
                .unwrap();
        let net_id = genesis.verify().unwrap();
        let r0 = genesis.initial_roster.clone();

        // Epoch 1 with 0-day SwapGovKey (notice_published_at == 0)
        let mut r1 = r0.clone();
        r1.epoch_id = 1;
        r1.prev_roster_hash = r0.roster_hash().unwrap();
        r1.issued_at = now + 60;
        r1.roster_valid_until = now + 86_460;
        r1.operators[0].gov_pub = gov_swap.verifying_key().to_bytes();
        let d1 = r1.roster_hash().unwrap();
        r1.gov_quorum_sigs =
            QuorumSigBundle::from_indexed_sigs(1, vec![(0, gov0.sign(&d1).to_bytes())]).unwrap();

        let manifest = OnboardingManifest::create_signed(
            net_id,
            1,
            now,
            0,
            "Verein".to_string(),
            vec![OnboardingIssuerEntry {
                server_id: 1,
                issuer_url: "https://i1.example".to_string(),
                topup_url: None,
                register_url: None,
            }],
            &root_sk,
        )
        .unwrap();

        let ok_resp = OnboardingResponse {
            genesis: genesis.clone(),
            active_roster: r1.clone(),
            roster_chain: vec![r0.clone(), r1.clone()],
            latest_heartbeat: None,
            manifest: Some(manifest.clone()),
        };
        assert_eq!(
            verify_onboarding_response(&net_id, &ok_resp, now + 60)
                .unwrap()
                .active_roster
                .epoch_id,
            1
        );

        // Missing chain for epoch 1 active_roster -> SecurityViolation
        let missing_chain_resp = OnboardingResponse {
            genesis,
            active_roster: r1,
            roster_chain: Vec::new(),
            latest_heartbeat: None,
            manifest: Some(manifest),
        };
        assert!(matches!(
            verify_onboarding_response(&net_id, &missing_chain_resp, now + 60),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }

    #[test]
    fn test_prepare_blind_stamp_cross_cell_postage_vs_create() {
        let now = 1_795_000_000u64;
        let m0 = epoch_month_of_utc_secs(now).unwrap();
        let root_sk = SigningKey::from_bytes(&[91; 32]);
        let root_pub = root_sk.verifying_key().to_bytes();
        let home_cell = [0xAA; 32];
        let target_cell = [0xBB; 32];
        let base_pub = (Scalar::from(7_777u64) * RISTRETTO_BASEPOINT_POINT)
            .compress()
            .to_bytes();
        let cert =
            DelegationCert::create_signed(home_cell, 1, 1, m0, m0 + 2, 2_500, base_pub, &root_sk)
                .unwrap();
        let chal = StampChallengeResponse {
            session_id: hex::encode([0x33u8; 16]),
            commitments: [
                hex::encode(
                    (Scalar::from(1u64) * RISTRETTO_BASEPOINT_POINT)
                        .compress()
                        .to_bytes(),
                ),
                hex::encode(
                    (Scalar::from(2u64) * RISTRETTO_BASEPOINT_POINT)
                        .compress()
                        .to_bytes(),
                ),
                hex::encode(
                    (Scalar::from(3u64) * RISTRETTO_BASEPOINT_POINT)
                        .compress()
                        .to_bytes(),
                ),
                hex::encode(
                    (Scalar::from(4u64) * RISTRETTO_BASEPOINT_POINT)
                        .compress()
                        .to_bytes(),
                ),
            ],
            delegation_cert: hex::encode(cert.to_bytes().unwrap()),
        };

        // Cross-cell POSTAGE succeeds
        let (_, unblind) = prepare_blind_stamp_issue_request(
            &chal,
            &root_pub,
            None,
            &home_cell,
            &target_cell,
            &[0x55; 32],
            StampPurpose::Postage,
            m0,
            16,
            now,
            None,
            Some("tok"),
        )
        .unwrap();
        assert_eq!(unblind.target_cell_id, target_cell);

        // Cross-cell CREATE is blocked
        assert!(matches!(
            prepare_blind_stamp_issue_request(
                &chal,
                &root_pub,
                None,
                &home_cell,
                &target_cell,
                &[0x55; 32],
                StampPurpose::Create,
                m0,
                128,
                now,
                None,
                Some("tok"),
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
    }

    #[test]
    fn test_roaming_seq_resync_enforces_signed_receipt_and_bounds() {
        let now = 1_795_000_000u64;
        let m0 = epoch_month_of_utc_secs(now).unwrap();
        let root_sk = SigningKey::from_bytes(&[91; 32]);
        let cell_id = [0xAA; 32];
        let sp = make_test_roaming_pass(cell_id, m0, &root_sk);
        let pass_id = sp.pass.pass_id;
        let holder_sk = sp.holder_signing_key();
        let mut acct = HmnnCellAccount {
            network_id: cell_id,
            cell_name: "Test".to_string(),
            cell_tier: 1,
            root_stamp_pub: root_sk.verifying_key().to_bytes(),
            prev_root_stamp_pub: None,
            notary_urls: Vec::new(),
            primary_server_id: 1,
            issuers: Vec::new(),
            auth_token: "tok".to_string(),
            initial_granted_units: 512,
            total_available_units: 512,
            escrowed_units: 256,
            overdraft_debt_units: 0,
            cert_valid_until_month: m0 + 2,
            roaming_passes: vec![sp.clone()],
            pending_retry: None,
            active_roster: None,
            joined_at_utc: now,
            last_quota_refresh_utc: now,
        };

        let make_err = |seq: u32, spent: u32, receipt: Option<RoamingDebitReceipt>| HmnnErrorBody {
            error: "roaming_seq_mismatch".to_string(),
            message: "mismatch".to_string(),
            retry_after: None,
            min_entry_hex: None,
            max_entry_hex: None,
            last_debit_seq: Some(seq),
            last_cumulative_spent: Some(spent),
            remaining_units: Some(256u32.saturating_sub(spent)),
            last_debit_receipt: receipt,
        };

        // Unsigned 409 for seq == 0 & spent == 0 allowed iff local seq == 0; non-zero spent rejected
        acct.apply_roaming_seq_resync(&pass_id, &make_err(0, 0, None), 16)
            .unwrap();
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(0, 16, None), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(1, 16, None), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Forged receipt signature & mismatched error-body fields rejected
        let wrong_sk = SigningKey::from_bytes(&[99; 32]);
        let bad_rec = RoamingDebitReceipt::create_signed(pass_id, 2, 1, 16, [1; 16], &wrong_sk);
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(1, 16, Some(bad_rec)), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
        let mismatch_rec =
            RoamingDebitReceipt::create_signed(pass_id, 2, 1, 32, [1; 16], &holder_sk);
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(1, 16, Some(mismatch_rec)), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Valid signed receipt accepted (monotonic spent == previous allowed)
        let rec2 = RoamingDebitReceipt::create_signed(pass_id, 2, 2, 64, [2; 16], &holder_sk);
        acct.apply_roaming_seq_resync(&pass_id, &make_err(2, 64, Some(rec2)), 16)
            .unwrap();
        assert_eq!(acct.roaming_passes[0].last_debit_seq, 2);
        assert_eq!(acct.roaming_passes[0].last_cumulative_spent, 64);

        // Unsigned seq=0 rejected once local seq > 0; spent rollback & seq rollback rejected
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(0, 0, None), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
        let rec1 = RoamingDebitReceipt::create_signed(pass_id, 2, 1, 16, [3; 16], &holder_sk);
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(1, 16, Some(rec1)), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
        let spent_back = RoamingDebitReceipt::create_signed(pass_id, 2, 3, 32, [3; 16], &holder_sk);
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(3, 32, Some(spent_back)), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Exact max_units boundary (240 + 16 == 256) accepted; overflow (241 + 16 > 256) rejected
        let rec_exact = RoamingDebitReceipt::create_signed(pass_id, 2, 3, 240, [4; 16], &holder_sk);
        acct.apply_roaming_seq_resync(&pass_id, &make_err(3, 240, Some(rec_exact)), 16)
            .unwrap();
        let rec_over = RoamingDebitReceipt::create_signed(pass_id, 2, 4, 241, [5; 16], &holder_sk);
        assert!(matches!(
            acct.apply_roaming_seq_resync(&pass_id, &make_err(4, 241, Some(rec_over)), 16),
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(_)
            ))
        ));
    }

    #[test]
    fn test_verify_and_extract_roaming_passes_checks_cert_and_holder() {
        let now = 1_795_000_000u64;
        let m0 = epoch_month_of_utc_secs(now).unwrap();
        let root_sk = SigningKey::from_bytes(&[91; 32]);
        let root_pub = root_sk.verifying_key().to_bytes();
        let cell_id = [0xAA; 32];
        let sp = make_test_roaming_pass(cell_id, m0, &root_sk);
        let holder_pairs = vec![(sp.holder_sk_bytes, sp.pass.holder_pub)];

        let policy = StampTrustPolicy {
            cell_id,
            root_stamp_pub: root_pub,
            prev_root_stamp_pub: None,
            min_cert_seq: 1,
            revoked_servers: &[],
            revoked_roaming_origins: &[],
        };
        let extracted = verify_and_extract_roaming_passes_with_policy(
            Some(&sp.origin_roam_cert_hex),
            std::slice::from_ref(&sp.pass),
            &holder_pairs,
            &policy,
            1,
            now,
        )
        .unwrap();
        assert_eq!(extracted.len(), 1);
        assert_eq!(extracted[0].pass, sp.pass);

        // Wrong primary_server_id rejected
        assert!(matches!(
            verify_and_extract_roaming_passes_with_policy(
                Some(&sp.origin_roam_cert_hex),
                std::slice::from_ref(&sp.pass),
                &holder_pairs,
                &policy,
                2,
                now,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Forged pass signature rejected
        let mut forged_pass = sp.pass.clone();
        forged_pass.origin_sig[0] ^= 0xFF;
        assert!(matches!(
            verify_and_extract_roaming_passes_with_policy(
                Some(&sp.origin_roam_cert_hex),
                &[forged_pass],
                &holder_pairs,
                &policy,
                1,
                now,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Unmatched holder_pub rejected
        assert!(matches!(
            verify_and_extract_roaming_passes_with_policy(
                Some(&sp.origin_roam_cert_hex),
                std::slice::from_ref(&sp.pass),
                &[([0x11; 32], [0x22; 32])],
                &policy,
                1,
                now,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Duplicate holder_pub rejected (WALLET-F11)
        assert!(matches!(
            verify_and_extract_roaming_passes_with_policy(
                Some(&sp.origin_roam_cert_hex),
                &[sp.pass.clone(), sp.pass.clone()],
                &holder_pairs,
                &policy,
                1,
                now,
            ),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // Wrapper uses wall-clock UTC instead of untrusted passes[0].valid_from_month
        let backdated_m = humoco_proto::hmnn::encode_epoch_month(2020, 1).unwrap();
        let old_sp = make_test_roaming_pass(cell_id, backdated_m, &root_sk);
        let old_holder_pairs = vec![(old_sp.holder_sk_bytes, old_sp.pass.holder_pub)];
        let backdated_err = verify_and_extract_roaming_passes(
            Some(&old_sp.origin_roam_cert_hex),
            std::slice::from_ref(&old_sp.pass),
            &old_holder_pairs,
            &root_pub,
            None,
            &cell_id,
            1,
        )
        .unwrap_err();
        assert!(matches!(
            backdated_err,
            VoucherCoreError::Validation(ValidationError::SecurityViolation(ref msg))
                if msg.contains("expired") || msg.contains("not valid") || msg.contains("Roaming")
        ));
    }

    #[test]
    fn p4_url_validation_and_primary_issuer_switch_invariants() {
        // WALLET-F4: query/fragment/userinfo rejected; https allowed
        assert_eq!(
            validate_cell_http_url("https://cell.example.org").unwrap(),
            "https://cell.example.org"
        );
        assert!(matches!(
            validate_cell_http_url("https://cell.example.org?evil=1"),
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(_)
            ))
        ));
        assert!(matches!(
            validate_cell_http_url("https://cell.example.org#frag"),
            Err(VoucherCoreError::Validation(
                ValidationError::InvalidTransaction(_)
            ))
        ));
        assert!(matches!(
            validate_cell_http_url("https://user:pass@cell.example.org"),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));
        assert!(matches!(
            validate_cell_http_url("http://evil.example.org"),
            Err(VoucherCoreError::Validation(
                ValidationError::SecurityViolation(_)
            ))
        ));

        // WALLET-F10: switch_primary_issuer no-op on same ID, clears token/balance on change,
        // and ordered_issuer_candidates allows roaming pass targeting new primary while token is empty.
        let now = humoco_proto::hmnn::ymd_first_utc_secs(2026, 10).unwrap() + 86_400;
        let m0 = epoch_month_of_utc_secs(now).unwrap();
        let root_sk = SigningKey::from_bytes(&[92; 32]);
        let cell_id = [0xCC; 32];
        let sp = make_test_roaming_pass(cell_id, m0, &root_sk);
        let target_id = sp.pass.target_server_id;
        let mut acct = HmnnCellAccount {
            network_id: cell_id,
            cell_name: "P4Cell".to_string(),
            cell_tier: 1,
            root_stamp_pub: root_sk.verifying_key().to_bytes(),
            prev_root_stamp_pub: None,
            notary_urls: vec!["https://n1.example".to_string()],
            primary_server_id: 1,
            issuers: vec![
                HmnnIssuerEndpoint {
                    server_id: 1,
                    issuer_url: "https://i1.example".to_string(),
                    register_url: None,
                    topup_url: None,
                },
                HmnnIssuerEndpoint {
                    server_id: target_id,
                    issuer_url: "https://i2.example".to_string(),
                    register_url: None,
                    topup_url: None,
                },
            ],
            auth_token: "secret-old-token".to_string(),
            initial_granted_units: 512,
            total_available_units: 400,
            escrowed_units: 256,
            overdraft_debt_units: 16,
            cert_valid_until_month: m0 + 2,
            roaming_passes: vec![sp],
            pending_retry: None,
            active_roster: None,
            joined_at_utc: now,
            last_quota_refresh_utc: now,
        };
        // No-op on same ID preserves token and balance
        acct.switch_primary_issuer(1).unwrap();
        assert_eq!(acct.auth_token, "secret-old-token");
        assert_eq!(acct.total_available_units, 400);

        // Switching to target_id clears token & balance and keeps roaming pass usable
        acct.switch_primary_issuer(target_id).unwrap();
        assert_eq!(acct.primary_server_id, target_id);
        assert!(acct.auth_token.is_empty());
        assert_eq!(acct.total_available_units, 0);
        assert_eq!(acct.initial_granted_units, 0);
        assert_eq!(acct.escrowed_units, 0);
        assert_eq!(acct.overdraft_debt_units, 0);
        let cands = acct.ordered_issuer_candidates(m0, StampPurpose::Postage, 4);
        assert_eq!(cands.len(), 1);
        assert!(
            matches!(cands[0], OrderedIssuerCandidate::Roaming { server_id, .. } if server_id == target_id)
        );
    }
}
