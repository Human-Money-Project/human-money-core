# Post-Audit Design-Intent & False-Positive Triage

> **Mandatory Second-Pass Filter:** This triage step MUST be executed at the end of every AI audit run, *after* candidate vulnerabilities are identified and *before* any code modifications or PR submissions are made.

---

## 🎯 Purpose & Threat-Model Realities

Automated AI security auditors often evaluate code using generic web, cloud, or centralized ledger security heuristics (e.g., OWASP, CWE-359 *"Information Disclosure in Logs"*). In conventional systems, any identity retained in a log or memory struct is flagged as a privacy defect.

In **`human-money-core`**, this assumption is frequently false:
* **Decentralized Offline Cash:** The system operates without central mempools or real-time global consensus.
* **Hop-by-Hop Offline Forensics:** Offline double-spends and fraud can **only** be investigated post-hoc by following the chain of custody hop-by-hop ($A \to B \to C$).
* **Encrypted Sealed Storage:** The local wallet event ledger is encrypted at rest (PBKDF2 + ChaCha20-Poly1305) and protected by `WalletSeal`. It is **never** transmitted across the network.
* **Intentional Retention:** Retaining the immediate counterparty DID in local event logs (`TransferSent`/`TransferReceived`) is a **critical functional requirement** for offline dispute resolution, not a transport leak.

Blindly "fixing" such findings destroys vital offline resilience and breaks core system architecture.

---

## 📚 Required Reference Materials

Before triaging findings, the auditor MUST inspect:
1. [`docs/security/PRIVACY_FAQ.md`](../PRIVACY_FAQ.md) — Comprehensive FAQ on Stealth Mode, sender verification, and offline forensics.
2. [`docs/security/sst_v4_regression_hardening.md`](../sst_v4_regression_hardening.md) — SST V4 authorization domain, line derivation, and victim disclosure contracts.
3. [`docs/usage/wallet-backups.md`](../../usage/wallet-backups.md) — Transport-independent differential backup and staged recovery contracts.
4. [`.agents/skills/design-decisions/SKILL.md`](../../../.agents/skills/design-decisions/SKILL.md) — Architectural decisions and trade-offs.
5. [`docs/security/THREAT_MODEL.md`](../THREAT_MODEL.md) — Security boundaries and attacker capabilities.

---

## 🏛️ Key Intentional Architectural Invariants (v0.5.6+)

Auditors must evaluate findings against these non-negotiable architectural invariants:

### 1. Layer-1 Sovereignty & Opaque `layer2_anchor` (`CORE-019`, Non-Negotiable)
- **Invariant:** The Layer-1 Voucher Deed (`ProofChain`) is the sovereign cryptographic bedrock (using immutable raw L1 `did:key` creator/endorser IDs; key rotation lives off-chain in `humoco-wot` ADR-09 `KeySuccessorAttestation`). Layer 2 (`humoco-sync` Sync-Lock committees) is strictly an auxiliary, blind collision lock registry. `Voucher.layer2_anchor: Option<[u8; 32]>` commits immutably into `voucher_id` and guarantor signatures without any Core L1 interpretation of L2 contents.
- **Rule:** NEVER alter L1 transaction schemas, cryptographic hashes, or fraud-trap commitments to accommodate Layer 2 or external specifications. Layer 2 must always adapt to Core via DTO adapters, never vice versa. Findings demanding L1 schema changes for L2 convenience or L1 parsing of `layer2_anchor` are `[FALSE POSITIVE / MISINTERPRETATION]`.

### 2. L2 Idempotent Conflict Retries (`existing_lock.t_id == local_t_id`)
- **Invariant:** When handling an L2 Conflict verdict, if the conflict transaction ID matches the local transaction ID, it represents an idempotent retry (Success), NOT a double-spend attempt.
- **Rule:** A matching transaction ID means the local wallet's own prior transmission succeeded and was registered. Flagging this as an unquarantined conflict is an `[INTENTIONAL DESIGN REQUIREMENT]` (idempotent retry).

### 3. Local Counterparty Retention in Stealth Mode (HMSEC-SA06-05)
- **Invariant:** Direct counterparty DIDs are intentionally retained in local encrypted wallet events (`TransferSent`/`TransferReceived`) even in Stealth Mode to support vital hop-by-hop double-spend forensics in offline decentralized networks.
- **Rule:** This data is stored strictly in local encrypted files (`wallet.events`) and is NEVER serialized into transit bundles or voucher chains. Flagging this as CWE-359 or information leakage is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 4. Z01 Fail-Closed Checkout Observation vs. Automatic Goods Release
- **Invariant:** A verified Sync-Lock L2 observation (quorum-signed `LockReceipt` / `AnchorManifest` Green-Rule verification) is purely a mathematical observation of lock state.
- **Rule:** Automatic goods release strictly requires the unforgeable crate-internal `DurablePurchaseBinding` capability token (Z08 durable purchase state). Caller-supplied context or proof verification alone can never authorize goods release. Flagging the denial of automatic release without `DurablePurchaseBinding` as a bug is a `[FALSE POSITIVE / MISINTERPRETATION]`.

### 5. SST V5 Autonomous Trap Extraction & Two-Hop Stealth Boundary (`#1b`)
- **Invariant:** Public shards bind $(E = X + hG, C = X + hB)$ with zero-knowledge `HMC_TX_AUTH_V5` Sigma proofs; conflicting spends allow autonomous public-key extraction of $X$ without requiring victim disclosure. In Stealth Mode (`sender_id: None`), hops `i > 1` omit historical sender DIDs while direct 1-hop sender identity is verified over the encrypted transport envelope/channel.
- **Rule:** Flagging missing historical sender DIDs on hops `i > 1` in Stealth Mode or the absence of global ledger/ZK history certificates is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 6. Zero-Network Decoupled Core & Backup Transport Independence
- **Invariant:** Core functions perform zero network I/O. Differential backup operations (`create_differential_backup`, `inspect_backup`, `restore_backup`) are transport-independent.
- **Rule:** Applications provide external storage and network transport. Restored wallets bind fresh device recovery epochs and generate L2 reconciliation queries for the application layer to execute out-of-band. Because Core performs zero network I/O and static HTTP 404 responses on PHP shared hosting cannot be cryptographically signed, the trusted in-process host passes observed `ObservedSlotState::ConfirmedEmpty` 404 counts while Core validates committee quorum-intersection geometry against the verified `AnchorManifest` (including during `ReceiveOnly` PIN-login background reconciliation). Flagging core for not performing automatic cloud sync/network lookups or accepting host-supplied `ConfirmedEmpty` counts is a `[FALSE POSITIVE / MISINTERPRETATION]`.

### 7. Optional Encrypted Mnemonic Vault & Secondary Key Slot (`CORE-015` / `CORE-017`)
- **Invariant:** When `retain_mnemonic == true` (Standard Mode), encrypted BIP-39 mnemonic entropy is isolated in `MnemonicVaultPayload` under a master-password-derived `vault_key` (`ZeroizeOnDrop` in RAM, never storing external 25th-word BIP-39 passphrases, preserved across `wallet.save()`, `MnemonicOnly` backups, and `restore_backup`) and only exposed via strictly password-verified `AppService::export_mnemonic`. Device-local secondary access uses the hidden sidecar `.secondary_auth.json` (`SecondaryKeySlot` with AEAD-bound `SecondaryScope::{DailyPay, ReceiveOnly}`), intentionally excluded from `StorageIntegrityRecord` manifests and cross-device backups so secondary credentials can never unwrap recovery secrets or leak across devices. Both `DailyPay` and `ReceiveOnly` intentionally share `file_key` and `signing_key` (required locally for E2E bundle decryption and `WalletSeal`/`StorageIntegrityRecord` signing), so `encrypted_scope_payload` protects against blind/cross-profile tampering while `ReceiveOnly` (companion writes without deletes, read-only identity access for stealth queries), `DailyPay` (daily transfers and existing draft management), and `Full` (minting, guarantor co-signing, mnemonic export) act as in-process `AppService` policy boundaries.
- **Rule:** Flagging encrypted mnemonic vault retention, `MnemonicOnly` backup preservation, the intentional exclusion of `.secondary_auth.json` from integrity manifests/backups, or `file_key`/`signing_key` sharing and in-process `ReceiveOnly`/`DailyPay` operations (companion writes, incoming detached-signature draft attachment, read-only `with_wallet_and_identity`) as a defect is an `[INTENTIONAL DESIGN REQUIREMENT]` (only unauthenticated export, secondary-session vault unwrap, plaintext persistence, missing zeroization, or `ReceiveOnly` blob deletions/transfers is a defect).

### 8. Opaque Contact-Card & Encrypted WoT Sync Piggybacking (`CORE-010` / `CORE-014`)
- **Invariant:** `TransactionBundle` supports optional integrity-signed `wot_sync_json` (`<= 64 KiB`, E2E-encrypted by the caller) and `contact_card_json` (`<= 8 KiB` enforced on send). On receive, `bundle_id` and `sender_signature` are verified over the received payload *first*, and an oversized `contact_card_json` (`> 8192` bytes) is intentionally discarded (`None`) post-verification so valid payments never fail due to contact-card bloat.
- **Rule:** Flagging the post-signature discard of oversized `contact_card_json` on receive as "ignoring size validation" is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 9. Multi-Recipient `TrialDecryption` Containers (`CORE-011`)
- **Invariant:** `SecureContainer` allows up to `MAX_RECIPIENTS = 256` (`MAX_RECIPIENT_SLOTS = 257` preserving sender Double-Key-Wrapping) so a single encrypted `.wot` `TrustAssertion` container can address Dunbar-scale contacts without file passwords.
- **Rule:** Flagging up to 257 wrapped recipient key slots in `TrialDecryption` mode as unintended header bloat is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 10. Unbound `Voucher.signatures` for Asynchronous Detached Co-Signing
- **Invariant:** `Voucher.signatures` is intentionally excluded from `voucher_id` (`identity.rs`) and transaction `prev_hash` (`chain.rs`) so guarantors and co-signers can produce and attach `DetachedSignature`s asynchronously offline without invalidating `voucher_id` or active chains; each signature binds `(voucher_id, init_t_id)` (creator binds `init_tx_hash`) and is enforced by standard role bounds, `required_signatures`, and CEL rules. Forging real guarantors is prevented by Ed25519, unknown Sybil signatures yield 0% WoT trust, and stripping real guarantors only degrades the holder's own acceptance (`VoucherAlreadyInCirculation` is a local UX/consistency guard).
- **Rule:** Flagging the exclusion of `Voucher.signatures` from `voucher_id` or `prev_hash` as an integrity defect is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 11. Cold-Empty Cosigner Rotations & Non-Blocking `cosigner_protection_reduced` Checkout Warnings
- **Invariant:** Cold-empty cosigner bucket rotations (zero root entries across `Q_old` snapshots) legitimately yield `bound_root_slot: None` in `humoco_proto::rotation::resolve_import_union`; `humoco-sync` keeps `ticket_admitted = false` so first-write admission still enforces `bound_root_slot.is_some()`, while any QC-confirmed root survives via quorum intersection. Furthermore, `cosigner_protection_reduced` triggers automatic co-signer veto during timelock, transparent UI warnings (`manifest.has_reduced_cosigner_protection()`), and fails closed in Green-Rule checkout by downgrading remaining `Cosigner(_)` seats to Creator isolation (Yellow unless independently pinned).
- **Rule:** Flagging cold-empty `bound_root_slot: None` in `resolve_import_union` as a defect is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 12. Post-Expiry Courtesy Redemption vs. Strict Guarantor Claims (`#2a` / `#9`)
- **Invariant:** Creator redemptions (`redeem`) are intentionally permitted past `voucher.valid_until` (bounded by courtesy/archive policy) so holders are not stranded with expired local vouchers, whereas transfers, splits, and fallback guarantor `claim` transactions cease strictly at `valid_until`.
- **Rule:** Flagging post-expiry `redeem` permissibility (within its bounded window) or expiry-bounded guarantor liability as a defect is an `[INTENTIONAL DESIGN REQUIREMENT]`.

### 13. Non-Blocking Guarantor Reputation, WASM Decoupling & Dust/Key Derivation
- **Invariant:** Ingress and L2 checkout hard-block `KnownOffender` direct `sender_id` and voucher `creator`, while leaving secondary guarantor reputation, missing WoT paths, deterministic HKDF change-key derivation (`"change_seed"`), `sanitize_user_id` input normalization, and pure-WASM storage/network omission as deliberate design boundaries (*"Trust people, verify math"*).
- **Rule:** Flagging any of those boundaries is a `[FALSE POSITIVE / MISINTERPRETATION]` or `[INTENTIONAL DESIGN REQUIREMENT]`.

### 14. Launch-Sync Collusion Boundary vs. L1 Schema Purity (`#1a`)
- **Invariant:** Launch `humoco-sync` committees remain purely an L2 mechanism referenced via the opaque 32-byte `Voucher.layer2_anchor` (`CORE-019`); `VoucherSignature` carries no L2 committee-seat fields (`layer2_cosigner_pub`). Under Launch-Sync trust assumptions, `effective_trusted_servers_for_entries` uses one `has_trusted_guarantor` trust gate per voucher, while intentional multi-server or strawman-cosigner collusion is deterred over time by autonomous Layer-1 SST-V5 exposure in the real-world social network (with `human-money-node` / HMNN v2 providing the future neutral strangers-only upgrade path per `ADR-001`). Post-circulation guarantor signature stripping when `layer2_anchor.is_some()` is blocked via `#1b`.
- **Rule:** Demanding a `VoucherSignature` L1 schema extension (`layer2_cosigner_pub`) or per-cosigner seat binding in `Voucher.signatures` for Launch-Sync is an `[INTENTIONAL DESIGN REQUIREMENT]` (`CORE-019` / Launch-Sync collusion boundary).

### 15. `Core -> WoT` Direction & Canonical Double-Spend Storage (`#9`)
- **Invariant:** `human-money-core` sits below `humoco-wot`: Core detects equivocation/double-spending locally via canonical `proof_store` (`ProofOfDoubleSpend`) and `witness_proof_store` (`WitnessProofStore`) and produces portable proofs consumed upstream by `humoco-wot` / `human-money-app` (`check_reputation`, `ServerOffenderList`), rather than Core pulling `TrustProvider` back down into `conflict_manager`.
- **Rule:** Flagging Core's lack of an upward `TrustProvider` dependency in `conflict_manager` as an architectural gap is a `[FALSE POSITIVE / MISINTERPRETATION]`.

---

## 🔍 The 4-Step Triage Questionnaire

For **every** candidate finding produced by an audit module, answer the following four questions:

### 1. Threat-Actor Boundary Analysis
* **Question:** Is the alleged "leak" exposed to an untrusted third party (network eavesdropper, gossip peer, downstream voucher recipient), or does it remain strictly inside the local wallet owner's encrypted storage?
* **Rule:** If the data is only stored in local encrypted files (`WalletEvent`, sealed state) and never serialized into outgoing transit envelopes or voucher transaction chains, it is **local state**, NOT a network privacy vulnerability.

### 2. Offline Resilience & Dispute Resolution
* **Question:** Would removing or modifying this data make it impossible for users to manually prove or reconstruct who transacted with them in an offline double-spend investigation?
* **Rule:** In an offline P2P system, direct transacting peers must have cryptographic proof of their immediate 1-hop exchange. Features that enable offline fraud attribution are intentional and indispensable.

### 3. Established Architectural Decision Check
* **Question:** Is this behavior explicitly documented in `design-decisions`, `PRIVACY_FAQ.md`, `sst_v4_regression_hardening.md`, `wallet-backups.md`, or an ADR?
* **Rule:** If the behavior was deliberately designed to satisfy a documented system requirement, it is **INTENTIONAL**.

### 4. Functional Trade-Off Evaluation
* **Question:** What functional capability would be permanently broken or degraded if this code were altered?
* **Rule:** If the "fix" eliminates a core offline or cryptographic feature to satisfy an overly generic CWE classification, the finding is a **false positive**.

---

## 🏷️ Triage Classification Outcomes

Classify every candidate finding into one of the following three outcomes:

### Outcome A: `[CONFIRMED VULNERABILITY]`
* **Definition:** A genuine security flaw that breaks mathematical invariants, allows remote code execution / DoS panics, permits unauthorized minting/spending, or leaks plaintext identity keys across the public network transport layer.
* **Action:** Implement a Fail-First TDD test (reproduction), apply the minimal robust fix, and verify that the full test suite passes.

### Outcome B: `[INTENTIONAL DESIGN REQUIREMENT]`
* **Definition:** Behavior flagged by standard CWE/OWASP rules that is actually a necessary architectural feature for offline decentralized cash, local forensics, or cryptographic integrity.
* **Action:** 
  1. **DO NOT MODIFY** the operational logic.
  2. **Improve Code Documentation:** Add clear architectural comments in the source code explaining *why* this behavior is intentional and why it is not a security vulnerability.
  3. **Add Invariant Test:** Write an automated test asserting that this required behavior remains intact (with clear failure messages if anyone tries to remove it in the future).
  4. **Document in FAQ/ADR:** Reference the finding in `docs/security/PRIVACY_FAQ.md` or an Architecture Decision Record.

### Outcome C: `[FALSE POSITIVE / MISINTERPRETATION]`
* **Definition:** The finding is based on an incorrect reading of the code, a mistaken assumption about cryptography, or a scenario that is already structurally impossible.
* **Action:** Discard the finding with a concise rationale.

---

## 📋 Triage Report Template

Include this summary at the conclusion of every audit report:

```markdown
### Post-Audit Design-Intent Triage Summary

| Finding ID | Suspected CWE | Triage Outcome | Rationale / Architectural Requirement | Action Taken |
| :--- | :--- | :--- | :--- | :--- |
| AUDIT-01-01 | CWE-347 | `[INTENTIONAL DESIGN REQUIREMENT]` | L2 conflict matching local tx_id is an idempotent retry (Success), not double-spend quarantine. | Documented in code + invariant test preserved. |
| AUDIT-06-05 | CWE-359 | `[INTENTIONAL DESIGN REQUIREMENT]` | Direct counterparty retention in local event log required for offline hop-by-hop double-spend forensics. | Documented in code + invariant test added. |
| AUDIT-07-01 | CWE-285 | `[INTENTIONAL DESIGN REQUIREMENT]` | `Confirmed` L2 observation requires `DurablePurchaseBinding` token to release goods (Z01 fail-closed). | Invariant test verifies token requirement. |
| AUDIT-05-02 | CWE-200 | `[FALSE POSITIVE / MISINTERPRETATION]` | Cloud backup blobs use HMAC-SHA3-256 opaque naming, revealing no storage paths or voucher IDs. | Discarded as false positive. |
```
