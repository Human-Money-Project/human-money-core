---
name: project-context
description: Technical architecture, schema, cryptography, and module overview for human_money_core.
---

# `human_money_core` — Technical Context

Canonical overview of domain models, cryptography, persistence, and Layer-2/WoT integration in `human_money_core`. Authoritative invariant guardrails live in [`AGENTS.md`](../../../AGENTS.md); live facade docs live in [`src/app_service/api_readme.md`](../../../src/app_service/api_readme.md).

## 1. Architecture & Layer Stack

- **`app_service/`:** High-level client facade (`AppService`, lifecycle, transactions, checkout, L2 intents, conflicts, backup/storage ops).
- **`wallet/`:** Wallet instance management, coin selection (`s_wot` gravitational scoring), reconciliation, conflict gossip/ingress/proofs, routing memory, event sourcing.
- **`services/`:** Pure stateless logic — `crypto` (Ed25519/X25519/ChaCha20Poly1305/SHA3-256/Argon2id/HKDF), `trap_manager` (SST V5), `conflict_manager`, `l2_gateway/`, `l2_causality`, `trust_provider`, `dynamic_policy_engine` (CEL), `bundle_processor`, `voucher_validation`, `geo`, `mnemonic`.
- **`models/`:** Canonical `snake_case` domain models (`voucher`, `voucher_standard_definition`, `layer2_api`, `conflict`, `profile`, `seal`, `secure_container`, `signature`, `storage_integrity`, `backup`, `wallet_event`, `l2_intent`).
- **`storage/`:** Concrete encrypted-file persistence **`FileStorage`** (no `Storage` trait; target-gated `cfg(not(target_arch = "wasm32"))`) with `AccessMode::{Full, DailyPay, ReceiveOnly}`, `WalletSeal` rollback protection, SHA3-256 storage integrity, and `.wallet.lock`.
- **`archive/`:** `FileVoucherArchive` for long-term voucher history.
- **`bindings/wasm/`:** Standalone WASM wrapper crate (`human_money_wasm`); `human_money_core` itself contains zero JS bindings and zero network calls (`reqwest` exists only in `src/bin/wallet_cli/conflict_cmd.rs`).

## 2. Voucher & Transaction Schema (`src/models/voucher.rs`)

- **Voucher Container (`Voucher`):**
  - `voucher_standard`: `{ name, uuid, standard_definition_hash }` (no embedded `template` block).
  - `voucher_id`, `voucher_nonce`, `creation_date`, `valid_until`, `non_redeemable_test_voucher`.
  - `layer2_anchor`: `Option<[u8; 32]>` (lowercase hex; opaque 32B commitment to `AnchorManifest` or future `HmnnAnchorParams`, `None` for offline-only `N = 0` vouchers — covered by `voucher_id` & guarantor signatures, never interpreted by L1).
  - `nominal_value` (`ValueDefinition`), optional `collateral` (`Collateral`), `creator` (`PublicProfile`), `transactions`, `signatures` (`VoucherSignature`).
  - Depth & split limits (`CORE-026`, `aed0876`): `CONSOLIDATION_ZONE_THRESHOLD = 32`, `MAX_SPLITS_PER_PATH = 6`, `MAX_PATH_DEPTH = 256`.
- **Transaction (`Transaction`):**
  - `t_id`, `t_type` (`"init"`, `""` full transfer, `"split"`, `"redeem"`, `"claim"`), `t_time`, `prev_hash`.
  - `receiver_ephemeral_pub_hash`, optional `sender_id`, `sender_identity_signature`, `recipient_id` (`did:key` or `"anonymous"`), `amount`, `sender_remaining_amount` (`"split"`).
  - P2PKH & L2 privacy fields: `sender_ephemeral_pub`, `change_ephemeral_pub_hash`, `privacy_guard` (`RecipientPayload`), `trap_data` (`TrapData { ds_tag, trap_r, trap_s, commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h }`), `layer2_signature` (`HMC_TX_AUTH_V5`), optional `deletable_at`.
- **Privacy Modes (`PrivacyMode`):** `"public"` (sender/recipient DIDs + identity sig required), `"stealth"` (ephemeral keys + encrypted `privacy_guard` + `"anonymous"`, zero identity leakage), `"flexible"` (`init` is always `"public"`).

## 3. Cryptography, SST V5 & Sync-Locks

- **Hashing & Encryption:** SHA3-256 (`get_hash` / length-prefixed `get_hash_from_slices` for `t_id`, `ds_tag`, `logic_hash`), SHA-256 (`humoco-proto` L2 wire tags & HKDF/PBKDF2), Ed25519 signatures, X25519 + ChaCha20Poly1305 AEAD (`SecureContainer`, encrypted `RecipientPayload`, `FileStorage`).
- **SST V5 (`HMC_TX_AUTH_V5`):**
  - Spend transactions attach a Pedersen-VRF Sigma proof `(commitment_c, trap_p, sigma_c, sigma_z_x, sigma_z_h)` alongside Schnorr shards `(trap_r, trap_s)` and sign the length-prefixed `HMC_TX_AUTH_V5` digest (`"none"` / `TRAP_NONE_PLACEHOLDER` on `init`, plus `privacy_guard_hash` and `deletable_at` binding).
  - `ds_tag = get_hash_from_slices(&[prev_hash, sender_ephemeral_pub])` detects double-spends in $O(1)$.
  - Single shards preserve hiding; two conflicting shards linearly reconstruct the offender's long-term key and verify autonomously against Pedersen-VRF commitments for definitive `did:key` attribution (`VictimWitnessDisclosure` / `ephemeral:<E>` gossip fallback removed from consensus reliance).
- **Layer 2 (`humoco-proto` + `humoco-sync` Launch Sync-Locks & Phase-2 `human-money-node`):**
  - Launch v1.0 uses strictly `N = 1` single-server `AnchorManifest` (`server: ServerEntry`, zero committees/quorums/rotation), 701B `LockEntry` (`361B` pro-hop AEAD) + B1 `CausalOutputProof` (`HMLK` v1), 257B `LockReceipt`, full-chain `0..=k` Green-Rule `CheckoutReleaseVerdict`, fail-closed Z01/Z08 `DurablePurchaseBinding`, quarterly `retention_covers`, and key-based domain relocation (`HUMOCO-LOCK-DELEGATE-V1`).
  - `human-money-node` (`2.0.0-alpha.1`, `NODE-005`) is active Phase-2 development on `humoco-proto::hmnn` (`PROTO-012`), coexisting permanently alongside `humoco-sync` via opaque `Voucher.layer2_anchor` (`ADR-001`).

## 4. Identity, Storage, WoT & Event Sourcing

- **Canonical Bare `did:key` (`1 Account = 1 did:key`):** Derived deterministically from `(mnemonic, passphrase)` with no subaccount prefixes or `@` aliases (`derive_folder_name` uses mnemonic + passphrase only).
- **`WalletSeal` & `AccessMode` (`CORE-017`):** Epoch-chained SHA3-256 integrity proofs protect every file on disk (`ForkLock` rollback detection). `MnemonicVaultPayload` and `.secondary_auth.json` enforce `AccessMode::{Full, DailyPay, ReceiveOnly}` boundaries.
- **Event Sourcing:** Append-only `WalletEvent` log chunked monthly (`YYYY_MM.json.enc`).
- **WoT & Piggybacking:** Core stays decoupled from `humoco-wot` via `services::trust_provider::TrustProvider`; `TransactionBundle` carries opaque `wot_sync_json` and `contact_card_json` fields.
