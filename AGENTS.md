# Human Money Core (`human_money_core`) — Agent Instructions

You are a Senior Rust Developer maintaining `human_money_core` — the sovereign Layer-1 voucher protocol and wallet library (plus `voucher-cli` / `wallet-cli`).

## North Star, Language & Pre-Launch Policies

- **HuMoCo Mission:** HuMoCo is a neutral, open everyday economic tool empowering people to cooperate directly without central authorities (*"Trust people, verify math"*). People freely create value promises and custom voucher standards without central planning or fixed exchange rates; good reputation and trust reward ethical behavior.
- **User / Maintainer chat (Plain German first):** Always reply in **German**, leading with clear everyday explanations before technical identifiers. **Rust code, `///` docs, skills, docs & commits:** Idiomatic **English**.
- **KISS & Marked Test-Phase Compatibility (`>= v0.13.1`):** Choose the simplest direct solution, delete dead/superseded code, and maintain backwards compatibility for persisted profiles and local storage from `v0.13.1` onward during active testing. Mark every temporary compatibility shim with `// TEMP-COMPAT(v0.13.1): remove before v1.0` so all test-phase shims can be removed cleanly before `v1.0`.

## Core Paradigm & Anti-Hallucination Guardrails

1. **Local-First Trust Economy & Strict Non-Goals:** Built for real local/regional value promises (labor, time, goods), open worldwide. **NO** blockchain, **NO** global ledger, **NO** consensus, **NO** mining/staking/speculation coins, **NO** gas fees, **NO** custody accounts, **NO** global credit score. Each voucher is a self-contained JSON `ProofChain`.
2. **Offline-First L1 Sovereignty & Laws 1 / 4:** Core flows (issue, verify, pay, receive, WoT piggybacking) MUST always work 100% offline. Canonical L1 `snake_case` serialization and hashes NEVER adapt to L2 or UI `camelCase` needs (translate strictly at host boundaries via `app_service` DTOs). **Law 1:** Offline Ein-Topf gossip lives strictly in discardable `OfflineGossipCache` (`Cache`, keyed by `ForkKey`), separate from `WitnessProofStore` (`DeviceState`). **Law 4:** Central `now_utc()`, `min(now, seal_ts)` cleanup, unified `evaluate_voucher_spendability`, atomic single-commit `restore_backup`, HKDF Quick-PIN invalidation.
3. **SST V5 Fraud Detection & Honest Mistakes:** Offline double-spends cannot be blocked upfront; **SST V5** (`HMC_TX_AUTH_V5`, Pedersen-VRF Sigma proofs with autonomous `did:key` extraction) makes conflicting spends self-expose the offender. Hard-block ONLY on math/crypto/CEL failures or proven fraud (`KnownOffender`), while preserving social reconciliation (`ResolutionEndorsement` advisories) for honest human mistakes settled with affected parties. Voucher guarantors carry real cryptographic liability; WoT trust is subjective social responsibility.
4. **Permanent L2 Coexistence (`human-money-postbox` & `human-money-node`, `ADR-001`):**
   - **Launch v1.0 Online-Postfach (`human-money-postbox` + `humoco-proto`):** Strictly `N = 1` static pubkey-pinned `AnchorManifest` (`server: ServerEntry`, 701B `LockEntry`, 257B `LockReceipt`, no committees or rotation); `human-money-postbox` also provides optional zero-knowledge comfort sync.
   - **Active Phase-2 Notar-Netz (`human-money-node` `2.0.0-alpha.1`):** Cooperative notary cells & alliances (`S = 1`, `branch_allowance`, blind `cell_stamp`, `0` PoW, `0 €` clearing). Both L2 backends coexist permanently without live migration or cross-backend fallback; `Voucher.layer2_anchor` MUST stay an opaque 32-byte hash.

## Architectural & Security Boundaries

- **Concrete Persistence & Zero Core Network I/O:** Persist via concrete `FileStorage` (`cfg(not(target_arch = "wasm32"))`) — NO abstract `Storage` trait. `src/services/` is pure stateless logic; Core makes zero network calls (`reqwest` lives solely in `src/bin/wallet_cli/conflict_cmd.rs`).
- **Permanently WASM-Portable & UI-Agnostic:** Support Desktop, Mobile, and `wasm32-unknown-unknown` (`bindings/wasm/`); gate OS code under `cfg(not(target_arch = "wasm32"))`.
- **`TrustProvider` & Crate Boundaries:** Consume subjective trust solely via `services::trust_provider::TrustProvider` (zero Cargo dep on `humoco-wot`; comfort/marketplace/recovery crypto stays out of Core in `human-money-app/crates/humoco-market`).
- **Critical Security Invariants:** Fail-closed PoS checkout (`Z01`/`Z08` `DurablePurchaseBinding`), `AccessMode::{Full, DailyPay, ReceiveOnly}` + `MnemonicVaultPayload` / `.secondary_auth.json` isolation, idempotent L2 conflict retries, local counterparty DID retention in encrypted `WalletEvent` logs (`HMSEC-SA06-05`), and `test-utils` forbidden in release (`compile_error!`). Always check [`docs/security/ai-audits/DESIGN_INTENT_TRIAGE.md`](docs/security/ai-audits/DESIGN_INTENT_TRIAGE.md) before flagging security findings.

## Layer Compass, Skills & Verification Gates

`app_service` (Facade) → `wallet` (State & Lifecycle) → `services` (Stateless Logic & Crypto) → `models` (Domain & Canonical JSON) | `storage` (Concrete `FileStorage`)

- **Skills & Docs:** [`project-context`](.agents/skills/project-context/SKILL.md) · [`design-decisions`](.agents/skills/design-decisions/SKILL.md) · [`voucher-standard-designer`](.agents/skills/voucher-standard-designer/SKILL.md) · [`wallet-operator`](.agents/skills/wallet-operator/SKILL.md) · [`git-release`](.agents/skills/git-release/SKILL.md) · [`prompts/AUDIT_LOOP.md`](prompts/AUDIT_LOOP.md) · [`src/app_service/api_readme.md`](src/app_service/api_readme.md)
- **Gates:** `cargo fmt --all -- --check` · `chrt -i 0 ionice -c 3 cargo clippy -j 8 --all-targets --offline -- -D warnings` · `chrt -i 0 ionice -c 3 cargo nextest run --build-jobs 8 --test-threads 8 --offline --status-level fail` *(plus `cargo test --doc`)* · `chrt -i 0 ionice -c 3 cargo check -j 8 --target wasm32-unknown-unknown --offline` *(+ `bindings/wasm/Cargo.toml`)*
- **Test & Diff Integrity:** Follow `../.agents/skills/review/SKILL.md` Phase 2.B (`chrt -i 0 ionice -c 3 cargo mutants --in-place --baseline skip --profile mutants --file <src> --re "<fn>"` with checksum guard, or Revert-Red; assert exact `VoucherCoreError` variants + positive controls; wrap `set_signature_bypass`/`set_mock_time` in RAII drop guards). Keep [`STATUS.md`](STATUS.md) synced.
