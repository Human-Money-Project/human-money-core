<div align="center">

<img src="https://raw.githubusercontent.com/Human-Money-Project/.github/main/profile/assets/logo-256.png" alt="Human Money (HuMoCo) Logo" width="84" />

# Human Money Core (`human_money_core`)

**Version:** `0.8.0` · **WASM Bindings:** `0.6.0` · **Rust Edition:** `2024` · **License:** Apache-2.0

</div>

**Human Money Core** is the sovereign Layer-1 Rust engine powering the [Human Money (HuMoCo)](https://github.com/Human-Money-Project) ecosystem. It lets any desktop, mobile, CLI, or web client create, sign, verify, split, and settle human-backed value promises **100% offline** — putting real people and verifiable promises ahead of central servers or blockchains (*"Trust people, verify math"*).

---

## Core Ideas

1. **Self-Contained Vouchers Instead of a Global Ledger:** Every voucher is an autonomous JSON `ProofChain` carrying its own cryptographic signature history. Transfers happen asynchronously via any medium — no internet, no mining, no gas fees, and no central custody.
2. **Offline Fraud Detection (`SST V5`) + Social Reconciliation:** Because Layer 1 works without online consensus, conflicting double-spends embed Pedersen-VRF Sigma proofs (`HMC_TX_AUTH_V5`) that mathematically expose the offender's canonical `did:key` offline when paths converge. Honest mistakes (such as an accidental stale restore) also preserve a transparent `ResolutionEndorsement` social reconciliation path.
3. **Flexible Standards via CEL:** Communities define their own rules in TOML + Common Expression Language (CEL) — from zero-guarantor test vouchers (**FreeTaler**) to time-backed mutual credit with guarantor signatures (**Minuto**) or custom regional standards.
4. **Optional Layer-2 Protection Without Lock-In:** Core integrates cleanly with both Launch v1.0 **Online-Postfach** (`human-money-postbox`, strictly `N = 1` static pubkey-pinned Sync-Locks) and Phase-2 **Notar-Netz** (`human-money-node` HMNN v2+ notary cells with `MAX_SPLITS_PER_PATH = 6` midpoint split accounting). Layer 1 always stays sovereign and functional offline.

---

## Key Capabilities

* **Canonical Identity & Access Modes:** Strictly `1 Account = 1 did:key:z...` derived from BIP-39 mnemonic + passphrase, with `MnemonicVaultPayload` isolation and `AccessMode` (`Full`, `DailyPay`, `ReceiveOnly` Cashier mode).
* **Encrypted Persistence & Rollback Protection:** Native targets (`cfg(not(target_arch = "wasm32"))`) use `FileStorage` with atomic `WalletSeal` anti-rollback checks, OS file locking, and encrypted `.hmcbackup` archives; `wasm32` stays persistence-agnostic.
* **Unified Offline Immune System (`OfflineGossipCache`):** Law-1 single-pot fingerprint cache + `WitnessProofStore` with indivisible `ForkKey` tracking.
* **Web of Trust & Routing:** Host-agnostic `TrustProvider` trait, WoT/contact-card piggybacking on transfers, privacy-preserving `ManualGeo` coarse geohashes (`0..=3`), `V8_Firewall_Redeem` coin selection, and post-expiry courtesy `redeem`.
* **Cross-Platform & Tooling:**
  * [`bindings/wasm/`](bindings/wasm/) — `human_money_wasm` (`v0.6.0`) for `wasm32-unknown-unknown`
  * **`wallet-cli`** & **`voucher-cli`** — Agent-native JSON CLI, scenario runner, and standard signing tools
  * [`tools/standard-builder/`](tools/standard-builder/) — Browser-based WASM standard authoring tool
  * [`fuzz/`](fuzz/) — 5 `cargo-fuzz` targets covering parsers, containers, bundles, backups, and SST V5 proofs

---

## Crate Layout

* `src/models/` — `Voucher`, `ProofChain`, `Transaction`, `VoucherStandardDefinition`, `WalletSeal`, `Backup`
* `src/services/` — Stateless cryptography (`Ed25519`, `X25519`, `ChaCha20-Poly1305`, `SST V5`), CEL policy engine, conflict & gossip manager, `l2_gateway` (`N = 1` Sync-Lock client via [`humoco-proto`](https://github.com/Human-Money-Project/humoco-proto)), `ManualGeo`
* `src/wallet/` — Stateful balance, coin selection, transfer/split/claim/redeem, reconciliation
* `src/app_service/` — High-level session, profile, backup, multi-voucher checkout, and recovery facade for UI clients
* `src/storage/` — Encrypted `FileStorage`, `WalletSeal`, and OS file locks (non-WASM)

---

## Getting Started

`human-money-core` links sibling [`humoco-proto`](https://github.com/Human-Money-Project/humoco-proto) via relative path (`../humoco-proto`):

```bash
git clone https://github.com/Human-Money-Project/human-money-core.git
git clone https://github.com/Human-Money-Project/humoco-proto.git
cd human-money-core

# Build & run unit/integration tests
cargo test

# Verify WASM portability
cargo check --target wasm32-unknown-unknown
```

### Interactive Playgrounds & Examples

Explore core workflows directly via Cargo (see [`examples/README.md`](examples/README.md)):

```bash
cargo run --example playground_utils
cargo run --example playground_crypto_utils
cargo run --example playground_voucher_lifecycle
cargo run --example playground_wallet
```

---

## Ecosystem Repositories

- [`human-money-app`](https://github.com/Human-Money-Project/human-money-app) — Desktop & Mobile (Android) Tauri v2 client
- [`humoco-proto`](https://github.com/Human-Money-Project/humoco-proto) — Shared `#![forbid(unsafe_code)]` L2 wire & verifier crate
- [`humoco-web-of-trust`](https://github.com/Human-Money-Project/humoco-web-of-trust) — Standalone subjective Web of Trust crate (`humoco-wot`)
- [`human-money-postbox`](https://github.com/Human-Money-Project/human-money-postbox) — Launch v1.0 comfort postbox & `N = 1` lock server (PHP & Rust)
- [`human-money-node`](https://github.com/Human-Money-Project/human-money-node) — Phase-2 cooperative notary cells & alliances (`2.0.0-alpha.1`)

See [`STATUS.md`](STATUS.md) for current milestones and [`docs/de/README.md`](docs/de/README.md) for German architectural docs.

## Contributing

Contributions are welcome! Fork the repository, create a feature branch (`git checkout -b feature/my-change`), verify `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, and `cargo test`, and open a Pull Request.

## License

This project is licensed under the **Apache License 2.0** — see [`LICENSE`](LICENSE) for details.
