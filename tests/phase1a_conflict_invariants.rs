//! Fail-First Regression Tests for `#18f-1` (Offline Conflict Resolution Asymmetries).
//!
//! 1. `#18f-1(a)`: Losing `Expired` vouchers and terminal `Archived` (`redeem`/`claim`) vouchers
//!    must be quarantined in both `import_proof` (`FullyVerified`) and offline resolution, while
//!    normal spent `transfer` `Archived` vouchers stay `Archived`, and winning `Expired` stays `Expired`.
//! 2. `#18f-1(b)`: Predecessor timestamp floor enforces strict `>` when `pos > 0` (`tx[pos-1].t_time`)
//!    across `FullyVerified`, `FingerprintOnly`, and `resolve_conflict_offline`.
//! 3. `#18f-1(c)`: Malleated foreign fingerprints winning `same_spend_evidence` dedup with poisoned
//!    `encrypted_timestamp = 0` must not displace or quarantine the authentic local winner.

use chrono::{Duration, Utc};
use human_money_core::models::conflict::{
    ConflictRole, ProofOfDoubleSpend, TransactionFingerprint,
};
use human_money_core::models::profile::PublicProfile;
use human_money_core::models::voucher::{Transaction, TrapData, ValueDefinition, Voucher};
use human_money_core::models::voucher_standard_definition::PrivacyMode;
use human_money_core::models::wallet_event::WalletEventType;
use human_money_core::services::conflict_manager::{
    create_fingerprint_for_transaction, derive_proof_id,
};
use human_money_core::services::crypto::{self, EphemeralKey};
use human_money_core::services::trap_manager::generate_sst_v5_proof;
use human_money_core::test_utils::{
    self, ACTORS, REGULAR_TEST_STANDARD, create_guarantor_signature_data, derive_holder_key,
    setup_in_memory_wallet,
};
use human_money_core::{NewVoucherData, UserIdentity, VoucherStatus};

struct MockTimeGuard;

impl MockTimeGuard {
    fn set(rfc3339: &str) -> Self {
        human_money_core::utils::set_mock_time(Some(rfc3339.to_string()));
        Self
    }

    fn advance(&self, rfc3339: &str) {
        human_money_core::utils::set_mock_time(Some(rfc3339.to_string()));
    }
}

impl Drop for MockTimeGuard {
    fn drop(&mut self) {
        human_money_core::utils::set_mock_time(None);
    }
}

fn setup_public_standard() -> (
    human_money_core::models::voucher_standard_definition::VoucherStandardDefinition,
    String,
) {
    test_utils::create_custom_standard(&REGULAR_TEST_STANDARD.0, |s| {
        s.immutable.features.privacy_mode = PrivacyMode::Public;
    })
}

fn create_public_base(
    creator: &UserIdentity,
    standard: &human_money_core::models::voucher_standard_definition::VoucherStandardDefinition,
    standard_hash: &str,
    with_guarantor: bool,
) -> (Voucher, EphemeralKey) {
    let new_data = NewVoucherData {
        creator_profile: PublicProfile {
            id: Some(creator.user_id.clone()),
            first_name: Some("Creator".to_string()),
            ..Default::default()
        },
        nominal_value: ValueDefinition {
            amount: "100".to_string(),
            ..Default::default()
        },
        validity_duration: Some("P1Y".to_string()),
        ..Default::default()
    };
    let mut base =
        Voucher::create_with_key(new_data, standard, standard_hash, &creator.signing_key).unwrap();
    if with_guarantor {
        let g1 = &ACTORS.guarantor1.identity;
        let sig_data = create_guarantor_signature_data(g1, "1", &base.voucher_id);
        let details = sig_data.signature.details.clone();
        let init_id = base.transactions[0].t_id.clone();
        let signed = sig_data
            .complete_and_sign(g1, details, &base.voucher_id, &init_id)
            .unwrap();
        base.signatures.push(signed.into_inner());
    }
    let holder = derive_holder_key(&base, &creator.signing_key);
    (base, holder)
}

fn build_signed_proof(
    offender: &UserIdentity,
    txs: Vec<Transaction>,
    fingerprints: Vec<TransactionFingerprint>,
) -> ProofOfDoubleSpend {
    let reporter = &ACTORS.charlie;
    let ds_tag = txs[0].trap_data.as_ref().unwrap().ds_tag.clone();
    let eph = txs[0].sender_ephemeral_pub.as_deref().unwrap_or("");
    let comm_c = &txs[0].trap_data.as_ref().unwrap().commitment_c;
    let fork_prev = txs[0].prev_hash.clone();
    let proof_id = derive_proof_id(&offender.user_id, &ds_tag, eph, comm_c, false).unwrap();
    let mut proof = ProofOfDoubleSpend {
        schema_version: human_money_core::models::conflict::CURRENT_PROOF_SCHEMA_VERSION,
        fingerprints,
        relay_evidence: None,
        proof_id,
        offender_id: offender.user_id.clone(),
        fork_point_prev_hash: fork_prev,
        ds_tag,
        conflicting_transactions: txs,
        deletable_at: (Utc::now() + Duration::days(90)).to_rfc3339(),
        reporter_id: reporter.user_id.clone(),
        report_timestamp: Utc::now().to_rfc3339(),
        reporter_signature: String::new(),
        affected_voucher_name: None,
        voucher_standard_uuid: None,
        resolutions: None,
        non_redeemable_test_voucher: false,
    };
    human_money_core::services::conflict_manager::resign_proof_of_double_spend(
        &mut proof,
        &reporter.identity,
    )
    .unwrap();
    proof
}

fn make_gossip_placeholder(source: &Transaction, fp: &TransactionFingerprint) -> Transaction {
    Transaction {
        t_id: fp.t_id.clone(),
        t_type: "gossip_soft_placeholder".to_string(),
        prev_hash: source.prev_hash.clone(),
        amount: "0.00 (Gossip)".to_string(),
        sender_ephemeral_pub: Some(fp.sender_ephemeral_pub.clone()),
        layer2_signature: Some(fp.layer2_signature.clone()),
        trap_data: Some(TrapData {
            ds_tag: fp.ds_tag.clone(),
            commitment_c: fp.commitment_c.clone(),
            trap_p: fp.trap_p.clone(),
            sigma_c: fp.sigma_c.clone(),
            sigma_z_x: fp.sigma_z_x.clone(),
            sigma_z_h: fp.sigma_z_h.clone(),
        }),
        t_time: fp.encrypted_timestamp.to_string(),
        ..Default::default()
    }
}

fn receive_public_voucher(
    base: &Voucher,
    std_def: &human_money_core::models::voucher_standard_definition::VoucherStandardDefinition,
    sender: &UserIdentity,
    sender_key: EphemeralKey,
    recipient: &UserIdentity,
) -> (Voucher, EphemeralKey) {
    let (v, s) = Transaction::create(
        base,
        std_def,
        &sender.user_id,
        &sender.signing_key,
        sender_key,
        &recipient.user_id,
        "100",
        Some(false),
    )
    .unwrap();
    let rk = crypto::derive_owned_ephemeral_key(
        &recipient.signing_key,
        &crypto::decode_bs58_fixed::<32>(&s.recipient_seed, "r").unwrap(),
    )
    .unwrap();
    (v, rk)
}

#[test]
fn expired_losing_voucher_is_quarantined_by_import_proof_fully_verified() {
    let clock = MockTimeGuard::set("2026-01-01T00:00:00Z");
    let alice = &ACTORS.alice;
    let (std_def, std_hash) = setup_public_standard();
    let (base, holder) = create_public_base(&alice.identity, &std_def, &std_hash, false);

    clock.advance("2026-06-01T10:00:00Z");
    let v_early = Transaction::create(
        &base,
        &std_def,
        &alice.user_id,
        &alice.identity.signing_key,
        holder.clone(),
        &ACTORS.bob.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;

    clock.advance("2026-06-01T11:00:00Z");
    let v_late = Transaction::create(
        &base,
        &std_def,
        &alice.user_id,
        &alice.identity.signing_key,
        holder,
        &ACTORS.david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    drop(clock);

    let tx_early = v_early.transactions.last().unwrap().clone();
    let tx_late = v_late.transactions.last().unwrap().clone();
    let fp_early = create_fingerprint_for_transaction(&tx_early, &v_early).unwrap();
    let fp_late = create_fingerprint_for_transaction(&tx_late, &v_late).unwrap();

    let full_proof = build_signed_proof(
        &alice.identity,
        vec![tx_early, tx_late],
        vec![fp_early, fp_late],
    );

    let mut w_full = setup_in_memory_wallet(&ACTORS.bob);
    w_full.add_voucher_instance("exp_win".to_string(), v_early, VoucherStatus::Expired);
    w_full.add_voucher_instance("exp_lose".to_string(), v_late, VoucherStatus::Expired);
    w_full
        .import_proof(full_proof.clone(), &ACTORS.bob)
        .unwrap();

    assert_eq!(
        w_full.voucher_store.vouchers["exp_win"].status,
        VoucherStatus::Expired,
        "Winning Expired voucher must stay Expired (never resurrected to Active)"
    );
    assert!(
        matches!(
            w_full.voucher_store.vouchers["exp_lose"].status,
            VoucherStatus::Quarantined { .. }
        ),
        "Losing Expired voucher must transition to Quarantined in FullyVerified"
    );
    assert_eq!(
        w_full.proof_store.proofs[&full_proof.proof_id].conflict_role,
        ConflictRole::Victim
    );
    assert!(w_full.pending_events.iter().any(|e| {
        e.event_type == WalletEventType::VoucherQuarantined && e.local_instance_id == "exp_lose"
    }));
}

#[test]
fn expired_losing_voucher_is_quarantined_by_offline_fingerprint_resolution() {
    let clock = MockTimeGuard::set("2026-01-01T00:00:00Z");
    let alice = &ACTORS.alice;
    let (std_def, std_hash) = setup_public_standard();
    let (base, holder) = create_public_base(&alice.identity, &std_def, &std_hash, false);

    clock.advance("2026-06-01T10:00:00Z");
    let v_early = Transaction::create(
        &base,
        &std_def,
        &alice.user_id,
        &alice.identity.signing_key,
        holder.clone(),
        &ACTORS.bob.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;

    clock.advance("2026-06-01T11:00:00Z");
    let v_late = Transaction::create(
        &base,
        &std_def,
        &alice.user_id,
        &alice.identity.signing_key,
        holder,
        &ACTORS.david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    drop(clock);

    let tx_early = v_early.transactions.last().unwrap().clone();
    let tx_late = v_late.transactions.last().unwrap().clone();
    let fp_early = create_fingerprint_for_transaction(&tx_early, &v_early).unwrap();
    let fp_late = create_fingerprint_for_transaction(&tx_late, &v_late).unwrap();

    let fp_proof = build_signed_proof(
        &alice.identity,
        vec![
            make_gossip_placeholder(&tx_early, &fp_early),
            make_gossip_placeholder(&tx_late, &fp_late),
        ],
        vec![fp_early, fp_late],
    );

    let mut w_off = setup_in_memory_wallet(&ACTORS.david);
    w_off.add_voucher_instance("exp_win".to_string(), v_early, VoucherStatus::Expired);
    w_off.add_voucher_instance("exp_lose".to_string(), v_late, VoucherStatus::Expired);
    w_off.import_proof(fp_proof.clone(), &ACTORS.david).unwrap();

    assert_eq!(
        w_off.voucher_store.vouchers["exp_win"].status,
        VoucherStatus::Expired
    );
    assert!(
        matches!(
            w_off.voucher_store.vouchers["exp_lose"].status,
            VoucherStatus::Quarantined { .. }
        ),
        "Losing Expired voucher must transition to Quarantined in FingerprintOnly"
    );
    assert_eq!(
        w_off.proof_store.proofs[&fp_proof.proof_id].conflict_role,
        ConflictRole::Victim
    );
}

struct ArchivedTerminalFixture {
    v_redeem_win: Voucher,
    v_redeem_lose: Voucher,
    v_transfer_lose: Voucher,
    v_claim_win: Voucher,
    v_claim_lose: Voucher,
    proof1_full: ProofOfDoubleSpend,
    proof1_fp: ProofOfDoubleSpend,
    proof2_fp: ProofOfDoubleSpend,
}

fn setup_archived_terminal_fixture() -> ArchivedTerminalFixture {
    let clock = MockTimeGuard::set("2026-01-01T00:00:00Z");
    let alice = &ACTORS.alice;
    let bob = &ACTORS.bob;
    let g1 = &ACTORS.guarantor1;
    let (std_def, std_hash) = setup_public_standard();

    let (base1, holder1) = create_public_base(&alice.identity, &std_def, &std_hash, true);
    let (base2, holder2) = create_public_base(&alice.identity, &std_def, &std_hash, true);
    clock.advance("2026-06-01T09:00:00Z");
    let (v1_bob, bob_k1) =
        receive_public_voucher(&base1, &std_def, &alice.identity, holder1, &bob.identity);
    let (v2_bob, bob_k2) =
        receive_public_voucher(&base2, &std_def, &alice.identity, holder2, &bob.identity);

    clock.advance("2026-06-01T10:00:00Z");
    let v_redeem_win = v1_bob
        .create_redeem_transaction(
            &std_def,
            &bob.user_id,
            &bob.identity.signing_key,
            bob_k1.clone(),
            &alice.user_id,
            "100",
            Some(false),
        )
        .unwrap()
        .0;
    let v_claim_win = v2_bob
        .create_claim_transaction(
            &std_def,
            &bob.user_id,
            &bob.identity.signing_key,
            bob_k2.clone(),
            &g1.user_id,
            "100",
            Some(false),
        )
        .unwrap()
        .0;
    clock.advance("2026-06-01T11:00:00Z");
    let v_redeem_lose = v1_bob
        .create_redeem_transaction(
            &std_def,
            &bob.user_id,
            &bob.identity.signing_key,
            bob_k1.clone(),
            &alice.user_id,
            "100",
            Some(false),
        )
        .unwrap()
        .0;
    let v_claim_lose = v2_bob
        .create_claim_transaction(
            &std_def,
            &bob.user_id,
            &bob.identity.signing_key,
            bob_k2,
            &g1.user_id,
            "100",
            Some(false),
        )
        .unwrap()
        .0;
    clock.advance("2026-06-01T12:00:00Z");
    let v_transfer_lose = Transaction::create(
        &v1_bob,
        &std_def,
        &bob.user_id,
        &bob.identity.signing_key,
        bob_k1,
        &ACTORS.david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    drop(clock);

    let tx1_win = v_redeem_win.transactions.last().unwrap().clone();
    let tx1_lose_r = v_redeem_lose.transactions.last().unwrap().clone();
    let tx1_lose_t = v_transfer_lose.transactions.last().unwrap().clone();
    let fp1_win = create_fingerprint_for_transaction(&tx1_win, &v_redeem_win).unwrap();
    let fp1_lose_r = create_fingerprint_for_transaction(&tx1_lose_r, &v_redeem_lose).unwrap();
    let fp1_lose_t = create_fingerprint_for_transaction(&tx1_lose_t, &v_transfer_lose).unwrap();

    let proof1_full = build_signed_proof(
        &bob.identity,
        vec![tx1_win.clone(), tx1_lose_r.clone(), tx1_lose_t.clone()],
        vec![fp1_win.clone(), fp1_lose_r.clone(), fp1_lose_t.clone()],
    );

    let proof1_fp = build_signed_proof(
        &bob.identity,
        vec![
            make_gossip_placeholder(&tx1_win, &fp1_win),
            make_gossip_placeholder(&tx1_lose_r, &fp1_lose_r),
            make_gossip_placeholder(&tx1_lose_t, &fp1_lose_t),
        ],
        vec![fp1_win, fp1_lose_r, fp1_lose_t],
    );

    let tx2_win = v_claim_win.transactions.last().unwrap().clone();
    let tx2_lose = v_claim_lose.transactions.last().unwrap().clone();
    let fp2_win = create_fingerprint_for_transaction(&tx2_win, &v_claim_win).unwrap();
    let fp2_lose = create_fingerprint_for_transaction(&tx2_lose, &v_claim_lose).unwrap();
    let proof2_fp = build_signed_proof(
        &bob.identity,
        vec![
            make_gossip_placeholder(&tx2_win, &fp2_win),
            make_gossip_placeholder(&tx2_lose, &fp2_lose),
        ],
        vec![fp2_win, fp2_lose],
    );

    ArchivedTerminalFixture {
        v_redeem_win,
        v_redeem_lose,
        v_transfer_lose,
        v_claim_win,
        v_claim_lose,
        proof1_full,
        proof1_fp,
        proof2_fp,
    }
}

#[test]
fn archived_terminal_redeem_loser_is_quarantined_in_fully_verified_while_transfer_stays_archived() {
    let f = setup_archived_terminal_fixture();
    let mut w = setup_in_memory_wallet(&ACTORS.alice);
    w.add_voucher_instance(
        "arch_redeem_win".to_string(),
        f.v_redeem_win,
        VoucherStatus::Archived,
    );
    w.add_voucher_instance(
        "arch_redeem_lose".to_string(),
        f.v_redeem_lose,
        VoucherStatus::Archived,
    );
    w.add_voucher_instance(
        "arch_transfer_lose".to_string(),
        f.v_transfer_lose,
        VoucherStatus::Archived,
    );
    w.import_proof(f.proof1_full, &ACTORS.guarantor1).unwrap();

    assert_eq!(
        w.voucher_store.vouchers["arch_redeem_win"].status,
        VoucherStatus::Archived
    );
    assert!(
        matches!(
            w.voucher_store.vouchers["arch_redeem_lose"].status,
            VoucherStatus::Quarantined { .. }
        ),
        "Losing terminal Archived redeem must be quarantined in FullyVerified"
    );
    assert_eq!(
        w.voucher_store.vouchers["arch_transfer_lose"].status,
        VoucherStatus::Archived,
        "Spent transfer Archived voucher must remain Archived"
    );
}

#[test]
fn archived_terminal_redeem_and_claim_losers_are_quarantined_in_offline_resolution() {
    let f = setup_archived_terminal_fixture();
    let mut w = setup_in_memory_wallet(&ACTORS.guarantor1);
    w.add_voucher_instance(
        "arch_redeem_win".to_string(),
        f.v_redeem_win,
        VoucherStatus::Archived,
    );
    w.add_voucher_instance(
        "arch_redeem_lose".to_string(),
        f.v_redeem_lose,
        VoucherStatus::Archived,
    );
    w.add_voucher_instance(
        "arch_transfer_lose".to_string(),
        f.v_transfer_lose,
        VoucherStatus::Archived,
    );
    w.add_voucher_instance(
        "arch_claim_win".to_string(),
        f.v_claim_win,
        VoucherStatus::Archived,
    );
    w.add_voucher_instance(
        "arch_claim_lose".to_string(),
        f.v_claim_lose,
        VoucherStatus::Archived,
    );

    w.import_proof(f.proof1_fp, &ACTORS.guarantor1).unwrap();
    w.import_proof(f.proof2_fp, &ACTORS.guarantor1).unwrap();

    assert_eq!(
        w.voucher_store.vouchers["arch_redeem_win"].status,
        VoucherStatus::Archived
    );
    assert!(matches!(
        w.voucher_store.vouchers["arch_redeem_lose"].status,
        VoucherStatus::Quarantined { .. }
    ));
    assert_eq!(
        w.voucher_store.vouchers["arch_transfer_lose"].status,
        VoucherStatus::Archived
    );
    assert_eq!(
        w.voucher_store.vouchers["arch_claim_win"].status,
        VoucherStatus::Archived
    );
    assert!(matches!(
        w.voucher_store.vouchers["arch_claim_lose"].status,
        VoucherStatus::Quarantined { .. }
    ));
}

struct PredecessorFloorFixture {
    v_honest: Voucher,
    tx_honest: Transaction,
    fp_honest: TransactionFingerprint,
    tx_before: Transaction,
    fp_before: TransactionFingerprint,
    tx_equal: Transaction,
    fp_equal: TransactionFingerprint,
    tx_valid_earlier: Transaction,
    fp_valid_earlier: TransactionFingerprint,
}

fn resign_spend_timestamp(
    branch: &mut Voucher,
    owner: &UserIdentity,
    holder: &EphemeralKey,
    new_t_time: &str,
) -> (Transaction, TransactionFingerprint) {
    let vid = human_money_core::services::l2_gateway::extract_layer2_voucher_id(branch).unwrap();
    let mut tx = branch.transactions.last().unwrap().clone();
    tx.t_time = new_t_time.to_string();

    let mut tx_for_tid = tx.clone();
    tx_for_tid.t_id.clear();
    tx_for_tid.layer2_signature = None;
    tx_for_tid.sender_identity_signature = None;
    tx_for_tid.trap_data = None;
    tx_for_tid.privacy_guard = None;
    tx.t_id = crypto::get_hash(
        human_money_core::services::utils::to_canonical_json(&tx_for_tid).unwrap(),
    );

    let t_id_raw = crypto::decode_bs58_fixed::<32>(&tx.t_id, "t_id").unwrap();
    tx.sender_identity_signature = Some(
        bs58::encode(
            crypto::sign_ed25519_domain(
                &owner.signing_key,
                crypto::SIG_DOMAIN_TX_SENDER,
                &t_id_raw,
            )
            .to_bytes(),
        )
        .into_string(),
    );

    let eph_str = tx.sender_ephemeral_pub.clone().unwrap();
    let eph_bytes = crypto::decode_bs58_fixed::<32>(&eph_str, "sender_ephemeral_pub").unwrap();
    let old_ds_tag = tx.trap_data.as_ref().unwrap().ds_tag.clone();
    let guard = human_money_core::services::l2_gateway::privacy_guard_commitment(
        tx.privacy_guard.as_deref(),
    );
    tx.trap_data = Some(
        generate_sst_v5_proof(
            &owner.signing_key,
            &holder.blinding_scalar().unwrap(),
            &holder.public_point().unwrap(),
            &holder.commitment_point().unwrap(),
            &old_ds_tag,
            &tx.t_id,
            &guard,
        )
        .unwrap(),
    );
    let trap = tx.trap_data.as_ref().unwrap();
    let enc_ts =
        human_money_core::services::conflict_manager::encrypt_transaction_timestamp(&tx).unwrap();
    let hop_binding =
        human_money_core::services::l2_gateway::calculate_voucher_hop_binding(&vid, &trap.ds_tag);
    let l2_hash = human_money_core::services::l2_gateway::calculate_l2_payload_hash_raw(
        &hop_binding,
        &trap.ds_tag,
        &t_id_raw,
        &eph_bytes,
        &trap.commitment_c,
        &trap.trap_p,
        &trap.sigma_c,
        &trap.sigma_z_x,
        &trap.sigma_z_h,
        enc_ts,
        None,
        &guard,
        branch.non_redeemable_test_voucher,
    );
    tx.layer2_signature = Some(bs58::encode(holder.sign(&l2_hash).to_bytes()).into_string());
    *branch.transactions.last_mut().unwrap() = tx.clone();
    let fp = create_fingerprint_for_transaction(&tx, branch).unwrap();
    (tx, fp)
}

fn setup_predecessor_floor_fixture() -> PredecessorFloorFixture {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let alice = &ACTORS.alice;
    let bob = &ACTORS.bob;
    let (std_def, std_hash) = setup_public_standard();
    let (base, holder) = create_public_base(&alice.identity, &std_def, &std_hash, false);

    clock.advance("2026-01-01T10:30:00Z");
    let (v_hop1, bob_key) =
        receive_public_voucher(&base, &std_def, &alice.identity, holder, &bob.identity);

    clock.advance("2026-01-01T11:00:00Z");
    let v_honest = Transaction::create(
        &v_hop1,
        &std_def,
        &bob.user_id,
        &bob.identity.signing_key,
        bob_key.clone(),
        &ACTORS.charlie.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    clock.advance("2026-01-01T10:30:05Z");
    let mut v_before = Transaction::create(
        &v_hop1,
        &std_def,
        &bob.user_id,
        &bob.identity.signing_key,
        bob_key.clone(),
        &ACTORS.david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    clock.advance("2026-01-01T10:30:06Z");
    let mut v_equal = Transaction::create(
        &v_hop1,
        &std_def,
        &bob.user_id,
        &bob.identity.signing_key,
        bob_key.clone(),
        &ACTORS.david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    clock.advance("2026-01-01T10:30:01Z");
    let v_valid_earlier = Transaction::create(
        &v_hop1,
        &std_def,
        &bob.user_id,
        &bob.identity.signing_key,
        bob_key.clone(),
        &ACTORS.david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    drop(clock);

    let (tx_before, fp_before) = resign_spend_timestamp(
        &mut v_before,
        &bob.identity,
        &bob_key,
        "2026-01-01T10:29:59Z",
    );
    let (tx_equal, fp_equal) = resign_spend_timestamp(
        &mut v_equal,
        &bob.identity,
        &bob_key,
        "2026-01-01T10:30:00Z",
    );

    let tx_honest = v_honest.transactions.last().unwrap().clone();
    let tx_valid_earlier = v_valid_earlier.transactions.last().unwrap().clone();

    PredecessorFloorFixture {
        fp_honest: create_fingerprint_for_transaction(&tx_honest, &v_honest).unwrap(),
        fp_before,
        fp_equal,
        fp_valid_earlier: create_fingerprint_for_transaction(&tx_valid_earlier, &v_valid_earlier)
            .unwrap(),
        v_honest,
        tx_honest,
        tx_before,
        tx_equal,
        tx_valid_earlier,
    }
}

#[test]
fn fingerprint_only_rejects_backdated_tx_before_predecessor_floor() {
    let f = setup_predecessor_floor_fixture();
    let bob = &ACTORS.bob;

    let p_before = build_signed_proof(
        &bob.identity,
        vec![
            make_gossip_placeholder(&f.tx_before, &f.fp_before),
            make_gossip_placeholder(&f.tx_honest, &f.fp_honest),
        ],
        vec![f.fp_before, f.fp_honest.clone()],
    );
    let mut w1 = setup_in_memory_wallet(&ACTORS.charlie);
    w1.add_voucher_instance(
        "honest".to_string(),
        f.v_honest.clone(),
        VoucherStatus::Active,
    );
    w1.import_proof(p_before, &ACTORS.charlie).unwrap();
    assert_eq!(
        w1.voucher_store.vouchers["honest"].status,
        VoucherStatus::Active
    );

    // Positive control: strictly-after (10:30:01Z > 10:30:00Z) DOES quarantine honest (11:00:00Z)
    let p_valid = build_signed_proof(
        &bob.identity,
        vec![
            make_gossip_placeholder(&f.tx_valid_earlier, &f.fp_valid_earlier),
            make_gossip_placeholder(&f.tx_honest, &f.fp_honest),
        ],
        vec![f.fp_valid_earlier, f.fp_honest],
    );
    let mut w2 = setup_in_memory_wallet(&ACTORS.charlie);
    w2.add_voucher_instance("honest".to_string(), f.v_honest, VoucherStatus::Active);
    w2.import_proof(p_valid, &ACTORS.charlie).unwrap();
    assert!(matches!(
        w2.voucher_store.vouchers["honest"].status,
        VoucherStatus::Quarantined { .. }
    ));
}

#[test]
fn fingerprint_only_and_fully_verified_enforce_strict_greater_predecessor_floor() {
    let f = setup_predecessor_floor_fixture();
    let bob = &ACTORS.bob;

    let p_equal_fp = build_signed_proof(
        &bob.identity,
        vec![
            make_gossip_placeholder(&f.tx_equal, &f.fp_equal),
            make_gossip_placeholder(&f.tx_honest, &f.fp_honest),
        ],
        vec![f.fp_equal.clone(), f.fp_honest.clone()],
    );
    let mut w_fp = setup_in_memory_wallet(&ACTORS.charlie);
    w_fp.add_voucher_instance(
        "honest".to_string(),
        f.v_honest.clone(),
        VoucherStatus::Active,
    );
    w_fp.import_proof(p_equal_fp, &ACTORS.charlie).unwrap();
    assert_eq!(
        w_fp.voucher_store.vouchers["honest"].status,
        VoucherStatus::Active,
        "FingerprintOnly must enforce strict > predecessor floor (tx[pos-1] equality rejected)"
    );

    let p_equal_full = build_signed_proof(
        &bob.identity,
        vec![f.tx_equal, f.tx_honest],
        vec![f.fp_equal, f.fp_honest],
    );
    let mut w_full = setup_in_memory_wallet(&ACTORS.charlie);
    w_full.add_voucher_instance("honest".to_string(), f.v_honest, VoucherStatus::Active);
    w_full.import_proof(p_equal_full, &ACTORS.charlie).unwrap();
    assert_eq!(
        w_full.voucher_store.vouchers["honest"].status,
        VoucherStatus::Active,
        "FullyVerified must enforce strict > predecessor floor"
    );
}

#[test]
fn malleated_winner_fingerprint_after_dedup_never_quarantines_real_winner() {
    let clock = MockTimeGuard::set("2026-01-01T10:00:00Z");
    let alice = &ACTORS.alice;
    let bob = &ACTORS.bob;
    let david = &ACTORS.david;
    let (std_def, std_hash) = setup_public_standard();
    let (base, holder) = create_public_base(&alice.identity, &std_def, &std_hash, false);

    clock.advance("2026-06-01T10:00:00Z");
    let v_early = Transaction::create(
        &base,
        &std_def,
        &alice.user_id,
        &alice.identity.signing_key,
        holder.clone(),
        &bob.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    clock.advance("2026-06-01T11:00:00Z");
    let v_late = Transaction::create(
        &base,
        &std_def,
        &alice.user_id,
        &alice.identity.signing_key,
        holder.clone(),
        &david.user_id,
        "100",
        Some(false),
    )
    .unwrap()
    .0;
    drop(clock);

    let tx_win = v_early.transactions.last().unwrap().clone();
    let tx_lose = v_late.transactions.last().unwrap().clone();
    let mut fp_win_malleated = create_fingerprint_for_transaction(&tx_win, &v_early).unwrap();
    let fp_lose = create_fingerprint_for_transaction(&tx_lose, &v_late).unwrap();

    // Malleate fp_win: new trap proof (different trap_p so fingerprint_matches_transaction fails),
    // same (ds_tag, sender_ephemeral_pub, t_id, privacy_guard_hash), poisoned encrypted_timestamp = 0.
    let blinding_h = holder.blinding_scalar().unwrap();
    let e_pt = holder.public_point().unwrap();
    let c_pt = holder.commitment_point().unwrap();
    let trap = generate_sst_v5_proof(
        &alice.identity.signing_key,
        &blinding_h,
        &e_pt,
        &c_pt,
        &fp_win_malleated.ds_tag,
        &tx_win.t_id,
        &fp_win_malleated.privacy_guard_hash,
    )
    .unwrap();
    fp_win_malleated.encrypted_timestamp = 0;
    fp_win_malleated.commitment_c = trap.commitment_c;
    fp_win_malleated.trap_p = trap.trap_p;
    fp_win_malleated.sigma_c = trap.sigma_c;
    fp_win_malleated.sigma_z_x = trap.sigma_z_x;
    fp_win_malleated.sigma_z_h = trap.sigma_z_h;
    let eph_pub_bytes =
        crypto::decode_bs58_fixed::<32>(&fp_win_malleated.sender_ephemeral_pub, "eph").unwrap();
    let tid_bytes = crypto::decode_bs58_fixed::<32>(&tx_win.t_id, "tid").unwrap();
    let sig_digest = human_money_core::services::l2_gateway::calculate_l2_payload_hash_raw(
        &fp_win_malleated.voucher_hop_binding,
        &fp_win_malleated.ds_tag,
        &tid_bytes,
        &eph_pub_bytes,
        &fp_win_malleated.commitment_c,
        &fp_win_malleated.trap_p,
        &fp_win_malleated.sigma_c,
        &fp_win_malleated.sigma_z_x,
        &fp_win_malleated.sigma_z_h,
        fp_win_malleated.encrypted_timestamp,
        None,
        &fp_win_malleated.privacy_guard_hash,
        fp_win_malleated.non_redeemable_test_voucher,
    );
    fp_win_malleated.layer2_signature =
        bs58::encode(holder.sign(&sig_digest).to_bytes()).into_string();

    let proof = build_signed_proof(
        &alice.identity,
        vec![
            make_gossip_placeholder(&tx_win, &fp_win_malleated),
            make_gossip_placeholder(&tx_lose, &fp_lose),
        ],
        vec![fp_win_malleated, fp_lose],
    );

    let mut w = setup_in_memory_wallet(bob);
    w.add_voucher_instance("win_local".to_string(), v_early, VoucherStatus::Active);
    w.add_voucher_instance("lose_local".to_string(), v_late, VoucherStatus::Active);
    w.import_proof(proof, bob).unwrap();

    assert_eq!(
        w.voucher_store.vouchers["win_local"].status,
        VoucherStatus::Active,
        "Authentic earlier local winner must never be quarantined even if a malleated copy wins dedup"
    );
    assert!(matches!(
        w.voucher_store.vouchers["lose_local"].status,
        VoucherStatus::Quarantined { .. }
    ));
}
