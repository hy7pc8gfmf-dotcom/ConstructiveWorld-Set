(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.
From Stdlib Require Import Lia Lqa.
From Stdlib Require Import List.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import cp89_lcm_kit_leaf_ln.
Require Import cp89_lcm_kit_leaf_qr.

Open Scope Q_scope.

(* ==================== t1-01: ln_1_minus_ge_partial ==================== *)

Lemma ln_1_minus_ge_partial : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (q1m_partial t K) (q1m_partial t K + q1m_tail t K).
Proof.
  intros t K H0 H1.
  assert (Hb : (0 <= q1m_tail t K)%Q).
  { apply cp89_q1m_tail_pos; [ apply qleT_imp_le; exact H0
                             | apply qltT_imp_lt; exact H1 ]. }
  apply le_imp_qleT. clear H0 H1.
  assert (Hcle := Hb). clear Hb.
  lra.
Qed.

(* ==================== t1-02: ln_atanh_lower ==================== *)

Lemma ln_atanh_lower : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (2 * atanhQ_sum K t) (2 * atanhQ_sum K t + 2 * atanhQ_tail K t).
Proof.
  intros t K H0 H1.
  assert (Hb : (0 <= atanhQ_tail K t)%Q).
  { apply cp89_atanhQ_tail_pos; [ apply qleT_imp_le; exact H0
                                | apply qltT_imp_lt; exact H1 ]. }
  apply le_imp_qleT. clear H0 H1. lra.
Qed.

(* ==================== t1-03: ln_atanh_upper ==================== *)

Lemma ln_atanh_upper : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (atanhQ_sum (S K) t) (atanhQ_sum K t + atanhQ_tail K t).
Proof.
  intros t K H0 H1.
  assert (Hp0 : (0 <= t)%Q) by (apply qleT_imp_le; exact H0).
  assert (Hp1 : (t < 1)%Q) by (apply qltT_imp_lt; exact H1).
  clear H0 H1.
  assert (Hle2 : (qpow_nat t 2 <= t)%Q).
  { cbn [qpow_nat].
    apply (Qle_trans (t * (t * 1)) (t * 1)).
    - apply (Qmult_le_compat_nonneg t t (t * 1) 1%Q); split; lra.
    - rewrite (Qmult_1_r t). apply Qle_refl. }
  assert (Hd : (0 < 1 - qpow_nat t 2)%Q).
  { apply (Qlt_le_trans 0 (1 - t) (1 - qpow_nat t 2)).
    - unfold Qminus. cbn [Qopp]. lra.
    - apply (Qplus_le_compat 1 1 (- t) (- qpow_nat t 2)).
      + apply Qle_refl.
      + apply Qopp_le_compat. exact Hle2. }
  assert (Hq2 : (0 <= qpow_nat t 2)%Q).
  { apply Qmult_le_0_compat.
    - exact Hp0.
    - cbn [qpow_nat]. lra. }
  assert (Hd1 : (1 - qpow_nat t 2 <= 1)%Q) by lra.
  assert (Hbr : QleT' (qpow_nat t (2 * K + 1) * cp89_QrecipN (N.of_nat (2 * K + 1)))
                      ((qpow_nat t (2 * K + 1) * cp89_QrecipN (N.of_nat (2 * K + 1)))
                       / (1 - qpow_nat t 2))).
  { apply cp89_div_self_le.
    - apply Qmult_le_0_compat.
      + apply cp89_qpow_nat_pos. exact Hp0.
      + apply cp89_QrecipN_pos. lia.
    - exact Hd.
    - exact Hd1. }
  pose proof (qleT_imp_le _ _ Hbr) as Hs.
  apply le_imp_qleT. clear Hbr. cbn [atanhQ_sum]. unfold atanhQ_tail. lra.
Qed.

(* nat helper: the truncating subtraction of the nat layer *)
Lemma nat_add_sub_l : forall n m : nat, (n <= m)%nat -> (n + (m - n))%nat = m.
Proof. intros n m H. rewrite Nat.add_comm. apply Nat.sub_add. exact H. Qed.

(* ==================== t1-04: ln2_ge_partial ==================== *)
Lemma ln2_lit_pos : (0 <= (1 # (41 * 2 ^ 40))%Q)%Q.
Proof. unfold Qle. cbn [Qnum Qden]. simpl mult. lia. Qed.

Lemma ln2_ge_partial : forall K : nat, QleT' (ln2_pos_partial K) ln2_hi.
Proof.
  intro K. apply le_imp_qleT.
  destruct (le_lt_dec 40 K) as [Hge | Hlt].
  - assert (Hn : K = (40 + (K - 40))%nat) by lia.
    rewrite Hn at 1.
    assert (Hacc := cp89_l2p_accum (K - 40)).
    assert (Hg : (gsum2 40 (K - 40) <= qpow_nat half1 40)%Q).
    { assert (Hb := cp89_gsum2_bound 40 (K - 40)).
      assert (Hhp : (0 <= qpow_nat half1 (40 + (K - 40)))%Q)
        by (apply cp89_qpow_nat_pos, Qlt_le_weak, cp89_half1_pos).
      lra. }
    assert (Hm : (recip1 41%positive * gsum2 40 (K - 40)
                  <= recip1 41%positive * qpow_nat half1 40)%Q).
    { apply (Qmult_le_compat_nonneg (recip1 41%positive) (recip1 41%positive)
              (gsum2 40 (K - 40)) (qpow_nat half1 40)).
      - split.
        + apply qleT_imp_le, cp89_zero_le_recip1.
        + apply Qle_refl.
      - split.
        + apply cp89_gsum2_pos.
        + exact Hg. }
    assert (Hlit : (recip1 41%positive * qpow_nat half1 40
                    == (1 # (41 * 2 ^ 40))%Q)) by (vm_compute; reflexivity).
    assert (Hpin := ln2_pin_40).
    apply (Qle_trans (ln2_pos_partial (40 + (K - 40)))
                     (ln2_pos_partial 40
                      + recip1 41%positive * gsum2 40 (K - 40))).
    + exact Hacc.
    + apply (Qle_trans (ln2_pos_partial 40
                        + recip1 41%positive * gsum2 40 (K - 40))
                       (ln2_pos_partial 40
                        + recip1 41%positive * qpow_nat half1 40)).
      * apply Qplus_le_compat; [ apply Qle_refl | exact Hm ].
      * apply (Qplus_le_compat (ln2_pos_partial 40) ln2_S40
                 (recip1 41%positive * qpow_nat half1 40)
                 (1 # (41 * 2 ^ 40))%Q).
        -- apply qeq_imp_le. exact Hpin.
        -- apply qeq_imp_le. exact Hlit.
  - assert (Hmo := cp89_l2p_mono K (40 - K)).
    replace (K + (40 - K))%nat with (40%nat) in Hmo
      by (symmetry; apply nat_add_sub_l; apply Nat.lt_le_incl; exact Hlt).
    assert (Hpin := ln2_pin_40).
    assert (Hlp := ln2_lit_pos).
    apply (Qle_trans (ln2_pos_partial K) (ln2_pos_partial 40)).
    + exact Hmo.
    + unfold ln2_hi.
      apply (Qle_trans (ln2_pos_partial 40) ln2_S40).
      * apply qeq_imp_le. exact Hpin.
      * apply (Qplus_le_compat ln2_S40 ln2_S40 0%Q (1 # (41 * 2 ^ 40))%Q).
        -- apply Qle_refl.
        -- exact Hlp.
Qed.

(* ==================== t1-05: ln2_le_partial_geo ==================== *)

Lemma ln2_le_partial_geo : forall K : nat,
      QleT' ln2_lo (ln2_pos_partial K + rcp K * qpow_nat half1 K).
Proof.
  intro K. apply le_imp_qleT.
  assert (Htp : (0 <= rcp K * qpow_nat half1 K)%Q).
  { apply Qmult_le_0_compat.
    - apply qleT_imp_le, cp89_zero_le_recip1.
    - apply cp89_qpow_nat_pos. apply Qlt_le_weak, cp89_half1_pos. }
  destruct (le_lt_dec 40 K) as [Hge | Hlt].
  - assert (Hmo := cp89_l2p_mono 40 (K - 40)).
    replace (40 + (K - 40))%nat with K in Hmo
      by (symmetry; apply nat_add_sub_l; exact Hge).
    assert (Hpin := ln2_pin_40).
    unfold ln2_lo. lra.
  - assert (Htl := cp89_l2p_tail_le K (40 - K)).
    replace (K + (40 - K))%nat with (40%nat) in Htl
      by (symmetry; apply nat_add_sub_l; apply Nat.lt_le_incl; exact Hlt).
    assert (Hpin := ln2_pin_40).
    assert (Hg : (gsum2 K (40 - K) <= qpow_nat half1 K)%Q).
    { assert (Hb := cp89_gsum2_bound K (40 - K)).
      assert (Hhp : (0 <= qpow_nat half1 (K + (40 - K)))%Q)
        by (apply cp89_qpow_nat_pos, Qlt_le_weak, cp89_half1_pos).
      lra. }
    assert (Hr : (rcp K * gsum2 K (40 - K) <= rcp K * qpow_nat half1 K)%Q).
    { apply (Qmult_le_compat_nonneg (rcp K) (rcp K) (gsum2 K (40 - K))
              (qpow_nat half1 K)).
      - split.
        + apply qleT_imp_le, cp89_zero_le_recip1.
        + apply Qle_refl.
      - split.
        + apply cp89_gsum2_pos.
        + exact Hg. }
    unfold ln2_lo. lra.
Qed.
