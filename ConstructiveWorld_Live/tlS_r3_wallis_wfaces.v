(* Mission.  Establish positivity, monotonicity, geometric tail bounds, and
     rational bracket inequalities for the artanh and Mercator series used
     in the Wallis-Stirling evaluation.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, tlS_r3_wallis_def, tlS_r3_wallis_w, and
     tlS_r3_wallis_wpins.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_wfaces.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpins.

Open Scope Q_scope.

(* ==================== 1. positivity and division signs ==================== *)

Lemma tlR_rcp_lt0 : forall k : nat, (0 < rcp k)%Q.
Proof.
  intro k. unfold rcp, recip1, Qlt. cbn [Qnum Qden]. lia.
Qed.

Lemma tlR_qpow_nat_lt0 : forall (q : Q) (k : nat), (0 < q)%Q -> (0 < qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [qpow_nat].
  - lra.
  - apply Qmult_lt_0_compat; [ exact Hq | exact IH ].
Qed.

Lemma tlR_div_pos : forall a b : Q, (0 < a)%Q -> (0 < b)%Q -> (0 < a / b)%Q.
Proof.
  intros a b Ha Hb.
  assert (Hinv : (0 < / b)%Q) by (apply cp89_qinv_lt0; exact Hb).
  assert (Hnz : ~ b == 0) by (intro Hc; rewrite Hc in Hb; lra).
  assert (E : (a / b == a * / b)%Q) by (field; lra).
  rewrite E. apply Qmult_lt_0_compat; [ exact Ha | exact Hinv ].
Qed.

Lemma tlR_div_lt1 : forall a b : Q, (0 < b)%Q -> (a < b)%Q -> (a / b < 1)%Q.
Proof.
  intros a b Hb Hab.
  assert (Hnz : ~ b == 0) by (intro Hc; rewrite Hc in Hb; lra).
  apply (tlR_arith.cancel_lt (a / b) 1 b Hb).
  rewrite (Qmult_comm (a / b) b).
  rewrite (Qmult_div_r a b Hnz).
  rewrite (Qmult_1_l b). exact Hab.
Qed.

(* ==================== 2. artanh argument bounds ==================== *)

Lemma tlR_at_pos_strict : forall x : Q, (1 < x)%Q -> (0 < tlS_at x)%Q.
Proof.
  intros x Hx. unfold tlS_at. apply tlR_div_pos; lra.
Qed.

Lemma tlR_at_lt1 : forall x : Q, (0 < x + 1)%Q -> (tlS_at x < 1)%Q.
Proof.
  intros x Hx. unfold tlS_at. apply tlR_div_lt1; lra.
Qed.

Lemma tlR_at_mono : forall x x' : Q, (0 < x + 1)%Q -> (0 < x' + 1)%Q ->
      (x <= x')%Q -> (tlS_at x <= tlS_at x')%Q.
Proof.
  intros x x' Hx Hy Hle. unfold tlS_at.
  apply (tlR_arith.div_le_cross (x - 1) (x' - 1) (x + 1) (x' + 1) Hx Hy).
  assert (E : ((x' - 1) * (x + 1)
               == (x - 1) * (x' + 1) + 2 * (x' - x))%Q) by ring.
  rewrite E. lra.
Qed.

(* ==================== 3. power and partial-sum monotonicity ==================== *)

Lemma tlR_qpow_mono : forall (t t' : Q) (k : nat), (0 <= t)%Q -> (t <= t')%Q ->
      (qpow_nat t k <= qpow_nat t' k)%Q.
Proof.
  intros t t' k H0 Hle. induction k as [|k IH]; cbn [qpow_nat].
  - apply Qle_refl.
  - assert (H1 : (t * qpow_nat t k <= t' * qpow_nat t k)%Q)
      by (apply Qmult_le_compat_r; [ exact Hle | apply cp89_qpow_nat_pos; exact H0 ]).
    assert (H2 : (t' * qpow_nat t k <= t' * qpow_nat t' k)%Q).
    { apply Qmult_le_compat_nonneg.
      - split; [ lra | apply Qle_refl ].
      - split; [ apply cp89_qpow_nat_pos; exact H0 | exact IH ]. }
    apply Qle_trans with (t' * qpow_nat t k); assumption.
Qed.

Lemma tlR_atanhQ_sum_mono : forall (t t' : Q) (K : nat), (0 <= t)%Q -> (t <= t')%Q ->
      QleT' (atanhQ_sum K t) (atanhQ_sum K t').
Proof.
  intros t t' K H0 Hle. induction K as [|K IH]; cbn [atanhQ_sum].
  - apply le_imp_qleT. apply Qle_refl.
  - apply le_imp_qleT.
    pose proof (qleT_imp_le _ _ IH) as IHle.
    assert (Hm : (qpow_nat t (2 * K + 1) * rcp (2 * K)
                  <= qpow_nat t' (2 * K + 1) * rcp (2 * K))%Q).
    { apply Qmult_le_compat_r; [ apply tlR_qpow_mono; assumption | ].
      apply Qlt_le_weak. apply tlR_rcp_lt0. }
    apply Qle_trans with (atanhQ_sum K t' + qpow_nat t (2 * K + 1) * rcp (2 * K)).
    + apply Qplus_le_compat; [ exact IHle | apply Qle_refl ].
    + apply Qplus_le_compat; [ apply Qle_refl | exact Hm ].
Qed.

Lemma tlR_atanhQ_sum_strict_mono : forall (t t' : Q) (K : nat), (0 <= t)%Q ->
      (t < t')%Q -> QltT (atanhQ_sum (S K) t) (atanhQ_sum (S K) t').
Proof.
  intros t t' K H0 Hlt.
  apply qlt_imp_qltT.
  cbn [atanhQ_sum].
  assert (Hm : (atanhQ_sum K t <= atanhQ_sum K t')%Q)
    by (apply qleT_imp_le, tlR_atanhQ_sum_mono;
          [ exact H0 | apply Qlt_le_weak; exact Hlt ]).
  assert (Hrp : (0 < rcp (2 * K))%Q) by apply tlR_rcp_lt0.
  assert (Hp : (qpow_nat t (2 * K + 1) * rcp (2 * K)
                < qpow_nat t' (2 * K + 1) * rcp (2 * K))%Q).
  { assert (Hpow : (qpow_nat t (2 * K + 1) < qpow_nat t' (2 * K + 1))%Q).
    { assert (Hrec : forall (i : nat),
                  (qpow_nat t (S i) < qpow_nat t' (S i))%Q).
      { intro i. induction i as [|i IH].
        - cbn [qpow_nat]. rewrite (Qmult_1_r t'), (Qmult_1_r t). exact Hlt.
        - assert (H1 : (t * qpow_nat t (S i) <= t' * qpow_nat t (S i))%Q)
            by (apply Qmult_le_compat_r; [ apply Qlt_le_weak; exact Hlt
                                         | apply cp89_qpow_nat_pos; exact H0 ]).
          assert (Htp : (0 < t')%Q) by lra.
          assert (H2 : (t' * qpow_nat t (S i) <= t' * qpow_nat t' (S i))%Q).
          { rewrite (Qmult_comm t' (qpow_nat t (S i))),
                    (Qmult_comm t' (qpow_nat t' (S i))).
            apply (Qmult_le_compat_nonneg (qpow_nat t (S i)) (qpow_nat t' (S i))
                     t' t').
            - split; [ apply cp89_qpow_nat_pos; lra | apply Qlt_le_weak; exact IH ].
            - split; [ lra | apply Qle_refl ]. }
          assert (H3 : (t' * qpow_nat t (S i) < t' * qpow_nat t' (S i))%Q).
          { rewrite (Qmult_comm t' (qpow_nat t (S i))),
                    (Qmult_comm t' (qpow_nat t' (S i))).
            apply Qmult_lt_compat_r; [ exact Htp | exact IH ]. }
          apply Qle_lt_trans with (t' * qpow_nat t (S i)).
          + exact H1.
          + exact H3. }
      replace (2 * K + 1)%nat with (S (2 * K))%nat by lia.
      apply Hrec. }
    apply Qmult_lt_compat_r; [ exact Hrp | exact Hpow ]. }
  apply Qle_lt_trans with (atanhQ_sum K t' + qpow_nat t (2 * K + 1) * rcp (2 * K)).
  - apply Qplus_le_compat; [ exact Hm | apply Qle_refl ].
  - rewrite (Qplus_comm (atanhQ_sum K t') (qpow_nat t (2 * K + 1) * rcp (2 * K))),
            (Qplus_comm (atanhQ_sum K t') (qpow_nat t' (2 * K + 1) * rcp (2 * K))).
    apply Qplus_lt_le_compat; [ exact Hp | apply Qle_refl ].
Qed.

(* ==================== 4. geometric tail bounds ==================== *)

Lemma tlR_atanhQ_tail_lt0 : forall (t : Q) (K : nat), (0 < t)%Q -> (t < 1)%Q ->
      (0 < atanhQ_tail K t)%Q.
Proof.
  intros t K H0 H1. unfold atanhQ_tail.
  apply tlR_div_pos.
  - apply Qmult_lt_0_compat.
    + apply tlR_qpow_nat_lt0; exact H0.
    + apply tlR_rcp_lt0.
  - pose proof (cp89_qpow2_le t (Qlt_le_weak 0 t H0) (Qlt_le_weak t 1 H1)) as Hp2.
    lra.
Qed.

Lemma tlR_atanhQ_tail_mono_t : forall (t t' : Q) (K : nat), (0 <= t)%Q ->
      (t <= t')%Q -> (t' < 1)%Q -> (atanhQ_tail K t <= atanhQ_tail K t')%Q.
Proof.
  intros t t' K H0 Hle H1.
  unfold atanhQ_tail.
  assert (Ht'0 : (0 <= t')%Q) by lra.
  assert (Hpow : (qpow_nat t (2 * K + 1) <= qpow_nat t' (2 * K + 1))%Q)
    by (apply tlR_qpow_mono; [ exact H0 | exact Hle ]).
  assert (Hs : (qpow_nat t 2 <= qpow_nat t' 2)%Q)
    by (apply tlR_qpow_mono; [ exact H0 | exact Hle ]).
  assert (Hp2lt : (qpow_nat t' 2 < 1)%Q).
  { pose proof (cp89_qpow2_le t' Ht'0 (Qlt_le_weak t' 1 H1)) as Hq. lra. }
  assert (Hd : (0 < 1 - qpow_nat t 2)%Q) by lra.
  assert (Hd' : (0 < 1 - qpow_nat t' 2)%Q) by lra.
  assert (HA : (qpow_nat t (2 * K + 1) * rcp (2 * K)
                <= qpow_nat t' (2 * K + 1) * rcp (2 * K))%Q).
  { apply Qmult_le_compat_r; [ exact Hpow | apply Qlt_le_weak; apply tlR_rcp_lt0 ]. }
  apply (tlR_arith.div_le_cross
          (qpow_nat t (2 * K + 1) * rcp (2 * K))
          (qpow_nat t' (2 * K + 1) * rcp (2 * K))
          (1 - qpow_nat t 2) (1 - qpow_nat t' 2) Hd Hd').
  apply (Qmult_le_compat_nonneg (qpow_nat t (2 * K + 1) * rcp (2 * K))
           (qpow_nat t' (2 * K + 1) * rcp (2 * K))
           (1 - qpow_nat t' 2) (1 - qpow_nat t 2)).
  - split;
      [ apply Qmult_le_0_compat;
          [ apply cp89_qpow_nat_pos; lra
          | apply qleT_imp_le, cp89_zero_le_recip1 ]
      | exact HA ].
  - split; [ apply Qlt_le_weak; exact Hd' | lra ].
Qed.

Lemma tlR_atanhQ_tail_dec : forall (t : Q) (K i : nat), (0 <= t)%Q -> (t < 1)%Q ->
      (atanhQ_tail (K + i) t <= atanhQ_tail K t)%Q.
Proof.
  intros t K i H0 H1. unfold atanhQ_tail.
  assert (Hpow : (qpow_nat t (2 * (K + i) + 1) <= qpow_nat t (2 * K + 1))%Q).
  { assert (Hstep : forall (a b : nat), (b <= a)%nat ->
              (qpow_nat t a <= qpow_nat t b)%Q).
    { intros a b Hba. assert (Hsplit : exists c : nat, (a = b + c)%nat)
        by (exists ((a - b)%nat); lia).
      destruct Hsplit as [c Hc]. rewrite Hc. clear Hc Hba a.
      induction c as [|c IH].
      - rewrite Nat.add_0_r. apply Qle_refl.
      - replace (b + S c)%nat with (S (b + c)) by lia.
        cbn [qpow_nat].
        assert (Hm : (t * qpow_nat t (b + c) <= 1 * qpow_nat t (b + c))%Q)
          by (apply Qmult_le_compat_r;
                [ apply Qlt_le_weak; exact H1
                | apply cp89_qpow_nat_pos; lra ]).
        rewrite (Qmult_1_l (qpow_nat t (b + c))) in Hm.
        apply Qle_trans with (qpow_nat t (b + c)).
        + exact Hm.
        + exact IH. }
    replace (2 * (K + i) + 1)%nat with ((2 * K + 1) + (2 * i))%nat by lia.
    apply Hstep. lia. }
  assert (Hrcp : (rcp (2 * (K + i)) <= rcp (2 * K))%Q).
  { apply qleT_imp_le. apply cp89_recip_le.
    replace (2 * (K + i))%nat with (2 * K + 2 * i)%nat by lia.
    apply cp89_rpn_mono. }
  assert (Hden : (0 < 1 - qpow_nat t 2)%Q).
  { apply (Qlt_le_trans 0 (1 - t) (1 - qpow_nat t 2)).
    - lra.
    - apply (Qplus_le_compat 1 1 (- t) (- qpow_nat t 2)).
      + apply Qle_refl.
      + apply Qopp_le_compat.
        pose proof (cp89_qpow2_le t H0 (Qlt_le_weak t 1 H1)) as Hq.
        exact Hq. }
  apply (tlR_arith.div_le_cross
          (qpow_nat t (2 * (K + i) + 1) * rcp (2 * (K + i)))
          (qpow_nat t (2 * K + 1) * rcp (2 * K))
          (1 - qpow_nat t 2) (1 - qpow_nat t 2) Hden Hden).
  apply Qmult_le_compat_r.
  - apply Qmult_le_compat_nonneg.
    + split; [ apply cp89_qpow_nat_pos; lra | exact Hpow ].
    + split; [ apply qleT_imp_le, cp89_zero_le_recip1 | exact Hrcp ].
  - apply Qlt_le_weak. exact Hden.
Qed.

(* One tail at the base index covers the whole later window. *)
Lemma tlR_atanhQ_sum_upper_chain : forall (t : Q) (K d : nat), QleT' 0 t ->
      QltT t 1 -> QleT' (atanhQ_sum (K + d) t)
                        (atanhQ_sum K t
                         + (inject_Z (Z.of_nat d) * atanhQ_tail K t
                            + atanhQ_tail K t)).
Proof.
  intros t K d H0 H1. induction d as [|d IH].
  - rewrite Nat.add_0_r. apply le_imp_qleT.
    pose proof (qleT_imp_le _ _ (cp89_atanhQ_tail_pos t K H0 H1)) as Htp.
    assert (E0 : (inject_Z (Z.of_nat 0) == 0)%Q) by reflexivity.
    rewrite E0. lra.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    apply le_imp_qleT.
    pose proof (qleT_imp_le _ _
                 (ln_atanh_upper t (K + d) H0 H1)) as Hs.
    pose proof (tlR_atanhQ_tail_dec t K d (qleT_imp_le _ _ H0)
                  (qltT_imp_lt _ _ H1)) as Htd.
    pose proof (qleT_imp_le _ _ IH) as IHle.
    assert (Hz : Z.of_nat (S d) = (Z.of_nat d + 1)%Z) by apply Nat2Z.inj_succ.
    assert (Ed : (inject_Z (Z.of_nat (S d)) == inject_Z (Z.of_nat d) + 1)%Q).
    { rewrite Hz.
      rewrite inject_Z_plus.
      assert (E1 : (inject_Z 1 == 1)%Q) by reflexivity.
      rewrite E1.
      reflexivity. }
    rewrite Ed.
    assert (Edist : ((inject_Z (Z.of_nat d) + 1) * atanhQ_tail K t
                     == inject_Z (Z.of_nat d) * atanhQ_tail K t
                        + atanhQ_tail K t)%Q) by ring.
    rewrite Edist.
    apply Qle_trans with (atanhQ_sum (K + d) t + atanhQ_tail (K + d) t).
    + exact Hs.
    + apply Qle_trans with (atanhQ_sum (K + d) t + atanhQ_tail K t).
      * apply Qplus_le_compat; [ apply Qle_refl | exact Htd ].
      * apply Qle_trans
          with ((atanhQ_sum K t
                 + (inject_Z (Z.of_nat d) * atanhQ_tail K t + atanhQ_tail K t))
                + atanhQ_tail K t).
        -- apply Qplus_le_compat; [ exact IHle | apply Qle_refl ].
        -- lra.
Qed.

Lemma tlR_sub_add_le : forall t x y : Q, (0 <= t)%Q -> (0 <= t * x)%Q ->
      ((t - t * x) + (t * x - t * y) <= t - t * y)%Q.
Proof.
  intros t x y H0 Hpx. lra.
Qed.

Lemma tlR_geo_half : forall m p q : Q, (m * (1 - (1 # 2)) == p - q)%Q ->
      (p == (1 # 2048))%Q -> (0 < q)%Q -> (m < (1 # 1024))%Q.
Proof.
  intros m p q E1 E2 E3. lra.
Qed.

(* The odd partial sum stays below the closed geometric form. *)
Lemma tlR_atanhQ_sum_le_geo : forall (t : Q) (K : nat), (0 <= t)%Q -> (t < 1)%Q ->
      (atanhQ_sum K t <= t / (1 - qpow_nat t 2))%Q.
Proof.
  intros t K H0 H1.
  assert (Hden : (0 < 1 - qpow_nat t 2)%Q).
  { apply (Qlt_le_trans 0 (1 - t) (1 - qpow_nat t 2)).
    - lra.
    - apply (Qplus_le_compat 1 1 (- t) (- qpow_nat t 2)).
      + apply Qle_refl.
      + apply Qopp_le_compat.
        pose proof (cp89_qpow2_le t H0 (Qlt_le_weak t 1 H1)) as Hq.
        exact Hq. }
  assert (Hd0 : (0 <= 1 - qpow_nat t 2)%Q) by lra.
  assert (Hr1 : forall n : nat, (rcp (2 * n) <= 1)%Q).
  { intro n. unfold rcp, recip1, Qle. cbn [Qnum Qden].
    rewrite cp89_Zpos_rpn. lia. }
  assert (Hstep : forall n : nat,
            ((1 - qpow_nat t 2) * (qpow_nat t (2 * n + 1) * rcp (2 * n))
             <= t * qpow_nat t (2 * n) - t * qpow_nat t (2 * n + 2))%Q).
  { intro n.
    pose proof (cp89_qpow_nat_pos t (2 * n + 1) H0) as Hp0.
    assert (Ep2 : (qpow_nat t (2 * n + 2)
                   == qpow_nat t (2 * n) * qpow_nat t 2)%Q).
    { replace (2 * n + 2)%nat with (S (S (2 * n)))%nat by lia.
      cbn [qpow_nat]. ring. }
    assert (Er2 : (t * qpow_nat t (2 * n) - t * qpow_nat t (2 * n + 2)
                   == t * qpow_nat t (2 * n) * (1 - qpow_nat t 2))%Q).
    { rewrite Ep2. ring. }
    rewrite Er2.
    assert (Ep1 : (qpow_nat t (2 * n + 1) == t * qpow_nat t (2 * n))%Q).
    { replace (2 * n + 1)%nat with (S (2 * n))%nat by lia.
      cbn [qpow_nat]. lra. }
    assert (Hpr : (qpow_nat t (2 * n + 1) * rcp (2 * n)
                   <= qpow_nat t (2 * n + 1) * 1)%Q).
    { apply (Qmult_le_compat_nonneg (qpow_nat t (2 * n + 1))
               (qpow_nat t (2 * n + 1)) (rcp (2 * n)) 1).
      - split; [ exact Hp0 | apply Qle_refl ].
      - split; [ apply qleT_imp_le, cp89_zero_le_recip1 | apply Hr1 ]. }
    rewrite (Qmult_1_r (qpow_nat t (2 * n + 1))) in Hpr.
    rewrite (Qmult_comm (1 - qpow_nat t 2)
              (qpow_nat t (2 * n + 1) * rcp (2 * n))).
    apply (proj2 (Qmult_le_r (qpow_nat t (2 * n + 1) * rcp (2 * n))
                   (t * qpow_nat t (2 * n)) (1 - qpow_nat t 2) Hden)).
    apply Qle_trans with (qpow_nat t (2 * n + 1)).
    - exact Hpr.
    - exact (qeq_imp_le _ _ Ep1). }
  assert (Hinv : forall n : nat,
            ((1 - qpow_nat t 2) * atanhQ_sum n t
             <= t - t * qpow_nat t (2 * n))%Q).
  { intro n. induction n as [|n IH].
    - cbn [atanhQ_sum qpow_nat]. rewrite Qmult_0_r. rewrite Qmult_1_r.
      apply Qle_trans with 0%Q.
      + apply Qle_refl.
      + lra.
    - cbn [atanhQ_sum].
      replace (qpow_nat t (2 * S n)) with (qpow_nat t (2 * n + 2))%Q
        by (f_equal; lia).
      pose proof (Hstep n) as Hs.
      assert (Hd2 : ((1 - qpow_nat t 2)
                     * (atanhQ_sum n t + qpow_nat t (2 * n + 1) * rcp (2 * n))
                     <= (1 - qpow_nat t 2) * atanhQ_sum n t
                        + (1 - qpow_nat t 2)
                          * (qpow_nat t (2 * n + 1) * rcp (2 * n)))%Q) by lra.
      apply Qle_trans
        with ((1 - qpow_nat t 2) * atanhQ_sum n t
              + (1 - qpow_nat t 2) * (qpow_nat t (2 * n + 1) * rcp (2 * n))).
      + exact Hd2.
      + apply Qle_trans
          with ((t - t * qpow_nat t (2 * n))
                + (1 - qpow_nat t 2) * (qpow_nat t (2 * n + 1) * rcp (2 * n))).
        * apply Qplus_le_compat; [ exact IH | apply Qle_refl ].
        * apply Qle_trans
            with ((t - t * qpow_nat t (2 * n))
                  + (t * qpow_nat t (2 * n) - t * qpow_nat t (2 * n + 2))).
          -- apply Qplus_le_compat; [ apply Qle_refl | exact Hs ].
          -- assert (Hpx : (0 <= t * qpow_nat t (2 * n))%Q)
               by (apply Qmult_le_0_compat;
                     [ exact H0 | apply cp89_qpow_nat_pos; exact H0 ]).
             apply tlR_sub_add_le; [ exact H0 | exact Hpx ]. }
  pose proof (Hinv K) as Hk.
  rewrite (Qmult_comm (1 - qpow_nat t 2) (atanhQ_sum K t)) in Hk.
  assert (Htpk : (0 <= t * qpow_nat t (2 * K))%Q)
    by (apply Qmult_le_0_compat; [ exact H0 | apply cp89_qpow_nat_pos; exact H0 ]).
  assert (Hk2 : (atanhQ_sum K t * (1 - qpow_nat t 2) <= t)%Q).
  { apply Qle_trans with (t - t * qpow_nat t (2 * K)).
    - exact Hk.
    - apply (proj2 (Qle_minus_iff (t - t * qpow_nat t (2 * K)) t)). lra. }
  exact (qleT_imp_le _ _
          (cp89_qle_div_r (atanhQ_sum K t) t (1 - qpow_nat t 2) Hk2 Hden)).
Qed.

(* ==================== 5. Wallis product chain bounds ==================== *)

Lemma tlR_wallis_mono_chain : forall m1 m2 : nat, (m1 <= m2)%nat ->
      QleT' (tlR_wallis m1) (tlR_wallis m2).
Proof.
  intros m1 m2. revert m1. induction m2 as [|m2 IH]; intros m1 Hle.
  - assert (Hm10 : m1 = 0%nat) by lia.
    rewrite Hm10. apply le_imp_qleT. apply Qle_refl.
  - destruct (Nat.eq_dec m1 (S m2)) as [Heq | Hne].
    + rewrite Heq. apply le_imp_qleT. apply Qle_refl.
    + assert (Hle' : (m1 <= m2)%nat) by lia.
      apply le_imp_qleT.
      apply Qle_trans with (tlR_wallis m2).
      * exact (qleT_imp_le _ _ (IH m1 Hle')).
      * exact (qleT_imp_le _ _ (tlR_wallis_mono m2)).
Qed.

Lemma tlR_close_dec_chain : forall m1 m2 : nat, (m1 <= m2)%nat ->
      QleT' (tlR_wallis m2 * tlR_wclose m2) (tlR_wallis m1 * tlR_wclose m1).
Proof.
  intros m1 m2. revert m1. induction m2 as [|m2 IH]; intros m1 Hle.
  - assert (Hm10 : m1 = 0%nat) by lia.
    rewrite Hm10. apply le_imp_qleT. apply Qle_refl.
  - destruct (Nat.eq_dec m1 (S m2)) as [Heq | Hne].
    + rewrite Heq. apply le_imp_qleT. apply Qle_refl.
    + assert (Hle' : (m1 <= m2)%nat) by lia.
      apply le_imp_qleT.
      apply Qle_trans with (tlR_wallis m2 * tlR_wclose m2).
      * exact (qleT_imp_le _ _ (tlR_wallis_close_dec m2)).
      * exact (qleT_imp_le _ _ (IH m1 Hle')).
Qed.

(* ==================== 6. ln 2 and Wallis bracket bounds ==================== *)

(* The Mercator partial sum strictly grows with the index at a positive
   base. *)
Lemma tlR_q1m_strict : forall (t : Q) (K d : nat), (0 < t)%Q -> (0 < d)%nat ->
      (q1m_partial t K < q1m_partial t (K + d))%Q.
Proof.
  intros t K d Ht Hd.
  assert (Hstep : (q1m_partial t (K + (d - 1)) < q1m_partial t (K + d))%Q).
  { replace (K + d)%nat with (S (K + (d - 1)))%nat by lia.
    cbn [q1m_partial].
    assert (Hp : (0 < qpow_nat t (S (K + (d - 1))) * rcp (K + (d - 1)))%Q).
    { apply Qmult_lt_0_compat.
      - apply tlR_qpow_nat_lt0; exact Ht.
      - apply tlR_rcp_lt0. }
    assert (Hge : (0 <= q1m_partial t (K + (d - 1)))%Q).
    { pose proof (qleT_imp_le _ _
                   (cp89_q1m_mono t 0 (K + (d - 1)) (Qlt_le_weak 0 t Ht))) as Hm.
      rewrite Nat.add_0_l in Hm. change (q1m_partial t 0) with 0%Q in Hm. lra. }
    lra. }
  destruct d as [|d']; [ lia | ].
  replace (S d' - 1)%nat with d'%nat in Hstep by lia.
  replace (K + S d')%nat with (S (K + d'))%nat in Hstep by lia.
  replace (K + S d')%nat with (S (K + d'))%nat by lia.
  pose proof (qleT_imp_le _ _
                (cp89_q1m_mono t K d' (Qlt_le_weak 0 t Ht))) as Hm.
  pose proof Hstep as Hs.
  lra.
Qed.

Lemma tlR_ln2_lo_gt_p10 : (q1m_partial half1 10 < ln2_lo)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ cp89_ln2_lo_pin) as Hpin.
  apply (Qlt_le_trans (q1m_partial half1 10) (q1m_partial half1 40) ln2_lo).
  - replace 40%nat with (10 + 30)%nat by lia.
    apply tlR_q1m_strict; [ apply cp89_half1_pos | lia ].
  - exact (qeq_imp_le _ _ Hpin).
Qed.

Lemma tlR_ln2_hi_lt_form :
  (ln2_hi < q1m_partial half1 10 + (1 # 1024) + q1m_tail half1 40)%Q.
Proof.
  pose proof (qeqT_imp_qeq _ _ cp89_ln2_hi_pin) as Hhi.
  assert (Hmid : (q1m_partial half1 40 + q1m_tail half1 40
                  < q1m_partial half1 10 + (1 # 1024) + q1m_tail half1 40)%Q).
  { assert (Hacc : (q1m_partial half1 40
                  <= q1m_partial half1 10 + rcp 10 * q1mg half1 10 30)%Q).
    { pose proof (cp89_q1m_accum half1 10 30
                    (Qlt_le_weak 0 half1 cp89_half1_pos)) as Ha.
      replace (10 + 30)%nat with 40%nat in Ha by lia.
      assert (Ercp : (rcp 10 == (1 # 11))%Q) by (vm_compute; reflexivity).
      replace (rcp 10) with (1 # 11)%Q in Ha by reflexivity.
      exact (qleT_imp_le _ _ Ha). }
    assert (Hgeo : (q1mg half1 10 30 < (1 # 1024))%Q).
    { pose proof (qeqT_imp_qeq _ _ (cp89_q1mg_geo_id half1 10 30)) as Eg.
      replace half1 with (1 # 2)%Q in Eg by reflexivity.
      assert (Ep11 : (qpow_nat (1 # 2) 11 == (1 # 2048))%Q)
        by (vm_compute; reflexivity).
      assert (Hp41 : (0 < qpow_nat (1 # 2) 41)%Q)
        by (apply tlR_qpow_nat_lt0; lra).
      exact (tlR_geo_half (q1mg (1 # 2) 10 30) (qpow_nat (1 # 2) 11)
              (qpow_nat (1 # 2) 41) Eg Ep11 Hp41). }
    assert (Htail : (q1m_tail half1 40 < (1 # 1099511627776))%Q).
    { unfold q1m_tail. vm_compute. reflexivity. }
    apply Qle_lt_trans
      with ((q1m_partial half1 10 + (1 # 11) * q1mg half1 10 30)
            + q1m_tail half1 40).
    - apply Qplus_le_compat.
      + exact Hacc.
      + apply Qle_refl.
    - apply Qplus_lt_le_compat.
      + exact Hgeo.
      + apply Qle_refl. }
  rewrite <- Hhi in Hmid.
  exact Hmid.
Qed.

(* Lower endpoint bound: the depth-10 Mercator partial sum plus the depth-5
   Wallis artanh argument lies strictly below tlR_w_lo. *)
Lemma tlR_w_lo_lower :
  QltT (2 * q1m_partial half1 10 + 2 * tlS_at (tlR_wallis 5)) tlR_w_lo.
Proof.
  apply qlt_imp_qltT. unfold tlR_w_lo, tlS_lb.
  assert (Hx : (1 < tlR_wallis 40)%Q) by (apply qltT_imp_lt, tlR_wallis_one_lt).
  assert (H5 : (tlR_wallis 5 <= tlR_wallis 40)%Q)
    by (apply qleT_imp_le, tlR_wallis_mono_chain; lia).
  assert (Hw5p : (0 < tlR_wallis 5 + 1)%Q)
    by (pose proof (qleT_imp_le _ _ (tlR_wallis_ge1 5)); lra).
  assert (Hw40p : (0 < tlR_wallis 40 + 1)%Q)
    by (pose proof (qleT_imp_le _ _ (tlR_wallis_ge1 40)); lra).
  assert (Hat : (tlS_at (tlR_wallis 5) <= tlS_at (tlR_wallis 40))%Q)
    by (apply tlR_at_mono; assumption).
  assert (Hone : (atanhQ_sum 1 (tlS_at (tlR_wallis 40))
                  == tlS_at (tlR_wallis 40))%Q).
  { cbn [atanhQ_sum].
    assert (E1 : (qpow_nat (tlS_at (tlR_wallis 40)) (2 * 0 + 1)
                  == tlS_at (tlR_wallis 40))%Q).
    { replace (2 * 0 + 1)%nat with 1%nat by lia.
      cbn [qpow_nat]. lra. }
    assert (E2 : (rcp (2 * 0) == 1)%Q)
      by (unfold rcp, recip1; vm_compute; reflexivity).
    rewrite E1, E2. lra. }
  assert (Hfirst : (tlS_at (tlR_wallis 40)
                    <= atanhQ_sum 40 (tlS_at (tlR_wallis 40)))%Q).
  { pose proof (qleT_imp_le _ _
                 (cp89_atanhQ_mono (tlS_at (tlR_wallis 40)) 1 39
                   (Qlt_le_weak 0 (tlS_at (tlR_wallis 40))
                     (tlR_at_pos_strict (tlR_wallis 40) Hx)))) as Hm.
    replace (1 + 39)%nat with 40%nat in Hm by lia.
    rewrite Hone in Hm. exact Hm. }
  assert (Hl2 : (q1m_partial half1 10 < ln2_lo)%Q) by apply tlR_ln2_lo_gt_p10.
  lra.
Qed.

(* Upper endpoint bound: the depth-10 Mercator partial sum with its geometric
   window and tail, plus the depth-20 companion bracket, lies strictly above
   tlR_w_hi. *)
Lemma tlR_w_hi_upper :
  QltT tlR_w_hi
       (2 * (q1m_partial half1 10 + (1 # 1024) + q1m_tail half1 40)
        + 2 * (tlS_at (tlR_wallis 20 * tlR_wclose 20)
                 / (1 - qpow_nat (tlS_at (tlR_wallis 20 * tlR_wclose 20)) 2)
               + atanhQ_tail 40 (tlS_at (tlR_wallis 20 * tlR_wclose 20)))).
Proof.
  apply qlt_imp_qltT. unfold tlR_w_hi, tlS_ub.
  set (x' := tlR_wallis 20 * tlR_wclose 20).
  set (T := tlS_at x').
  assert (Hdec : (tlR_wallis 40 * tlR_wclose 40 <= x')%Q).
  { apply qleT_imp_le, tlR_close_dec_chain; lia. }
  assert (H1 : (1 < x')%Q).
  { assert (Hwc : (1 < tlR_wclose 20)%Q)
      by (apply qltT_imp_lt, tlR_wclose_mono).
    assert (Hw : (1 <= tlR_wallis 20)%Q)
      by (apply qleT_imp_le, tlR_wallis_ge1).
    unfold x'.
    assert (Hs1 : (1 * tlR_wclose 20 <= tlR_wallis 20 * tlR_wclose 20)%Q).
    { apply Qmult_le_compat_r; [ exact Hw | apply Qlt_le_weak; exact Hwc ]. }
    rewrite (Qmult_1_l (tlR_wclose 20)) in Hs1. lra. }
  assert (Hx'1 : (1 < tlR_wallis 40 * tlR_wclose 40)%Q).
  { assert (Hwc : (1 < tlR_wclose 40)%Q)
      by (apply qltT_imp_lt, tlR_wclose_mono).
    assert (Hw : (1 <= tlR_wallis 40)%Q)
      by (apply qleT_imp_le, tlR_wallis_ge1).
    assert (Hs1 : (1 * tlR_wclose 40 <= tlR_wallis 40 * tlR_wclose 40)%Q).
    { apply Qmult_le_compat_r; [ exact Hw | apply Qlt_le_weak; exact Hwc ]. }
    rewrite (Qmult_1_l (tlR_wclose 40)) in Hs1. lra. }
  assert (HT0 : (0 < T)%Q)
    by (unfold T; apply tlR_at_pos_strict; exact H1).
  assert (HT1 : (T < 1)%Q)
    by (unfold T; apply tlR_at_lt1; lra).
  assert (HTp : (T <= 1)%Q) by lra.
  assert (Hdcp : (0 < tlR_wallis 40 * tlR_wclose 40 + 1)%Q) by lra.
  assert (Hxp : (0 < x' + 1)%Q) by lra.
  assert (Htl : (tlS_at (tlR_wallis 40 * tlR_wclose 40) <= T)%Q)
    by (apply tlR_at_mono; assumption).
  assert (Hln : (ln2_hi < q1m_partial half1 10 + (1 # 1024)
                        + q1m_tail half1 40)%Q) by apply tlR_ln2_hi_lt_form.
  assert (Hsum : (atanhQ_sum 40 (tlS_at (tlR_wallis 40 * tlR_wclose 40))
                  <= T / (1 - qpow_nat T 2))%Q).
  { pose proof (tlR_atanhQ_sum_le_geo T 40 (Qlt_le_weak 0 T HT0) HT1) as Hg.
    pose proof (qleT_imp_le _ _
                 (tlR_atanhQ_sum_mono
                   (tlS_at (tlR_wallis 40 * tlR_wclose 40)) T 40
                   (Qlt_le_weak 0 (tlS_at (tlR_wallis 40 * tlR_wclose 40))
                     (tlR_at_pos_strict (tlR_wallis 40 * tlR_wclose 40) Hx'1))
                   Htl)) as Hm.
    lra. }
  assert (Htail : (atanhQ_tail 40 (tlS_at (tlR_wallis 40 * tlR_wclose 40))
                   <= atanhQ_tail 40 T)%Q).
  { pose proof (tlR_atanhQ_tail_mono_t
                   (tlS_at (tlR_wallis 40 * tlR_wclose 40)) T 40
                   (Qlt_le_weak 0 (tlS_at (tlR_wallis 40 * tlR_wclose 40))
                     (tlR_at_pos_strict (tlR_wallis 40 * tlR_wclose 40) Hx'1))
                   Htl HT1) as Hm.
    exact Hm. }
  pose proof Hsum as Hs.
  pose proof Htail as Ht.
  lra.
Qed.
