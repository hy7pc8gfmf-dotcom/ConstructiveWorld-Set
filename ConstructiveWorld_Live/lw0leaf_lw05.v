(* ========================================================================= *)
(* Module   : lw0leaf_lw05                                                   *)
(* Mission. Geometric decay and telescoping slack toolkit for the            *)
(*   alternating-series irrationality isolation: a generic geometric         *)
(*   vanishing witness for C * rho^j with any rate 0 < rho < 1, a k-step     *)
(*   integration-by-parts slack recursion W(j+k) <= W(j) * rho^k, the        *)
(*   Cauchy witness for alternating partial sums of the slack family,       *)
(*   two-sided remainder windows for finite sum segments, and the slack     *)
(*   form of the endpoint-corrected three-point estimate with explicit      *)
(*   endpoint parameters s and t.                                           *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qabs, QArith.Qminmax, Lia,    *)
(*   ZArith; S01_BaseRing, S02_CauchyComplete, S03_QExp, S10_KVQuantTrig,   *)
(*   PiEnvelope, UpReqIrrationalCriterion, UpReqAltSumPos, LW2TrigBridge,   *)
(*   LW0MLicBridge, LW0PiIrrational; companion modules lw0leaf_lw01 and     *)
(*   lw0leaf_lw03.                                                          *)
(* References. ConstructiveWorld_Live/Local/LW0LeibSeparation.v, source     *)
(*   lines 1043-1660; Bernoulli linear lower bound c^j >= 1 + j*(c-1);      *)
(*   alternating series remainder estimate.                                 *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" lw0leaf_lw05.v *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
Require Export lw0leaf_lw01.
Require Export lw0leaf_lw03.

(* ========================================================================= *)
(* Section 1. Scope. This leaf carries the slack toolkit that replaces the   *)
(*   vanishing slot of the alternating-series isolation argument:           *)
(*   - lw0_geom_lin_lb (Bernoulli linear lower bound c^j >= 1 + j*(c-1))    *)
(*     supplies the denominator step of the decay estimate;                 *)
(*   - the geometric decay witness replaces the fixed rate 25/27 by any     *)
(*     rate rho(d) := (10/3 + d)^2 * 5/84 with 0 < rho(d) < 1;              *)
(*   - the per-step integration-by-parts slack recursion W(j+k) <=          *)
(*     W(j) * rho^k closes the telescoping sum;                             *)
(*   - the alternating partial-sum remainder window gives the two-sided     *)
(*     finite-sum bound of width W(m);                                      *)
(*   - the endpoint-corrected three-point bound |pair(f, sigma_m)(q) - K|   *)
(*     <= |F(q)| * t + |F'(q)| * s + |tail| carries the endpoint room of    *)
(*     the former second slot through explicit slack bounds s and t.        *)
(* ========================================================================= *)

(* Utility lemma A: Qabs three-term triangle, the generic core of the       *)
(* three-point estimate of the main piece.                                  *)
Lemma leibsep_abs3_split : forall A B C : Q,
  QleT' (Qabs (A + B + C)) (Qabs A + Qabs B + Qabs C).
Proof.
  intros A B C. apply Qle_to_QleT'.
  apply (Qle_trans _ (Qabs A + Qabs (B + C))).
  - setoid_replace (A + B + C) with (A + (B + C)) by ring.
    apply Qabs_triangle.
  - setoid_replace (Qabs A + Qabs B + Qabs C)
      with (Qabs A + (Qabs B + Qabs C)) by ring.
    apply Qplus_le_compat.
    + apply Qle_refl.
    + apply Qabs_triangle.
Defined.

(* Utility lemma B: nonnegativity (and positivity, given 10/3 + d > 0) of   *)
(* the rate rho(d) := (10/3 + d)^2 * 5/84, by case split on the sign of     *)
(* 10/3 + d.                                                                *)
Lemma leibsep_rho_nonneg : forall d : Q,
  QleT' 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))%Q.
Proof.
  intros d.
  assert (Hsq : QleT' 0 ((10 / 3 + d) * (10 / 3 + d))%Q).
  { destruct (Qlt_le_dec (10 / 3 + d) 0) as [Hn | Hp].
    - assert (H0 : QleT' (10 / 3 + d) 0)
        by (apply Qle_to_QleT'; apply Qlt_le_weak; exact Hn).
      assert (Hneg : QleT' 0 (-(10 / 3 + d))%Q).
      { pose proof (lw0_opp_le_swap (10 / 3 + d) 0 H0) as Hsw.
        apply (qleT'_trans 0 (- 0)%Q (-(10 / 3 + d))).
        + apply qeq_leT'. apply qeq_imp_qeqT. ring.
        + exact Hsw. }
      apply (qleT'_trans (0 # 1) (-(10 / 3 + d) * -(10 / 3 + d))%Q
                         ((10 / 3 + d) * (10 / 3 + d))%Q).
      + apply (lw0_qmul_le0T _ _ Hneg Hneg).
      + apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - assert (Hpos : QleT' 0 (10 / 3 + d))
        by (apply Qle_to_QleT'; exact Hp).
      apply (lw0_qmul_le0T _ _ Hpos Hpos). }
  assert (Hfrac : QleT' 0 ((5 # 1) / (84 # 1))%Q).
  { apply Qle_to_QleT'. apply Qlt_le_weak. unfold Qdiv.
    apply Qmult_lt_0_compat.
    - exact leibsep_qlt_5.
    - apply Qinv_lt_0_compat. exact leibsep_qlt_84. }
  assert (Hrho0 : QleT' 0 (((10 / 3 + d) * (10 / 3 + d))%Q
                           * ((5 # 1) / (84 # 1))%Q))
    by exact (lw0_qmul_le0T _ _ Hsq Hfrac).
  apply (qleT'_trans (0 # 1) _ _ Hrho0).
  apply qeq_leT'. apply qeq_imp_qeqT. unfold Qdiv. apply Qmult_assoc.
Defined.

Lemma leibsep_rho_pos : forall d : Q, QltT 0 (10 / 3 + d)%Q ->
  QltT 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))%Q.
Proof.
  intros d Hd. apply Qlt_to_QltT. unfold Qdiv. apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat.
    + apply Qmult_lt_0_compat; apply QltT_to_Qlt; exact Hd.
    + exact leibsep_qlt_5.
  - apply Qinv_lt_0_compat. exact leibsep_qlt_84.
Defined.

(* Utility lemma C: reciprocal identity q_pow x k * q_pow (Qinv x) k == 1   *)
(* for x different from zero.  The statement is carried in Set: the         *)
(* nonzero side is QeqT x 0 -> Empty_set and the conclusion is QeqT.        *)
Lemma leibsep_qpow_recip_mul : forall (x : Q) (k : nat),
  (QeqT x 0 -> Empty_set) -> QeqT (q_pow x k * q_pow (Qinv x) k) 1%Q.
Proof.
  intros x k Hx.
  apply qeq_imp_qeqT.
  rewrite (lw0_q_pow_mult x (Qinv x) k).
  assert (E : x * Qinv x == 1%Q)
    by (apply Qmult_inv_r; intro Hc; destruct (Hx (qeq_imp_qeqT x 0 Hc))).
  rewrite E. apply lw0_q_pow_one.
Defined.

(* Core geometric decay witness: for 0 < rho < 1, C >= 0 and eps > 0 there  *)
(* is N such that C * rho^j < eps for every j >= N.  The ceiling witness of *)
(* the fixed-rate recipe is replaced by the Set-level archimedean witness   *)
(* q_arch_geom; the reciprocal comparison follows lw0_inv_le and the        *)
(* threshold multiplication follows Qmult_lt_compat_r and lw0_div_lt.       *)
Lemma leibsep_geom_pow_vanish : forall (rho C eps : Q),
  QltT 0 rho -> QltT rho 1 -> QleT' 0 C -> QltT 0 eps ->
  sigT (fun N : nat => forall j : nat, (N <= j)%nat -> QltT (C * q_pow rho j) eps).
Proof.
  intros rho C eps Hr0 Hr1 HC0 Heps.
  assert (Hr0ne : ~ (rho == 0)%Q)
    by (intro Hc; exact (match qltT_not_eq_zero rho Hr0 (qeq_imp_qeqT rho 0 Hc)
                         with end)).
  assert (Hr1le : QleT' rho 1)
    by (apply Qle_to_QleT'; apply Qlt_le_weak; apply QltT_to_Qlt; exact Hr1).
  assert (Hinvpos : Qlt 0 (Qinv rho))
    by (apply Qinv_lt_0_compat; apply QltT_to_Qlt; exact Hr0).
  assert (H01 : QltT 0 1) by (apply Qlt_to_QltT; exact leibsep_qlt_1).
  assert (Hc1 : QleT' 1 (Qinv rho)).
  { apply (qleT'_trans 1 (/ 1)%Q (Qinv rho)).
    - apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
    - exact (lw0_inv_le rho 1 Hr0 H01 Hr1le). }
  assert (Hc1lt : Qlt 1 (Qinv rho)).
  { pose proof (Qmult_lt_compat_r rho 1 (Qinv rho) Hinvpos
                  (QltT_to_Qlt _ _ Hr1)) as H.
    assert (E : rho * Qinv rho == 1%Q) by (apply Qmult_inv_r; exact Hr0ne).
    rewrite E in H. rewrite (Qmult_1_l (Qinv rho)) in H.
    exact H. }
  assert (Hcm1pos : QltT 0 (Qinv rho - 1)%Q)
    by (apply Qlt_to_QltT; exact (leibsep_qlt_minus _ _ Hc1lt)).
  assert (Hr1m : QltT 0 (1 - rho)%Q)
    by (apply Qlt_to_QltT;
        exact (leibsep_qlt_minus _ _ (QltT_to_Qlt _ _ Hr1))).
  assert (Hjnat : forall j' : nat, QltT 0 (lw0_q_of_nat (Datatypes.S j')))
    by (intros j'; apply lw0_q_of_nat_lt0T_S).
  assert (Hjq : forall j' : nat,
            QltT 0 (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q).
  { intros j'; apply qmult_ltT_0_compat; [ apply Hjnat | exact Hcm1pos ]. }
  assert (Hcpos : forall j' : nat,
            QltT 0 (q_pow (Qinv rho) (Datatypes.S j'))).
  { intros j'; apply lw0_q_pow_pos; apply Qlt_to_QltT; exact Hinvpos. }
  assert (HD0 : QltT 0 ((1 - rho) * eps)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
      [ apply QltT_to_Qlt; exact Hr1m | apply QltT_to_Qlt; exact Heps ]. }
  assert (HDne : ~ ((1 - rho) * eps == 0)%Q)
    by (intro Hc; exact (match qltT_not_eq_zero ((1 - rho) * eps) HD0
                              (qeq_imp_qeqT ((1 - rho) * eps) 0 Hc)
                         with end)).
  destruct (q_arch_geom (C * rho * Qinv ((1 - rho) * eps)%Q)) as [N0 HN0].
  exists (Datatypes.S N0)%nat. intros j Hj.
  destruct j as [| j']; [ destruct (Nat.nle_succ_0 N0 Hj) | ].
  assert (HjN : NatLe N0 j').
  { apply NatLe_lift. exact (proj2 (Nat.succ_le_mono N0 j') Hj). }
  specialize (HN0 j' HjN).
  assert (Ej : (j' + 1)%nat = Datatypes.S j') by (apply Nat.add_1_r).
  rewrite Ej in HN0.
  (* HN0 : QleT' (2 * A) (j # 1), A := C * rho / D, D := (1 - rho) * eps.    *)
  assert (HN0a : QleT' (2 * (C * rho * Qinv ((1 - rho) * eps)))%Q
                       (lw0_q_of_nat (Datatypes.S j'))).
  { apply (qleT'_trans (2 * (C * rho * Qinv ((1 - rho) * eps)))
                       (Qmult (1 + 1)%Q (C * rho * Qinv ((1 - rho) * eps)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - exact HN0. }
  assert (HD1 : QltT 0 (lw0_q_of_nat (Datatypes.S j') * (1 - rho))%Q).
  { apply qmult_ltT_0_compat; [ apply Hjnat | exact Hr1m ]. }
  assert (HeJp : QltT 0 (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))%Q).
  { apply qmult_ltT_0_compat; [ exact Heps | exact HD1 ]. }
  (* Multiplication through: 2*A*D == 2*C*rho, hence 2*C*rho <= j*D.         *)
  assert (HE1 : (2 * (C * rho * Qinv ((1 - rho) * eps))
                 * ((1 - rho) * eps))%Q == (2 * (C * rho))%Q).
  { rewrite <- (Qmult_assoc 2 (C * rho * Qinv ((1 - rho) * eps))
                             ((1 - rho) * eps)).
    rewrite <- (Qmult_assoc (C * rho) (Qinv ((1 - rho) * eps))
                         ((1 - rho) * eps)).
    rewrite (Qmult_comm (Qinv ((1 - rho) * eps)) ((1 - rho) * eps)).
    rewrite (Qmult_inv_r ((1 - rho) * eps) HDne). ring. }
  assert (HN2 : Qle (2 * (C * rho))%Q
                    (lw0_q_of_nat (Datatypes.S j') * ((1 - rho) * eps))%Q).
  { apply QleT'_to_Qle in HN0a.
    apply (Qle_trans _
            ((2 * (C * rho * Qinv ((1 - rho) * eps)) * ((1 - rho) * eps))%Q)).
    - rewrite <- HE1. apply Qle_refl.
    - apply Qmult_le_compat_r; [ exact HN0a
                               | apply Qlt_le_weak; apply QltT_to_Qlt
                               ; exact HD0 ]. }
  assert (HN3 : QleT' (2 * (C * rho))
                      (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))%Q).
  { apply (qleT'_trans (2 * (C * rho))
                       (lw0_q_of_nat (Datatypes.S j') * ((1 - rho) * eps))%Q).
    - apply Qle_to_QleT'. exact HN2.
    - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  (* Half threshold: C * rho <= (1/2) * j * D < j * D.                       *)
  assert (Hhalf : QleT' (C * rho)
                        ((1 # 2) * (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))%Q).
  { apply (qleT'_trans (C * rho)
                       ((1 # 2) * (2 * (C * rho)))
                       ((1 # 2) * (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_l (2 * (C * rho))
                           (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))
                           (1 # 2)).
      + exact HN3.
      + apply Qle_to_QleT'. exact leibsep_qle_half.
      + apply Qle_to_QleT'. apply Qmult_le_0_compat;
          [ exact leibsep_qle_half
          | apply Qmult_le_0_compat;
            [ exact (QleT'_to_Qle _ _ HC0)
            | apply QleT'_to_Qle; apply lw0_QltT_le; exact Hr0 ] ]. }
  assert (Hhalf2 : QltT ((1 # 2) * (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))
                        (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
  { assert (Hm : Qlt ((eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))) * (1 # 2))
                     (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))
      by (apply lw0_mul_lt_one;
            [ apply QltT_to_Qlt; exact HeJp | exact leibsep_qlt_half_1 ]).
    apply (lw0_leT'_ltT_trans _
            ((eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))) * (1 # 2))
            (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply Qlt_to_QltT. exact Hm. }
  assert (Hlt : QltT (C * rho)
                     (eps * (lw0_q_of_nat (Datatypes.S j') * (1 - rho))))
    by exact (lw0_leT'_ltT_trans _ _ _ Hhalf Hhalf2).
  (* Upper chain: rho^k == 1/c^k <= 1/(j*(c-1)) == rho / (j*(1-rho)), the    *)
  (* reciprocal swap between c-1 and rho.                                    *)
  assert (kA : ((Qinv rho - 1) * rho == 1 - rho)%Q).
  { change (((Qinv rho + Qopp 1) * rho) == (1 + Qopp rho))%Q.
    rewrite Qmult_plus_distr_l.
    rewrite (Qmult_comm (Qinv rho) rho).
    rewrite (Qmult_inv_r rho Hr0ne).
    ring. }
  assert (Hrecip : q_pow (Qinv rho) (Datatypes.S j') * q_pow rho (Datatypes.S j') == 1%Q).
  { pose proof (leibsep_qpow_recip_mul (Qinv rho) (Datatypes.S j')) as HR.
    assert (Hne : ~ (Qinv rho == 0)%Q)
      by (intro Hc; apply Hr0ne; rewrite <- (Qinv_involutive rho); rewrite Hc; reflexivity).
    specialize (HR (fun Hq => False_rect Empty_set
                     (Hne (qeqT_imp_qeq (Qinv rho) 0 Hq)))).
    pose proof (qeqT_imp_qeq _ _ HR) as HP0.
    rewrite (Qinv_involutive rho) in HP0. exact HP0. }
  assert (HPne : ~ (q_pow (Qinv rho) (Datatypes.S j') == 0)%Q)
    by (intro Hc; exact (match qltT_not_eq_zero _ (Hcpos j') (qeq_imp_qeqT _ _ Hc)
                         with end)).
  assert (EP : (q_pow rho (Datatypes.S j')
               == Qinv (q_pow (Qinv rho) (Datatypes.S j')))%Q).
  { apply (Qeq_trans _
            (q_pow rho (Datatypes.S j')
             * (q_pow (Qinv rho) (Datatypes.S j')
                * Qinv (q_pow (Qinv rho) (Datatypes.S j'))))).
    - rewrite (Qmult_inv_r (q_pow (Qinv rho) (Datatypes.S j')) HPne). ring.
    - rewrite Qmult_assoc.
      rewrite (Qmult_comm (q_pow rho (Datatypes.S j'))
                          (q_pow (Qinv rho) (Datatypes.S j'))).
      rewrite Hrecip. ring. }
  assert (Hlow : QleT' (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                       (q_pow (Qinv rho) (Datatypes.S j'))).
  { apply (qleT'_trans (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                       (1 + lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                       (q_pow (Qinv rho) (Datatypes.S j'))).
    - apply Qle_to_QleT'.
      apply (leibsep_qle_of_minus _
               (1 + lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q).
      assert (E : ((1 + lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
                   - lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q
                  == (1 # 1)) by ring.
      rewrite E. exact leibsep_qle_one.
    - exact (lw0_geom_lin_lb (Qinv rho) (Datatypes.S j') Hc1). }
  assert (Hinv2 : QleT' (Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                        (Qinv (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))))
    by exact (lw0_inv_le _ _ (Hjq j') (Hcpos j') Hlow).
  assert (F2 : (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))%Q
               == (lw0_q_of_nat (Datatypes.S j') * (1 - rho) * Qinv rho)%Q).
  { apply (Qeq_trans _
            ((lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1))
             * (rho * Qinv rho))%Q).
    - rewrite (Qmult_inv_r rho Hr0ne). ring.
    - rewrite <- (Qmult_assoc (lw0_q_of_nat (Datatypes.S j'))
                              (Qinv rho - 1) (rho * Qinv rho)).
      rewrite (Qmult_assoc (Qinv rho - 1) rho (Qinv rho)).
      rewrite kA. ring. }
  assert (Hup2 : QleT' (C * Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                       (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
  { apply (qleT'_trans (C * Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                       (C * Qinv (lw0_q_of_nat (Datatypes.S j') * (Qinv rho - 1)))
                       (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
    - exact (lw0_qcompat_l _ _ C Hinv2 HC0
               (Qle_to_QleT' _ _
                 (Qlt_le_weak _ _
                   (Qinv_lt_0_compat _ (QltT_to_Qlt _ _ (Hcpos j')))))).
    - apply qeq_leT'. apply qeq_imp_qeqT. rewrite F2. rewrite Qinv_mult_distr.
      rewrite (Qinv_involutive rho). ring. }
  apply (lw0_leT'_ltT_trans (C * q_pow rho (Datatypes.S j'))
                            (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))
                            eps).
  - apply (qleT'_trans (C * q_pow rho (Datatypes.S j'))
                       (C * Qinv (q_pow (Qinv rho) (Datatypes.S j')))
                       (C * rho * Qinv (lw0_q_of_nat (Datatypes.S j') * (1 - rho)))).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite <- EP. reflexivity.
    + exact Hup2.
  - exact (lw0_div_lt (C * rho) eps
            (lw0_q_of_nat (Datatypes.S j') * (1 - rho)) HD1 Hlt).
Defined.

(* Piece 1: k-step integration-by-parts slack recursion, the explicit       *)
(* Q-level form W(j+k) <= W(j) * rho^k of the one-step rate bound.          *)
Lemma leibsep_Wb_ibp_pow_slack : forall (b q d : Q) (n j k : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n (j + k))
        (lw0_Wb b q n j
         * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) k)%Q.
Proof.
  intros b q d n j k Hb0 Hq Hband Hn.
  induction k as [| k IH].
  - assert (Ek : (j + 0)%nat = j) by (apply Nat.add_0_r). rewrite Ek.
    apply qeq_leT'. apply qeq_imp_qeqT. cbn [q_pow]. ring.
  - assert (Esk : (j + Datatypes.S k)%nat = Datatypes.S (j + k))
      by (apply Nat.add_succ_r).
    rewrite Esk.
    apply (qleT'_trans
            (lw0_Wb b q n (Datatypes.S (j + k)))
            (lw0_Wb b q n (j + k)
             * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
            (lw0_Wb b q n j
             * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                     (Datatypes.S k))).
    + exact (leibsep_Wb_ratio_bound_slack b q d n (j + k) Hb0 Hq Hband Hn).
    + apply (qleT'_trans
              (lw0_Wb b q n (j + k)
               * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
              (lw0_Wb b q n j
               * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) k
               * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
              (lw0_Wb b q n j
               * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                       (Datatypes.S k))).
      * apply (lw0_qcompat_r _ _ _ IH).
        apply (leibsep_rho_nonneg d).
      * apply qeq_leT'. apply qeq_imp_qeqT.
        change (q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                     (Datatypes.S k))
          with ((((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
                * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) k).
        ring.
Defined.

(* Piece 2: geometric decay witness for the slack W family with             *)
(* 0 < rho(d) < 1; it fills the vanishing slot of the                       *)
(* alternating partial-sum Cauchy witness with an explicit slack form.      *)
Lemma leibsep_Wb_vanish_slack : forall (b q d : Q) (n : nat) (eps : Q),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT 0 eps ->
  sigT (fun N : nat => forall j : nat, (N <= j)%nat -> QltT (lw0_Wb b q n j) eps).
Proof.
  intros b q d n eps Hb0 Hq Hband Hn Hrho1 Heps.
  assert (Hq0 : QltT 0 (10 / 3 + d)%Q)
    by exact (lw0_ltT_leT_trans 0%Q q (10 / 3 + d)%Q Hq Hband).
  assert (Hr0 : QltT 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
    by exact (leibsep_rho_pos d Hq0).
  assert (HW0 : QleT' 0 (lw0_Wb b q n 0))
    by (apply lw0_Wb_nonneg; [ exact Hb0 | apply lw0_QltT_le; exact Hq ]).
  destruct (leibsep_geom_pow_vanish
              (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
              (lw0_Wb b q n 0) eps Hr0 Hrho1 HW0 Heps) as [N HN].
  exists N. intros j Hj.
  apply (lw0_leT'_ltT_trans (lw0_Wb b q n j)
            (lw0_Wb b q n 0
             * q_pow (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) j)
            eps).
  - pose proof (leibsep_Wb_ibp_pow_slack b q d n 0 j Hb0 Hq Hband Hn) as HP.
    assert (Ej : (0 + j)%nat = j) by (apply Nat.add_0_l).
    rewrite Ej in HP. exact HP.
  - exact (HN j Hj).
Defined.

(* Piece 3: Cauchy witness for the alternating partial sums of the slack    *)
(* W family; all three slots (nonnegativity, strict decay, vanishing) are   *)
(* discharged.                                                              *)
Lemma leibsep_Wb_altseq_cauchy_slack : forall (b q d : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  cauchy (fun m : nat => altsum (lw0_Wb b q n) m).
Proof.
  intros b q d n Hb0 Hq Hband Hn Hrho1.
  apply (lw0_altseq_cauchy (lw0_Wb b q n)).
  - intros k. exact (lw0_Wb_seq_nonneg b q n k (lw0_QltT_le b Hb0) Hq).
  - intros k. apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
    exact (leibsep_Wb_seq_dec_strict_slack b q d n k Hb0 Hq Hband Hn Hrho1).
  - exact (fun eps Heps => leibsep_Wb_vanish_slack b q d n eps
                               (lw0_QltT_le b Hb0) Hq Hband
                               Hn Hrho1 Heps).
Defined.

(* Piece 4: telescoping closure over finite Q-level sums; two-sided window  *)
(* for the alternating remainder of the Wb family, combining the generic    *)
(* alternating remainder bound with the slack decay and the sum split       *)
(* along lw0_altsum_add.                                                    *)
Lemma leibsep_telescope_pair_window : forall (b q d : Q) (n m r : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QleT' (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m))
        (lw0_Wb b q n m).
Proof.
  intros b q d n m r Hb0 Hq Hband Hn Hrho1.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Eadd : altsum (lw0_Wb b q n) (m + r) ==
                 altsum (lw0_Wb b q n) m
                 + altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r)
    by (apply lw0_altsum_add).
  assert (Ed : (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m)%Q ==
               altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r)
    by (rewrite Eadd; ring).
  apply (qleT'_trans
          (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m))
          (Qabs (altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r))
          (lw0_Wb b q n m)).
  - apply (qeq_leT' _ _ (qeq_imp_qeqT _ _ (Qabs_wd _ _ Ed))).
  - exact (lw0_altseq_rem_le (lw0_Wb b q n)
             (fun k => lw0_Wb_seq_nonneg b q n k (lw0_QltT_le b Hb0) Hq)
             (fun k => Qle_to_QleT' _ _ (Qlt_le_weak _ _
               (QltT_to_Qlt _ _
                 (leibsep_Wb_seq_dec_strict_slack b q d n k Hb0 Hq Hband Hn Hrho1))))
             m r).
Defined.

(* Corollary: beyond N the width of every finite sum segment is below eps.  *)
Lemma leibsep_telescope_vanish_window : forall (b q d : Q) (n : nat) (eps : Q),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT 0 eps ->
  sigT (fun N : nat => forall m r : nat, (N <= m)%nat ->
    QltT (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m)) eps).
Proof.
  intros b q d n eps Hb0 Hq Hband Hn Hrho1 Heps.
  destruct (leibsep_Wb_vanish_slack b q d n eps (lw0_QltT_le b Hb0) Hq Hband
              Hn Hrho1 Heps) as [N HN].
  exists N. intros m r Hm.
  apply (lw0_leT'_ltT_trans
          (Qabs (altsum (lw0_Wb b q n) (m + r) - altsum (lw0_Wb b q n) m))
          (lw0_Wb b q n m) eps).
  - exact (leibsep_telescope_pair_window b q d n m r Hb0 Hq Hband Hn Hrho1).
  - exact (HN m Hm).
Defined.

(* Piece 5: the endpoint-corrected three-point bound, requirement-free:     *)
(* |pair(f, sigma_m)(q) - K|                                                *)
(*   <= |F(q)| * |sigma'_m(q) + 1| + |F'(q)| * |sigma_m(q)| + |tail|,       *)
(* from the telescope identity and the Qabs three-term triangle.            *)
Lemma leibsep_pair_slack_bound : forall (q : Q) (n m : nat),
  QleT' (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                           (lw0_sin_qp m) q
                - lw0_K (Qnum q) (Zpos (Qden q)) n))
        (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
         * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
         + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
           * Qabs (qpoly_eval (lw0_sin_qp m) q)
         + Qabs (lw0_pitB_pair_rtail q n m))%Q.
Proof.
  intros q n m.
  pose proof (lw0_pitB_pair_telescope q n m) as HT.
  assert (HE : (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                            (lw0_sin_qp m) q
                - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q
               == ((-1)%Q
                    * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                    * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                   + qpoly_eval (qpoly_deriv
                          (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                     * qpoly_eval (lw0_sin_qp m) q
                   + lw0_pitB_pair_rtail q n m)%Q)
    by (rewrite HT; ring).
  apply (qleT'_trans
          (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs ((-1)%Q
                  * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                  * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                 + qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                   * qpoly_eval (lw0_sin_qp m) q
                 + lw0_pitB_pair_rtail q n m))).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. exact HE.
  - apply (qleT'_trans
            (Qabs ((-1)%Q
                    * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                    * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                   + qpoly_eval (qpoly_deriv
                          (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                     * qpoly_eval (lw0_sin_qp m) q
                   + lw0_pitB_pair_rtail q n m))
            (Qabs ((-1)%Q
                    * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                    * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                     * qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * Qabs (qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))).
    + exact (leibsep_abs3_split _ _ _).
    + apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (Qabs_Qmult
                ((-1)%Q * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
                (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)).
      rewrite (Qabs_Qmult (-1)%Q
                (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)).
      rewrite (Qabs_Qmult
                (qpoly_eval (qpoly_deriv
                       (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
                (qpoly_eval (lw0_sin_qp m) q)).
      assert (E1 : Qabs (-1)%Q == 1%Q) by reflexivity.
      rewrite E1. ring.
Defined.

(* Main piece: the slack form of the former second slot.  The equality      *)
(* version needs sin q = 0 or cos q = -1, a pi condition; the slack         *)
(* version carries the endpoint room through explicit bounds s              *)
(* and t: for every eps > 0 there is M such that for all m >= M,            *)
(* |pair(f, sigma_m)(q) - K| <= |F(q)| * t + |F'(q)| * s + eps.  The tail   *)
(* vanishing witness needs no pi condition; the bounds s and t are          *)
(* supplied at each instantiation, keeping the statement axiom-free.        *)
Lemma leibsep_G4c_pair_slack_window : forall (q : Q) (n : nat) (s t : Q),
  (forall m : nat,
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat,
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QleT' (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)%Q).
Proof.
  intros q n s t Hs Ht eps Heps.
  destruct (lw0_pitB_pair_rtail_vanish q n eps Heps) as [Mt HMt].
  exists Mt. intros m Hm.
  pose proof (leibsep_pair_slack_bound q n m) as HB.
  apply (qleT'_trans
          (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * Qabs (qpoly_eval (lw0_sin_qp m) q)
           + Qabs (lw0_pitB_pair_rtail q n m))
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
           * t
           + Qabs (qpoly_eval (qpoly_deriv
                      (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
             * s
           + eps)).
  - exact HB.
  - apply (qleT'_trans
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * Qabs (qpoly_eval (lw0_sin_qp m) q)
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + Qabs (lw0_pitB_pair_rtail q n m))
            (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)
             * t
             + Qabs (qpoly_eval (qpoly_deriv
                        (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)
               * s
             + eps)).
    + apply qleT'_plus_compat.
      * apply qleT'_plus_compat.
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q
                           + (1 # 1)%Q))
                    t
                    (Qabs (qpoly_eval
                             (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)
                             q))
                    (Ht m)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
        -- exact (lw0_qcompat_l
                    (Qabs (qpoly_eval (lw0_sin_qp m) q))
                    s
                    (Qabs (qpoly_eval
                             (qpoly_deriv
                                (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n))
                             q))
                    (Hs m)
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))
                    (Qle_to_QleT' _ _ (Qabs_nonneg _))).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply qleT'_refl.
      * apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
        exact (HMt m Hm).
Defined.

(* Export census: nine main pieces plus three utility lemmas.               *)
Check leibsep_abs3_split.
Check leibsep_rho_nonneg.
Check leibsep_rho_pos.
Check leibsep_qpow_recip_mul.
Check leibsep_geom_pow_vanish.
Check leibsep_Wb_ibp_pow_slack.
Check leibsep_Wb_vanish_slack.
Check leibsep_Wb_altseq_cauchy_slack.
Check leibsep_telescope_pair_window.
Check leibsep_telescope_vanish_window.
Check leibsep_pair_slack_bound.
Check leibsep_G4c_pair_slack_window.

(* Per-theorem Print Assumptions: each must report Closed under the global  *)
(* context.                                                                 *)
Print Assumptions leibsep_abs3_split.
Print Assumptions leibsep_rho_nonneg.
Print Assumptions leibsep_rho_pos.
Print Assumptions leibsep_qpow_recip_mul.
Print Assumptions leibsep_geom_pow_vanish.
Print Assumptions leibsep_Wb_ibp_pow_slack.
Print Assumptions leibsep_Wb_vanish_slack.
Print Assumptions leibsep_Wb_altseq_cauchy_slack.
Print Assumptions leibsep_telescope_pair_window.
Print Assumptions leibsep_telescope_vanish_window.
Print Assumptions leibsep_pair_slack_bound.
Print Assumptions leibsep_G4c_pair_slack_window.
