(* ========================================================================= *)
(* Module   : lw0leaf_lw14                                                   *)
(* Mission. Tail-slot and cap estimates for the sine partial sum             *)
(*   polynomial lw0_sin_qp and its derivative at a rational q.  If the       *)
(*   geometric pi approximations stay within eps0 of q from index N2 on,     *)
(*   the band Qabs q + eps0 is at most 11/3, and the tail slots tsl m and    *)
(*   tcl m fall below dtail, then some explicit M2 makes all later           *)
(*   partial sums obey |lw0_sin_qp m (q)| <= eps0 * S973 + 2 * dtail and     *)
(*   |(lw0_sin_qp m)' (q) + 1| <= eps0 * ((11/3) * S973) + 2 * dtail.        *)
(*   When leibsep_gate_open q (Nat.max Nv 1) (eps0/8) is false, the          *)
(*   closed band yields uniform caps s, t, M0 with 0 <= s <= eps0            *)
(*   * (S973 + 1/4) and 0 <= t <= eps0 * ((11/3) * S973 + 1/4),              *)
(*   plus the composite bound |F(q)| * t + |F'(q)| * s + eps0/8 <=           *)
(*   eps0 * (BF * ((11/3) * S973 + 1/4) + BFd * (S973 + 1/4) + 1/8)          *)
(*   whenever BF and BFd bound |F(q)| and |F'(q)|.                           *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qabs, QArith.Qminmax, Lia,     *)
(*   ZArith, Lqa; S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   S10_KVQuantTrig, PiEnvelope, UpReqIrrationalCriterion,                  *)
(*   UpReqAltSumPos, LW2TrigBridge, LW0MLicBridge, LW0PiIrrational;          *)
(*   leaves lw01, lw04, lw06, lw10, lw11, lw12, lw13 (prefix lw0leaf_).      *)
(* References. ConstructiveWorld_Live/Local/LW0LeibSeparation.v, source      *)
(*   lines 4114-4121 and 4774-5431; S973 frozen in lw0leaf_lw12.             *)
(* Constructivity. All conclusions live in Set (sigT, And, QleT', QltT);     *)
(*   proofs are constructive, ending Defined; zero axioms, zero admits, no   *)
(*   classical extensions.                                                   *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> ""       *)
(*   lw0leaf_lw14.v                                                          *)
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
From Stdlib Require Import Lqa.
Require Export lw0leaf_lw01.
Require Export lw0leaf_lw04.
Require Export lw0leaf_lw06.
Require Export lw0leaf_lw10.
Require Export lw0leaf_lw11.
Require Export lw0leaf_lw12.
Require Export lw0leaf_lw13.
Section TailScale.
Variable q : Q.

Let tq : Q := Qabs q.
Definition tsl (m : nat) : Q :=
  (2 * (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q)%Q.
Definition tcl (m : nat) : Q :=
  (2 * (q_pow tq (2 * m) / q_fact (2 * m))%Q)%Q.

(* Section 1. Sine slot: partial sums bounded by eps0 * S973 + 2 * dtail.    *)
Lemma sin_slot_eps0 : forall (eps0 : Q) (N2 Nt : nat) (dtail : Q),
  QltT 0 eps0 -> QltT 0 dtail ->
  (forall m : nat, (N2 <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) eps0) ->
  QleT' (Qabs q + eps0) ((11 # 3)%Q) ->
  (forall j : nat, (Nat.max N2 (Nat.max Nt 4) <= j)%nat ->
     QleT' (2 * q_pow tq 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q) ->
  (forall m : nat, (Nt <= m)%nat -> QleT' (tsl m) dtail) ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q))
          ((eps0 * S973 + dtail + dtail)%Q)).
Proof.
  intros eps0 N2 Nt dtail Heps0 Hdt Hband HB113 HR Htail.
  destruct (pi_geom_sin_pi_zero dtail Hdt) as [N1 HN1].
  exists (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1).
  assert (HmM : (Nat.max N2 (Nat.max Nt 4)
                 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_r.
  assert (HmN2 : (N2 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans N2 (Nat.max N2 (Nat.max Nt 4))
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1));
      [apply Nat.le_max_l | exact HmM]. }
  assert (HmNt : (Nt <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans Nt (Nat.max Nt 4)
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
    - apply Nat.le_max_l.
    - apply (Nat.le_trans (Nat.max Nt 4)
              (Nat.max N2 (Nat.max Nt 4))
              (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
      + apply Nat.le_max_r.
      + exact HmM. }
  pose proof (Hband (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmN2) as Hbx2.
  intros m Hm.
  assert (HB0 : QleT' 0 (Qabs q + eps0)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Heps0. }
  assert (Hpos2 : Qlt 0 (Qabs q + eps0)%Q).
  { apply (Qlt_le_trans 0 eps0 (Qabs q + eps0)%Q).
    - exact (QltT_to_Qlt 0 eps0 Heps0).
    - apply (Qle_trans eps0 ((0 + eps0)%Q) (Qabs q + eps0)%Q).
      + rewrite Qplus_0_l. apply Qle_refl.
      + apply Qplus_le_compat; [apply Qabs_nonneg | apply Qle_refl]. }
  assert (Habsabs : Qabs (Qabs q + eps0) == (Qabs q + eps0)%Q)
    by (apply Qabs_pos; apply Qlt_le_weak; exact Hpos2).
  assert (HBq : QleT' (Qabs q) (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Heps0. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                      (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
                       ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + eps0)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                  + Qabs q)%Q)
                ((eps0 + Qabs q)%Q)
                ((Qabs q + eps0)%Q)).
        * apply qleT'_plus_compat; [exact Hbx2 | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat,
            (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 <= j)%nat ->
            QleT' (2 * q_pow tq 2)
                  (lw0_q_of_nat (Datatypes.S (2 * j))
                   * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q).
  { intros j Hj. apply HR. exact (Nat.le_trans _ _ _ HmM Hj). }
  assert (Hex : sigT (fun D : nat =>
              m = (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D)%nat)).
  { exists (m - Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat.
    rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D)) q))
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q)
           + 2 * (q_pow tq (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                  / q_fact (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
          ((eps0 * S973 + dtail + dtail)%Q)).
  - exact (leibsep_sin_qp_tail_stable q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) D Hr2).
  - apply (qleT'_trans
            (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q)
             + 2 * (q_pow tq (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                    / q_fact (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
            (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
             * leibsep_abssum (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
             + dtail
             + 2 * (q_pow tq (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                    / q_fact (Datatypes.S (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
            ((eps0 * S973 + dtail + dtail)%Q)).
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q))
                (Qabs ((sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                        - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                          (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                 + Qabs (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                           (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))))
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                 * leibsep_abssum (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                 + dtail)%Q)).
             ** apply (qleT'_trans
                       (Qabs (qpoly_eval (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)) q))
                       (Qabs ((sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                              + sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                       ((Qabs ((sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                         + Qabs (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                   (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))))%Q)).
                -- apply qeq_leT'. apply qeq_imp_qeqT.
                   apply Qabs_wd.
                   rewrite (lw0_sin_qp_eval (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q). ring.
                -- apply Qle_to_QleT'.
                   exact (Qabs_triangle
                           (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                            - sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))).
             ** apply Qle_to_QleT'.
                apply Qplus_le_compat.
                -- exact (QleT'_to_Qle _ _
                            (leibsep_sin_partial_lipschitz q
                               (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                               (Qabs q + eps0)%Q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                               HB0 HBq HBx)).
                -- apply Qlt_le_weak.
                   apply (leibsep_qlt_wd2
                           (Qabs (projT1 (cauchy_real_sin real_pi_geom)
                                    (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                  - projT1 real_zero (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           dtail
                           (Qabs (sin_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                    (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))))
                           dtail).
                   ++ apply Qabs_wd. rewrite (qeqT_imp_qeq _ _ (real_sin_proj _ _)).
                      cbn [projT1 real_zero]. ring.
                   ++ apply Qeq_refl.
                   ++ apply QltT_to_Qlt.
                      exact (HN1 (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (NatLe_lift _ _ HmN1)).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                  * leibsep_abssum (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                  + dtail)%Q)
                (eps0 * S973 + dtail)%Q).
        -- apply qleT'_plus_compat.
           ++ apply Qle_to_QleT'.
              apply (lw95_mul_le_compat
                       (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                       eps0
                       (leibsep_abssum (Qabs q + eps0)
                          (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                       S973).
              ** apply Qabs_nonneg.
              ** apply QleT'_to_Qle.
                 apply (qleT'_trans
                         (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                         (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q))
                         eps0).
                 *** apply qeq_leT'. apply qeq_imp_qeqT.
                     rewrite <- (Qabs_opp (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q).
                     apply Qabs_wd. ring.
                 *** exact Hbx2.
              ** apply lw62_abssum_nonneg.
              ** apply QleT'_to_Qle. apply lw62_abssum_env.
                 apply (qleT'_trans (Qabs (Qabs q + eps0)) (Qabs q + eps0) ((11 # 3)%Q)).
                 *** apply qeq_leT'. apply qeq_imp_qeqT. exact Habsabs.
                 *** exact HB113.
           ++ apply qleT'_refl.
        -- apply qleT'_refl.
      * apply (Htail (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmNt).
Defined.

(* Section 2. Cosine slot for the derivative polynomial.                     *)
Lemma cos_slot_eps0 : forall (eps0 : Q) (N2 Nt : nat) (dtail : Q),
  QltT 0 eps0 -> QltT 0 dtail ->
  (forall m : nat, (N2 <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) eps0) ->
  QleT' (Qabs q + eps0) ((11 # 3)%Q) ->
  (forall j : nat, (Nat.max N2 (Nat.max Nt 4) <= j)%nat ->
     QleT' (2 * q_pow tq 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q) ->
  (forall m : nat, (Nt <= m)%nat -> QleT' (tcl m) dtail) ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
          ((eps0 * ((11 # 3)%Q * S973) + dtail + dtail)%Q)).
Proof.
  intros eps0 N2 Nt dtail Heps0 Hdt Hband HB113 HR Htail.
  destruct (pi_geom_cos_pi_neg_one dtail Hdt) as [N1 HN1].
  exists (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1).
  assert (HmM : (Nat.max N2 (Nat.max Nt 4)
                 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat) by apply Nat.le_max_r.
  assert (HmN2 : (N2 <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans N2 (Nat.max N2 (Nat.max Nt 4))
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1));
      [apply Nat.le_max_l | exact HmM]. }
  assert (HmNt : (Nt <= Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat).
  { apply (Nat.le_trans Nt (Nat.max Nt 4)
             (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
    - apply Nat.le_max_l.
    - apply (Nat.le_trans (Nat.max Nt 4)
              (Nat.max N2 (Nat.max Nt 4))
              (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)).
      + apply Nat.le_max_r.
      + exact HmM. }
  pose proof (Hband (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmN2) as Hbx2.
  intros m Hm.
  assert (HB0 : QleT' 0 (Qabs q + eps0)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Heps0. }
  assert (Hpos2 : Qlt 0 (Qabs q + eps0)%Q).
  { apply (Qlt_le_trans 0 eps0 (Qabs q + eps0)%Q).
    - exact (QltT_to_Qlt 0 eps0 Heps0).
    - apply (Qle_trans eps0 ((0 + eps0)%Q) (Qabs q + eps0)%Q).
      + rewrite Qplus_0_l. apply Qle_refl.
      + apply Qplus_le_compat; [apply Qabs_nonneg | apply Qle_refl]. }
  assert (Habsabs : Qabs (Qabs q + eps0) == (Qabs q + eps0)%Q)
    by (apply Qabs_pos; apply Qlt_le_weak; exact Hpos2).
  assert (HBq : QleT' (Qabs q) (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Heps0. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                      (Qabs q + eps0)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
                       ((Qabs q + eps0)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + eps0)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q)
                  + Qabs q)%Q)
                ((eps0 + Qabs q)%Q)
                ((Qabs q + eps0)%Q)).
        * apply qleT'_plus_compat; [exact Hbx2 | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat,
            (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 <= j)%nat ->
            QleT' (2 * q_pow tq 2)
                  (lw0_q_of_nat (Datatypes.S (2 * j))
                   * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q).
  { intros j Hj. apply HR. exact (Nat.le_trans _ _ _ HmM Hj). }
  assert (Hex : sigT (fun D : nat =>
              m = (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D)%nat)).
  { exists (m - Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)%nat.
    rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1 + D))) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q)
           + 2 * (q_pow tq (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                  / q_fact (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
          ((eps0 * ((11 # 3)%Q * S973) + dtail + dtail)%Q)).
  - exact (leibsep_cos_qp_deriv_tail_stable q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) D Hr2).
  - apply (qleT'_trans
            (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q)
             + 2 * (q_pow tq (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                    / q_fact (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
            (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
             * leibsep_abssum_cos (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
             + dtail
             + 2 * (q_pow tq (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                    / q_fact (2 * Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
            ((eps0 * ((11 # 3)%Q * S973) + dtail + dtail)%Q)).
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q))
                (Qabs ((cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                        - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                          (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                 + Qabs (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                           (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                         + (1 # 1)%Q))
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                 * leibsep_abssum_cos (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                 + dtail)%Q)).
             ** apply (qleT'_trans
                       (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))) q + (1 # 1)%Q))
                       (Qabs ((cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                              + (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                   (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                                 + (1 # 1)%Q))%Q)
                       ((Qabs ((cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                               - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))%Q)
                         + Qabs (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                   (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                                 + (1 # 1)%Q))%Q)).
                -- apply qeq_leT'. apply qeq_imp_qeqT.
                   apply Qabs_wd.
                   rewrite (lw0_sin_qp_deriv_eval (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q). ring.
                -- apply Qle_to_QleT'.
                   exact (Qabs_triangle
                           (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) q
                            - cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                              (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                            + (1 # 1)%Q)).
             ** apply Qle_to_QleT'.
                apply Qplus_le_compat.
                -- exact (QleT'_to_Qle _ _
                            (leibsep_cos_partial_lipschitz q
                               (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                               (Qabs q + eps0)%Q (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                               HB0 HBq HBx)).
                -- apply Qlt_le_weak.
                   apply (leibsep_qlt_wd2
                           (Qabs (projT1 (cauchy_real_cos real_pi_geom)
                                    (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                  - projT1 (real_const (-1)%Q) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)))
                           dtail
                           (Qabs (cos_partial (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                    (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                                  + (1 # 1)%Q))
                           dtail).
                   ++ apply Qabs_wd. rewrite (qeqT_imp_qeq _ _ (real_cos_proj _ _)). rewrite (qeqT_imp_qeq _ _ (real_const_proj _ _)). ring.
                   ++ apply Qeq_refl.
                   ++ apply QltT_to_Qlt.
                      exact (HN1 (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                                 (NatLe_lift _ _ HmN1)).
      * apply qleT'_refl.
    + apply qleT'_plus_compat.
      * apply (qleT'_trans
                ((Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q)
                  * leibsep_abssum_cos (Qabs q + eps0) (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1)
                  + dtail)%Q)
                (eps0 * ((11 # 3)%Q * S973) + dtail)%Q).
        -- apply qleT'_plus_compat.
           ++ apply Qle_to_QleT'.
              apply (lw95_mul_le_compat
                       (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                       eps0
                       (leibsep_abssum_cos (Qabs q + eps0)
                          (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))
                       ((11 # 3)%Q * S973)).
              ** apply Qabs_nonneg.
              ** apply QleT'_to_Qle.
                 apply (qleT'_trans
                         (Qabs ((q - projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1))%Q))
                         (Qabs ((projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q))
                         eps0).
                 *** apply qeq_leT'. apply qeq_imp_qeqT.
                     rewrite <- (Qabs_opp (projT1 real_pi_geom (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) - q)%Q).
                     apply Qabs_wd. ring.
                 *** exact Hbx2.
              ** apply lw1131_abssum_cos_nonneg.
                 exact (QleT'_to_Qle _ _ HB0).
              ** apply QleT'_to_Qle. apply lw62_abssum_cos_env.
                 apply (qleT'_trans (Qabs (Qabs q + eps0)) (Qabs q + eps0) ((11 # 3)%Q)).
                 *** apply qeq_leT'. apply qeq_imp_qeqT. exact Habsabs.
                 *** exact HB113.
           ++ apply qleT'_refl.
        -- apply qleT'_refl.
      * apply (Htail (Nat.max (Nat.max N2 (Nat.max Nt 4)) N1) HmNt).
Defined.


(* Section 3. Uniform caps from the closed band.                             *)
Lemma caps_scaled : forall (eps0 : Q) (N0 Nv : nat),
  QltT 0 eps0 ->
  QleT' eps0 ((1 # 3)%Q) ->
  (forall n : nat, NatLe N0 n ->
     QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
  (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
  leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q = false ->
  sigT (fun s : Q => sigT (fun t : Q => sigT (fun M0 : nat =>
    And (forall m : nat, (M0 <= m)%nat ->
           QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s)
        (And (forall m : nat, (M0 <= m)%nat ->
               QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t)
        (And (QleT' 0 s)
             (And (QleT' 0 t)
                  (And (QleT' s (eps0 * (S973 + (1 # 4))%Q)%Q)
                       (QleT' t (eps0 * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q)))))))).
Proof.
  intros eps0 N0 Nv Heps0 HE13 HN0 HNv Hgate.
  assert (HNw1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hc8ltT : QltT 0 (eps0 * (1 # 8))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 8)%Q).
    - apply QltT_to_Qlt. exact Heps0.
    - compute. reflexivity. }
  assert (Htq0 : QleT' 0 tq).
  { apply Qle_to_QleT'. apply Qabs_nonneg. }
  assert (Hc113 : QleT' (Qabs q) ((11 # 3)%Q)).
  { apply (qleT'_trans (Qabs q) (Qabs q + eps0) ((11 # 3)%Q)).
    - apply (qleT'_trans (Qabs q) (Qabs q + 0)%Q (Qabs q + eps0)%Q).
      + apply (qeq_leT' (Qabs q) (Qabs q + 0)%Q). apply qeq_imp_qeqT. ring.
      + apply qleT'_plus_compat; [apply qleT'_refl | apply lw0_QltT_le; exact Heps0].
    - pose proof (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq103.
      pose proof (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq.
      assert (Hqa : (Qabs q)%Q == q).
      { apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hq. }
      assert (HB113 : QleT' (Qabs q + eps0) ((11 # 3)%Q)).
      { apply (qleT'_trans (Qabs q + eps0) (q + eps0) ((11 # 3)%Q)).
        - apply (qleT'_plus_compat (Qabs q) q eps0 eps0).
          + apply (qeq_leT' (Qabs q) q). apply qeq_imp_qeqT. exact Hqa.
          + apply qleT'_refl.
        - apply (qleT'_trans (q + eps0) ((10 # 3)%Q + (1 # 3)%Q) ((11 # 3)%Q)).
          + apply qleT'_plus_compat; [exact Hq103 | exact HE13].
          + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
      exact HB113. }
  destruct (leibsep_closedband_of_gate_false q (Nat.max Nv 1)
             (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q
             HNw1 Hgate Hc8ltT Hc8ltT) as [N2 HN2].
  pose proof (leibsep_shore_W_le (lw0m_e (Nat.max Nv 1)) eps0
              (HNv (Nat.max Nv 1) (Nat.le_max_l Nv 1))) as HWle.
  assert (HbandE : forall m : nat, (N2 <= m)%nat ->
            QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) eps0).
  { intros m Hm.
    exact (qleT'_trans _ _ _ (HN2 m (NatLe_lift N2 m Hm)) HWle). }
  pose proof (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq103.
  pose proof (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0 HNv Hgate) as Hq.
  assert (HB113 : QleT' (Qabs q + eps0) ((11 # 3)%Q)).
  { assert (Hqa : (Qabs q)%Q == q).
    { apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hq. }
    apply (qleT'_trans (Qabs q + eps0) (q + eps0) ((11 # 3)%Q)).
    - apply (qleT'_plus_compat (Qabs q) q eps0 eps0).
      + apply (qeq_leT' (Qabs q) q). apply qeq_imp_qeqT. exact Hqa.
      + apply qleT'_refl.
    - apply (qleT'_trans (q + eps0) ((10 # 3)%Q + (1 # 3)%Q) ((11 # 3)%Q)).
      + apply qleT'_plus_compat; [exact Hq103 | exact HE13].
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hab4 : QleT' (Qabs q) (lw0_q_of_nat 4)).
  { assert (Habsq : Qabs q == q).
    { apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hq. }
    apply (qleT'_trans (Qabs q) q (lw0_q_of_nat 4)).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Habsq.
    - apply (qleT'_trans q (10 / 3)%Q (lw0_q_of_nat 4)).
      + exact Hq103.
      + change (lw0_q_of_nat 4) with (4 # 1)%Q.
        apply Qle_to_QleT'. compute. discriminate. }
  assert (Heps16 : QltT 0 (eps0 * (1 # 16))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 16)%Q).
    - apply QltT_to_Qlt. exact Heps0.
    - compute. reflexivity. }
  destruct (lw0_pitB_conv_t_vanish tq (eps0 * (1 # 16))%Q Htq0 Heps16) as [Msin [Hbnd Hvan]].
  assert (HtaillS : forall m : nat, (Msin <= m)%nat -> QleT' (tsl m) (eps0 * (1 # 8))%Q).
  { intros m Hm. specialize (Hvan m Hm). unfold tsl.
    apply Qle_to_QleT'.
    apply (leibsep_qle_wd2 (2 * (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q)
                           (2 * (eps0 * (1 # 16))%Q)%Q
                           (2 * (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q)
                           (eps0 * (1 # 8))%Q).
    - apply Qeq_refl.
    - ring.
    - rewrite (Qmult_comm 2 (q_pow tq (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m)))%Q).
      rewrite (Qmult_comm 2 (eps0 * (1 # 16))%Q).
      apply Qmult_le_compat_r.
      + apply Qlt_le_weak. apply QltT_to_Qlt. exact Hvan.
      + unfold Qle. cbn [Qnum Qden]. lia. }
  assert (HtaillC : forall m : nat, (Datatypes.S Msin <= m)%nat ->
            QleT' (tcl m) (eps0 * (1 # 8))%Q).
  { intros m Hm. destruct m as [| j]. { exfalso. lia. }
    assert (Hj : (Msin <= j)%nat) by lia.
    specialize (Hvan j Hj).
    unfold tcl.
    replace (2 * Datatypes.S j)%nat
      with (Datatypes.S (Datatypes.S (2 * j)))%nat by lia.
    assert (E1 : (q_pow tq (Datatypes.S (Datatypes.S (2 * j)))
                  / q_fact (Datatypes.S (Datatypes.S (2 * j))))%Q
                 == ((q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))
                     * (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)))%Q).
    { rewrite (qeqT_imp_qeq _ _ (q_pow_succ tq (Datatypes.S (2 * j)))).
      rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (2 * j)))).
      unfold Qdiv.
      rewrite Qinv_mult_distr.
      ring.
      all: try (apply Qlt_not_eq; apply q_fact_pos). }
    assert (HpowN : forall n : nat, Qle 0 (q_pow tq n)).
    { intro n. induction n as [| n IHn].
      - cbn [q_pow]. unfold Qle. cbn [Qnum Qden]. lia.
      - rewrite (qeqT_imp_qeq _ _ (q_pow_succ tq n)). apply Qmult_le_0_compat.
        + exact (QleT'_to_Qle _ _ Htq0).
        + exact IHn. }
    assert (Hd1 : Qle (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)) (1 # 1)%Q).
    { apply (lw62_qdiv_le tq (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1) (1 # 1) (1 # 1)).
      - unfold Qlt. cbn [Qnum Qden]. lia.
      - unfold Qlt. cbn [Qnum Qden]. lia.
      - rewrite Qmult_1_r, Qmult_1_l.
        apply (Qle_trans _ (lw0_q_of_nat (Datatypes.S Msin))).
        + exact (QleT'_to_Qle _ _ Hbnd).
        + unfold lw0_q_of_nat, Qle. cbn [Qnum Qden]. lia. }
    assert (HXd : Qle 0 (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))).
    { apply QleT'_to_Qle.
      apply (lw62_qdiv_nonneg (q_pow tq (Datatypes.S (2 * j))) (q_fact (Datatypes.S (2 * j)))).
      - apply Qle_to_QleT'. apply HpowN.
      - apply QltT_to_Qlt. apply q_fact_pos. }
    assert (HX1 : Qle ((tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1))
                       * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))))%Q
                      (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))%Q).
    { apply (Qle_trans _ ((1 # 1)%Q
                           * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))%Q)%Q).
      - apply Qmult_le_compat_r.
        + exact Hd1.
        + exact HXd.
      - rewrite Qmult_1_l. apply Qle_refl. }
    apply Qle_to_QleT'.
    rewrite E1.
    apply Qlt_le_weak.
    assert (Heq8 : (eps0 * (1 # 8))%Q == (eps0 * (1 # 16))%Q * (2 # 1)) by ring.
    rewrite Heq8.
    rewrite (Qmult_comm (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))
                        (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1))).
    rewrite (Qmult_comm 2 (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)
                           * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))))%Q).
    apply (Qmult_lt_compat_r (tq / (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)
                              * (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))))%Q
                             (eps0 * (1 # 16))%Q (2 # 1)).
    - vm_compute. reflexivity.
    - apply (Qle_lt_trans _ (q_pow tq (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))%Q).
      + exact HX1.
      + exact (QltT_to_Qlt _ _ Hvan). }
  assert (HRr : forall j : nat, (Nat.max N2 (Nat.max (Datatypes.S Msin) 4) <= j)%nat ->
            QleT' (2 * q_pow tq 2)
                  (lw0_q_of_nat (Datatypes.S (2 * j))
                   * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q).
  { intros j Hj. apply (leibsep_ratio_slot q 4 Hab4 j).
    exact (Nat.le_trans 4 (Nat.max (Datatypes.S Msin) 4) j
             (Nat.le_max_r (Datatypes.S Msin) 4)
             (Nat.le_trans (Nat.max (Datatypes.S Msin) 4)
                           (Nat.max N2 (Nat.max (Datatypes.S Msin) 4)) j
                           (Nat.le_max_r N2 (Nat.max (Datatypes.S Msin) 4)) Hj)). }
  destruct (sin_slot_eps0 eps0 N2 (Datatypes.S Msin) (eps0 * (1 # 8))%Q
              Heps0 Hc8ltT HbandE HB113 HRr
              (fun m Hm => HtaillS m
                 (Nat.le_trans Msin (Datatypes.S Msin) m
                    (Nat.le_succ_diag_r Msin) Hm))) as [M2s HM2s].
  destruct (cos_slot_eps0 eps0 N2 (Datatypes.S Msin) (eps0 * (1 # 8))%Q
              Heps0 Hc8ltT HbandE HB113 HRr HtaillC) as [M2c HM2c].
  exists (eps0 * (S973 + (1 # 4))%Q)%Q.
  exists (eps0 * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q.
  exists (Nat.max M2s M2c).
  split.
  - intros m Hm.
    apply (qleT'_trans _ (eps0 * S973 + eps0 * (1 # 8) + eps0 * (1 # 8))%Q).
    + exact (HM2s m
               (Nat.le_trans M2s (Nat.max M2s M2c) m (Nat.le_max_l M2s M2c) Hm)).
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - split.
    + intros m Hm.
      apply (qleT'_trans _
               (eps0 * ((11 # 3)%Q * S973) + eps0 * (1 # 8) + eps0 * (1 # 8))%Q).
      * exact (HM2c m
                 (Nat.le_trans M2c (Nat.max M2s M2c) m (Nat.le_max_r M2s M2c) Hm)).
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
    + split.
      * apply Qle_to_QleT'.
        apply (Qmult_le_0_compat eps0 (S973 + (1 # 4))%Q).
        -- apply Qlt_le_weak. apply QltT_to_Qlt. exact Heps0.
        -- lra.
      * split.
        -- apply Qle_to_QleT'.
           apply (Qmult_le_0_compat eps0 ((11 # 3)%Q * S973 + (1 # 4))%Q).
           ++ apply Qlt_le_weak. apply QltT_to_Qlt. exact Heps0.
           ++ lra.
        -- split.
           ++ apply qleT'_refl.
           ++ apply qleT'_refl.
Defined.

(* Section 4. Composite scaling of the paired caps.                          *)

Lemma lw1131_C_le_eps0K : forall (eps0 s t BF BFd : Q) (n : nat),
  QleT' 0 s -> QleT' 0 t ->
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)) BF ->
  QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)) BFd ->
  QleT' s (eps0 * (S973 + (1 # 4))%Q)%Q ->
  QleT' t (eps0 * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q ->
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
         + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
         + eps0 * (1 # 8))%Q
        (eps0 * (BF * ((11 # 3)%Q * S973 + (1 # 4)) + BFd * (S973 + (1 # 4)) + (1 # 8)))%Q.
Proof.
  intros eps0 s t BF BFd n Hs0 Ht0 HF HFd Hscap Htcap.
  apply Qle_to_QleT'.
  assert (HBF0 : Qle 0 BF).
  { apply (Qle_trans 0 (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)) BF).
    - apply Qabs_nonneg.
    - exact (QleT'_to_Qle _ _ HF). }
  assert (Hterm1 : Qle (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t)
                       (BF * (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q)).
  { apply (Qle_trans _ (BF * t%Q)).
    - apply (lw95_mul_le_compat
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q)) BF t t).
      + apply Qabs_nonneg.
      + exact (QleT'_to_Qle _ _ HF).
      + exact (QleT'_to_Qle _ _ Ht0).
      + apply Qle_refl.
    - apply (lw95_mul_le_compat BF BF t (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q).
      + exact HBF0.
      + apply Qle_refl.
      + exact (QleT'_to_Qle _ _ Ht0).
      + exact (QleT'_to_Qle _ _ Htcap). }
  assert (HBFD0 : Qle 0 BFd).
  { apply (Qle_trans 0 (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)) BFd).
    - apply Qabs_nonneg.
    - exact (QleT'_to_Qle _ _ HFd). }
  assert (Hterm2 : Qle (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s)
                       (BFd * (eps0 * (S973 + (1 # 4)))%Q)).
  { apply (Qle_trans _ (BFd * s%Q)).
    - apply (lw95_mul_le_compat
               (Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q)) BFd s s).
      + apply Qabs_nonneg.
      + exact (QleT'_to_Qle _ _ HFd).
      + exact (QleT'_to_Qle _ _ Hs0).
      + apply Qle_refl.
    - apply (lw95_mul_le_compat BFd BFd s (eps0 * (S973 + (1 # 4)))%Q).
      + exact HBFD0.
      + apply Qle_refl.
      + exact (QleT'_to_Qle _ _ Hs0).
      + exact (QleT'_to_Qle _ _ Hscap). }
  assert (Hring : (BF * (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q
                   + BFd * (eps0 * (S973 + (1 # 4)))%Q + eps0 * (1 # 8))%Q
                  == (eps0 * (BF * ((11 # 3)%Q * S973 + (1 # 4))
                              + BFd * (S973 + (1 # 4)) + (1 # 8)))%Q) by ring.
  apply (Qle_trans _ (BF * (eps0 * ((11 # 3)%Q * S973 + (1 # 4)))%Q
                      + BFd * (eps0 * (S973 + (1 # 4)))%Q + eps0 * (1 # 8))%Q).
  - apply Qplus_le_compat.
    + apply Qplus_le_compat; [exact Hterm1 | exact Hterm2].
    + apply Qle_refl.
  - rewrite Hring. apply Qle_refl.
Defined.
End TailScale.

(* Export check: the public pieces of this module.                           *)
Check sin_slot_eps0.
Check cos_slot_eps0.
Check caps_scaled.
Check lw1131_C_le_eps0K.

(* Assumption check: every piece must report Closed under the global         *)
(*   context.                                                                *)
Print Assumptions sin_slot_eps0.
Print Assumptions cos_slot_eps0.
Print Assumptions caps_scaled.
Print Assumptions lw1131_C_le_eps0K.
