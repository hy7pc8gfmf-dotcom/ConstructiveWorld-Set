(* ===================================================================== *)
(* Module   : lw0leaf_lw07                                               *)
(* Mission. Slot supply for the Leibniz pi separation on Q: given a      *)
(*   pointwise metric band around q and a ratio bound on the tails,      *)
(*   the sin and cos partial sums at q stay within an explicit error     *)
(*   budget for every index beyond an explicit bound (leibsep_sin_       *)
(*   slot_from_band, leibsep_cos_slot_from_band); an alternating sum     *)
(*   of a nonneg nonincreasing sequence is bracketed by its first two    *)
(*   values (leibsep_altsum_two_shore); and matching upper and lower     *)
(*   quantitative bounds give Id false true through the Niven kernel     *)
(*   and the irrationality gate (leibsep_beta_contra), ruling out a      *)
(*   rational value of pi.                                               *)
(* Dependencies. Stdlib QArith, Lia, ZArith; S01_BaseRing;               *)
(*   S02_CauchyComplete; S03_QExp; S10_KVQuantTrig; PiEnvelope;          *)
(*   UpReqIrrationalCriterion; UpReqAltSumPos; LW2TrigBridge;            *)
(*   LW0MLicBridge; LW0PiIrrational; lw0leaf_lw01; lw0leaf_lw04;         *)
(*   lw0leaf_lw06.                                                       *)
(* References. Alternating-series squeeze for the sin and cos            *)
(*   partial sums at the Niven order; the alternating window bounds      *)
(*   lw0_Wb and the kernel integrality lemma lw0_K_integer of            *)
(*   LW0PiIrrational.                                                    *)
(* Constructivity. All conclusions live in Set; proofs are               *)
(*   constructive, ending Defined; zero axioms, zero admits, no          *)
(*   classical extensions.                                               *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""            *)
(*   lw0leaf_lw07.v                                                      *)
(* ===================================================================== *)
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
Require Export lw0leaf_lw04.
Require Export lw0leaf_lw06.

(* ============================================================ *)
(* Slot supply from a pinned half band on both shores, and the  *)
(* quantitative beta squeeze contradiction engine. The sin and  *)
(* cos slot lemmas turn a pointwise metric band together with   *)
(* a tail ratio bound into an explicit error budget per index;  *)
(* the two-shore lemma bounds an alternating sum of a nonneg    *)
(* nonincreasing sequence; leibsep_beta_contra derives Id false *)
(* true from matching upper and lower quantitative bounds.      *)
(* ============================================================ *)
(* ---------- Section 1: two absolute-value domination lemmas ---------- *)

Lemma leibsep_abs_ge_self : forall x : Q, QleT' x (Qabs x).
Proof.
  intros x. apply (Qabs_case x (fun y => QleT' x y)).
  - intros _. apply qleT'_refl.
  - intros Hx0. apply (qleT'_trans x 0%Q (Qopp x)).
    + apply Qle_to_QleT'. exact Hx0.
    + apply (qleT'_trans (Qopp 0)%Q (Qopp x) (Qopp x)).
      * apply lw0_opp_le_swap. apply Qle_to_QleT'. exact Hx0.
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
Defined.

Lemma leibsep_abs_ge_opp : forall x : Q, QleT' (Qopp (Qabs x)) x.
Proof.
  intros x. apply (Qabs_case x (fun y => QleT' (Qopp y) x)).
  - intros Hx0. apply (qleT'_trans (Qopp x) (Qopp 0)%Q x).
    + apply lw0_opp_le_swap. apply Qle_to_QleT'. exact Hx0.
    + apply (qleT'_trans (Qopp 0)%Q 0%Q x).
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply Qle_to_QleT'. exact Hx0.
  - intros Hx0. apply qeq_leT'. apply qeq_imp_qeqT. ring.
Defined.

(* ---------- Section 2: sin slot supply from a pointwise metric band ---------- *)
Lemma leibsep_sin_slot_from_band : forall (q w : Q) (N M : nat),
  QltT 0 w ->
  (N <= M)%nat ->
  (forall m : nat, (N <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) w) ->
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q))
          (Qabs ((q - projT1 real_pi_geom M2)%Q)
           * leibsep_abssum (Qabs q + w) M2
           + eps
           + 2 * (q_pow (Qabs q) (Datatypes.S (2 * M2))
                  / q_fact (Datatypes.S (2 * M2)))%Q)%Q).
Proof.
  intros q w N M Hw HNM Hband Hratio eps Heps.
  pose proof (pi_geom_sin_pi_zero) as Hsinz.
  destruct (Hsinz eps Heps) as [N1 HN1].
  exists (Nat.max M N1). intros m Hm.
  assert (HmM2 : (M <= Nat.max M N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max M N1)%nat) by apply Nat.le_max_r.
  assert (HmN : (N <= Nat.max M N1)%nat)
    by exact (Nat.le_trans N M (Nat.max M N1) HNM HmM2).
  pose proof (Hband (Nat.max M N1) HmN) as Hbx.
  assert (HB0 : QleT' 0 (Qabs q + w)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBq : QleT' (Qabs q) (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                      (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
                       ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + w)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                  + Qabs q)%Q)
                ((w + Qabs q)%Q)
                ((Qabs q + w)%Q)).
        * apply qleT'_plus_compat; [exact Hbx | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat, (Nat.max M N1 <= j)%nat ->
    QleT' (2 * q_pow (Qabs q) 2)
          (lw0_q_of_nat (Datatypes.S (2 * j))
           * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { intros j Hj. apply Hratio. exact (Nat.le_trans M (Nat.max M N1) j HmM2 Hj). }
  assert (Hex : sigT (fun D : nat => m = (Nat.max M N1 + D)%nat)).
  { exists (m - Nat.max M N1)%nat. rewrite Nat.add_comm. symmetry.
    apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1 + D)) q))
          (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q)
           + 2 * (q_pow (Qabs q) (Datatypes.S (2 * Nat.max M N1))
                  / q_fact (Datatypes.S (2 * Nat.max M N1)))%Q)
          (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
           * leibsep_abssum (Qabs q + w) (Nat.max M N1)
           + eps
           + 2 * (q_pow (Qabs q) (Datatypes.S (2 * Nat.max M N1))
                  / q_fact (Datatypes.S (2 * Nat.max M N1)))%Q)).
  - exact (leibsep_sin_qp_tail_stable q (Nat.max M N1) D Hr2).
  - apply qleT'_plus_compat.
    + apply (qleT'_trans
              (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q))
              (Qabs ((sin_partial (Nat.max M N1) q
                      - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
               + Qabs (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))))
              (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
               * leibsep_abssum (Qabs q + w) (Nat.max M N1)
               + eps)%Q).
      * apply (qleT'_trans
                (Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q))
                (Qabs ((sin_partial (Nat.max M N1) q
                        - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                       + sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                ((Qabs ((sin_partial (Nat.max M N1) q
                         - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                  + Qabs (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))))%Q)).
        -- apply qeq_leT'. apply qeq_imp_qeqT.
          assert (HE2 : Qabs (qpoly_eval (lw0_sin_qp (Nat.max M N1)) q)
                        == Qabs ((sin_partial (Nat.max M N1) q
                                  - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                                 + sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
            by (apply Qabs_wd; rewrite (lw0_sin_qp_eval (Nat.max M N1) q); ring).
          exact HE2.
        -- apply Qle_to_QleT'.
          exact (Qabs_triangle (sin_partial (Nat.max M N1) q
                                - sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                               (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))).
      * apply Qle_to_QleT'.
        apply Qplus_le_compat.
        -- exact (QleT'_to_Qle _ _
                    (leibsep_sin_partial_lipschitz q (projT1 real_pi_geom (Nat.max M N1))
                       (Qabs q + w)%Q (Nat.max M N1) HB0 HBq HBx)).
        -- apply Qlt_le_weak.
           apply (leibsep_qlt_wd2
                   (Qabs (projT1 (cauchy_real_sin real_pi_geom) (Nat.max M N1)
                          - projT1 real_zero (Nat.max M N1)))
                   eps
                   (Qabs (sin_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))))
                   eps).
           ++ apply Qabs_wd.
              rewrite (qeqT_imp_qeq _ _
                        (real_sin_proj real_pi_geom (Nat.max M N1))).
              cbn [projT1 real_zero]. ring.
           ++ apply Qeq_refl.
           ++ apply QltT_to_Qlt.
              exact (HN1 (Nat.max M N1) (NatLe_lift _ _ HmN1)).
    + apply qleT'_refl.
Defined.

(* ---------- Section 3: cos slot supply, same shape, tail exponent 2 * M2 ---------- *)
Lemma leibsep_cos_slot_from_band : forall (q w : Q) (N M : nat),
  QltT 0 w ->
  (N <= M)%nat ->
  (forall m : nat, (N <= m)%nat ->
     QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) w) ->
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M2 : nat => forall m : nat, (M2 <= m)%nat ->
    QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
          (Qabs ((q - projT1 real_pi_geom M2)%Q)
           * leibsep_abssum_cos (Qabs q + w) M2
           + eps
           + 2 * (q_pow (Qabs q) (2 * M2)
                  / q_fact (2 * M2))%Q)%Q).
Proof.
  intros q w N M Hw HNM Hband Hratio eps Heps.
  pose proof (pi_geom_cos_pi_neg_one) as Hcosm1.
  destruct (Hcosm1 eps Heps) as [N1 HN1].
  exists (Nat.max M N1). intros m Hm.
  assert (HmM2 : (M <= Nat.max M N1)%nat) by apply Nat.le_max_l.
  assert (HmN1 : (N1 <= Nat.max M N1)%nat) by apply Nat.le_max_r.
  assert (HmN : (N <= Nat.max M N1)%nat)
    by exact (Nat.le_trans N M (Nat.max M N1) HNM HmM2).
  pose proof (Hband (Nat.max M N1) HmN) as Hbx.
  assert (HB0 : QleT' 0 (Qabs q + w)%Q).
  { apply (qleT'_trans 0%Q ((0 + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply Qle_to_QleT'. apply Qabs_nonneg.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBq : QleT' (Qabs q) (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs q) ((Qabs q + 0)%Q) ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat.
      + apply qleT'_refl.
      + apply lw0_QltT_le. exact Hw. }
  assert (HBx : QleT' (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                      (Qabs q + w)%Q).
  { apply (qleT'_trans (Qabs (projT1 real_pi_geom (Nat.max M N1)))
                       (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
                       ((Qabs q + w)%Q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. ring.
    - apply (qleT'_trans
              (Qabs ((projT1 real_pi_geom (Nat.max M N1) - q + q)%Q))
              ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                + Qabs q)%Q)
              ((Qabs q + w)%Q)).
      + apply Qle_to_QleT'. apply Qabs_triangle.
      + apply (qleT'_trans
                ((Qabs ((projT1 real_pi_geom (Nat.max M N1) - q)%Q)
                  + Qabs q)%Q)
                ((w + Qabs q)%Q)
                ((Qabs q + w)%Q)).
        * apply qleT'_plus_compat; [exact Hbx | apply qleT'_refl].
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hr2 : forall j : nat, (Nat.max M N1 <= j)%nat ->
    QleT' (2 * q_pow (Qabs q) 2)
          (lw0_q_of_nat (Datatypes.S (2 * j))
           * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { intros j Hj. apply Hratio. exact (Nat.le_trans M (Nat.max M N1) j HmM2 Hj). }
  assert (Hex : sigT (fun D : nat => m = (Nat.max M N1 + D)%nat)).
  { exists (m - Nat.max M N1)%nat. rewrite Nat.add_comm. symmetry.
    apply Nat.sub_add. exact Hm. }
  destruct Hex as [D HD]. subst m.
  apply (qleT'_trans
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1 + D))) q + (1 # 1)%Q))
          (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q + (1 # 1)%Q)
           + 2 * (q_pow (Qabs q) (2 * Nat.max M N1)
                  / q_fact (2 * Nat.max M N1))%Q)
          (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
           * leibsep_abssum_cos (Qabs q + w) (Nat.max M N1)
           + eps
           + 2 * (q_pow (Qabs q) (2 * Nat.max M N1)
                  / q_fact (2 * Nat.max M N1))%Q)).
  - exact (leibsep_cos_qp_deriv_tail_stable q (Nat.max M N1) D Hr2).
  - apply qleT'_plus_compat.
    + apply (qleT'_trans
              (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q + (1 # 1)%Q))
              (Qabs ((cos_partial (Nat.max M N1) q
                      - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
               + Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                       + (1 # 1)%Q))
              (Qabs ((q - projT1 real_pi_geom (Nat.max M N1))%Q)
               * leibsep_abssum_cos (Qabs q + w) (Nat.max M N1)
               + eps)%Q).
      * apply (qleT'_trans
                (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q + (1 # 1)%Q))
                (Qabs ((cos_partial (Nat.max M N1) q
                        - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                       + (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                          + (1 # 1)%Q))%Q)
                ((Qabs ((cos_partial (Nat.max M N1) q
                         - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                  + Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                          + (1 # 1)%Q))%Q)).
        -- apply qeq_leT'. apply qeq_imp_qeqT.
          assert (HE2 : Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp (Nat.max M N1))) q
                              + (1 # 1)%Q)
                        == Qabs ((cos_partial (Nat.max M N1) q
                                  - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                                 + (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                                    + (1 # 1)%Q))%Q)
            by (apply Qabs_wd; rewrite (lw0_sin_qp_deriv_eval (Nat.max M N1) q); ring).
          exact HE2.
        -- assert (Htri : Qle (Qabs ((cos_partial (Nat.max M N1) q
                               - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))
                              + (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                                 + (1 # 1)%Q))%Q)
                          (Qabs ((cos_partial (Nat.max M N1) q
                                  - cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1)))%Q)
                           + Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                                   + (1 # 1)%Q)%Q))
            by apply Qabs_triangle.
          apply Qle_to_QleT'. exact Htri.
      * apply Qle_to_QleT'.
        apply Qplus_le_compat.
        -- exact (QleT'_to_Qle _ _
                    (leibsep_cos_partial_lipschitz q (projT1 real_pi_geom (Nat.max M N1))
                       (Qabs q + w)%Q (Nat.max M N1) HB0 HBq HBx)).
        -- apply Qlt_le_weak.
           apply (leibsep_qlt_wd2
                   (Qabs (projT1 (cauchy_real_cos real_pi_geom) (Nat.max M N1)
                          - projT1 (real_const (Qopp (1 # 1))%Q) (Nat.max M N1)))
                   eps
                   (Qabs (cos_partial (Nat.max M N1) (projT1 real_pi_geom (Nat.max M N1))
                          + (1 # 1)%Q))
                   eps).
           ++ apply Qabs_wd.
              rewrite (qeqT_imp_qeq _ _
                        (real_cos_proj real_pi_geom (Nat.max M N1))).
              cbn [projT1 real_const]. ring.
           ++ apply Qeq_refl.
           ++ apply QltT_to_Qlt.
              exact (HN1 (Nat.max M N1) (NatLe_lift _ _ HmN1)).
    + apply qleT'_refl.
Defined.

(* ---------- Section 4: alternating two-shore bound ---------- *)
Lemma leibsep_altsum_two_shore : forall W : nat -> Q,
  (forall k : nat, QleT' 0 (W k)) ->
  (forall k : nat, QleT' (W (Datatypes.S k)) (W k)) ->
  forall m : nat,
    (QleT' (W 0%nat - W 1%nat)%Q (altsum W (Datatypes.S m))
     * QleT' (altsum W (Datatypes.S m)) (W 0%nat))%type.
Proof.
  intros W H0 Hd m.
  pose proof (lw0_altsum_add W 1%nat m) as Hadd.
  assert (Eidx : (1 + m)%nat = Datatypes.S m) by reflexivity.
  rewrite Eidx in Hadd.
  assert (E01 : altsum W 1%nat == W 0%nat)
    by (cbn [altsum altsum_acc altsum_sgp]; now rewrite Qplus_0_r).
  assert (Esgp : altsum_sgp 1%nat = false) by reflexivity.
  rewrite Esgp in Hadd.
  destruct (lw0_acc_quad W H0 Hd m 1%nat) as [Q1 [Q2 [Q3 Q4]]].
  split.
  - apply (qleT'_trans (W 0%nat - W 1%nat)%Q
                       (W 0%nat + Qopp (W 1%nat))%Q
                       (altsum W (Datatypes.S m))).
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
    + apply (qleT'_trans (W 0%nat + Qopp (W 1%nat))%Q
                         (W 0%nat + altsum_acc false W 1%nat m)%Q
                         (altsum W (Datatypes.S m))).
      * apply qleT'_plus_compat; [apply qleT'_refl | exact Q4].
      * apply qeq_leT'. apply qeq_imp_qeqT. rewrite Hadd, E01. ring.
  - apply (qleT'_trans (altsum W (Datatypes.S m))
                       (W 0%nat + altsum_acc false W 1%nat m)%Q
                       (W 0%nat)).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite Hadd, E01. reflexivity.
    + apply (qleT'_trans (W 0%nat + altsum_acc false W 1%nat m)%Q
                         (W 0%nat + 0)%Q (W 0%nat)).
      * apply qleT'_plus_compat; [apply qleT'_refl | exact Q3].
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
Defined.
(* ---------- Section 5: beta squeeze contradiction engine, quantitative core ---------- *)
Lemma leibsep_beta_contra : forall (q : Q) (n : nat) (s t : Q) (M0 : nat) (eps : Q),
  QltT 0 ((Zpos (Qden q) # 1)%Q) ->
  QltT 0 q ->
  QleT' q (10 / 3)%Q ->
  (2 <= n)%nat ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  QltT 0 eps ->
  QltT (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
        + (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
           + Qabs (qpoly_eval (qpoly_deriv
                    (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
           + eps)%Q) 1 ->
  QltT (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
        + Qabs (qpoly_eval (qpoly_deriv
                 (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
        + eps)
       (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                    - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q ->
  Id false true.
Proof.
  intros q n s t M0 eps Hb Hq Hq103 Hn Hs Ht Heps Hup Hlow.
  pose (c := (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q) * t
              + Qabs (qpoly_eval (qpoly_deriv
                       (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q) * s
              + eps)%Q).
  assert (Hb0 : QleT' 0 ((Zpos (Qden q) # 1)%Q))
    by (apply lw0_QltT_le; exact Hb).
  assert (Hnn : forall k : nat, QleT' 0 (lw0_Wb (Zpos (Qden q) # 1)%Q q n k)).
  { intros k. apply lw0_Wb_seq_nonneg; [exact Hb0 | exact Hq]. }
  assert (Hdc : forall k : nat,
    QleT' (lw0_Wb (Zpos (Qden q) # 1)%Q q n (Datatypes.S k))
          (lw0_Wb (Zpos (Qden q) # 1)%Q q n k)).
  { intros k. apply lw0_Wb_seq_decr;
      [exact Hb0 | exact Hq | exact Hq103 | exact Hn]. }
  destruct (leibsep_G4c_pair_slack_window_from q n s t M0 Hs Ht eps Heps) as [Mt HMt].
  pose proof (HMt Mt (NatLe_lift Mt Mt (Nat.le_refl Mt))) as Hg.
  assert (Hr0le : Qle 0%Q (q_fact n)).
  { apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (q_fact_pos n)). }
  assert (Hr0 : ~ q_fact n == 0%Q).
  { intro Hc. apply (Qlt_not_eq 0 (q_fact n) (QltT_to_Qlt _ _ (q_fact_pos n))).
    symmetry. exact Hc. }
  assert (HE0 : forall x : Q, ((1 / q_fact n) * x) * q_fact n == x).
  { intros x. unfold Qdiv.
    rewrite Qmult_1_l.
    rewrite (Qmult_comm (/ q_fact n) x).
    rewrite <- Qmult_assoc.
    rewrite (Qmult_comm (/ q_fact n) (q_fact n)).
    rewrite (Qmult_inv_r (q_fact n) Hr0).
    apply Qmult_1_r. }
  destruct (leibsep_altsum_two_shore (lw0_Wb (Zpos (Qden q) # 1)%Q q n) Hnn Hdc Mt)
    as [HloA HhiA].
  pose proof (lw0_pitB_bridge Mt (Zpos (Qden q) # 1)%Q q n) as Hbr.
  assert (HA : QleT' (1 / q_fact n
                      * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                    (lw0_sin_qp Mt) q)%Q
                     (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
  { apply (qleT'_trans
            (1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                          (lw0_sin_qp Mt) q)%Q
            (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) (Datatypes.S Mt))
            (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
    - apply qeq_leT'. apply qeq_imp_qeqT. symmetry. exact Hbr.
    - exact HhiA. }
  assert (HB : QleT' ((1 / q_fact n
                       * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                     (lw0_sin_qp Mt) q) * q_fact n)%Q
                     (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat * q_fact n)%Q).
  { apply Qle_to_QleT'.
    apply Qmult_le_compat_r.
    - exact (QleT'_to_Qle _ _ HA).
    - exact Hr0le. }
  assert (HU : QleT' (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                           (lw0_sin_qp Mt) q)
                     (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
  { apply (qleT'_trans
            (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)
            ((1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                              (lw0_sin_qp Mt) q) * q_fact n)%Q
            (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
    - apply qeq_leT'. apply qeq_imp_qeqT. symmetry. apply HE0.
    - apply (qleT'_trans
              ((1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                (lw0_sin_qp Mt) q) * q_fact n)%Q
              (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat * q_fact n)%Q
              (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat)).
      + exact HB.
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (HA2 : QleT' (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                       - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat)%Q
                      (1 / q_fact n
                       * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                     (lw0_sin_qp Mt) q)%Q).
  { apply (qleT'_trans
            (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
             - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat)%Q
            (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) (Datatypes.S Mt))
            (1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                          (lw0_sin_qp Mt) q)%Q).
    - exact HloA.
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Hbr. }
  assert (HB2 : QleT' ((lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                        - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat) * q_fact n)%Q
                      ((1 / q_fact n
                        * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                      (lw0_sin_qp Mt) q) * q_fact n)%Q).
  { apply Qle_to_QleT'.
    apply Qmult_le_compat_r.
    - exact (QleT'_to_Qle _ _ HA2).
    - exact Hr0le. }
  assert (HL : QleT' (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                                  - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q
                     (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp Mt) q)).
  { apply (qleT'_trans
            (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                         - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q
            ((lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
              - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat) * q_fact n)%Q
            (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              ((lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat) * q_fact n)%Q
              ((1 / q_fact n * lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                (lw0_sin_qp Mt) q) * q_fact n)%Q
              (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)).
      + exact HB2.
      + apply qeq_leT'. apply qeq_imp_qeqT. apply HE0. }
  assert (Hdom : QleT' ((lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                              (lw0_sin_qp Mt) q
                        - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q) c).
  { exact (qleT'_trans _ _ _ (leibsep_abs_ge_self _) Hg). }
  assert (Hdom' : QleT' ((lw0_K (Qnum q) (Zpos (Qden q)) n
                          - lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                        (lw0_sin_qp Mt) q)%Q) c).
  { apply (qleT'_trans
            ((lw0_K (Qnum q) (Zpos (Qden q)) n
              - lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                            (lw0_sin_qp Mt) q)%Q)
            (Qopp (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp Mt) q
                   - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
            c).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              (Qopp (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                 (lw0_sin_qp Mt) q
                     - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
              (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                 (lw0_sin_qp Mt) q
                     - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
              c).
      + apply (qleT'_trans
                (Qopp (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp Mt) q
                       - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)
                (Qopp (Qopp (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                                (lw0_sin_qp Mt) q
                                    - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)))
                (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp Mt) q
                       - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q)).
        * apply lw0_opp_le_swap.
          exact (leibsep_abs_ge_opp
                  (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp Mt) q
                    - lw0_K (Qnum q) (Zpos (Qden q)) n)%Q).
        * apply qeq_leT'. apply qeq_imp_qeqT. ring.
      + exact Hg. }
  assert (HPU1 : QleT' (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                             (lw0_sin_qp Mt) q)
                       (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
  { apply (qleT'_trans
            (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q)
            ((lw0_K (Qnum q) (Zpos (Qden q)) n
              + (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q
                 - lw0_K (Qnum q) (Zpos (Qden q)) n))%Q)
            (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat; [apply qleT'_refl | exact Hdom]. }
  assert (HKU : QleT' (lw0_K (Qnum q) (Zpos (Qden q)) n)
                      (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat + c)%Q).
  { apply (qleT'_trans
            (lw0_K (Qnum q) (Zpos (Qden q)) n)
            ((lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp Mt) q
              + (lw0_K (Qnum q) (Zpos (Qden q)) n
                 - lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp Mt) q))%Q)
            (q_fact n * lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat + c)%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply qleT'_plus_compat; [exact HU | exact Hdom']. }
  assert (H1K : QltT (lw0_K (Qnum q) (Zpos (Qden q)) n) 1).
  { apply Qlt_to_QltT.
    exact (Qle_lt_trans _ _ _ (QleT'_to_Qle _ _ HKU) (QltT_to_Qlt _ _ Hup)). }
  assert (HLOW2 : QleT' (q_fact n * (lw0_Wb (Zpos (Qden q) # 1)%Q q n 0%nat
                                     - lw0_Wb (Zpos (Qden q) # 1)%Q q n 1%nat))%Q
                        (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
  { exact (qleT'_trans _ _ _ HL HPU1). }
  assert (Hlt1 : Qlt c (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q).
  { exact (Qlt_le_trans _ _ _ (QltT_to_Qlt _ _ Hlow) (QleT'_to_Qle _ _ HLOW2)). }
  assert (H0K : Qlt 0%Q (lw0_K (Qnum q) (Zpos (Qden q)) n)).
  { apply (leibsep_qlt_wd2 0%Q
             ((lw0_K (Qnum q) (Zpos (Qden q)) n + c) - c)%Q
             0%Q (lw0_K (Qnum q) (Zpos (Qden q)) n)).
    - apply Qeq_refl.
    - assert (HE : ((lw0_K (Qnum q) (Zpos (Qden q)) n + c) - c)%Q
                   == lw0_K (Qnum q) (Zpos (Qden q)) n) by ring.
      exact HE.
    - exact (proj1 (Qlt_minus_iff c
                      (lw0_K (Qnum q) (Zpos (Qden q)) n + c)%Q) Hlt1). }
  destruct (lw0_K_integer (Qnum q) (Zpos (Qden q)) n) as [z Hz].
  exact (lw0_pi_contra_gate (lw0_K (Qnum q) (Zpos (Qden q)) n) z
           (Qlt_to_QltT _ _ H0K) H1K Hz).
Defined.

(* ===== Export audit: the six lemmas of this module ===== *)
Check leibsep_abs_ge_self.
Check leibsep_abs_ge_opp.
Check leibsep_sin_slot_from_band.
Check leibsep_cos_slot_from_band.
Check leibsep_altsum_two_shore.
Check leibsep_beta_contra.

(* ===== Closure audit: every lemma above is Closed under the global context ===== *)
Print Assumptions leibsep_abs_ge_self.
Print Assumptions leibsep_abs_ge_opp.
Print Assumptions leibsep_sin_slot_from_band.
Print Assumptions leibsep_cos_slot_from_band.
Print Assumptions leibsep_altsum_two_shore.
Print Assumptions leibsep_beta_contra.
