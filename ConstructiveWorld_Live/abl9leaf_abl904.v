(* ========================================================================= *)
(* Module   : abl9leaf_abl904                                                *)
(* Mission. Single-step chain bound along the phistep machine: for           *)
(*   0 <= rho < 1, |u| <= rho, |u+t| <= rho, |t| <= (1/2)*(1-rho), |v| <= 1, *)
(*   and the w-corridor image w(u,v) = (u-v)*inv(1+u*v) with both corridor   *)
(*   images bounded by 1/3, the arctan partial-sum increment across one      *)
(*   step is bounded by the regularized step bound abl9b2_stepbnd rho t n0.  *)
(* Dependencies. S01-S11 frozen base chain; abl9b_rho_chain_53 (phistep      *)
(*   machine abl9b_phistep_rho and the square identity abl9b_q_abs_sq);      *)
(*   abl9leaf_abl903 (abl9b2_dwb, abl9b2_stepbnd, abl9b2_qle_transfer_l);    *)
(*   Stdlib QArith, Lia, Setoid, Morphisms, Extraction.                      *)
(* References. abl9b_rho_chain_53 abl9b_phistep_rho statement; b3rr_C2 and   *)
(*   arctan_partial in S11_TP3B5; q_pow in S03_QExp; section C1a of the      *)
(*   source module abl9_atan_diff_a2_56.                                     *)
(* Constructivity. All conclusions live in Set or the scalar order faces;    *)
(*   the chain lemma is a scalar-order face ending Qed and its exported      *)
(*   carrier twin carries the bound into Set ending Defined; proofs are      *)
(*   constructive; zero axioms, zero admits, no classical extensions.        *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <build dir> ""      *)
(*   abl9leaf_abl904.v                                                       *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import abl_arctan_diff_20.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import abl9b_rho_chain_53.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
From Stdlib Require Import QArith.QArith_base.
Require Import abl9leaf_abl903.

(* ============================================================ *)
(* Section 1: the single-step chain (source cluster C1a). Direct *)
(*   application of abl9b_phistep_rho from abl9b_rho_chain_53    *)
(*   with w := w(u,v) and dw := w(u+t,v) - w(u,v), plus          *)
(*   regularization of the corridor-image slots (phistep         *)
(*   constant 1/3) and of the t*t slot of the remainder term to  *)
(*   the abl9b2_dwb form.                                        *)
(* ============================================================ *)
Lemma abl9b2_step_chain :
  forall (rho u v t : Q) (n0 : nat),
  Qle 0 rho -> Qlt rho 1 ->
  Qle (Qabs u) rho -> Qle (Qabs (u + t)) rho ->
  Qle (Qabs t) ((1 # 2) * (1 - rho)) ->
  Qle (Qabs v) 1 ->
  Qle (Qabs ((u - v) * Qinv (1 + u * v))) (1 # 3) ->
  Qle (Qabs ((u + t - v) * Qinv (1 + (u + t) * v))) (1 # 3) ->
  Qle (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
             - (u - v) * Qinv (1 + u * v))) (abl9b2_dwb rho t) ->
  Qle (abl9b2_dwb rho t) (1 # 3) ->
  Qle (Qabs (arctan_partial n0 (u + t) - arctan_partial n0 u
             - (arctan_partial n0 ((u + t - v) * Qinv (1 + (u + t) * v))
                - arctan_partial n0 ((u - v) * Qinv (1 + u * v)))))
      (abl9b2_stepbnd rho t n0).
Proof.
  intros rho u v t n0 Hr0 Hr1 Hu Hut Ht Hv Hwu Hwut Hdw Hdwb.
  assert (H1mr : Qlt 0 (1 - rho)).
  { apply (proj1 (Qlt_minus_iff rho 1)). exact Hr1. }
  assert (Hdw0 : Qle 0 (abl9b2_dwb rho t)).
  { apply (Qle_trans 0 (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v))) (abl9b2_dwb rho t)).
    - apply Qabs_nonneg.
    - exact Hdw. }
  assert (Hwdeq : (u - v) * Qinv (1 + u * v)
                  + ((u + t - v) * Qinv (1 + (u + t) * v)
                     - (u - v) * Qinv (1 + u * v))
                  == (u + t - v) * Qinv (1 + (u + t) * v)) by ring.
  assert (Harc : arctan_partial n0 ((u + t - v) * Qinv (1 + (u + t) * v))
                 == arctan_partial n0 ((u - v) * Qinv (1 + u * v)
                    + ((u + t - v) * Qinv (1 + (u + t) * v)
                       - (u - v) * Qinv (1 + u * v)))).
  { apply qeqT_imp_qeq.
    apply (b5c_arctan_partial_wd n0
             ((u + t - v) * Qinv (1 + (u + t) * v))
             ((u - v) * Qinv (1 + u * v)
              + ((u + t - v) * Qinv (1 + (u + t) * v)
                 - (u - v) * Qinv (1 + u * v)))).
    exact (Qeq_sym _ _ Hwdeq). }
  assert (Hslot13 : Qle (abl9b2_dwb rho t) ((1 # 2) * (1 - (1 # 3)))).
  { apply (Qle_trans (abl9b2_dwb rho t) (1 # 3) ((1 # 2) * (1 - (1 # 3)))).
    - exact Hdwb.
    - unfold Qle. simpl. lia. }
  assert (Hq03 : Qle 0 (1 # 3)) by (unfold Qle; simpl; lia).
  assert (Hq131 : Qlt (1 # 3) 1) by (unfold Qlt; simpl; lia).
  assert (Hq023 : Qle 0 ((1 # 2) * (1 + (1 # 3))))
    by (unfold Qle; simpl; lia).
  assert (Hq231 : Qlt ((1 # 2) * (1 + (1 # 3))) 1)
    by (unfold Qlt; simpl; lia).
  pose proof (abl9b_phistep_rho rho (1 # 3) u t v
               ((u - v) * Qinv (1 + u * v))
               ((u + t - v) * Qinv (1 + (u + t) * v)
                  - (u - v) * Qinv (1 + u * v)) n0
               (Qle_to_QleT' 0 rho Hr0) (Qlt_to_QltT rho 1 Hr1)
               (Qle_to_QleT' 0 (1 # 3) Hq03) (Qlt_to_QltT (1 # 3) 1 Hq131)
               (Qle_to_QleT' (Qabs u) rho Hu) (Qle_to_QleT' (Qabs (u + t)) rho Hut)
               (Qle_to_QleT' (Qabs t) ((1 # 2) * (1 - rho)) Ht)
               (Qle_to_QleT' (Qabs v) 1 Hv)
               (qeq_imp_qeqT ((u - v) * Qinv (1 + u * v))
                              ((u - v) * Qinv (1 + u * v))
                              (Qeq_refl ((u - v) * Qinv (1 + u * v))))
               (qeq_imp_qeqT ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v))
                             ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v))
                              (Qeq_refl ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v))))
               (Qle_to_QleT' (Qabs ((u - v) * Qinv (1 + u * v))) (1 # 3) Hwu)
               (abl9_atan_diff_a2_56.abl9b2_qle_transfer_l
                  (Qabs ((u - v) * Qinv (1 + u * v)
                           + ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v))))
                  (Qabs ((u + t - v) * Qinv (1 + (u + t) * v))) (1 # 3)
                  (abl9_Qabs_wd _ _ Hwdeq)
                  (Qle_to_QleT' (Qabs ((u + t - v) * Qinv (1 + (u + t) * v))) (1 # 3) Hwut))
               (Qle_to_QleT' (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                            - (u - v) * Qinv (1 + u * v)))
                  ((1 # 2) * (1 - (1 # 3)))
                  (Qle_trans (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v)))
                     (abl9b2_dwb rho t) ((1 # 2) * (1 - (1 # 3))) Hdw Hslot13))) as Hps.
  unfold abl9b2_stepbnd.
  apply (Qle_trans
           (Qabs (arctan_partial n0 (u + t) - arctan_partial n0 u
                  - (arctan_partial n0 ((u + t - v) * Qinv (1 + (u + t) * v))
                     - arctan_partial n0 ((u - v) * Qinv (1 + u * v)))))
           (b3rr_C2 ((1 # 2) * (1 + rho)) * (Qabs t * Qabs t)
            + Qabs t * q_pow rho (2 * Nat.succ n0)
            + b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
              * (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                        - (u - v) * Qinv (1 + u * v))
                 * Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                         - (u - v) * Qinv (1 + u * v)))
            + Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                    - (u - v) * Qinv (1 + u * v))
              * q_pow (1 # 3) (2 * Nat.succ n0)
            + Qinv (1 - rho) * (t * t))
           (b3rr_C2 ((1 # 2) * (1 + rho)) * (Qabs t * Qabs t)
            + Qabs t * q_pow rho (2 * Nat.succ n0)
            + b3rr_C2 ((1 # 2) * (1 + (1 # 3))) * (abl9b2_dwb rho t * abl9b2_dwb rho t)
            + abl9b2_dwb rho t * q_pow (1 # 3) (2 * Nat.succ n0)
            + Qinv (1 - rho) * (Qabs t * Qabs t))).
  - apply (Qle_trans
             (Qabs (arctan_partial n0 (u + t) - arctan_partial n0 u
                    - (arctan_partial n0 ((u + t - v) * Qinv (1 + (u + t) * v))
                       - arctan_partial n0 ((u - v) * Qinv (1 + u * v)))))
             (Qabs (arctan_partial n0 (u + t) - arctan_partial n0 u
                    - (arctan_partial n0 ((u - v) * Qinv (1 + u * v)
                         + ((u + t - v) * Qinv (1 + (u + t) * v)
                            - (u - v) * Qinv (1 + u * v)))
                       - arctan_partial n0 ((u - v) * Qinv (1 + u * v)))))
             (b3rr_C2 ((1 # 2) * (1 + rho)) * (Qabs t * Qabs t)
              + Qabs t * q_pow rho (2 * Nat.succ n0)
              + b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
                * (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                          - (u - v) * Qinv (1 + u * v))
                   * Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                           - (u - v) * Qinv (1 + u * v)))
              + Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                      - (u - v) * Qinv (1 + u * v))
                * q_pow (1 # 3) (2 * Nat.succ n0)
              + Qinv (1 - rho) * (t * t))).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply abl9_Qabs_wd.
      rewrite Harc. ring.
    + exact Hps.
  - apply Qplus_le_compat.
    + apply Qplus_le_compat.
      * apply Qplus_le_compat.
        -- apply Qplus_le_compat.
           ++ apply Qle_refl.
           ++ apply Qle_refl.
        -- apply QleT'_to_Qle.
           apply (b3_qmult_le_l
                     (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                            - (u - v) * Qinv (1 + u * v))
                      * Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v)))
                     (abl9b2_dwb rho t * abl9b2_dwb rho t)
                     (b3rr_C2 ((1 # 2) * (1 + (1 # 3))))).
           ++ exact (QleT'_to_Qle _ _
                       (b3rr_C2_0 ((1 # 2) * (1 + (1 # 3))) Hq023 Hq231)).
           ++ apply (Qle_trans
                        (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v))
                         * Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                 - (u - v) * Qinv (1 + u * v)))
                        (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v))
                         * abl9b2_dwb rho t)
                        (abl9b2_dwb rho t * abl9b2_dwb rho t)).
           ** apply QleT'_to_Qle.
              apply (b3_qmult_le_l
                        (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v)))
                        (abl9b2_dwb rho t)
                        (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v)))).
              --- apply Qabs_nonneg.
              --- exact Hdw.
           ** apply (Qmult_le_compat_r
                        (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v)))
                        (abl9b2_dwb rho t) (abl9b2_dwb rho t)).
              --- exact Hdw.
              --- exact Hdw0.
      * apply (Qmult_le_compat_r
                  (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                         - (u - v) * Qinv (1 + u * v)))
                  (abl9b2_dwb rho t) (q_pow (1 # 3) (2 * Nat.succ n0))).
        -- exact Hdw.
        -- exact (QleT'_to_Qle _ _
                    (q_pow_nonneg (1 # 3) (2 * Nat.succ n0)
                       (Qle_to_QleT' 0 (1 # 3) Hq03))).
    + apply QleT'_to_Qle.
      apply (b3_qmult_le_l (t * t) (Qabs t * Qabs t) (Qinv (1 - rho))).
      * apply Qinv_le_0_compat. apply Qlt_le_weak. exact H1mr.
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
        exact (Qeq_sym _ _ (abl9b_q_abs_sq t)).
Qed.

(* ============================================================ *)
(* Section 2: Set-carrier twin of the chain bound: same         *)
(*   premises, conclusion carried by QleT' so the step bound is *)
(*   exported as a transparent Set constant.                    *)
(* ============================================================ *)
Definition abl9b2_step_chainT :
  forall (rho u v t : Q) (n0 : nat),
  Qle 0 rho -> Qlt rho 1 ->
  Qle (Qabs u) rho -> Qle (Qabs (u + t)) rho ->
  Qle (Qabs t) ((1 # 2) * (1 - rho)) ->
  Qle (Qabs v) 1 ->
  Qle (Qabs ((u - v) * Qinv (1 + u * v))) (1 # 3) ->
  Qle (Qabs ((u + t - v) * Qinv (1 + (u + t) * v))) (1 # 3) ->
  Qle (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
             - (u - v) * Qinv (1 + u * v))) (abl9b2_dwb rho t) ->
  Qle (abl9b2_dwb rho t) (1 # 3) ->
  QleT' (Qabs (arctan_partial n0 (u + t) - arctan_partial n0 u
             - (arctan_partial n0 ((u + t - v) * Qinv (1 + (u + t) * v))
                - arctan_partial n0 ((u - v) * Qinv (1 + u * v)))))
      (abl9b2_stepbnd rho t n0).
Proof.
  intros.
  apply Qle_to_QleT'.
  apply (abl9b2_step_chain rho u v t n0); assumption.
Defined.
