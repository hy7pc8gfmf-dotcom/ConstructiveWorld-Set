(* ========================================================================= *)
(* Module   : abl9leaf_abl906                                                *)
(* Mission. Budget constants and final gap bounds of the A2 arctan          *)
(*   difference module: the constant abl9b2_k123 and the three-term        *)
(*   budget abl9b2_totbnd rho s N n0; the normalization identity           *)
(*   abl9b2_totbnd_eq (N times the inv-normalized five-term form equals    *)
(*   the closed form); the final gap bound abl9b2_gap_final (the corridor  *)
(*   telescope closed at K := N with the endpoint identities); and the     *)
(*   budget close abl9b2_gap_eps (under the three share bounds the gap     *)
(*   stays under eps; eps/6 + eps/4 + eps/4 = 2/3 * eps <= eps).           *)
(* Dependencies. S01_BaseRing through S11_TP3B5 (frozen base chain;        *)
(*   QeqT and QleT' with the bridge kit in S02, q_pow in S03, b3rr_C2,     *)
(*   b3_qmult_le_l, arctan_partial and b5c_arctan_partial_wd in S11);      *)
(*   abl_arctan_diff_20 (abl9_Qabs_wd); abl_arctan_diff_41 (qs and         *)
(*   abl9_qs_Z); earlier leaves abl9leaf_abl903 (abl9b2_dwb,               *)
(*   abl9b2_stepbnd, abl9b2_wf, abl9b2_nz_of_pos,                          *)
(*   abl9b2_qle_transfer_l) and abl9leaf_abl905 (abl9b2_tel,               *)
(*   abl9b2_ap_zero, abl9b2_share); Stdlib QArith, Qfield, Lia, ZArith,    *)
(*   Extraction, Setoid, Morphisms, Arith.                                 *)
(* References. Source module abl9_atan_diff_a2_56.v, section C1d/C1e       *)
(*   budget statements (source lines 861-1094).                            *)
(* Constructivity. The order conclusions live in Set through the QleT'     *)
(*   face and the equalities through the QeqT face; argument faces keep    *)
(*   the source scalar Prop form as the certified precedent shape; proof   *)
(*   bodies keep Prop scaffolding at internal steps and return to the      *)
(*   Set face through the S02 bridges; every item ends Defined; zero       *)
(*   axioms, zero admits, no classical extensions.                         *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   -Q <leaf vo dir> "" abl9leaf_abl906.v (earlier leaves via -Q).        *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_20.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
Require Import abl9leaf_abl903.
Require Import abl9leaf_abl905.
Require Import abl_arctan_diff_41.

Definition abl9b2_k123 (rho : Q) : Q :=
  b3rr_C2 ((1 # 2) * (1 + rho)) + Qinv (1 - rho)
  + 4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
      * Qinv ((1 - rho) * (1 - rho)) * Qinv ((1 - rho) * (1 - rho)).

Definition abl9b2_totbnd (rho s : Q) (N n0 : nat) : Q :=
  abl9b2_k123 rho * (Qabs s * Qabs s) * Qinv (Z.of_nat N # 1)
  + Qabs s * q_pow rho (2 * Nat.succ n0)
  + 2 * Qabs s * Qinv ((1 - rho) * (1 - rho)) * q_pow (1 # 3) (2 * Nat.succ n0).

(* Normalization identity: the step band times N and inv(M) equals the  *)
(* closed form; the algebra closes by the field reflection term and the *)
(* order chain stays explicit.                                          *)
Lemma abl9b2_totbnd_eq : forall (M s h P W C2a C2b iR : Q),
  ~ (M == 0) ->
  QeqT (M * (C2a * ((s * Qinv M) * (s * Qinv M)) + (s * Qinv M) * P
       + C2b * ((2 * (s * Qinv M) * h) * (2 * (s * Qinv M) * h))
       + (2 * (s * Qinv M) * h) * W + iR * ((s * Qinv M) * (s * Qinv M))))
       ((C2a + iR + 4 * C2b * h * h) * (s * s * Qinv M)
     + s * P + 2 * s * h * W).
Proof.
  intros M s h P W C2a C2b iR Hnz. apply qeq_imp_qeqT. field. exact Hnz.
Defined.

(* C1d: final-form gap bridge: |A_n0(u+s) - A_n0(u)                      *)
(* - A_n0(s * inv(1 + (u+s) * u))| <= totbnd; the telescope abl9b2_tel  *)
(* closes at K := N, the endpoint terms close by the point identities   *)
(* w_0 = 0 and w_N equal to the corridor image, and the five terms      *)
(* normalize.                                                           *)
Lemma abl9b2_gap_final : forall (rho u s : Q) (N n0 : nat),
  Qle 0 rho -> Qlt rho 1 ->
  (1 <= N)%nat ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho ->
  Qle (Qabs s) (1 # 4) ->
  Qle (Qabs (s * Qinv (Z.of_nat N # 1))) ((1 # 2) * (1 - rho)) ->
  Qle (abl9b2_dwb rho (s * Qinv (Z.of_nat N # 1))) (1 # 3) ->
  QleT' (Qabs (arctan_partial n0 (u + s) - arctan_partial n0 u
             - arctan_partial n0 (s * Qinv (1 + (u + s) * u))))
      (abl9b2_totbnd rho s N n0).
Proof.
  intros rho u s N n0 Hr0 Hr1 HN Hu Hus Hs Ht Hdwb.
  pose proof (abl9b2_tel rho u s N N n0 Hr0 Hr1 HN (Nat.le_refl N)
               Hu Hus Hs Ht Hdwb) as HT.
  assert (HzN : Qlt 0 (Z.of_nat N # 1)) by (unfold Qlt; simpl; lia).
  assert (Hnz : ~ (Z.of_nat N # 1 == 0))
    by (intro Hz; destruct (abl9b2_nz_of_pos (Z.of_nat N # 1) HzN Hz)).
  assert (HqsN : (u + qs N * (s * Qinv (Z.of_nat N # 1))) == (u + s)).
  { rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)). field. exact Hnz. }
  assert (HwN : ((u + qs N * (s * Qinv (Z.of_nat N # 1))) - u)
                * Qinv (1 + (u + qs N * (s * Qinv (Z.of_nat N # 1))) * u)
                == s * Qinv (1 + (u + s) * u)).
  { rewrite HqsN. ring. }
  assert (Hwf0 : abl9b2_wf u u == 0) by (unfold abl9b2_wf; ring).
  assert (Hz0 : arctan_partial n0 (abl9b2_wf u u) == 0).
  { apply (Qeq_trans (arctan_partial n0 (abl9b2_wf u u))
             (arctan_partial n0 0) 0).
    - exact (qeqT_imp_qeq _ _ (b5c_arctan_partial_wd n0 _ 0 Hwf0)).
    - apply qeqT_imp_qeq. apply abl9b2_ap_zero. }
  assert (Habsplit : Qabs (s * Qinv (Z.of_nat N # 1))
                     == Qabs s * Qinv (Z.of_nat N # 1)).
  { rewrite Qabs_Qmult.
    rewrite (Qabs_pos (Qinv (Z.of_nat N # 1))
               (Qlt_le_weak 0 (Qinv (Z.of_nat N # 1))
                  (Qinv_lt_0_compat (Z.of_nat N # 1) HzN))).
    reflexivity. }
  (* Hgap: the telescope gap expression equals the final gap expression *)
  (* (endpoint identity rewrites).                                      *)
  assert (Hgap : arctan_partial n0 (u + qs N * (s * Qinv (Z.of_nat N # 1)))
                 - arctan_partial n0 u
                 - (arctan_partial n0 (abl9b2_wf (u + qs N * (s * Qinv (Z.of_nat N # 1))) u)
                    - arctan_partial n0 (abl9b2_wf u u))
                 == arctan_partial n0 (u + s) - arctan_partial n0 u
                    - arctan_partial n0 (s * Qinv (1 + (u + s) * u))).
  { rewrite (qeqT_imp_qeq _ _
               (b5c_arctan_partial_wd n0
                  (u + qs N * (s * Qinv (Z.of_nat N # 1))) (u + s) HqsN)).
    rewrite (qeqT_imp_qeq _ _
               (b5c_arctan_partial_wd n0
                  (abl9b2_wf (u + qs N * (s * Qinv (Z.of_nat N # 1))) u)
                  (s * Qinv (1 + (u + s) * u)) HwN)).
    rewrite Hz0. ring. }
  apply (abl9b2_qle_transfer_l
           (Qabs (arctan_partial n0 (u + s) - arctan_partial n0 u
                  - arctan_partial n0 (s * Qinv (1 + (u + s) * u))))
           (Qabs (arctan_partial n0 (u + qs N * (s * Qinv (Z.of_nat N # 1)))
                  - arctan_partial n0 u
                  - (arctan_partial n0 (abl9b2_wf (u + qs N * (s * Qinv (Z.of_nat N # 1))) u)
                     - arctan_partial n0 (abl9b2_wf u u))))
           (abl9b2_totbnd rho s N n0)).
  - exact (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ (Qeq_sym _ _ Hgap))).
  - apply (Qle_trans _
             (qs N * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0)
             (abl9b2_totbnd rho s N n0)).
    + exact (QleT'_to_Qle _ _ HT).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
      unfold abl9b2_stepbnd, abl9b2_dwb, abl9b2_totbnd, abl9b2_k123.
      rewrite Habsplit.
      field.
      split.
      * assert (HDpos : Qlt 0 ((1 - rho) * (1 - rho)))
          by (apply (Qmult_lt_0_compat (1 - rho) (1 - rho));
              apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1).
        intros Hz. apply (Qlt_not_le 0 ((1 - rho) * (1 - rho)) HDpos).
        rewrite Hz. apply Qle_refl.
      * exact Hnz.
Defined.

(* C1e: budget close: under the share assumptions (the polynomial share *)
(* K123 * s^2 <= eps/6 * N and the two decay shares) the gap stays      *)
(* under eps; totbnd splits into the three shares                       *)
(* eps/6 + eps/4 + eps/4 = 2/3 * eps <= eps.                            *)
Lemma abl9b2_gap_eps : forall (rho u s : Q) (eps : Q) (N n0 : nat),
  Qlt 0 eps -> Qle 0 rho -> Qlt rho 1 -> (1 <= N)%nat ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho ->
  Qle (Qabs s) (1 # 4) ->
  Qle (Qabs (s * Qinv (Z.of_nat N # 1))) ((1 # 2) * (1 - rho)) ->
  Qle (abl9b2_dwb rho (s * Qinv (Z.of_nat N # 1))) (1 # 3) ->
  Qle (abl9b2_k123 rho * (Qabs s * Qabs s))
      ((1 # 6) * eps * (Z.of_nat N # 1)) ->
  Qle (q_pow rho (2 * Nat.succ n0)) eps ->
  Qle (q_pow (1 # 3) (2 * Nat.succ n0))
      ((1 # 2) * eps * ((1 - rho) * (1 - rho))) ->
  QleT' (Qabs (arctan_partial n0 (u + s) - arctan_partial n0 u
             - arctan_partial n0 (s * Qinv (1 + (u + s) * u)))) eps.
Proof.
  intros rho u s eps N n0 Heps Hr0 Hr1 HN Hu Hus Hs Ht Hdwb Hpoly HT2 HT4.
  apply Qle_to_QleT'.
  pose proof (abl9b2_gap_final rho u s N n0 Hr0 Hr1 HN Hu Hus Hs Ht Hdwb) as HG.
  assert (HzN : Qlt 0 (Z.of_nat N # 1)) by (unfold Qlt; simpl; lia).
  assert (Hq04 : Qle 0 (1 # 4)) by (unfold Qle; simpl; lia).
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1).
  assert (HDpos : Qlt 0 ((1 - rho) * (1 - rho)))
    by (apply (Qmult_lt_0_compat (1 - rho) (1 - rho)); exact H1mr).
  assert (HinvD0 : Qle 0 (Qinv ((1 - rho) * (1 - rho))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HDpos).
  assert (Hq03 : Qle 0 (1 # 3)) by (unfold Qle; simpl; lia).
  assert (HW0 : Qle 0 (q_pow (1 # 3) (2 * Nat.succ n0)))
    by (apply QleT'_to_Qle; apply q_pow_nonneg; apply Qle_to_QleT';
        apply Qlt_le_weak; unfold Qlt; simpl; lia).
  (* Share 1: the polynomial share (K123 * s^2 * inv(N#1) <= eps/6). *)
  assert (Hshare1 : Qle (abl9b2_k123 rho * (Qabs s * Qabs s)
                          * Qinv (Z.of_nat N # 1))
                        ((1 # 6) * eps)).
  { apply QleT'_to_Qle.
    exact (abl9b2_share (abl9b2_k123 rho * (Qabs s * Qabs s))
             ((1 # 6) * eps) (Z.of_nat N # 1) HzN Hpoly). }
  (* Share 2: |s| * rho^(2 * S n0) <= eps/4. *)
  assert (Hshare2 : Qle (Qabs s * q_pow rho (2 * Nat.succ n0))
                        ((1 # 4) * eps)).
  { apply (Qle_trans _ ((1 # 4) * q_pow rho (2 * Nat.succ n0)) _).
    - apply (Qmult_le_compat_r (Qabs s) (1 # 4)
               (q_pow rho (2 * Nat.succ n0)));
        [exact Hs | apply QleT'_to_Qle; apply q_pow_nonneg;
                    apply Qle_to_QleT'; exact Hr0].
    - apply QleT'_to_Qle.
      apply (b3_qmult_le_l (q_pow rho (2 * Nat.succ n0)) eps (1 # 4));
        [exact Hq04 | exact HT2]. }
  (* Share 3: 2 * |s| * invD * (1/3)^(2 * S n0) <= eps/4. *)
  assert (H2s : Qle (2 * Qabs s) (1 # 2)).
  { apply (Qle_trans _ (2 * (1 # 4)) _).
    - apply QleT'_to_Qle.
      apply (b3_qmult_le_l (Qabs s) (1 # 4) 2);
        [unfold Qle; simpl; lia | exact Hs].
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  assert (Hshare3 : Qle (2 * Qabs s * Qinv ((1 - rho) * (1 - rho))
                          * q_pow (1 # 3) (2 * Nat.succ n0))
                        ((1 # 4) * eps)).
  { apply (Qle_trans _
             ((1 # 2) * Qinv ((1 - rho) * (1 - rho))
              * q_pow (1 # 3) (2 * Nat.succ n0)) _).
    - apply (Qle_trans _
               (Qinv ((1 - rho) * (1 - rho))
                * q_pow (1 # 3) (2 * Nat.succ n0) * (2 * Qabs s))
               ((1 # 2) * Qinv ((1 - rho) * (1 - rho))
                * q_pow (1 # 3) (2 * Nat.succ n0))).
      + apply QleT'_to_Qle.
        apply (abl9b2_qle_transfer_l
                 (2 * Qabs s * Qinv ((1 - rho) * (1 - rho))
                  * q_pow (1 # 3) (2 * Nat.succ n0))
                 (Qinv ((1 - rho) * (1 - rho))
                  * q_pow (1 # 3) (2 * Nat.succ n0) * (2 * Qabs s))
                 (Qinv ((1 - rho) * (1 - rho))
                  * q_pow (1 # 3) (2 * Nat.succ n0) * (2 * Qabs s))).
        -- ring.
        -- apply Qle_refl.
      + apply (Qle_trans _
                 (Qinv ((1 - rho) * (1 - rho))
                  * q_pow (1 # 3) (2 * Nat.succ n0) * (1 # 2))
                 ((1 # 2) * Qinv ((1 - rho) * (1 - rho))
                  * q_pow (1 # 3) (2 * Nat.succ n0))).
        * apply QleT'_to_Qle.
          apply (b3_qmult_le_l (2 * Qabs s) (1 # 2)
                   (Qinv ((1 - rho) * (1 - rho))
                    * q_pow (1 # 3) (2 * Nat.succ n0))).
          ++ apply (Qmult_le_0_compat (Qinv ((1 - rho) * (1 - rho)))
                      (q_pow (1 # 3) (2 * Nat.succ n0)));
             [exact HinvD0 | exact HW0].
          ++ exact H2s.
        * apply QleT'_to_Qle.
          apply (abl9b2_qle_transfer_l
                   (Qinv ((1 - rho) * (1 - rho))
                    * q_pow (1 # 3) (2 * Nat.succ n0) * (1 # 2))
                   ((1 # 2) * Qinv ((1 - rho) * (1 - rho))
                    * q_pow (1 # 3) (2 * Nat.succ n0))
                   ((1 # 2) * Qinv ((1 - rho) * (1 - rho))
                    * q_pow (1 # 3) (2 * Nat.succ n0))).
          -- ring.
          -- apply Qle_refl.
    - apply (Qle_trans _
               ((1 # 2) * Qinv ((1 - rho) * (1 - rho))
                * ((1 # 2) * eps * ((1 - rho) * (1 - rho)))) _).
      + apply QleT'_to_Qle.
        apply (b3_qmult_le_l (q_pow (1 # 3) (2 * Nat.succ n0))
                 ((1 # 2) * eps * ((1 - rho) * (1 - rho)))
                 ((1 # 2) * Qinv ((1 - rho) * (1 - rho)))).
        ++ apply (Qmult_le_0_compat (1 # 2)
                    (Qinv ((1 - rho) * (1 - rho))));
           [unfold Qle; simpl; lia | exact HinvD0].
        ++ exact HT4.
      + assert (Hq : ((1 # 2) * Qinv ((1 - rho) * (1 - rho)))
                       * ((1 # 2) * eps * ((1 - rho) * (1 - rho)))
                       == ((1 # 4) * eps)).
        { field. intros Hz. apply (Qlt_not_le 0 ((1 - rho) * (1 - rho))
                                    HDpos).
          rewrite Hz. apply Qle_refl. }
        apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hq. }
  apply (Qle_trans _ ((2 # 3) * eps) eps).
  - apply (Qle_trans _
             (((1 # 6) * eps) + (((1 # 4) * eps) + ((1 # 4) * eps))) _).
    + apply (Qle_trans _ (abl9b2_totbnd rho s N n0) _).
      * exact (QleT'_to_Qle _ _ HG).
      * apply QleT'_to_Qle.
        apply (abl9b2_qle_transfer_l (abl9b2_totbnd rho s N n0)
                   ((abl9b2_k123 rho * (Qabs s * Qabs s)
                     * Qinv (Z.of_nat N # 1))
                    + (Qabs s * q_pow rho (2 * Nat.succ n0)
                       + (2 * Qabs s * Qinv ((1 - rho) * (1 - rho))
                          * q_pow (1 # 3) (2 * Nat.succ n0))))
                   (((1 # 6) * eps) + (((1 # 4) * eps) + ((1 # 4) * eps)))).
        -- unfold abl9b2_totbnd. ring.
        -- apply (Qplus_le_compat _ ((1 # 6) * eps) _
                    (((1 # 4) * eps) + ((1 # 4) * eps))).
           ++ exact Hshare1.
           ++ apply (Qplus_le_compat _ ((1 # 4) * eps) _ ((1 # 4) * eps)).
              ** exact Hshare2.
              ** exact Hshare3.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply (Qle_trans _ (1 * eps) eps).
    + apply (Qmult_le_compat_r (2 # 3) 1 eps);
        [unfold Qle; simpl; lia | apply Qlt_le_weak; exact Heps].
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.
