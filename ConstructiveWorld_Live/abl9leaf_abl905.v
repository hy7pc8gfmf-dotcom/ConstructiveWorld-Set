(* ========================================================================= *)
(* Module   : abl9leaf_abl905                                                *)
(* Mission. Section C1 main telescope of the A2 arctan difference identity:  *)
(*   the arctan term and the partial sum vanish at the zero point            *)
(*   (abl9b2_at_zero, abl9b2_ap_zero), the positive-factor division          *)
(*   conversion abl9b2_share, and the K-step corridor telescope abl9b2_tel:  *)
(*   along the equal-step N subdivision with step t = s/N the projected      *)
(*   gap |A_n0(u_K) - A_n0(u) - (A_n0(w_K) - A_n0(w_0))| stays under         *)
(*   qs K times the single-step band abl9b2_stepbnd, by induction on K       *)
(*   with the single-step chain abl9b2_step_chain and the walk-node bounds   *)
(*   abl9b2_uk_bnd / abl9b2_wk_bnd / abl9b2_winc_bnd.                        *)
(* Dependencies. S01_BaseRing through S11_TP3B5 (frozen base chain),         *)
(*   abl_arctan_diff_20 (abl9_Qabs_wd), abl_arctan_diff_41 (qs); earlier     *)
(*   leaves abl9leaf_abl901, abl9leaf_abl903, abl9leaf_abl904; Stdlib        *)
(*   QArith, Arith, List, Bool, Setoid, Morphisms, Lia, Qminmax,             *)
(*   GenericMinMax, Qfield, ZArith, Extraction.                              *)
(* References. abl9_atan_diff_a2_56.v Section C1 statement face (source      *)
(*   lines 700-858); single-step band shape per the phistep machine of       *)
(*   abl9b_rho_chain_53; corridor node bounds of abl9leaf_abl903 and         *)
(*   abl9leaf_abl901.                                                        *)
(* Constructivity. The order conclusions live in Set through the decidable   *)
(*   QleT' face and the zero-point equalities through the QeqT face (Id of   *)
(*   the boolean comparison); argument faces keep the source Prop form as    *)
(*   the certified precedent shape; proof bodies keep Prop scaffolding only  *)
(*   at intermediate steps and return to the Set face through the S02        *)
(*   bridges; every item ends Defined; zero axioms, zero admits, no          *)
(*   classical extensions.                                                   *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   -Q <leaf vo dir> "" abl9leaf_abl905.v (earlier leaves resolve via -Q).  *)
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
Require Import abl9leaf_abl901.
Require Import abl9leaf_abl903.
Require Import abl9leaf_abl904.
Require Import abl_arctan_diff_41.

(* Section C1 main piece: the equal-step N subdivision corridor telescope;
   the main formula Q gap term stays under N times the step band B. *)

(* C1a: the arctan term and the partial sum vanish at the zero point
   (corridor end term w 0 = 0 simplification site). *)
Lemma abl9b2_at_zero : forall k : nat, QeqT (arctan_term k 0) 0.
Proof.
  intros k.
  apply qeq_imp_qeqT.
  unfold arctan_term, Qdiv.
  assert (Hp : q_pow 0 (2 * k + 1) == 0).
  { replace (2 * k + 1)%nat with (Datatypes.S (2 * k)) by lia.
    cbn [q_pow]. ring. }
  rewrite Hp. ring.
Defined.

Lemma abl9b2_ap_zero : forall n : nat, QeqT (arctan_partial n 0) 0.
Proof.
  induction n as [| m IH].
  - cbn [arctan_partial]. apply qeq_imp_qeqT. apply qeqT_imp_qeq.
    apply abl9b2_at_zero.
  - cbn [arctan_partial]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (abl9b2_at_zero (Datatypes.S m))).
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* C1b: positive factor division conversion (corridor constraint
   (N#1) * c >= threshold implies threshold * inv(N#1) <= c). *)
Lemma abl9b2_share : forall A B Y : Q,
  Qlt 0 Y -> Qle A (B * Y) -> QleT' (A * Qinv Y) B.
Proof.
  intros A B Y Hy Hab.
  apply Qle_to_QleT'.
  apply (Qle_trans (A * Qinv Y) (Qinv Y * (B * Y)) B).
  - apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l (A * Qinv Y) (Qinv Y * A) (Qinv Y * (B * Y))).
    + ring.
    + apply QleT'_to_Qle.
      apply (b3_qmult_le_l A (B * Y) (Qinv Y)).
      * apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hy.
      * exact Hab.
  - assert (Hnz : ~ (Y == 0))
      by (intro Hz; destruct (abl9b2_nz_of_pos Y Hy Hz)).
    apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
    rewrite (Qmult_comm (Qinv Y) (B * Y)). rewrite <- Qmult_assoc.
    rewrite (Qmult_inv_r Y Hnz). apply (Qmult_1_r B).
Defined.

(* C1c: the K-step corridor telescope (main piece): the single-step chain
   closes along the equal-step subdivision by induction, so the gap
   |A_n0(u_K) - A_n0(u) - (A_n0(w_K) - A_n0(w_0))| stays under qs K times
   the step band B; the induction step is the ring split into gap at K plus
   the single step, the triangle inequality, and a direct match of the
   single-step chain, in two stages. *)
Lemma abl9b2_tel : forall (rho u s : Q) (N K n0 : nat),
  Qle 0 rho -> Qlt rho 1 ->
  (1 <= N)%nat -> (K <= N)%nat ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho ->
  Qle (Qabs s) (1 # 4) ->
  Qle (Qabs (s * Qinv (Z.of_nat N # 1))) ((1 # 2) * (1 - rho)) ->
  Qle (abl9b2_dwb rho (s * Qinv (Z.of_nat N # 1))) (1 # 3) ->
  QleT' (Qabs (arctan_partial n0 (u + qs K * (s * Qinv (Z.of_nat N # 1)))
             - arctan_partial n0 u
             - (arctan_partial n0 (abl9b2_wf (u + qs K * (s * Qinv (Z.of_nat N # 1))) u)
                - arctan_partial n0 (abl9b2_wf u u))))
      (qs K * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0).
Proof.
  intros rho u s N K n0 Hr0 Hr1 HN HKN Hu Hus Hs Ht Hdwb.
  induction K as [| K IH].
  - (* K = 0: the gap is identically zero (u_0 = u, w_0 = wf u u = 0). *)
    apply (abl9b2_qle_transfer_l
             (Qabs (arctan_partial n0 (u + qs 0 * (s * Qinv (Z.of_nat N # 1)))
                    - arctan_partial n0 u
                    - (arctan_partial n0 (abl9b2_wf (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u)
                       - arctan_partial n0 (abl9b2_wf u u))))
             0 (qs 0 * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0)).
    + assert (Hu0 : (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) == u)
        by (cbn [qs]; ring).
      assert (Hw0 : abl9b2_wf (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u
                    == abl9b2_wf u u).
      { unfold abl9b2_wf. cbn [qs]. ring. }
      rewrite (qeqT_imp_qeq _ _ (b5c_arctan_partial_wd n0
                 (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u Hu0)).
      rewrite (qeqT_imp_qeq _ _ (b5c_arctan_partial_wd n0
                 (abl9b2_wf (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u)
                 (abl9b2_wf u u) Hw0)).
      transitivity (Qabs 0%Q).
      * assert (HX0 : (arctan_partial n0 u - arctan_partial n0 u
                       - (arctan_partial n0 (abl9b2_wf u u)
                          - arctan_partial n0 (abl9b2_wf u u))) == 0) by ring.
        exact (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ HX0)).
      * reflexivity.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      cbn [qs]. ring.
  - (* S K: gap at S K equals gap at K plus the step (ring split), then the
       triangle inequality and the single-step chain. *)
    assert (HKN' : (K <= N)%nat) by lia.
    pose proof (IH HKN') as IHK.
    assert (HuK : ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                   + (s * Qinv (Z.of_nat N # 1)))
                  == u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1))).
    { cbn [qs]. ring. }
    pose proof (abl9b2_uk_bnd rho u s N K HN HKN' Hu Hus) as Huk.
    pose proof (abl9b2_uk_bnd rho u s N (Datatypes.S K) HN HKN Hu Hus) as Huk1.
    pose proof (abl9b2_wk_bnd rho u s N K HN HKN' Hu Hus Hr1 Hs) as Hwk.
    pose proof (abl9b2_wk_bnd rho u s N (Datatypes.S K) HN HKN Hu Hus Hr1 Hs)
      as Hwk1.
    assert (Huk1t : Qle (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                               + (s * Qinv (Z.of_nat N # 1)))) rho).
    { apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l
               (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                      + (s * Qinv (Z.of_nat N # 1))))
               (Qabs (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)))) rho).
      - exact (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ HuK)).
      - exact (QleT'_to_Qle _ _ Huk1). }
    assert (Hv1 : Qle (Qabs u) 1)
      by exact (Qle_trans (Qabs u) rho 1 Hu (Qlt_le_weak rho 1 Hr1)).
    assert (Hwk1t : Qle (Qabs (((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                + (s * Qinv (Z.of_nat N # 1)) - u)
                         * Qinv (1 + ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                      + (s * Qinv (Z.of_nat N # 1))) * u)))
                  (1 # 3)).
    { apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l
               (Qabs (((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                       + (s * Qinv (Z.of_nat N # 1)) - u)
                * Qinv (1 + ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                             + (s * Qinv (Z.of_nat N # 1))) * u)))
               (Qabs ((u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)) - u)
                * Qinv (1 + (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1))) * u)))
               (1 # 3)).
      - assert (Hxy : (((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                        + (s * Qinv (Z.of_nat N # 1)) - u)
                 * Qinv (1 + ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                              + (s * Qinv (Z.of_nat N # 1))) * u))
                == ((u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)) - u)
                 * Qinv (1 + (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1))) * u))).
        { rewrite <- HuK. ring. }
        exact (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ Hxy)).
      - exact (QleT'_to_Qle _ _ Hwk1). }
    pose proof (abl9b2_winc_bnd rho
                 (u + qs K * (s * Qinv (Z.of_nat N # 1)))
                 (s * Qinv (Z.of_nat N # 1)) u Hr0 Hr1
                 (QleT'_to_Qle _ _ Huk) Huk1t Hv1) as Hwin.
    pose proof (abl9b2_step_chain rho
                 (u + qs K * (s * Qinv (Z.of_nat N # 1))) u
                 (s * Qinv (Z.of_nat N # 1)) n0
                 Hr0 Hr1 (QleT'_to_Qle _ _ Huk) Huk1t Ht Hv1
                 (QleT'_to_Qle _ _ Hwk) Hwk1t (QleT'_to_Qle _ _ Hwin) Hdwb)
      as Hstep.
    (* Main chain: |gap at S K| <= |gap at K| + |step| <= qs (S K) times the
       band; first unfold wf and remember the nine atoms (in *, so the main
       goal, IHK and Hstep atomize together), then close with small ring and
       Qabs_triangle steps. *)
    apply Qle_to_QleT'.
    unfold abl9b2_wf in *.
    remember (arctan_partial n0 (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)))) as aSK in *.
    remember (arctan_partial n0 ((u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)) - u)
                           * Qinv (1 + (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1))) * u))) as wSK in *.
    remember (arctan_partial n0 u) as au in *.
    remember (arctan_partial n0 ((u - u) * Qinv (1 + u * u))) as aw0 in *.
    remember (arctan_partial n0 (u + qs K * (s * Qinv (Z.of_nat N # 1)))) as auK in *.
    remember (arctan_partial n0 ((u + qs K * (s * Qinv (Z.of_nat N # 1)) - u)
                           * Qinv (1 + (u + qs K * (s * Qinv (Z.of_nat N # 1))) * u))) as pwK in *.
    remember (arctan_partial n0 ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                 + (s * Qinv (Z.of_nat N # 1)))) as auKt in *.
    remember (arctan_partial n0 (((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                  + (s * Qinv (Z.of_nat N # 1)) - u)
                           * Qinv (1 + ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                        + (s * Qinv (Z.of_nat N # 1))) * u))) as pwKt in *.
    assert (Hgq : aSK == auKt).
    { rewrite HeqaSK. rewrite HeqauKt. rewrite <- HuK. ring. }
    assert (Hwq : wSK == pwKt).
    { rewrite HeqwSK. rewrite HeqpwKt. rewrite <- HuK. ring. }
    rewrite Hgq. rewrite Hwq.
    apply (Qle_trans _ (Qabs (auK - au - (pwK - aw0))
                         + Qabs (auKt - auK - (pwKt - pwK)))
             (qs (Datatypes.S K) * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0)).
    * apply (Qle_trans _
               (Qabs (auK - au - (pwK - aw0) + (auKt - auK - (pwKt - pwK))))
               (Qabs (auK - au - (pwK - aw0))
                + Qabs (auKt - auK - (pwKt - pwK)))).
      -- apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. ring.
      -- apply Qabs_triangle.
    * apply (Qle_trans _
               (qs K * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0
                + abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0) _).
      -- apply Qplus_le_compat;
           [apply QleT'_to_Qle; exact IHK | exact Hstep].
      -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
         cbn [qs]. ring.
Defined.
