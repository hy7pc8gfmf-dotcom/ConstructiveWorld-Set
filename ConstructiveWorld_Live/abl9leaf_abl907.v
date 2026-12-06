(* ========================================================================= *)
(* Module   : abl9leaf_abl907                                                *)
(* Mission. Scaled interior pointwise budget for a single coordinate (u, x): *)
(*   under the three Nc constraints and the two decay hypotheses, the gap    *)
(*   |A_n0(u+x) - A_n0(u) - A_n0(x*inv(1+(u+x)u))| is at most eps/2. This    *)
(*   closes the abl9b2_gap_eps instance at rho := k, eps := eps/2.           *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,             *)
(*   S10_KVQuantTrig, S11_TP3B5, and the preceding modules abl9leaf_abl903,  *)
(*   abl9leaf_abl905, abl9leaf_abl906.                                       *)
(* References. Section C1f of the atan-difference A2 source module.          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <dir> ""            *)
(*   abl9leaf_abl907.v                                                       *)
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
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
Require Import abl9leaf_abl903.
Require Import abl9leaf_abl905.
Require Import abl9leaf_abl906.

(* Section C1f: scaled interior pointwise budget. Under the three Nc *)
(* constraints and the two decay hypotheses, the single-coordinate (u, x) *)
(* gap is at most eps/2; this closes the abl9b2_gap_eps instance at *)
(* rho := k and eps := eps/2. *)
Lemma abl9b2_scaled_point_bnd : forall (k : Q) (Nc n0 : nat) (u x eps : Q),
  QltT 0 eps -> QltT 0 k -> QltT k 1 -> (1 <= Nc)%nat ->
  QleT' (Qabs x) (1 # 4) ->
  QleT' (Qabs u) k -> QleT' (Qabs (u + x)) k ->
  QleT' ((1 # 2) * Qinv (1 - k)) (Z.of_nat Nc # 1) ->
  QleT' ((3 # 2) * Qinv ((1 - k) * (1 - k))) (Z.of_nat Nc # 1) ->
  QleT' (abl9b2_k123 k * ((1 # 4) * (1 # 4)))
      (((1 # 12) * eps) * (Z.of_nat Nc # 1)) ->
  QleT' (q_pow k (2 * Nat.succ n0)) ((1 # 2) * eps) ->
  QleT' (q_pow (1 # 3) (2 * Nat.succ n0))
      ((1 # 4) * eps * ((1 - k) * (1 - k))) ->
  QleT' (Qabs (arctan_partial n0 (u + x) - arctan_partial n0 u
             - arctan_partial n0 (x * Qinv (1 + (u + x) * u))))
      ((1 # 2) * eps).
Proof.
  intros k Nc n0 u x eps Heps Hk0 Hk1 HNc Hx Hu Hux H12 H32 Hpoly HT2 HT4.
  (* The Set-face hypotheses are mirrored into Prop scaffolding for the *)
  (* corridor arithmetic; the Set faces stay in scope for the exit. *)
  assert (HepsP : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hk0P : Qlt 0 k) by (apply QltT_to_Qlt; exact Hk0).
  assert (Hk1P : Qlt k 1) by (apply QltT_to_Qlt; exact Hk1).
  assert (HxP : Qle (Qabs x) (1 # 4)) by (apply QleT'_to_Qle; exact Hx).
  assert (HuP : Qle (Qabs u) k) by (apply QleT'_to_Qle; exact Hu).
  assert (HuxP : Qle (Qabs (u + x)) k) by (apply QleT'_to_Qle; exact Hux).
  assert (H12P : Qle ((1 # 2) * Qinv (1 - k)) (Z.of_nat Nc # 1))
    by (apply QleT'_to_Qle; exact H12).
  assert (H32P : Qle ((3 # 2) * Qinv ((1 - k) * (1 - k))) (Z.of_nat Nc # 1))
    by (apply QleT'_to_Qle; exact H32).
  assert (HpolyP : Qle (abl9b2_k123 k * ((1 # 4) * (1 # 4)))
                       (((1 # 12) * eps) * (Z.of_nat Nc # 1)))
    by (apply QleT'_to_Qle; exact Hpoly).
  assert (HT2P : Qle (q_pow k (2 * Nat.succ n0)) ((1 # 2) * eps))
    by (apply QleT'_to_Qle; exact HT2).
  assert (HT4P : Qle (q_pow (1 # 3) (2 * Nat.succ n0))
                      ((1 # 4) * eps * ((1 - k) * (1 - k))))
    by (apply QleT'_to_Qle; exact HT4).
  assert (Hk0le : Qle 0 k) by (apply Qlt_le_weak; exact Hk0P).
  assert (H1mk : Qlt 0 (1 - k))
    by (apply (proj1 (Qlt_minus_iff k 1)); exact Hk1P).
  assert (HDk : Qlt 0 ((1 - k) * (1 - k)))
    by (apply (Qmult_lt_0_compat (1 - k) (1 - k)); exact H1mk).
  assert (HinvDk0 : Qle 0 (Qinv ((1 - k) * (1 - k))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HDk).
  assert (HzNc : Qlt 0 (Z.of_nat Nc # 1)) by (unfold Qlt; simpl; lia).
  assert (HinvNc0 : Qle 0 (Qinv (Z.of_nat Nc # 1)))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HzNc).
  assert (HnzNc : ~ (Z.of_nat Nc # 1 == 0))
    by (intros Hz; destruct (abl9b2_nz_of_pos (Z.of_nat Nc # 1) HzNc Hz)).
  assert (Hnz1mk : ~ (1 - k == 0))
    by (intros Hz; destruct (abl9b2_nz_of_pos (1 - k) H1mk Hz)).
  assert (HnzDk : ~ ((1 - k) * (1 - k) == 0))
    by (intros Hz; destruct (abl9b2_nz_of_pos ((1 - k) * (1 - k)) HDk Hz)).
  (* Set-face discharge: Qeq implies Qle through the S02 bridge kit. *)
  assert (Hqeqle : forall a b : Q, a == b -> Qle a b).
  { intros a b Hab. apply QleT'_to_Qle. apply qeq_imp_qle.
    apply qeq_imp_qeqT. exact Hab. }
  (* Section 1: constraint one, (1/2) <= Nc * (1-k), from H12 scaled by *)
  (* (1-k) plus inverse normalization. *)
  assert (HQ1 : Qle ((1 # 2) * Qinv (1 - k) * (1 - k))
                    ((Z.of_nat Nc # 1) * (1 - k))).
  { apply (Qmult_le_compat_r ((1 # 2) * Qinv (1 - k)) ((Z.of_nat Nc # 1)) (1 - k)).
    - exact H12P.
    - apply Qlt_le_weak. exact H1mk. }
  assert (HQ1e : ((1 # 2) * Qinv (1 - k) * (1 - k)) == (1 # 2)).
  { field. exact Hnz1mk. }
  assert (HQ2 : Qle (1 # 2) ((Z.of_nat Nc # 1) * (1 - k))).
  { apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l (1 # 2)
               ((1 # 2) * Qinv (1 - k) * (1 - k))
               ((Z.of_nat Nc # 1) * (1 - k))).
    - apply Qeq_sym. exact HQ1e.
    - exact HQ1. }
  assert (HQ3 : Qle (1 # 4) (((1 # 2) * (1 - k)) * (Z.of_nat Nc # 1))).
  { apply (Qle_trans _ ((1 # 2) * ((Z.of_nat Nc # 1) * (1 - k))) _).
    - apply (Qle_trans (1 # 4) ((1 # 2) * (1 # 2))
               ((1 # 2) * ((Z.of_nat Nc # 1) * (1 - k)))).
      + apply Hqeqle. ring.
      + apply QleT'_to_Qle.
        apply (b3_qmult_le_l (1 # 2) ((Z.of_nat Nc # 1) * (1 - k)) (1 # 2)).
        * unfold Qle. simpl. lia.
        * exact HQ2.
    - apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l
                 ((1 # 2) * ((Z.of_nat Nc # 1) * (1 - k)))
                 (((1 # 2) * (1 - k)) * (Z.of_nat Nc # 1))
                 (((1 # 2) * (1 - k)) * (Z.of_nat Nc # 1))).
      + ring.
      + apply Qle_refl. }
  (* Section 2: constraint two, (3/2) <= Nc * Dk, from H32 scaled by Dk *)
  (* plus inverse normalization. *)
  assert (HQ4 : Qle ((3 # 2) * Qinv ((1 - k) * (1 - k)) * ((1 - k) * (1 - k)))
                    ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))).
  { apply (Qmult_le_compat_r ((3 # 2) * Qinv ((1 - k) * (1 - k))) ((Z.of_nat Nc # 1)) ((1 - k) * (1 - k))).
    - exact H32P.
    - apply Qlt_le_weak. exact HDk. }
  assert (HQ4e : ((3 # 2) * Qinv ((1 - k) * (1 - k)) * ((1 - k) * (1 - k)))
                 == (3 # 2)).
  { field. exact Hnz1mk. }
  assert (HQ5 : Qle (3 # 2) ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))).
  { apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l (3 # 2)
               ((3 # 2) * Qinv ((1 - k) * (1 - k)) * ((1 - k) * (1 - k)))
               ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))).
    - apply Qeq_sym. exact HQ4e.
    - exact HQ4. }
  (* Section 3: the three Nc slots of the gap_eps instance. *)
  assert (Hslot1 : forall x0 : Q, Qle (Qabs x0) (1 # 4) ->
    Qle (Qabs (x0 * Qinv (Z.of_nat Nc # 1))) ((1 # 2) * (1 - k))).
  { intros x0 Hx0.
    assert (Habsp : Qabs (x0 * Qinv (Z.of_nat Nc # 1))
                    == Qabs x0 * Qinv (Z.of_nat Nc # 1)).
    { rewrite Qabs_Qmult.
      rewrite (Qabs_pos (Qinv (Z.of_nat Nc # 1)) HinvNc0). reflexivity. }
    apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l
               (Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
               (Qabs x0 * Qinv (Z.of_nat Nc # 1))
               ((1 # 2) * (1 - k))).
    - exact Habsp.
    - apply (Qle_trans _ ((1 # 4) * Qinv (Z.of_nat Nc # 1)) _).
      + apply (Qmult_le_compat_r (Qabs x0) (1 # 4)
                 (Qinv (Z.of_nat Nc # 1))); [exact Hx0 | exact HinvNc0].
      + apply QleT'_to_Qle.
        exact (abl9b2_share (1 # 4) ((1 # 2) * (1 - k))
                 (Z.of_nat Nc # 1) HzNc HQ3). }
  assert (Hslot2 : forall x0 : Q, Qle (Qabs x0) (1 # 4) ->
    Qle (abl9b2_dwb k (x0 * Qinv (Z.of_nat Nc # 1))) (1 # 3)).
  { intros x0 Hx0.
    assert (Habsp : Qabs (x0 * Qinv (Z.of_nat Nc # 1))
                    == Qabs x0 * Qinv (Z.of_nat Nc # 1)).
    { rewrite Qabs_Qmult.
      rewrite (Qabs_pos (Qinv (Z.of_nat Nc # 1)) HinvNc0). reflexivity. }
    assert (Hx0r : Qle (Qabs x0 * Qinv (Z.of_nat Nc # 1))
                       ((1 # 4) * Qinv (Z.of_nat Nc # 1))).
    { apply (Qmult_le_compat_r (Qabs x0) (1 # 4) (Qinv (Z.of_nat Nc # 1)));
        [exact Hx0 | exact HinvNc0]. }
    assert (H2t : Qle (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
                       ((1 # 2) * Qinv (Z.of_nat Nc # 1))).
    { apply (Qle_trans _ (2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1))) _).
      - apply QleT'_to_Qle.
        apply (abl9b2_qle_transfer_l
                   (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
                   (2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1)))
                   (2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1)))).
        + assert (H2ab : (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1))
                          == 2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1)))%Q).
          { rewrite Habsp. reflexivity. }
          exact H2ab.
        + apply Qle_refl.
      - apply (Qle_trans _ (2 * ((1 # 4) * Qinv (Z.of_nat Nc # 1))) _).
        + apply QleT'_to_Qle.
          apply (b3_qmult_le_l (Qabs x0 * Qinv (Z.of_nat Nc # 1))
                   ((1 # 4) * Qinv (Z.of_nat Nc # 1)) 2).
          * unfold Qle. simpl. lia.
          * exact Hx0r.
        + apply Hqeqle. ring. }
    unfold abl9b2_dwb.
    apply (Qle_trans _ ((1 # 2) * Qinv (Z.of_nat Nc # 1)
                          * Qinv ((1 - k) * (1 - k)))
                       (1 # 3)).
      + apply (Qmult_le_compat_r (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
                 ((1 # 2) * Qinv (Z.of_nat Nc # 1))
                 (Qinv ((1 - k) * (1 - k)))).
        * exact H2t.
        * exact HinvDk0.
      + apply (Qle_trans _
                 (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                   * Qinv ((1 - k) * (1 - k)))
                  * (3 # 2))
                 (1 # 3)).
        * apply Hqeqle.
          assert (Hf3 : ((1 # 2) * Qinv (Z.of_nat Nc # 1)
                          * Qinv ((1 - k) * (1 - k)))
                         == (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                              * Qinv ((1 - k) * (1 - k)))
                             * (3 # 2))).
          { field. split; [exact Hnz1mk | exact HnzNc]. }
          exact Hf3.
        * apply (Qle_trans _
                   (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                     * Qinv ((1 - k) * (1 - k)))
                    * ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k))))
                   (1 # 3)).
          -- apply QleT'_to_Qle.
             apply (b3_qmult_le_l (3 # 2)
                       ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))
                       ((1 # 3) * Qinv (Z.of_nat Nc # 1)
                        * Qinv ((1 - k) * (1 - k)))).
             ++ apply (Qmult_le_0_compat
                         ((1 # 3) * Qinv (Z.of_nat Nc # 1))
                         (Qinv ((1 - k) * (1 - k)))).
                ** apply (Qmult_le_0_compat (1 # 3)
                            (Qinv (Z.of_nat Nc # 1)));
                   [unfold Qle; simpl; lia | exact HinvNc0].
                ** exact HinvDk0.
             ++ exact HQ5.
          -- apply Hqeqle.
             assert (Hf4 : (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                             * Qinv ((1 - k) * (1 - k)))
                            * ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k))))
                           == (1 # 3)).
             { field. split; [exact Hnz1mk | exact HnzNc]. }
             exact Hf4. }
  assert (Hb2 : Qlt 0 ((1 # 2) * (1 + k))).
  { apply (Qmult_lt_0_compat (1 # 2) (1 + k)).
    - unfold Qlt. simpl. lia.
    - apply (Qlt_le_trans 0 1 (1 + k)).
      + unfold Qlt. simpl. lia.
      + apply (Qplus_le_compat 1 1 0 k); [apply Qle_refl | exact Hk0le]. }
  assert (Hc2 : Qlt ((1 # 2) * (1 + k)) 1).
  { apply (Qlt_le_trans ((1 # 2) * (1 + k)) ((1 # 2) * (1 + 1)) 1).
    - rewrite (Qmult_comm (1 # 2) (1 + k)). rewrite (Qmult_comm (1 # 2) (1 + 1)).
      apply (Qmult_lt_compat_r (1 + k) (1 + 1) (1 # 2)).
      + unfold Qlt. simpl. lia.
      + apply (proj2 (Qplus_lt_r k 1 1)). exact Hk1P.
    - unfold Qle. simpl. lia. }
  assert (Hk123_0 : Qle 0 (abl9b2_k123 k)).
  { unfold abl9b2_k123.
    apply (Qplus_le_compat 0
             (b3rr_C2 ((1 # 2) * (1 + k)) + Qinv (1 - k)) 0
             (4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
              * Qinv ((1 - k) * (1 - k)) * Qinv ((1 - k) * (1 - k)))).
    - apply (Qplus_le_compat 0 (b3rr_C2 ((1 # 2) * (1 + k))) 0
               (Qinv (1 - k))).
      + apply QleT'_to_Qle. apply b3rr_C2_0.
        * apply Qlt_le_weak. exact Hb2.
        * exact Hc2.
      + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact H1mk.
    - apply (Qmult_le_0_compat
                (4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
                 * Qinv ((1 - k) * (1 - k)))
                (Qinv ((1 - k) * (1 - k)))).
      + apply (Qmult_le_0_compat
                  (4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3))))
                  (Qinv ((1 - k) * (1 - k)))).
        * apply (Qmult_le_0_compat 4 (b3rr_C2 ((1 # 2) * (1 + (1 # 3))))).
          -- unfold Qle. simpl. lia.
          -- apply QleT'_to_Qle. apply b3rr_C2_0.
             ** unfold Qle. simpl. lia.
             ** unfold Qlt. simpl. lia.
        * exact HinvDk0.
      + exact HinvDk0. }
  assert (Hslot3 : Qle (abl9b2_k123 k * (Qabs x * Qabs x))
                       (((1 # 6) * ((1 # 2) * eps)) * (Z.of_nat Nc # 1))).
  { apply (Qle_trans _ (abl9b2_k123 k * ((1 # 4) * (1 # 4))) _).
    - apply (Qmult_le_compat_nonneg (abl9b2_k123 k) (abl9b2_k123 k)
               (Qabs x * Qabs x) ((1 # 4) * (1 # 4))).
      + split; [exact Hk123_0 | apply Qle_refl].
      + split.
        * apply (Qmult_le_0_compat (Qabs x) (Qabs x));
            [apply Qabs_nonneg | apply Qabs_nonneg].
        * apply (Qmult_le_compat_nonneg (Qabs x) (1 # 4) (Qabs x) (1 # 4)).
          ++ split; [apply Qabs_nonneg | exact HxP].
          ++ split; [apply Qabs_nonneg | exact HxP].
    - apply (Qle_trans _ (((1 # 12) * eps) * (Z.of_nat Nc # 1)) _).
      + exact HpolyP.
      + apply Hqeqle. ring. }
  assert (Ht4t : (q_pow (1 # 3) (2 * Nat.succ n0)
                  <= ((1 # 2) * ((1 # 2) * eps)) * ((1 - k) * (1 - k)))%Q).
  { apply (Qle_trans _ ((1 # 4) * eps * ((1 - k) * (1 - k))) _).
    - exact HT4P.
    - apply Hqeqle. ring. }
  assert (Hhep : Qlt 0 ((1 # 2) * eps)).
  { apply (Qmult_lt_0_compat (1 # 2) eps).
    - unfold Qlt. simpl. lia.
    - exact HepsP. }
  (* Exit: the canonical gap_eps takes Prop-face order premises; the *)
  (* Prop mirrors assembled above feed it and its QleT' conclusion  *)
  (* matches the goal at eps := eps/2. *)
  exact (abl9b2_gap_eps k u x ((1 # 2) * eps) Nc n0
           Hhep Hk0le Hk1P HNc HuP HuxP HxP
           (Hslot1 x HxP)
           (Hslot2 x HxP)
           Hslot3
           HT2P
           Ht4t).
Defined.
