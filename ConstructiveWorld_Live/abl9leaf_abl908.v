(* ========================================================================= *)
(* Module   : abl9leaf_abl908                                                *)
(* Mission. Uniform convergence of the scaled-pair arctangent gap: for a     *)
(*   corridor pair y, hh whose pointwise sizes stay within some k < 1, the   *)
(*   partial arctangent increment gap abl9_atan_diff_gap_pt becomes          *)
(*   uniformly small, with an explicit bound N depending on eps.             *)
(* Dependencies. S01_BaseRing through S11_TP3B5, abl_arctan_diff_20,         *)
(*   abl9b_skeleton_30, abl9b_rho_chain_53, Stdlib QArith/Lia/Extraction,    *)
(*   and the earlier leaves abl9leaf_abl902, abl9leaf_abl903,                *)
(*   abl9leaf_abl906, abl9leaf_abl907.                                       *)
(* References. Source module abl9_atan_diff_a2_56.v, cluster C2              *)
(*   (scaled-pair gap uniform convergence); statements preserved verbatim.   *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   abl9leaf_abl908.v                                                       *)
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
Require Import abl9b_skeleton_30.
Require Import abl9b_rho_chain_53.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
Require Import abl9leaf_abl902.
Require Import abl9leaf_abl903.
Require Import abl9leaf_abl906.
Require Import abl9leaf_abl907.

(* Section C2: uniform convergence certificate for the scaled-pair gap.
   Interior corridor plus pointwise budget instantiated at coordinate n:
   for n >= N0 the value |gap_pt n| drops below eps. *)
Lemma abl9b2_scaled_gap_conv : forall (y hh : Real) (k : Q) (N4 : nat)
  (Hy : forall n : nat, QleT' (Qabs (projT1 y n)) 1)
  (Hh4 : real_lt (real_abs hh) (real_const (1 # 4)))
  (Hyh : forall n : nat, QleT' (Qabs (projT1 (real_plus y hh) n)) 1)
  (Hk0 : Qlt 0 k) (Hk1 : Qlt k 1)
  (Hky : forall n : nat, Qle (Qabs (projT1 y n)) k)
  (Hkyh : forall n : nat, Qle (Qabs (projT1 y n + projT1 hh n)) k),
  forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    QltT (Qabs (abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n)) eps).
Proof.
  intros y hh k N4 Hy Hh4 Hyh Hk0 Hk1 Hky Hkyh eps Heps.
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hk0T : QltT 0 k) by (apply Qlt_to_QltT; exact Hk0).
  assert (Hk1T : QltT k 1) by (apply Qlt_to_QltT; exact Hk1).
  assert (Hhep : Qlt 0 ((1 # 2) * eps)).
  { apply (Qmult_lt_0_compat (1 # 2) eps).
    - unfold Qlt. simpl. lia.
    - exact Hepsq. }
  destruct (abl9b_h_abs_tail hh Hh4) as [N4' HN4'].
  assert (HN4le : forall n : nat, NatLe N4' n ->
    Qle (Qabs (projT1 hh n)) (1 # 4)).
  { intros n Hn. apply Qlt_le_weak. apply QltT_to_Qlt. exact (HN4' n Hn). }
  assert (Hk0le : Qle 0 k) by (apply Qlt_le_weak; exact Hk0).
  assert (H1mk : Qlt 0 (1 - k))
    by (apply (proj1 (Qlt_minus_iff k 1)); exact Hk1).
  assert (HDk : Qlt 0 ((1 - k) * (1 - k)))
    by (apply (Qmult_lt_0_compat (1 - k) (1 - k)); exact H1mk).
  assert (Hnz1mk : ~ (1 - k == 0))
    by (intros Hz; destruct (abl9b2_nz_of_pos (1 - k) H1mk Hz)).
  assert (HnzDk : ~ ((1 - k) * (1 - k) == 0))
    by (intros Hz; destruct (abl9b2_nz_of_pos ((1 - k) * (1 - k)) HDk Hz)).
  assert (Hinv1mk0 : Qle 0 (Qinv (1 - k)))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact H1mk).
  assert (HinvDk0 : Qle 0 (Qinv ((1 - k) * (1 - k))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HDk).
  assert (Hk123_0 : Qle 0 (abl9b2_k123 k)).
  { assert (Hb2 : Qlt 0 ((1 # 2) * (1 + k))).
    { apply (Qmult_lt_0_compat (1 # 2) (1 + k)).
      - unfold Qlt. simpl. lia.
      - apply (Qlt_le_trans 0 1 (1 + k)).
        + unfold Qlt. simpl. lia.
        + exact (QleT'_to_Qle _ _ (abl9b_q_self_plus_le 1 k (Qle_to_QleT' 0 k Hk0le))). }
    assert (Hc2 : Qlt ((1 # 2) * (1 + k)) 1).
    { apply QltT_to_Qlt.
      apply (abl9_Qlt_transfer_r ((1 # 2) * (1 + k)) ((1 # 2) * (1 + 1)) 1).
      - ring.
      - apply QltT_to_Qlt.
        apply (abl9_Qlt_transfer_l ((1 + k) * (1 # 2)) ((1 # 2) * (1 + k))
                 ((1 # 2) * (1 + 1))).
        * ring.
        * apply QltT_to_Qlt.
          apply (abl9_Qlt_transfer_r ((1 + k) * (1 # 2))
                   ((1 + 1) * (1 # 2)) ((1 # 2) * (1 + 1))).
          -- ring.
          -- apply (Qmult_lt_compat_r (1 + k) (1 + 1) (1 # 2)).
             ++ unfold Qlt. simpl. lia.
             ++ rewrite (Qplus_comm 1 k).
                apply (proj2 (Qplus_lt_l k 1 1)). exact Hk1. }
    unfold abl9b2_k123.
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
  (* Nc witness: Qarchimedean applied to the positive request
     R := 1 + (1/2) * inv(1-k) + (3/2) * invDk + (3/8) * k123 * inv(eps/2) *)
  assert (HRpos : Qlt 0 (1 + (1 # 2) * Qinv (1 - k)
                          + (3 # 2) * Qinv ((1 - k) * (1 - k))
                          + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
  { assert (Hcomp1 : Qle 0 ((1 # 2) * Qinv (1 - k))).
    { apply (Qmult_le_0_compat (1 # 2) (Qinv (1 - k)));
        [unfold Qle; simpl; lia | exact Hinv1mk0]. }
    assert (Hcomp2 : Qle 0 ((3 # 2) * Qinv ((1 - k) * (1 - k)))).
    { apply (Qmult_le_0_compat (3 # 2) (Qinv ((1 - k) * (1 - k))));
        [unfold Qle; simpl; lia | exact HinvDk0]. }
    assert (Hinvhep0 : Qle 0 (Qinv ((1 # 2) * eps))).
    { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hhep. }
    assert (Hcomp3 : Qle 0 ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
    { apply (Qmult_le_0_compat ((3 # 8) * abl9b2_k123 k)
               (Qinv ((1 # 2) * eps))).
      - apply (Qmult_le_0_compat (3 # 8) (abl9b2_k123 k));
          [unfold Qle; simpl; lia | exact Hk123_0].
      - exact Hinvhep0. }
    apply (Qlt_le_trans 0 1
             (1 + (1 # 2) * Qinv (1 - k)
              + (3 # 2) * Qinv ((1 - k) * (1 - k))
              + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
    - unfold Qlt. simpl. lia.
    - apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l 1 (1 + 0)
               (1 + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
      + ring.
      + apply (Qplus_le_compat 1
                 ((1 + (1 # 2) * Qinv (1 - k))
                  + (3 # 2) * Qinv ((1 - k) * (1 - k)))
                 0 ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
        * apply (Qplus_le_compat 1
                   (1 + (1 # 2) * Qinv (1 - k)) 0
                   ((3 # 2) * Qinv ((1 - k) * (1 - k)))).
          -- apply (Qplus_le_compat 1 1 0 ((1 # 2) * Qinv (1 - k))).
             ++ apply Qle_refl.
             ++ exact Hcomp1.
          -- exact Hcomp2.
        * exact Hcomp3. }
  destruct (Qarchimedean (1 + (1 # 2) * Qinv (1 - k)
                           + (3 # 2) * Qinv ((1 - k) * (1 - k))
                           + (3 # 8) * abl9b2_k123 k
                           * Qinv ((1 # 2) * eps))) as [p Hp].
  assert (HNcp : (Z.pos p # 1) == (Z.of_nat (Pos.to_nat p) # 1)).
  { rewrite (positive_nat_Z p). reflexivity. }
  assert (HRle : Qle (1 + (1 # 2) * Qinv (1 - k)
                       + (3 # 2) * Qinv ((1 - k) * (1 - k))
                       + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
                     ((Z.of_nat (Pos.to_nat p) # 1))).
  { apply Qlt_le_weak. apply QltT_to_Qlt.
    apply (abl9_Qlt_transfer_r _ _ _ HNcp Hp). }
  set (Nc := Pos.to_nat p) in *.
  assert (HNc1 : (1 <= Nc)%nat).
  { unfold Nc. pose proof (Pos2Nat.is_pos p). lia. }
  assert (HzNc : Qlt 0 ((Z.of_nat Nc) # 1)) by (unfold Qlt; simpl; lia).
  assert (HnzNc : ~ ((Z.of_nat Nc) # 1 == 0))
    by (intros Hz; destruct (abl9b2_nz_of_pos ((Z.of_nat Nc) # 1) HzNc Hz)).
  assert (HinvNc0 : Qle 0 (Qinv ((Z.of_nat Nc) # 1)))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HzNc).
  (* The three Nc bounds feeding the scaled point budget. *)
  assert (HRsum : forall A0 B0 C0 : Q,
    Qle 0 B0 -> Qle 0 C0 -> Qle A0 (1 + A0 + B0 + C0)).
  { intros A0 B0 C0 HB0 HC0.
    assert (HB0T : QleT' 0 B0). { exact (Qle_to_QleT' 0 B0 HB0). }
    assert (HC0T : QleT' 0 C0). { exact (Qle_to_QleT' 0 C0 HC0). }
    assert (HBCT : QleT' 0 (B0 + C0)).
    { apply (qleT'_trans 0 B0 (B0 + C0) HB0T
               (qleT'_plus_nonneg_rT B0 C0 HC0T)). }
    assert (HBC2 : QleT' 0 (1 + (B0 + C0))).
    { apply (qleT'_trans 0 1 (1 + (B0 + C0))).
      - exact Qle_0_1.
      - apply (qleT'_plus_nonneg_rT 1 (B0 + C0) HBCT). }
    assert (Hform : (A0 + (1 + (B0 + C0))) == (1 + A0 + B0 + C0)) by ring.
    apply QleT'_to_Qle.
    apply (qleT'_trans A0 (A0 + (1 + (B0 + C0))) (1 + A0 + B0 + C0)).
    - apply (qleT'_plus_nonneg_rT A0 (1 + (B0 + C0)) HBC2).
    - apply (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ Hform)). }
  assert (Hcomp1 : Qle 0 ((1 # 2) * Qinv (1 - k))).
  { apply (Qmult_le_0_compat (1 # 2) (Qinv (1 - k)));
      [unfold Qle; simpl; lia | exact Hinv1mk0]. }
  assert (Hcomp2 : Qle 0 ((3 # 2) * Qinv ((1 - k) * (1 - k)))).
  { apply (Qmult_le_0_compat (3 # 2) (Qinv ((1 - k) * (1 - k))));
      [unfold Qle; simpl; lia | exact HinvDk0]. }
  assert (Hcomp3 : Qle 0 ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
  { apply (Qmult_le_0_compat ((3 # 8) * abl9b2_k123 k)
             (Qinv ((1 # 2) * eps))).
    - apply (Qmult_le_0_compat (3 # 8) (abl9b2_k123 k));
        [unfold Qle; simpl; lia | exact Hk123_0].
    - apply Qlt_le_weak. apply Qinv_lt_0_compat.
      apply (Qmult_lt_0_compat (1 # 2) eps).
      + unfold Qlt. simpl. lia.
      + exact Hepsq. }
  assert (H12' : QleT' ((1 # 2) * Qinv (1 - k)) ((Z.of_nat Nc) # 1)).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (1 + (1 # 2) * Qinv (1 - k)
                          + (3 # 2) * Qinv ((1 - k) * (1 - k))
                          + (3 # 8) * abl9b2_k123 k
                          * Qinv ((1 # 2) * eps)) _).
    - exact (HRsum ((1 # 2) * Qinv (1 - k))
               ((3 # 2) * Qinv ((1 - k) * (1 - k)))
               ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
                Hcomp2 Hcomp3).
    - exact HRle. }
  assert (H32' : QleT' ((3 # 2) * Qinv ((1 - k) * (1 - k)))
                     ((Z.of_nat Nc) # 1)).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (1 + (3 # 2) * Qinv ((1 - k) * (1 - k))
                          + (3 # 8) * abl9b2_k123 k
                          * Qinv ((1 # 2) * eps)
                          + (1 # 2) * Qinv (1 - k)) _).
    - exact (HRsum ((3 # 2) * Qinv ((1 - k) * (1 - k)))
               ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
                ((1 # 2) * Qinv (1 - k)) Hcomp3 Hcomp1).
    - apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l
               (1 + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps)
                + (1 # 2) * Qinv (1 - k))
               (1 + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
               ((Z.of_nat Nc) # 1)).
      + ring.
      + exact HRle. }
  assert (Hcomp3le : QleT' ((3 # 4) * abl9b2_k123 k * Qinv eps)
                          ((Z.of_nat Nc) # 1)).
  { apply Qle_to_QleT'.
    assert (HC3 : Qle 0 ((3 # 4) * abl9b2_k123 k * Qinv eps)).
    { apply (Qmult_le_0_compat ((3 # 4) * abl9b2_k123 k) (Qinv eps)).
      - apply (Qmult_le_0_compat (3 # 4) (abl9b2_k123 k));
          [unfold Qle; simpl; lia | exact Hk123_0].
      - apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hepsq. }
    assert (HRle3 : Qle (1 + (3 # 4) * abl9b2_k123 k * Qinv eps
                          + (1 # 2) * Qinv (1 - k)
                          + (3 # 2) * Qinv ((1 - k) * (1 - k)))
                        ((Z.of_nat Nc) # 1)).
    { apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l
               (1 + (3 # 4) * abl9b2_k123 k * Qinv eps
                + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k)))
               (1 + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
               ((Z.of_nat Nc) # 1)).
      - assert (Hfe : ((3 # 4) * abl9b2_k123 k * Qinv eps)
                      == ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
        { field. intros Hz;
            destruct (abl9b2_nz_of_pos eps Hepsq Hz). }
        rewrite Hfe. ring.
      - exact HRle. }
    apply (Qle_trans _ (1 + (3 # 4) * abl9b2_k123 k * Qinv eps
                          + (1 # 2) * Qinv (1 - k)
                          + (3 # 2) * Qinv ((1 - k) * (1 - k)))
                       ((Z.of_nat Nc) # 1)).
    - exact (HRsum ((3 # 4) * abl9b2_k123 k * Qinv eps)
               ((1 # 2) * Qinv (1 - k))
                ((3 # 2) * Qinv ((1 - k) * (1 - k))) Hcomp1 Hcomp2).
    - exact HRle3. }
  assert (Hpoly' : QleT' (abl9b2_k123 k * ((1 # 4) * (1 # 4)))
                       (((1 # 12) * eps) * ((Z.of_nat Nc) # 1))).
  { apply Qle_to_QleT'.
    assert (Hstep1 : Qle ((3 # 4) * abl9b2_k123 k)
                       (((Z.of_nat Nc) # 1) * eps)).
    { apply (Qle_trans _ ((3 # 4) * abl9b2_k123 k * Qinv eps * eps) _).
      - apply QleT'_to_Qle.
        apply (abl9b2_qle_transfer_l ((3 # 4) * abl9b2_k123 k)
                   ((3 # 4) * abl9b2_k123 k * Qinv eps * eps)
                   ((3 # 4) * abl9b2_k123 k * Qinv eps * eps)).
        { assert (Hf : ((3 # 4) * abl9b2_k123 k)
                       == ((3 # 4) * abl9b2_k123 k * Qinv eps * eps)).
          { field. intros Hz;
              destruct (abl9b2_nz_of_pos eps Hepsq Hz). }
          exact Hf. }
        { apply Qle_refl. }
      - apply (Qmult_le_compat_r ((3 # 4) * abl9b2_k123 k * Qinv eps)
                 ((Z.of_nat Nc) # 1) eps);
          [apply QleT'_to_Qle; exact Hcomp3le
          | apply Qlt_le_weak; exact Hepsq]. }
    assert (Hstep2 : Qle (abl9b2_k123 k)
                       ((4 # 3) * (((Z.of_nat Nc) # 1) * eps))).
    { apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l (abl9b2_k123 k)
                 ((4 # 3) * ((3 # 4) * abl9b2_k123 k))
                 ((4 # 3) * (((Z.of_nat Nc) # 1) * eps))).
      - ring.
      - apply QleT'_to_Qle.
        apply (b3_qmult_le_l ((3 # 4) * abl9b2_k123 k)
                   (((Z.of_nat Nc) # 1) * eps) (4 # 3)).
        + unfold Qle. simpl. lia.
        + exact Hstep1. }
    apply (Qle_trans _ ((1 # 16) * ((4 # 3) * (((Z.of_nat Nc) # 1) * eps))) _).
    + apply QleT'_to_Qle.
      apply (abl9b2_qle_transfer_l
                 (abl9b2_k123 k * ((1 # 4) * (1 # 4)))
                 ((1 # 16) * abl9b2_k123 k)
                 ((1 # 16) * ((4 # 3) * (((Z.of_nat Nc) # 1) * eps)))).
      * ring.
      * apply QleT'_to_Qle.
        apply (b3_qmult_le_l (abl9b2_k123 k)
                   ((4 # 3) * (((Z.of_nat Nc) # 1) * eps)) (1 # 16)).
        - unfold Qle. simpl. lia.
        - exact Hstep2.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  destruct (b3rr_qdecay k ((1 # 2) * eps) Hk0le Hk1 Hhep) as [Nq1 Hq1].
  assert (He4 : Qlt 0 ((1 # 4) * eps * ((1 - k) * (1 - k)))).
  { apply (Qmult_lt_0_compat ((1 # 4) * eps) ((1 - k) * (1 - k))).
    - apply (Qmult_lt_0_compat (1 # 4) eps).
      + unfold Qlt. simpl. lia.
      + exact Hepsq.
    - exact HDk. }
  assert (Hq03l : Qlt 0 (1 # 3)) by (unfold Qlt; simpl; lia).
  assert (Hq032 : Qlt (1 # 3) 1) by (unfold Qlt; simpl; lia).
  destruct (b3rr_qdecay (1 # 3) ((1 # 4) * eps * ((1 - k) * (1 - k)))
              (Qlt_le_weak 0 (1 # 3) Hq03l) Hq032 He4) as [Nq2 Hq2].
  destruct (real_inv_proj (real_plus real_one
             (real_mult (real_plus y hh) y))
             (abl9b_dom_pos y hh Hy Hh4)) as [Ninv HNinv].
  exists (N4' + Ninv + Pos.to_nat p + Nq1 + Nq2)%nat. intros n Hn.
  apply (NatLe_drop (N4' + Ninv + Pos.to_nat p + Nq1 + Nq2) n) in Hn.
  assert (Hn4 : (N4' <= n)%nat) by lia.
  assert (Hninv : (Ninv <= n)%nat) by lia.
  assert (Hnc : (Pos.to_nat p <= n)%nat) by lia.
  assert (Hn4L : NatLe N4' n) by (apply NatLe_lift; exact Hn4).
  assert (HNq1 : NatLe Nq1 (2 * Nat.succ n)%nat).
  { apply NatLe_lift. destruct n as [| n'].
    - simpl. lia.
    - simpl. lia. }
  assert (HNq2 : NatLe Nq2 (2 * Nat.succ n)%nat).
  { apply NatLe_lift. destruct n as [| n'].
    - simpl. lia.
    - simpl. lia. }
  (* Pointwise domain facts and the w-point value chain. *)
  assert (Hx' : Qle (Qabs (projT1 hh n)) (1 # 4)) by (exact (HN4le n Hn4L)).
  assert (Hu' : Qle (Qabs (projT1 y n)) k) by (exact (Hky n)).
  assert (Hux' : Qle (Qabs (projT1 y n + projT1 hh n)) k).
  { exact (Hkyh n). }
  assert (Hx'T : QleT' (Qabs (projT1 hh n)) (1 # 4))
    by (apply Qle_to_QleT'; exact Hx').
  assert (Hu'T : QleT' (Qabs (projT1 y n)) k)
    by (apply Qle_to_QleT'; exact Hu').
  assert (Hux'T : QleT' (Qabs (projT1 y n + projT1 hh n)) k)
    by (apply Qle_to_QleT'; exact Hux').
  assert (HDproj : projT1 (real_plus real_one
                            (real_mult (real_plus y hh) y)) n
                   == 1 + ((projT1 y n + projT1 hh n) * projT1 y n)).
  { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                       (real_mult (real_plus y hh) y) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus y hh) y n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj y hh n)).
    cbn [projT1 real_one]. ring. }
  assert (HD1 : Qle (Qabs (projT1 y n)) 1).
  { apply (Qle_trans _ k 1 (Hky n) (Qlt_le_weak k 1 Hk1)). }
  assert (HD34 : QleT' (3 # 4) (projT1 (real_plus real_one
                           (real_mult (real_plus y hh) y)) n)).
  { apply (qleT'_trans (3 # 4)
             (1 + ((projT1 y n + projT1 hh n) * projT1 y n))
             (projT1 (real_plus real_one
                (real_mult (real_plus y hh) y)) n)).
    - apply abl9b_q_dom34.
      + exact (Hy n).
      + exact (HN4' n Hn4L).
    - apply (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ (Qeq_sym _ _ HDproj))). }
  assert (Hwv : projT1 (abl9b_w y hh (abl9b_dom_pos y hh Hy Hh4)) n
                == projT1 hh n
                   * Qinv (projT1 (real_plus real_one
                        (real_mult (real_plus y hh) y)) n)).
  { unfold abl9b_w.
    setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj hh
               (real_inv_pos (real_plus real_one
                  (real_mult (real_plus y hh) y))
                 (abl9b_dom_pos y hh Hy Hh4)) n)).
    rewrite (qeqT_imp_qeq _ _ (HNinv n (NatLe_lift _ _ Hninv))).
    rewrite HDproj.
    reflexivity. }
  assert (Hw13 : Qle (Qabs (projT1 (abl9b_w y hh
                              (abl9b_dom_pos y hh Hy Hh4)) n)) (1 # 3)).
  { assert (Hab : Qabs (projT1 (abl9b_w y hh
                          (abl9b_dom_pos y hh Hy Hh4)) n)
                  == Qabs (projT1 hh n
                           * Qinv (projT1 (real_plus real_one
                                (real_mult (real_plus y hh) y)) n))).
    { apply (Qabs_wd _ _). exact Hwv. }
    destruct (abl9b_q_wbnd (projT1 hh n)
                (projT1 (real_plus real_one
                   (real_mult (real_plus y hh) y)) n)
                HD34 (HN4' n Hn4L)) as [Hb43 Hb13].
    apply QleT'_to_Qle.
    apply (abl9b2_qle_transfer_l
             (Qabs (projT1 (abl9b_w y hh
                      (abl9b_dom_pos y hh Hy Hh4)) n))
             (Qabs (projT1 hh n
                    * Qinv (projT1 (real_plus real_one
                         (real_mult (real_plus y hh) y)) n)))
             (1 # 3)).
    - exact Hab.
    - apply QleT'_to_Qle. exact Hb13. }
  assert (Hwcid : projT1 (abl9b_wc y hh (abl9b_dom_pos y hh Hy Hh4)) n
                  == projT1 (abl9b_w y hh
                       (abl9b_dom_pos y hh Hy Hh4)) n).
  { apply qeqT_imp_qeq.
    apply abl9b_wc_id_pt.
    apply Qle_to_QleT'. exact Hw13. }
  assert (HT2' : QleT' (q_pow k (2 * Nat.succ n)%nat) ((1 # 2) * eps))
    by exact (Hq1 (2 * Nat.succ n)%nat HNq1).
  assert (HT4' : QleT' (q_pow (1 # 3) (2 * Nat.succ n)%nat)
                       ((1 # 4) * eps * ((1 - k) * (1 - k))))
    by exact (Hq2 (2 * Nat.succ n)%nat HNq2).
  assert (Hpt : QleT' (Qabs (arctan_partial n
                             (projT1 y n + projT1 hh n)
                             - arctan_partial n (projT1 y n)
                             - arctan_partial n (projT1 hh n
                                 * Qinv (1 + (projT1 y n + projT1 hh n)
                                          * projT1 y n))))
                    ((1 # 2) * eps)).
  { exact (abl9b2_scaled_point_bnd k (Pos.to_nat p) n
             (projT1 y n) (projT1 hh n) eps
             Heps Hk0T Hk1T HNc1 Hx'T Hu'T Hux'T
             H12' H32' Hpoly' HT2' HT4'). }
  assert (Hgapeq : abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n
                   == (arctan_partial n (projT1 y n + projT1 hh n)
                       - arctan_partial n (projT1 y n)
                       - arctan_partial n (projT1 hh n
                           * Qinv (1 + (projT1 y n + projT1 hh n)
                                    * projT1 y n)))).
  { unfold abl9_atan_diff_gap_pt.
    rewrite (qeqT_imp_qeq _ _
               (b5c_arctan_partial_wd n (projT1 (real_plus y hh) n)
                  (projT1 y n + projT1 hh n)
                  (qeqT_imp_qeq _ _ (real_plus_proj y hh n)))).
    rewrite Hwcid.
    rewrite Hwv.
    rewrite HDproj.
    ring. }
  assert (Hhalf : Qlt ((1 # 2) * eps) eps).
  { apply QltT_to_Qlt.
    apply (abl9_Qlt_transfer_r ((1 # 2) * eps) (1 * eps) eps).
    - ring.
    - apply (Qmult_lt_compat_r (1 # 2) 1 eps).
      + exact Hepsq.
      + unfold Qlt. simpl. lia. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans (Qabs (abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n))
           ((1 # 2) * eps) eps).
  - apply QleT'_to_Qle.
    exact (abl9b2_qle_transfer_l
             (Qabs (abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n))
             (Qabs (arctan_partial n (projT1 y n + projT1 hh n)
                    - arctan_partial n (projT1 y n)
                    - arctan_partial n (projT1 hh n
                        * Qinv (1 + (projT1 y n + projT1 hh n)
                                 * projT1 y n))))
             ((1 # 2) * eps)
             (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ Hgapeq))
             (QleT'_to_Qle _ _ Hpt)).
  - exact Hhalf.
Defined.
