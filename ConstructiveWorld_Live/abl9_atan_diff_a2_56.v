(* ========================================================================= *)
(* Module   : abl9_atan_diff_a2_56                                          *)
(* Mission. arctan difference main formula, A2 shape: Q-projection tail gap   *)
(*   abl9_atan_diff_gap_pt with closed-band interface skeleton; interior      *)
(*   version fully closed under |x_n| <= rho < 1 via uniform N-step corridor  *)
(*   (single-step chain from abl9b_phistep_rho, K-step telescope, final-shape *)
(*   bridge, three-share eps budget, scaled point bound, real_eq convergence  *)
(*   lift); and zero-premise final formula abl9_atan_diff_formula by scaling  *)
(*   triangle |L-Z| <= |L-S|+|S-W|+|W-Z| (left cv_to_tail, right rhs_close    *)
(*   fed ws_conv certificate, middle interior main at the scaled pair).       *)
(* Dependencies. S01-S11 frozen base; abl_arctan_diff_19/20/41/45/47;       *)
(*   abl9b_skeleton_30, abl9b_rho_chain_53, abl9b_ext_chain_54,             *)
(*   abl9b_rhs_chain_59; Stdlib QArith/Lia/Qfield/ZArith.                   *)
(* References. Statement slots mirror abl9b_skeleton_30 (clamp radius 1,    *)
(*   Hd := abl9b_dom_pos x h Hx Hh4 verbatim, real_inv_pos matches on it);  *)
(*   step machinery abl9b_phistep_rho and the tel/eps budget pattern;       *)
(*   carrier pattern per the landed siblings: QleT'/QltT/QeqT faces.        *)
(* Constructivity. statement faces Set-carried (QleT'/QltT/QeqT, real_lt/  *)
(*   real_eq/sigT, And); no Set carrier embeds a Prop component. Prop       *)
(*   Q-reasoning stays in proof bodies via QleT'_to_Qle/QltT_to_Qlt/        *)
(*   qeqT_imp_qeq, returning via Qle_to_QleT'/Qlt_to_QltT/qeq_imp_qeqT;     *)
(*   all faces end Defined, zero Qed, zero axioms, zero admits.             *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""; single shot      *)
(*   with the dependency .vo files preseeded in the same root.              *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.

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
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_diff_45.
Require Import abl_arctan_diff_41.
Require Import abl_arctan_diff_47.
Require Import abl9b_skeleton_30.
Require Import abl9b_rho_chain_53.
Require Import abl9b_ext_chain_54.
Require Import abl9b_rhs_chain_59.

(* ============================================================ *)
(* Section A: Q-layer helpers for the interior assembly.         *)
(* ============================================================ *)

(* Proof-body bridges: propositional Qeq to propositional Qle, and the     *)
(* two propositional Q-order transfer shapes used by the corridor proofs.  *)
Lemma abl9b2_qeq_imp_qle : forall a b : Q, a == b -> Qle a b.
Proof.
  intros a b Hab.
  apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hab.
Defined.

Lemma abl9b2_qle_transfer_lP : forall a b c : Q, a == b -> Qle b c -> Qle a c.
Proof.
  intros a b c Hab Hbc. apply (Qle_trans a b c).
  - apply abl9b2_qeq_imp_qle. exact Hab.
  - exact Hbc.
Defined.

Lemma abl9b2_qlt_transfer_lP : forall x y z : Q, x == y -> Qlt y z -> Qlt x z.
Proof.
  intros x y z Hxy Hyz.
  exact (QltT_to_Qlt _ _
           (abl9_QltT_transfer_l y x z (Qeq_sym _ _ Hxy)
              (Qlt_to_QltT _ _ Hyz))).
Defined.

Lemma abl9b2_qlt_transfer_rP : forall x y z : Q, y == z -> Qlt x y -> Qlt x z.
Proof.
  intros x y z Hyz Hxy.
  exact (QltT_to_Qlt _ _
           (abl9_QltT_transfer_r x y z Hyz (Qlt_to_QltT _ _ Hxy))).
Defined.

Lemma abl9b2_qeqT_sym : forall a b : Q, QeqT a b -> QeqT b a.
Proof.
  intros a b H. apply qeq_imp_qeqT. apply Qeq_sym. exact (qeqT_imp_qeq _ _ H).
Defined.

(* A1. rho-ball convexity: |(1-lam)x + lam y| <= r (|x|,|y| <= r, 0<=lam<=1) *)
Lemma abl9b2_q_convex_rho : forall (lam x y r : Q),
  QleT' 0 lam -> QleT' lam 1 ->
  QleT' (Qabs x) r -> QleT' (Qabs y) r ->
  QleT' (Qabs ((1 - lam) * x + lam * y)) r.
Proof.
  intros lam x y r Hl0 Hl1 Hx Hy.
  pose proof (QleT'_to_Qle _ _ Hl0) as Hl0'.
  pose proof (QleT'_to_Qle _ _ Hl1) as Hl1'.
  pose proof (QleT'_to_Qle _ _ Hx) as Hx'.
  pose proof (QleT'_to_Qle _ _ Hy) as Hy'.
  apply Qle_to_QleT'.
  assert (H1m : Qle 0 (1 - lam)).
  { apply (proj1 (Qle_minus_iff lam 1)). exact Hl1'. }
  apply (Qle_trans (Qabs ((1 - lam) * x + lam * y))
                   ((1 - lam) * Qabs x + lam * Qabs y) r).
  - apply (Qle_trans (Qabs ((1 - lam) * x + lam * y))
                     (Qabs ((1 - lam) * x) + Qabs (lam * y))
                     ((1 - lam) * Qabs x + lam * Qabs y)).
    + apply Qabs_triangle.
    + apply Qplus_le_compat.
      * rewrite Qabs_Qmult.
        rewrite (Qabs_pos (1 - lam) H1m).
        apply Qle_refl.
      * rewrite Qabs_Qmult.
        rewrite (Qabs_pos lam Hl0').
        apply Qle_refl.
  - apply (Qle_trans ((1 - lam) * Qabs x + lam * Qabs y)
                     ((1 - lam) * r + lam * r) r).
    + apply Qplus_le_compat.
      * exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l (Qabs x) r (1 - lam) H1m Hx')).
      * exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l (Qabs y) r lam Hl0' Hy')).
    + apply abl9b2_qeq_imp_qle. ring.
Defined.

(* A2. qs versus its Z shape (telescope endpoint N*c bookkeeping). *)
Lemma abl9b2_qs_Z : forall N : nat, QeqT (qs N) (Z.of_nat N # 1).
Proof.
  exact abl9_qs_Z.
Defined.

(* A3. w-node bound: |u-v| <= 1/4, |u|,|v| <= 1 implies                    *)
(*     |(u-v)*inv(1+u*v)| <= 1/3.                                          *)
Lemma abl9b2_wnode_bnd : forall (u v : Q),
  QleT' (Qabs u) 1 -> QleT' (Qabs v) 1 ->
  QleT' (Qabs (u - v)) (1 # 4) ->
  QleT' (Qabs ((u - v) * Qinv (1 + u * v))) (1 # 3).
Proof.
  intros u v Hu Hv Huv.
  pose proof (QleT'_to_Qle _ _ Hu) as Hu'.
  pose proof (QleT'_to_Qle _ _ Huv) as Huv'.
  apply Qle_to_QleT'.
  assert (Ht : Qle (Qabs (v - u)) (1 # 4)).
  { apply (Qle_trans (Qabs (v - u)) (Qabs (u - v)) (1 # 4)).
    - apply abl9b2_qeq_imp_qle.
      exact (qeqT_imp_qeq _ _ (abl9b_q_abs_minus v u)).
    - exact Huv'. }
  assert (HD : Qle (3 # 4) (1 + v * u)).
  { pose proof (abl9_q_path_den u (v - u) Hu' Ht) as Hd.
    apply (Qle_trans (3 # 4) (1 + (u + (v - u)) * u) (1 + v * u)).
    - exact (QleT'_to_Qle _ _ Hd).
    - apply abl9b2_qeq_imp_qle. ring. }
  assert (HDeq : (1 + v * u == 1 + u * v)%Q) by ring.
  assert (HDq : Qle (3 # 4) (1 + u * v)).
  { rewrite <- HDeq. exact HD. }
  assert (H34 : Qlt 0 (3 # 4)) by (unfold Qlt; simpl; lia).
  assert (HDpos : Qlt 0 (1 + u * v)).
  { apply (Qlt_le_trans 0 (3 # 4) (1 + u * v)).
    - exact H34.
    - exact HDq. }
  assert (Hinv : Qle (Qinv (1 + u * v)) (4 # 3)).
  { destruct (Qle_lt_or_eq (3 # 4) (1 + u * v) HDq) as [Hlt | Heq].
    - apply Qlt_le_weak.
      exact (proj1 (Qinv_lt_contravar (3 # 4) (1 + u * v) H34 HDpos) Hlt).
    - rewrite (Qeq_sym _ _ Heq). apply Qle_refl. }
  assert (Hshape : Qabs ((u - v) * Qinv (1 + u * v))
                   == Qabs (u - v) * Qinv (1 + u * v)).
  { rewrite Qabs_Qmult. rewrite Qabs_Qinv.
    rewrite (Qabs_pos (1 + u * v) (Qlt_le_weak 0 (1 + u * v) HDpos)).
    reflexivity. }
  rewrite Hshape.
  apply (Qle_trans (Qabs (u - v) * Qinv (1 + u * v)) ((1 # 4) * (4 # 3)) (1 # 3)).
  - apply (Qmult_le_compat_nonneg (Qabs (u - v)) (1 # 4)
             (Qinv (1 + u * v)) (4 # 3)).
    + split; [apply Qabs_nonneg | exact Huv'].
    + split.
      * apply Qinv_le_0_compat. apply Qlt_le_weak. exact HDpos.
      * exact Hinv.
  - apply abl9b2_qeq_imp_qle. ring.
Defined.

(* A4. w-increment bound: |u|,|u+s| <= rho < 1, |v| <= 1 implies          *)
(*     |dw| <= 2|s| / ((1-rho)(1-rho)).                                   *)
Lemma abl9b2_winc_bnd : forall (rho u s v : Q),
  QleT' 0 rho -> QltT rho 1 ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho -> QleT' (Qabs v) 1 ->
  QleT' (Qabs ((u + s - v) * Qinv (1 + (u + s) * v)
             - (u - v) * Qinv (1 + u * v)))
      (2 * Qabs s * Qinv ((1 - rho) * (1 - rho))).
Proof.
  intros rho u s v Hr0 Hr1 Hu Hus Hv.
  pose proof (QleT'_to_Qle _ _ Hr0) as Hr0'.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  pose proof (QleT'_to_Qle _ _ Hu) as Hu'.
  pose proof (QleT'_to_Qle _ _ Hus) as Hus'.
  pose proof (QleT'_to_Qle _ _ Hv) as Hv'.
  apply Qle_to_QleT'.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1').
  assert (Hm1 : Qle (- rho) ((u + s) * v))
    by exact (QleT'_to_Qle _ _ (abl9b_q_mul_low rho (u + s) v Hus Hv)).
  assert (Hm2 : Qle (- rho) (u * v))
    by exact (QleT'_to_Qle _ _ (abl9b_q_mul_low rho u v Hu Hv)).
  assert (Hd1 : Qle (1 - rho) (1 + (u + s) * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hm1]).
  assert (Hd2 : Qle (1 - rho) (1 + u * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hm2]).
  assert (Hnz1 : ~ (1 + (u + s) * v == 0)).
  { intro Hz. apply (Qlt_not_le 0 (1 + (u + s) * v)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)); [exact H1mr | exact Hd1].
    - apply abl9b2_qeq_imp_qle. exact Hz. }
  assert (Hnz2 : ~ (1 + u * v == 0)).
  { intro Hz. apply (Qlt_not_le 0 (1 + u * v)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + u * v)); [exact H1mr | exact Hd2].
    - apply abl9b2_qeq_imp_qle. exact Hz. }
  pose proof (abl9_wincr_div_id u v s Hnz1 Hnz2) as Hid.
  assert (Hidd : (u + s - v) * Qinv (1 + (u + s) * v)
                 - (u - v) * Qinv (1 + u * v)
                 == s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))).
  { unfold Qdiv in Hid.
    exact (qeqT_imp_qeq _ _ Hid). }
  assert (HD1pos : Qlt 0 ((1 + (u + s) * v) * (1 + u * v))).
  { apply (Qmult_lt_0_compat (1 + (u + s) * v) (1 + u * v)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)); [exact H1mr | exact Hd1].
    - apply (Qlt_le_trans 0 (1 - rho) (1 + u * v)); [exact H1mr | exact Hd2]. }
  assert (Habss : Qabs (s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v)))
                  == Qabs s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))).
  { rewrite !Qabs_Qmult.
    rewrite (Qabs_pos (1 + v * v)).
    - rewrite (Qabs_pos (Qinv ((1 + (u + s) * v) * (1 + u * v)))).
      + reflexivity.
      + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HD1pos.
    - apply (Qle_trans 0 (1 + 0) (1 + v * v)).
      + unfold Qle. simpl. lia.
      + apply Qplus_le_compat; [apply Qle_refl | exact (QleT'_to_Qle _ _ (Qsquare_nonneg v))]. }
  assert (Hvv2 : Qle (1 + v * v) 2).
  { apply (Qle_trans (1 + v * v) (1 + Qabs v * Qabs v) 2).
    - apply Qplus_le_compat; [apply Qle_refl | apply abl9b2_qeq_imp_qle].
      exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (abl9b_q_abs_sq v))).
    - apply (Qle_trans (1 + Qabs v * Qabs v) (1 + 1 * 1) 2).
      + apply Qplus_le_compat; [apply Qle_refl | ].
        apply (Qle_trans (Qabs v * Qabs v) (1 * Qabs v) (1 * 1)).
        * apply (Qmult_le_compat_r (Qabs v) 1 (Qabs v)).
          -- exact Hv'.
          -- apply Qabs_nonneg.
        * exact (QleT'_to_Qle _ _
                    (b3_qmult_le_l (Qabs v) 1 1
                       (QleT'_to_Qle _ _ Qle_0_1) Hv')).
      + apply abl9b2_qeq_imp_qle. ring. }
  assert (Hpre : Qle (1 * ((1 - rho) * (1 - rho)))
                     ((1 + (u + s) * v) * (1 + u * v))).
  { apply (Qle_trans (1 * ((1 - rho) * (1 - rho)))
                     ((1 - rho) * (1 - rho))
                     ((1 + (u + s) * v) * (1 + u * v))).
    - apply abl9b2_qeq_imp_qle. ring.
    - apply (Qmult_le_compat_nonneg (1 - rho) (1 + (u + s) * v)
                                    (1 - rho) (1 + u * v)).
      + split.
        * apply Qlt_le_weak. exact H1mr.
        * exact Hd1.
      + split.
        * apply Qlt_le_weak. exact H1mr.
        * exact Hd2. }
  assert (Hinvb : Qle (Qinv ((1 + (u + s) * v) * (1 + u * v)))
                      (Qinv ((1 - rho) * (1 - rho)))).
  { apply (Qle_trans (Qinv ((1 + (u + s) * v) * (1 + u * v)))
                     (1 * Qinv ((1 + (u + s) * v) * (1 + u * v)))
                     (Qinv ((1 - rho) * (1 - rho)))).
    - apply abl9b2_qeq_imp_qle. ring.
    - exact (QleT'_to_Qle _ _
                (b5n_xinv_le 1 ((1 + (u + s) * v) * (1 + u * v))
                   ((1 - rho) * (1 - rho)) HD1pos
                   (Qmult_lt_0_compat (1 - rho) (1 - rho) H1mr H1mr)
                   Hpre)). }
  rewrite Hidd.
  rewrite Habss.
  apply (Qle_trans (Qabs s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v)))
                   (2 * Qabs s * Qinv ((1 - rho) * (1 - rho)))
                   (2 * Qabs s * Qinv ((1 - rho) * (1 - rho)))).
  - apply (Qmult_le_compat_nonneg (Qabs s * (1 + v * v)) (2 * Qabs s)
             (Qinv ((1 + (u + s) * v) * (1 + u * v)))
             (Qinv ((1 - rho) * (1 - rho)))).
    + split.
      * apply (Qmult_le_0_compat (Qabs s) (1 + v * v)).
        -- apply Qabs_nonneg.
        -- apply (Qle_trans 0 (1 + 0) (1 + v * v)).
           ++ unfold Qle. simpl. lia.
           ++ apply Qplus_le_compat; [apply Qle_refl | exact (QleT'_to_Qle _ _ (Qsquare_nonneg v))].
      * apply (Qle_trans (Qabs s * (1 + v * v)) (Qabs s * 2) (2 * Qabs s)).
        -- exact (QleT'_to_Qle _ _
                    (b3_qmult_le_l (1 + v * v) 2 (Qabs s)
                       (Qabs_nonneg s) Hvv2)).
        -- apply abl9b2_qeq_imp_qle. ring.
    + split.
      * apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HD1pos.
      * exact Hinvb.
  - apply Qle_refl.
Defined.

(* ============================================================ *)
(* Section B: the A2 gap term and the closed-band interface       *)
(* skeleton (Hd is the verbatim proof term abl9b_dom_pos x h Hx   *)
(* Hh4, since real_inv_pos matches on its proof argument).        *)
(* ============================================================ *)

Definition abl9_atan_diff_gap_pt (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (n : nat) : Q :=
  arctan_partial n (projT1 (real_plus x h) n)
  - arctan_partial n (projT1 x n)
  - arctan_partial n (projT1 (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4)) n).

Lemma abl9_atan_diff_formula_skel :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall n : nat, NatLe N n ->
       QltT (Qabs (abl9_atan_diff_gap_pt x h Hx Hh4 Hxh n)) eps)) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx h Hh4 Hxh Hconv eps Heps.
  unfold real_eq.
  destruct (Hconv eps Heps) as [N HN].
  exists N. intros n Hn.
  apply (abl9_QltT_transfer_l
     (Qabs (projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                      (real_opp (cauchy_real_arctan x Hx))) n
            - projT1 (cauchy_real_arctan
                        (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
                        (abl9b_w_clamp_dom
                           (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))) n))
     (Qabs (abl9_atan_diff_gap_pt x h Hx Hh4 Hxh n)) eps).
  - apply qeqT_imp_qeq. apply abl9_Qabs_wd.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj
               (cauchy_real_arctan (real_plus x h) Hxh)
               (real_opp (cauchy_real_arctan x Hx)) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (real_plus x h) Hxh n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (cauchy_real_arctan x Hx) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj x Hx n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
               (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
               (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))) n)).
    unfold abl9_atan_diff_gap_pt. ring.
  - exact (HN n Hn).
Defined.

(* ============================================================ *)
(* Section C: the interior version (|x_n| <= rho < 1, rho         *)
(* parameterized) fully closed.  The corridor is the uniform      *)
(* N-step Q-walk with nodes u_k = u + qs k * t, t = s/N, and      *)
(* w-image w_k = wf u_k u with wf u v = (u-v)*inv(1+u*v).         *)
(* ============================================================ *)

(* C0a. qs is nonnegative. *)
Lemma abl9b2_qs_nonneg : forall k : nat, QleT' 0 (qs k).
Proof.
  induction k as [| m IH].
  - cbn [qs]. apply Qle_to_QleT'. apply Qle_refl.
  - cbn [qs]. apply (qleT'_trans 0 (qs m) (qs m + 1)).
    + exact IH.
    + apply (abl9b_q_self_plus_le (qs m) 1). exact Qle_0_1.
Defined.

(* C0b. corridor node rho bound (A1 instantiated at lam := qs k * inv(N#1)). *)
Lemma abl9b2_uk_bnd : forall (rho u s : Q) (N K : nat),
  (1 <= N)%nat -> (K <= N)%nat ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho ->
  QleT' (Qabs (u + qs K * (s * Qinv (Z.of_nat N # 1)))) rho.
Proof.
  intros rho u s N K HN HKN Hu Hus.
  pose proof (QleT'_to_Qle _ _ Hu) as Hu'.
  pose proof (QleT'_to_Qle _ _ Hus) as Hus'.
  apply Qle_to_QleT'.
  assert (HNzT : QltT 0 (Z.of_nat N # 1)).
  { apply (abl9_Qlt_transfer_r 0 (qs N) (Z.of_nat N # 1)).
    - exact (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
    - apply QltT_to_Qlt. apply abl9_qs_pos. exact (NatLe_lift 1 N HN). }
  assert (HNz : Qlt 0 (Z.of_nat N # 1)) by (apply QltT_to_Qlt; exact HNzT).
  assert (Hinv0 : Qle 0 (Qinv (Z.of_nat N # 1))).
  { apply Qinv_le_0_compat. apply Qlt_le_weak. exact HNz. }
  assert (Hlam1 : QleT' (qs K * Qinv (Z.of_nat N # 1)) 1).
  { apply Qle_to_QleT'.
    apply (Qle_trans (qs K * Qinv (Z.of_nat N # 1))
                     (Qinv (Z.of_nat N # 1) * qs N) 1).
    - apply (Qle_trans (qs K * Qinv (Z.of_nat N # 1))
                       (Qinv (Z.of_nat N # 1) * qs K)
                       (Qinv (Z.of_nat N # 1) * qs N)).
      + apply abl9b2_qeq_imp_qle. ring.
      + exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l (qs K) (qs N) (Qinv (Z.of_nat N # 1))
                     Hinv0 (QleT'_to_Qle _ _ (abl9_qs_mono K N HKN)))).
    - apply abl9b2_qeq_imp_qle.
      rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
      rewrite (Qmult_comm (Qinv (Z.of_nat N # 1))).
      rewrite (Qmult_inv_r (Z.of_nat N # 1)).
      + ring.
      + intro Hz. apply (Qlt_not_le 0 (Z.of_nat N # 1)).
        * exact HNz.
        * rewrite Hz. apply Qle_refl. }
  apply (Qle_trans (Qabs (u + qs K * (s * Qinv (Z.of_nat N # 1))))
                   (Qabs ((1 - qs K * Qinv (Z.of_nat N # 1)) * u
                          + qs K * Qinv (Z.of_nat N # 1) * (u + s))) rho).
  - apply abl9b2_qeq_imp_qle. apply qeqT_imp_qeq. apply abl9_Qabs_wd. ring.
  - exact (QleT'_to_Qle _ _
             (abl9b2_q_convex_rho (qs K * Qinv (Z.of_nat N # 1)) u (u + s) rho
                (Qle_to_QleT' 0 (qs K * Qinv (Z.of_nat N # 1))
                   (Qmult_le_0_compat (qs K) (Qinv (Z.of_nat N # 1))
                      (QleT'_to_Qle 0 (qs K) (abl9b2_qs_nonneg K))
                      Hinv0))
                Hlam1
                (Qle_to_QleT' _ _ Hu')
                (Qle_to_QleT' _ _ Hus'))).
Defined.

(* C0c. |u_k - u| <= 1/4 (|qs k * t| = qs k * |t| <= qs N * |t| = |s| <= 1/4). *)
Lemma abl9b2_uk_delta : forall (u s : Q) (N K : nat),
  (1 <= N)%nat -> (K <= N)%nat -> QleT' (Qabs s) (1 # 4) ->
  QleT' (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1))) - u)) (1 # 4).
Proof.
  intros u s N K HN HKN Hs.
  pose proof (QleT'_to_Qle _ _ Hs) as Hs'.
  apply Qle_to_QleT'.
  assert (HNzT : QltT 0 (Z.of_nat N # 1)).
  { apply (abl9_Qlt_transfer_r 0 (qs N) (Z.of_nat N # 1)).
    - exact (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
    - apply QltT_to_Qlt. apply abl9_qs_pos. exact (NatLe_lift 1 N HN). }
  assert (HNz : Qlt 0 (Z.of_nat N # 1)) by (apply QltT_to_Qlt; exact HNzT).
  apply (Qle_trans (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1))) - u))
                   (Qabs (qs K * (s * Qinv (Z.of_nat N # 1)))) (1 # 4)).
  - apply abl9b2_qeq_imp_qle. apply qeqT_imp_qeq. apply abl9_Qabs_wd. ring.
  - apply (Qle_trans (Qabs (qs K * (s * Qinv (Z.of_nat N # 1))))
                     (qs N * (Qabs s * Qinv (Z.of_nat N # 1))) (1 # 4)).
    + apply (Qle_trans (Qabs (qs K * (s * Qinv (Z.of_nat N # 1))))
                       (qs K * Qabs (s * Qinv (Z.of_nat N # 1)))
                       (qs N * (Qabs s * Qinv (Z.of_nat N # 1)))).
      * apply abl9b2_qeq_imp_qle.
        rewrite Qabs_Qmult.
        rewrite (Qabs_pos (qs K) (QleT'_to_Qle _ _ (abl9b2_qs_nonneg K))).
        ring.
      * apply (Qle_trans (qs K * Qabs (s * Qinv (Z.of_nat N # 1)))
                         (Qabs (s * Qinv (Z.of_nat N # 1)) * qs N)
                         (qs N * (Qabs s * Qinv (Z.of_nat N # 1)))).
        -- apply (Qle_trans (qs K * Qabs (s * Qinv (Z.of_nat N # 1)))
                            (Qabs (s * Qinv (Z.of_nat N # 1)) * qs K)
                            (Qabs (s * Qinv (Z.of_nat N # 1)) * qs N)).
           ++ apply abl9b2_qeq_imp_qle. ring.
           ++ exact (QleT'_to_Qle _ _
                       (b3_qmult_le_l (qs K) (qs N)
                          (Qabs (s * Qinv (Z.of_nat N # 1)))
                          (Qabs_nonneg (s * Qinv (Z.of_nat N # 1)))
                          (QleT'_to_Qle _ _ (abl9_qs_mono K N HKN)))).
        -- apply abl9b2_qeq_imp_qle.
           rewrite Qabs_Qmult.
           rewrite (Qabs_pos (Qinv (Z.of_nat N # 1))
                      (Qlt_le_weak 0 (Qinv (Z.of_nat N # 1))
                         (Qinv_lt_0_compat (Z.of_nat N # 1) HNz))).
           ring.
    + apply (Qle_trans (qs N * (Qabs s * Qinv (Z.of_nat N # 1)))
                       (Qabs s) (1 # 4)).
      * apply abl9b2_qeq_imp_qle.
        rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
        rewrite Qmult_assoc.
        rewrite (Qmult_comm (Z.of_nat N # 1) (Qabs s)).
        rewrite <- Qmult_assoc.
        rewrite (Qmult_inv_r (Z.of_nat N # 1)).
        -- ring.
        -- intro Hz. apply (Qlt_not_le 0 (Z.of_nat N # 1)).
           ++ exact HNz.
           ++ rewrite Hz. apply Qle_refl.
      * exact Hs'.
Defined.

(* C0d. corridor w-node 1/3 bound (A3 direct: |u_k| <= rho <= 1, |u| <= 1,   *)
(*      |u_k - u| <= 1/4).                                                   *)
Lemma abl9b2_wk_bnd : forall (rho u s : Q) (N K : nat),
  (1 <= N)%nat -> (K <= N)%nat ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho -> QltT rho 1 ->
  QleT' (Qabs s) (1 # 4) ->
  QleT' (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1)) - u)
             * Qinv (1 + (u + qs K * (s * Qinv (Z.of_nat N # 1))) * u)))
      (1 # 3).
Proof.
  intros rho u s N K HN HKN Hu Hus Hr1 Hs.
  apply (abl9b2_wnode_bnd (u + qs K * (s * Qinv (Z.of_nat N # 1))) u).
  - apply Qle_to_QleT'.
    apply (Qle_trans (Qabs (u + qs K * (s * Qinv (Z.of_nat N # 1)))) rho 1).
    + exact (QleT'_to_Qle _ _ (abl9b2_uk_bnd rho u s N K HN HKN Hu Hus)).
    + exact (Qlt_le_weak rho 1 (QltT_to_Qlt _ _ Hr1)).
  - apply Qle_to_QleT'.
    exact (Qle_trans (Qabs u) rho 1 (QleT'_to_Qle _ _ Hu)
             (Qlt_le_weak rho 1 (QltT_to_Qlt _ _ Hr1))).
  - exact (abl9b2_uk_delta u s N K HN HKN Hs).
Defined.

(* C0e. positivity gives field nonvanishing. *)
Lemma abl9b2_nz_of_pos : forall X : Q, QltT 0 X -> ~ (X == 0).
Proof.
  intros X H Hz. apply (Qlt_not_le 0 X (QltT_to_Qlt _ _ H)).
  rewrite Hz. apply Qle_refl.
Defined.

(* C0f. QeqT-left transport for QleT'. *)
Lemma abl9b2_qle_transfer_l : forall a b c : Q, QeqT a b -> QleT' b c -> QleT' a c.
Proof.
  intros a b c Hab Hbc. apply Qle_to_QleT'.
  apply (Qle_trans a b c).
  - exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ Hab)).
  - exact (QleT'_to_Qle _ _ Hbc).
Defined.

(* C1. step-band regular shape; t is the step size, rw fixed at 1/3. *)
Definition abl9b2_dwb (rho t : Q) : Q :=
  2 * Qabs t * Qinv ((1 - rho) * (1 - rho)).

Definition abl9b2_stepbnd (rho t : Q) (n0 : nat) : Q :=
  b3rr_C2 ((1 # 2) * (1 + rho)) * (Qabs t * Qabs t)
  + Qabs t * q_pow rho (2 * Nat.succ n0)
  + b3rr_C2 ((1 # 2) * (1 + (1 # 3))) * (abl9b2_dwb rho t * abl9b2_dwb rho t)
  + abl9b2_dwb rho t * q_pow (1 # 3) (2 * Nat.succ n0)
  + Qinv (1 - rho) * (Qabs t * Qabs t).

(* The w-corridor image function (the w slot shape of phistep_rho). *)
Definition abl9b2_wf (u v : Q) : Q := (u - v) * Qinv (1 + u * v).

Lemma abl9b2_wf_wd : forall u1 u2 v : Q, QeqT u1 u2 -> QeqT (abl9b2_wf u1 v) (abl9b2_wf u2 v).
Proof.
  intros u1 u2 v Hab. apply qeq_imp_qeqT.
  unfold abl9b2_wf. rewrite (qeqT_imp_qeq _ _ Hab). reflexivity.
Defined.

(* Single-step splitting identity (abstract-variable form; ring on the      *)
(* composite atoms would fail, so the identity is isolated here).           *)
Lemma abl9b2_arith_split : forall pa pk pu pw1 pw0 : Q,
  QeqT (pa - pu - pw1) ((pa - pk - (pw1 - pw0)) + (pk - pu - pw0)).
Proof.
  intros pa pk pu pw1 pw0. apply qeq_imp_qeqT. ring.
Defined.

(* C1a. single-step chain: phistep_rho matched directly (w := w(u,v),       *)
(*      dw := w(u+t,v) - w(u,v)) plus regularization of the |dw| and t*t    *)
(*      slots into the B shape.                                            *)
Lemma abl9b2_step_chain :
  forall (rho u v t : Q) (n0 : nat),
  QleT' 0 rho -> QltT rho 1 ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + t)) rho ->
  QleT' (Qabs t) ((1 # 2) * (1 - rho)) ->
  QleT' (Qabs v) 1 ->
  QleT' (Qabs ((u - v) * Qinv (1 + u * v))) (1 # 3) ->
  QleT' (Qabs ((u + t - v) * Qinv (1 + (u + t) * v))) (1 # 3) ->
  QleT' (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
             - (u - v) * Qinv (1 + u * v))) (abl9b2_dwb rho t) ->
  QleT' (abl9b2_dwb rho t) (1 # 3) ->
  QleT' (Qabs (arctan_partial n0 (u + t) - arctan_partial n0 u
             - (arctan_partial n0 ((u + t - v) * Qinv (1 + (u + t) * v))
                - arctan_partial n0 ((u - v) * Qinv (1 + u * v)))))
      (abl9b2_stepbnd rho t n0).
Proof.
  intros rho u v t n0 Hr0 Hr1 Hu Hut Ht Hv Hwu Hwut Hdw Hdwb.
  pose proof (QleT'_to_Qle _ _ Hr0) as Hr0'.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  pose proof (QleT'_to_Qle _ _ Hu) as Hu'.
  pose proof (QleT'_to_Qle _ _ Hut) as Hut'.
  pose proof (QleT'_to_Qle _ _ Ht) as Ht'.
  pose proof (QleT'_to_Qle _ _ Hv) as Hv'.
  apply Qle_to_QleT'.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1').
  assert (Hdw0 : Qle 0 (abl9b2_dwb rho t)).
  { apply (Qle_trans 0 (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v))) (abl9b2_dwb rho t)).
    - apply Qabs_nonneg.
    - exact (QleT'_to_Qle _ _ Hdw). }
  assert (Hwdeq : (u - v) * Qinv (1 + u * v)
                  + ((u + t - v) * Qinv (1 + (u + t) * v)
                     - (u - v) * Qinv (1 + u * v))
                  == (u + t - v) * Qinv (1 + (u + t) * v)) by ring.
  assert (Hslot13 : Qle (abl9b2_dwb rho t) ((1 # 2) * (1 - (1 # 3)))).
  { apply (Qle_trans (abl9b2_dwb rho t) (1 # 3) ((1 # 2) * (1 - (1 # 3)))).
    - exact (QleT'_to_Qle _ _ Hdwb).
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
               (Qle_to_QleT' _ _ Hr0') (Qlt_to_QltT _ _ Hr1')
               (Qle_to_QleT' _ _ Hq03) (Qlt_to_QltT _ _ Hq131)
               (Qle_to_QleT' _ _ Hu') (Qle_to_QleT' _ _ Hut')
               (Qle_to_QleT' _ _ Ht') (Qle_to_QleT' _ _ Hv')
               (qeq_imp_qeqT ((u - v) * Qinv (1 + u * v))
                             ((u - v) * Qinv (1 + u * v)) eq_refl)
               (qeq_imp_qeqT ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v))
                             ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v)) eq_refl)
               Hwu
               (abl9b2_qle_transfer_l
                  (Qabs ((u - v) * Qinv (1 + u * v)
                           + ((u + t - v) * Qinv (1 + (u + t) * v)
                              - (u - v) * Qinv (1 + u * v))))
                  (Qabs ((u + t - v) * Qinv (1 + (u + t) * v))) (1 # 3)
                  (abl9_Qabs_wd _ _ Hwdeq) Hwut)
               (Qle_to_QleT' _ _
                  (Qle_trans (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v)))
                    (abl9b2_dwb rho t) ((1 # 2) * (1 - (1 # 3)))
                    (QleT'_to_Qle _ _ Hdw) Hslot13))) as Hps.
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
    + apply abl9b2_qeq_imp_qle. apply qeqT_imp_qeq. apply abl9_Qabs_wd.
      rewrite (qeqT_imp_qeq _ _
                 (b5c_arctan_partial_wd n0
                    ((u + t - v) * Qinv (1 + (u + t) * v))
                    ((u - v) * Qinv (1 + u * v)
                     + ((u + t - v) * Qinv (1 + (u + t) * v)
                        - (u - v) * Qinv (1 + u * v)))
                    (Qeq_sym _ _ Hwdeq))).
      ring.
    + exact (QleT'_to_Qle _ _ Hps).
  - apply Qplus_le_compat.
    + apply Qplus_le_compat.
      * apply Qplus_le_compat.
        -- apply Qplus_le_compat.
           ++ apply Qle_refl.
           ++ apply Qle_refl.
        -- exact (QleT'_to_Qle _ _
                     (b3_qmult_le_l
                        (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                               - (u - v) * Qinv (1 + u * v))
                         * Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                 - (u - v) * Qinv (1 + u * v)))
                        (abl9b2_dwb rho t * abl9b2_dwb rho t)
                        (b3rr_C2 ((1 # 2) * (1 + (1 # 3))))
                        (QleT'_to_Qle _ _
                           (b3rr_C2_0 ((1 # 2) * (1 + (1 # 3))) Hq023 Hq231))
                        (Qle_trans
                           (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                  - (u - v) * Qinv (1 + u * v))
                            * Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                    - (u - v) * Qinv (1 + u * v)))
                           (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                  - (u - v) * Qinv (1 + u * v))
                            * abl9b2_dwb rho t)
                           (abl9b2_dwb rho t * abl9b2_dwb rho t)
                           (QleT'_to_Qle _ _
                              (b3_qmult_le_l
                                 (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                        - (u - v) * Qinv (1 + u * v)))
                                 (abl9b2_dwb rho t)
                                 (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                        - (u - v) * Qinv (1 + u * v)))
                                 (Qabs_nonneg
                                    ((u + t - v) * Qinv (1 + (u + t) * v)
                                     - (u - v) * Qinv (1 + u * v)))
                                 (QleT'_to_Qle _ _ Hdw)))
                           (Qmult_le_compat_r
                              (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                                     - (u - v) * Qinv (1 + u * v)))
                              (abl9b2_dwb rho t) (abl9b2_dwb rho t)
                              (QleT'_to_Qle _ _ Hdw) Hdw0)))).
      * apply (Qmult_le_compat_r
                  (Qabs ((u + t - v) * Qinv (1 + (u + t) * v)
                         - (u - v) * Qinv (1 + u * v)))
                  (abl9b2_dwb rho t) (q_pow (1 # 3) (2 * Nat.succ n0))).
        -- exact (QleT'_to_Qle _ _ Hdw).
        -- exact (QleT'_to_Qle _ _
                    (q_pow_nonneg (1 # 3) (2 * Nat.succ n0)
                       (Qle_to_QleT' _ _ Hq03))).
    + exact (QleT'_to_Qle _ _
                (b3_qmult_le_l (t * t) (Qabs t * Qabs t) (Qinv (1 - rho))
                   (Qinv_le_0_compat (1 - rho) (Qlt_le_weak 0 (1 - rho) H1mr))
                   (abl9b2_qeq_imp_qle _ _
                      (Qeq_sym _ _ (qeqT_imp_qeq _ _ (abl9b_q_abs_sq t)))))).
Defined.

(* C1b. arctan term / partial sum vanishes at 0 (corridor endpoint w_0 = 0). *)
Lemma abl9b2_at_zero : forall k : nat, QeqT (arctan_term k 0) 0.
Proof.
  intros k. apply qeq_imp_qeqT.
  unfold arctan_term, Qdiv.
  assert (Hp : q_pow 0 (2 * k + 1) == 0).
  { replace (2 * k + 1)%nat with (Datatypes.S (2 * k)) by lia.
    cbn [q_pow]. ring. }
  rewrite Hp. ring.
Defined.

Lemma abl9b2_ap_zero : forall n : nat, QeqT (arctan_partial n 0) 0.
Proof.
  intros n. apply qeq_imp_qeqT.
  induction n as [| m IH].
  - cbn [arctan_partial]. exact (qeqT_imp_qeq _ _ (abl9b2_at_zero 0)).
  - cbn [arctan_partial].
    rewrite (qeqT_imp_qeq _ _ (abl9b2_at_zero (Datatypes.S m))).
    rewrite IH. ring.
Defined.

(* C1c. positive-factor division transfer (N#1 * c >= threshold implies      *)
(*      threshold * inv(N#1) <= c).                                          *)
Lemma abl9b2_share : forall A B Y : Q,
  QltT 0 Y -> QleT' A (B * Y) -> QleT' (A * Qinv Y) B.
Proof.
  intros A B Y Hy Hab.
  pose proof (QltT_to_Qlt _ _ Hy) as Hy'.
  pose proof (QleT'_to_Qle _ _ Hab) as Hab'.
  apply Qle_to_QleT'.
  apply (Qle_trans (A * Qinv Y) (Qinv Y * (B * Y)) B).
  - apply (abl9b2_qle_transfer_lP (A * Qinv Y) (Qinv Y * A) (Qinv Y * (B * Y))).
    + ring.
    + exact (QleT'_to_Qle _ _
                (b3_qmult_le_l A (B * Y) (Qinv Y)
                   (Qlt_le_weak 0 (Qinv Y) (Qinv_lt_0_compat Y Hy')) Hab')).
  - assert (Hnz : ~ (Y == 0)) by (apply (abl9b2_nz_of_pos Y Hy)).
    apply abl9b2_qeq_imp_qle.
    rewrite (Qmult_comm (Qinv Y) (B * Y)). rewrite <- Qmult_assoc.
    rewrite (Qmult_inv_r Y Hnz). apply (Qmult_1_r B).
Defined.

(* C1c'. K-step corridor telescope: the single-step chain closes along the   *)
(* uniform partition by induction: |A_n0(u_K) - A_n0(u) - (A_n0(w_K) -       *)
(* A_n0(w_0))| <= qs K * B with B the step band.                            *)
Lemma abl9b2_tel : forall (rho u s : Q) (N K n0 : nat),
  QleT' 0 rho -> QltT rho 1 ->
  (1 <= N)%nat -> (K <= N)%nat ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho ->
  QleT' (Qabs s) (1 # 4) ->
  QleT' (Qabs (s * Qinv (Z.of_nat N # 1))) ((1 # 2) * (1 - rho)) ->
  QleT' (abl9b2_dwb rho (s * Qinv (Z.of_nat N # 1))) (1 # 3) ->
  QleT' (Qabs (arctan_partial n0 (u + qs K * (s * Qinv (Z.of_nat N # 1)))
             - arctan_partial n0 u
             - (arctan_partial n0 (abl9b2_wf (u + qs K * (s * Qinv (Z.of_nat N # 1))) u)
                - arctan_partial n0 (abl9b2_wf u u))))
      (qs K * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0).
Proof.
  intros rho u s N K n0 Hr0 Hr1 HN HKN Hu Hus Hs Ht Hdwb.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  induction K as [| K IH].
  - apply (abl9b2_qle_transfer_l
             (Qabs (arctan_partial n0 (u + qs 0 * (s * Qinv (Z.of_nat N # 1)))
                    - arctan_partial n0 u
                    - (arctan_partial n0 (abl9b2_wf (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u)
                       - arctan_partial n0 (abl9b2_wf u u))))
             0 (qs 0 * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0)).
    + apply qeq_imp_qeqT.
      assert (Hu0 : (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) == u)
        by (cbn [qs]; ring).
      assert (Hw0 : abl9b2_wf (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u
                    == abl9b2_wf u u).
      { unfold abl9b2_wf. cbn [qs]. ring. }
      rewrite (qeqT_imp_qeq _ _
                 (b5c_arctan_partial_wd n0
                    (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u Hu0)).
      rewrite (qeqT_imp_qeq _ _
                 (b5c_arctan_partial_wd n0
                    (abl9b2_wf (u + qs 0 * (s * Qinv (Z.of_nat N # 1))) u)
                    (abl9b2_wf u u) Hw0)).
      transitivity (Qabs 0%Q).
      * apply qeqT_imp_qeq. apply abl9_Qabs_wd. ring.
      * reflexivity.
    + apply qeq_imp_qle. apply qeq_imp_qeqT. cbn [qs]. ring.
  - assert (HKN' : (K <= N)%nat) by lia.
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
    assert (Huk1t : QleT' (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                               + (s * Qinv (Z.of_nat N # 1)))) rho).
    { apply (abl9b2_qle_transfer_l
               (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                      + (s * Qinv (Z.of_nat N # 1))))
               (Qabs (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)))) rho).
      - apply abl9_Qabs_wd. exact HuK.
      - exact Huk1. }
    assert (Hv1 : QleT' (Qabs u) 1).
    { apply Qle_to_QleT'.
      exact (Qle_trans (Qabs u) rho 1 (QleT'_to_Qle _ _ Hu)
               (Qlt_le_weak rho 1 Hr1')). }
    assert (Hwk1t : QleT' (Qabs (((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                + (s * Qinv (Z.of_nat N # 1)) - u)
                         * Qinv (1 + ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                                      + (s * Qinv (Z.of_nat N # 1))) * u)))
                  (1 # 3)).
    { apply (abl9b2_qle_transfer_l
               (Qabs (((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                       + (s * Qinv (Z.of_nat N # 1)) - u)
                * Qinv (1 + ((u + qs K * (s * Qinv (Z.of_nat N # 1)))
                             + (s * Qinv (Z.of_nat N # 1))) * u)))
               (Qabs ((u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1)) - u)
                * Qinv (1 + (u + qs (Datatypes.S K) * (s * Qinv (Z.of_nat N # 1))) * u)))
               (1 # 3)).
      - apply abl9_Qabs_wd. rewrite <- HuK. ring.
      - exact Hwk1. }
    pose proof (abl9b2_winc_bnd rho
                 (u + qs K * (s * Qinv (Z.of_nat N # 1)))
                 (s * Qinv (Z.of_nat N # 1)) u Hr0 Hr1 Huk Huk1t Hv1) as Hwin.
    pose proof (abl9b2_step_chain rho
                 (u + qs K * (s * Qinv (Z.of_nat N # 1))) u
                 (s * Qinv (Z.of_nat N # 1)) n0
                 Hr0 Hr1 Huk Huk1t Ht Hv1 Hwk Hwk1t Hwin Hdwb) as Hstep.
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
      -- apply abl9b2_qeq_imp_qle. apply qeqT_imp_qeq. apply abl9_Qabs_wd. ring.
      -- apply Qabs_triangle.
    * apply (Qle_trans _
                 (qs K * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0
                  + abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0) _).
      -- apply Qplus_le_compat;
           [exact (QleT'_to_Qle _ _ IHK) | exact (QleT'_to_Qle _ _ Hstep)].
      -- apply abl9b2_qeq_imp_qle. cbn [qs]. ring.
Defined.

Definition abl9b2_k123 (rho : Q) : Q :=
  b3rr_C2 ((1 # 2) * (1 + rho)) + Qinv (1 - rho)
  + 4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
      * Qinv ((1 - rho) * (1 - rho)) * Qinv ((1 - rho) * (1 - rho)).

Definition abl9b2_totbnd (rho s : Q) (N n0 : nat) : Q :=
  abl9b2_k123 rho * (Qabs s * Qabs s) * Qinv (Z.of_nat N # 1)
  + Qabs s * q_pow rho (2 * Nat.succ n0)
  + 2 * Qabs s * Qinv ((1 - rho) * (1 - rho)) * q_pow (1 # 3) (2 * Nat.succ n0).

(* Step-band-times-N normalization identity (algebraic closure via the      *)
(* field reflection; the order chain stays fully explicit).                 *)
Lemma abl9b2_totbnd_eq : forall (M s h P W C2a C2b iR : Q),
  ~ (M == 0) ->
  QeqT (M * (C2a * ((s * Qinv M) * (s * Qinv M)) + (s * Qinv M) * P
             + C2b * ((2 * (s * Qinv M) * h) * (2 * (s * Qinv M) * h))
             + (2 * (s * Qinv M) * h) * W + iR * ((s * Qinv M) * (s * Qinv M))))
       ((C2a + iR + 4 * C2b * h * h) * (s * s * Qinv M)
        + s * P + 2 * s * h * W).
Proof.
  intros M s h P W C2a C2b iR Hnz. apply qeq_imp_qeqT.
  field. exact Hnz.
Defined.

(* C1d. final-shape bridge: |A_n0(u+s) - A_n0(u) - A_n0(s*inv(1+(u+s)u))|    *)
(* <= totbnd (telescope closed at K := N plus endpoint equalities).          *)
Lemma abl9b2_gap_final : forall (rho u s : Q) (N n0 : nat),
  QleT' 0 rho -> QltT rho 1 ->
  (1 <= N)%nat ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho ->
  QleT' (Qabs s) (1 # 4) ->
  QleT' (Qabs (s * Qinv (Z.of_nat N # 1))) ((1 # 2) * (1 - rho)) ->
  QleT' (abl9b2_dwb rho (s * Qinv (Z.of_nat N # 1))) (1 # 3) ->
  QleT' (Qabs (arctan_partial n0 (u + s) - arctan_partial n0 u
             - arctan_partial n0 (s * Qinv (1 + (u + s) * u))))
      (abl9b2_totbnd rho s N n0).
Proof.
  intros rho u s N n0 Hr0 Hr1 HN Hu Hus Hs Ht Hdwb.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  pose proof (abl9b2_tel rho u s N N n0 Hr0 Hr1 HN (Nat.le_refl N)
               Hu Hus Hs Ht Hdwb) as HT.
  assert (HzN : Qlt 0 (Z.of_nat N # 1)) by (unfold Qlt; simpl; lia).
  assert (Hnz : ~ (Z.of_nat N # 1 == 0))
    by (apply (abl9b2_nz_of_pos (Z.of_nat N # 1)
                 (Qlt_to_QltT _ _ HzN))).
  assert (HqsN : (u + qs N * (s * Qinv (Z.of_nat N # 1))) == (u + s)).
  { rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)). field. exact Hnz. }
  assert (HwN : ((u + qs N * (s * Qinv (Z.of_nat N # 1))) - u)
                * Qinv (1 + (u + qs N * (s * Qinv (Z.of_nat N # 1))) * u)
                == s * Qinv (1 + (u + s) * u)).
  { rewrite HqsN. ring. }
  assert (Hwf0 : abl9b2_wf u u == 0) by (unfold abl9b2_wf; ring).
  assert (Hz0 : arctan_partial n0 (abl9b2_wf u u) == 0).
  { transitivity (arctan_partial n0 0).
    - exact (qeqT_imp_qeq _ _
                (b5c_arctan_partial_wd n0 (abl9b2_wf u u) 0 Hwf0)).
    - exact (qeqT_imp_qeq _ _ (abl9b2_ap_zero n0)). }
  assert (Habsplit : Qabs (s * Qinv (Z.of_nat N # 1))
                     == Qabs s * Qinv (Z.of_nat N # 1)).
  { rewrite Qabs_Qmult.
    rewrite (Qabs_pos (Qinv (Z.of_nat N # 1))
               (Qlt_le_weak 0 (Qinv (Z.of_nat N # 1))
                  (Qinv_lt_0_compat (Z.of_nat N # 1) HzN))).
    reflexivity. }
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
  apply Qle_to_QleT'.
  apply (abl9b2_qle_transfer_lP
           (Qabs (arctan_partial n0 (u + s) - arctan_partial n0 u
                  - arctan_partial n0 (s * Qinv (1 + (u + s) * u))))
           (Qabs (arctan_partial n0 (u + qs N * (s * Qinv (Z.of_nat N # 1)))
                  - arctan_partial n0 u
                  - (arctan_partial n0 (abl9b2_wf (u + qs N * (s * Qinv (Z.of_nat N # 1))) u)
                     - arctan_partial n0 (abl9b2_wf u u))))
           (abl9b2_totbnd rho s N n0)).
  - apply qeqT_imp_qeq. apply abl9_Qabs_wd. exact (Qeq_sym _ _ Hgap).
  - apply (Qle_trans _
             (qs N * abl9b2_stepbnd rho (s * Qinv (Z.of_nat N # 1)) n0)
             (abl9b2_totbnd rho s N n0)).
    + exact (QleT'_to_Qle _ _ HT).
    + apply abl9b2_qeq_imp_qle.
      rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
      unfold abl9b2_stepbnd, abl9b2_dwb, abl9b2_totbnd, abl9b2_k123.
      rewrite Habsplit.
      field.
      split.
      * assert (HDpos : Qlt 0 ((1 - rho) * (1 - rho)))
          by (apply (Qmult_lt_0_compat (1 - rho) (1 - rho));
              apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1').
        intros Hz. apply (Qlt_not_le 0 ((1 - rho) * (1 - rho)) HDpos).
        rewrite Hz. apply Qle_refl.
      * exact Hnz.
Defined.

(* C1e. budget closure: under the share assumptions (polynomial band         *)
(* K123*s^2 <= eps*N/6 plus the two decay slots) |gap| <= eps.               *)
Lemma abl9b2_gap_eps : forall (rho u s : Q) (eps : Q) (N n0 : nat),
  QltT 0 eps -> QleT' 0 rho -> QltT rho 1 -> (1 <= N)%nat ->
  QleT' (Qabs u) rho -> QleT' (Qabs (u + s)) rho ->
  QleT' (Qabs s) (1 # 4) ->
  QleT' (Qabs (s * Qinv (Z.of_nat N # 1))) ((1 # 2) * (1 - rho)) ->
  QleT' (abl9b2_dwb rho (s * Qinv (Z.of_nat N # 1))) (1 # 3) ->
  QleT' (abl9b2_k123 rho * (Qabs s * Qabs s))
      ((1 # 6) * eps * (Z.of_nat N # 1)) ->
  QleT' (q_pow rho (2 * Nat.succ n0)) eps ->
  QleT' (q_pow (1 # 3) (2 * Nat.succ n0))
      ((1 # 2) * eps * ((1 - rho) * (1 - rho))) ->
  QleT' (Qabs (arctan_partial n0 (u + s) - arctan_partial n0 u
             - arctan_partial n0 (s * Qinv (1 + (u + s) * u)))) eps.
Proof.
  intros rho u s eps N n0 Heps Hr0 Hr1 HN Hu Hus Hs Ht Hdwb Hpoly HT2 HT4.
  pose proof (QltT_to_Qlt _ _ Heps) as Heps'.
  pose proof (QltT_to_Qlt _ _ Hr1) as Hr1'.
  pose proof (QleT'_to_Qle _ _ Hs) as Hs'.
  pose proof (QleT'_to_Qle _ _ HT2) as HT2'.
  pose proof (QleT'_to_Qle _ _ HT4) as HT4'.
  pose proof (abl9b2_gap_final rho u s N n0 Hr0 Hr1 HN Hu Hus Hs Ht Hdwb) as HG.
  assert (HzN : Qlt 0 (Z.of_nat N # 1)) by (unfold Qlt; simpl; lia).
  assert (Hq04 : Qle 0 (1 # 4)) by (unfold Qle; simpl; lia).
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1').
  assert (HDpos : Qlt 0 ((1 - rho) * (1 - rho)))
    by (apply (Qmult_lt_0_compat (1 - rho) (1 - rho)); exact H1mr).
  assert (HinvD0 : Qle 0 (Qinv ((1 - rho) * (1 - rho))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HDpos).
  assert (Hq03 : Qle 0 (1 # 3)) by (unfold Qle; simpl; lia).
  assert (Qle_refl_ish_0_2 : Qle 0 2) by (unfold Qle; simpl; lia).
  apply Qle_to_QleT'.
  (* Share one: polynomial band (K123*s^2*inv(N#1) <= eps/6). *)
  assert (Hshare1 : Qle (abl9b2_k123 rho * (Qabs s * Qabs s)
                          * Qinv (Z.of_nat N # 1))
                        ((1 # 6) * eps)).
  { exact (QleT'_to_Qle _ _
             (abl9b2_share (abl9b2_k123 rho * (Qabs s * Qabs s))
                ((1 # 6) * eps) (Z.of_nat N # 1)
                (Qlt_to_QltT _ _ HzN) Hpoly)). }
  (* Share two: |s| * rho^(2 n0 + 2) <= eps/4. *)
  assert (Hshare2 : Qle (Qabs s * q_pow rho (2 * Nat.succ n0))
                        ((1 # 4) * eps)).
  { apply (Qle_trans _ ((1 # 4) * q_pow rho (2 * Nat.succ n0)) _).
    - apply (Qmult_le_compat_r (Qabs s) (1 # 4)
               (q_pow rho (2 * Nat.succ n0)));
        [exact Hs' | exact (QleT'_to_Qle _ _ (q_pow_nonneg rho (2 * Nat.succ n0) Hr0))].
    - exact (QleT'_to_Qle _ _
                (b3_qmult_le_l (q_pow rho (2 * Nat.succ n0)) eps (1 # 4)
                   Hq04 HT2')). }
  (* Share three: 2|s|*invD*(1/3)^(2 n0 + 2) <= eps/4. *)
  assert (H02 : Qle 0 2) by (unfold Qle; simpl; lia).
  assert (H2s : Qle (2 * Qabs s) (1 # 2)).
  { apply (Qle_trans _ (2 * (1 # 4)) _).
    - exact (QleT'_to_Qle _ _
                (b3_qmult_le_l (Qabs s) (1 # 4) 2 H02 Hs')).
    - apply abl9b2_qeq_imp_qle. ring. }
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
      + apply (abl9b2_qle_transfer_lP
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
        * exact (QleT'_to_Qle _ _
                    (b3_qmult_le_l (2 * Qabs s) (1 # 2)
                       (Qinv ((1 - rho) * (1 - rho))
                        * q_pow (1 # 3) (2 * Nat.succ n0))
                       (Qmult_le_0_compat (Qinv ((1 - rho) * (1 - rho)))
                          (q_pow (1 # 3) (2 * Nat.succ n0))
                          HinvD0
                          (QleT'_to_Qle _ _
                             (q_pow_nonneg (1 # 3) (2 * Nat.succ n0)
                                (Qle_to_QleT' _ _ Hq03))))
                       H2s)).
        * apply (abl9b2_qle_transfer_lP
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
      + exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l (q_pow (1 # 3) (2 * Nat.succ n0))
                     ((1 # 2) * eps * ((1 - rho) * (1 - rho)))
                     ((1 # 2) * Qinv ((1 - rho) * (1 - rho)))
                     (Qmult_le_0_compat (1 # 2)
                        (Qinv ((1 - rho) * (1 - rho)))
                        (Qle_refl_ish_0_2) HinvD0)
                     HT4')).
      + assert (Hq : ((1 # 2) * Qinv ((1 - rho) * (1 - rho)))
                       * ((1 # 2) * eps * ((1 - rho) * (1 - rho)))
                       == ((1 # 4) * eps)).
        { field. intros Hz. apply (Qlt_not_le 0 ((1 - rho) * (1 - rho))
                                    HDpos).
          rewrite Hz. apply Qle_refl. }
        apply abl9b2_qeq_imp_qle. exact Hq. }
  apply (Qle_trans _ ((2 # 3) * eps) eps).
  - apply (Qle_trans _
             (((1 # 6) * eps) + (((1 # 4) * eps) + ((1 # 4) * eps))) _).
    + apply (Qle_trans _ (abl9b2_totbnd rho s N n0) _).
      * exact (QleT'_to_Qle _ _ HG).
      * apply (abl9b2_qle_transfer_lP (abl9b2_totbnd rho s N n0)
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
    + apply abl9b2_qeq_imp_qle. ring.
  - apply (Qle_trans _ (1 * eps) eps).
    + apply (Qmult_le_compat_r (2 # 3) 1 eps);
        [unfold Qle; simpl; lia | apply Qlt_le_weak; exact Heps'].
    + apply abl9b2_qeq_imp_qle. ring.
Defined.

(* C1f. scaled interior point budget: under the three Nc constraints and     *)
(* the two decay slots the single-coordinate gap is <= eps/2 (gap_eps at     *)
(* rho := k, eps := eps/2).                                                  *)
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
  assert (Heps' : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hk0' : Qlt 0 k) by (apply QltT_to_Qlt; exact Hk0).
  assert (Hk1' : Qlt k 1) by (apply QltT_to_Qlt; exact Hk1).
  assert (Hx' : Qle (Qabs x) (1 # 4)) by (apply QleT'_to_Qle; exact Hx).
  assert (Hu' : Qle (Qabs u) k) by (apply QleT'_to_Qle; exact Hu).
  assert (Hux' : Qle (Qabs (u + x)) k) by (apply QleT'_to_Qle; exact Hux).
  assert (H12' : Qle ((1 # 2) * Qinv (1 - k)) (Z.of_nat Nc # 1))
    by (apply QleT'_to_Qle; exact H12).
  assert (H32' : Qle ((3 # 2) * Qinv ((1 - k) * (1 - k))) (Z.of_nat Nc # 1))
    by (apply QleT'_to_Qle; exact H32).
  assert (Hpoly' : Qle (abl9b2_k123 k * ((1 # 4) * (1 # 4)))
                       (((1 # 12) * eps) * (Z.of_nat Nc # 1)))
    by (apply QleT'_to_Qle; exact Hpoly).
  assert (HT2' : Qle (q_pow k (2 * Nat.succ n0)) ((1 # 2) * eps))
    by (apply QleT'_to_Qle; exact HT2).
  assert (HT4' : Qle (q_pow (1 # 3) (2 * Nat.succ n0))
                      ((1 # 4) * eps * ((1 - k) * (1 - k))))
    by (apply QleT'_to_Qle; exact HT4).
  assert (HzNcT : QltT 0 (Z.of_nat Nc # 1))
    by (apply Qlt_to_QltT; unfold Qlt; simpl; lia).
  assert (HzNc : Qlt 0 (Z.of_nat Nc # 1)) by (unfold Qlt; simpl; lia).
  assert (HnzNc : ~ (Z.of_nat Nc # 1 == 0))
    by (apply (abl9b2_nz_of_pos (Z.of_nat Nc # 1) HzNcT)).
  assert (HinvNc0 : Qle 0 (Qinv (Z.of_nat Nc # 1)))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HzNc).
  assert (Hk0le : Qle 0 k) by (apply Qlt_le_weak; exact Hk0').
  assert (H1mk : Qlt 0 (1 - k))
    by (apply (proj1 (Qlt_minus_iff k 1)); exact Hk1').
  assert (HDk : Qlt 0 ((1 - k) * (1 - k)))
    by (apply (Qmult_lt_0_compat (1 - k) (1 - k)); exact H1mk).
  assert (Hinv1mk0 : Qle 0 (Qinv (1 - k)))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact H1mk).
  assert (HinvDk0 : Qle 0 (Qinv ((1 - k) * (1 - k))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HDk).
  assert (Hnz1mk : ~ (1 - k == 0)) by (apply (abl9b2_nz_of_pos (1 - k) (Qlt_to_QltT _ _ H1mk))).
  assert (HnzDk : ~ ((1 - k) * (1 - k) == 0))
    by (apply (abl9b2_nz_of_pos ((1 - k) * (1 - k)) (Qlt_to_QltT _ _ HDk))).
  (* Constraint one: (1/2) <= Nc#1 * (1-k). *)
  assert (HQ1 : Qle ((1 # 2) * Qinv (1 - k) * (1 - k))
                    ((Z.of_nat Nc # 1) * (1 - k))).
  { apply (Qmult_le_compat_r ((1 # 2) * Qinv (1 - k)) ((Z.of_nat Nc # 1)) (1 - k)).
    - exact H12'.
    - apply Qlt_le_weak. exact H1mk. }
  assert (HQ1e : ((1 # 2) * Qinv (1 - k) * (1 - k)) == (1 # 2)).
  { field. exact Hnz1mk. }
  assert (HQ2 : Qle (1 # 2) ((Z.of_nat Nc # 1) * (1 - k))).
  { apply (abl9b2_qle_transfer_lP (1 # 2)
             ((1 # 2) * Qinv (1 - k) * (1 - k))
             ((Z.of_nat Nc # 1) * (1 - k))).
    - apply Qeq_sym. exact HQ1e.
    - exact HQ1. }
  assert (Hq02 : Qle 0 (1 # 2)) by (unfold Qle; simpl; lia).
  assert (HQ3 : Qle (1 # 4) (((1 # 2) * (1 - k)) * (Z.of_nat Nc # 1))).
  { apply (Qle_trans _ ((1 # 2) * ((Z.of_nat Nc # 1) * (1 - k))) _).
    - exact (QleT'_to_Qle _ _
                (b3_qmult_le_l (1 # 2) ((Z.of_nat Nc # 1) * (1 - k)) (1 # 2)
                   Hq02 HQ2)).
    - apply (abl9b2_qle_transfer_lP
               ((1 # 2) * ((Z.of_nat Nc # 1) * (1 - k)))
               (((1 # 2) * (1 - k)) * (Z.of_nat Nc # 1))
               (((1 # 2) * (1 - k)) * (Z.of_nat Nc # 1))).
      + ring.
      + apply Qle_refl. }
  (* Constraint two: (3/2) <= Nc#1 * Dk. *)
  assert (HQ4 : Qle ((3 # 2) * Qinv ((1 - k) * (1 - k)) * ((1 - k) * (1 - k)))
                    ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))).
  { apply (Qmult_le_compat_r ((3 # 2) * Qinv ((1 - k) * (1 - k)))
             ((Z.of_nat Nc # 1)) ((1 - k) * (1 - k))).
    - exact H32'.
    - apply Qlt_le_weak. exact HDk. }
  assert (HQ4e : ((3 # 2) * Qinv ((1 - k) * (1 - k)) * ((1 - k) * (1 - k)))
                 == (3 # 2)).
  { field. exact Hnz1mk. }
  assert (HQ5 : Qle (3 # 2) ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))).
  { apply (abl9b2_qle_transfer_lP (3 # 2)
             ((3 # 2) * Qinv ((1 - k) * (1 - k)) * ((1 - k) * (1 - k)))
             ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))).
    - apply Qeq_sym. exact HQ4e.
    - exact HQ4. }
  assert (Hslot1 : forall x0 : Q, QleT' (Qabs x0) (1 # 4) ->
    QleT' (Qabs (x0 * Qinv (Z.of_nat Nc # 1))) ((1 # 2) * (1 - k))).
  { intros x0 Hx0.
    assert (Habsp : Qabs (x0 * Qinv (Z.of_nat Nc # 1))
                    == Qabs x0 * Qinv (Z.of_nat Nc # 1)).
    { rewrite Qabs_Qmult.
      rewrite (Qabs_pos (Qinv (Z.of_nat Nc # 1)) HinvNc0). reflexivity. }
    apply (abl9b2_qle_transfer_l
             (Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
             (Qabs x0 * Qinv (Z.of_nat Nc # 1))
             ((1 # 2) * (1 - k))).
    - exact (qeq_imp_qeqT _ _ Habsp).
    - apply Qle_to_QleT'.
      apply (Qle_trans _ ((1 # 4) * Qinv (Z.of_nat Nc # 1)) _).
      + apply (Qmult_le_compat_r (Qabs x0) (1 # 4)
                 (Qinv (Z.of_nat Nc # 1)));
          [apply QleT'_to_Qle; exact Hx0 | exact HinvNc0].
      + exact (QleT'_to_Qle _ _
                  (abl9b2_share (1 # 4) ((1 # 2) * (1 - k))
                     (Z.of_nat Nc # 1) HzNcT (Qle_to_QleT' _ _ HQ3))). }
  assert (Hq0v2 : Qle 0 2) by (unfold Qle; simpl; lia).
  assert (Hq0v3 : Qle 0 (1 # 3)) by (unfold Qle; simpl; lia).
  assert (Hslot2 : forall x0 : Q, QleT' (Qabs x0) (1 # 4) ->
    QleT' (abl9b2_dwb k (x0 * Qinv (Z.of_nat Nc # 1))) (1 # 3)).
  { intros x0 Hx0.
    assert (Habsp : Qabs (x0 * Qinv (Z.of_nat Nc # 1))
                    == Qabs x0 * Qinv (Z.of_nat Nc # 1)).
    { rewrite Qabs_Qmult.
      rewrite (Qabs_pos (Qinv (Z.of_nat Nc # 1)) HinvNc0). reflexivity. }
    assert (Hx0r : Qle (Qabs x0 * Qinv (Z.of_nat Nc # 1))
                       ((1 # 4) * Qinv (Z.of_nat Nc # 1))).
    { apply (Qmult_le_compat_r (Qabs x0) (1 # 4) (Qinv (Z.of_nat Nc # 1)));
        [apply QleT'_to_Qle; exact Hx0 | exact HinvNc0]. }
    assert (H2t : Qle (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
                       ((1 # 2) * Qinv (Z.of_nat Nc # 1))).
    { apply (Qle_trans _ (2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1))) _).
      - apply (abl9b2_qle_transfer_lP
                 (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
                 (2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1)))
                 (2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1)))).
        + assert (H2ab : (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1))
                          == 2 * (Qabs x0 * Qinv (Z.of_nat Nc # 1)))%Q).
          { rewrite Habsp. reflexivity. }
          exact H2ab.
        + apply Qle_refl.
      - apply (Qle_trans _ (2 * ((1 # 4) * Qinv (Z.of_nat Nc # 1))) _).
        + exact (QleT'_to_Qle _ _
                    (b3_qmult_le_l (Qabs x0 * Qinv (Z.of_nat Nc # 1))
                       ((1 # 4) * Qinv (Z.of_nat Nc # 1)) 2 Hq0v2 Hx0r)).
        + apply abl9b2_qeq_imp_qle. ring. }
    unfold abl9b2_dwb.
    apply Qle_to_QleT'.
    apply (Qle_trans _ ((1 # 2) * Qinv (Z.of_nat Nc # 1)
                          * Qinv ((1 - k) * (1 - k)))
                       (1 # 3)).
    * apply (Qmult_le_compat_r (2 * Qabs (x0 * Qinv (Z.of_nat Nc # 1)))
               ((1 # 2) * Qinv (Z.of_nat Nc # 1))
               (Qinv ((1 - k) * (1 - k)))).
      -- exact H2t.
      -- exact HinvDk0.
    * apply (Qle_trans _
                 (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                   * Qinv ((1 - k) * (1 - k)))
                  * (3 # 2))
                 (1 # 3)).
      -- assert (Hf3 : ((1 # 2) * Qinv (Z.of_nat Nc # 1)
                         * Qinv ((1 - k) * (1 - k)))
                        == (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                             * Qinv ((1 - k) * (1 - k)))
                            * (3 # 2))).
         { field. split; [exact Hnz1mk | exact HnzNc]. }
         apply abl9b2_qeq_imp_qle. exact Hf3.
      -- apply (Qle_trans _
                   (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                     * Qinv ((1 - k) * (1 - k)))
                    * ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k))))
                   (1 # 3)).
         ++ exact (QleT'_to_Qle _ _
                     (b3_qmult_le_l (3 # 2)
                        ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k)))
                        ((1 # 3) * Qinv (Z.of_nat Nc # 1)
                         * Qinv ((1 - k) * (1 - k)))
                        (Qmult_le_0_compat
                           ((1 # 3) * Qinv (Z.of_nat Nc # 1))
                           (Qinv ((1 - k) * (1 - k)))
                           (Qmult_le_0_compat (1 # 3)
                              (Qinv (Z.of_nat Nc # 1)) Hq0v3 HinvNc0)
                           HinvDk0)
                        HQ5)).
         ++ assert (Hf4 : (((1 # 3) * Qinv (Z.of_nat Nc # 1)
                             * Qinv ((1 - k) * (1 - k)))
                            * ((Z.of_nat Nc # 1) * ((1 - k) * (1 - k))))
                           == (1 # 3)).
            { field. split; [exact Hnz1mk | exact HnzNc]. }
            apply abl9b2_qeq_imp_qle. exact Hf4. }
  assert (Hb2 : Qlt 0 ((1 # 2) * (1 + k))).
  { apply (Qmult_lt_0_compat (1 # 2) (1 + k)).
    - unfold Qlt. simpl. lia.
    - apply (Qlt_le_trans 0 1 (1 + k)).
      + unfold Qlt. simpl. lia.
      + apply (abl9b2_qle_transfer_lP 1 (1 + 0) (1 + k)).
        * ring.
        * apply (Qplus_le_compat 1 1 0 k);
            [apply Qle_refl | exact Hk0le]. }
  assert (Hc2 : Qlt ((1 # 2) * (1 + k)) 1).
  { apply QltT_to_Qlt.
    apply (abl9_Qlt_transfer_r ((1 # 2) * (1 + k)) ((1 # 2) * (1 + 1)) 1).
    - ring.
    - apply QltT_to_Qlt.
      apply (abl9_QltT_transfer_l ((1 + k) * (1 # 2)) ((1 # 2) * (1 + k))
                 ((1 # 2) * (1 + 1))).
      + ring.
      + apply (abl9_Qlt_transfer_r ((1 + k) * (1 # 2)) ((1 + 1) * (1 # 2))
                 ((1 # 2) * (1 + 1))).
        * ring.
        * apply (Qmult_lt_compat_r (1 + k) (1 + 1) (1 # 2)).
          -- unfold Qlt. simpl. lia.
          -- apply (proj2 (Qplus_lt_r k 1 1)). exact Hk1'. }
  assert (Hb23le : Qle 0 ((1 # 2) * (1 + (1 # 3))))
    by (unfold Qle; simpl; lia).
  assert (Hb23lt : Qlt ((1 # 2) * (1 + (1 # 3))) 1)
    by (unfold Qlt; simpl; lia).
  assert (Hk123_0 : Qle 0 (abl9b2_k123 k)).
  { unfold abl9b2_k123.
    apply (Qplus_le_compat 0
             (b3rr_C2 ((1 # 2) * (1 + k)) + Qinv (1 - k)) 0
             (4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
              * Qinv ((1 - k) * (1 - k)) * Qinv ((1 - k) * (1 - k)))).
    - apply (Qplus_le_compat 0 (b3rr_C2 ((1 # 2) * (1 + k))) 0
               (Qinv (1 - k))).
      + exact (QleT'_to_Qle _ _
                  (b3rr_C2_0 ((1 # 2) * (1 + k))
                     (Qlt_le_weak 0 ((1 # 2) * (1 + k)) Hb2) Hc2)).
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
          -- exact (QleT'_to_Qle _ _
                       (b3rr_C2_0 ((1 # 2) * (1 + (1 # 3))) Hb23le Hb23lt)).
        * exact HinvDk0.
      + exact HinvDk0. }
  assert (Hslot3 : QleT' (abl9b2_k123 k * (Qabs x * Qabs x))
                       (((1 # 6) * ((1 # 2) * eps)) * (Z.of_nat Nc # 1))).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (abl9b2_k123 k * ((1 # 4) * (1 # 4))) _).
    - apply (Qmult_le_compat_nonneg (abl9b2_k123 k) (abl9b2_k123 k)
               (Qabs x * Qabs x) ((1 # 4) * (1 # 4))).
      + split; [exact Hk123_0 | apply Qle_refl].
      + split.
        * apply (Qmult_le_0_compat (Qabs x) (Qabs x));
            [apply Qabs_nonneg | apply Qabs_nonneg].
        * apply (Qmult_le_compat_nonneg (Qabs x) (1 # 4) (Qabs x) (1 # 4)).
          ++ split; [apply Qabs_nonneg | exact Hx'].
          ++ split; [apply Qabs_nonneg | exact Hx'].
    - apply (Qle_trans _ (((1 # 12) * eps) * (Z.of_nat Nc # 1)) _).
      + exact Hpoly'.
      + apply abl9b2_qeq_imp_qle. ring. }
  assert (Ht4t : QleT' (q_pow (1 # 3) (2 * Nat.succ n0))
                       (((1 # 2) * ((1 # 2) * eps)) * ((1 - k) * (1 - k)))).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ ((1 # 4) * eps * ((1 - k) * (1 - k))) _).
    - exact HT4'.
    - apply abl9b2_qeq_imp_qle. ring. }
  assert (Hhep : Qlt 0 ((1 # 2) * eps)).
  { apply (Qmult_lt_0_compat (1 # 2) eps).
    - unfold Qlt. simpl. lia.
    - exact Heps'. }
  exact (abl9b2_gap_eps k u x ((1 # 2) * eps) Nc n0
           (Qlt_to_QltT _ _ Hhep)
           (Qle_to_QleT' _ _ Hk0le)
           Hk1
           HNc
           Hu
           Hux
           Hx
           (Hslot1 x Hx)
           (Hslot2 x Hx)
           Hslot3
           HT2
           Ht4t).
Defined.

(* C2. scaled-pair gap uniform-convergence certificate (the certificate slot *)
(*     shape of the Section B skeleton): the interior corridor plus the      *)
(*     point budget instantiate pointwise at coordinate n, giving           *)
(*     |gap_pt n| < eps for n >= N0.                                        *)
Lemma abl9b2_scaled_gap_conv : forall (y hh : Real) (k : Q) (N4 : nat)
  (Hy : forall n : nat, QleT' (Qabs (projT1 y n)) 1)
  (Hh4 : real_lt (real_abs hh) (real_const (1 # 4)))
  (Hyh : forall n : nat, QleT' (Qabs (projT1 (real_plus y hh) n)) 1)
  (Hk0 : QltT 0 k) (Hk1 : QltT k 1)
  (Hky : forall n : nat, QleT' (Qabs (projT1 y n)) k)
  (Hkyh : forall n : nat, QleT' (Qabs (projT1 y n + projT1 hh n)) k),
  forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    QltT (Qabs (abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n)) eps).
Proof.
  intros y hh k N4 Hy Hh4 Hyh Hk0 Hk1 Hky Hkyh eps Heps.
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hk0' : Qlt 0 k) by (apply QltT_to_Qlt; exact Hk0).
  assert (Hk1' : Qlt k 1) by (apply QltT_to_Qlt; exact Hk1).
  assert (Hhep : Qlt 0 ((1 # 2) * eps)).
  { apply (Qmult_lt_0_compat (1 # 2) eps).
    - unfold Qlt. simpl. lia.
    - exact Hepsq. }
  destruct (abl9b_h_abs_tail hh Hh4) as [N4' HN4'].
  assert (HN4le : forall n : nat, NatLe N4' n ->
    Qle (Qabs (projT1 hh n)) (1 # 4)).
  { intros n Hn. apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (HN4' n Hn)). }
  assert (Hk0le : Qle 0 k) by (apply Qlt_le_weak; exact Hk0').
  assert (Qle_refl_h43 : Qle 0 (4 # 3)) by (unfold Qle; simpl; lia).
  assert (Qle_refl_h116 : Qle 0 (1 # 16)) by (unfold Qle; simpl; lia).
  assert (Hq034 : Qle 0 (3 # 4)) by (unfold Qle; simpl; lia).
  assert (Qle_0_1_std : Qle 0 1) by (exact (QleT'_to_Qle _ _ Qle_0_1)).
  assert (H1mk : Qlt 0 (1 - k))
    by (apply (proj1 (Qlt_minus_iff k 1)); exact Hk1').
  assert (HDk : Qlt 0 ((1 - k) * (1 - k)))
    by (apply (Qmult_lt_0_compat (1 - k) (1 - k)); exact H1mk).
  assert (Hnz1mk : ~ (1 - k == 0))
    by (apply (abl9b2_nz_of_pos (1 - k) (Qlt_to_QltT _ _ H1mk))).
  assert (HnzDk : ~ ((1 - k) * (1 - k) == 0))
    by (apply (abl9b2_nz_of_pos ((1 - k) * (1 - k)) (Qlt_to_QltT _ _ HDk))).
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
        + exact (abl9b2_qle_transfer_lP 1 (1 + 0) (1 + k)
                   (eq_refl : (1 == 1 + 0)%Q)
                   (Qplus_le_compat 1 1 0 k (Qle_refl 1) Hk0le)). }
    assert (Hc2 : Qlt ((1 # 2) * (1 + k)) 1).
    { apply QltT_to_Qlt.
      apply (abl9_Qlt_transfer_r ((1 # 2) * (1 + k)) ((1 # 2) * (1 + 1)) 1).
      - ring.
      - apply QltT_to_Qlt.
        apply (abl9_QltT_transfer_l ((1 + k) * (1 # 2)) ((1 # 2) * (1 + k))
                   ((1 # 2) * (1 + 1))).
        + ring.
        + apply (abl9_Qlt_transfer_r ((1 + k) * (1 # 2)) ((1 + 1) * (1 # 2))
                   ((1 # 2) * (1 + 1))).
          * ring.
          * apply (Qmult_lt_compat_r (1 + k) (1 + 1) (1 # 2)).
            -- unfold Qlt. simpl. lia.
            -- apply (proj2 (Qplus_lt_r k 1 1)). exact Hk1'. }
    assert (Hle_h36 : Qle 0 ((1 # 2) * (1 + (1 # 3))))
      by (unfold Qle; simpl; lia).
    assert (Hlt_h36 : Qlt ((1 # 2) * (1 + (1 # 3))) 1)
      by (unfold Qlt; simpl; lia).
    unfold abl9b2_k123.
    apply (Qplus_le_compat 0
             (b3rr_C2 ((1 # 2) * (1 + k)) + Qinv (1 - k)) 0
             (4 * b3rr_C2 ((1 # 2) * (1 + (1 # 3)))
              * Qinv ((1 - k) * (1 - k)) * Qinv ((1 - k) * (1 - k)))).
    - apply (Qplus_le_compat 0 (b3rr_C2 ((1 # 2) * (1 + k))) 0
               (Qinv (1 - k))).
      + exact (QleT'_to_Qle _ _
                  (b3rr_C2_0 ((1 # 2) * (1 + k))
                     (Qlt_le_weak 0 ((1 # 2) * (1 + k)) Hb2) Hc2)).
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
          -- exact (QleT'_to_Qle _ _
                       (b3rr_C2_0 ((1 # 2) * (1 + (1 # 3)))
                          Hle_h36 Hlt_h36)).
        * exact HinvDk0.
      + exact HinvDk0. }
  (* Nc witness: the Q-archimedean property at the positive request        *)
  (* R := 1 + (1/2)*inv(1-k) + (3/2)*invDk + (3/8)*k123*inv(eps/2).        *)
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
    - apply (abl9b2_qle_transfer_lP 1 (1 + 0)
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
  { exact (qeqT_imp_qeq _ _ (abl9b2_qeqT_sym _ _ (positive_nat_Z p))). }
  assert (HRle : Qle (1 + (1 # 2) * Qinv (1 - k)
                       + (3 # 2) * Qinv ((1 - k) * (1 - k))
                       + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
                     ((Z.of_nat (Pos.to_nat p) # 1))).
  { apply Qlt_le_weak. exact (QltT_to_Qlt _ _
             (abl9_Qlt_transfer_r _ _ _ HNcp Hp)). }
  set (Nc := Pos.to_nat p) in *.
  assert (HNc1 : (1 <= Nc)%nat).
  { unfold Nc. pose proof (Pos2Nat.is_pos p). lia. }
  assert (HzNc : Qlt 0 ((Z.of_nat Nc) # 1)) by (unfold Qlt; simpl; lia).
  assert (HzNcT : QltT 0 ((Z.of_nat Nc) # 1))
    by (apply Qlt_to_QltT; exact HzNc).
  assert (HnzNc : ~ ((Z.of_nat Nc) # 1 == 0))
    by (apply (abl9b2_nz_of_pos ((Z.of_nat Nc) # 1) HzNcT)).
  assert (HinvNc0 : Qle 0 (Qinv ((Z.of_nat Nc) # 1)))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HzNc).
  assert (HRsum : forall A0 B0 C0 : Q,
    Qle 0 B0 -> Qle 0 C0 -> Qle A0 (1 + A0 + B0 + C0)).
  { intros A0 B0 C0 HB0 HC0.
    assert (HBC : Qle 0 (B0 + C0)).
    { apply (Qplus_le_compat 0 B0 0 C0); assumption. }
    apply (Qle_trans _ (A0 + (1 + B0 + C0)) _).
    - exact (QleT'_to_Qle _ _
                (abl9b_q_self_plus_le A0 (1 + B0 + C0)
                   (Qle_to_QleT' 0 (1 + B0 + C0)
                      (Qle_trans 0 (1 + B0) (1 + B0 + C0)
                         (Qplus_le_compat 0 1 0 B0
                            (QleT'_to_Qle _ _ Qle_0_1) HB0)
                         (QleT'_to_Qle _ _
                            (abl9b_q_self_plus_le (1 + B0) C0
                               (Qle_to_QleT' _ _ HC0))))))).
    - apply (abl9b2_qle_transfer_lP (A0 + (1 + B0 + C0))
               (1 + A0 + B0 + C0) (1 + A0 + B0 + C0)).
      + ring.
      + apply Qle_refl. }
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
  assert (H12' : Qle ((1 # 2) * Qinv (1 - k)) ((Z.of_nat Nc) # 1)).
  { apply (Qle_trans _ (1 + (1 # 2) * Qinv (1 - k)
                          + (3 # 2) * Qinv ((1 - k) * (1 - k))
                          + (3 # 8) * abl9b2_k123 k
                          * Qinv ((1 # 2) * eps)) _).
    - exact (HRsum ((1 # 2) * Qinv (1 - k))
               ((3 # 2) * Qinv ((1 - k) * (1 - k)))
               ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
                Hcomp2 Hcomp3).
    - exact HRle. }
  assert (H32' : Qle ((3 # 2) * Qinv ((1 - k) * (1 - k)))
                     ((Z.of_nat Nc) # 1)).
  { apply (Qle_trans _ (1 + (3 # 2) * Qinv ((1 - k) * (1 - k))
                          + (3 # 8) * abl9b2_k123 k
                          * Qinv ((1 # 2) * eps)
                          + (1 # 2) * Qinv (1 - k)) _).
    - exact (HRsum ((3 # 2) * Qinv ((1 - k) * (1 - k)))
               ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
                ((1 # 2) * Qinv (1 - k)) Hcomp3 Hcomp1).
    - apply (abl9b2_qle_transfer_lP
               (1 + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps)
                + (1 # 2) * Qinv (1 - k))
               (1 + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
               ((Z.of_nat Nc) # 1)).
      + ring.
      + exact HRle. }
  destruct (b3rr_qdecay k ((1 # 2) * eps) Hk0le Hk1' Hhep) as [Nq1 Hq1].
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
  assert (Hcomp3le : Qle ((3 # 4) * abl9b2_k123 k * Qinv eps)
                          ((Z.of_nat Nc) # 1)).
  { assert (HC3 : Qle 0 ((3 # 4) * abl9b2_k123 k * Qinv eps)).
    { apply (Qmult_le_0_compat ((3 # 4) * abl9b2_k123 k) (Qinv eps)).
      - apply (Qmult_le_0_compat (3 # 4) (abl9b2_k123 k));
          [unfold Qle; simpl; lia | exact Hk123_0].
      - apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hepsq. }
    assert (HRle3 : Qle (1 + (3 # 4) * abl9b2_k123 k * Qinv eps
                          + (1 # 2) * Qinv (1 - k)
                          + (3 # 2) * Qinv ((1 - k) * (1 - k)))
                        ((Z.of_nat Nc) # 1)).
    { apply (abl9b2_qle_transfer_lP
               (1 + (3 # 4) * abl9b2_k123 k * Qinv eps
                + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k)))
               (1 + (1 # 2) * Qinv (1 - k)
                + (3 # 2) * Qinv ((1 - k) * (1 - k))
                + (3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))
               ((Z.of_nat Nc) # 1)).
      - assert (Hfe : ((3 # 4) * abl9b2_k123 k * Qinv eps)
                      == ((3 # 8) * abl9b2_k123 k * Qinv ((1 # 2) * eps))).
        { field. apply (abl9b2_nz_of_pos eps Heps). }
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
  { assert (Hstep1 : Qle ((3 # 4) * abl9b2_k123 k)
                       (((Z.of_nat Nc) # 1) * eps)).
    { apply (Qle_trans _ ((3 # 4) * abl9b2_k123 k * Qinv eps * eps) _).
      - apply (abl9b2_qle_transfer_lP ((3 # 4) * abl9b2_k123 k)
                 ((3 # 4) * abl9b2_k123 k * Qinv eps * eps)
                 ((3 # 4) * abl9b2_k123 k * Qinv eps * eps)).
        { assert (Hf : ((3 # 4) * abl9b2_k123 k)
                       == ((3 # 4) * abl9b2_k123 k * Qinv eps * eps)).
          { field. apply (abl9b2_nz_of_pos eps Heps). }
          exact Hf. }
        { apply Qle_refl. }
      - exact (Qmult_le_compat_r
                  ((3 # 4) * abl9b2_k123 k * Qinv eps)
                  ((Z.of_nat Nc) # 1) eps Hcomp3le
                  (Qlt_le_weak 0 eps Hepsq)). }
    assert (Hstep2 : Qle (abl9b2_k123 k)
                       ((4 # 3) * (((Z.of_nat Nc) # 1) * eps))).
    { apply (abl9b2_qle_transfer_lP (abl9b2_k123 k)
               ((4 # 3) * ((3 # 4) * abl9b2_k123 k))
               ((4 # 3) * (((Z.of_nat Nc) # 1) * eps))).
      - ring.
      - exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l ((3 # 4) * abl9b2_k123 k)
                     (((Z.of_nat Nc) # 1) * eps) (4 # 3)
                     (Qle_refl_h43) Hstep1)). }
    apply Qle_to_QleT'.
    apply (Qle_trans _ ((1 # 16) * ((4 # 3) * (((Z.of_nat Nc) # 1) * eps))) _).
    + apply (abl9b2_qle_transfer_lP
               (abl9b2_k123 k * ((1 # 4) * (1 # 4)))
               ((1 # 16) * abl9b2_k123 k)
               ((1 # 16) * ((4 # 3) * (((Z.of_nat Nc) # 1) * eps)))).
      * ring.
      * exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l (abl9b2_k123 k)
                     ((4 # 3) * (((Z.of_nat Nc) # 1) * eps)) (1 # 16)
                     (Qle_refl_h116) Hstep2)).
    + apply abl9b2_qeq_imp_qle. ring. }
  destruct (real_inv_proj (real_plus real_one
             (real_mult (real_plus y hh) y))
             (abl9b_dom_pos y hh Hy Hh4)) as [Ninv HNinv].
  exists (N4' + Ninv + Pos.to_nat p + Nq1 + Nq2)%nat. intros n Hn.
  apply (NatLe_drop (N4' + Ninv + Pos.to_nat p + Nq1 + Nq2) n) in Hn.
  assert (Hn4 : (N4' <= n)%nat) by lia.
  assert (Hninv : (Ninv <= n)%nat) by lia.
  assert (Hn4L : NatLe N4' n) by (apply NatLe_lift; exact Hn4).
  assert (HNq1 : (Nq1 <= 2 * Nat.succ n)%nat).
  { destruct n as [| n'].
    - simpl. lia.
    - simpl. lia. }
  assert (HNq2 : (Nq2 <= 2 * Nat.succ n)%nat).
  { destruct n as [| n'].
    - simpl. lia.
    - simpl. lia. }
  (* Pointwise domain facts and the w value chain. *)
  assert (Hx' : QleT' (Qabs (projT1 hh n)) (1 # 4)).
  { apply Qle_to_QleT'. exact (HN4le n (NatLe_lift N4' n Hn4)). }
  assert (Hu' : QleT' (Qabs (projT1 y n)) k) by (exact (Hky n)).
  assert (Hux' : QleT' (Qabs (projT1 y n + projT1 hh n)) k) by (exact (Hkyh n)).
  assert (HDproj : projT1 (real_plus real_one
                            (real_mult (real_plus y hh) y)) n
                   == 1 + ((projT1 y n + projT1 hh n) * projT1 y n)).
  { rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                  (real_mult (real_plus y hh) y) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus y hh) y n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj y hh n)).
    cbn [projT1 real_one]. ring. }
  assert (HD1 : Qle (Qabs (projT1 y n)) 1).
  { apply (Qle_trans _ k 1 (QleT'_to_Qle _ _ (Hky n)) (Qlt_le_weak k 1 Hk1')). }
  assert (HD34 : Qle (3 # 4) (projT1 (real_plus real_one
                          (real_mult (real_plus y hh) y)) n)).
  { rewrite HDproj.
    exact (QleT'_to_Qle _ _
              (abl9b_q_dom34 (projT1 y n) (projT1 hh n)
                 (Hy n) (HN4' n Hn4L))). }
  assert (Hwv : projT1 (abl9b_w y hh (abl9b_dom_pos y hh Hy Hh4)) n
                == projT1 hh n
                   * Qinv (projT1 (real_plus real_one
                        (real_mult (real_plus y hh) y)) n)).
  { unfold abl9b_w.
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj hh
               (real_inv_pos (real_plus real_one
                  (real_mult (real_plus y hh) y))
                 (abl9b_dom_pos y hh Hy Hh4)) n)).
    apply Qmult_comp.
    - reflexivity.
    - exact (qeqT_imp_qeq _ _ (HNinv n (NatLe_lift Ninv n Hninv))). }
  assert (Hw13 : QleT' (Qabs (projT1 (abl9b_w y hh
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
                (Qle_to_QleT' _ _ HD34) (HN4' n Hn4L)) as [Hb43 Hb13].
    exact (abl9b2_qle_transfer_l
             (Qabs (projT1 (abl9b_w y hh
                      (abl9b_dom_pos y hh Hy Hh4)) n))
             (Qabs (projT1 hh n
                    * Qinv (projT1 (real_plus real_one
                         (real_mult (real_plus y hh) y)) n)))
             (1 # 3)
             (qeq_imp_qeqT _ _ Hab) Hb13). }
  assert (Hwcid : QeqT (projT1 (abl9b_wc y hh (abl9b_dom_pos y hh Hy Hh4)) n)
                  (projT1 (abl9b_w y hh
                       (abl9b_dom_pos y hh Hy Hh4)) n)).
  { exact (abl9b_wc_id_pt (abl9b_w y hh (abl9b_dom_pos y hh Hy Hh4)) n
             Hw13). }
  assert (HT2' : QleT' (q_pow k (2 * Nat.succ n)%nat) ((1 # 2) * eps)).
  { exact (Hq1 (2 * Nat.succ n)%nat (NatLe_lift Nq1 (2 * Nat.succ n) HNq1)). }
  assert (HT4' : QleT' (q_pow (1 # 3) (2 * Nat.succ n)%nat)
                       ((1 # 4) * eps * ((1 - k) * (1 - k)))).
  { exact (Hq2 (2 * Nat.succ n)%nat (NatLe_lift Nq2 (2 * Nat.succ n) HNq2)). }
  assert (Hpt : QleT' (Qabs (arctan_partial n
                             (projT1 y n + projT1 hh n)
                             - arctan_partial n (projT1 y n)
                             - arctan_partial n (projT1 hh n
                                 * Qinv (1 + (projT1 y n + projT1 hh n)
                                          * projT1 y n))))
                    ((1 # 2) * eps)).
  { exact (abl9b2_scaled_point_bnd k (Pos.to_nat p) n
             (projT1 y n) (projT1 hh n) eps
             Heps Hk0 Hk1 HNc1 Hx' Hu' Hux'
             (Qle_to_QleT' _ _ H12') (Qle_to_QleT' _ _ H32') Hpoly' HT2' HT4'). }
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
    rewrite (qeqT_imp_qeq _ _ Hwcid).
    rewrite Hwv.
    rewrite HDproj.
    ring. }
  assert (Hhalf : QltT ((1 # 2) * eps) eps).
  { apply (abl9_Qlt_transfer_r ((1 # 2) * eps) (1 * eps) eps).
    - ring.
    - apply (Qmult_lt_compat_r (1 # 2) 1 eps).
      + exact Hepsq.
      + unfold Qlt. simpl. lia. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans (Qabs (abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n))
           ((1 # 2) * eps) eps).
  - exact (abl9b2_qle_transfer_lP
             (Qabs (abl9_atan_diff_gap_pt y hh Hy Hh4 Hyh n))
             (Qabs (arctan_partial n (projT1 y n + projT1 hh n)
                    - arctan_partial n (projT1 y n)
                    - arctan_partial n (projT1 hh n
                        * Qinv (1 + (projT1 y n + projT1 hh n)
                                 * projT1 y n))))
             ((1 # 2) * eps)
             (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ Hgapeq))
             (QleT'_to_Qle _ _ Hpt)).
  - exact (QltT_to_Qlt _ _ Hhalf).
Defined.

(* ============================================================ *)
(* Section D: interior main formula (the S3 exit face): under     *)
(* the strengthened domain |x_n| <= rho < 1 (parameterized) with  *)
(* endpoint |x_n + h_n| <= rho, the main formula real_eq closes   *)
(* by feeding the Section C2 certificate into the Section B       *)
(* skeleton certificate slot.                                     *)
(* ============================================================ *)
Lemma abl9b2_inpoint_formula :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  forall (rho : Q), QltT 0 rho -> QltT rho 1 ->
  (forall n : nat, QleT' (Qabs (projT1 x n)) rho) ->
  (forall n : nat, QleT' (Qabs (projT1 x n + projT1 h n)) rho) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx h Hh4 Hxh rho Hr0 Hr1 Hxr Hxhr.
  apply (abl9_atan_diff_formula_skel x Hx h Hh4 Hxh).
  intros eps Heps.
  exact (abl9b2_scaled_gap_conv x h rho 0%nat Hx Hh4 Hxh Hr0 Hr1 Hxr Hxhr
           eps Heps).
Defined.

(* ============================================================ *)
(* Section E0: pointwise agreement of the scaled-pair w sequence  *)
(* under the dom_pos certificate (used by Sections B and D) and   *)
(* the sca_Hd certificate (the ext_ws family); agreement holds on *)
(* the double tail domain (max of the h-tail witness and the      *)
(* reciprocal witness).  Early-stage certificate divergence does  *)
(* not enter: the semantics is tail-only.                         *)
(* ============================================================ *)
Lemma abl9b2_ws_dom_eq : forall (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hh4s : real_lt (real_abs (abl9b_ext_xsc m h)) (real_const (1 # 4)))
  (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 h n)) (1 # 4)),
  sigT (fun Nd : nat => forall n : nat, (Nat.max N4 Nd <= n)%nat ->
    QeqT (projT1 (abl9b_w (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
              (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                 (abl9b_ext_km_cwu m x Hx) Hh4s)) n)
         (projT1 (abl9b_ext_ws m x h N4 HN4 Hx Hxh) n)).
Proof.
  intros m x h Hx Hxh Hh4s N4 HN4.
  destruct (real_inv_proj (real_plus real_one
             (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m h))
                        (abl9b_ext_xsc m x)))
             (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                (abl9b_ext_km_cwu m x Hx) Hh4s)) as [Nd HNd].
  exists Nd. intros n Hn.
  assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
  assert (Hnd : (Nd <= n)%nat) by lia.
  apply qeq_imp_qeqT.
  (* Left side: the dom_pos-form w_n == km(S m) * h_n * inv(D_n). *)
  assert (HL : projT1 (abl9b_w (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                          (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                             (abl9b_ext_km_cwu m x Hx) Hh4s)) n
               == abl9b_ext_km (Datatypes.S m) * projT1 h n
                  * Qinv (projT1 (real_plus real_one
                        (real_mult (real_plus (abl9b_ext_xsc m x)
                                     (abl9b_ext_xsc m h))
                                    (abl9b_ext_xsc m x))) n)).
  { unfold abl9b_w.
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (abl9b_ext_xsc m h)
               (real_inv_pos (real_plus real_one
                  (real_mult (real_plus (abl9b_ext_xsc m x)
                               (abl9b_ext_xsc m h))
                              (abl9b_ext_xsc m x)))
                 (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                    (abl9b_ext_km_cwu m x Hx) Hh4s)) n)).
    rewrite (qeqT_imp_qeq _ _ (HNd n (NatLe_lift Nd n Hnd))).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m h n)).
    reflexivity. }
  (* D_n projection value. *)
  assert (HDp : projT1 (real_plus real_one
                   (real_mult (real_plus (abl9b_ext_xsc m x)
                                (abl9b_ext_xsc m h))
                              (abl9b_ext_xsc m x))) n
                == 1 + (abl9b_ext_km (Datatypes.S m) * projT1 x n
                        + abl9b_ext_km (Datatypes.S m) * projT1 h n)
                       * (abl9b_ext_km (Datatypes.S m) * projT1 x n)).
  { rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                  (real_mult (real_plus (abl9b_ext_xsc m x)
                               (abl9b_ext_xsc m h))
                              (abl9b_ext_xsc m x)) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj
                  (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m h))
                  (abl9b_ext_xsc m x) n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (abl9b_ext_xsc m x)
                  (abl9b_ext_xsc m h) n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m x n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m h n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    cbn [projT1 real_one]. ring. }
  rewrite HL. rewrite HDp.
  rewrite (qeqT_imp_qeq _ _
             (abl9b_ext_ws_proj m x h N4 HN4 Hx Hxh n Hn4)).
  assert (HD2 : 1 + (abl9b_ext_km (Datatypes.S m) * projT1 x n
                     + abl9b_ext_km (Datatypes.S m) * projT1 h n)
                * (abl9b_ext_km (Datatypes.S m) * projT1 x n)
               == 1 + (abl9b_ext_km (Datatypes.S m)
                       * (projT1 x n + projT1 h n))
                      * (abl9b_ext_km (Datatypes.S m) * projT1 x n)) by ring.
  rewrite HD2. reflexivity.
Defined.

(* Abstract-variable splitting micro-lemmas (ring on the composite atom     *)
(* shapes would fail; the identities are isolated here, used by E1).        *)
Lemma abl9b2_quad_split : forall (l s w z : Q),
  QeqT (l - z) (- (s - l) + ((s - w) + (w - z))).
Proof. intros l s w z. apply qeq_imp_qeqT. ring. Defined.

Lemma abl9b2_opp_split : forall (a b : Q), QeqT (a - b) (- (b - a)).
Proof. intros a b. apply qeq_imp_qeqT. ring. Defined.

(* Adapter: re-shapes the chain-54 ws_conv certificate (nat-le tails,       *)
(* propositional strict input) into the NatLe / QltT slot shape that       *)
(* chain-59 rhs_close consumes.                                            *)
Lemma abl9b2_ext_ws_conv_adapter : forall (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1 # 4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x hx) x))),
  forall d : Q, QltT 0 d ->
  sigT (fun M : nat => sigT (fun Nv : nat =>
    forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
    QleT' (Qabs (projT1 (abl9b_ext_ws m x hx N4 HN4 Hx Hxh) n
               - projT1 (abl9b_w x hx Hd) n)) d)).
Proof.
  intros x hx N4 HN4 Hx Hxh Hd d HdT.
  destruct (abl9b_ext_ws_conv x hx N4 HN4 Hx Hxh Hd d (QltT_to_Qlt _ _ HdT))
    as [M [Nv HM]].
  exists M. exists Nv. intros m Hm n Hn.
  exact (HM m (NatLe_drop M m Hm) n (NatLe_drop Nv n Hn)).
Defined.

(* Section E1. the final formula abl9_atan_diff_formula: closed-band        *)
(* |x| <= 1 statement face, Hd verbatim abl9b_dom_pos x h Hx Hh4, zero      *)
(* premises.  Route: the scaling triangle |L-Z| <= |L-S| + |S-W| + |W-Z|    *)
(* with left leg cv_to_tail, right leg rhs_close fed the ws_conv            *)
(* certificate, middle leg the interior main formula at the scaled pair     *)
(* (xsc m0 x, xsc m0 h) with k := km(S m0) in (0,1); m0 := max(ML,MR,1)     *)
(* fixed, then the three legs assemble on the common tail domain.          *)
Lemma abl9_atan_diff_formula :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx h Hh4 Hxh.
  destruct (abl9b_h_abs_tail h Hh4) as [N4 HN4].
  assert (HN4q : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 h n)) (1 # 4)).
  { intros n Hn. apply QltT_to_Qlt. exact (HN4 n Hn). }
  pose proof Hh4 as Hh4c. destruct Hh4c as [e4 [He40 [N4' HN4']]].
  intros eps Heps.
  assert (Ht : QltT 0 (eps / 3)) by (apply (qltT_div_pos eps 3 Heps qltT_0_3)).
  assert (Htq : Qlt 0 (eps / 3)) by (apply QltT_to_Qlt; exact Ht).
  assert (Hq0v2_e1 : Qlt 0 2) by (unfold Qlt; simpl; lia).
  destruct (abl9b_ext_cv_to_tail (abl9b_ext_lhs_pt x h Hx Hxh)
              (fun m : nat => abl9b_ext_lhs_sm m x h Hx Hxh)
              (abl9b_ext_lhs_conv x h Hx Hxh) (eps / 3) Htq) as [ML [NL HML]].
  destruct (abl9b_rhs_close
              (fun m : nat => abl9b_ext_ws m x h N4 HN4q Hx Hxh)
              (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))
              (abl9b2_ext_ws_conv_adapter x h N4 HN4q Hx Hxh
                 (abl9b_dom_pos x h Hx Hh4))
              (eps / 3) Ht) as [MR [NR HMR]].
  assert (HML0 : (ML <= Nat.max (Nat.max ML MR) 1)%nat) by lia.
  assert (HMR0 : (MR <= Nat.max (Nat.max ML MR) 1)%nat) by lia.
  assert (Hm01 : NatLe 1 (Nat.max (Nat.max ML MR) 1)) by (apply NatLe_lift; lia).
  assert (Ht0pos : Qlt 0
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
    by (unfold Qlt; simpl; lia).
  assert (Hbinvq : Qlt 0 (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)).
  { apply (Qmult_lt_0_compat 1
             (Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)).
    - unfold Qlt. simpl. lia.
    - apply Qinv_lt_0_compat. exact Ht0pos. }
  assert (Hb0le : Qle 0 (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)).
  { assert (Hm01S : NatLe 1 (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
      by (apply NatLe_lift; lia).
    unfold Qdiv.
    exact (QleT'_to_Qle _ _
              (abl9b_ext_km_pos (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                 Hm01S)). }
  assert (Hq2e1_le : Qle (1 * 2)
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
    by (unfold Qle; simpl; lia).
  assert (Hbinv2 : Qle (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) (1 # 2)).
  { exact (QleT'_to_Qle _ _
              (b5n_xinv_le 1
                 ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q 2
                 Ht0pos
                 (Hq0v2_e1)
                 (Hq2e1_le))). }

  assert (Hblt1 : Qlt (1 * Qinv
             ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1).
  { apply (Qle_lt_trans (1 * Qinv
               ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
               (1 # 2) 1).
    - exact Hbinv2.
    - unfold Qlt. simpl. lia. }
  assert (Hk0 : Qlt 0 (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
    by (unfold abl9b_ext_km, Qdiv;
        exact (proj1 (Qlt_minus_iff
                 (1 * Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1)
                 Hblt1)).
  assert (Hk0le : Qle 0 (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
    by (apply Qlt_le_weak; exact Hk0).
  assert (Hk1 : Qle (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) 1).
  { unfold abl9b_ext_km, Qdiv.
    apply (proj2 (Qle_minus_iff (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1)).
    apply (Qle_trans 0
             (1 * Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
             (1 + - (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q))).
    - exact Hb0le.
    - apply abl9b2_qeq_imp_qle. ring. }
  assert (Hk1s : Qlt (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) 1).
  { unfold abl9b_ext_km, Qdiv.
    apply (proj2 (Qlt_minus_iff (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q) 1)).
    apply (Qlt_le_trans 0
             (1 * Qinv ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q)
             (1 + - (1 - 1 * Qinv
                  ((Z.of_nat (Datatypes.S (Nat.max (Nat.max ML MR) 1)))%Z # 1)%Q))).
    - exact Hbinvq.
    - apply abl9b2_qeq_imp_qle. ring. }
  (* The 1/4 domain certificate for the scaled pair's h, with the e4 slack   *)
  (* transported along k <= 1.                                               *)
  assert (Hh4s : real_lt (real_abs (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h))
                   (real_const (1 # 4))).
  { unfold real_lt. exists e4. split.
    - exact He40.
    - exists (Nat.max N4' N4). intros n Hn.
      apply NatLe_drop in Hn.
      assert (Hn4' : NatLe N4' n) by (apply NatLe_lift; lia).
      assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
      assert (Hehq : Qlt e4 ((1 # 4) - Qabs (projT1 h n))).
      { apply QltT_to_Qlt.
        apply (qltT_eq_compat_r ((1 # 4) - Qabs (projT1 h n))
                 (projT1 (real_const (1 # 4)) n - projT1 (real_abs h) n) e4).
        - apply qeq_imp_qeqT.
          rewrite (qeqT_imp_qeq _ _ (real_const_proj (1 # 4) n)).
          rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
          reflexivity.
        - exact (HN4' n Hn4'). }
      assert (Habsk : Qabs (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                              * projT1 h n)
                      == abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                         * Qabs (projT1 h n)).
      { rewrite Qabs_Qmult.
        rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                   Hk0le).
        reflexivity. }
      { apply (qltT_eq_compat_r
               (projT1 (real_const (1 # 4)) n
                - projT1 (real_abs (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) n)
               ((1 # 4)
                - Qabs (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                        * projT1 h n))
               e4).
      - apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_const_proj (1 # 4) n)).
        rewrite (qeqT_imp_qeq _ _ (real_abs_proj _ n)).
        rewrite (qeqT_imp_qeq _ _
                   (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
        rewrite Habsk. reflexivity.
      - apply (abl9_Qlt_transfer_r e4
                 (((1 # 4) - Qabs (projT1 h n))
                  + (Qabs (projT1 h n)
                     - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * Qabs (projT1 h n)))
                 ((1 # 4)
                  - Qabs (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                          * projT1 h n))).
        + rewrite Habsk. ring.
        + assert (HslotA0 : Qle ((1 # 4) - Qabs (projT1 h n) + 0)
                           (((1 # 4) - Qabs (projT1 h n))
                            + (Qabs (projT1 h n)
                               - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                                 * Qabs (projT1 h n)))).
          { apply (Qplus_le_compat ((1 # 4) - Qabs (projT1 h n))
                     ((1 # 4) - Qabs (projT1 h n)) 0
                     (Qabs (projT1 h n)
                      - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                        * Qabs (projT1 h n))).
            - apply Qle_refl.
            - apply (Qle_trans 0
                       ((1 - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                        * Qabs (projT1 h n))
                       (Qabs (projT1 h n)
                        - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                          * Qabs (projT1 h n))).
              + apply (Qmult_le_0_compat
                         (1 - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                         (Qabs (projT1 h n))).
                * apply (proj1 (Qle_minus_iff
                                   (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                                   1)).
                  exact Hk1.
                * apply Qabs_nonneg.
              + apply abl9b2_qeq_imp_qle. ring. }
          apply (Qlt_le_trans e4 ((1 # 4) - Qabs (projT1 h n))
                     (((1 # 4) - Qabs (projT1 h n))
                      + (Qabs (projT1 h n)
                         - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                           * Qabs (projT1 h n))) Hehq).
          { apply (abl9b2_qle_transfer_lP ((1 # 4) - Qabs (projT1 h n))
                     ((1 # 4) - Qabs (projT1 h n) + 0)
                     (((1 # 4) - Qabs (projT1 h n))
                      + (Qabs (projT1 h n)
                         - abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                           * Qabs (projT1 h n)))).
            - ring.
            - exact HslotA0. } } }
  (* The k-pointwise bounds for the scaled pair. *)
  assert (Hky : forall n : nat,
            QleT' (Qabs (projT1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x) n))
                (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))).
  { intros n. apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
               Hk0le).
    apply (Qle_trans _
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)) * 1) _).
    - exact (QleT'_to_Qle _ _
                (b3_qmult_le_l (Qabs (projT1 x n)) 1
                   (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                   Hk0le (QleT'_to_Qle _ _ (Hx n)))).
    - apply abl9b2_qeq_imp_qle. ring. }
  assert (Hkyh : forall n : nat,
            QleT' (Qabs (projT1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x) n
                       + projT1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) n))
                (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))).
  { intros n. apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
    assert (Hsum : abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                   * projT1 x n
                   + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                   * projT1 h n
                   == abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * (projT1 x n + projT1 h n)) by ring.
    rewrite Hsum.
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
               Hk0le).
    apply (Qle_trans _
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)) * 1) _).
    - assert (Hxx : Qle (Qabs (projT1 (real_plus x h) n)) 1)
        by (apply QleT'_to_Qle; apply (Hxh n)).
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hxx.
      exact (QleT'_to_Qle _ _
                (b3_qmult_le_l (Qabs (projT1 x n + projT1 h n)) 1
                   (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                   Hk0le Hxx)).
    - apply abl9b2_qeq_imp_qle. ring. }
  assert (Hxh_s : forall n : nat,
            QleT' (Qabs (projT1 (real_plus
                             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) n)) 1).
  { intros n. apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
    assert (Hsum2 : abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                    * projT1 x n
                    + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                    * projT1 h n
                    == abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * (projT1 x n + projT1 h n)) by ring.
    rewrite Hsum2.
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
               Hk0le).
    apply (Qle_trans _
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) 1).
    - assert (Hxx : Qle (Qabs (projT1 (real_plus x h) n)) 1)
        by (apply QleT'_to_Qle; apply (Hxh n)).
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)) in Hxx.
      apply (Qle_trans _
                 (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)) * 1) _).
      + exact (QleT'_to_Qle _ _
                  (b3_qmult_le_l (Qabs (projT1 x n + projT1 h n)) 1
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                     Hk0le Hxx)).
      + apply abl9b2_qeq_imp_qle. ring.
    - exact Hk1. }
  (* Middle leg: the interior main formula at the scaled pair. *)
  assert (Hreq : real_eq
            (real_plus
               (cauchy_real_arctan
                  (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s)
               (real_opp
                  (cauchy_real_arctan (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx))))
            (cauchy_real_arctan
               (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                  (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s))
               (abl9b_w_clamp_dom
                  (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                        (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                        (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                        Hh4s))))).
  { apply (abl9b2_inpoint_formula
             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
             (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) Hh4s Hxh_s
             (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
             (Qlt_to_QltT _ _ Hk0) (Qlt_to_QltT _ _ Hk1s) Hky Hkyh). }
  destruct (abl9b2_ws_dom_eq (Nat.max (Nat.max ML MR) 1) x h Hx Hxh Hh4s N4 HN4q)
    as [Nd Hwdeq].
  destruct (abl9b_ext_req_to_tail _ _ Hreq (eps / 3) Htq) as [MM [NM HMmid]].
  unfold real_eq. exists (Nat.max NL (Nat.max NM (Nat.max NR (Nat.max N4 Nd)))).
  intros n Hn.
  apply NatLe_drop in Hn.
  assert (HnNL : (NL <= n)%nat) by lia.
  assert (HnNM : (NM <= n)%nat) by lia.
  assert (HnNR : (NR <= n)%nat) by lia.
  assert (HnN4 : (N4 <= n)%nat) by lia.
  assert (HnNd : (Nd <= n)%nat) by lia.
  assert (Hnmax : (Nat.max N4 Nd <= n)%nat) by lia.
  (* The four projection identities (transport material for the middle leg). *)
  assert (HSM : projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n
                == arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * (projT1 x n + projT1 h n))
                   - arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 x n)).
  { unfold abl9b_ext_lhs_sm.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj
              (cauchy_real_arctan
                 (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
                            (real_plus x h))
                 (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) (real_plus x h) Hxh))
              (real_opp
                 (cauchy_real_arctan
                    (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))) x)
                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx))) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj
              (cauchy_real_arctan
                 (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))) x)
                 (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
              (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))))
                 (real_plus x h))
              (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) (real_plus x h) Hxh) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
              (real_mult (real_const (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))) x)
              (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_scx_proj (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1)))
                (real_plus x h) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_scx_proj (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)). reflexivity. }
  assert (HZM : projT1 (cauchy_real_arctan
                          (abl9b_rhs_clamp1
                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                          (abl9b_rhs_dom1
                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n
                == arctan_partial n
                     (Qmin (Qmax (projT1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh) n)
                            (-1)) 1)).
  { rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
               (abl9b_rhs_clamp1
                  (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
               (abl9b_rhs_dom1
                  (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh)) n)).
    exact (qeqT_imp_qeq _ _
              (b5c_arctan_partial_wd n _ _
                 (qeqT_imp_qeq _ _
                    (abl9b_rhs_clamp1_proj
                       (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh) n)))). }
  assert (HRK : projT1 (cauchy_real_arctan
                          (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                             (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                             (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                Hh4s))
                          (abl9b_w_clamp_dom
                             (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                   (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                   (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                   Hh4s)))) n
                == arctan_partial n
                     (Qmin (Qmax (projT1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh) n)
                            (-1)) 1)).
  { rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
               (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                  (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                  (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s))
               (abl9b_w_clamp_dom
                  (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                     (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                     (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                        (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                        (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                        Hh4s))) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_rhs_wc_clamp1 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                 (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_rhs_clamp1_proj
                 (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                    (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                       (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                       (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) Hh4s)) n)).
    rewrite (qeqT_imp_qeq _ _ (Hwdeq n Hnmax)). reflexivity. }
  assert (HLK : projT1 (real_plus
                          (cauchy_real_arctan
                             (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h))
                             Hxh_s)
                          (real_opp
                             (cauchy_real_arctan
                                (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)))) n
                == arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 x n
                      + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 h n)
                   - arctan_partial n
                     (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                      * projT1 x n)).
  { rewrite (qeqT_imp_qeq _ _ (real_plus_proj
              (cauchy_real_arctan
                 (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s)
              (real_opp
                 (cauchy_real_arctan (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx))) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj
              (cauchy_real_arctan (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                 (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
              (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                 (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj
              (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
              (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx) n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj
              (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
              (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h) n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) x n)).
    rewrite (qeqT_imp_qeq _ _
              (abl9b_ext_xsc_proj (Nat.max (Nat.max ML MR) 1) h n)).
    reflexivity. }
  (* The three legs taken directly. *)
  pose proof (HML (Nat.max (Nat.max ML MR) 1) HML0 n HnNL) as HMLleg.
  pose proof (HMR (Nat.max (Nat.max ML MR) 1) (NatLe_lift MR (Nat.max (Nat.max ML MR) 1) HMR0) n
                (NatLe_lift NR n HnNR)) as HMRlegT.
  pose proof (QltT_to_Qlt _ _ HMRlegT) as HMRleg.
  assert (HmM : (MM <= MM)%nat) by (apply Nat.le_refl).
  pose proof (HMmid MM HmM n HnNM) as HMleg.
  (* Leg-b transport: |LHS_k - RHS_k| <= eps/3 rewrites to |S - W| <= eps/3. *)
  assert (Hble : Qle (Qabs (projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n
                              - projT1 (cauchy_real_arctan
                                          (abl9b_rhs_clamp1
                                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                                          (abl9b_rhs_dom1
                                             (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n))
                     (eps / 3)).
  { assert (Harg : (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                    * (projT1 x n + projT1 h n))
                   == (abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * projT1 x n
                       + abl9b_ext_km (Datatypes.S (Nat.max (Nat.max ML MR) 1))
                       * projT1 h n)) by ring.
    apply (abl9b2_qle_transfer_lP
             (Qabs (projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n
                     - projT1 (cauchy_real_arctan
                                 (abl9b_rhs_clamp1
                                    (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))
                                 (abl9b_rhs_dom1
                                    (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n))
             (Qabs (projT1 (real_plus
                              (cauchy_real_arctan
                                 (real_plus (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)) Hxh_s)
                              (real_opp
                                 (cauchy_real_arctan
                                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                    (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)))) n
                     - projT1 (cauchy_real_arctan
                                 (abl9b_wc (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                    (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                    (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                       (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                       (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                       Hh4s))
                                 (abl9b_w_clamp_dom
                                    (abl9b_w (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                       (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                       (abl9b_dom_pos (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) x)
                                          (abl9b_ext_xsc (Nat.max (Nat.max ML MR) 1) h)
                                          (abl9b_ext_km_cwu (Nat.max (Nat.max ML MR) 1) x Hx)
                                          Hh4s)))) n))
             (eps / 3)).
    - apply qeqT_imp_qeq. apply abl9_Qabs_wd.
      rewrite HSM. rewrite HLK. rewrite HZM. rewrite HRK.
      rewrite (qeqT_imp_qeq _ _ (b5c_arctan_partial_wd n _ _ Harg)). reflexivity.
    - exact (QleT'_to_Qle _ _ HMleg). }
  (* Final assembly: quad split + Qabs_triangle + the strict numeric close. *)
  set (La := projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh) (real_opp (cauchy_real_arctan x Hx))) n).
  set (Za := projT1 (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4)) (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))) n).
  set (Sa := projT1 (abl9b_ext_lhs_sm (Nat.max (Nat.max ML MR) 1) x h Hx Hxh) n).
  set (Wa := projT1 (cauchy_real_arctan (abl9b_rhs_clamp1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh)) (abl9b_rhs_dom1 (abl9b_ext_ws (Nat.max (Nat.max ML MR) 1) x h N4 HN4q Hx Hxh))) n).
  set (SL := Sa - La). set (SW := Sa - Wa). set (WZ := Wa - Za).
  pose proof (abl9b2_quad_split La Sa Wa Za) as Hsplitf.
  pose proof (Qabs_triangle (- SL) (SW + WZ)) as Htri1raw.
  assert (Hm1 : Qle (Qabs (- SL)) (eps / 3)).
  { apply (Qle_trans _ (Qabs SL) (eps / 3)).
    - apply abl9b2_qeq_imp_qle. apply Qabs_opp.
    - exact (QleT'_to_Qle _ _ HMLleg). }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ (Qabs (- SL) + Qabs (SW + WZ)) eps).
  + apply (abl9b2_qle_transfer_lP (Qabs (La - Za))
             (Qabs (- SL + (SW + WZ)))
             (Qabs (- SL) + Qabs (SW + WZ))).
    * apply qeqT_imp_qeq. apply abl9_Qabs_wd. exact (qeqT_imp_qeq _ _ Hsplitf).
    * exact Htri1raw.
  + apply (Qle_lt_trans _ (eps / 3 + (eps / 3 + Qabs WZ)) eps).
    apply (Qplus_le_compat (Qabs (- SL)) (eps / 3) (Qabs (SW + WZ)) (eps / 3 + Qabs WZ)).
    * exact Hm1.
    * apply (Qle_trans _ (Qabs SW + Qabs WZ) (eps / 3 + Qabs WZ)).
      -- apply Qabs_triangle.
      -- apply (Qplus_le_compat (Qabs SW) (eps / 3) (Qabs WZ) (Qabs WZ)).
         ++ exact Hble.
         ++ apply Qle_refl.
    * apply QltT_to_Qlt.
      apply (abl9_QltT_transfer_l ((eps / 3 + eps / 3) + Qabs WZ)
                                   (eps / 3 + (eps / 3 + Qabs WZ)) eps).
      ++ ring.
      ++ apply (abl9_QltT_transfer_r ((eps / 3 + eps / 3) + Qabs WZ)
                   (eps / 3 + (eps / 3 + eps / 3)) eps).
         ** apply qeqT_imp_qeq. apply atan_third_sum.
         ** apply (abl9_QltT_transfer_r ((eps / 3 + eps / 3) + Qabs WZ)
                       ((eps / 3 + eps / 3) + (eps / 3))
                       (eps / 3 + (eps / 3 + eps / 3))).
            -- ring.
            -- apply Qlt_to_QltT.
               exact (proj2 (Qplus_lt_r (Qabs WZ) (eps / 3) (eps / 3 + eps / 3)) HMRleg).
Defined.

(* Assumption audit: one line per theorem of this piece. *)
Print Assumptions abl9b2_q_convex_rho.
Print Assumptions abl9b2_qs_Z.
Print Assumptions abl9b2_wnode_bnd.
Print Assumptions abl9b2_winc_bnd.
Print Assumptions abl9_atan_diff_formula_skel.
Print Assumptions abl9b2_qs_nonneg.
Print Assumptions abl9b2_uk_bnd.
Print Assumptions abl9b2_uk_delta.
Print Assumptions abl9b2_wk_bnd.
Print Assumptions abl9b2_nz_of_pos.
Print Assumptions abl9b2_qle_transfer_l.
Print Assumptions abl9b2_wf_wd.
Print Assumptions abl9b2_arith_split.
Print Assumptions abl9b2_step_chain.
Print Assumptions abl9b2_at_zero.
Print Assumptions abl9b2_ap_zero.
Print Assumptions abl9b2_share.
Print Assumptions abl9b2_tel.
Print Assumptions abl9b2_totbnd_eq.
Print Assumptions abl9b2_gap_final.
Print Assumptions abl9b2_gap_eps.
Print Assumptions abl9b2_scaled_point_bnd.
Print Assumptions abl9b2_scaled_gap_conv.
Print Assumptions abl9b2_inpoint_formula.
Print Assumptions abl9b2_ws_dom_eq.
Print Assumptions abl9b2_quad_split.
Print Assumptions abl9b2_opp_split.
Print Assumptions abl9_atan_diff_formula.

(* Contract face: the final formula consumed directly. *)
Lemma abl9_atan_diff_formula_contract :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof. exact abl9_atan_diff_formula. Defined.

Print Assumptions abl9_atan_diff_formula_contract.

(* Extraction safety spot checks on the two Q-top theorems. *)
Recursive Extraction abl9b2_tel.
Recursive Extraction abl9b2_gap_eps.
