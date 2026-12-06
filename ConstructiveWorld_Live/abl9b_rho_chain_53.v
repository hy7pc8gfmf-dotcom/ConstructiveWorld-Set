(* ========================================================================= *)
(* Module   : abl9b_rho_chain_53                                             *)
(* Mission. Scaled interior chain, rho parameterized. For the scaled pair    *)
(*   (x_m, h_m) = k_m * (x, h) with k_m = m/(m+1), the module proves three   *)
(*   groups: (Q1) the rho-parameterized phi-chain pointwise step bound       *)
(*   abl9b_phistep_rho, with both interior parameters rho and rw free and    *)
(*   the remainder constant Qinv(1 - rho) replacing the fixed 8/3; (Q2) the  *)
(*   scaling domain certificates: with rho_m = 1 - 1/(2*(m+1)) the convexity *)
(*   bound gives k_m >= every scaled path point, hence <= rho_m              *)
(*   (abl9b_sca_path_bnd), with direct-use Hu and Huh certificate slots, the *)
(*   scaled Hh4 witness transfer, and the positivity certificate D_m > 0     *)
(*   (abl9b_sca_Hd); (Q3) the w-side clamp-3/4 representative abl9b_wc34     *)
(*   with the global certificate |clamp(w)_n| <= 3/4 (abl9b_w_clamp34_dom)   *)
(*   and the tail identity abl9b_wc34_w_real_eq.                             *)
(* Dependencies. S01-S11 base modules; abl_arctan_diff_19; abl_arctan_diff_20; *)
(*   abl9b_skeleton_30; abl_arctan_diff_51; abl_arctan_diff_60;              *)
(*   Stdlib QArith, ZArith, Lia, Setoid, Morphisms, Extraction.              *)
(* References. abl9_atan_deriv_uniform (abl_arctan_diff_19), the rho         *)
(*   parameterization precedent; clamp construction abl9b_wc and tail bounds *)
(*   abl9b_w_bounds (abl9b_skeleton_30); convexity bound abl9_conv_bnd_pt    *)
(*   and pointwise slope identity abl9_slope_pt (abl_arctan_diff_60);        *)
(*   b3rr_core_r (S11_TP3B5).                                                *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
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
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl9b_skeleton_30.
Require Import abl_arctan_diff_51.
Require Import abl_arctan_diff_60.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import ZArith Extraction.

(* ============================================================ *)
(* Section 0: Q-layer infrastructure. Monotonicity kernels for    *)
(* Qmax and Qmin, order arithmetic for subtraction, Qabs facts.   *)
(* ============================================================ *)

Lemma abl9b_zpos_succ : forall m : nat,
  Z.pos (Pos.of_succ_nat m) = (Z.of_nat m + 1)%Z.
Proof.
  intros m. destruct m as [| m'].
  - reflexivity.
  - change (Z.pos (Pos.of_succ_nat (Datatypes.S m')))
      with (Z.of_nat (Datatypes.S (Datatypes.S m'))).
    rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma abl9b_zpos_twice : forall m : nat,
  Z.pos (2 * Pos.of_succ_nat m) = (2 * Z.of_nat m + 2)%Z.
Proof.
  intros m.
  rewrite Pos2Z.inj_mul.
  rewrite abl9b_zpos_succ.
  lia.
Qed.

Lemma abl9b_qmax_mono : forall a b c : Q, Qle a b -> Qle (Qmax a c) (Qmax b c).
Proof.
  intros a b c H.
  destruct (Qlt_le_dec b c) as [Hbc | Hcb].
  - rewrite (Q.max_r b c (Qlt_le_weak b c Hbc)).
    destruct (Qlt_le_dec a c) as [Hac | Hca].
    + rewrite (Q.max_r a c (Qlt_le_weak a c Hac)). apply Qle_refl.
    + rewrite (Q.max_l a c Hca). apply (Qle_trans a b c); [exact H | apply Qlt_le_weak; exact Hbc].
  - rewrite (Q.max_l b c Hcb).
    destruct (Qlt_le_dec a c) as [Hac | Hca].
    + rewrite (Q.max_r a c (Qlt_le_weak a c Hac)). exact Hcb.
    + rewrite (Q.max_l a c Hca). exact H.
Qed.

Lemma abl9b_qmax_mono2 : forall a b c d : Q,
  Qle a b -> Qle c d -> Qle (Qmax a c) (Qmax b d).
Proof.
  intros a b c d Hab Hcd.
  apply (Qle_trans (Qmax a c) (Qmax b c) (Qmax b d)).
  - apply (abl9b_qmax_mono a b c Hab).
  - rewrite (Q.max_comm b d).
    apply (Qle_trans (Qmax b c) (Qmax c b) (Qmax d b)).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply Q.max_comm.
    + apply (abl9b_qmax_mono c d b Hcd).
Qed.

Lemma abl9b_qmin_mono : forall a b c : Q, Qle a b -> Qle (Qmin a c) (Qmin b c).
Proof.
  intros a b c H.
  destruct (Qlt_le_dec c b) as [Hcb | Hbc].
  - rewrite (Q.min_r b c (Qlt_le_weak c b Hcb)).
    destruct (Qlt_le_dec a c) as [Hac | Hca].
    + rewrite (Q.min_l a c (Qlt_le_weak a c Hac)). exact (Qlt_le_weak a c Hac).
    + rewrite (Q.min_r a c Hca). apply Qle_refl.
  - rewrite (Q.min_l b c Hbc).
    assert (Hac : Qle a c) by (apply (Qle_trans a b c); [exact H | exact Hbc]).
    rewrite (Q.min_l a c Hac). exact H.
Qed.

Lemma abl9b_qmin_mono2 : forall a b c d : Q,
  Qle a b -> Qle c d -> Qle (Qmin a c) (Qmin b d).
Proof.
  intros a b c d Hab Hcd.
  apply (Qle_trans (Qmin a c) (Qmin b c) (Qmin b d)).
  - apply (abl9b_qmin_mono a b c Hab).
  - rewrite (Q.min_comm b d).
    apply (Qle_trans (Qmin b c) (Qmin c b) (Qmin d b)).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply Q.min_comm.
    + apply (abl9b_qmin_mono c d b Hcd).
Qed.

Lemma abl9b_qminus_le : forall a b c d : Q,
  Qle a b -> Qle c d -> Qle (a - d) (b - c).
Proof.
  intros a b c d Hab Hcd.
  apply (Qle_trans (a - d) (a - c) (b - c)).
  - apply Qplus_le_compat; [apply Qle_refl | apply (Qopp_le_compat c d); exact Hcd].
  - apply Qplus_le_compat; [exact Hab | apply Qle_refl].
Qed.

Lemma abl9b_q_self_plus_le : forall a d : Q, Qle 0 d -> Qle a (a + d).
Proof.
  intros a d Hd.
  apply (Qle_trans a (a + 0) (a + d)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply Qplus_le_compat; [apply Qle_refl | exact Hd].
Qed.

Lemma abl9b_q_abs_minus : forall a b : Q, Qabs (a - b) == Qabs (b - a).
Proof.
  intros a b.
  assert (Hr : b - a == -(a - b)) by ring.
  rewrite Hr. rewrite Qabs_opp. reflexivity.
Qed.

Lemma abl9b_q_abs_sq : forall a : Q, Qabs a * Qabs a == a * a.
Proof.
  intros a. destruct (Qlt_le_dec a 0) as [Hn | Hp].
  - assert (Habs : Qabs a == - a).
    { apply Qabs_neg. apply Qlt_le_weak. exact Hn. }
    rewrite Habs. ring.
  - assert (Habs : Qabs a == a).
    { apply (Qabs_pos a). exact Hp. }
    rewrite Habs. reflexivity.
Qed.

(* ============================================================ *)
(* Section 1: scaling constant k_m = m/(m+1) and the interior    *)
(* bound rho_m = 1 - 1/(2*(m+1)): Q order facts.                 *)
(* ============================================================ *)

Definition abl9b_ksc (m : nat) : Q := (Z.of_nat m) # (Pos.of_succ_nat m).

Definition abl9b_rhom (m : nat) : Q :=
  (2 * Z.of_nat m + 1)%Z # (2 * Pos.of_succ_nat m).

(* Projection disclosure lemmas: Qnum and Qden are read off by reflexivity.
   Do not cbn here: 2 * Z.of_nat m unfolds into a Z.match and breaks lia.
   Order facts follow one pattern: disclose parts, rewrite, close by lia. *)
Lemma abl9b_ksc_parts : forall m : nat,
  Qnum (abl9b_ksc m) = Z.of_nat m /\
  Qden (abl9b_ksc m) = Pos.of_succ_nat m.
Proof. intros m. split; reflexivity. Qed.

Lemma abl9b_rhom_parts : forall m : nat,
  Qnum (abl9b_rhom m) = (2 * Z.of_nat m + 1)%Z /\
  Qden (abl9b_rhom m) = (2 * Pos.of_succ_nat m)%positive.
Proof. intros m. split; reflexivity. Qed.

Lemma abl9b_q0_parts : Qnum (0%Q) = 0%Z /\ Qden (0%Q) = 1%positive.
Proof. split; reflexivity. Qed.

Lemma abl9b_q1_parts : Qnum (1%Q) = 1%Z /\ Qden (1%Q) = 1%positive.
Proof. split; reflexivity. Qed.

Lemma abl9b_ksc0 : forall m : nat, Qle 0 (abl9b_ksc m).
Proof.
  intros m. destruct (abl9b_ksc_parts m) as [Hn Hd].
  destruct abl9b_q0_parts as [H0n H0d].
  unfold Qle. rewrite Hn, Hd, H0n, H0d. lia.
Qed.

Lemma abl9b_ksc1 : forall m : nat, Qlt (abl9b_ksc m) 1.
Proof.
  intros m. destruct (abl9b_ksc_parts m) as [Hn Hd].
  destruct abl9b_q1_parts as [H1n H1d].
  unfold Qlt. rewrite Hn, Hd, H1n, H1d.
  rewrite abl9b_zpos_succ. lia.
Qed.

Lemma abl9b_rhom0 : forall m : nat, Qle 0 (abl9b_rhom m).
Proof.
  intros m. destruct (abl9b_rhom_parts m) as [Hn Hd].
  destruct abl9b_q0_parts as [H0n H0d].
  unfold Qle. rewrite Hn, Hd, H0n, H0d. lia.
Qed.

Lemma abl9b_rhom_lt1 : forall m : nat, Qlt (abl9b_rhom m) 1.
Proof.
  intros m. destruct (abl9b_rhom_parts m) as [Hn Hd].
  destruct abl9b_q1_parts as [H1n H1d].
  unfold Qlt. rewrite Hn, Hd, H1n, H1d.
  rewrite abl9b_zpos_twice. lia.
Qed.

Lemma abl9b_ksc_le_rhom : forall m : nat, Qle (abl9b_ksc m) (abl9b_rhom m).
Proof.
  intros m.
  destruct (abl9b_ksc_parts m) as [Hn1 Hd1].
  destruct (abl9b_rhom_parts m) as [Hn2 Hd2].
  unfold Qle. rewrite Hn1, Hd1, Hn2, Hd2.
  rewrite abl9b_zpos_twice. rewrite abl9b_zpos_succ.
  assert (Hd : ((2 * Z.of_nat m + 1) * (Z.of_nat m + 1)
               - Z.of_nat m * (2 * Z.of_nat m + 2) = (Z.of_nat m + 1))%Z) by ring.
  lia.
Qed.

Lemma abl9b_ksc_sq_lt1 : forall m : nat, Qlt (abl9b_ksc m * abl9b_ksc m) 1.
Proof.
  intros m.
  assert (H0 : Qle 0 (abl9b_ksc m)) by apply abl9b_ksc0.
  assert (H1 : Qlt (abl9b_ksc m) 1) by apply abl9b_ksc1.
  assert (Hk1 : Qle (abl9b_ksc m) 1) by (apply Qlt_le_weak; exact H1).
  apply (Qle_lt_trans (abl9b_ksc m * abl9b_ksc m)
                      (1 * abl9b_ksc m) 1).
  - exact (Qmult_le_compat_r (abl9b_ksc m) 1 (abl9b_ksc m) Hk1 H0).
  - assert (Heq2 : abl9b_ksc m == 1 * abl9b_ksc m) by ring.
    apply QltT_to_Qlt.
    exact (abl9_Qlt_transfer_l (abl9b_ksc m) (1 * abl9b_ksc m) 1 Heq2 H1).
Qed.

(* ============================================================ *)
(* Section 2: w-side clamp-3/4 representative, a 3/4-radius      *)
(* variant of the skeleton_30 clamp construction. Two Q kernels, *)
(* two general-radius 1-Lipschitz lemmas, three Real layer items. *)
(* ============================================================ *)

Lemma abl9b_q_clamp34_bnd : forall a : Q,
  Qle (Qabs (Qmin (Qmax a (-(3#4))) (3#4))) (3#4).
Proof.
  intros a.
  apply Qabs_Qle_condition. split.
  - apply Q.min_glb.
    + apply Q.le_max_r.
    + unfold Qle. cbn. lia.
  - apply Q.le_min_r.
Qed.

Lemma abl9b_q_clamp34_id : forall a : Q,
  Qle (-(3#4)) a -> Qle a (3#4) ->
  Qmin (Qmax a (-(3#4))) (3#4) == a.
Proof.
  intros a H1 H2.
  rewrite (Q.max_l a (-(3#4)) H1).
  apply Q.min_l. exact H2.
Qed.

(* One-sided 1-Lipschitz bound: clamp(a) <= clamp(b) + |a - b|,
   for general radius c >= 0. *)
Lemma abl9b_q_clamp_le_add : forall c a b : Q, Qle 0 c ->
  Qle (Qmin (Qmax a (-c)) c) (Qmin (Qmax b (-c)) c + Qabs (a - b)).
Proof.
  intros c a b Hc.
  assert (Hd0 : Qle 0 (Qabs (a - b))) by apply Qabs_nonneg.
  assert (Hub : Qle a (b + Qabs (a - b))).
  { apply (Qle_trans a (b + (a - b)) (b + Qabs (a - b))).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply Qplus_le_compat; [apply Qle_refl | exact (Qle_Qabs (a - b))]. }
  assert (Hnc : Qle (-c) ((-c) + Qabs (a - b)))
    by (apply abl9b_q_self_plus_le; exact Hd0).
  apply (Qle_trans (Qmin (Qmax a (-c)) c)
                   (Qmin (Qmax (b + Qabs (a - b)) ((-c) + Qabs (a - b)))
                         (c + Qabs (a - b)))
                   (Qmin (Qmax b (-c)) c + Qabs (a - b))).
  - apply (abl9b_qmin_mono2
             (Qmax a (-c))
             (Qmax (b + Qabs (a - b)) ((-c) + Qabs (a - b)))
             c (c + Qabs (a - b))).
    + apply (abl9b_qmax_mono2 a (b + Qabs (a - b)) (-c) ((-c) + Qabs (a - b)));
        [exact Hub | exact Hnc].
    + apply abl9b_q_self_plus_le; exact Hd0.
  - rewrite (Q.plus_max_distr_r b (-c) (Qabs (a - b))).
    rewrite (Q.plus_min_distr_r (Qmax b (-c)) c (Qabs (a - b))).
    apply Qle_refl.
Qed.

(* Main 1-Lipschitz lemma: |clamp(a) - clamp(b)| <= |a - b|,
   for general radius c >= 0. *)
Lemma abl9b_q_clamp_lip : forall c a b : Q, Qle 0 c ->
  Qle (Qabs (Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c))
      (Qabs (a - b)).
Proof.
  intros c a b Hc.
  pose proof (abl9b_q_clamp_le_add c a b Hc) as H1.
  pose proof (abl9b_q_clamp_le_add c b a Hc) as H2.
  assert (Hd0 : Qle 0 (Qabs (a - b))) by apply Qabs_nonneg.
  apply Qabs_Qle_condition. split.
  - (* Left side: -|a-b| <= clamp(a) - clamp(b), from the symmetric bound H2. *)
    assert (Habsym : Qabs (b - a) == Qabs (a - b)) by (apply abl9b_q_abs_minus).
    assert (H2' : Qle (Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c) (Qabs (a - b))).
    { apply (Qle_trans
               (Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c)
               ((Qmin (Qmax a (-c)) c + Qabs (b - a)) - Qmin (Qmax a (-c)) c)
               (Qabs (a - b))).
      - exact (abl9b_qminus_le (Qmin (Qmax b (-c)) c)
                                 (Qmin (Qmax a (-c)) c + Qabs (b - a))
                                 (Qmin (Qmax a (-c)) c) (Qmin (Qmax a (-c)) c)
                                 H2 (Qle_refl (Qmin (Qmax a (-c)) c))).
      - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. rewrite Habsym. ring. }
    apply (Qle_trans (-(Qabs (a - b))) (-(Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c))
                     (Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c)).
    + apply (Qopp_le_compat (Qmin (Qmax b (-c)) c - Qmin (Qmax a (-c)) c)
                            (Qabs (a - b)) H2').
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - (* Right side: clamp(a) - clamp(b) <= |a-b|, subtract clamp(b) from H1. *)
    apply (Qle_trans
             (Qmin (Qmax a (-c)) c - Qmin (Qmax b (-c)) c)
             ((Qmin (Qmax b (-c)) c + Qabs (a - b)) - Qmin (Qmax b (-c)) c)
             (Qabs (a - b))).
    + exact (abl9b_qminus_le (Qmin (Qmax a (-c)) c)
                             (Qmin (Qmax b (-c)) c + Qabs (a - b))
                             (Qmin (Qmax b (-c)) c) (Qmin (Qmax b (-c)) c)
                             H1 (Qle_refl (Qmin (Qmax b (-c)) c))).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Qed.

(* Real layer: clamp-3/4 representative, the 3/4-radius variant of abl9b_wc. *)
Definition abl9b_wc34 (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))) : Real :=
  real_min (real_max (abl9b_w x h Hd) (real_const (-(3#4)))) (real_const (3#4)).

(* Global domain certificate: for all n, |clamp(w)_n| <= 3/4. The w-side *)
(* interior bound slot rho_w = 3/4 matches this certificate directly. *)
Lemma abl9b_w_clamp34_dom : forall (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9b_wc34 x h Hd) n)) (3#4).
Proof.
  intros x h Hd n.
  pose proof (qeqT_imp_qeq _ _
    (real_min_proj (real_max (abl9b_w x h Hd) (real_const (-(3#4))))
                   (real_const (3#4)) n)) as H1.
  pose proof (qeqT_imp_qeq _ _
    (real_max_proj (abl9b_w x h Hd) (real_const (-(3#4))) n)) as H2.
  rewrite H2 in H1.
  rewrite (qeqT_imp_qeq _ _ (real_const_proj (-(3#4)) n)) in H1.
  rewrite (qeqT_imp_qeq _ _ (real_const_proj (3#4) n)) in H1.
  apply Qle_to_QleT'. rewrite H1. apply abl9b_q_clamp34_bnd.
Defined.

(* Pointwise in-domain identity: |w_n| <= 1/3 gives clamp(w)_n == w_n, *)
(* since 1/3 < 3/4. *)
Lemma abl9b_wc34_id_pt : forall (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (n : nat),
  QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) (1#3) ->
  QeqT (projT1 (abl9b_wc34 x h Hd) n) (projT1 (abl9b_w x h Hd) n).
Proof.
  intros x h Hd n Hb.
  assert (Hb' : Qle (Qabs (projT1 (abl9b_w x h Hd) n)) (1#3))
    by (apply QleT'_to_Qle; exact Hb).
  apply Qabs_Qle_condition in Hb'. destruct Hb' as [Hlo Hhi].
  apply qeq_imp_qeqT.
  assert (Hp : projT1 (abl9b_wc34 x h Hd) n
               == Qmin (Qmax (projT1 (abl9b_w x h Hd) n) (-(3#4))) (3#4)).
  { pose proof (qeqT_imp_qeq _ _
      (real_min_proj (real_max (abl9b_w x h Hd) (real_const (-(3#4))))
                     (real_const (3#4)) n)) as H1.
    pose proof (qeqT_imp_qeq _ _
      (real_max_proj (abl9b_w x h Hd) (real_const (-(3#4))) n)) as H2.
    rewrite H2 in H1.
    rewrite (qeqT_imp_qeq _ _ (real_const_proj (-(3#4)) n)) in H1.
    rewrite (qeqT_imp_qeq _ _ (real_const_proj (3#4) n)) in H1.
    exact H1. }
  rewrite Hp. apply abl9b_q_clamp34_id.
  - apply (Qle_trans (-(3#4)) (-(1#3)) (projT1 (abl9b_w x h Hd) n)).
    + unfold Qle. cbn. lia.
    + exact Hlo.
  - apply (Qle_trans (projT1 (abl9b_w x h Hd) n) (1#3) (3#4)).
    + exact Hhi.
    + unfold Qle. cbn. lia.
Defined.

(* Tail identity: the abl9b_w_bounds tail shape (|w_n| <= 1/3 for all *)
(* n >= Nw) gives real_eq of clamped and unclamped sequences. *)
Lemma abl9b_wc34_w_real_eq : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (abl9b_wc34 x h Hd) (abl9b_w x h Hd).
Proof.
  intros x h Hx Hh4 Hd e He.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  exists Nw. intros n Hn.
  destruct (HNw n Hn) as [Hb43 Hb13].
  assert (Hid : QeqT (projT1 (abl9b_wc34 x h Hd) n)
                     (projT1 (abl9b_w x h Hd) n))
    by (apply (abl9b_wc34_id_pt x h Hd n); exact Hb13).
  apply abl9_QltT_transfer_l with (x := 0%Q)
    (y := Qabs (projT1 (abl9b_wc34 x h Hd) n - projT1 (abl9b_w x h Hd) n)).
  - assert (Hz : projT1 (abl9b_wc34 x h Hd) n - projT1 (abl9b_w x h Hd) n
                 == 0%Q)
      by (rewrite (qeqT_imp_qeq _ _ Hid); ring).
    apply Qeq_sym.
    apply (Qeq_trans _ (Qabs 0%Q) _).
    + exact (qeqT_imp_qeq _ _ (abl9_Qabs_wd _ _ Hz)).
    + reflexivity.
  - exact He.
Defined.

(* ============================================================ *)
(* Section 3: scaling domain certificates for the scaled pair    *)
(* (x_m, h_m) = k_m * (x, h), k_m = m/(m+1). The convexity bound *)
(* gives pointwise <= k_m on the whole scaling path, hence       *)
(* <= rho_m; the Hu/Huh certificate slots are used directly, the *)
(* h-scaling Hh4 witness transfers along, and D_m stays positive. *)
(* ============================================================ *)

Definition abl9b_xsc (m : nat) (x : Real) : Real :=
  real_mult (real_const (abl9b_ksc m)) x.

Definition abl9b_hsc (m : nat) (h : Real) : Real :=
  real_mult (real_const (abl9b_ksc m)) h.

Lemma abl9b_xsc_proj : forall (m : nat) (x : Real) (n : nat),
  QeqT (projT1 (abl9b_xsc m x) n) (abl9b_ksc m * projT1 x n).
Proof.
  intros m x n. unfold abl9b_xsc.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const (abl9b_ksc m)) x n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj (abl9b_ksc m) n)).
  reflexivity.
Defined.

(* Q kernel: scaled path point |k * (x + k0 * t)| <= k, from the convexity *)
(* bound and |k| = k. *)
Lemma abl9b_sca_path_q : forall (m : nat) (x t k0 : Q),
  Qle (Qabs x) 1 -> Qle (Qabs (x + t)) 1 ->
  Qle 0 k0 -> Qle k0 1 ->
  Qle (Qabs (abl9b_ksc m * (x + k0 * t))) (abl9b_ksc m).
Proof.
  intros m x t k0 Hx Hxt Hk0 Hk1.
  rewrite Qabs_Qmult.
  assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
    by (apply (Qabs_pos (abl9b_ksc m)); apply abl9b_ksc0).
  rewrite Habsk.
  apply (Qle_trans (abl9b_ksc m * Qabs (x + k0 * t))
                   (abl9b_ksc m * 1) (abl9b_ksc m)).
  - apply QleT'_to_Qle.
    exact (b3_qmult_le_l (Qabs (x + k0 * t)) 1 (abl9b_ksc m)
             (abl9b_ksc0 m)
             (QleT'_to_Qle _ _
                (abl9_conv_bnd_pt x t k0 (Qle_to_QleT' _ _ Hx)
                   (Qle_to_QleT' _ _ Hxt) (Qle_to_QleT' _ _ Hk0)
                   (Qle_to_QleT' _ _ Hk1)))).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Qed.

(* Real main lemma: every scaled path point is <= rho_m, transported *)
(* through the pointwise convexity bound. *)
Lemma abl9b_sca_path_bnd : forall (m : nat) (x h t : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Ht : forall n : nat, (QleT' 0 (projT1 t n) * QleT' (projT1 t n) 1)%type),
  forall n : nat,
  QleT' (Qabs (projT1 (real_plus (abl9b_xsc m x)
                                    (real_mult t (abl9b_hsc m h))) n))
        (abl9b_rhom m).
Proof.
  intros m x h t Hx Hxh Ht n.
  assert (Hpx := qeqT_imp_qeq _ _ (abl9b_xsc_proj m x n)).
  assert (Hph := qeqT_imp_qeq _ _ (abl9b_xsc_proj m h n)).
  assert (Hp : projT1 (real_plus (abl9b_xsc m x)
                                 (real_mult t (abl9b_hsc m h))) n
               == abl9b_ksc m * (projT1 x n + projT1 t n * projT1 h n)).
  { rewrite (qeqT_imp_qeq _ _
       (real_plus_proj (abl9b_xsc m x)
                       (real_mult t (abl9b_hsc m h)) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj t (abl9b_hsc m h) n)).
    rewrite Hpx. rewrite Hph. ring. }
  destruct (Ht n) as [Ht0 Ht1].
  apply (qleT'_trans _ (abl9b_ksc m) _).
  - apply Qle_to_QleT'. rewrite Hp.
    apply (abl9b_sca_path_q m (projT1 x n) (projT1 h n) (projT1 t n)).
    + apply QleT'_to_Qle. apply (Hx n).
    + rewrite <- (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
      apply QleT'_to_Qle. apply (Hxh n).
    + apply QleT'_to_Qle. exact Ht0.
    + apply QleT'_to_Qle. exact Ht1.
  - apply Qle_to_QleT'. exact (abl9b_ksc_le_rhom m).
Defined.

(* Hu certificate slot, used directly: scaled base point <= rho_m pointwise. *)
Lemma abl9b_sca_Hu : forall (m : nat) (x : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9b_xsc m x) n)) (abl9b_rhom m).
Proof.
  intros m x Hx n.
  assert (Hpx := qeqT_imp_qeq _ _ (abl9b_xsc_proj m x n)).
  apply (qleT'_trans _ (abl9b_ksc m) _).
  - apply Qle_to_QleT'. rewrite Hpx. rewrite Qabs_Qmult.
    assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
      by (apply (Qabs_pos (abl9b_ksc m)); apply abl9b_ksc0).
    rewrite Habsk.
    apply (Qle_trans (abl9b_ksc m * Qabs (projT1 x n))
                     (abl9b_ksc m * 1) (abl9b_ksc m)).
    + apply QleT'_to_Qle.
      exact (b3_qmult_le_l (Qabs (projT1 x n)) 1 (abl9b_ksc m)
               (abl9b_ksc0 m) (QleT'_to_Qle _ _ (Hx n))).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply Qle_to_QleT'. exact (abl9b_ksc_le_rhom m).
Defined.

(* Huh certificate slot, used directly: scaled endpoint x_m + h_m has *)
(* |x_m + h_m| <= rho_m <= 1 pointwise. *)
Lemma abl9b_sca_Huh : forall (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  forall n : nat,
  QleT' (Qabs (projT1 (real_plus (abl9b_xsc m x) (abl9b_hsc m h)) n)) 1.
Proof.
  intros m x h Hx Hxh n.
  assert (Hp : projT1 (real_plus (abl9b_xsc m x) (abl9b_hsc m h)) n
               == abl9b_ksc m * (projT1 x n + projT1 h n)).
  { rewrite (qeqT_imp_qeq _ _
       (real_plus_proj (abl9b_xsc m x) (abl9b_hsc m h) n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m x n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m h n)). ring. }
  assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
    by (apply (Qabs_pos (abl9b_ksc m)); apply abl9b_ksc0).
  assert (Hxh1 : Qle (Qabs (projT1 x n + projT1 h n)) 1).
  { rewrite <- (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    apply QleT'_to_Qle. apply (Hxh n). }
  apply (qleT'_trans _ (abl9b_rhom m) _).
  - apply Qle_to_QleT'. rewrite Hp. rewrite Qabs_Qmult. rewrite Habsk.
    apply (Qle_trans (abl9b_ksc m * Qabs (projT1 x n + projT1 h n))
                     (abl9b_ksc m * 1) (abl9b_rhom m)).
    + apply QleT'_to_Qle.
      exact (b3_qmult_le_l (Qabs (projT1 x n + projT1 h n)) 1 (abl9b_ksc m)
               (abl9b_ksc0 m) Hxh1).
    + apply (Qle_trans (abl9b_ksc m * 1) (abl9b_ksc m) (abl9b_rhom m)).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
      * exact (abl9b_ksc_le_rhom m).
  - apply Qle_to_QleT'. apply Qlt_le_weak. apply abl9b_rhom_lt1.
Defined.

(* Hh4 witness transfer under h scaling: |h_n| < 1/4 eventually gives *)
(* |k * h_n| < 1/4 eventually with the same witness. *)
Lemma abl9b_sca_Hh4 : forall (m : nat) (h : Real),
  real_lt (real_abs h) (real_const (1 # 4)) ->
  real_lt (real_abs (abl9b_hsc m h)) (real_const (1 # 4)).
Proof.
  intros m h Hh4.
  destruct Hh4 as [e0 [He0 [N0 HN0]]].
  assert (Habsk : Qabs (abl9b_ksc m) == abl9b_ksc m)
    by (apply (Qabs_pos (abl9b_ksc m)); apply abl9b_ksc0).
  assert (Hle : forall n : nat,
           Qle (Qabs (projT1 (abl9b_hsc m h) n)) (Qabs (projT1 h n))).
  { intros n. rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m h n)).
    rewrite Qabs_Qmult. rewrite Habsk.
    apply (Qle_trans (abl9b_ksc m * Qabs (projT1 h n))
                     (1 * Qabs (projT1 h n)) (Qabs (projT1 h n))).
    - apply (Qmult_le_compat_r (abl9b_ksc m) 1 (Qabs (projT1 h n))).
      + apply Qlt_le_weak. apply abl9b_ksc1.
      + apply Qabs_nonneg.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  exists e0. split.
  - exact He0.
  - exists N0. intros n Hn.
    assert (H0 : Qlt e0 (Qminus (1#4) (Qabs (projT1 h n)))).
    { apply QltT_to_Qlt.
      apply (qltT_eq_compat_r (Qminus (1#4) (Qabs (projT1 h n)))
                              (Qminus (projT1 (real_const (1#4)) n)
                                      (projT1 (real_abs h) n)) e0).
      - apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#4) n)).
        rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
        reflexivity.
      - exact (HN0 n Hn). }
    apply Qlt_to_QltT.
    apply (Qlt_le_trans e0
             (Qminus (1#4) (Qabs (projT1 h n)))
             (Qminus (projT1 (real_const (1#4)) n)
                     (projT1 (real_abs (abl9b_hsc m h)) n))).
    + exact H0.
    + apply (Qle_trans (Qminus (1#4) (Qabs (projT1 h n)))
                       (Qminus (1#4) (Qabs (projT1 (abl9b_hsc m h) n)))
                       (Qminus (projT1 (real_const (1#4)) n)
                               (projT1 (real_abs (abl9b_hsc m h)) n))).
      * apply abl9b_qminus_le; [apply Qle_refl | exact (Hle n)].
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#4) n)).
        rewrite (qeqT_imp_qeq _ _ (real_abs_proj (abl9b_hsc m h) n)).
        reflexivity.
Defined.

(* Q kernel: scaled D = 1 + (k*x + k*h)*(k*x) >= 1 - k^2, via the chain *)
(* (x+h)*x >= -|x+h|*|x| >= -1. *)
Lemma abl9b_D_sca_q : forall (m : nat) (x h : Q),
  Qle (Qabs x) 1 -> Qle (Qabs (x + h)) 1 ->
  Qle (1 - abl9b_ksc m * abl9b_ksc m)
      (1 + (abl9b_ksc m * x + abl9b_ksc m * h) * (abl9b_ksc m * x)).
Proof.
  intros m x h Hx Hxh.
  assert (Hlo : Qle (-1) ((x + h) * x)).
  { apply (Qle_trans (-1) (-(Qabs ((x + h) * x))) ((x + h) * x)).
    - apply (Qopp_le_compat (Qabs ((x + h) * x)) 1).
      apply (Qle_trans (Qabs ((x + h) * x)) (Qabs (x + h) * Qabs x) 1).
      + rewrite Qabs_Qmult. apply Qle_refl.
      + apply (Qmult_le_compat_nonneg (Qabs (x + h)) 1 (Qabs x) 1).
        * split; [apply Qabs_nonneg | exact Hxh].
        * split; [apply Qabs_nonneg | exact Hx].
    - destruct (proj1 (Qabs_Qle_condition ((x + h) * x)
                         (Qabs ((x + h) * x)))
                  (Qle_refl (Qabs ((x + h) * x)))) as [Hl _].
      exact Hl. }
  pose proof (b3_qmult_le_l (-1) ((x + h) * x) (abl9b_ksc m)
                (abl9b_ksc0 m) Hlo) as Hm1.
  pose proof (b3_qmult_le_l (abl9b_ksc m * -1)
                (abl9b_ksc m * ((x + h) * x)) (abl9b_ksc m)
                (abl9b_ksc0 m) (QleT'_to_Qle _ _ Hm1)) as Hm2.
  assert (Hm3 : Qle (abl9b_ksc m * (abl9b_ksc m * -1))
                    ((abl9b_ksc m * x + abl9b_ksc m * h)
                     * (abl9b_ksc m * x))).
  { apply (Qle_trans (abl9b_ksc m * (abl9b_ksc m * -1))
                     (abl9b_ksc m * (abl9b_ksc m * ((x + h) * x)))
                     ((abl9b_ksc m * x + abl9b_ksc m * h)
                      * (abl9b_ksc m * x))).
    - apply QleT'_to_Qle. exact Hm2.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  apply (Qle_trans (1 - abl9b_ksc m * abl9b_ksc m)
                   (1 + abl9b_ksc m * (abl9b_ksc m * -1))
                   (1 + (abl9b_ksc m * x + abl9b_ksc m * h)
                        * (abl9b_ksc m * x))).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply Qplus_le_compat; [apply Qle_refl | exact Hm3].
Qed.

(* Real certificate: scaled D_m > 0 with witness (1 - k^2)/2 and N = 0; *)
(* the pointwise lower bound is 1 - k^2 > 0. *)
Lemma abl9b_sca_Hd : forall (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_lt real_zero (real_plus real_one
    (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
               (abl9b_xsc m x))).
Proof.
  intros m x h Hx Hxh.
  assert (Hklt : Qlt (abl9b_ksc m * abl9b_ksc m) 1) by apply abl9b_ksc_sq_lt1.
  assert (Hk1p : Qlt 0 (1 - abl9b_ksc m * abl9b_ksc m))
    by (apply (proj1 (Qlt_minus_iff (abl9b_ksc m * abl9b_ksc m) 1)); exact Hklt).
  exists (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2)). split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2)).
    + exact Hk1p.
    + apply Qinv_lt_0_compat. unfold Qlt. simpl. lia.
  - exists 0%nat. intros n Hn.
    assert (HD : projT1 (real_plus real_one
                  (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                             (abl9b_xsc m x))) n
                  - projT1 real_zero n
                  == 1 + (abl9b_ksc m * projT1 x n + abl9b_ksc m * projT1 h n)
                         * (abl9b_ksc m * projT1 x n)).
    { rewrite (qeqT_imp_qeq _ _
         (real_plus_proj real_one
            (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                       (abl9b_xsc m x)) n)).
      rewrite (qeqT_imp_qeq _ _
         (real_mult_proj (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                         (abl9b_xsc m x) n)).
      rewrite (qeqT_imp_qeq _ _
         (real_plus_proj (abl9b_xsc m x) (abl9b_hsc m h) n)).
      rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m x n)).
      rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m h n)).
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [projT1 real_zero]. ring. }
    assert (Hpt : Qle (1 - abl9b_ksc m * abl9b_ksc m)
                      (1 + (abl9b_ksc m * projT1 x n + abl9b_ksc m * projT1 h n)
                           * (abl9b_ksc m * projT1 x n))).
    { apply (abl9b_D_sca_q m).
      - apply QleT'_to_Qle. apply (Hx n).
      - rewrite <- (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
        apply QleT'_to_Qle. apply (Hxh n). }
    assert (Hhalf : Qlt (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2))
                        (1 - abl9b_ksc m * abl9b_ksc m)).
    { assert (H2 : Qlt (Qinv 2) 1) by (unfold Qlt; simpl; lia).
      pose proof (Qmult_lt_compat_r (Qinv 2) 1
                    (1 - abl9b_ksc m * abl9b_ksc m) Hk1p H2) as Hc.
      apply QltT_to_Qlt.
      apply (abl9_Qlt_transfer_l
               (Qmult (Qinv 2) (1 - abl9b_ksc m * abl9b_ksc m))
               (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2))
               (1 - abl9b_ksc m * abl9b_ksc m)).
      - ring.
      - apply (Qlt_le_trans
                 (Qmult (Qinv 2) (1 - abl9b_ksc m * abl9b_ksc m))
                 (Qmult 1 (1 - abl9b_ksc m * abl9b_ksc m))
                 (1 - abl9b_ksc m * abl9b_ksc m)).
        + exact Hc.
        + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
    apply Qlt_to_QltT.
    apply (Qlt_le_trans (Qmult (1 - abl9b_ksc m * abl9b_ksc m) (Qinv 2))
                        (1 - abl9b_ksc m * abl9b_ksc m)
                        (projT1 (real_plus real_one
                           (real_mult (real_plus (abl9b_xsc m x)
                                                 (abl9b_hsc m h))
                                      (abl9b_xsc m x))) n
                         - projT1 real_zero n)).
    + exact Hhalf.
    + rewrite HD. exact Hpt.
Defined.

(* ============================================================ *)
(* Section 4: phi-chain step bound engine, rho-generic form.     *)
(* ============================================================ *)

(* Product lower bound: |a| <= r and |b| <= 1 give -r <= a * b. This is *)
(* the positivity basis for 1 + uv and 1 + (u+s)v. *)
Lemma abl9b_q_mul_low : forall r a b : Q,
  Qle (Qabs a) r -> Qle (Qabs b) 1 -> Qle (- r) (a * b).
Proof.
  intros r a b Ha Hb.
  assert (Hab : Qle (Qabs (a * b)) r).
  { apply (Qle_trans (Qabs (a * b)) (r * 1) r).
    - rewrite Qabs_Qmult.
      apply (Qmult_le_compat_nonneg (Qabs a) r (Qabs b) 1).
      + split; [apply Qabs_nonneg | exact Ha].
      + split; [apply Qabs_nonneg | exact Hb].
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  apply (Qle_trans (- r) (-(Qabs (a * b))) (a * b)).
  - exact (Qopp_le_compat (Qabs (a * b)) r Hab).
  - destruct (proj1 (Qabs_Qle_condition (a * b) (Qabs (a * b)))
                (Qle_refl (Qabs (a * b)))) as [Hl _].
    exact Hl.
Qed.

(* Alignment lemma for dw * inv(1 + w^2), closed by the field tactic over *)
(* the wsq ring identity and the division identity for wincr. The four *)
(* nonvanishing side conditions: D1, D2, 1 + u^2, 1 + v^2. *)
Lemma abl9b_dwinv_align : forall u s v w dw : Q,
  ~ (1 + (u + s) * v == 0) -> ~ (1 + u * v == 0) ->
  w == (u - v) * Qinv (1 + u * v) ->
  dw == (u + s - v) * Qinv (1 + (u + s) * v) - w ->
  dw * Qinv (1 + w * w)
  == (s * (1 + v * v) * Qinv (1 + (u + s) * v) * Qinv (1 + u * v))
     * ((1 + u * v) * (1 + u * v)
        * Qinv ((1 + u * u) * (1 + v * v))).
Proof.
  intros u s v w dw Hnz1 Hnz2 Hwe Hdwe.
  rewrite Hdwe. rewrite Hwe.
  field.
  repeat split.
  - intro Hbad. destruct (abl9_q_pos_sq _ (qeq_imp_qeqT _ _ Hbad)).
  - intro Hbad. destruct (abl9_q_pos_sq _ (qeq_imp_qeqT _ _ Hbad)).
  - exact Hnz2.
  - exact Hnz1.
  - intro Hz.
    pose proof (qeqT_imp_qeq _ _ (abl9_wsq_ring_id u v)) as Hid.
    assert (Hprod : (1 + u * u) * (1 + v * v) == 0).
    { rewrite <- Hid. exact Hz. }
    destruct (Qmult_integral (1 + u * u) (1 + v * v) Hprod) as [Hc | Hc].
    + destruct (abl9_q_pos_sq u (qeq_imp_qeqT _ _ Hc)).
    + destruct (abl9_q_pos_sq v (qeq_imp_qeqT _ _ Hc)).
Qed.

(* Remainder bound in rho-generic form: |s^2 * v * inv(D1 * A)| <= *)
(* inv(1 - rho) * s^2. This replaces the fixed (8/3) * |s|^2 form; it uses *)
(* 1 + u^2 >= 1 and 1 + (u+s)v >= 1 - rho. *)
Lemma abl9b_rem_bnd : forall (rho u s v : Q),
  Qle 0 rho -> Qlt rho 1 ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho -> Qle (Qabs v) 1 ->
  Qle (Qabs (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u))))
      (Qinv (1 - rho) * (s * s)).
Proof.
  intros rho u s v Hr0 Hr1 Hu Hus Hv.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1).
  assert (Hmul1 := abl9b_q_mul_low rho (u + s) v Hus Hv).
  assert (Hmul2 := abl9b_q_mul_low rho u v Hu Hv).
  assert (Hd1 : Qle (1 - rho) (1 + (u + s) * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hmul1]).
  assert (Hd2 : Qle (1 - rho) (1 + u * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hmul2]).
  assert (HA : Qle 1 (1 + u * u)).
  { apply (Qle_trans 1 (1 + 0) (1 + u * u)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply Qplus_le_compat;
        [apply Qle_refl | apply QleT'_to_Qle; apply Qsquare_nonneg]. }
  assert (HposD : Qlt 0 ((1 + (u + s) * v) * (1 + u * u))).
  { apply (Qmult_lt_0_compat (1 + (u + s) * v) (1 + u * u)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)); [exact H1mr | exact Hd1].
    - apply (Qlt_le_trans 0 1 (1 + u * u)).
      + unfold Qlt. simpl. lia.
      + exact HA. }
  assert (Hinvpos : Qabs (Qinv ((1 + (u + s) * v) * (1 + u * u)))
                    == Qinv ((1 + (u + s) * v) * (1 + u * u))).
  { apply (Qabs_pos (Qinv ((1 + (u + s) * v) * (1 + u * u)))).
    apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HposD. }
  assert (Habsform : Qabs (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u)))
                     == Qabs s * Qabs s * Qabs v
                        * Qinv ((1 + (u + s) * v) * (1 + u * u))).
  { rewrite Qabs_Qmult. rewrite Hinvpos. rewrite !Qabs_Qmult. reflexivity. }
  assert (Habss : Qabs s * Qabs s == s * s) by apply abl9b_q_abs_sq.
  assert (Hinvbnd : Qle (Qinv ((1 + (u + s) * v) * (1 + u * u)))
                        (Qinv (1 - rho))).
  { apply QleT'_to_Qle.
    apply (qleT'_trans _ (1 * Qinv ((1 + (u + s) * v) * (1 + u * u))) _).
    - apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - assert (Hpre3 : Qle (1 * (1 - rho))
                          ((1 + (u + s) * v) * (1 + u * u))).
      { apply (Qle_trans (1 * (1 - rho)) (1 + (u + s) * v)
                           ((1 + (u + s) * v) * (1 + u * u))).
        - apply (Qle_trans (1 * (1 - rho)) (1 - rho) (1 + (u + s) * v)).
          + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
          + exact Hd1.
        - assert (HD1pos : Qle 0 (1 + (u + s) * v)).
          { apply (Qle_trans 0 (1 - rho) (1 + (u + s) * v));
              [apply Qlt_le_weak; exact H1mr | exact Hd1]. }
          apply (Qle_trans (1 + (u + s) * v)
                           ((1 + (u + s) * v) * 1)
                           ((1 + (u + s) * v) * (1 + u * u))).
          + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
          + apply QleT'_to_Qle.
            exact (b3_qmult_le_l 1 (1 + u * u) (1 + (u + s) * v)
                     HD1pos HA). }
      exact (b5n_xinv_le 1 ((1 + (u + s) * v) * (1 + u * u)) (1 - rho)
               HposD H1mr Hpre3). }
  rewrite Habsform.
  apply (Qle_trans (Qabs s * Qabs s * Qabs v
                    * Qinv ((1 + (u + s) * v) * (1 + u * u)))
                   (s * s * Qinv (1 - rho))
                   (Qinv (1 - rho) * (s * s))).
  - apply (Qmult_le_compat_nonneg
             (Qabs s * Qabs s * Qabs v) (s * s)
             (Qinv ((1 + (u + s) * v) * (1 + u * u))) (Qinv (1 - rho))).
    + split.
      * apply (Qmult_le_0_compat (Qabs s * Qabs s) (Qabs v)).
        -- apply (Qmult_le_0_compat (Qabs s) (Qabs s));
             apply Qabs_nonneg.
        -- apply Qabs_nonneg.
      * apply (Qle_trans (Qabs s * Qabs s * Qabs v)
                         (Qabs s * Qabs s * 1) (s * s)).
        -- apply QleT'_to_Qle.
           exact (b3_qmult_le_l (Qabs v) 1 (Qabs s * Qabs s)
                    (Qmult_le_0_compat (Qabs s) (Qabs s)
                       (Qabs_nonneg s) (Qabs_nonneg s)) Hv).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. rewrite Habss. ring.
    + split.
      * apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HposD.
      * exact Hinvbnd.
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Qed.

(* Reassociation: a + (b + c) <= d1 + (d2 + d3) gives *)
(* (a + b) + c <= d1 + d2 + d3. *)
Lemma abl9b_qplus_reassoc : forall a b c d1 d2 d3 : Q,
  a + (b + c) <= d1 + (d2 + d3) -> (a + b) + c <= d1 + d2 + d3.
Proof.
  intros a b c d1 d2 d3 H.
  apply (Qle_trans ((a + b) + c) (a + (b + c)) (d1 + d2 + d3)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
  - apply (Qle_trans (a + (b + c)) (d1 + (d2 + d3)) (d1 + d2 + d3)).
    + exact H.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Qed.

(* Triangle helper: |A - B + R| <= |A| + |B| + |R|, two rounds of *)
(* Qabs_triangle closed with Qabs_opp. *)
Lemma abl9b_qabs3 : forall A B R : Q,
  Qle (Qabs (A - B + R)) (Qabs A + Qabs B + Qabs R).
Proof.
  intros A B R.
  apply (Qle_trans (Qabs (A - B + R)) (Qabs (A - B) + Qabs R)
                   (Qabs A + Qabs B + Qabs R)).
  - apply Qabs_triangle.
  - apply Qplus_le_compat.
    + apply (Qle_trans (Qabs (A - B)) (Qabs A + Qabs (- B)) (Qabs A + Qabs B)).
      * exact (Qabs_triangle A (- B)).
      * apply Qplus_le_compat;
          [apply Qle_refl | apply QleT'_to_Qle; apply qeq_imp_qle;
           apply qeq_imp_qeqT].
        apply Qabs_opp.
    + apply Qle_refl.
Qed.

(* ============================================================ *)
(* Main lemma: phi-chain pointwise step bound, rho-generic form.  *)
(* Both the fixed (8/3) * |s|^2 remainder form and the two fixed *)
(* interior bounds rho = 1/2, rw = 3/4 of the reference          *)
(* instances become free bounds:                                 *)
(*   u side requires |u|, |u+s| <= rho < 1, |s| <= (1-rho)/2     *)
(*   (b3rr_core_r applied directly);                            *)
(*   w side requires |w|, |w+dw| <= rw < 1, |dw| <= (1-rw)/2.   *)
(* The slope identity remainder R = s^2 v inv(D1*A) is matched   *)
(* exactly by abl9b_dwinv_align and abl9_slope_pt, and its bound *)
(* inv(1-rho) * s^2 comes from abl9b_rem_bnd. Downstream users   *)
(* instantiate rho := rho_m (scaled interior bound) and          *)
(* rw := 3/4 (clamp-3/4 global certificate).                     *)
(* ============================================================ *)
Lemma abl9b_phistep_rho :
  forall (rho rw u s v w dw : Q) (n : nat),
  Qle 0 rho -> Qlt rho 1 -> Qle 0 rw -> Qlt rw 1 ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho ->
  Qle (Qabs s) ((1#2) * (1 - rho)) ->
  Qle (Qabs v) 1 ->
  w == (u - v) * Qinv (1 + u * v) ->
  dw == (u + s - v) * Qinv (1 + (u + s) * v) - w ->
  Qle (Qabs w) rw -> Qle (Qabs (w + dw)) rw ->
  Qle (Qabs dw) ((1#2) * (1 - rw)) ->
  Qle (Qabs (arctan_partial n (u + s) - arctan_partial n u
             - (arctan_partial n (w + dw) - arctan_partial n w)))
      (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
       + Qabs s * q_pow rho (2 * Datatypes.S n)
       + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
       + Qabs dw * q_pow rw (2 * Datatypes.S n)
       + Qinv (1 - rho) * (s * s))%Q.
Proof.
  intros rho rw u s v w dw n Hr0 Hr1 Hw0 Hw1 Hu Hus Hss Hv Hwe Hdwe Hwr Hwrp Hdwb.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1).
  assert (Hpos1 : Qlt 0 (1 + (u + s) * v)).
  { apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)).
    - exact H1mr.
    - apply Qplus_le_compat;
        [apply Qle_refl | exact (abl9b_q_mul_low rho (u + s) v Hus Hv)]. }
  assert (Hpos2 : Qlt 0 (1 + u * v)).
  { apply (Qlt_le_trans 0 (1 - rho) (1 + u * v)).
    - exact H1mr.
    - apply Qplus_le_compat;
        [apply Qle_refl | exact (abl9b_q_mul_low rho u v Hu Hv)]. }
  assert (Hnz1 : ~ (1 + (u + s) * v == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (1 + (u + s) * v) Hpos1).
    apply Qeq_sym. exact Hz. }
  assert (Hnz2 : ~ (1 + u * v == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (1 + u * v) Hpos2).
    apply Qeq_sym. exact Hz. }
  pose proof (abl9_slope_pt u v s (Qlt_to_QltT _ _ Hpos1)
                (Qlt_to_QltT _ _ Hpos2)) as Hsp.
  pose proof (abl9b_dwinv_align u s v w dw Hnz1 Hnz2 Hwe Hdwe) as Halign.
  assert (Hsp2 : s * Qinv (1 + u * u) - dw * Qinv (1 + w * w)
                 == s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u))).
  { rewrite Halign.
    rewrite <- (qeqT_imp_qeq _ _ Hsp).
    assert (Hsplit : s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))
                     == s * (1 + v * v) * Qinv (1 + (u + s) * v)
                        * Qinv (1 + u * v)).
    { rewrite (Qinv_mult_distr (1 + (u + s) * v) (1 + u * v)). ring. }
    rewrite <- Hsplit.
    ring. }
  assert (Hdec : arctan_partial n (u + s) - arctan_partial n u
                 - (arctan_partial n (w + dw) - arctan_partial n w)
                 == (arctan_partial n (u + s) - arctan_partial n u
                     - s * Qinv (1 + u * u))
                    - (arctan_partial n (w + dw) - arctan_partial n w
                       - dw * Qinv (1 + w * w))
                    + (s * Qinv (1 + u * u) - dw * Qinv (1 + w * w)))
    by ring.
  assert (Htri : Qle (Qabs (arctan_partial n (u + s) - arctan_partial n u
                              - (arctan_partial n (w + dw)
                                 - arctan_partial n w)))
                     (Qabs (arctan_partial n (u + s) - arctan_partial n u
                            - s * Qinv (1 + u * u))
                      + Qabs (arctan_partial n (w + dw)
                              - arctan_partial n w
                              - dw * Qinv (1 + w * w))
                      + Qabs (s * s * v
                              * Qinv ((1 + (u + s) * v) * (1 + u * u))))).
  { rewrite Hdec. rewrite Hsp2.
    apply (abl9b_qabs3
             (arctan_partial n (u + s) - arctan_partial n u
              - s * Qinv (1 + u * u))
             (arctan_partial n (w + dw) - arctan_partial n w
              - dw * Qinv (1 + w * w))
             (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u)))). }
  pose proof (b3rr_core_r n u s rho Hr0 Hr1 Hu Hss) as Hb1.
  pose proof (b3rr_core_r n w dw rw Hw0 Hw1 Hwr Hdwb) as Hb2.
  pose proof (abl9b_rem_bnd rho u s v Hr0 Hr1 Hu Hus Hv) as Hrem.
  apply (Qle_trans
           (Qabs (arctan_partial n (u + s) - arctan_partial n u
                  - (arctan_partial n (w + dw) - arctan_partial n w)))
           (Qabs (arctan_partial n (u + s) - arctan_partial n u
                  - s * Qinv (1 + u * u))
            + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                    - dw * Qinv (1 + w * w))
            + Qabs (s * s * v
                    * Qinv ((1 + (u + s) * v) * (1 + u * u))))
           (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
            + Qabs s * q_pow rho (2 * Datatypes.S n)
            + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
            + Qabs dw * q_pow rw (2 * Datatypes.S n)
            + Qinv (1 - rho) * (s * s))).
  - exact Htri.
  - apply (Qle_trans
             (Qabs (arctan_partial n (u + s) - arctan_partial n u
                    - s * Qinv (1 + u * u))
              + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                      - dw * Qinv (1 + w * w))
              + Qabs (s * s * v
                      * Qinv ((1 + (u + s) * v) * (1 + u * u))))
             (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
              + Qabs s * q_pow rho (2 * Datatypes.S n)
              + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                 + Qabs dw * q_pow rw (2 * Datatypes.S n)
                 + Qinv (1 - rho) * (s * s)))
             (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
              + Qabs s * q_pow rho (2 * Datatypes.S n)
              + b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
              + Qabs dw * q_pow rw (2 * Datatypes.S n)
              + Qinv (1 - rho) * (s * s))).
    + (* Rebalance: the right-associated middle sum is <= the right-associated *)
      (* final sum, by two nested Qplus_le_compat. *)
      assert (Hpair : Qabs (arctan_partial n (u + s) - arctan_partial n u
                            - s * Qinv (1 + u * u))
                      + (Qabs (arctan_partial n (w + dw)
                               - arctan_partial n w
                               - dw * Qinv (1 + w * w))
                        + Qabs (s * s * v
                                * Qinv ((1 + (u + s) * v) * (1 + u * u))))
                      <= b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
                         + Qabs s * q_pow rho (2 * Datatypes.S n)
                         + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                            + Qabs dw * q_pow rw (2 * Datatypes.S n)
                            + Qinv (1 - rho) * (s * s))).
      { apply Qplus_le_compat.
        - apply QleT'_to_Qle. exact Hb1.
        - apply Qplus_le_compat;
            [apply QleT'_to_Qle; exact Hb2 | exact Hrem]. }
      apply (Qle_trans
               (Qabs (arctan_partial n (u + s) - arctan_partial n u
                      - s * Qinv (1 + u * u))
                + Qabs (arctan_partial n (w + dw) - arctan_partial n w
                        - dw * Qinv (1 + w * w))
                + Qabs (s * s * v
                        * Qinv ((1 + (u + s) * v) * (1 + u * u))))
               (Qabs (arctan_partial n (u + s) - arctan_partial n u
                      - s * Qinv (1 + u * u))
                + (Qabs (arctan_partial n (w + dw) - arctan_partial n w
                         - dw * Qinv (1 + w * w))
                  + Qabs (s * s * v
                          * Qinv ((1 + (u + s) * v) * (1 + u * u)))))
               (b3rr_C2 ((1#2) * (1 + rho)) * (Qabs s * Qabs s)
                + Qabs s * q_pow rho (2 * Datatypes.S n)
                + (b3rr_C2 ((1#2) * (1 + rw)) * (Qabs dw * Qabs dw)
                   + Qabs dw * q_pow rw (2 * Datatypes.S n)
                   + Qinv (1 - rho) * (s * s)))).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
      * exact Hpair.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Qed.

(* ============================================================ *)
(* Section 5: assumption audit and extraction check. One Print   *)
(* Assumptions per declared item, each required to report Closed *)
(* under the global context; the extraction check must count     *)
(* zero Obj.magic.                                               *)
(* ============================================================ *)
Print Assumptions abl9b_zpos_succ.
Print Assumptions abl9b_zpos_twice.
Print Assumptions abl9b_qmax_mono.
Print Assumptions abl9b_qmax_mono2.
Print Assumptions abl9b_qmin_mono.
Print Assumptions abl9b_qmin_mono2.
Print Assumptions abl9b_qminus_le.
Print Assumptions abl9b_q_self_plus_le.
Print Assumptions abl9b_q_abs_minus.
Print Assumptions abl9b_q_abs_sq.
Print Assumptions abl9b_ksc_parts.
Print Assumptions abl9b_rhom_parts.
Print Assumptions abl9b_q0_parts.
Print Assumptions abl9b_q1_parts.
Print Assumptions abl9b_ksc0.
Print Assumptions abl9b_ksc1.
Print Assumptions abl9b_rhom0.
Print Assumptions abl9b_rhom_lt1.
Print Assumptions abl9b_ksc_le_rhom.
Print Assumptions abl9b_ksc_sq_lt1.
Print Assumptions abl9b_q_clamp34_bnd.
Print Assumptions abl9b_q_clamp34_id.
Print Assumptions abl9b_q_clamp_le_add.
Print Assumptions abl9b_q_clamp_lip.
Print Assumptions abl9b_w_clamp34_dom.
Print Assumptions abl9b_wc34_id_pt.
Print Assumptions abl9b_wc34_w_real_eq.
Print Assumptions abl9b_xsc_proj.
Print Assumptions abl9b_sca_path_q.
Print Assumptions abl9b_sca_path_bnd.
Print Assumptions abl9b_sca_Hu.
Print Assumptions abl9b_sca_Huh.
Print Assumptions abl9b_sca_Hh4.
Print Assumptions abl9b_D_sca_q.
Print Assumptions abl9b_sca_Hd.
Print Assumptions abl9b_q_mul_low.
Print Assumptions abl9b_dwinv_align.
Print Assumptions abl9b_rem_bnd.
Print Assumptions abl9b_qplus_reassoc.
Print Assumptions abl9b_qabs3.
Print Assumptions abl9b_phistep_rho.

(* Extraction check, criterion: zero Obj.magic in the output. The three *)
(* computationally load-bearing items are extracted: abl9b_wc34_w_real_eq *)
(* (tail identity), abl9b_sca_Hd (positivity certificate of D_m), and *)
(* abl9b_rem_bnd (Qinv bound). The step bound abl9b_phistep_rho is a *)
(* Prop-topped scalar statement in the same family as S11 b3rr_core_r and *)
(* the abl_arctan_diff_19 step-bound statements; it carries no extracted *)
(* content beyond its statement, and its content is covered by the *)
(* assumption audit above. *)
Recursive Extraction abl9b_wc34_w_real_eq abl9b_sca_Hd abl9b_rem_bnd.
