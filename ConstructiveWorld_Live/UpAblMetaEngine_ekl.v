(* ========================================================================= *)
(* Module      : UpAblMetaEngine_ekl                                         *)
(* Mission.    entropy/log identity face of UpAblMetaEngine: the Z_align     *)
(*             slot dissolution five (zpd: slot body, Id-to-real_eq          *)
(*             normalization transport, positivity discharge), the bool      *)
(*             two-point KL decomposition nine (e49m: esum2 machinery and    *)
(*             the complete instance theorems), the dist log-linear eq       *)
(*             closure five (ydle: main lemma, short-chain reproof, fully    *)
(*             explicit instance forms, concrete-layer twins), and the       *)
(*             four reduction faces (ydll: le_b_not_gt, log tangent,         *)
(*             conditional strictness, LPO barrier ydll_lpo_barrier);       *)
(*             the four segments are chained in order, external             *)
(*             dependencies only, zero cross-references among them.          *)
(* Dependencies. Stdlib List, QArith.Qring, QArith.QArith, Arith.PeanoNat;  *)
(*             modules S01_BaseRing through S15_TailFEPUp, UpReqExpPos,      *)
(*             UpAblZposReal, UpAblEps49RKDBase, G07_KLWall,                 *)
(*             UpReqKLSTangent, UpReqAlgebra, UpRealLeB of this              *)
(*             development; no leaf dependencies.                            *)
(* References. ConstructiveWorld_Live/UpAblMetaEngine.v lines 1-585, first  *)
(*             contiguous band: shared header Requires 32-43, zpd 44-125,   *)
(*             e49m 126-280, ydle 282-395, ydll 397-585; proof bodies       *)
(*             carried verbatim. Statement-face note: the zpd and ydle      *)
(*             statements spell their order/equality premises through the   *)
(*             class projections (lt/req/zero/one and the @lt/@req/@log/    *)
(*             @one spellings); the instance RealEnhancedReal sets          *)
(*             lt := real_lt, req := real_eq, zero := real_zero,            *)
(*             one := real_one, so those statements here align to the       *)
(*             global faces (real_lt real_zero, real_eq, real_log,          *)
(*             real_plus x (real_opp real_one)) -- unfold-verbatim          *)
(*             convertible to the stone face, semantics zero-change,        *)
(*             proof bodies untouched.                                      *)
(* Constructivity. every statement is Set-carried; Print Assumptions        *)
(*             anchors each named lemma/theorem face; compile and PA        *)
(*             gating is run by the main loop (not run in                   *)
(*             this session).                                               *)
(* Build.      rocq c -native-compiler no -q with the development root      *)
(*             mapped empty, under the thermal-guard wrapper; fired by the  *)
(*             main loop.                                                   *)
(* ========================================================================= *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Arith.PeanoNat.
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
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpReqExpPos.
Require Import UpAblZposReal.
Require Import UpAblEps49RKDBase.
Require Import G07_KLWall.
Require Import UpReqKLSTangent.
Require Import UpReqAlgebra.
Require Import UpRealLeB.

Import RealInterfaceEnhancedMod.

(* ---- Z_align slot dissolution on the real-layer list sum: verbatim instance body, normalization transport from Id to real_eq, and positivity discharge ---- *)

Definition zpd_slot_Z_align (X : Set) (l : list X)
  (reward : X -> Real) (beta : Real) (beta_pos : real_lt real_zero beta)
  (pi_ref : X -> Real) : Real :=
  real_list_sum X (fun s => mult (pi_ref s)
    (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l.

Theorem zpd_norm_id_to_real_eq :
  forall (X : Set) (l : list X) (pi_ref : X -> Real),
    Id (real_list_sum X pi_ref l) one ->
    real_eq (real_list_sum X pi_ref l) real_one.
Proof.
  intros X l pi_ref H.
  exact (match H in Id _ y
         return real_eq (real_list_sum X pi_ref l) y
         with
         | id_refl => real_eq_refl (real_list_sum X pi_ref l)
         end).
Qed.

Theorem zpd_slot_body_conv_zabr :
  forall (X : Set) (l : list X) (reward : X -> Real) (beta : Real)
         (beta_pos : lt zero beta) (pi_ref : X -> Real),
    Id (zpd_slot_Z_align X l reward beta beta_pos pi_ref)
       (zabr_Z_align X l reward beta beta_pos pi_ref).
Proof.
  intros X l reward beta beta_pos pi_ref.
  exact id_refl.
Qed.

Theorem zpd_sum_over_S_pos_slot :
  forall (X : Set) (f : X -> Real) (l : list X),
    Not (Id l nil) ->
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (real_list_sum X f l).
Proof.
  intros X f l Hnn Hf.
  exact (zabr_sum_over_S_pos X f l Hnn Hf).
Qed.

Theorem zpd_Z_align_pos_slot :
  forall (X : Set) (l : list X) (reward : X -> Real) (beta : Real)
         (beta_pos : real_lt real_zero beta) (pi_ref : X -> Real),
    (forall s : X, real_lt real_zero (pi_ref s)) ->
    Id (real_list_sum X pi_ref l) one ->
    real_lt real_zero (zpd_slot_Z_align X l reward beta beta_pos pi_ref).
Proof.
  intros X l reward beta beta_pos pi_ref Hrefpos Hnorm.
  unfold zpd_slot_Z_align.
  assert (HnormEq : real_eq (real_list_sum X pi_ref l) real_one).
  { exact (zpd_norm_id_to_real_eq X l pi_ref Hnorm). }
  assert (Hnn : Not (Id l nil)).
  { intro Hnil.
    assert (Hsum0 : real_eq (real_list_sum X pi_ref l) real_zero).
    { exact (real_eq_trans (real_list_sum X pi_ref l)
               (real_list_sum X pi_ref nil) real_zero
               (match Hnil in Id _ y return
                  real_eq (real_list_sum X pi_ref l)
                          (real_list_sum X pi_ref y)
                with id_refl => real_eq_refl _ end)
               (real_eq_refl real_zero)). }
    exact (upreq_real_zero_ne_one
            (real_eq_trans real_zero (real_list_sum X pi_ref l) real_one
               (real_eq_sym (real_list_sum X pi_ref l) real_zero Hsum0)
               HnormEq)). }
  exact (zabr_sum_over_S_pos X
           (fun s => mult (pi_ref s)
              (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))) l
           Hnn
           (fun s => mult_positive (pi_ref s)
              (exp_neg (opp (mult (inv_pos beta beta_pos) (reward s))))
              (Hrefpos s)
              (exp_neg_pos
                 (opp (mult (inv_pos beta beta_pos) (reward s)))))).
Qed.

(* ---- bool two-point state space: the four structural premises (sum ext/add/linear and partition positivity) proved internally, giving the complete instance with only (Hp, Hnormp) ---- *)

Definition e49m_esum2 (f : bool -> Real) : Real :=
  real_plus (f true) (f false).

Lemma e49m_esum2_ext : forall (f g : bool -> Real),
  (forall s : bool, real_eq (f s) (g s)) -> real_eq (e49m_esum2 f) (e49m_esum2 g).
Proof.
  intros f g H. unfold e49m_esum2.
  exact (RealSetoid.real_eq_plus_compat_adapt
           (f true) (g true) (f false) (g false) (H true) (H false)).
Qed.

Lemma e49m_esum2_add : forall (f g : bool -> Real),
  real_eq (e49m_esum2 (fun s : bool => real_plus (f s) (g s)))
          (real_plus (e49m_esum2 f) (e49m_esum2 g)).
Proof. intros f g. unfold e49m_esum2. rkd_alg. Qed.

Lemma e49m_esum2_linear : forall (a : Real) (f : bool -> Real),
  real_eq (e49m_esum2 (fun s : bool => real_mult a (f s)))
          (real_mult a (e49m_esum2 f)).
Proof. intros a f. unfold e49m_esum2. rkd_alg. Qed.

Lemma e49m_esum2_pos2 : forall (x y : Real),
  real_lt real_zero x -> real_lt real_zero y ->
  real_lt real_zero (real_plus x y).
Proof.
  intros x y Hx Hy.
  apply (RealSetoid.real_lt_id_l real_zero (real_plus real_zero real_zero)
                                  (real_plus x y)).
  - apply (real_eq_sym (real_plus real_zero real_zero) real_zero).
    apply (real_plus_zero real_zero).
  - apply (real_lt_plus_compat real_zero x real_zero y).
    + exact Hx.
    + exact Hy.
Qed.

Lemma e49m_partition2_pos : forall (e : bool -> Real) (D : Real)
  (D_pos : real_lt real_zero D),
  real_lt real_zero
    (e49m_esum2 (fun s : bool => real_exp_neg
                                 (real_mult (real_inv_pos D D_pos) (e s)))).
Proof.
  intros e D D_pos. unfold e49m_esum2. apply e49m_esum2_pos2.
  - apply real_exp_neg_pos.
  - apply real_exp_neg_pos.
Qed.

Theorem e49m_real_kl_decomp_full :
  forall (S : Type) (sumf : (S -> Real) -> Real)
    (sumf_ext : forall (f g : S -> Real),
      (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g))
    (sumf_add : forall (f g : S -> Real),
      real_eq (sumf (fun s : S => real_plus (f s) (g s)))
              (real_plus (sumf f) (sumf g)))
    (sumf_linear : forall (a : Real) (f : S -> Real),
      real_eq (sumf (fun s : S => real_mult a (f s))) (real_mult a (sumf f)))
    (e : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z : Real) (Z_pos : real_lt real_zero Z)
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s))
    (Hnormp : real_eq (sumf p) real_one)
    (Hnormb : real_eq (sumf (real_boltzmann_dist_r S e D D_pos Z Z_pos)) real_one),
  real_eq (real_free_energy S sumf e D p Hp)
          (real_plus
             (real_free_energy S sumf e D
                (real_boltzmann_dist_r S e D D_pos Z Z_pos)
                (real_boltzmann_dist_r_pos S e D D_pos Z Z_pos))
             (real_mult D
                (sumf (fun s : S =>
                   real_kl_term (p s)
                     (real_boltzmann_dist_r S e D D_pos Z Z_pos s)
                     (Hp s)
                     (real_boltzmann_dist_r_pos S e D D_pos Z Z_pos s))))).
Proof.
  intros S sumf sumf_ext sumf_add sumf_linear e D D_pos Z Z_pos p Hp Hnormp Hnormb.
  exact (rkd_kl_decomp_full S sumf sumf_ext sumf_add sumf_linear
           e D D_pos Z Z_pos p Hp Hnormp Hnormb).
Qed.

Theorem e49m_boltzmann_normalized_bool :
  forall (e : bool -> Real) (D : Real) (D_pos : real_lt real_zero D),
  real_eq
    (e49m_esum2 (real_boltzmann_dist_r bool e D D_pos
                   (e49m_esum2 (fun s : bool => real_exp_neg
                                    (real_mult (real_inv_pos D D_pos) (e s))))
                   (e49m_partition2_pos e D D_pos)))
    real_one.
Proof.
  intros e D D_pos.
  exact (rkd_boltzmann_normalized bool e49m_esum2 e49m_esum2_ext
           e49m_esum2_linear e D D_pos
           (e49m_esum2 (fun s : bool => real_exp_neg
                            (real_mult (real_inv_pos D D_pos) (e s))))
           (e49m_partition2_pos e D D_pos)
           (real_eq_refl _)).
Qed.

Theorem e49m_real_kl_decomp_full_bool :
  forall (e : bool -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s))
    (Hnormp : real_eq (e49m_esum2 p) real_one),
  real_eq (real_free_energy bool e49m_esum2 e D p Hp)
          (real_plus
             (real_free_energy bool e49m_esum2 e D
                (real_boltzmann_dist_r bool e D D_pos
                   (e49m_esum2 (fun s : bool => real_exp_neg
                                    (real_mult (real_inv_pos D D_pos) (e s))))
                   (e49m_partition2_pos e D D_pos))
                (real_boltzmann_dist_r_pos bool e D D_pos
                   (e49m_esum2 (fun s : bool => real_exp_neg
                                    (real_mult (real_inv_pos D D_pos) (e s))))
                   (e49m_partition2_pos e D D_pos)))
             (real_mult D
                (e49m_esum2 (fun s : bool =>
                   real_kl_term (p s)
                     (real_boltzmann_dist_r bool e D D_pos
                        (e49m_esum2 (fun s0 : bool => real_exp_neg
                                         (real_mult (real_inv_pos D D_pos) (e s0))))
                        (e49m_partition2_pos e D D_pos) s)
                     (Hp s)
                     (real_boltzmann_dist_r_pos bool e D D_pos
                        (e49m_esum2 (fun s0 : bool => real_exp_neg
                                         (real_mult (real_inv_pos D D_pos) (e s0))))
                        (e49m_partition2_pos e D D_pos) s))))).
Proof.
  intros e D D_pos p Hp Hnormp.
  exact (rkd_kl_decomp_full_partition bool e49m_esum2 e49m_esum2_ext
           e49m_esum2_add e49m_esum2_linear e D D_pos p Hp Hnormp
           (e49m_partition2_pos e D D_pos)).
Qed.

(* ---- eq-side closure faces of the log-equals-linear family: main lemma, short-chain reproof, fully explicit instance forms, concrete-layer twin certificates ---- *)

Lemma ydle_dist_log_eq_linear_short : forall (x : Real) (Hx : real_lt real_zero x),
  real_eq (real_log x Hx) (real_plus x (real_opp real_one)) -> real_eq x real_one.
Proof.
  intros x Hx Heqlin.


  assert (Heq : real_eq (real_log x Hx) (real_plus x (real_opp real_one)))
    by exact Heqlin.
  apply (real_weak_trich x real_one).
  -
    intro Hlt.
    assert (Htan : real_lt (real_log x Hx) (real_plus x (real_opp real_one)))
      by exact (klst_log_tangent_neg x Hx Hlt).
    exact (real_lt_irrefl (real_plus x (real_opp real_one))
             (RealSetoid.real_lt_compat (real_log x Hx)
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             Heq
                             (real_eq_refl (real_plus x (real_opp real_one)))
                             Htan)).
  -
    intro Hlt.
    assert (Htan : real_lt (real_log x Hx) (real_plus x (real_opp real_one)))
      by exact (klst_log_tangent_pos x Hx Hlt).
    exact (real_lt_irrefl (real_plus x (real_opp real_one))
             (RealSetoid.real_lt_compat (real_log x Hx)
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             Heq
                             (real_eq_refl (real_plus x (real_opp real_one)))
                             Htan)).
Qed.

Lemma ydle_dist_log_eq_linear : forall (x : Real) (Hx : real_lt real_zero x),
  real_eq (real_log x Hx) (real_plus x (real_opp real_one)) -> real_eq x real_one.
Proof.
  intros x Hx Heqlin.
  exact (t1_log_eq_linear_inject x Hx Heqlin).
Qed.

Lemma ydle_dist_log_eq_linear_ex :
  forall (x : Real)
         (Hx : real_lt real_zero x),
    real_eq (real_log x Hx) (real_plus x (real_opp real_one)) ->
    real_eq x real_one.
Proof.
  intros x Hx Heqlin.
  exact (ydle_dist_log_eq_linear x Hx Heqlin).
Qed.

Lemma ydle_dist_log_eq_linear_real : forall (x : Real) (Hx : real_lt real_zero x),
  real_eq (real_log x Hx) (real_plus x (real_opp real_one)) -> real_eq x real_one.
Proof.
  intros x Hx Heq.
  exact (t1_log_eq_linear_inject x Hx Heq).
Qed.

Lemma ydle_dist_log_eq_linear_short_real : forall (x : Real) (Hx : real_lt real_zero x),
  real_eq (real_log x Hx) (real_plus x (real_opp real_one)) -> real_eq x real_one.
Proof.
  intros x Hx Heq.
  apply (real_weak_trich x real_one).
  -
    intro Hlt.
    assert (Htan : real_lt (real_log x Hx) (real_plus x (real_opp real_one)))
      by exact (klst_log_tangent_neg x Hx Hlt).
    exact (real_lt_irrefl (real_plus x (real_opp real_one))
             (RealSetoid.real_lt_compat (real_log x Hx)
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             Heq
                             (real_eq_refl (real_plus x (real_opp real_one)))
                             Htan)).
  -
    intro Hlt.
    assert (Htan : real_lt (real_log x Hx) (real_plus x (real_opp real_one)))
      by exact (klst_log_tangent_pos x Hx Hlt).
    exact (real_lt_irrefl (real_plus x (real_opp real_one))
             (RealSetoid.real_lt_compat (real_log x Hx)
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             (real_plus x (real_opp real_one))
                             Heq
                             (real_eq_refl (real_plus x (real_opp real_one)))
                             Htan)).
Qed.

(* ---- reduction from the premise instance to the real zero-equality decision Or-form; the reverse strict branch (eps-gap contradiction) closed ---- *)

Lemma ydll_le_b_not_gt :
  forall a b : Real, real_le_b a b -> Not (real_lt b a).
Proof.
  intros a b Hleb Hba.
  destruct Hba as [e0 [He0T [N0 H0]]].
  specialize (Hleb (real_const e0) (real_const_pos e0 He0T)).
  destruct Hleb as [e1 [He1T [N1 H1]]].
  pose proof (QltT_to_Qlt 0 e1 He1T) as H01.
  set (n := Nat.max N0 N1).
  assert (H0n : QltT e0 (projT1 a n - projT1 b n)).
  { apply (H0 n). apply NatLe_lift. apply Nat.le_max_l. }
  assert (H1n : QltT e1 (projT1 (real_plus b (real_const e0)) n - projT1 a n)).
  { apply (H1 n). apply NatLe_lift. apply Nat.le_max_r. }
  assert (Hpt : projT1 (real_plus b (real_const e0)) n == projT1 b n + e0).
  { destruct b as [ub Hb]. unfold real_const. simpl. ring. }
  pose proof (QltT_to_Qlt e1 _ H1n) as H1nQ.
  setoid_rewrite Hpt in H1nQ.
  pose proof (QltT_to_Qlt e0 _ H0n) as H0nQ.
  assert (Hsum : Qlt (e1 + e0)
                   (projT1 b n + e0 - projT1 a n
                    + (projT1 a n - projT1 b n))).
  { apply (Qplus_lt_compat e1 (projT1 b n + e0 - projT1 a n)
                           e0 (projT1 a n - projT1 b n)).
    - exact H1nQ.
    - exact H0nQ. }
  assert (Hring : projT1 b n + e0 - projT1 a n
                  + (projT1 a n - projT1 b n) == e0) by ring.
  rewrite Hring in Hsum.
  destruct (Qlt_le_dec e1 0) as [Hlt10 | Hle01].
  - exact (match Qlt_irrefl e1 (Qle_lt_trans e1 0 e1 (Qlt_le_weak e1 0 Hlt10) H01) with end).
  - assert (Hle' : Qle (0 + e0) (e1 + e0)).
    { apply (Qplus_le_compat 0 e1 e0 e0).
      - exact Hle01.
      - apply Qle_refl. }
    rewrite Qplus_0_l in Hle'.
    exact (match Qlt_irrefl (e1 + e0)
             (Qlt_le_trans (e1 + e0) e0 (e1 + e0) Hsum Hle') with end).
Qed.

Lemma ydll_log_tangent_not_gt :
  forall (x : Real) (Hx : real_lt real_zero x),
  Not (real_lt (real_plus x (real_opp real_one)) (real_log x Hx)).
Proof.
  intros x Hx Hgt.
  apply (ydll_le_b_not_gt (real_log x Hx) (real_plus x (real_opp real_one))).
  - exact (real_log_le_linear_B x Hx).
  - exact Hgt.
Qed.

Lemma ydll_cond_strict_of_ne_one :
  (forall (x : Real) (Hx : real_lt real_zero x),
    real_le (real_log x Hx) (real_plus x (real_opp real_one))) ->
  forall (x : Real) (Hx : real_lt real_zero x),
  Not (real_eq x real_one) ->
  real_lt (real_log x Hx) (real_plus x (real_opp real_one)).
Proof.
  intros Hslot x Hx Hne1.
  destruct (Hslot x Hx) as [Hlt | Heq].
  - exact Hlt.
  - exact (match Hne1 (t1_log_eq_linear_inject x Hx Heq) with end).
Qed.

Theorem ydll_lpo_barrier :
  (forall (x : Real) (Hx : real_lt real_zero x),
    real_le (real_log x Hx) (real_plus x (real_opp real_one))) ->
  forall u : Real, Or (Not (real_eq u real_zero)) (real_eq u real_zero).
Proof.
  intros Hslot u.
  assert (Hxe : real_lt real_zero (real_exp_neg u))
    by exact (real_exp_neg_pos u).
  destruct (Hslot (real_exp_neg u) Hxe) as [Hlt | Heq].
  -
    apply inl. intro Hu0.
    assert (Hx1 : real_eq (real_exp_neg u) real_one).
    { exact (real_eq_trans (real_exp_neg u)
                           (cauchy_real_exp (real_opp real_zero)) real_one
               (cauchy_real_exp_wd (real_opp u) (real_opp real_zero)
                  (RealSetoid.real_eq_opp_compat u real_zero Hu0))
               (real_eq_trans (cauchy_real_exp (real_opp real_zero))
                              (cauchy_real_exp real_zero) real_one
                  (cauchy_real_exp_wd (real_opp real_zero) real_zero
                     real_opp_zero)
                  cauchy_real_exp_zero)). }
    assert (Hlog0 : real_eq (real_log (real_exp_neg u) Hxe) real_zero).
    { exact (real_eq_trans (real_log (real_exp_neg u) Hxe)
                           (real_log real_one real_lt_zero_one) real_zero
               (real_log_wd (real_exp_neg u) real_one Hxe real_lt_zero_one
                  Hx1)
               (real_log_one real_lt_zero_one)). }
    assert (Hrhs0 : real_eq (real_plus (real_exp_neg u) (real_opp real_one))
                            real_zero).
    { exact (real_eq_trans (real_plus (real_exp_neg u) (real_opp real_one))
                           (real_plus real_one (real_opp real_one)) real_zero
               (RealSetoid.real_eq_plus_compat (real_exp_neg u)
                  (real_opp real_one) real_one (real_opp real_one) Hx1
                  (real_eq_refl (real_opp real_one)))
               (real_plus_opp real_one)). }
    exact (real_lt_irrefl real_zero
             (RealSetoid.real_lt_compat (real_log (real_exp_neg u) Hxe)
                                        real_zero
                                        (real_plus (real_exp_neg u)
                                           (real_opp real_one))
                                        real_zero
                                        Hlog0 Hrhs0 Hlt)).
  -
    assert (Hequ : real_eq (real_log (real_exp_neg u) Hxe) (real_opp u)).
    { exact (log_inv_exp_neg_thm (real_opp u) Hxe). }
    assert (Hreq : real_eq (real_opp u)
                           (real_plus (real_exp_neg u) (real_opp real_one))).
    { exact (real_eq_trans (real_opp u) (real_log (real_exp_neg u) Hxe)
                           (real_plus (real_exp_neg u) (real_opp real_one))
               (real_eq_sym (real_log (real_exp_neg u) Hxe) (real_opp u) Hequ)
               Heq). }
    assert (Hneg : Not (real_lt u real_zero)).
    { intro Hult.
      assert (Houpos : real_lt real_zero (real_opp u)).
      { exact (RealSetoid.real_lt_id_l real_zero (real_opp real_zero)
                 (real_opp u)
                 (real_eq_sym (real_opp real_zero) real_zero real_opp_zero)
                 (real_opp_lt_compat u real_zero Hult)). }
      assert (Hx1lt : real_lt real_one (real_exp_neg u)).
      { exact (RealSetoid.real_lt_id_l real_one (cauchy_real_exp real_zero)
                 (real_exp_neg u)
                 (real_eq_sym (cauchy_real_exp real_zero) real_one
                    cauchy_real_exp_zero)
                 (cauchy_real_exp_mono real_zero (real_opp u) Houpos)). }
      exact (real_lt_irrefl (real_plus (real_exp_neg u) (real_opp real_one))
               (RealSetoid.real_lt_compat (real_log (real_exp_neg u) Hxe)
                                          (real_plus (real_exp_neg u)
                                             (real_opp real_one))
                                          (real_plus (real_exp_neg u)
                                             (real_opp real_one))
                                          (real_plus (real_exp_neg u)
                                             (real_opp real_one))
                                          Heq
                                          (real_eq_refl (real_plus
                                             (real_exp_neg u)
                                             (real_opp real_one)))
                                          (klst_log_tangent_pos
                                             (real_exp_neg u) Hxe Hx1lt))). }
    assert (Hpos : Not (real_lt real_zero u)).
    { intro Hugt.
      assert (Hxlt1 : real_lt (real_exp_neg u) real_one).
      { exact (RealSetoid.real_lt_id_r (cauchy_real_exp (real_opp u))
                 (cauchy_real_exp real_zero) real_one cauchy_real_exp_zero
                 (cauchy_real_exp_mono (real_opp u) real_zero
                    (real_lt_zero_opp u Hugt))). }
      exact (real_lt_irrefl (real_plus (real_exp_neg u) (real_opp real_one))
               (RealSetoid.real_lt_compat (real_log (real_exp_neg u) Hxe)
                                          (real_plus (real_exp_neg u)
                                             (real_opp real_one))
                                          (real_plus (real_exp_neg u)
                                             (real_opp real_one))
                                          (real_plus (real_exp_neg u)
                                             (real_opp real_one))
                                          Heq
                                          (real_eq_refl (real_plus
                                             (real_exp_neg u)
                                             (real_opp real_one)))
                                          (klst_log_tangent_neg
                                             (real_exp_neg u) Hxe Hxlt1))). }
    apply inr. exact (real_weak_trich u real_zero Hneg Hpos).
Qed.

Print Assumptions zpd_norm_id_to_real_eq.
Print Assumptions zpd_slot_body_conv_zabr.
Print Assumptions zpd_sum_over_S_pos_slot.
Print Assumptions zpd_Z_align_pos_slot.
Print Assumptions e49m_esum2_ext.
Print Assumptions e49m_esum2_add.
Print Assumptions e49m_esum2_linear.
Print Assumptions e49m_esum2_pos2.
Print Assumptions e49m_partition2_pos.
Print Assumptions e49m_real_kl_decomp_full.
Print Assumptions e49m_boltzmann_normalized_bool.
Print Assumptions e49m_real_kl_decomp_full_bool.
Print Assumptions ydle_dist_log_eq_linear_short.
Print Assumptions ydle_dist_log_eq_linear.
Print Assumptions ydle_dist_log_eq_linear_ex.
Print Assumptions ydle_dist_log_eq_linear_real.
Print Assumptions ydle_dist_log_eq_linear_short_real.
Print Assumptions ydll_le_b_not_gt.
Print Assumptions ydll_log_tangent_not_gt.
Print Assumptions ydll_cond_strict_of_ne_one.
Print Assumptions ydll_lpo_barrier.
