(* ========================================================================== *)
(* Module   : UpAblMetaEngine                                                *)
(* Mission.  Divergence lower bounds and exp power iteration for the         *)
(*            constructive real layer: Z_align slot dissolution, bool        *)
(*            two-point KL decomposition, log-linear closure faces with      *)
(*            the zero-equality decision reduction, bool-group               *)
(*            instantiation worlds, kernel-difference interface lemmas,      *)
(*            entropy split, temperature-window triangle, Q-layer            *)
(*            archimedean witnesses, harmonic completeness, exp              *)
(*            divergence, rate selectors, decision-tree and binary-         *)
(*            search counting infrastructure.                                *)
(* Dependencies. G07_KLWall, KLWallClosed, RateTheoryAblation, S01..S15,     *)
(*            the UpReq*, UpAbl*, UpRealLeB, UpTVDoeblin, UpTempWindow       *)
(*            modules; Stdlib List, QArith, ZArith, Arith, PeanoNat, Bool,   *)
(*            Setoid, Morphisms, Lia, Lqa.                                   *)
(* References. The ConstructiveWorld-Main baseline of the same name; S02     *)
(*            CauchyComplete (cauchy, real_lim, real_lt); S07                *)
(*            RealSetoidExpLog and UpReqMixLogB (order faces; mixb_sel).     *)
(* Constructivity. Statements are Set-carried: order/equality predicates     *)
(*            are the QltT/QeqT-style Set forms, negation/disjunction        *)
(*            the Set-level Not/Or aliases, and sigT witnesses mirror        *)
(*            existing library shapes (the Qlt-in-sigT form of S02           *)
(*            real_lt, declared per the family rule). Proof-internal         *)
(*            derivations are constructive Prop reasoning, erased by         *)
(*            extraction; Qed only on pure Prop proof bridges                *)
(*            (bool-equality, nat-order, Qlt/Qle accounts); informative      *)
(*            faces stay transparent.                                        *)
(* Build. coqc -native-compiler no -q -Q ConstructiveWorld_Live ""           *)
(*            UpAblMetaEngine.v (single shot, cpu_guard wrapped).            *)
(* ========================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import UpReqExpPos.
Require Import UpAblZposReal.
From Stdlib Require Import List.

Import RealInterfaceEnhancedMod.

(* ---- Z_align slot dissolution on the real-layer list sum: verbatim instance body, normalization transport from Id to real_eq, and positivity discharge ---- *)

Definition zpd_slot_Z_align (X : Set) (l : list X)
  (reward : X -> Real) (beta : Real) (beta_pos : lt zero beta)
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
    (forall s : X, lt zero (f s)) ->
    lt zero (real_list_sum X f l).
Proof.
  intros X f l Hnn Hf.
  exact (zabr_sum_over_S_pos X f l Hnn Hf).
Qed.

Theorem zpd_Z_align_pos_slot :
  forall (X : Set) (l : list X) (reward : X -> Real) (beta : Real)
         (beta_pos : lt zero beta) (pi_ref : X -> Real),
    (forall s : X, lt zero (pi_ref s)) ->
    Id (real_list_sum X pi_ref l) one ->
    lt zero (zpd_slot_Z_align X l reward beta beta_pos pi_ref).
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

Print Assumptions zpd_norm_id_to_real_eq.
Print Assumptions zpd_slot_body_conv_zabr.
Print Assumptions zpd_sum_over_S_pos_slot.
Print Assumptions zpd_Z_align_pos_slot.

(* ---- bool two-point state space: the four structural premises (sum ext/add/linear and partition positivity) proved internally, giving the complete instance with only (Hp, Hnormp) ---- *)
From Stdlib Require Import QArith.Qring.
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
Require Import UpAblEps49RKDBase.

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

Print Assumptions e49m_esum2_ext.
Print Assumptions e49m_esum2_add.
Print Assumptions e49m_esum2_linear.
Print Assumptions e49m_partition2_pos.
Print Assumptions e49m_real_kl_decomp_full.
Print Assumptions e49m_boltzmann_normalized_bool.
Print Assumptions e49m_real_kl_decomp_full_bool.

(* ---- eq-side closure faces of the log-equals-linear family: main lemma, short-chain reproof, fully explicit instance forms, concrete-layer twin certificates ---- *)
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
Require Import G07_KLWall.
Require Import UpReqKLSTangent.
Require Import UpReqAlgebra.

Import RealInterfaceEnhancedMod.

Lemma ydle_dist_log_eq_linear_short : forall (x : Real) (Hx : lt zero x),
  req (log x Hx) (req_minus x one) -> req x one.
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

Lemma ydle_dist_log_eq_linear : forall (x : Real) (Hx : lt zero x),
  req (log x Hx) (req_minus x one) -> req x one.
Proof.
  intros x Hx Heqlin.
  exact (t1_log_eq_linear_inject x Hx Heqlin).
Qed.

Lemma ydle_dist_log_eq_linear_ex :
  forall (x : Real)
         (Hx : @lt RealEnhancedReal (@zero RealEnhancedReal) x),
    @req RealEnhancedReal
         (@log RealEnhancedReal x Hx)
         (req_minus x (@one RealEnhancedReal)) ->
    @req RealEnhancedReal x (@one RealEnhancedReal).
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
Require Import G07_KLWall.
Require Import UpReqKLSTangent.
Require Import UpRealLeB.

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

Print Assumptions ydll_le_b_not_gt.
Print Assumptions ydll_log_tangent_not_gt.
Print Assumptions ydll_cond_strict_of_ne_one.
Print Assumptions ydll_lpo_barrier.

(* ---- bool two-element group carrier supplying the abstract premise group item by item, closed into the instantiation theorems on the concrete carrier ---- *)
From Stdlib Require Import List.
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
Import ListNotations.

Section GQCWorld.
Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Definition gqc_Group : Set := bool.
Definition gqc_enum : list gqc_Group := [true; false].

Lemma gqc_cover : forall i : gqc_Group, InT i gqc_enum.
Proof.
  intro i. destruct i.
  - exact (InT_here true (false :: nil)).
  - exact (InT_next false true (false :: nil) (InT_here false (@nil bool))).
Qed.

Lemma gqc_true_neq_false : Not (Id true false).
Proof. intro h. inversion h. Qed.

Lemma gqc_false_neq_true : Not (Id false true).
Proof. intro h. inversion h. Qed.

Definition gqc_grp_eq_dec : forall i j : gqc_Group, Or (Id i j) (Not (Id i j)) :=
  fun i j =>
    match i as a return (Or (Id a j) (Not (Id a j))) with
    | true =>
        match j as b return (Or (Id true b) (Not (Id true b))) with
        | true => @inl _ _ id_refl
        | false => @inr _ _ gqc_true_neq_false
        end
    | false =>
        match j as b return (Or (Id false b) (Not (Id false b))) with
        | true => @inr _ _ gqc_false_neq_true
        | false => @inl _ _ id_refl
        end
    end.

Definition gqc_reward : gqc_Group -> R := fun _ => zero.

Lemma gqc_G_pos : lt zero (UpGRPO219.nat_to_R_g (length gqc_enum)).
Proof.
  exact (UpGRPO219.nat_to_R_g_pos (Datatypes.S O)).
Qed.

Lemma gqc_InT_nil_empty : forall b : gqc_Group, InT b nil -> Empty_set.
Proof. intros b Hin. inversion Hin. Qed.

Lemma gqc_notin_tf : InT true (false :: nil) -> Empty_set.
Proof. intro Hin. now inversion Hin. Qed.

Lemma gqc_notin_ft : InT false (true :: nil) -> Empty_set.
Proof. intro Hin. now inversion Hin. Qed.

Definition gqc_Hnd : UpGRPO219.nodup_g gqc_Group gqc_enum :=
  UpGRPO219.ndg_cons gqc_Group true (false :: nil) gqc_notin_tf
    (UpGRPO219.ndg_cons gqc_Group false nil
       (fun Hin : InT false (@nil gqc_Group) => match Hin with end)
       (UpGRPO219.ndg_nil gqc_Group)).

Inductive gqc_pack : Type :=
| gqc_pack_intro :
    forall (Grp : Set) (grp_enum : list Grp)
           (group_cover : forall i : Grp, InT i grp_enum)
           (grp_eq_dec : forall i j : Grp, Or (Id i j) (Not (Id i j)))
           (reward_group : Grp -> R)
           (G_pos : lt zero (UpGRPO219.nat_to_R_g (length grp_enum)))
           (Hnd_g : UpGRPO219.nodup_g Grp grp_enum),
      gqc_pack.

Theorem gqc_supplied : gqc_pack.
Proof.
  exact (gqc_pack_intro gqc_Group gqc_enum gqc_cover gqc_grp_eq_dec
                        gqc_reward gqc_G_pos gqc_Hnd).
Qed.

Theorem gqc_indicator_sum_one_bool : forall j : gqc_Group,
  InT j gqc_enum ->
  Id (UpGRPO219.list_sum_g gqc_Group (fun i : gqc_Group =>
        match gqc_grp_eq_dec i j with
        | inl _ => one
        | inr _ => zero
        end) gqc_enum) one.
Proof.
  intro j. intro Hin.
  exact (UpGRPO219.grpo_indicator_sum_one gqc_Group gqc_enum gqc_grp_eq_dec
                                          gqc_Hnd j Hin).
Qed.

Theorem gqc_uniform_mass_bool : forall j : gqc_Group,
  InT j gqc_enum ->
  Id (UpGRPO219.list_sum_g gqc_Group (fun i : gqc_Group =>
        mult (inv_pos (UpGRPO219.nat_to_R_g (length gqc_enum)) gqc_G_pos)
             (match gqc_grp_eq_dec i j with
              | inl _ => one
              | inr _ => zero
              end)) gqc_enum)
     (inv_pos (UpGRPO219.nat_to_R_g (length gqc_enum)) gqc_G_pos).
Proof.
  intro j. intro Hin.
  exact (UpGRPO219.grpo_uniform_mass gqc_Group gqc_enum gqc_grp_eq_dec
                                     gqc_G_pos gqc_Hnd j Hin).
Qed.

End GQCWorld.

Print Assumptions gqc_supplied.
Print Assumptions gqc_indicator_sum_one_bool.
Print Assumptions gqc_uniform_mass_bool.

(* ---- minimal Set-layer world with Group := bool and R := nat: positive instantiation construction with self-built decision core, cover, sum and count faces ---- *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

Definition Or (A B : Set) : Set := A + B.
Definition Not (A : Set) : Set := A -> Empty_set.

Definition id_sym {A : Set} {x y : A} (p : Id x y) : Id y x :=
  match p with
  | id_refl => id_refl
  end.

Definition id_trans {A : Set} {x y z : A} (p : Id x y) (q : Id y z) : Id x z :=
  match p, q with
  | id_refl, id_refl => id_refl
  end.

Definition id_cong {A B : Set} (f : A -> B) {x y : A} (p : Id x y) : Id (f x) (f y) :=
  match p with
  | id_refl => id_refl
  end.

Definition id_cong2 {A B C : Set} (f : A -> B -> C) {x x' : A} {y y' : B}
                    (p : Id x x') (q : Id y y') : Id (f x y) (f x' y') :=
  match p, q with
  | id_refl, id_refl => id_refl
  end.

Inductive InT {A : Set} (x : A) : list A -> Set :=
| InT_here : forall l, InT x (x :: l)
| InT_next : forall y l, InT x l -> InT x (y :: l).

Arguments InT_here {A} x l.
Arguments InT_next {A} x y l H.

Definition not_InT {A : Set} (x : A) (l : list A) : Set :=
  InT x l -> Empty_set.

Lemma InT_cons_cases : forall (A : Set) (j a : A) (rest : list A),
  InT j (a :: rest) -> Or (Id j a) (InT j rest).
Proof.
  intros A j a rest Hin.
  refine
    (match Hin as Hin0 in (InT _ l0)
           return (match l0 with
                   | nil => unit
                   | cons b rest0 => Or (Id j b) (InT j rest0)
                   end)
     with
     | InT_here _ rest0 => @inl _ _ id_refl
     | InT_next _ b rest0 Hin2 => @inr _ _ Hin2
     end).
Qed.

Definition zero : nat := O.
Definition one : nat := Datatypes.S O.

Fixpoint rplus (a b : nat) : nat :=
  match a with
  | O => b
  | Datatypes.S a' => Datatypes.S (rplus a' b)
  end.

Lemma plus_zero : forall b : nat, Id (rplus b zero) b.
Proof.
  intro b. induction b as [| b IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Qed.

Lemma plus_S_swap : forall a b : nat,
  Id (rplus a (Datatypes.S b)) (Datatypes.S (rplus a b)).
Proof.
  intro a. intro b. induction a as [| a IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Qed.

Lemma plus_comm : forall a b : nat, Id (rplus a b) (rplus b a).
Proof.
  intro a. intro b. induction a as [| a IH].
  - cbn [rplus]. apply (id_sym (plus_zero b)).
  - cbn [rplus]. apply (id_trans (id_cong (fun n : nat => Datatypes.S n) IH)).
    apply (id_sym (plus_S_swap b a)).
Qed.

Lemma plus_assoc : forall a b c : nat,
  Id (rplus a (rplus b c)) (rplus (rplus a b) c).
Proof.
  intros a b c. induction a as [| a IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Qed.

Fixpoint leT (a b : nat) : Set :=
  match a with
  | O => unit
  | Datatypes.S a' =>
      match b with
      | O => Empty_set
      | Datatypes.S b' => leT a' b'
      end
  end.

Definition ltT (a b : nat) : Set := leT (Datatypes.S a) b.

Fixpoint nat_to_R_g (k : nat) : nat :=
  match k with
  | O => zero
  | Datatypes.S m => rplus one (nat_to_R_g m)
  end.

Lemma nat_to_R_g_pos : forall k : nat, ltT zero (nat_to_R_g (Datatypes.S k)).
Proof.
  intro k. exact tt.
Qed.

Lemma btt_ne_bff : Not (Id true false).
Proof.
  intro h. exact (match h with end).
Qed.

Lemma bff_ne_btt : Not (Id false true).
Proof.
  intro h. exact (match h with end).
Qed.

Definition bg_grp_eq_dec : forall i j : bool, Or (Id i j) (Not (Id i j)) :=
  fun i j =>
    match i as x return (forall j0 : bool, Or (Id x j0) (Not (Id x j0))) with
    | true =>
        fun j0 =>
          match j0 as y return (Or (Id true y) (Not (Id true y))) with
          | true => @inl (Id true true) (Not (Id true true)) id_refl
          | false => @inr (Id true false) (Not (Id true false)) btt_ne_bff
          end
    | false =>
        fun j0 =>
          match j0 as y return (Or (Id false y) (Not (Id false y))) with
          | true => @inr (Id false true) (Not (Id false true)) bff_ne_btt
          | false => @inl (Id false false) (Not (Id false false)) id_refl
          end
    end j.

Definition bg_enum : list bool := true :: false :: nil.

Definition bg_cover : forall i : bool, InT i bg_enum :=
  fun i =>
    match i as x return (InT x (true :: false :: nil)) with
    | true => InT_here true (false :: nil)
    | false => InT_next false true (false :: nil) (InT_here false nil)
    end.

Definition bg_reward : bool -> nat := fun _ : bool => zero.

Definition bg_G : nat := nat_to_R_g (length bg_enum).
Definition bg_G_pos : ltT zero bg_G := tt.

Fixpoint nodup_g {A : Set} (l : list A) : Set :=
  match l with
  | nil => unit
  | cons x t => prod (not_InT x t) (nodup_g t)
  end.

Definition bg_nodup_enum : nodup_g bg_enum :=
  @pair (not_InT true (false :: nil)) (nodup_g (false :: nil))
    (fun Hin : InT true (false :: nil) =>
       match Hin with
       | InT_next _ false nil Hin2 => match Hin2 with end
       end)
    (@pair (not_InT false nil) unit
       (fun Hin : InT false nil => match Hin with end) tt).

Fixpoint list_sum_g {A : Set} (f : A -> nat) (l : list A) : nat :=
  match l with
  | nil => zero
  | cons i rest => rplus (f i) (list_sum_g f rest)
  end.

Lemma list_sum_g_zero_fn : forall (A : Set) (f : A -> nat) (l : list A),
  (forall i : A, InT i l -> Id (f i) zero) ->
  Id (list_sum_g f l) zero.
Proof.
  intros A f l H. induction l as [| x rest IH].
  - apply id_refl.
  - apply (id_trans (id_cong2 rplus (H x (InT_here x rest))
                                (id_refl : Id (list_sum_g f rest) (list_sum_g f rest)))).
    apply (id_trans (plus_comm zero (list_sum_g f rest))).
    apply (id_trans (plus_zero (list_sum_g f rest))).
    exact (IH (fun i : A => fun Hin : InT i rest => H i (InT_next i x rest Hin))).
Qed.

Fixpoint count_g (j : bool) (l : list bool) : nat :=
  match l with
  | nil => O
  | cons x rest =>
      match bg_grp_eq_dec x j with
      | inl _ => Datatypes.S (count_g j rest)
      | inr _ => count_g j rest
      end
  end.

Fixpoint removeT_g (j : bool) (l : list bool) : list bool :=
  match l with
  | nil => nil
  | cons x rest =>
      match bg_grp_eq_dec x j with
      | inl _ => removeT_g j rest
      | inr _ => x :: removeT_g j rest
      end
  end.

Lemma InT_transport : forall (x y : bool) (l : list bool),
  Id x y -> InT x l -> InT y l.
Proof.
  intros x y l H Hin. destruct H. exact Hin.
Qed.

Lemma not_InT_count_zero : forall (j : bool) (l : list bool),
  not_InT j l -> @Id nat (count_g j l) O.
Proof.
  intros j l. induction l as [| x rest IH]; intro Hn.
  - apply id_refl.
  - cbn [count_g]. destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + exact (match Hn (InT_transport x j (x :: rest) Hxj (InT_here x rest)) with end).
    + exact (IH (fun Hin : InT j rest => Hn (InT_next j x rest Hin))).
Qed.

Lemma InT_tail_of_neq : forall (j a : bool) (rest : list bool),
  Not (Id a j) -> InT j (a :: rest) -> InT j rest.
Proof.
  intros j a rest Hne Hin.
  destruct (InT_cons_cases bool j a rest Hin) as [Hja | Hrest].
  - exact (match Hne (id_sym Hja) with end).
  - exact Hrest.
Qed.

Lemma count_zero_remove_id : forall (j : bool) (l : list bool),
  @Id nat (count_g j l) O -> @Id (list bool) (removeT_g j l) l.
Proof.
  intros j l. induction l as [| x rest IH]; intro Hc.
  - apply id_refl.
  - cbn [count_g] in Hc. cbn [removeT_g].
    destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + inversion Hc.
    + apply (id_cong (fun l0 : list bool => cons x l0)). exact (IH Hc).
Qed.

Lemma remove_notin_aux : forall (j x : bool) (l : list bool),
  InT x (removeT_g j l) -> Not (Id x j).
Proof.
  intros j x l. induction l as [| y rest IH]; intro Hin.
  - exact (match Hin with end).
  - cbn [removeT_g] in Hin.
    destruct (bg_grp_eq_dec y j) as [Hyj | Hnyj].
    + exact (IH Hin).
    + destruct (InT_cons_cases bool x y (removeT_g j rest) Hin) as [Hxy | Hrest].
      * exact (fun hxj : Id x j => Hnyj (id_trans (id_sym Hxy) hxj)).
      * exact (IH Hrest).
Qed.

Lemma split_count_one_id : forall (f : bool -> nat) (j : bool) (l : list bool),
  @Id nat (count_g j l) (Datatypes.S O) ->
  Id (list_sum_g f l) (rplus (f j) (list_sum_g f (removeT_g j l))).
Proof.
  intros f j l. induction l as [| x rest IH]; intro Hc.
  - inversion Hc.
  - cbn [count_g] in Hc. cbn [removeT_g].
    destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + assert (Hc0 : @Id nat (count_g j rest) O).
      { exact (id_cong Nat.pred Hc). }
      assert (Hrid : @Id (list bool) (removeT_g j rest) rest)
        by exact (count_zero_remove_id j rest Hc0).
      apply (id_trans (id_cong2 rplus (id_cong f Hxj)
                                     (id_refl : Id (list_sum_g f rest)
                                                   (list_sum_g f rest)))).
      apply (id_cong2 rplus (id_refl : Id (f j) (f j))
                           (id_cong (fun l0 : list bool => list_sum_g f l0)
                                    (id_sym Hrid))).
    + apply (id_trans (id_cong2 rplus (id_refl : Id (f x) (f x)) (IH Hc))).
      apply (id_trans (plus_assoc (f x) (f j) (list_sum_g f (removeT_g j rest)))).
      apply (id_trans (id_cong2 rplus (plus_comm (f x) (f j))
                                     (id_refl : Id (list_sum_g f (removeT_g j rest))
                                                   (list_sum_g f (removeT_g j rest))))).
      apply (id_sym (plus_assoc (f j) (f x) (list_sum_g f (removeT_g j rest)))).
Qed.

Theorem grpo_count_one : forall (l : list bool) (Hnd : nodup_g l)
    (j : bool), InT j l -> @Id nat (count_g j l) (Datatypes.S O).
Proof.
  intros l Hnd. induction l as [| a rest IH]; intros j Hin.
  - exact (match Hin with end).
  - destruct Hnd as [Hnhead Hndrest].
    cbn [count_g]. destruct (bg_grp_eq_dec a j) as [Haj | Hanj].
    + apply (id_cong (fun n : nat => Datatypes.S n)).
      apply (not_InT_count_zero j rest
               (fun Hin : InT j rest =>
                  Hnhead (InT_transport j a rest (id_sym Haj) Hin))).
    + exact (IH Hndrest j (InT_tail_of_neq j a rest Hanj Hin)).
Qed.

Definition gqd_slot_statement : Set :=
  forall i j : bool, Or (Id i j) (Not (Id i j)).

Theorem gqd_discharge_certificate :
  forall (j : bool), InT j bg_enum ->
    @Id nat (count_g j bg_enum) (Datatypes.S O).
Proof.
  exact (fun j Hin => grpo_count_one bg_enum bg_nodup_enum j Hin).
Qed.

Theorem gqd_grpo_indicator_sum_one : forall (j : bool),
  InT j bg_enum ->
  Id (list_sum_g (fun i : bool => match bg_grp_eq_dec i j with
                                  | inl _ => one
                                  | inr _ => zero
                                  end) bg_enum) one.
Proof.
  intros j Hin.
  assert (Hc1 : @Id nat (count_g j bg_enum) (Datatypes.S O))
    by exact (grpo_count_one bg_enum bg_nodup_enum j Hin).
  assert (Hsplit := split_count_one_id
                      (fun i : bool => match bg_grp_eq_dec i j with
                                       | inl _ => one
                                       | inr _ => zero
                                       end) j bg_enum Hc1).
  assert (Hfj : Id (match bg_grp_eq_dec j j with
                    | inl _ => one
                    | inr _ => zero
                    end) one).
  { destruct (bg_grp_eq_dec j j) as [Hjj | Hjj].
    - apply id_refl.
    - exact (match Hjj (id_refl : Id j j) with end). }
  assert (Hrest : Id (list_sum_g (fun i : bool => match bg_grp_eq_dec i j with
                                                  | inl _ => one
                                                  | inr _ => zero
                                                  end)
                             (removeT_g j bg_enum)) zero).
  { apply list_sum_g_zero_fn.
    intro i. intro HinR.
    assert (Hne : Not (Id i j)) by exact (remove_notin_aux j i bg_enum HinR).
    destruct (bg_grp_eq_dec i j) as [Hxj | Hnxj].
    - exact (match Hne Hxj with end).
    - apply id_refl. }
  apply (id_trans Hsplit).
  apply (id_trans (id_cong2 rplus Hfj Hrest)).
  apply (plus_zero one).
Qed.

Definition bg_dec_core (i j : bool) : bool :=
  match i with
  | true =>
      match j with
      | true => true
      | false => false
      end
  | false =>
      match j with
      | true => false
      | false => true
      end
  end.

Lemma bg_grp_eq_dec_core_correct : forall i j : bool,
  match bg_grp_eq_dec i j with
  | inl _ => Id (bg_dec_core i j) true
  | inr _ => Id (bg_dec_core i j) false
  end.
Proof.
  intros i j.
  
  destruct i; destruct j; cbn [bg_grp_eq_dec bg_dec_core].
  - exact (@id_refl _ true).
  - exact (@id_refl _ false).
  - exact (@id_refl _ false).
  - exact (@id_refl _ true).
Qed.

Print Assumptions bg_grp_eq_dec.
Print Assumptions grpo_count_one.
Print Assumptions gqd_discharge_certificate.
Print Assumptions gqd_grpo_indicator_sum_one.
Print Assumptions bg_grp_eq_dec_core_correct.

(* ---- interface-level abstract preliminaries for the two-point kernel difference form ---- *)
From Stdlib Require Import QArith.Qring.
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

Section TwoPtAbsInterface.

Context {RI : RealInterfaceEnhanced}.

Local Existing Instance RI_base.

Let zero := @zero RI.
Let one := @one RI.
Let plus := @plus RI.
Let opp := @opp RI.
Let abs := @abs RI.
Let lt := @lt RI.
Let le := @le RI.

Lemma uap_le_add_r : forall a b c : R,
  le a b -> lt zero c -> le a (plus b c).
Proof.
  intros a b c Hab Hc.
  apply (le_trans a (plus a c) (plus b c)).
  - apply (le_id_l a (plus a zero) (plus a c)).
    + exact (id_sym (plus_zero a)).
    + apply (le_plus_compat a a zero c).
      * apply le_refl.
      * apply (lt_le_iff zero c). apply inl. exact Hc.
  - apply (le_plus_compat a b c c).
    + exact Hab.
    + apply le_refl.
Qed.

Lemma uap_diff_stitch : forall a b c : R,
  Id (plus (plus a (opp b)) (plus b (opp c))) (plus a (opp c)).
Proof.
  intros a b c.
  apply (id_trans (id_sym (plus_assoc a (opp b) (plus b (opp c))))).
  apply (id_cong (fun t : R => plus a t)).
  apply (id_trans (plus_assoc (opp b) b (opp c))).
  apply (id_trans (id_cong2 plus
           (id_trans (plus_comm (opp b) b) (plus_opp b)) (id_refl))).
  apply (id_trans (plus_comm zero (opp c))).
  apply (plus_zero (opp c)).
Qed.

Theorem uap_abs_diff_triangle_le_eps :
  forall a b c eps : R,
    lt zero eps ->
    le (abs (plus a (opp c)))
       (plus (plus (abs (plus a (opp b))) (abs (plus b (opp c)))) eps).
Proof.
  intros a b c eps Heps.
  apply (le_id_l (abs (plus a (opp c)))
                 (abs (plus (plus a (opp b)) (plus b (opp c))))).
  - exact (id_sym (id_cong abs (uap_diff_stitch a b c))).
  - apply (uap_le_add_r
             (abs (plus (plus a (opp b)) (plus b (opp c))))
             (plus (abs (plus a (opp b))) (abs (plus b (opp c)))) eps).
    + exact (abs_triangle (plus a (opp b)) (plus b (opp c))).
    + exact Heps.
Qed.

Definition uap_le_b (x y : R) : Set :=
  forall eps : R, lt zero eps -> le x (plus y eps).

Theorem uap_abs_diff_triangle_le_B :
  forall a b c : R,
    uap_le_b (abs (plus a (opp c)))
             (plus (abs (plus a (opp b))) (abs (plus b (opp c)))).
Proof.
  intros a b c eps Heps.
  exact (uap_abs_diff_triangle_le_eps a b c eps Heps).
Qed.

End TwoPtAbsInterface.

Print Assumptions uap_le_add_r.
Print Assumptions uap_diff_stitch.
Print Assumptions uap_abs_diff_triangle_le_eps.
Print Assumptions uap_abs_diff_triangle_le_B.

(* ---- single-point concrete instance: nine interface arguments pinned, three section premises computed; the five entropy-split theorems fully applied ---- *)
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
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqEntropyMonoSplit.

Definition uab1_sum : (unit -> Real) -> Real :=
  fun f : unit -> Real => f tt.

Definition uab1_sumpos
  : forall f : unit -> Real,
      (forall s : unit, real_lt real_zero (f s)) ->
      real_lt real_zero (uab1_sum f) :=
  fun (f : unit -> Real)
      (Hf : forall s : unit, real_lt real_zero (f s)) => Hf tt.

Definition uab1_ext : forall f g : unit -> Real,
    (forall s : unit, real_eq (f s) (g s)) ->
    real_eq (uab1_sum f) (uab1_sum g) :=
  fun (f g : unit -> Real)
      (H : forall s : unit, real_eq (f s) (g s)) => H tt.

Definition uab1_le : forall f g : unit -> Real,
    (forall s : unit, real_le (f s) (g s)) ->
    real_le (uab1_sum f) (uab1_sum g) :=
  fun (f g : unit -> Real)
      (H : forall s : unit, real_le (f s) (g s)) => H tt.

Definition uab1_linear : forall (a : Real) (f : unit -> Real),
    real_eq (uab1_sum (fun s : unit => real_mult a (f s)))
            (real_mult a (uab1_sum f)) :=
  fun (a : Real) (f : unit -> Real) => real_eq_refl (real_mult a (f tt)).

Definition uab1_add : forall f g : unit -> Real,
    real_eq (uab1_sum (fun s : unit => real_plus (f s) (g s)))
            (real_plus (uab1_sum f) (uab1_sum g)) :=
  fun (f g : unit -> Real) => real_eq_refl (real_plus (f tt) (g tt)).

Definition uab1_T_star : Real := real_one.
Definition uab1_T_star_pos : real_lt real_zero uab1_T_star := real_lt_zero_one.
Definition uab1_energy : unit -> Real := fun _ : unit => real_one.

Definition uab1_bd (u : Real) (Hu : real_lt real_zero u) : unit -> Real :=
  real_boltzmann_dist_temp unit uab1_sum uab1_sumpos u Hu uab1_energy.

Definition uab1_bd_pos (u : Real) (Hu : real_lt real_zero u)
  : forall s : unit, real_lt real_zero (uab1_bd u Hu s) :=
  real_boltzmann_dist_temp_pos unit uab1_sum uab1_sumpos u Hu uab1_energy.

Definition uab1_ent (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_entropy_dist unit uab1_sum (uab1_bd u Hu) (uab1_bd_pos u Hu).

Definition uab1_kl (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_KL_temp unit uab1_sum uab1_sumpos uab1_T_star uab1_T_star_pos uab1_energy
               (uab1_bd u Hu) (uab1_bd_pos u Hu).

Lemma uab1_mult_one_l : forall x : Real,
  real_eq (real_mult real_one x) x.
Proof.
  intro x. exact (real_eq_trans _ _ _ (real_mult_comm real_one x) (real_mult_one x)).
Qed.

Lemma uab1_plus_zero_l : forall x : Real,
  real_eq (real_plus real_zero x) x.
Proof.
  intro x. exact (real_eq_trans _ _ _ (real_plus_comm real_zero x) (real_plus_zero x)).
Qed.

Lemma uab1_bt_pt_one : forall (t : Real) (Ht : real_lt real_zero t),
  real_eq (uab1_bd t Ht tt) real_one.
Proof.
  intros t Ht.
  pose proof
    (real_inv_pos_correct
       (real_Z_temp unit uab1_sum t Ht uab1_energy)
       (real_Z_temp_pos unit uab1_sum uab1_sumpos
          t Ht uab1_energy)) as Hinv.
  assert (Hswap : real_eq (uab1_bd t Ht tt)
                    (real_mult
                       (real_boltzmann_factor_temp unit t Ht uab1_energy tt)
                       (real_inv_pos
                          (real_Z_temp unit uab1_sum t Ht uab1_energy)
                          (real_Z_temp_pos unit uab1_sum uab1_sumpos
                             t Ht uab1_energy)))).
  { exact (real_mult_comm
             (real_inv_pos
                (real_Z_temp unit uab1_sum t Ht uab1_energy)
                (real_Z_temp_pos unit uab1_sum uab1_sumpos
                   t Ht uab1_energy))
             (real_boltzmann_factor_temp unit t Ht uab1_energy tt)). }
  exact (real_eq_trans (uab1_bd t Ht tt)
           (real_mult
              (real_boltzmann_factor_temp unit t Ht uab1_energy tt)
              (real_inv_pos
                 (real_Z_temp unit uab1_sum t Ht uab1_energy)
                 (real_Z_temp_pos unit uab1_sum uab1_sumpos
                    t Ht uab1_energy)))
           real_one Hswap Hinv).
Qed.

Lemma uab1_Hpinned :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (uab1_sum
         (fun s : unit =>
            real_mult (uab1_bd u Hu s) (uab1_energy s)))
      (real_energy_exp_temp unit uab1_sum uab1_sumpos
         uab1_T_star uab1_T_star_pos uab1_energy).
Proof.
  intros u Hu.
  apply (real_eq_trans
           (uab1_sum
              (fun s : unit =>
                 real_mult (uab1_bd u Hu s) (uab1_energy s)))
           (uab1_bd u Hu tt)
           (real_energy_exp_temp unit uab1_sum uab1_sumpos
              uab1_T_star uab1_T_star_pos uab1_energy)).
  - exact (real_mult_one (uab1_bd u Hu tt)).
  - exact (real_eq_trans
             (uab1_bd u Hu tt)
             real_one
             (real_energy_exp_temp unit uab1_sum uab1_sumpos
                uab1_T_star uab1_T_star_pos uab1_energy)
             (uab1_bt_pt_one u Hu)
             (real_eq_sym
                (real_energy_exp_temp unit uab1_sum uab1_sumpos
                   uab1_T_star uab1_T_star_pos uab1_energy)
                real_one
                (real_eq_trans
                   (real_energy_exp_temp unit uab1_sum uab1_sumpos
                      uab1_T_star uab1_T_star_pos uab1_energy)
                   (uab1_bd uab1_T_star uab1_T_star_pos tt)
                   real_one
                   (real_mult_one (uab1_bd uab1_T_star uab1_T_star_pos tt))
                   (uab1_bt_pt_one uab1_T_star uab1_T_star_pos)))).
Qed.

Lemma uab1_kl_zero : forall (u : Real) (Hu : real_lt real_zero u),
  real_eq (uab1_kl u Hu) real_zero.
Proof.
  intros u Hu.
  assert (Hlu : real_eq
             (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
             real_zero).
  { exact (real_eq_trans
             (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
             (real_log real_one real_lt_zero_one)
             real_zero
             (real_log_wd
                (uab1_bd u Hu tt) real_one
                (uab1_bd_pos u Hu tt) real_lt_zero_one
                (uab1_bt_pt_one u Hu))
             (real_log_one real_lt_zero_one)). }
  assert (Hl1 : real_eq
             (real_log (uab1_bd uab1_T_star uab1_T_star_pos tt)
                       (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))
             real_zero).
  { exact (real_eq_trans
             (real_log (uab1_bd uab1_T_star uab1_T_star_pos tt)
                       (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))
             (real_log real_one real_lt_zero_one)
             real_zero
             (real_log_wd
                (uab1_bd uab1_T_star uab1_T_star_pos tt) real_one
                (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)
                real_lt_zero_one
                (uab1_bt_pt_one uab1_T_star uab1_T_star_pos))
             (real_log_one real_lt_zero_one)). }
  apply (real_eq_trans
           (uab1_kl u Hu)
           (real_mult
              (uab1_bd u Hu tt)
              (real_plus
                 (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                 (real_opp
                    (real_log
                       (uab1_bd uab1_T_star uab1_T_star_pos tt)
                       (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))))
           real_zero).
  - exact (real_eq_refl
             (real_mult
                (uab1_bd u Hu tt)
                (real_plus
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))))).
  - exact (real_eq_trans
             (real_mult
                (uab1_bd u Hu tt)
                (real_plus
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))))
             (real_mult real_one (real_plus real_zero (real_opp real_zero)))
             real_zero
             (RealSetoid.real_eq_mult_compat_adapt
                (uab1_bd u Hu tt) real_one
                (real_plus
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))))
                (real_plus real_zero (real_opp real_zero))
                (uab1_bt_pt_one u Hu)
                (RealSetoid.real_eq_plus_compat_adapt
                   (real_log (uab1_bd u Hu tt) (uab1_bd_pos u Hu tt))
                   real_zero
                   (real_opp
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt)))
                   (real_opp real_zero)
                   Hlu
                   (RealSetoid.real_eq_opp_compat
                      (real_log
                         (uab1_bd uab1_T_star uab1_T_star_pos tt)
                         (uab1_bd_pos uab1_T_star uab1_T_star_pos tt))
                      real_zero
                      Hl1)))
             (real_eq_trans
                (real_mult real_one (real_plus real_zero (real_opp real_zero)))
                (real_mult real_one real_zero)
                real_zero
                (RealSetoid.real_eq_mult_compat_adapt
                   real_one real_one
                   (real_plus real_zero (real_opp real_zero))
                   real_zero
                   (real_eq_refl real_one)
                   (real_plus_opp real_zero))
                (uab1_mult_one_l real_zero))).
Qed.

Lemma uab1_Hkl_right :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le uab1_T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus
           (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
           eps).
Proof.
  intros u v Hu Hv _ _ eps Heps.
  pose proof (uab1_kl_zero v Hv) as Hv0.
  pose proof (uab1_kl_zero u Hu) as Hu0.
  assert (Hdiff : real_eq
                    (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                    real_zero).
  { exact (RealSetoid.real_eq_plus_compat_adapt
             (uab1_kl v Hv) real_zero
             (real_opp (uab1_kl u Hu)) (real_opp real_zero)
             Hv0
             (RealSetoid.real_eq_opp_compat (uab1_kl u Hu) real_zero Hu0)). }
  assert (Hsum : real_eq
                   (real_plus
                      (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                      eps)
                   eps).
  { exact (real_eq_trans
             (real_plus
                (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                eps)
             (real_plus real_zero eps)
             eps
             (RealSetoid.real_eq_plus_compat_adapt
                (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                real_zero
                eps eps
                Hdiff
                (real_eq_refl eps))
             (uab1_plus_zero_l eps)). }
  exact (inl
           (RealSetoid.real_lt_compat
              real_zero real_zero
              eps
              (real_plus
                 (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                 eps)
              (real_eq_refl real_zero)
              (real_eq_sym
                 (real_plus
                    (real_plus (uab1_kl v Hv) (real_opp (uab1_kl u Hu)))
                    eps)
                 eps
                 Hsum)
              Heps)).
Qed.

Lemma uab1_Hkl_left :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v uab1_T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus
           (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
           eps).
Proof.
  intros u v Hu Hv _ _ eps Heps.
  pose proof (uab1_kl_zero u Hu) as Hu0.
  pose proof (uab1_kl_zero v Hv) as Hv0.
  assert (Hdiff : real_eq
                    (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                    real_zero).
  { exact (RealSetoid.real_eq_plus_compat_adapt
             (uab1_kl u Hu) real_zero
             (real_opp (uab1_kl v Hv)) (real_opp real_zero)
             Hu0
             (RealSetoid.real_eq_opp_compat (uab1_kl v Hv) real_zero Hv0)). }
  assert (Hsum : real_eq
                   (real_plus
                      (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                      eps)
                   eps).
  { exact (real_eq_trans
             (real_plus
                (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                eps)
             (real_plus real_zero eps)
             eps
             (RealSetoid.real_eq_plus_compat_adapt
                (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                real_zero
                eps eps
                Hdiff
                (real_eq_refl eps))
             (uab1_plus_zero_l eps)). }
  exact (inl
           (RealSetoid.real_lt_compat
              real_zero real_zero
              eps
              (real_plus
                 (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                 eps)
              (real_eq_refl real_zero)
              (real_eq_sym
                 (real_plus
                    (real_plus (uab1_kl u Hu) (real_opp (uab1_kl v Hv)))
                    eps)
                 eps
                 Hsum)
              Heps)).
Qed.

Theorem uab1_discharge_pinned_kl_entropy_eq :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq (real_plus (uab1_kl u Hu) (uab1_ent u Hu))
            (uab1_ent uab1_T_star uab1_T_star_pos).
Proof.
  intros u Hu.
  exact (ems_pinned_kl_entropy_eq
           unit uab1_sum uab1_sumpos
           uab1_ext uab1_linear uab1_add
           uab1_T_star uab1_T_star_pos uab1_energy
           uab1_Hpinned u Hu).
Qed.

Theorem uab1_discharge_antitone_above :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le uab1_T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (uab1_ent v Hv) (real_plus (uab1_ent u Hu) eps).
Proof.
  intros u v Hu Hv Htu Huv eps Heps.
  exact (snd
           (ems_entropy_split_at_peak
              unit uab1_sum uab1_sumpos
              uab1_ext uab1_linear uab1_add
              uab1_T_star uab1_T_star_pos uab1_energy
              uab1_Hpinned uab1_Hkl_right uab1_Hkl_left)
           u v Hu Hv Htu Huv eps Heps).
Qed.

Theorem uab1_discharge_mono_below :
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v uab1_T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (uab1_ent u Hu) (real_plus (uab1_ent v Hv) eps).
Proof.
  intros u v Hu Hv Huv Hvt eps Heps.
  exact (fst
           (ems_entropy_split_at_peak
              unit uab1_sum uab1_sumpos
              uab1_ext uab1_linear uab1_add
              uab1_T_star uab1_T_star_pos uab1_energy
              uab1_Hpinned uab1_Hkl_right uab1_Hkl_left)
           u v Hu Hv Huv Hvt eps Heps).
Qed.

Theorem uab1_discharge_peak_bound :
  forall (u : Real) (Hu : real_lt real_zero u),
    forall eps : Real,
      real_lt real_zero eps ->
      real_le (uab1_ent u Hu)
              (real_plus (uab1_ent uab1_T_star uab1_T_star_pos) eps).
Proof.
  intros u Hu eps Heps.
  exact (ems_entropy_peak_bound_above
           unit uab1_sum uab1_sumpos
           uab1_ext uab1_le uab1_linear uab1_add
           uab1_T_star uab1_T_star_pos uab1_energy
           uab1_Hpinned
           u Hu eps Heps).
Qed.

Theorem uab1_discharge_split :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le u v -> real_le v uab1_T_star ->
     forall eps : Real,
       real_lt real_zero eps ->
       real_le (uab1_ent u Hu) (real_plus (uab1_ent v Hv) eps)) *
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le uab1_T_star u -> real_le u v ->
     forall eps : Real,
       real_lt real_zero eps ->
       real_le (uab1_ent v Hv) (real_plus (uab1_ent u Hu) eps)).
Proof.
  split.
  - exact uab1_discharge_mono_below.
  - exact uab1_discharge_antitone_above.
Qed.

Print Assumptions uab1_bt_pt_one.
Print Assumptions uab1_Hpinned.
Print Assumptions uab1_kl_zero.
Print Assumptions uab1_Hkl_right.
Print Assumptions uab1_Hkl_left.
Print Assumptions uab1_discharge_pinned_kl_entropy_eq.
Print Assumptions uab1_discharge_antitone_above.
Print Assumptions uab1_discharge_mono_below.
Print Assumptions uab1_discharge_peak_bound.
Print Assumptions uab1_discharge_split.

(* ---- temperature-window difference triangle in B-form and eps-form, with the two window arms ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.Qring.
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
Require Import UpRealLeB.
Require Import UpTempWindow.
Require Import UpAblAbsSumLeB.

Check tw_h_le.                   
Check tw_unif_dist.              
Check tw_wT.                     
Check tw_E2.                     
Check tw_E2L.                    
Check uabS4_le_add_r.            
Check uabS4_abs_diff_triangle_le_eps. 
Check uabS4_abs_diff_triangle_le_B.   
Check real_le_closure_b_one.     
Check real_le_to_le_b.           
Check tw_abs_le.                 
Check tw_ring_sub_mult.          
Check tw_ring_sub_mult_l.        
Check tw_wT_le_E2invN.           
Check tw_E2LinvN_le_wT.          
Check tw_one_minus_exp_le.       
Check real_le_plus_compat.       
Check real_le_mult_compat.       
Check real_le_trans.             
Check real_opp_plus.             
Check real_opp_opp.              
Check real_plus_comm.            
Check real_inv_pos_pos.          
Check real_minus_r.              

Corollary ntl_tw_diff_tri_B : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le_b
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_plus
       (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                  (real_mult (tw_E2L Delta T Ht)
                             (tw_unif_dist Tok states states_nonempty))))
       (real_abs (real_minus_r
                    (real_mult (tw_E2L Delta T Ht)
                               (tw_unif_dist Tok states states_nonempty))
                    (tw_unif_dist Tok states states_nonempty)))).
Proof.
  intros Tok states states_nonempty zz Delta T Ht x.
  exact (uabS4_abs_diff_triangle_le_B
           (tw_wT Tok states states_nonempty zz T Ht x)
           (real_mult (tw_E2L Delta T Ht)
                      (tw_unif_dist Tok states states_nonempty))
           (tw_unif_dist Tok states states_nonempty)).
Qed.

Corollary ntl_tw_diff_tri_eps : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok) (e : Real),
  real_lt real_zero e ->
  real_le
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_plus
       (real_plus
          (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                     (real_mult (tw_E2L Delta T Ht)
                                (tw_unif_dist Tok states states_nonempty))))
          (real_abs (real_minus_r
                       (real_mult (tw_E2L Delta T Ht)
                                  (tw_unif_dist Tok states states_nonempty))
                       (tw_unif_dist Tok states states_nonempty))))
       e).
Proof.
  intros Tok states states_nonempty zz Delta T Ht x e He.
  exact (uabS4_abs_diff_triangle_le_eps
           (tw_wT Tok states states_nonempty zz T Ht x)
           (real_mult (tw_E2L Delta T Ht)
                      (tw_unif_dist Tok states states_nonempty))
           (tw_unif_dist Tok states states_nonempty) e He).
Qed.

Lemma ntl_tw_arm_upper : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le
    (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                  (tw_unif_dist Tok states states_nonempty))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta Hlo Hhi T Ht x.
  apply (tw_le_eq_r
           (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                         (tw_unif_dist Tok states states_nonempty))
           (real_minus_r (real_mult (tw_E2 Delta T Ht)
                                    (tw_unif_dist Tok states states_nonempty))
                         (tw_unif_dist Tok states states_nonempty))
           (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                      (tw_unif_dist Tok states states_nonempty))).
  - apply (real_le_plus_compat
             (tw_wT Tok states states_nonempty zz T Ht x)
             (real_mult (tw_E2 Delta T Ht)
                        (tw_unif_dist Tok states states_nonempty))
             (real_opp (tw_unif_dist Tok states states_nonempty))
             (real_opp (tw_unif_dist Tok states states_nonempty))).
    + exact (tw_wT_le_E2invN Tok states states_nonempty zz Delta Hlo Hhi T Ht x).
    + apply real_le_refl.
  - exact (tw_ring_sub_mult (tw_E2 Delta T Ht)
                            (tw_unif_dist Tok states states_nonempty)).
Qed.

Lemma ntl_tw_arm_lower : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le
    (real_opp (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  assert (HinvN : real_lt real_zero (tw_unif_dist Tok states states_nonempty))
    by (unfold tw_unif_dist; apply real_inv_pos_pos).
  
  assert (Hstep1 : real_le
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
                          (tw_wT Tok states states_nonempty zz T Ht x))
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
               (real_mult (tw_E2L Delta T Ht)
                          (tw_unif_dist Tok states states_nonempty)))).
  { apply (real_le_plus_compat
             (tw_unif_dist Tok states states_nonempty)
             (tw_unif_dist Tok states states_nonempty)
             (real_opp (tw_wT Tok states states_nonempty zz T Ht x))
             (real_opp (real_mult (tw_E2L Delta T Ht)
                                  (tw_unif_dist Tok states states_nonempty)))).
    - apply real_le_refl.
    - apply (tw_le_opp_compat
               (real_mult (tw_E2L Delta T Ht)
                          (tw_unif_dist Tok states states_nonempty))
               (tw_wT Tok states states_nonempty zz T Ht x)).
      exact (tw_E2LinvN_le_wT Tok states states_nonempty zz Delta Hlo Hhi T Ht x). }
  
  assert (Hreshape : real_eq
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
               (real_mult (tw_E2L Delta T Ht)
                          (tw_unif_dist Tok states states_nonempty)))
            (real_mult (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                       (tw_unif_dist Tok states states_nonempty)))
    by exact (tw_ring_sub_mult_l (tw_E2L Delta T Ht)
                                 (tw_unif_dist Tok states states_nonempty)).
  
  assert (Hstep2 : real_le
            (real_mult (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                       (tw_unif_dist Tok states states_nonempty))
            (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                       (tw_unif_dist Tok states states_nonempty)))
    by exact (real_le_mult_compat
                (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                (tw_unif_dist Tok states states_nonempty) HinvN
                (tw_one_minus_exp_le (tw_u2 Delta T Ht)
                                     (tw_u2_pos Delta HDelta T Ht))).
  
  assert (Hcore : real_le
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
                          (tw_wT Tok states states_nonempty zz T Ht x))
            (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                       (tw_unif_dist Tok states states_nonempty))).
  { apply (real_le_trans
             (real_minus_r (tw_unif_dist Tok states states_nonempty)
                           (tw_wT Tok states states_nonempty zz T Ht x))
             (real_minus_r (tw_unif_dist Tok states states_nonempty)
                (real_mult (tw_E2L Delta T Ht)
                           (tw_unif_dist Tok states states_nonempty)))
             (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                        (tw_unif_dist Tok states states_nonempty))).
    - exact Hstep1.
    - apply (real_le_trans
               (real_minus_r (tw_unif_dist Tok states states_nonempty)
                  (real_mult (tw_E2L Delta T Ht)
                             (tw_unif_dist Tok states states_nonempty)))
               (real_mult (real_plus real_one (real_opp (tw_E2L Delta T Ht)))
                          (tw_unif_dist Tok states states_nonempty))
               (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                          (tw_unif_dist Tok states states_nonempty))).
      + exact (inr Hreshape).
      + exact Hstep2. }
  
  assert (Hsym : real_eq
            (real_minus_r (tw_unif_dist Tok states states_nonempty)
                          (tw_wT Tok states states_nonempty zz T Ht x))
            (real_opp (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                                    (tw_unif_dist Tok states states_nonempty)))).
  { eapply real_eq_trans.
    - apply real_plus_comm.
    - apply real_eq_sym.
      eapply real_eq_trans.
      + apply real_opp_plus.
      + apply (RealSetoid.real_eq_plus_compat
                 (real_opp (tw_wT Tok states states_nonempty zz T Ht x))
                 (real_opp (real_opp (tw_unif_dist Tok states states_nonempty)))
                 (real_opp (tw_wT Tok states states_nonempty zz T Ht x))
                 (tw_unif_dist Tok states states_nonempty)).
        * apply real_eq_refl.
        * apply real_opp_opp. }
  
  exact (tw_le_eq_l
           (real_minus_r (tw_unif_dist Tok states states_nonempty)
                         (tw_wT Tok states states_nonempty zz T Ht x))
           (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
                      (tw_unif_dist Tok states states_nonempty))
           (real_opp (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                                   (tw_unif_dist Tok states states_nonempty)))
           Hcore Hsym).
Qed.

Corollary ntl_tw_h_le_b_feed : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le_b
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  apply real_le_closure_b_one. intros e He.
  apply tw_abs_le.
  - exact (uabS4_le_add_r _ _ _
             (ntl_tw_arm_upper Tok states states_nonempty zz Delta Hlo Hhi T Ht x)
             He).
  - exact (uabS4_le_add_r _ _ _
             (ntl_tw_arm_lower Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x)
             He).
Qed.

Corollary ntl_tw_h_le_feed : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  apply tw_abs_le.
  - exact (ntl_tw_arm_upper Tok states states_nonempty zz Delta Hlo Hhi T Ht x).
  - exact (ntl_tw_arm_lower Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x).
Qed.

Corollary ntl_tw_h_le_feed_to_b : forall (Tok : Set) (states : list Tok)
  (states_nonempty : Not (Id states nil)) (zz : Tok -> Real) (Delta : Real)
  (HDelta : real_lt real_zero Delta)
  (Hlo : forall x : Tok, real_le (real_opp Delta) (zz x))
  (Hhi : forall x : Tok, real_le (zz x) Delta)
  (T : Real) (Ht : real_lt real_zero T) (x : Tok),
  real_le_b
    (real_abs (real_minus_r (tw_wT Tok states states_nonempty zz T Ht x)
                            (tw_unif_dist Tok states states_nonempty)))
    (real_mult (real_plus (tw_E2 Delta T Ht) (real_opp real_one))
               (tw_unif_dist Tok states states_nonempty)).
Proof.
  intros Tok states states_nonempty zz Delta HDelta Hlo Hhi T Ht x.
  exact (real_le_to_le_b _ _
           (ntl_tw_h_le_feed Tok states states_nonempty zz Delta
                             HDelta Hlo Hhi T Ht x)).
Qed.

Print Assumptions ntl_tw_diff_tri_eps.
Print Assumptions ntl_tw_diff_tri_B.
Print Assumptions ntl_tw_arm_upper.
Print Assumptions ntl_tw_arm_lower.
Print Assumptions ntl_tw_h_le_b_feed.
Print Assumptions ntl_tw_h_le_feed.
Print Assumptions ntl_tw_h_le_feed_to_b.

(* ---- degenerate branch for the S10 archimedean call sites: witness N := 0 under the doubled-bound nonpositive assumption ---- *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Lia.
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

Check QleT'. Check QleT'_to_Qle. Check Qle_to_QleT'.
Check NatLe. Check NatLe_drop.
Check Qle_of_nat. Check qeq_le. Check Qle_trans.
Check Qle_antisym. Check Qmult_0_r.
Check q_arch_geom.

Lemma sb0_arch_geom_degen : forall B : Q,
  QleT' (Qmult (1 + 1)%Q B) 0 ->
  sigT (fun N : nat => forall t : nat, NatLe N t ->
    QleT' (Qmult (1 + 1)%Q B) (Z.of_nat (t + 1) # 1)).
Proof.
  intros B HB.
  exists 0%nat.
  intros t Ht.
  apply Qle_to_QleT'.
  apply (Qle_trans _ 0).
  - exact (QleT'_to_Qle _ _ HB).
  - apply QleT'_to_Qle. apply (Qle_of_nat 0 (t + 1)). clear Ht. induction t as [| t IHt]. + apply le_S. apply le_n. + apply le_S. exact IHt.
Qed.

Corollary sb0_arch_geom_zero_merge : forall B : Q,
  QleT' 0 B -> QleT' B 0 ->
  sigT (fun N : nat => forall t : nat, NatLe N t ->
    QleT' (Qmult (1 + 1)%Q B) (Z.of_nat (t + 1) # 1)).
Proof.
  intros B HBpos HBneg.
  apply (sb0_arch_geom_degen B).
  apply qeq_le.
  apply qeq_imp_qeqT.
  assert (HBeq : B == 0).
  { apply Qle_antisym.
    - exact (QleT'_to_Qle _ _ HBneg).
    - exact (QleT'_to_Qle _ _ HBpos). }
  apply (Qeq_trans ((1 + 1) * B)%Q ((1 + 1) * 0)%Q 0%Q).
  - apply Qmult_comp.
    + apply Qeq_refl.
    + exact HBeq.
  - exact (Qmult_0_r (1 + 1)%Q).
Qed.

Print Assumptions sb0_arch_geom_degen.
Print Assumptions sb0_arch_geom_zero_merge.

(* ---- input Cauchy-modulus dependency module for cauchy_real_sin/cos at the zero and constant input faces ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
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

Definition ucm_zero_seq : Qseq := fun _ : nat => 0%Q.

Corollary ucm_input_slot_zero : forall (eps C : Q),
  QltT 0 eps -> QltT 0 C ->
  sigT (fun N1 : nat => forall m n : nat, NatLe N1 m -> NatLe N1 n ->
    QltT (Qabs (ucm_zero_seq m - ucm_zero_seq n)) (eps / (2 * C))).
Proof.
  intros eps C Heps HC.
  exists O.
  intros m n Hm Hn.
  unfold ucm_zero_seq.
  simpl.
  apply (qltT_div_pos eps (2 * C)).
  - exact Heps.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat 2 C).
    + unfold Qlt. simpl. lia.
    + apply QltT_to_Qlt. exact HC.
Qed.

Corollary ucm_input_slot_const : forall (c eps C : Q),
  QltT 0 eps -> QltT 0 C ->
  sigT (fun N1 : nat => forall m n : nat, NatLe N1 m -> NatLe N1 n ->
    QltT (Qabs (c - c)) (eps / (2 * C))).
Proof.
  intros c eps C Heps HC.
  exists O.
  intros m n Hm Hn.
  apply (qltT_eq_compat_l 0 (Qabs (c - c))).
  - exact (qeq_imp_qeqT 0 (Qabs (c - c))
             (Qeq_sym (Qabs (c - c)) 0
                (qeqT_imp_qeq (Qabs (c - c)) 0 (q_abs_self_zero c)))).
  - apply (qltT_div_pos eps (2 * C)).
    + exact Heps.
    + apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat 2 C).
      * unfold Qlt. simpl. lia.
      * apply QltT_to_Qlt. exact HC.
Qed.

Corollary ucm_sin_zero_cauchy :
  cauchy (fun n : nat => sin_partial n (projT1 real_zero n)).
Proof.
  intros eps Heps.
  exists O.
  intros m n Hm Hn.
  change (sin_partial m (projT1 real_zero m)) with (sin_partial m 0).
  change (sin_partial n (projT1 real_zero n)) with (sin_partial n 0).
  assert (Hz1 : sin_partial m 0 == 0).
  { apply qeqT_imp_qeq. apply sc_sin_partial_zero. }
  assert (Hz2 : sin_partial n 0 == 0).
  { apply qeqT_imp_qeq. apply sc_sin_partial_zero. }
  assert (H1 : sin_partial m 0 - sin_partial n 0 == 0).
  { rewrite Hz1. rewrite Hz2. ring. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ 0 _).
  - apply QleT'_to_Qle.
    apply qeq_le.
    apply qeq_imp_qeqT.
    apply (Qabs_wd (sin_partial m 0 - sin_partial n 0) 0).
    exact H1.
  - apply QltT_to_Qlt. exact Heps.
Qed.

Corollary ucm_cos_zero_cauchy :
  cauchy (fun n : nat => cos_partial n (projT1 real_zero n)).
Proof.
  intros eps Heps.
  exists O.
  intros m n Hm Hn.
  change (cos_partial m (projT1 real_zero m)) with (cos_partial m 0).
  change (cos_partial n (projT1 real_zero n)) with (cos_partial n 0).
  assert (Hz1 : cos_partial m 0 == 1).
  { apply qeqT_imp_qeq. apply sc_cos_partial_one. }
  assert (Hz2 : cos_partial n 0 == 1).
  { apply qeqT_imp_qeq. apply sc_cos_partial_one. }
  assert (H1 : cos_partial m 0 - cos_partial n 0 == 0).
  { rewrite Hz1. rewrite Hz2. ring. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ 0 _).
  - apply QleT'_to_Qle.
    apply qeq_le.
    apply qeq_imp_qeqT.
    apply (Qabs_wd (cos_partial m 0 - cos_partial n 0) 0).
    exact H1.
  - apply QltT_to_Qlt. exact Heps.
Qed.

Print Assumptions ucm_input_slot_zero.
Print Assumptions ucm_input_slot_const.
Print Assumptions ucm_sin_zero_cauchy.
Print Assumptions ucm_cos_zero_cauchy.

(* ---- coefficient-parameterized half-quantity reconstruction identity and the eps/2 forward-backward amortization lemma ---- *)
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

Lemma keh_plus_zero_l : forall a : Real, real_eq (real_plus real_zero a) a.
Proof.
  intro a.
  exact (real_eq_trans (real_plus real_zero a) (real_plus a real_zero) a
           (real_plus_comm real_zero a) (real_plus_zero a)).
Qed.

Lemma keh_one_mult_l : forall a : Real, real_eq (real_mult real_one a) a.
Proof.
  intro a.
  exact (real_eq_trans (real_mult real_one a) (real_mult a real_one) a
           (real_mult_comm real_one a) (real_mult_one a)).
Qed.

Lemma keh_distrib_r : forall a b c0 : Real,
  real_eq (real_mult (real_plus a b) c0)
          (real_plus (real_mult a c0) (real_mult b c0)).
Proof.
  intros a b c0.
  apply (real_eq_trans (real_mult (real_plus a b) c0)
                       (real_mult c0 (real_plus a b)) _).
  - apply real_mult_comm.
  - apply (real_eq_trans (real_mult c0 (real_plus a b))
             (real_plus (real_mult c0 a) (real_mult c0 b)) _).
    + exact (real_distrib c0 a b).
    + apply (RealSetoid.real_eq_plus_compat (real_mult c0 a) (real_mult c0 b)
               (real_mult a c0) (real_mult b c0)
               (real_mult_comm c0 a) (real_mult_comm c0 b)).
Qed.

Lemma keh_two_pos : real_lt real_zero (real_plus real_one real_one).
Proof.
  apply (RealSetoid.real_lt_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus real_one real_one)).
  - apply real_eq_sym. apply real_plus_zero.
  - apply real_lt_plus_compat; exact real_lt_zero_one.
Qed.

Lemma keh_self_two : forall t : Real,
  real_eq (real_plus t t) (real_mult (real_plus real_one real_one) t).
Proof.
  intro t.
  apply (real_eq_trans
           (real_plus t t)
           (real_plus (real_mult t real_one) (real_mult t real_one))
           (real_mult (real_plus real_one real_one) t)).
  - apply (RealSetoid.real_eq_plus_compat t t (real_mult t real_one)
             (real_mult t real_one)
             (real_eq_sym (real_mult t real_one) t (real_mult_one t))
             (real_eq_sym (real_mult t real_one) t (real_mult_one t))).
  - apply (real_eq_trans
             (real_plus (real_mult t real_one) (real_mult t real_one))
             (real_plus (real_mult real_one t) (real_mult real_one t))
             (real_mult (real_plus real_one real_one) t)).
    + apply (RealSetoid.real_eq_plus_compat (real_mult t real_one)
               (real_mult t real_one) (real_mult real_one t) (real_mult real_one t)
               (real_mult_comm t real_one) (real_mult_comm t real_one)).
    + exact (real_eq_sym _ _ (keh_distrib_r real_one real_one t)).
Qed.

Lemma keh_split_reconst : forall c eps : Real,
  real_eq (real_plus c c) real_one ->
  real_eq (real_plus (real_mult c eps) (real_mult c eps)) eps.
Proof.
  intros c eps Hcc.
  apply (real_eq_trans
           (real_plus (real_mult c eps) (real_mult c eps))
           (real_mult (real_plus c c) eps)
           eps).
  - apply real_eq_sym. apply keh_distrib_r.
  - apply (real_eq_trans
             (real_mult (real_plus c c) eps)
             (real_mult real_one eps)
             eps).
    + apply (RealSetoid.real_eq_mult_compat
               (real_plus c c) eps real_one eps
               Hcc (real_eq_refl eps)).
    + apply keh_one_mult_l.
Qed.

Lemma keh_split_pos : forall c eps : Real,
  real_lt real_zero c ->
  real_lt real_zero eps ->
  real_lt real_zero (real_mult c eps).
Proof.
  intros c eps Hc Heps. exact (real_mult_pos_compat c eps Hc Heps).
Qed.

Lemma keh_eps_half_amort : forall a b B c eps : Real,
  real_lt real_zero eps ->
  real_eq (real_plus c c) real_one ->
  real_lt real_zero c ->
  real_le (real_abs (real_plus a b))
          (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps)) ->
  real_le (real_abs b) (real_plus B (real_mult c eps)) ->
  real_le (real_abs (real_plus a b))
          (real_plus (real_plus (real_abs a) B) eps).
Proof.
  intros a b B c eps Heps Hcc Hc Htri Hib.
  apply (real_le_trans
           (real_abs (real_plus a b))
           (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps))
           (real_plus (real_plus (real_abs a) B) eps)
           Htri).
  apply (real_le_trans
           (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps))
           (real_plus
              (real_plus (real_abs a) (real_plus B (real_mult c eps)))
              (real_mult c eps))
           (real_plus (real_plus (real_abs a) B) eps)).
  - apply real_le_plus_compat.
    + apply real_le_plus_compat.
      * apply real_le_refl.
      * exact Hib.
    + apply real_le_refl.
  - apply (RealSetoid.real_eq_le _ _
             (real_eq_trans
                (real_plus
                   (real_plus (real_abs a) (real_plus B (real_mult c eps)))
                   (real_mult c eps))
                (real_plus
                   (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                   (real_mult c eps))
                (real_plus (real_plus (real_abs a) B) eps)
                (RealSetoid.real_eq_plus_compat
                   (real_plus (real_abs a) (real_plus B (real_mult c eps)))
                   (real_mult c eps)
                   (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                   (real_mult c eps)
                   (real_plus_assoc (real_abs a) B (real_mult c eps))
                   (real_eq_refl (real_mult c eps)))
                (real_eq_trans
                   (real_plus
                      (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                      (real_mult c eps))
                   (real_plus
                      (real_plus (real_abs a) B)
                      (real_plus (real_mult c eps) (real_mult c eps)))
                   (real_plus (real_plus (real_abs a) B) eps)
                   (real_eq_sym _ _
                      (real_plus_assoc (real_plus (real_abs a) B)
                         (real_mult c eps) (real_mult c eps)))
                   (RealSetoid.real_eq_plus_compat
                      (real_plus (real_abs a) B)
                      (real_plus (real_mult c eps) (real_mult c eps))
                      (real_plus (real_abs a) B) eps
                      (real_eq_refl (real_plus (real_abs a) B))
                      (keh_split_reconst c eps Hcc))))).
Qed.

Definition keh_half : Real :=
  real_inv_pos (real_plus real_one real_one) keh_two_pos.

Lemma keh_half_pos : real_lt real_zero keh_half.
Proof.
  exact (real_inv_pos_pos (real_plus real_one real_one) keh_two_pos).
Qed.

Lemma keh_half_double : real_eq (real_plus keh_half keh_half) real_one.
Proof.
  apply (real_eq_trans
           (real_plus keh_half keh_half)
           (real_mult (real_plus real_one real_one) keh_half)
           real_one).
  - exact (keh_self_two keh_half).
  - exact (real_inv_pos_correct (real_plus real_one real_one) keh_two_pos).
Qed.

Lemma keh_half_share_pos : forall eps : Real,
  real_lt real_zero eps -> real_lt real_zero (real_mult keh_half eps).
Proof.
  intros eps Heps. exact (keh_split_pos keh_half eps keh_half_pos Heps).
Qed.

Lemma keh_half_share_reconst : forall eps : Real,
  real_eq (real_plus (real_mult keh_half eps) (real_mult keh_half eps)) eps.
Proof.
  intros eps. exact (keh_split_reconst keh_half eps keh_half_double).
Qed.

Corollary keh_kv_abs_triangle_list_eps : forall (X : Set) (f : X -> Real)
  (l : list X) (eps : Real),
  real_lt real_zero eps ->
  real_le (real_abs (real_list_sum X f l))
          (real_plus (real_list_sum X (fun x : X => real_abs (f x)) l) eps).
Proof.
  intros X f l. induction l as [| w rest IH]; intros eps Heps.
  - apply (real_le_trans
             (real_abs (real_list_sum X f (@nil X))) real_zero
             (real_plus real_zero eps)).
    + apply RealSetoid.real_eq_le. exact real_abs_zero_req.
    + apply real_le_from_lt_aux.
      apply (RealSetoid.real_lt_id_r real_zero eps (real_plus real_zero eps)
               (real_eq_sym _ _ (keh_plus_zero_l eps)) Heps).
  - cbn [real_list_sum].
    apply (keh_eps_half_amort (f w) (real_list_sum X f rest)
             (real_list_sum X (fun x : X => real_abs (f x)) rest)
             keh_half eps Heps keh_half_double keh_half_pos).
    + exact (real_abs_triangle_le_eps (f w) (real_list_sum X f rest)
               (real_mult keh_half eps) (keh_half_share_pos eps Heps)).
    + exact (IH (real_mult keh_half eps) (keh_half_share_pos eps Heps)).
Qed.

(* ---- second Qabs-family absolute-value triangle dependency module for the fifteen S10 call sites ---- *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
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
Require Import UpAblAbsQFeed.

Check QleT'. Check Qabs. Check Qplus. Check Qminus. Check Qopp.
Check uaq_abs_triangle_plus.

Corollary uaq2_s10_6282_band : forall xs ys : Q,
  QleT' (Qabs (xs + ys)) (Qabs xs + Qabs ys).
Proof.
  intros xs ys.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_7633_mid_err : forall x q : Q,
  QleT' (Qabs ((x - q) + q)) (Qabs (x - q) + Qabs q).
Proof. intros x q. apply uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_8224_inv_pt : forall a b c : Q,
  QleT' (Qabs ((a - c) + (c - b))) (Qabs (a - c) + Qabs (c - b)).
Proof.
  intros a b c.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_8485_root_cauchy : forall p m z : Q,
  QleT' (Qabs ((p - m) + (m - z))) (Qabs (p - m) + Qabs (m - z)).
Proof.
  intros p m z.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_10642_h4 : forall b1 b2 b3 b4 : Q,
  QleT' (Qabs (((b1 + b2) + b3) + b4)) (Qabs ((b1 + b2) + b3) + Qabs b4).
Proof.
  intros b1 b2 b3 b4.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_10643_h3 : forall b1 b2 b3 : Q,
  QleT' (Qabs ((b1 + b2) + b3)) (Qabs (b1 + b2) + Qabs b3).
Proof. intros b1 b2 b3. apply uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_10644_h2 : forall b1 b2 : Q,
  QleT' (Qabs (b1 + b2)) (Qabs b1 + Qabs b2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_10852_bands : forall up r : Q,
  QleT' (Qabs (up + r)) (Qabs up + Qabs r).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11009_d1d2 : forall d1 d2 : Q,
  QleT' (Qabs (d1 + d2)) (Qabs d1 + Qabs d2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11195_seq_plus : forall un vn : Q,
  QleT' (Qabs (un + vn)) (Qabs un + Qabs vn).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11220_split : forall e1 e2 : Q,
  QleT' (Qabs (e1 + e2)) (Qabs e1 + Qabs e2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11938_outer : forall dc ds an : Q,
  QleT' (Qabs ((dc - ds) + an)) (Qabs (dc - ds) + Qabs an).
Proof.
  intros dc ds an.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_11944_inner : forall dc ds : Q,
  QleT' (Qabs (dc + Qopp ds)) (Qabs dc + Qabs (Qopp ds)).
Proof.
  intros dc ds.
  
  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_12138_seq_plus : forall un vn : Q,
  QleT' (Qabs (un + vn)) (Qabs un + Qabs vn).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_12168_split : forall e1 e2 : Q,
  QleT' (Qabs (e1 + e2)) (Qabs e1 + Qabs e2).
Proof. exact uaq_abs_triangle_plus. Qed.

Print Assumptions uaq2_s10_6282_band.
Print Assumptions uaq2_s10_7633_mid_err.
Print Assumptions uaq2_s10_8224_inv_pt.
Print Assumptions uaq2_s10_8485_root_cauchy.
Print Assumptions uaq2_s10_10642_h4.
Print Assumptions uaq2_s10_10643_h3.
Print Assumptions uaq2_s10_10644_h2.
Print Assumptions uaq2_s10_10852_bands.
Print Assumptions uaq2_s10_11009_d1d2.
Print Assumptions uaq2_s10_11195_seq_plus.
Print Assumptions uaq2_s10_11220_split.
Print Assumptions uaq2_s10_11938_outer.
Print Assumptions uaq2_s10_11944_inner.
Print Assumptions uaq2_s10_12138_seq_plus.
Print Assumptions uaq2_s10_12168_split.

(* ---- Q-layer floor-depth archimedean witnesses: unit fractions 1/(N+2)#1 approaching any positive rational ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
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
Require Import UpAblAbsSumLeB2.
Require Import UpAblAbsQFeed.

Check QltT. Check QleT'.
Check QltT_to_Qlt. Check Qlt_to_QltT. Check Qle_to_QleT'.
Check qltT_eq_compat_l. Check qleT'_ltT_ltT. Check qeq_le.
Check Qeq_sym. Check Qeq_trans. Check Qabs_wd. Check Qabs_pos.
Check Qle_trans.
Check uabS4b_arch_N. Check uabS4b_null_lt. Check uabS4b_null_mono.
Check uabS4b_null_nonneg. Check uabS4b_pos_succ_Z.
Check uaq_qfloor_abs_margin.
Check NatLe_drop.
Check Qmult_lt_0_compat. Check Qinv_lt_0_compat.
Check q_arch_inv. Check q_arch_geom. Check arch_decay.
Check lp_four. Check sc_lp_four_pos. Check sc_lp_four_arch_lt.

Lemma qfd_arch_inv_core : forall u : Q, QltT 0 u ->
  QltT (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)) u.
Proof.
  intros u Hu.
  assert (Hzk : Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2)
                = Z.pos (Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))).
  { rewrite uabS4b_pos_succ_Z. lia. }
  assert (Hstep : 1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)
                  == (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))%Q).
  { rewrite Hzk. reflexivity. }
  apply (qltT_eq_compat_l
           (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))
           (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1))
           u
           (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hstep))).
  apply (qleT'_ltT_ltT
           (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))
           (1#(Pos.of_succ_nat (uabS4b_arch_N u)))
           u).
  - apply Qle_to_QleT'. apply uabS4b_null_mono. generalize (uabS4b_arch_N u) as n. intro n. apply le_S. induction n as [| n IHn]. + apply le_S. apply le_n. + apply le_n_S. exact IHn.
  - exact (uabS4b_null_lt u Hu).
Qed.

Corollary qfd_arch_inv_instT : forall u : Q, QltT 0 u ->
  sigT (fun N : nat => QltT (1 / (Z.of_nat (N + 2) # 1)) u).
Proof.
  intros u Hu.
  exists (Datatypes.S (uabS4b_arch_N u)).
  apply qfd_arch_inv_core.
  exact Hu.
Qed.

Corollary qfd_pi_margin_absT : forall u : Q, QltT 0 u ->
  QltT (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1))) u.
Proof.
  intros u Hu.
  assert (Hstep : QleT' (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)))
                        (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))).
    - apply QleT'_to_Qle.
      apply qeq_le.
      apply qeq_imp_qeqT.
      apply (Qeq_trans _ (Qabs (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))))).
      + apply Qabs_wd.
        assert (Hzk1 : 1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)
                       == (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))%Q).
        { assert (Hzk : Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2)
                        = Z.pos (Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))).
          { rewrite uabS4b_pos_succ_Z. lia. }
          rewrite Hzk. reflexivity. }
        exact Hzk1.
      + apply Qabs_pos. apply uabS4b_null_nonneg.
    - apply (Qle_trans _ (1#(Pos.of_succ_nat (uabS4b_arch_N u)))).
      + apply uabS4b_null_mono. generalize (uabS4b_arch_N u) as n. intro n. apply le_S. induction n as [| n IHn]. * apply le_S. apply le_n. * apply le_n_S. exact IHn.
      + apply QleT'_to_Qle.
        apply qeq_le.
        apply qeq_imp_qeqT.
        apply (Qeq_sym (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))
                       (1#(Pos.of_succ_nat (uabS4b_arch_N u)))).
        apply Qabs_pos. apply uabS4b_null_nonneg. }
  apply (qleT'_ltT_ltT
           (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)))
           (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))
           u).
  - exact Hstep.
  - exact (uaq_qfloor_abs_margin u Hu).
Qed.

Corollary qfd_pi_four_marginT : forall eps : Q, QltT 0 eps ->
  QltT (lp_four * (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N (eps / lp_four)) + 2) # 1))) eps.
Proof.
  intros eps Hep.
  assert (Hq4 : QltT 0 (eps / lp_four)).
  { apply Qlt_to_QltT. unfold Qdiv.
    apply (Qmult_lt_0_compat eps (Qinv lp_four)).
    - apply QltT_to_Qlt. exact Hep.
    - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact sc_lp_four_pos. }
  apply (sc_lp_four_arch_lt eps (Datatypes.S (uabS4b_arch_N (eps / lp_four)))).
  - exact (QltT_to_Qlt _ _ Hep).
  - apply QltT_to_Qlt. apply (qfd_arch_inv_core (eps / lp_four) Hq4).
Qed.

Print Assumptions qfd_arch_inv_core.
Print Assumptions qfd_arch_inv_instT.
Print Assumptions qfd_pi_margin_absT.
Print Assumptions qfd_pi_four_marginT.

(* ---- completeness of the harmonic-type sequence with limit zero: nontrivial concrete input instance for the real_lim face ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Setoid.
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

Definition ucl_harm (n : nat) : Q := (1 / (Z.of_nat (n + 2) # 1))%Q.

Definition ucl_harm_seq : nat -> Real := fun n => real_const (ucl_harm n).

Lemma ucl_harm_pos : forall n : nat, Qlt 0 (ucl_harm n).
Proof. intro n. exact (QltT_to_Qlt _ _ (q_arch_inv_pos n)). Qed.

Lemma ucl_harm_mono : forall n m : nat, (n <= m)%nat -> Qle (ucl_harm m) (ucl_harm n).
Proof.
  intros n m Hle.
  destruct (Nat.eq_dec n m) as [Heq | Hne].
  - subst. apply Qle_refl.
  - assert (Hlt : (n < m)%nat) by lia.
    apply Qlt_le_weak.
    setoid_replace (ucl_harm m) with (/ (Z.of_nat (m + 2) # 1))
      by (unfold ucl_harm, Qdiv; apply Qmult_1_l).
    setoid_replace (ucl_harm n) with (/ (Z.of_nat (n + 2) # 1))
      by (unfold ucl_harm, Qdiv; apply Qmult_1_l).
    assert (HposN : Qlt 0 (Z.of_nat (n + 2) # 1)) by (unfold Qlt; simpl; lia).
    assert (HposM : Qlt 0 (Z.of_nat (m + 2) # 1)) by (unfold Qlt; simpl; lia).
    apply (proj1 (Qinv_lt_contravar (Z.of_nat (n + 2) # 1) (Z.of_nat (m + 2) # 1)
                  HposN HposM)).
    unfold Qlt. simpl. lia.
Qed.

Lemma ucl_harm_tail_lt : forall (eps : Q) (N n : nat),
  (N <= n)%nat -> Qlt (ucl_harm N) eps -> Qlt (ucl_harm n) eps.
Proof.
  intros eps N n Hn Hlt.
  apply (Qle_lt_trans (ucl_harm n) (ucl_harm N) eps).
  - apply ucl_harm_mono. exact Hn.
  - exact Hlt.
Qed.

Lemma ucl_harm_diff_abs_lt : forall (a b e : Q),
  Qlt 0 e -> Qle 0 a -> Qle 0 b -> Qlt a e -> Qlt b e -> Qlt (Qabs (a - b)) e.
Proof.
  intros a b e He Hap Hbp Hae Hbe.
  apply QltT_to_Qlt.
  apply (q_abs_lt_two_sided (a - b) e (Qlt_to_QltT _ _ He)).
  - 
    assert (H1 : Qlt (- e) (- b)) by (apply Qopp_lt_compat; exact Hbe).
    assert (H2 : Qle ((- b) + 0) ((- b) + a)).
    { apply (Qplus_le_compat (- b) (- b) 0 a).
      - apply Qle_refl.
      - exact Hap. }
    setoid_replace ((- b) + 0) with (- b) in H2 by ring.
    setoid_replace ((- b) + a) with (a - b) in H2 by ring.
    exact (Qlt_to_QltT _ _ (Qlt_le_trans (- e) (- b) (a - b) H1 H2)).
  - 
    assert (H3 : Qle ((- b) + 0) ((- b) + b)).
    { apply (Qplus_le_compat (- b) (- b) 0 b).
      - apply Qle_refl.
      - exact Hbp. }
    setoid_replace ((- b) + 0) with (- b) in H3 by ring.
    setoid_replace ((- b) + b) with 0 in H3 by ring.
    assert (H4 : Qle (a + (- b)) (a + 0)).
    { apply (Qplus_le_compat a a (- b) 0).
      - apply Qle_refl.
      - exact H3. }
    setoid_replace (a + (- b)) with (a - b) in H4 by ring.
    setoid_replace (a + 0) with a in H4 by ring.
    exact (Qlt_to_QltT _ _ (Qle_lt_trans (a - b) a e H4 Hae)).
Qed.

Corollary ucl_harm_cauchy :
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m n : nat,
      (N <= m)%nat -> (N <= n)%nat ->
      And (real_lt (real_plus (ucl_harm_seq m) (real_opp (ucl_harm_seq n))) (real_const eps))
          (real_lt (real_plus (ucl_harm_seq n) (real_opp (ucl_harm_seq m))) (real_const eps))).
Proof.
  intros eps Heps.
  assert (Heps2 : QltT 0 (eps / 2)%Q).
  { apply Qlt_to_QltT. apply Qlt_shift_div_l.
    - reflexivity.
    - simpl. apply QltT_to_Qlt. exact Heps. }
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Heps2q : Qlt 0 (eps / 2)) by (apply QltT_to_Qlt; exact Heps2).
  destruct (q_arch_inv (eps / 2)%Q Heps2) as [N0 HN0].
  exists N0.
  intros m n Hm Hn.
  assert (Hmb : Qlt (ucl_harm m) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 m Hm (QltT_to_Qlt _ _ HN0))).
  assert (Hnb : Qlt (ucl_harm n) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 n Hn (QltT_to_Qlt _ _ HN0))).
  assert (Hmpos : Qle 0 (ucl_harm m)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (Hnpos : Qle 0 (ucl_harm n)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (Habs : Qlt (Qabs (ucl_harm m - ucl_harm n)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm m) (ucl_harm n) (eps / 2)%Q
               Heps2q Hmpos Hnpos Hmb Hnb)).
  assert (Habs2 : Qlt (Qabs (ucl_harm n - ucl_harm m)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm n) (ucl_harm m) (eps / 2)%Q
               Heps2q Hnpos Hmpos Hnb Hmb)).
  split.
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (real_plus (ucl_harm_seq m) (real_opp (ucl_harm_seq n))) k)
        with (ucl_harm m - ucl_harm n)%Q.
      change (projT1 (real_const eps) k) with eps.
      apply Qlt_to_QltT.
      setoid_replace (eps - (ucl_harm m - ucl_harm n))
        with ((ucl_harm n - ucl_harm m) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm n - ucl_harm m) eps Heps
              (Qlt_to_QltT _ _ Habs2))).
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (real_plus (ucl_harm_seq n) (real_opp (ucl_harm_seq m))) k)
        with (ucl_harm n - ucl_harm m)%Q.
      change (projT1 (real_const eps) k) with eps.
      apply Qlt_to_QltT.
      setoid_replace (eps - (ucl_harm n - ucl_harm m))
        with ((ucl_harm m - ucl_harm n) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm m - ucl_harm n) eps Heps
              (Qlt_to_QltT _ _ Habs))).
Qed.

Corollary ucl_harm_complete :
  sigT (fun l : Real => real_lim ucl_harm_seq l).
Proof. exact (real_cauchy_complete ucl_harm_seq ucl_harm_cauchy). Qed.

Corollary ucl_harm_lim_zero : real_lim ucl_harm_seq (real_const 0).
Proof.
  intros eps Heps.
  assert (Heps2 : QltT 0 (eps / 2)%Q).
  { apply Qlt_to_QltT. apply Qlt_shift_div_l.
    - reflexivity.
    - simpl. apply QltT_to_Qlt. exact Heps. }
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Heps2q : Qlt 0 (eps / 2)) by (apply QltT_to_Qlt; exact Heps2).
  destruct (q_arch_inv (eps / 2)%Q Heps2) as [N0 HN0].
  exists N0.
  intros n Hn.
  assert (Hnb : Qlt (ucl_harm n) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 n Hn (QltT_to_Qlt _ _ HN0))).
  assert (Hnpos : Qle 0 (ucl_harm n)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (HabsC : Qlt (Qabs (ucl_harm n - 0)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm n) 0 (eps / 2)%Q
               Heps2q Hnpos (Qle_refl 0) Hnb Heps2q)).
  assert (HabsC2 : Qlt (Qabs (0 - ucl_harm n)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt 0 (ucl_harm n) (eps / 2)%Q
               Heps2q (Qle_refl 0) Hnpos Heps2q Hnb)).
  split.
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (ucl_harm_seq n) k) with (ucl_harm n).
      change (projT1 (real_plus (real_const 0) (real_const eps)) k) with (0 + eps)%Q.
      apply Qlt_to_QltT.
      setoid_replace ((0 + eps) - ucl_harm n) with ((0 - ucl_harm n) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (0 - ucl_harm n) eps Heps
              (Qlt_to_QltT _ _ HabsC2))).
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (ucl_harm_seq n) k) with (ucl_harm n).
      change (projT1 (real_plus (real_const 0) (real_opp (real_const eps))) k)
        with (0 + - eps)%Q.
      apply Qlt_to_QltT.
      setoid_replace (ucl_harm n - (0 + - eps))
        with ((ucl_harm n - 0) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm n - 0) eps Heps
              (Qlt_to_QltT _ _ HabsC))).
Qed.

Corollary ucl_harm_limit_eq_zero :
  real_eq (projT1 ucl_harm_complete) (real_const 0).
Proof.
  exact (real_lim_unique ucl_harm_seq (projT1 ucl_harm_complete) (real_const 0)
         (projT2 ucl_harm_complete) ucl_harm_lim_zero).
Qed.

Print Assumptions ucl_harm_pos.
Print Assumptions ucl_harm_mono.
Print Assumptions ucl_harm_tail_lt.
Print Assumptions ucl_harm_diff_abs_lt.
Print Assumptions ucl_harm_cauchy.
Print Assumptions ucl_harm_complete.
Print Assumptions ucl_harm_lim_zero.
Print Assumptions ucl_harm_limit_eq_zero.

(* ---- Divergence lower bounds: nat embedding, Bernoulli-type power bounds, exp power iteration, and the 1/T and exp divergence witnesses ---- *)


Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
Import ListNotations.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax.

Fixpoint mte_nat_to_R (n : nat) : Real :=
  match n with
  | O => real_zero
  | Datatypes.S m => real_plus real_one (mte_nat_to_R m)
  end.

Fixpoint mte_rpow (b : Real) (n : nat) : Real :=
  match n with
  | O => real_one
  | Datatypes.S m => real_mult b (mte_rpow b m)
  end.

Lemma mte_lt_plus_r : forall a b c : Real,
  real_lt a b -> real_lt (real_plus a c) (real_plus b c).
Proof.
  intros a b c Hlt.
  destruct Hlt as [eps [Heps [N HN]]].
  unfold real_lt.
  exists eps. split.
  - exact Heps.
  - exists N. intros n Hn.
    assert (Hpt : projT1 (real_plus b c) n - projT1 (real_plus a c) n
                  == projT1 b n - projT1 a n).
    { assert (Ha : projT1 (real_plus a c) n == projT1 a n + projT1 c n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      assert (Hb : projT1 (real_plus b c) n == projT1 b n + projT1 c n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      rewrite Hb, Ha. field.
    }
    assert (Hcmp : Qcompare eps (projT1 (real_plus b c) n - projT1 (real_plus a c) n)
                 = Qcompare eps (projT1 b n - projT1 a n)).
    { apply (Qcompare_comp eps eps (Qeq_refl eps)). exact Hpt. }
    unfold QltT, Qlt_bool. rewrite Hcmp. exact (HN n Hn).
Qed.

Lemma mte_lt_plus_one : forall z : Real,
  real_lt z (real_plus real_one z).
Proof.
  intro z.
  destruct real_lt_zero_one as [eps [Heps [N HN]]].
  unfold real_lt.
  exists eps. split.
  - exact Heps.
  - exists N. intros n Hn.
    assert (Hpt : projT1 (real_plus real_one z) n - projT1 z n
                  == projT1 real_one n - projT1 real_zero n).
    { assert (Hp : projT1 (real_plus real_one z) n == projT1 real_one n + projT1 z n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      assert (H1v : projT1 real_one n == 1%Q) by reflexivity.
      assert (H0v : projT1 real_zero n == 0%Q) by reflexivity.
      rewrite Hp, H1v, H0v. field.
    }
    assert (Hcmp : Qcompare eps (projT1 (real_plus real_one z) n - projT1 z n)
                 = Qcompare eps (projT1 real_one n - projT1 real_zero n)).
    { apply (Qcompare_comp eps eps (Qeq_refl eps)). exact Hpt. }
    unfold QltT, Qlt_bool. rewrite Hcmp. exact (HN n Hn).
Qed.

Lemma mte_le_congr : forall a b c : Real,
  real_eq a b -> real_le a c -> real_le b c.
Proof.
  intros a b c Heq Hle.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heqc].
  - left. exact (real_eq_lt_lt b a c (real_eq_sym a b Heq) Hlt).
  - right. exact (real_eq_trans b a c (real_eq_sym a b Heq) Heqc).
Qed.

Lemma mte_le_congr_l : forall a b c : Real,
  real_eq a b -> real_le b c -> real_le a c.
Proof.
  intros a b c Heq Hle.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heqc].
  - left. exact (real_eq_lt_lt a b c Heq Hlt).
  - right. exact (real_eq_trans a b c Heq Heqc).
Qed.

Lemma mte_le_congr_r : forall a b c : Real,
  real_le a b -> real_eq b c -> real_le a c.
Proof.
  intros a b c Hle Heq.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heqb].
  - left. exact (real_lt_eq_lt a b c Hlt Heq).
  - right. exact (real_eq_trans a b c Heqb Heq).
Qed.

Lemma mte_lt_le_trans : forall a b c : Real,
  real_lt a b -> real_le b c -> real_lt a c.
Proof.
  intros a b c Hlt Hle.
  unfold real_le in Hle.
  destruct Hle as [Hlt2 | Heq2].
  - exact (real_lt_trans a b c Hlt Hlt2).
  - exact (real_lt_eq_lt a b c Hlt Heq2).
Qed.

Lemma mte_lt_plus_l : forall u v w : Real,
  real_lt u v -> real_lt (real_plus w u) (real_plus w v).
Proof.
  intros u v w Huv.
  apply (real_eq_lt_lt (real_plus w u) (real_plus u w) (real_plus w v)).
  - exact (real_plus_comm w u).
  - exact (real_lt_eq_lt (real_plus u w) (real_plus v w) (real_plus w v)
             (mte_lt_plus_r u v w Huv) (real_plus_comm v w)).
Qed.

Lemma mte_le_plus_compat : forall a b c d : Real,
  real_le a b -> real_le c d -> real_le (real_plus a c) (real_plus b d).
Proof.
  intros a b c d Hle1 Hle2.
  unfold real_le in Hle1, Hle2.
  destruct Hle1 as [Hlt1 | Heq1]; destruct Hle2 as [Hlt2 | Heq2].
  - left. exact (real_lt_plus_compat a b c d Hlt1 Hlt2).
  - left. exact (real_lt_eq_lt (real_plus a c) (real_plus b c) (real_plus b d)
                   (mte_lt_plus_r a b c Hlt1)
                   (RealSetoid.real_eq_plus_compat b c b d (real_eq_refl b) Heq2)).
  - left. exact (real_eq_lt_lt (real_plus a c) (real_plus b c) (real_plus b d)
                   (RealSetoid.real_eq_plus_compat a c b c Heq1 (real_eq_refl c))
                   (mte_lt_plus_l c d b Hlt2)).
  - right. exact (RealSetoid.real_eq_plus_compat a c b d Heq1 Heq2).
Qed.

Lemma mte_le_mult_compat_r : forall a b c : Real,
  real_le a b -> real_lt real_zero c -> real_le (real_mult a c) (real_mult b c).
Proof.
  intros a b c Hle Hc.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heq].
  - left. exact (real_mult_lt_compat a b c Hlt Hc).
  - right. exact (RealSetoid.real_eq_mult_compat a c b c Heq (real_eq_refl c)).
Qed.

Lemma mte_nat_mult_pos : forall (n : nat) (z : Real),
  real_lt real_zero z -> real_le real_zero (real_mult (mte_nat_to_R n) z).
Proof.
  intros n z Hz.
  induction n as [| n IH].
  - right.
    exact (real_eq_sym _ _
             (real_eq_trans (real_mult (mte_nat_to_R 0) z)
                            (real_mult z (mte_nat_to_R 0)) real_zero
                 (real_mult_comm (mte_nat_to_R 0) z) (real_mult_zero z))).
  - assert (E : real_eq (real_mult (mte_nat_to_R (Datatypes.S n)) z)
                        (real_plus (real_mult (mte_nat_to_R n) z) z)).
    { apply (real_eq_trans _ (real_mult z (real_plus real_one (mte_nat_to_R n)))).
      - exact (real_mult_comm (real_plus real_one (mte_nat_to_R n)) z).
      - apply (real_eq_trans _
                 (real_plus (real_mult z real_one) (real_mult z (mte_nat_to_R n)))).
        + exact (real_distrib z real_one (mte_nat_to_R n)).
        + apply (real_eq_trans _ (real_plus z (real_mult z (mte_nat_to_R n)))).
          * exact (RealSetoid.real_eq_plus_compat (real_mult z real_one)
                     (real_mult z (mte_nat_to_R n))
                     z (real_mult z (mte_nat_to_R n))
                     (real_mult_one z)
                     (real_eq_refl (real_mult z (mte_nat_to_R n)))).
          * exact (real_eq_trans (real_plus z (real_mult z (mte_nat_to_R n)))
                     (real_plus (real_mult z (mte_nat_to_R n)) z)
                     (real_plus (real_mult (mte_nat_to_R n) z) z)
                     (real_plus_comm z (real_mult z (mte_nat_to_R n)))
                     (RealSetoid.real_eq_plus_compat (real_mult z (mte_nat_to_R n)) z
                        (real_mult (mte_nat_to_R n) z) z
                        (real_mult_comm z (mte_nat_to_R n)) (real_eq_refl z))).
    }
    unfold real_le in IH.
    destruct IH as [HltI | HeqI].
    + left.
      apply (real_lt_eq_lt real_zero (real_plus z (real_mult (mte_nat_to_R n) z))
               (real_mult (mte_nat_to_R (Datatypes.S n)) z)).
      * exact (real_eq_lt_lt real_zero (real_plus real_zero real_zero)
                 (real_plus z (real_mult (mte_nat_to_R n) z))
                 (real_eq_sym (real_plus real_zero real_zero) real_zero
                    (real_plus_zero real_zero))
                 (real_lt_plus_compat real_zero z real_zero
                    (real_mult (mte_nat_to_R n) z) Hz HltI)).
      * exact (real_eq_trans (real_plus z (real_mult (mte_nat_to_R n) z))
                 (real_plus (real_mult (mte_nat_to_R n) z) z)
                 (real_mult (mte_nat_to_R (Datatypes.S n)) z)
                 (real_plus_comm z (real_mult (mte_nat_to_R n) z))
                 (real_eq_sym _ _ E)).
    + left.
      apply (real_lt_eq_lt real_zero z (real_mult (mte_nat_to_R (Datatypes.S n)) z) Hz).
      * apply (real_eq_trans z (real_plus z real_zero)).
        -- exact (real_eq_sym (real_plus z real_zero) z (real_plus_zero z)).
        -- apply (real_eq_trans _ (real_plus z (real_mult (mte_nat_to_R n) z))).
           ++ exact (RealSetoid.real_eq_plus_compat z real_zero z
                        (real_mult (mte_nat_to_R n) z)
                        (real_eq_refl z) HeqI).
           ++ apply (real_eq_trans _
                        (real_plus (real_mult (mte_nat_to_R n) z) z)).
              ** exact (real_plus_comm z (real_mult (mte_nat_to_R n) z)).
              ** exact (real_eq_sym _ _ E).
Qed.

Lemma mte_nat_to_R_S_pos : forall n : nat,
  real_lt real_zero (mte_nat_to_R (Datatypes.S n)).
Proof.
  intro n.
  destruct (mte_nat_mult_pos n real_one real_lt_zero_one) as [HltH | HeqH].
  - assert (Hn : real_lt real_zero (mte_nat_to_R n))
      by (exact (real_lt_eq_lt real_zero (real_mult (mte_nat_to_R n) real_one)
                   (mte_nat_to_R n) HltH (real_mult_one (mte_nat_to_R n)))).
    exact (real_plus_positive real_one (mte_nat_to_R n) real_lt_zero_one Hn).
  - apply (real_lt_eq_lt real_zero real_one).
    + exact real_lt_zero_one.
    + apply (real_eq_trans _ (real_plus real_one real_zero)).
      * exact (real_eq_sym (real_plus real_one real_zero) real_one (real_plus_zero real_one)).
      * exact (RealSetoid.real_eq_plus_compat real_one real_zero real_one
                 (mte_nat_to_R n)
                 (real_eq_refl real_one)
                 (real_eq_sym (mte_nat_to_R n) real_zero
                    (real_eq_trans (mte_nat_to_R n)
                       (real_mult (mte_nat_to_R n) real_one) real_zero
                       (real_eq_sym _ _ (real_mult_one (mte_nat_to_R n)))
                       (real_eq_sym _ _ HeqH)))).
Qed.

Lemma mte_const_ext : forall c d : Q, c == d -> real_eq (real_const c) (real_const d).
Proof.
  intros c d Hcd. apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
  assert (H1 : projT1 (real_const c) k == c) by (unfold real_const; reflexivity).
  assert (H2 : projT1 (real_const d) k == d) by (unfold real_const; reflexivity).
  rewrite H1, H2.
  destruct c as [a ca]; destruct d as [b cb].
  unfold Qeq in Hcd. simpl in Hcd.
  unfold Qminus, Qeq. simpl.
  rewrite Hcd. ring.
Qed.

Lemma mte_const_plus : forall c d : Q,
  real_eq (real_plus (real_const c) (real_const d)) (real_const (c + d)%Q).
Proof.
  intros c d. apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
  assert (H1 : projT1 (real_plus (real_const c) (real_const d)) k
               == projT1 (real_const c) k + projT1 (real_const d) k)
    by (apply qeqT_imp_qeq; apply real_plus_proj).
  rewrite H1.
  assert (H2 : projT1 (real_const c) k == c) by (unfold real_const; reflexivity).
  assert (H3 : projT1 (real_const d) k == d) by (unfold real_const; reflexivity).
  assert (H4 : projT1 (real_const (c + d)%Q) k == (c + d)%Q)
    by (unfold real_const; reflexivity).
  rewrite H2, H3, H4. field.
Qed.

Lemma mte_nat_const_eq : forall n : nat,
  real_eq (mte_nat_to_R n) (real_const (Z.of_nat n # 1)%Q).
Proof.
  intro n. induction n as [| n IH].
  - apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
    assert (H1 : projT1 (mte_nat_to_R 0) k == 0%Q) by reflexivity.
    assert (H2 : projT1 (real_const (Z.of_nat 0 # 1)%Q) k == (Z.of_nat 0 # 1)%Q)
      by (unfold real_const; reflexivity).
    rewrite H1, H2.
    assert (Hz : Z.of_nat 0 = 0%Z) by reflexivity.
    rewrite Hz. field.
  - assert (Hzs : Z.of_nat (Datatypes.S n) = Z.succ (Z.of_nat n))
      by apply Znat.Nat2Z.inj_succ.
    assert (Hzq : (Z.of_nat (Datatypes.S n) # 1)%Q == (1 + (Z.of_nat n # 1))%Q).
    { unfold Qeq. rewrite Hzs. cbn [Qnum Qden Qplus].
      rewrite !Z.mul_1_r. symmetry. apply Z.add_1_l. }
    apply (real_eq_trans _ (real_plus real_one (real_const (Z.of_nat n # 1)%Q))).
    + exact (RealSetoid.real_eq_plus_compat real_one (mte_nat_to_R n) real_one
               (real_const (Z.of_nat n # 1)%Q)
               (real_eq_refl real_one) IH).
    + apply (real_eq_trans _ (real_const (1 + (Z.of_nat n # 1))%Q)).
      * apply (real_eq_trans _
                 (real_plus (real_const (1#1)%Q) (real_const (Z.of_nat n # 1)%Q))).
        -- apply (RealSetoid.real_eq_plus_compat real_one
                       (real_const (Z.of_nat n # 1)%Q)
                       (real_const (1#1)%Q) (real_const (Z.of_nat n # 1)%Q)).
           ++ apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
              assert (Ha : projT1 (real_const (1#1)%Q) k == (1#1)%Q)
                by (unfold real_const; reflexivity).
              assert (Hb1 : projT1 real_one k == 1%Q) by reflexivity.
              rewrite Ha, Hb1. field.
           ++ exact (real_eq_refl (real_const (Z.of_nat n # 1)%Q)).
        -- exact (mte_const_plus (1#1)%Q (Z.of_nat n # 1)%Q).
      * apply (mte_const_ext (1 + (Z.of_nat n # 1))%Q
                 (Z.of_nat (Datatypes.S n) # 1)%Q).
        exact (Qeq_sym _ _ Hzq).
Qed.

Lemma mte_rpow_pos : forall (b : Real) (n : nat),
  real_lt real_zero b -> real_lt real_zero (mte_rpow b n).
Proof.
  intros b n Hb. induction n as [| n IH].
  - exact real_lt_zero_one.
  - exact (real_mult_pos_compat b (mte_rpow b n) Hb IH).
Qed.

Lemma mte_rpow_step_lt : forall (b : Real) (n : nat),
  real_lt real_one b -> real_lt (mte_rpow b n) (mte_rpow b (Datatypes.S n)).
Proof.
  intros b n Hb.
  assert (Hbp : real_lt real_zero b)
    by (exact (real_lt_trans real_zero real_one b real_lt_zero_one Hb)).
  assert (Hstep : real_lt (real_mult (mte_rpow b n) real_one)
                          (real_mult (mte_rpow b n) b)).
  { exact (real_mult_lt_compat_l real_one b (mte_rpow b n) Hb
             (mte_rpow_pos b n Hbp)). }
  apply (real_lt_eq_lt _ (real_mult (mte_rpow b n) b)).
  - exact (real_eq_lt_lt (mte_rpow b n) (real_mult (mte_rpow b n) real_one)
             (real_mult (mte_rpow b n) b)
             (real_eq_sym (real_mult (mte_rpow b n) real_one) (mte_rpow b n)
                (real_mult_one (mte_rpow b n))) Hstep).
  - exact (real_mult_comm (mte_rpow b n) b).
Qed.

Lemma mte_rpow_mono_add : forall (b : Real) (m d : nat),
  real_lt real_one b -> real_lt (mte_rpow b m) (mte_rpow b (m + Datatypes.S d)).
Proof.
  intros b m d Hb.
  induction d as [| d IH].
  - rewrite (Nat.add_succ_r m 0%nat). rewrite (Nat.add_0_r m).
    exact (mte_rpow_step_lt b m Hb).
  - rewrite (Nat.add_succ_r m (Datatypes.S d)).
    exact (real_lt_trans (mte_rpow b m) (mte_rpow b (m + Datatypes.S d))
             (mte_rpow b (Datatypes.S (m + Datatypes.S d))) IH
             (mte_rpow_step_lt b (m + Datatypes.S d) Hb)).
Qed.

Lemma mte_rpow_ext : forall (a b : Real) (n : nat),
  real_eq a b -> real_eq (mte_rpow a n) (mte_rpow b n).
Proof.
  intros a b n Heq. induction n as [| n IH].
  - exact (real_eq_refl real_one).
  - exact (RealSetoid.real_eq_mult_compat a (mte_rpow a n) b (mte_rpow b n) Heq IH).
Qed.

Lemma mte_pow_ge : forall (h : Real) (n : nat),
  real_lt real_zero h ->
  real_le (real_plus real_one (real_mult (mte_nat_to_R n) h))
          (mte_rpow (real_plus real_one h) n).
Proof.
  intros h n Hh. induction n as [| n IH].
  - right.
    apply (real_eq_trans _ (real_plus real_one real_zero)).
    + exact (RealSetoid.real_eq_plus_compat real_one
               (real_mult (mte_nat_to_R 0) h) real_one real_zero
               (real_eq_refl real_one)
               (real_eq_trans (real_mult (mte_nat_to_R 0) h)
                  (real_mult h (mte_nat_to_R 0)) real_zero
                  (real_mult_comm (mte_nat_to_R 0) h) (real_mult_zero h))).
    + exact (real_plus_zero real_one).
  - 
    assert (H1h : real_lt real_zero (real_plus real_one h))
      by (exact (real_plus_positive real_one h real_lt_zero_one Hh)).
    assert (Hsq : real_le real_zero (real_mult (mte_nat_to_R n) (real_mult h h)))
      by (exact (mte_nat_mult_pos n (real_mult h h) (real_mult_pos_compat h h Hh Hh))).
    assert (Eshift : real_eq (real_mult (mte_nat_to_R (Datatypes.S n)) h)
                             (real_plus (real_mult (mte_nat_to_R n) h) h)).
    { apply (real_eq_trans _ (real_mult h (real_plus real_one (mte_nat_to_R n)))).
      - exact (real_mult_comm (real_plus real_one (mte_nat_to_R n)) h).
      - apply (real_eq_trans _
                 (real_plus (real_mult h real_one) (real_mult h (mte_nat_to_R n)))).
        + exact (real_distrib h real_one (mte_nat_to_R n)).
        + apply (real_eq_trans _ (real_plus h (real_mult h (mte_nat_to_R n)))).
          * exact (RealSetoid.real_eq_plus_compat (real_mult h real_one)
                     (real_mult h (mte_nat_to_R n))
                     h (real_mult h (mte_nat_to_R n))
                     (real_mult_one h)
                     (real_eq_refl (real_mult h (mte_nat_to_R n)))).
          * exact (real_eq_trans (real_plus h (real_mult h (mte_nat_to_R n)))
                     (real_plus h (real_mult (mte_nat_to_R n) h))
                     (real_plus (real_mult (mte_nat_to_R n) h) h)
                     (RealSetoid.real_eq_plus_compat h (real_mult h (mte_nat_to_R n))
                        h (real_mult (mte_nat_to_R n) h)
                        (real_eq_refl h) (real_mult_comm h (mte_nat_to_R n)))
                     (real_plus_comm h (real_mult (mte_nat_to_R n) h))).
    }
    
    assert (HAh : real_eq (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                          (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))).
    { apply (real_eq_trans _ (real_mult h (real_plus real_one (real_mult (mte_nat_to_R n) h)))).
      - exact (real_mult_comm (real_plus real_one (real_mult (mte_nat_to_R n) h)) h).
      - apply (real_eq_trans _
                 (real_plus (real_mult h real_one)
                            (real_mult h (real_mult (mte_nat_to_R n) h)))).
        + exact (real_distrib h real_one (real_mult (mte_nat_to_R n) h)).
        + exact (RealSetoid.real_eq_plus_compat (real_mult h real_one)
                   (real_mult h (real_mult (mte_nat_to_R n) h))
                   h (real_mult (mte_nat_to_R n) (real_mult h h))
                   (real_mult_one h)
                   (real_eq_trans (real_mult h (real_mult (mte_nat_to_R n) h))
                      (real_mult (real_mult (mte_nat_to_R n) h) h)
                      (real_mult (mte_nat_to_R n) (real_mult h h))
                      (real_mult_comm h (real_mult (mte_nat_to_R n) h))
                      (real_eq_sym _ _ (real_mult_assoc (mte_nat_to_R n) h h)))).
    }
    assert (EL : real_eq (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                    (real_plus real_one h))
                         (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                    (real_plus h
                                       (real_mult (mte_nat_to_R n) (real_mult h h))))).
    { apply (real_eq_trans _
               (real_plus (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) real_one)
                          (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) h))).
      - exact (real_distrib (real_plus real_one (real_mult (mte_nat_to_R n) h))
                 real_one h).
      - apply (real_eq_trans _
                 (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                            (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h))))).
        + exact (RealSetoid.real_eq_plus_compat
                    (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) real_one)
                    (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                    (real_plus real_one (real_mult (mte_nat_to_R n) h))
                    (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))
                    (real_mult_one (real_plus real_one (real_mult (mte_nat_to_R n) h)))
                    HAh).
        + exact (real_eq_refl
                    (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                               (real_plus h
                                          (real_mult (mte_nat_to_R n) (real_mult h h))))).
    }
    
    assert (E5 : real_eq (real_plus real_one
                            (real_mult (mte_nat_to_R (Datatypes.S n)) h))
                         (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)).
    { apply (real_eq_trans _
               (real_plus real_one
                  (real_plus (real_mult (mte_nat_to_R n) h) h))).
      - exact (RealSetoid.real_eq_plus_compat real_one
                  (real_mult (mte_nat_to_R (Datatypes.S n)) h)
                  real_one (real_plus (real_mult (mte_nat_to_R n) h) h)
                  (real_eq_refl real_one) Eshift).
      - apply (real_eq_trans _
                 (real_plus real_one
                    (real_plus h (real_mult (mte_nat_to_R n) h)))).
        + apply (RealSetoid.real_eq_plus_compat real_one
                    (real_plus (real_mult (mte_nat_to_R n) h) h)
                    real_one (real_plus h (real_mult (mte_nat_to_R n) h))
                    (real_eq_refl real_one)
                    (real_plus_comm (real_mult (mte_nat_to_R n) h) h)).
        + apply (real_eq_trans _
                     (real_plus (real_plus real_one h)
                                (real_mult (mte_nat_to_R n) h))).
          * exact (real_plus_assoc real_one h (real_mult (mte_nat_to_R n) h)).
          * apply (real_eq_trans _
                       (real_plus (real_mult (mte_nat_to_R n) h)
                                  (real_plus real_one h))).
            -- exact (real_plus_comm (real_plus real_one h)
                        (real_mult (mte_nat_to_R n) h)).
            -- apply (real_eq_trans _
                         (real_plus (real_plus (real_mult (mte_nat_to_R n) h) real_one) h)).
               ++ exact (real_plus_assoc (real_mult (mte_nat_to_R n) h) real_one h).
               ++ exact (RealSetoid.real_eq_plus_compat
                            (real_plus (real_mult (mte_nat_to_R n) h) real_one)
                            h
                            (real_plus real_one (real_mult (mte_nat_to_R n) h))
                            h
                            (real_plus_comm (real_mult (mte_nat_to_R n) h) real_one)
                            (real_eq_refl h)).
    }
    assert (Hle_h : real_le h
                      (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))).
    { apply (mte_le_congr (real_plus h real_zero) h).
      - exact (real_plus_zero h).
      - assert (Hhh : real_le h h).
        { right. exact (real_eq_refl h). }
        exact (mte_le_plus_compat h h real_zero
                 (real_mult (mte_nat_to_R n) (real_mult h h)) Hhh Hsq).
    }
    assert (Hle3 : real_le (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                           (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                      (real_plus h
                                         (real_mult (mte_nat_to_R n) (real_mult h h))))).
    { apply (mte_le_plus_compat
               (real_plus real_one (real_mult (mte_nat_to_R n) h))
               (real_plus real_one (real_mult (mte_nat_to_R n) h))
               h (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))).
      - right. exact (real_eq_refl (real_plus real_one (real_mult (mte_nat_to_R n) h))).
      - exact Hle_h.
    }
    assert (Hle4 : real_le (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                           (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                      (real_plus real_one h))).
    { apply (mte_le_congr_r _ _ _ Hle3 (real_eq_sym _ _ EL)). }
    assert (Hle5 : real_le (real_plus real_one
                              (real_mult (mte_nat_to_R (Datatypes.S n)) h))
                           (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                      (real_plus real_one h))).
    { apply (mte_le_congr_l _ _ _ E5 Hle4). }
    exact (real_le_trans
             (real_plus real_one (real_mult (mte_nat_to_R (Datatypes.S n)) h))
             (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                        (real_plus real_one h))
             (mte_rpow (real_plus real_one h) (Datatypes.S n))
             Hle5
             (mte_le_congr_r (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                (real_plus real_one h))
                (real_mult (mte_rpow (real_plus real_one h) n) (real_plus real_one h))
                (mte_rpow (real_plus real_one h) (Datatypes.S n))
                (mte_le_mult_compat_r (real_plus real_one (real_mult (mte_nat_to_R n) h))
                   (mte_rpow (real_plus real_one h) n)
                   (real_plus real_one h) IH H1h)
                (real_mult_comm (mte_rpow (real_plus real_one h) n)
                   (real_plus real_one h)))).

Qed.

Theorem mte_exp_pow_iter : forall (x : Real) (n : nat),
  real_eq (cauchy_real_exp (real_mult x (mte_nat_to_R n)))
          (mte_rpow (cauchy_real_exp x) n).
Proof.
  intros x n. induction n as [| n IH].
  - apply (real_eq_trans _ real_one).
    + apply (real_eq_trans _ (cauchy_real_exp real_zero)).
      * exact (cauchy_real_exp_wd _ _ (real_mult_zero x)).
      * exact cauchy_real_exp_zero.
    + exact (real_eq_refl real_one).
  - apply (real_eq_trans _
               (cauchy_real_exp (real_plus (real_mult x real_one)
                                           (real_mult x (mte_nat_to_R n))))).
    + exact (cauchy_real_exp_wd _ _ (real_distrib x real_one (mte_nat_to_R n))).
    + apply (real_eq_trans _
                 (cauchy_real_exp (real_plus x (real_mult x (mte_nat_to_R n))))).
      * apply (cauchy_real_exp_wd _ _).
        exact (RealSetoid.real_eq_plus_compat (real_mult x real_one)
                   (real_mult x (mte_nat_to_R n))
                   x (real_mult x (mte_nat_to_R n))
                   (real_mult_one x) (real_eq_refl (real_mult x (mte_nat_to_R n)))).
      * apply (real_eq_trans _
                   (real_mult (cauchy_real_exp x)
                              (cauchy_real_exp (real_mult x (mte_nat_to_R n))))).
        -- exact (cauchy_real_exp_plus x (real_mult x (mte_nat_to_R n))).
        -- apply (real_eq_trans _
                       (real_mult (cauchy_real_exp x)
                                  (mte_rpow (cauchy_real_exp x) n))).
           ++ exact (RealSetoid.real_eq_mult_compat (cauchy_real_exp x)
                        (cauchy_real_exp (real_mult x (mte_nat_to_R n)))
                        (cauchy_real_exp x) (mte_rpow (cauchy_real_exp x) n)
                        (real_eq_refl (cauchy_real_exp x)) IH).
           ++ exact (real_eq_refl
                        (real_mult (cauchy_real_exp x)
                                   (mte_rpow (cauchy_real_exp x) n))).
Qed.

Theorem mte_inv_divergence : forall delta : Real,
  real_lt real_zero delta ->
  forall M : nat,
  sigT (fun T0 => And (real_lt real_zero T0)
         (forall T : Real, real_lt real_zero T -> real_lt T T0 ->
            real_lt (real_mult (mte_nat_to_R M) T) delta)).
Proof.
  intros delta Hdelta M.
  destruct M as [| M].
  - exists (real_mult delta (real_inv_pos (mte_nat_to_R 1) (mte_nat_to_R_S_pos 0))).
    split.
    + exact (real_mult_pos_compat delta
                (real_inv_pos (mte_nat_to_R 1) (mte_nat_to_R_S_pos 0))
                Hdelta (real_inv_pos_pos (mte_nat_to_R 1) (mte_nat_to_R_S_pos 0))).
    + intros T HTpos HTlt.
      apply (real_eq_lt_lt (real_mult (mte_nat_to_R 0) T) real_zero delta).
      * exact (real_eq_trans (real_mult (mte_nat_to_R 0) T)
                 (real_mult T (mte_nat_to_R 0)) real_zero
                 (real_mult_comm (mte_nat_to_R 0) T) (real_mult_zero T)).
      * exact Hdelta.
  - assert (HMpos : real_lt real_zero (mte_nat_to_R (Datatypes.S M)))
      by (exact (mte_nat_to_R_S_pos M)).
    assert (Hinvpos : real_lt real_zero
                        (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
      by (exact (real_inv_pos_pos (mte_nat_to_R (Datatypes.S M)) HMpos)).
    exists (real_mult delta (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)).
    split.
    + exact (real_mult_pos_compat delta
                (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)
                Hdelta Hinvpos).
    + intros T HTpos HTlt.
      assert (H1 : real_lt (real_mult (mte_nat_to_R (Datatypes.S M)) T)
                           (real_mult (mte_nat_to_R (Datatypes.S M))
                                      (real_mult delta
                                                 (real_inv_pos
                                                    (mte_nat_to_R (Datatypes.S M))
                                                    HMpos)))).
      { exact (real_mult_lt_compat_l T
                  (real_mult delta (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                  (mte_nat_to_R (Datatypes.S M)) HTlt HMpos). }
      assert (E2 : real_eq (real_mult (mte_nat_to_R (Datatypes.S M))
                                      (real_mult delta
                                                 (real_inv_pos
                                                    (mte_nat_to_R (Datatypes.S M))
                                                    HMpos)))
                           (real_mult delta
                                      (real_mult (mte_nat_to_R (Datatypes.S M))
                                                 (real_inv_pos
                                                    (mte_nat_to_R (Datatypes.S M))
                                                    HMpos)))).
      { apply (real_eq_trans _
                   (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) delta)
                              (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))).
        - exact (real_mult_assoc (mte_nat_to_R (Datatypes.S M)) delta
                    (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)).
        - exact (real_eq_trans
                    (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) delta)
                               (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                    (real_mult (real_mult delta (mte_nat_to_R (Datatypes.S M)))
                               (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                    (real_mult delta
                               (real_mult (mte_nat_to_R (Datatypes.S M))
                                          (real_inv_pos (mte_nat_to_R (Datatypes.S M))
                                                        HMpos)))
                    (RealSetoid.real_eq_mult_compat
                       (real_mult (mte_nat_to_R (Datatypes.S M)) delta)
                       (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)
                       (real_mult delta (mte_nat_to_R (Datatypes.S M)))
                       (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)
                       (real_mult_comm (mte_nat_to_R (Datatypes.S M)) delta)
                       (real_eq_refl (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))
                    (real_eq_sym _ _
                       (real_mult_assoc delta (mte_nat_to_R (Datatypes.S M))
                          (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))).
      }
      assert (E3 : real_eq (real_mult (mte_nat_to_R (Datatypes.S M))
                                      (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                           real_one)
        by (exact (real_inv_pos_correct (mte_nat_to_R (Datatypes.S M)) HMpos)).
      assert (Edelta : real_eq (real_mult (mte_nat_to_R (Datatypes.S M))
                                          (real_mult delta
                                                     (real_inv_pos (mte_nat_to_R (Datatypes.S M))
                                                                  HMpos)))
                               delta).
      { apply (real_eq_trans _
                   (real_mult delta
                              (real_mult (mte_nat_to_R (Datatypes.S M))
                                         (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))).
        - exact E2.
        - apply (real_eq_trans _ (real_mult delta real_one)).
          + exact (RealSetoid.real_eq_mult_compat delta
                       (real_mult (mte_nat_to_R (Datatypes.S M))
                                  (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                       delta real_one (real_eq_refl delta) E3).
          + exact (real_mult_one delta).
      }
      exact (real_lt_eq_lt (real_mult (mte_nat_to_R (Datatypes.S M)) T)
               (real_mult (mte_nat_to_R (Datatypes.S M))
                          (real_mult delta
                                     (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))
               delta H1 Edelta).
Qed.

Theorem mte_exp_divergence : forall x : Real,
  real_lt real_zero x ->
  forall M : nat,
  sigT (fun N => forall n : nat, Nat.le N n ->
    real_lt (mte_nat_to_R M) (mte_rpow (cauchy_real_exp x) n)).
Proof.
  intros x Hx M.
  assert (Hb : real_lt real_one (cauchy_real_exp x))
    by (exact (cauchy_real_exp_gt_one x Hx)).
  set (h := real_plus (cauchy_real_exp x) (real_opp real_one)).
  assert (Hh : real_lt real_zero h)
    by (exact (cauchy_real_exp_minus_one_pos x Hx)).
  assert (Hinv : real_lt real_zero (real_inv_pos h Hh))
    by (exact (real_inv_pos_pos h Hh)).
  assert (Eexp : real_eq (cauchy_real_exp x) (real_plus real_one h)).
  { assert (Hneg : real_eq (real_plus (real_opp real_one) real_one) real_zero)
      by (exact (real_eq_trans (real_plus (real_opp real_one) real_one)
                  (real_plus real_one (real_opp real_one)) real_zero
                  (real_plus_comm (real_opp real_one) real_one)
                  (real_plus_opp real_one))).
    apply (real_eq_sym (real_plus real_one h) (cauchy_real_exp x)).
    apply (real_eq_trans _
               (real_plus (real_plus (cauchy_real_exp x) (real_opp real_one)) real_one)).
    - apply (real_eq_trans _ (real_plus h real_one)).
      + exact (real_plus_comm real_one h).
      + exact (real_eq_refl (real_plus h real_one)).
    - apply (real_eq_trans _
                 (real_plus (cauchy_real_exp x)
                            (real_plus (real_opp real_one) real_one))).
      + exact (real_eq_sym _
                   (real_plus (real_plus (cauchy_real_exp x) (real_opp real_one))
                              real_one)
                   (real_plus_assoc (cauchy_real_exp x) (real_opp real_one) real_one)).
      + apply (real_eq_trans _ (real_plus (cauchy_real_exp x) real_zero)).
        * exact (RealSetoid.real_eq_plus_compat (cauchy_real_exp x)
                     (real_plus (real_opp real_one) real_one)
                     (cauchy_real_exp x) real_zero
                     (real_eq_refl (cauchy_real_exp x)) Hneg).
        * exact (real_plus_zero (cauchy_real_exp x)).
  }
  assert (Hbp : real_lt real_zero (cauchy_real_exp x))
    by (exact (real_lt_trans real_zero real_one (cauchy_real_exp x)
                 real_lt_zero_one Hb)).
  destruct (real_arch (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)))
    as [n0 [Hn2 HBlt]].
  assert (Einv : real_eq (real_mult (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)) h)
                         (mte_nat_to_R M)).
  { apply (real_eq_trans _
               (real_mult (mte_nat_to_R M) (real_mult (real_inv_pos h Hh) h))).
    - exact (real_eq_sym (real_mult (mte_nat_to_R M) (real_mult (real_inv_pos h Hh) h))
                   (real_mult (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)) h)
                   (real_mult_assoc (mte_nat_to_R M) (real_inv_pos h Hh) h)).
    - apply (real_eq_trans _
                   (real_mult (mte_nat_to_R M) (real_mult h (real_inv_pos h Hh)))).
      + exact (RealSetoid.real_eq_mult_compat (mte_nat_to_R M)
                   (real_mult (real_inv_pos h Hh) h)
                   (mte_nat_to_R M) (real_mult h (real_inv_pos h Hh))
                   (real_eq_refl (mte_nat_to_R M)) (real_mult_comm (real_inv_pos h Hh) h)).
      + apply (real_eq_trans _ (real_mult (mte_nat_to_R M) real_one)).
        * exact (RealSetoid.real_eq_mult_compat (mte_nat_to_R M)
                     (real_mult h (real_inv_pos h Hh))
                     (mte_nat_to_R M) real_one
                     (real_eq_refl (mte_nat_to_R M)) (real_inv_pos_correct h Hh)).
        * exact (real_mult_one (mte_nat_to_R M)).
  }
  assert (H5 : real_lt (mte_nat_to_R M) (real_mult (mte_nat_to_R n0) h)).
  { apply (real_lt_eq_lt _ (real_mult (real_const (Z.of_nat n0 # 1)%Q) h)).
    - exact (real_eq_lt_lt (mte_nat_to_R M)
               (real_mult (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)) h)
               (real_mult (real_const (Z.of_nat n0 # 1)%Q) h)
               (real_eq_sym _ _ Einv)
               (real_mult_lt_compat (real_mult (mte_nat_to_R M) (real_inv_pos h Hh))
                  (real_const (Z.of_nat n0 # 1)%Q) h HBlt Hh)).
    - exact (RealSetoid.real_eq_mult_compat (real_const (Z.of_nat n0 # 1)%Q) h
                 (mte_nat_to_R n0) h
                 (real_eq_sym _ _ (mte_nat_const_eq n0)) (real_eq_refl h)).
  }
  assert (Hpow : real_le (real_plus real_one (real_mult (mte_nat_to_R n0) h))
                         (mte_rpow (cauchy_real_exp x) n0)).
  { apply (mte_le_congr_r _ (mte_rpow (real_plus real_one h) n0)).
    - exact (mte_pow_ge h n0 Hh).
    - exact (mte_rpow_ext (real_plus real_one h) (cauchy_real_exp x) n0
               (real_eq_sym _ _ Eexp)).
  }
  assert (Hbase : real_lt (mte_nat_to_R M) (mte_rpow (cauchy_real_exp x) n0)).
  { apply (mte_lt_le_trans (mte_nat_to_R M)
               (real_plus real_one (real_mult (mte_nat_to_R n0) h))).
    - exact (real_lt_trans (mte_nat_to_R M) (real_mult (mte_nat_to_R n0) h)
               (real_plus real_one (real_mult (mte_nat_to_R n0) h)) H5
               (mte_lt_plus_one (real_mult (mte_nat_to_R n0) h))).
    - exact Hpow.
  }
  exists n0. intros n Hn.
  destruct (Nat.eq_dec n n0) as [Heq | Hne].
  - rewrite Heq. exact Hbase.
  - assert (Hgt : (n = n0 + Datatypes.S (n - Datatypes.S n0))%nat).
    { 
      assert (E1 : (n = (n - n0) + n0)%nat)
        by (symmetry; apply Nat.sub_add; exact Hn).
      assert (E2 : Datatypes.S (n - Datatypes.S n0) = (n - n0)%nat).
      { rewrite Nat.sub_succ_r. destruct ((n - n0)%nat) as [| q] eqn:Hq.
        - exfalso.
          assert (Hnn0 : n = n0) by (rewrite E1; reflexivity).
          exact (Hne Hnn0).
        - reflexivity. }
      assert (E3 : (n0 + Datatypes.S (n - Datatypes.S n0))%nat =
                   ((n - n0) + n0)%nat).
      { rewrite (Nat.add_comm n0 (Datatypes.S (n - Datatypes.S n0))),
                E2. reflexivity. }
      exact (eq_trans E1 (eq_sym E3)). }
    rewrite Hgt.
    exact (real_lt_trans (mte_nat_to_R M) (mte_rpow (cauchy_real_exp x) n0)
             (mte_rpow (cauchy_real_exp x)
                (n0 + Datatypes.S (n - Datatypes.S n0)))
             Hbase (mte_rpow_mono_add (cauchy_real_exp x) n0
                      (n - Datatypes.S n0) Hb)).
Qed.

Print Assumptions mte_lt_plus_r.
Print Assumptions mte_lt_plus_one.
Print Assumptions mte_le_congr.
Print Assumptions mte_le_congr_r.
Print Assumptions mte_lt_le_trans.
Print Assumptions mte_le_plus_compat.
Print Assumptions mte_le_mult_compat_r.
Print Assumptions mte_nat_mult_pos.
Print Assumptions mte_nat_to_R_S_pos.
Print Assumptions mte_const_ext.
Print Assumptions mte_const_plus.
Print Assumptions mte_nat_const_eq.
Print Assumptions mte_rpow_pos.
Print Assumptions mte_rpow_step_lt.
Print Assumptions mte_rpow_mono_add.
Print Assumptions mte_rpow_ext.
Print Assumptions mte_pow_ge.
Print Assumptions mte_exp_pow_iter.
Print Assumptions mte_inv_divergence.
Print Assumptions mte_exp_divergence.

(* ---- rate-algebra interface record and the budget-driven return-step theorem, with the geometric-rate instance ---- *)
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import micromega.Lqa.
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
Require Import UpReqIterGeomRate.
Require Import UpReqMixLogB.
Require Import UpTVDoeblin.
Require Import UpReqMixingTime.

Definition mixb_mono (test : nat -> bool) : Prop :=
  forall j j' : nat, (j <= j')%nat -> test j = true -> test j' = true.

Record rap_alg : Type := mk_rap_alg {
  rap_rate   : nat -> Real;
  rap_budget : Real;
  rap_test   : nat -> bool;
  rap_mono   : mixb_mono rap_test;
  rap_pass   : sigT (fun k : nat => rap_test k = true);
  rap_bridge : forall n : nat,
                 rap_test n = true -> real_lt (rap_rate n) rap_budget
}.

Lemma rap_bool_contra : forall b : bool, b = true -> b = false -> False.
Proof.
  intros b H1 H2. rewrite H1 in H2. discriminate H2.
Qed.

Lemma rap_sel_true : forall (test : nat -> bool) (K k r c : nat),
  mixb_mono test -> test 0%nat = false -> test k = true ->
  (forall j : nat, (j < k)%nat -> test j = false) ->
  (1 <= k)%nat -> (k <= K)%nat -> (2 <= K)%nat ->
  mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
           (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  test r = true.
Proof.
  intros test K k r c Hm H0 Htk Hmin H1 HK HK2 Hsel.
  destruct (mixb_sel_scale test K k r c Hm H0 Htk Hmin H1 HK HK2 Hsel)
    as [Hrk _].
  rewrite Hrk. exact Htk.
Qed.

Definition rap_k_select (p : rap_alg) :
  sigT (fun k : nat => real_lt (rap_rate p k) (rap_budget p)).
Proof.
  destruct p as [rate budget test mono pass bridge].
  destruct (test 0%nat) eqn:E0.
  - 
    exact (existT _ 0%nat (bridge 0%nat E0)).
  - 
    destruct pass as [kw Hkw].
    destruct (igr_k_enum test kw) as [kmin|] eqn:Eenum.
    + pose proof (igr_k_enum_sound test kw kmin Eenum) as Hsnd.
      pose proof (igr_k_enum_min test kw kmin Eenum) as Hmin.
      pose proof (mixb_enum_le test kw kmin Eenum) as HminK.
      assert (H1 : (1 <= kmin)%nat).
      { destruct kmin as [| m]. exfalso. congruence. exact (le_n_S 0 m (le_0_n m)). }
      assert (HK : (kmin <= Nat.max kw 2)%nat)
        by (exact (Nat.le_trans kmin kw (Nat.max kw 2) HminK
                    (Nat.le_max_l kw 2))).
      assert (HK2 : (2 <= Nat.max kw 2)%nat) by (apply Nat.le_max_r).
      destruct (mixb_sel test
                  (Datatypes.S (Datatypes.S (Nat.log2 (Nat.max kw 2))))
                  (Datatypes.S (Datatypes.S (Nat.log2 (Nat.max kw 2)))))
        as [r c] eqn:Esel.
      exact (existT _ r
               (bridge r
                  (rap_sel_true test (Nat.max kw 2) kmin r c mono E0 Hsnd
                     Hmin H1 HK HK2 Esel))).
    + 
      exact (False_rect _
               (rap_bool_contra (test kw) Hkw
                  (igr_k_enum_none test kw Eenum kw (Nat.le_refl kw)))).
Defined.

Definition rap_k_select_le (p : rap_alg) :
  sigT (fun k : nat => real_le (rap_rate p k) (rap_budget p)).
Proof.
  destruct (rap_k_select p) as [k Hk].
  exact (existT _ k
           (RealSetoid.real_lt_le_iff_req (rap_rate p k) (rap_budget p)
              (inl Hk))).
Defined.

Corollary rap_k_select_account : forall (p : rap_alg) (kw r c : nat),
  rap_test p 0%nat = false ->
  rap_test p kw = true ->
  mixb_sel (rap_test p)
    (Datatypes.S (Datatypes.S (Nat.log2 (Nat.max kw 2))))
    (Datatypes.S (Datatypes.S (Nat.log2 (Nat.max kw 2)))) = (r, c) ->
  rap_test p r = true /\
  (forall j : nat, (j < r)%nat -> rap_test p j = false) /\
  (c <= 2 * (Nat.log2 (Nat.max kw 2)) + 5)%nat.
Proof.
  intros p kw r c H0 Hkw Esel.
  destruct (igr_k_enum (rap_test p) kw) as [kmin|] eqn:Eenum.
  - pose proof (igr_k_enum_sound (rap_test p) kw kmin Eenum) as Hsnd.
    pose proof (igr_k_enum_min (rap_test p) kw kmin Eenum) as Hmin.
    pose proof (mixb_enum_le (rap_test p) kw kmin Eenum) as HminK.
    assert (H1 : (1 <= kmin)%nat).
    { destruct kmin as [| m].
      - rewrite H0 in Hsnd. discriminate Hsnd.
      - exact (le_n_S 0 m (le_0_n m)). }
    assert (HK : (kmin <= Nat.max kw 2)%nat)
      by (exact (Nat.le_trans kmin kw (Nat.max kw 2) HminK
                  (Nat.le_max_l kw 2))).
    destruct (mixb_sel_scale (rap_test p) (Nat.max kw 2) kmin r c
                (rap_mono p) H0 Hsnd Hmin H1 HK (Nat.le_max_r kw 2) Esel)
      as [Hrk Hcnt].
    rewrite Hrk.
    split; [ exact Hsnd | split; [ exact Hmin | exact Hcnt ] ].
  - exfalso.
    exact (rap_bool_contra (rap_test p kw) Hkw
             (igr_k_enum_none (rap_test p) kw Eenum kw (Nat.le_refl kw))).
Qed.

Local Open Scope Q_scope.

Definition rap_geom_alg (kappa A B : Real) (v : Q)
  (Hk1 : real_lt real_zero kappa)
  (HA : real_le real_zero A)
  (epsK : Q) (HepsK : QltT 0 epsK) (NK : nat)
  (HNK : forall n : nat, NatLe NK n -> QltT epsK (projT1 real_one n - projT1 kappa n))
  (Hvc : real_le A (real_const v))
  (epsB : Q) (HepsB : QltT 0 epsB) (NB : nat)
  (HNB : forall n : nat, NatLe NB n -> QltT epsB (projT1 B n - projT1 real_zero n))
  : rap_alg.
Proof.
  assert (Hk0 : 0 < 1 - mixb_mu epsK)
    by (apply mixb_kappa0_pos; exact (QltT_to_Qlt 0 epsK HepsK)).
  assert (Hk0lt : 1 - mixb_mu epsK < 1)
    by (apply mixb_kappa0_lt_one; exact (QltT_to_Qlt 0 epsK HepsK)).
  assert (Hb0 : 0 < epsB * (1 # 2)).
  { apply (Qmult_lt_0_compat epsB (1 # 2)).
    - exact (QltT_to_Qlt 0 epsB HepsB).
    - exact mixb_q_12_pos. }
  assert (Hv0 : 0 <= v) by exact (mixb_v_nonneg A v HA Hvc).
  assert (Hk0le : real_le kappa (real_const (1 - mixb_mu epsK))).
  { apply (RealSetoid.real_lt_le_iff_req). left.
    exact (mixb_kappa0_bridge kappa epsK NK HepsK HNK). }
  assert (Hc0pos : real_lt real_zero (real_const (1 - mixb_mu epsK)))
    by exact (mixb_qpos_const_lt _ Hk0).
  assert (Hbb : real_lt (real_const (epsB * (1 # 2))) B)
    by exact (mixb_b0_bridge B epsB NB HepsB HNB).
  apply (mk_rap_alg (fun k : nat => real_mult (tv_rpow kappa k) A) B
           (mixb_qtest (1 - mixb_mu epsK) v (epsB * (1 # 2)))).
  - 
    exact (mixb_qtest_mono (1 - mixb_mu epsK) v (epsB * (1 # 2)) Hk0
             (Qlt_le_weak (1 - mixb_mu epsK) 1 Hk0lt) Hv0).
  - 
    pose (wb := ((1 - (1 - mixb_mu epsK)) * (epsB * (1 # 2)))%Q).
    assert (Hwbpos : 0 < wb).
    { pose proof (mixb_mu_pos epsK (QltT_to_Qlt 0 epsK HepsK)) as Hmu.
      unfold wb.
      apply (Qmult_lt_0_compat (1 - (1 - mixb_mu epsK))
               (epsB * (1 # 2))); [ lra | exact Hb0 ]. }
    assert (Hwbne : ~ (wb == 0)).
    { intro He. apply (Qlt_not_eq 0 wb Hwbpos). apply mixb_qeq_sym.
      exact He. }
    destruct (real_arch (real_const (v * Qinv wb))) as [nA Hpair].
    destruct Hpair as [Hnge2 Harchlt].
    assert (Hqarch : Qlt (v * Qinv wb) (Z.of_nat nA # 1))
      by exact (mixb_const_lt_to_Qlt _ _ Harchlt).
    assert (Hwin : Qle v ((Z.of_nat nA # 1) * wb)).
    { apply Qlt_le_weak.
      apply (Qle_lt_trans v ((v * Qinv wb) * wb)
               ((Z.of_nat nA # 1) * wb)).
      - apply QleT'_to_Qle.
        apply qeq_le.
        apply qeq_imp_qeqT.
        apply mixb_qeq_sym.
        exact (mixb_qmul_inv_cancel v wb Hwbpos).
      - exact (Qmult_lt_compat_r (v * Qinv wb) (Z.of_nat nA # 1) wb
                 Hwbpos Hqarch). }
    assert (HpassnA : mixb_qtest (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA
                      = true).
    { apply (mixb_window_test_true (1 - mixb_mu epsK) v (epsB * (1 # 2))
               nA Hk0 Hk0lt Hv0 Hb0);
         [ apply NatLe_drop in Hnge2; lia | exact Hwin ]. }
    exact (existT _ nA HpassnA).
  - 
    intros n Hn.
    exact (mixb_real_chain kappa A B (1 - mixb_mu epsK) v (epsB * (1 # 2))
             n Hk1 Hk0le Hc0pos HA Hvc Hbb Hn).
Defined.

Corollary rap_geom_k_select : forall (kappa A B : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero A -> real_lt real_zero B ->
  sigT (fun v : Q => real_le A (real_const v)) ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) A) B).
Proof.
  intros kappa A B Hk1 Hk2 HA Hb Htv.
  destruct Hk2 as [epsK [HepsK [NK HNK]]].
  destruct Hb as [epsB [HepsB [NB HNB]]].
  destruct Htv as [v Hvc].
  exact (rap_k_select
           (rap_geom_alg kappa A B v Hk1 HA epsK HepsK NK HNK Hvc
              epsB HepsB NB HNB)).
Defined.

Theorem rap_geom_rate_dec : forall (kappa A : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero A ->
  forall (n : nat),
  real_le (real_mult (tv_rpow kappa (Datatypes.S n)) A)
          (real_mult (tv_rpow kappa n) A).
Proof.
  intros kappa A Hk1 Hk2 HA n.
  assert (Hk2le : real_le kappa real_one).
  { exact (RealSetoid.real_lt_le_iff_req kappa real_one (inl Hk2)). }
  assert (Hnn : real_le real_zero (tv_rpow kappa n)).
  { exact (mix_rpow_nonneg kappa n
             (RealSetoid.real_lt_le_iff_req real_zero kappa (inl Hk1))). }
  assert (Hstep : real_le (real_mult kappa (tv_rpow kappa n))
                          (real_mult real_one (tv_rpow kappa n)))
    by (exact (real_le_mult_compat_weak kappa real_one (tv_rpow kappa n)
                 Hnn Hk2le)).
  apply (real_le_trans _ (real_mult (real_mult real_one (tv_rpow kappa n)) A)
                        (real_mult (tv_rpow kappa n) A)).
  - apply (real_le_trans _ (real_mult (real_mult kappa (tv_rpow kappa n)) A)).
    + apply (RealSetoid.real_eq_le).
      exact (real_eq_refl (real_mult (real_mult kappa (tv_rpow kappa n)) A)).
    + exact (real_le_mult_compat_weak
               (real_mult kappa (tv_rpow kappa n))
               (real_mult real_one (tv_rpow kappa n)) A HA Hstep).
  - apply (RealSetoid.real_eq_le).
    exact (RealSetoid.real_eq_mult_compat
             (real_mult real_one (tv_rpow kappa n)) A
             (tv_rpow kappa n) A
             (mix_mult_one_l (tv_rpow kappa n)) (real_eq_refl A)).
Qed.

Print Assumptions rap_sel_true.
Print Assumptions rap_k_select.
Print Assumptions rap_k_select_le.
Print Assumptions rap_k_select_account.
Print Assumptions rap_geom_alg.
Print Assumptions rap_geom_k_select.
Print Assumptions rap_geom_rate_dec.

(* ---- abstract slack combination theorem: budget halving joins the geometric half and the linear half ---- *)
From Stdlib Require Import List.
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
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import UpReqConcFin2.
Require Import UpReqMixingTime.
Import RealInterfaceEnhancedMod.

Lemma slm_pow_mult_nonneg : forall (kappa A : Real),
  le zero kappa -> le kappa one -> le zero A ->
  forall (n : nat), le zero (mult (req_r_pow kappa n) A).
Proof.
  intros kappa A Hk0 Hk1 HA n.
  induction n as [| m IH].
  - exact (le_id_r zero A (mult (req_r_pow kappa 0%nat) A)
             (req_sym _ _ (cf2_mult_one_l A)) HA).
  - assert (Hmid : le (mult kappa (mult (req_r_pow kappa m) A))
                      (mult (req_r_pow kappa m) A))
      by (exact (cf2_le_mult_one kappa (mult (req_r_pow kappa m) A) IH Hk1)).
    assert (Hz : le zero (mult kappa (mult (req_r_pow kappa m) A)))
      by (exact (le_id_l zero (mult zero (mult (req_r_pow kappa m) A))
                   (mult kappa (mult (req_r_pow kappa m) A))
                   (req_sym _ _
                      (req_trans (mult zero (mult (req_r_pow kappa m) A))
                                 (mult (mult (req_r_pow kappa m) A) zero)
                                 zero
                                 (mult_comm zero
                                    (mult (req_r_pow kappa m) A))
                                 (mult_zero (mult (req_r_pow kappa m) A))))
                   (le_mult_compat_weak zero kappa
                      (mult (req_r_pow kappa m) A) IH Hk0))).
    exact (le_id_r zero (mult kappa (mult (req_r_pow kappa m) A))
             (mult (mult kappa (req_r_pow kappa m)) A)
             (mult_assoc kappa (req_r_pow kappa m) A) Hz).
Defined.

Lemma slm_rpow_tvpow : forall (kappa : Real) (n : nat),
  req (req_r_pow kappa n) (tv_rpow kappa n).
Proof.
  intros kappa n.
  induction n as [| m IH].
  - exact (req_refl (tv_rpow kappa 0%nat)).
  - exact (req_mult_compat kappa kappa (req_r_pow kappa m)
             (tv_rpow kappa m) (req_refl kappa) IH).
Defined.

Theorem slm_slack_select : forall (rate : nat -> Real) (kappa A budget : Real),
  lt zero kappa -> lt kappa one ->
  le zero A -> lt zero budget ->
  (forall (n : nat) (eps : Real), lt zero eps ->
     le (rate n) (plus (mult (req_r_pow kappa n) A)
                       (mult (reqd_nat_to_R n) eps))) ->
  sigT (fun k : nat => lt (rate (Datatypes.S k)) budget).
Proof.
  intros rate kappa A budget Hk1 Hk2 HA Hbudget Hsl.
  assert (Hk0 : le zero kappa)
    by (exact (lt_le_iff zero kappa (inl Hk1))).
  assert (Hk2le : le kappa one)
    by (exact (lt_le_iff kappa one (inl Hk2))).
  assert (Hinv2pos : lt zero cf2_inv_two)
    by (exact (inv_pos_pos (plus one one) req_two_pos)).
  assert (HX0 : lt zero (mult cf2_inv_two budget))
    by (exact (mult_positive cf2_inv_two budget Hinv2pos Hbudget)).
  assert (HY0 : lt zero (mult cf2_inv_two (mult cf2_inv_two budget)))
    by (exact (mult_positive cf2_inv_two (mult cf2_inv_two budget)
                Hinv2pos HX0)).
  
  destruct (mix_k_select kappa A (mult cf2_inv_two budget) Hk1 Hk2 HA HX0)
    as [kg Hkg].
  
  assert (HkgI : lt (mult (req_r_pow kappa kg) A)
                    (mult cf2_inv_two budget)).
  { exact (req_lt_compat (mult (tv_rpow kappa kg) A)
             (mult (req_r_pow kappa kg) A)
             (mult cf2_inv_two budget) (mult cf2_inv_two budget)
             (req_mult_compat (tv_rpow kappa kg) (req_r_pow kappa kg) A A
                (req_sym _ _ (slm_rpow_tvpow kappa kg)) (req_refl A))
             (req_refl (mult cf2_inv_two budget))
             Hkg). }
  
  assert (Hshr : le (mult (req_r_pow kappa (Datatypes.S kg)) A)
                    (mult (req_r_pow kappa kg) A)).
  { exact (le_id_l (mult (mult kappa (req_r_pow kappa kg)) A)
             (mult kappa (mult (req_r_pow kappa kg) A))
             (mult (req_r_pow kappa kg) A)
             (req_sym _ _ (mult_assoc kappa (req_r_pow kappa kg) A))
             (cf2_le_mult_one kappa (mult (req_r_pow kappa kg) A)
                (slm_pow_mult_nonneg kappa A Hk0 Hk2le HA kg) Hk2le)). }
  assert (Hgeolt : lt (mult (req_r_pow kappa (Datatypes.S kg)) A)
                      (mult cf2_inv_two budget))
    by (exact (le_lt_trans _ _ _ Hshr HkgI)).
  
  assert (Heps : lt zero (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                          (reqd_nat_to_R_pos kg))
                               (mult cf2_inv_two (mult cf2_inv_two budget))))
    by (exact (mult_positive (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                       (reqd_nat_to_R_pos kg))
                             (mult cf2_inv_two (mult cf2_inv_two budget))
                             (inv_pos_pos (reqd_nat_to_R (Datatypes.S kg))
                                          (reqd_nat_to_R_pos kg))
                             HY0)).
  assert (Hiter : le (rate (Datatypes.S kg))
                    (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                          (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (le_id_r (rate (Datatypes.S kg))
             (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                   (mult (reqd_nat_to_R (Datatypes.S kg))
                      (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                     (reqd_nat_to_R_pos kg))
                            (mult cf2_inv_two (mult cf2_inv_two budget)))))
             (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (req_plus_compat
                (mult (req_r_pow kappa (Datatypes.S kg)) A)
                (mult (req_r_pow kappa (Datatypes.S kg)) A)
                (mult (reqd_nat_to_R (Datatypes.S kg))
                   (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                  (reqd_nat_to_R_pos kg))
                         (mult cf2_inv_two (mult cf2_inv_two budget))))
                (mult cf2_inv_two (mult cf2_inv_two budget))
                (req_refl (mult (req_r_pow kappa (Datatypes.S kg)) A))
                (cf2_inv_cancel (mult cf2_inv_two (mult cf2_inv_two budget))
                   kg))
             (Hsl (Datatypes.S kg) _ Heps)). }
  
  assert (HYX : lt (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult cf2_inv_two budget)).
  { exact (lt_id_r (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult one (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (cf2_mult_one_l (mult cf2_inv_two budget))
             (lt_mult_compat cf2_inv_two one (mult cf2_inv_two budget)
                HX0 cf2_inv2_lt_one)). }
  assert (Hcomb : lt (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                           (mult cf2_inv_two (mult cf2_inv_two budget)))
                     (plus (mult cf2_inv_two budget)
                           (mult cf2_inv_two budget))).
  { exact (cf2_lt_plus_compat_lt_le
             (mult (req_r_pow kappa (Datatypes.S kg)) A)
             (mult cf2_inv_two budget)
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             Hgeolt (lt_le_iff (mult cf2_inv_two (mult cf2_inv_two budget))
                        (mult cf2_inv_two budget) (inl HYX))). }
  exact (existT (fun k : nat => lt (rate (Datatypes.S k)) budget)
           kg
           (le_lt_trans (rate (Datatypes.S kg))
              (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                    (mult cf2_inv_two (mult cf2_inv_two budget)))
              budget Hiter
              (lt_id_r (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                             (mult cf2_inv_two (mult cf2_inv_two budget)))
                       (plus (mult cf2_inv_two budget)
                             (mult cf2_inv_two budget))
                       budget (cf2_two_inv_budget budget) Hcomb))).
Defined.

Corollary slm_slack_select_le :
  forall (rate : nat -> Real) (kappa A budget : Real),
  lt zero kappa -> lt kappa one ->
  le zero A -> lt zero budget ->
  (forall (n : nat) (eps : Real), lt zero eps ->
     le (rate n) (plus (mult (req_r_pow kappa n) A)
                       (mult (reqd_nat_to_R n) eps))) ->
  sigT (fun k : nat => le (rate (Datatypes.S k)) budget).
Proof.
  intros rate kappa A budget Hk1 Hk2 HA Hbudget Hsl.
  destruct (slm_slack_select rate kappa A budget Hk1 Hk2 HA Hbudget Hsl)
    as [k Hk].
  exact (existT (fun k : nat => le (rate (Datatypes.S k)) budget) k
           (lt_le_iff (rate (Datatypes.S k)) budget (inl Hk))).
Defined.

Lemma slm_omd_lt_one : lt cf2_omd one.
Proof.
  exact (lt_id_r cf2_omd (plus cf2_omd cf2_delta_star) one           (req_trans (plus cf2_omd cf2_delta_star)                      (plus cf2_delta_star cf2_omd) one                      (plus_comm cf2_omd cf2_delta_star)                      cf2_aux_ds_omd)           (igr_lt_plus_r cf2_omd cf2_delta_star cf2_ds_pos)).
Defined.

Theorem slm_cf2_mixing_full : forall budget : Real,
  lt zero budget ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget Hbudget.
  destruct (slm_slack_select
              (fun n : nat => cf2_tv (cf2_titer n cf2_mu0)
                                     (cf2_titer n cf2_nu0))
              cf2_omd (cf2_tv cf2_mu0 cf2_nu0) budget
              cf2_omd_pos slm_omd_lt_one cf2_tv_nonneg Hbudget
              cf2_tv_iter_mu0) as [k Hk].
  exact (existT (fun k : nat =>
            lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget)
           (Datatypes.S k) Hk).
Defined.

Corollary slm_cf2_le_of_full : forall (budget : Real) (k0 : nat),
  lt zero budget ->
  le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 Hbudget Hgeo.
  exact (slm_cf2_mixing_full budget Hbudget).
Defined.

Print Assumptions slm_pow_mult_nonneg.
Print Assumptions slm_slack_select.
Print Assumptions slm_slack_select_le.
Print Assumptions slm_omd_lt_one.
Print Assumptions slm_cf2_mixing_full.
Print Assumptions slm_cf2_le_of_full.

(* ---- Q-layer Bernoulli power lower bound and the Doeblin-bound unboundedness theorem ---- *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import UpReqMixLogE.
From Stdlib Require Import QArith.QArith QArith.Qminmax ZArith.ZArith
               Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import micromega.Lqa.

Local Open Scope Q_scope.

Fixpoint mqd_pow (w : Q) (k : nat) : Q :=
  match k with
  | O => 1
  | Datatypes.S m => w * mqd_pow w m
  end.

Definition mqd_invSN (n : nat) : Q := (1 # Pos.of_nat (Datatypes.S n))%Q.

Lemma mqd_znat_le_posS : forall n : nat,
  (Z.of_nat n <= Z.pos (Pos.of_nat (Datatypes.S n)))%Z.
Proof.
  intro n. induction n as [| m IH].
  - change (Z.of_nat 0) with 0%Z.
    apply Z.lt_le_incl. apply Pos2Z.pos_is_pos.
  - rewrite Nat2Z.inj_succ.
    replace (Z.pos (Pos.of_nat (Datatypes.S (Datatypes.S m))))
      with (Z.pos (Pos.succ (Pos.of_nat (Datatypes.S m)))) by reflexivity.
    rewrite Pos2Z.inj_succ. lia.
Qed.

Lemma mqd_invSN_pos : forall n : nat, Qlt 0 (mqd_invSN n).
Proof.
  intro n. unfold mqd_invSN, Qlt. cbn [Qnum Qden].
  
  
  
  rewrite Z.mul_0_l, Z.mul_1_l.
  exact (Pos2Z.is_pos 1%positive).
Qed.

Lemma mqd_invSN_le1 : forall n : nat, Qle (mqd_invSN n) 1.
Proof.
  intro n. unfold mqd_invSN, Qle. cbn [Qnum Qden].
  
  
  
  rewrite !Z.mul_1_l.
  apply (proj2 (Z.le_succ_l 0 (Z.pos (Pos.of_nat (Datatypes.S n))))).
  apply Pos2Z.is_pos.
Qed.

Lemma mqd_kQ_inv_le : forall n : nat,
  Qle (mixe_qofnat n * mqd_invSN n) 1.
Proof.
  intro n. unfold mqd_invSN, Qle, Qmult, mixe_qofnat. cbn [Qnum Qden].
  rewrite Pos.mul_1_l.
  
  
  
  rewrite !Z.mul_1_r, Z.mul_1_l.
  exact (mqd_znat_le_posS n).
Qed.

Lemma mqd_bernoulli_lower : forall (x : Q) (n : nat),
  Qle 0 x -> Qle x 1 ->
  Qle (1 - mixe_qofnat n * x) (mqd_pow (1 - x) n).
Proof.
  intros x n Hx0 Hx1.
  assert (Hmx : Qle 0 (1 - x)) by exact (QleT'_to_Qle _ _ (mixe_sub_nonneg x Hx1)).
  induction n as [| n IH].
  - apply QleT'_to_Qle.
    apply (mixe_qle_eq_l (1 - mixe_qofnat 0 * x) 1 1).
    + change (mixe_qofnat 0) with 0%Q. ring.
    + apply Qle_refl.
  - cbn [mqd_pow].
    assert (Hk0 : Qle 0 (mixe_qofnat n)) by exact (QleT'_to_Qle _ _ (mixe_qofnat_nonneg n)).
    assert (Hxx : Qle 0 (mixe_qofnat n * x * x))
      by exact (QleT'_to_Qle _ _
            (mixe_qmult_nonneg (mixe_qofnat n * x) x
               (QleT'_to_Qle _ _
                  (mixe_qmult_nonneg (mixe_qofnat n) x Hk0 Hx0))
               Hx0)).
    
    assert (Hstep1 : Qle (1 - (1 + mixe_qofnat n) * x)
                         ((1 - (1 + mixe_qofnat n) * x)
                            + mixe_qofnat n * x * x))
      by lra.
    assert (Hstep2 : ((1 - (1 + mixe_qofnat n) * x)
                        + mixe_qofnat n * x * x)
                     == ((1 - x) * (1 - mixe_qofnat n * x))) by ring.
    assert (HBD : Qle (1 - (1 + mixe_qofnat n) * x)
                      ((1 - x) * (1 - mixe_qofnat n * x)))
      by exact (QleT'_to_Qle _ _ (mixe_qle_eq_r _ _ _ Hstep1 Hstep2)).
    assert (Hstep3 : Qle ((1 - x) * (1 - mixe_qofnat n * x))
                          ((1 - x) * mqd_pow (1 - x) n))
      by exact (QleT'_to_Qle _ _
            (mixe_qmult_le_l (1 - x) (1 - mixe_qofnat n * x)
               (mqd_pow (1 - x) n) Hmx IH)).
    apply QleT'_to_Qle.
    apply (mixe_qle_eq_l (1 - mixe_qofnat (Datatypes.S n) * x)
             (1 - (1 + mixe_qofnat n) * x)
             ((1 - x) * mqd_pow (1 - x) n)).
    + rewrite (mixe_qofnat_S n). ring.
    + exact (Qle_trans _ _ _ HBD Hstep3).
Qed.

Lemma mqd_bernoulli_lowerT : forall (x : Q) (n : nat),
  QleT' 0 x -> QleT' x 1 ->
  QleT' (1 - mixe_qofnat n * x) (mqd_pow (1 - x) n).
Proof.
  intros x n Hx0 Hx1. apply Qle_to_QleT'.
  exact (mqd_bernoulli_lower x n
           (QleT'_to_Qle 0 x Hx0) (QleT'_to_Qle x 1 Hx1)).
Qed.

Lemma mqd_bern_complement : forall (w : Q) (k : nat),
  QleT' 0 w -> QleT' w 1 ->
  QleT' (mixe_qpow (1 - w) k * (1 + mixe_qofnat k * w)) 1.
Proof.
  intros w k Hw0 Hw1.
  exact (mixe_bern_sharp w k
           (QleT'_to_Qle 0 w Hw0) (QleT'_to_Qle w 1 Hw1)).
Qed.

Lemma mqd_shrink_key : forall (N : nat) (lo r : Q),
  Qlt 0 lo -> Qlt lo 1 -> Qlt 0 (1 - r) ->
  Qle lo ((1 - r) * mqd_invSN N) ->
  Qlt (mixe_qofnat N * (lo * lo)) (1 - r).
Proof.
  intros N lo r Hlo Hlo1 Hrp Hle.
  assert (Hlp : Qle 0 lo) by exact (Qlt_le_weak 0 lo Hlo).
  assert (Hu : Qlt 0 ((1 - r) * mqd_invSN N)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l 0 (0 * mqd_invSN N) ((1 - r) * mqd_invSN N)).
    - ring.
    - exact (Qmult_lt_compat_r 0 (1 - r) (mqd_invSN N)
               (mqd_invSN_pos N) Hrp). }
  assert (Hs1 : Qle (lo * lo) (lo * ((1 - r) * mqd_invSN N)))
    by exact (QleT'_to_Qle _ _
            (mixe_qmult_le_l lo lo ((1 - r) * mqd_invSN N) Hlp Hle)).
  assert (Hs2 : Qlt (lo * ((1 - r) * mqd_invSN N))
                    ((1 - r) * mqd_invSN N)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_r (1 * ((1 - r) * mqd_invSN N))
             ((1 - r) * mqd_invSN N) (lo * ((1 - r) * mqd_invSN N))).
    - ring.
    - exact (Qmult_lt_compat_r lo 1 ((1 - r) * mqd_invSN N) Hu Hlo1). }
  assert (Hs3 : Qlt (lo * lo) ((1 - r) * mqd_invSN N))
    by exact (Qle_lt_trans _ _ _ Hs1 Hs2).
  destruct N as [| m].
  - apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l (mixe_qofnat 0 * (lo * lo)) 0 (1 - r)).
    + change (mixe_qofnat 0) with 0%Q. ring.
    + exact Hrp.
  - assert (HkQpos : Qlt 0 (mixe_qofnat (Datatypes.S m))).
    { pose proof (QleT'_to_Qle _ _ (mixe_qofnat_nonneg m)) as Hmn.
      apply QltT_to_Qlt.
    apply (mixe_qlt_eq_r (1 + mixe_qofnat m)
               (mixe_qofnat (Datatypes.S m)) 0).
      - exact (Qeq_sym (mixe_qofnat (Datatypes.S m))
                 (1 + mixe_qofnat m) (mixe_qofnat_S m)).
      - lra. }
    assert (Hs4 : Qle (mixe_qofnat (Datatypes.S m)
                         * ((1 - r) * mqd_invSN (Datatypes.S m)))
                      (1 - r)).
    { apply QleT'_to_Qle.
      apply (mixe_qle_eq_l
               (mixe_qofnat (Datatypes.S m)
                  * ((1 - r) * mqd_invSN (Datatypes.S m)))
               (mixe_qofnat (Datatypes.S m)
                  * mqd_invSN (Datatypes.S m) * (1 - r))
               (1 - r)).
      - ring.
      - apply QleT'_to_Qle.
        apply (mixe_qle_eq_r
                 (mixe_qofnat (Datatypes.S m)
                    * mqd_invSN (Datatypes.S m) * (1 - r))
                 (1 * (1 - r)) (1 - r)).
        + exact (Qmult_le_compat_r (mixe_qofnat (Datatypes.S m)
                        * mqd_invSN (Datatypes.S m)) 1 (1 - r)
                        (mqd_kQ_inv_le (Datatypes.S m))
                        (Qlt_le_weak 0 (1 - r) Hrp)).
        + ring. }
    assert (Hs5 : Qlt (mixe_qofnat (Datatypes.S m) * (lo * lo))
                      (mixe_qofnat (Datatypes.S m)
                         * ((1 - r) * mqd_invSN (Datatypes.S m)))).
    { apply QltT_to_Qlt.
      apply (mixe_qlt_eq_l
               (mixe_qofnat (Datatypes.S m) * (lo * lo))
               ((lo * lo) * mixe_qofnat (Datatypes.S m))
               (mixe_qofnat (Datatypes.S m)
                  * ((1 - r) * mqd_invSN (Datatypes.S m)))).
      - ring.
      - apply QltT_to_Qlt.
        apply (mixe_qlt_eq_r
                 (((1 - r) * mqd_invSN (Datatypes.S m))
                    * mixe_qofnat (Datatypes.S m))
                 (mixe_qofnat (Datatypes.S m)
                    * ((1 - r) * mqd_invSN (Datatypes.S m)))
                 ((lo * lo) * mixe_qofnat (Datatypes.S m))).
        + ring.
        + exact (Qmult_lt_compat_r (lo * lo)
                   ((1 - r) * mqd_invSN (Datatypes.S m))
                   (mixe_qofnat (Datatypes.S m)) HkQpos Hs3). }
    exact (Qlt_le_trans _ _ _ Hs5 Hs4).
Qed.

Lemma mqd_witness_bounds : forall (N : nat) (lo0 r : Q),
  Qlt 0 lo0 -> Qlt 0 r -> Qlt r 1 ->
  Qlt 0 (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
  /\ Qlt (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) lo0
  /\ Qlt (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1.
Proof.
  intros N lo0 r Hlo0 Hr0 Hr1.
  assert (Hrp : Qlt 0 (1 - r)) by lra.
  assert (Hhalf : Qlt 0 (1 # 2)%Q) by lra.
  assert (Hr1l : Qlt (1 - r) 1) by lra.
  assert (Ha : Qlt 0 (lo0 * (1 # 2)%Q)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l 0 (0 * (1 # 2)%Q) (lo0 * (1 # 2)%Q)).
    - ring.
    - exact (Qmult_lt_compat_r 0 lo0 (1 # 2)%Q Hhalf Hlo0). }
  assert (Hu : Qlt 0 ((1 - r) * mqd_invSN N)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l 0 (0 * mqd_invSN N) ((1 - r) * mqd_invSN N)).
    - ring.
    - exact (Qmult_lt_compat_r 0 (1 - r) (mqd_invSN N)
               (mqd_invSN_pos N) Hrp). }
  split; [exact (Q.min_glb_lt _ _ _ Ha Hu) | split].
  - assert (Hminle : Qle (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                         (lo0 * (1 # 2)%Q))
      by exact (Q.le_min_l (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)).
    assert (Halo : Qlt (lo0 * (1 # 2)%Q) lo0).
    { apply QltT_to_Qlt.
      apply (mixe_qlt_eq_l (lo0 * (1 # 2)%Q) ((1 # 2)%Q * lo0) lo0).
      - ring.
      - apply QltT_to_Qlt.
        apply (mixe_qlt_eq_r (1 * lo0) lo0 ((1 # 2)%Q * lo0)).
        + ring.
        + exact (Qmult_lt_compat_r (1 # 2)%Q 1 lo0 Hlo0 Hhalf). }
    exact (Qle_lt_trans _ _ _ Hminle Halo).
  - assert (Hminle : Qle (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                         ((1 - r) * mqd_invSN N))
      by exact (Q.le_min_r (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)).
    assert (Hule : Qle ((1 - r) * mqd_invSN N) (1 - r)).
    { apply QleT'_to_Qle.
      apply (mixe_qle_eq_l ((1 - r) * mqd_invSN N)
               (mqd_invSN N * (1 - r)) (1 - r)).
      - ring.
      - apply QleT'_to_Qle.
        apply (mixe_qle_eq_r (mqd_invSN N * (1 - r)) (1 * (1 - r)) (1 - r)).
        + exact (Qmult_le_compat_r (mqd_invSN N) 1 (1 - r)
                    (mqd_invSN_le1 N) (Qlt_le_weak 0 (1 - r) Hrp)).
        + ring. }
    exact (Qle_lt_trans _ _ _ (Qle_trans _ _ _ Hminle Hule) Hr1l).
Qed.

Theorem mqd_q_doeblin_bound_unbounded :
  forall (N : nat) (lo0 r : Q),
    QltT 0 lo0 -> QltT 0 r -> QltT r 1 ->
    sigT (fun lo : Q =>
      And (QltT 0 lo)
        (And (QltT lo lo0)
           (QltT r (mqd_pow (1 - lo * lo) N)))).
Proof.
  intros N lo0 r Hlo0T Hr0T Hr1T.
  assert (Hlo0 : Qlt 0 lo0) by exact (QltT_to_Qlt 0 lo0 Hlo0T).
  assert (Hr0 : Qlt 0 r) by exact (QltT_to_Qlt 0 r Hr0T).
  assert (Hr1 : Qlt r 1) by exact (QltT_to_Qlt r 1 Hr1T).
  refine (existT (fun lo : Q =>
             And (QltT 0 lo)
               (And (QltT lo lo0)
                  (QltT r (mqd_pow (1 - lo * lo) N))))
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) _).
  destruct (mqd_witness_bounds N lo0 r Hlo0 Hr0 Hr1) as [W1 [W2 W3]].
  
  assert (Hshr : Qlt (mixe_qofnat N *
                       (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                        Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)))
                  (1 - r)).
  { apply (mqd_shrink_key N
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) r).
    - exact W1.
    - exact W3.
    - lra.
    - exact (Q.le_min_r (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)). }
  
  assert (Hx0 : Qle 0 (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                            Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))).
  { exact (QleT'_to_Qle _ _
             (mixe_qmult_nonneg (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                (Qlt_le_weak 0 _ W1) (Qlt_le_weak 0 _ W1))). }
  assert (Hx1 : Qle (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                      Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1).
  { apply (Qle_trans
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
              Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1).
    - apply QleT'_to_Qle.
      apply (mixe_qle_eq_r
               (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
               (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) * 1)
               (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))).
      + exact (QleT'_to_Qle _ _
                 (mixe_qmult_le_l
                    (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                    (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1
                    (Qlt_le_weak 0 _ W1) (Qlt_le_weak _ 1 W3))).
      + ring.
    - exact (Qlt_le_weak _ 1 W3). }
  pose proof (mqd_bernoulli_lower
                (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                 Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) N
                Hx0 Hx1) as HB.
  assert (HK : Qlt r (mqd_pow
                (1 - Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                        Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) N)).
  { apply (Qlt_le_trans r
             (1 - mixe_qofnat N *
                (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                 Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)))
             (mqd_pow
                (1 - Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                        Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) N)).
    - lra.
    - exact HB. }
  split; [exact (Qlt_to_QltT 0 _ W1) | split].
  - exact (Qlt_to_QltT _ lo0 W2).
  - exact (Qlt_to_QltT r _ HK).
Defined.

Print Assumptions mqd_pow.
Print Assumptions mqd_invSN.
Print Assumptions mqd_znat_le_posS.
Print Assumptions mqd_invSN_pos.
Print Assumptions mqd_invSN_le1.
Print Assumptions mqd_kQ_inv_le.
Print Assumptions mqd_bernoulli_lower.
Print Assumptions mqd_bernoulli_lowerT.
Print Assumptions mqd_bern_complement.
Print Assumptions mqd_shrink_key.
Print Assumptions mqd_witness_bounds.
Print Assumptions mqd_q_doeblin_bound_unbounded.

(* ---- sign extraction from off-zero certificates, per-station decision under rLPO, and the minimal-selector inhabiting and equivalence faces ---- *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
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
Require Import UpTVDoeblin.
Require Import UpReqLpoEquiv.
Require Import UpReqMixingTime.
Require Import UpAblLogWall.
Require Import UpAblLogWallEq.

Local Open Scope Q_scope.

Lemma lgwd_q_half_pos : Qlt 0 (1#2).
Proof.
  exact (proj2 (Qlt_alt 0 (1#2)) (@eq_refl comparison Lt)).
Qed.

Lemma lgwd_sign_of_apart : forall x : Real,
  sigT (fun c : Q =>
    And (QltT 0 c)
        (sigT (fun N : nat => forall n : nat, NatLe N n ->
          QltT c (Qabs (projT1 x n))))) ->
  Or (real_lt real_zero x) (real_lt x real_zero).
Proof.
  intros x Hap.
  destruct Hap as [c [Hc0T [Nc HNc]]].
  assert (Hc0 : Qlt 0 c) by (apply QltT_to_Qlt; exact Hc0T).
  assert (Hc2T : QltT 0 (c * (1#2))).
  { apply Qlt_to_QltT.
    assert (Hm : 0 * (1#2) < c * (1#2))
      by (apply Qmult_lt_compat_r; [exact lgwd_q_half_pos | exact Hc0]).
    rewrite Qmult_0_l in Hm. exact Hm. }
  destruct x as [u Hu].
  destruct (Hu (c * (1#2)) Hc2T) as [M HM].
  assert (HNcP : NatLe Nc (Nat.max Nc M)) by (apply NatLe_lift; lia).
  assert (HMP : NatLe M (Nat.max Nc M)) by (apply NatLe_lift; lia).
  specialize (HNc (Nat.max Nc M) HNcP).
  apply QltT_to_Qlt in HNc.
  
  destruct (Qlt_le_dec 0 (u (Nat.max Nc M))) as [Hp | Hn].
  - 
    apply inl. unfold real_lt. exists (c * (1#2)). split.
    + exact Hc2T.
    + exists (Nat.max Nc M). intros n HnPM.
      assert (HMn : NatLe M n).
      { apply NatLe_lift. apply Nat.le_trans with (Nat.max Nc M).
        - exact (NatLe_drop M (Nat.max Nc M) HMP).
        - exact (NatLe_drop (Nat.max Nc M) n HnPM). }
      specialize (HM n (Nat.max Nc M) HMn HMP).
      apply QltT_to_Qlt in HM.
      assert (HuP : u (Nat.max Nc M) == Qabs (u (Nat.max Nc M))).
      { symmetry. apply Qabs_pos. apply Qlt_le_weak. exact Hp. }
      assert (HcP : c < u (Nat.max Nc M)) by (rewrite HuP; exact HNc).
      apply Qlt_to_QltT.
      assert (Hz0 : projT1 real_zero n == 0) by reflexivity.
      rewrite Hz0.
      assert (Hm1 : u n - 0 == u n) by ring.
      rewrite Hm1.
      
      assert (Hneg1 : u (Nat.max Nc M) - u n == - (u n - u (Nat.max Nc M))) by ring.
      assert (H1 : u (Nat.max Nc M) - u n < c * (1#2)).
      { rewrite Hneg1.
        apply (Qle_lt_trans (- (u n - u (Nat.max Nc M)))
                (Qabs (u n - u (Nat.max Nc M))) (c * (1#2))).
        - rewrite <- (Qabs_opp (u n - u (Nat.max Nc M))).
          apply QleT'_to_Qle. apply lgwe_q_le_abs.
        - exact HM. }
      
      assert (H2 : c * (1#2) + (u (Nat.max Nc M) - u n) < c).
      { assert (Ht : c * (1#2) + (u (Nat.max Nc M) - u n)
                     < c * (1#2) + c * (1#2))
          by (apply (proj2 (Qplus_lt_r (u (Nat.max Nc M) - u n)
                              (c * (1#2)) (c * (1#2)))); exact H1).
        assert (Hr : c * (1#2) + c * (1#2) == c) by ring.
        rewrite Hr in Ht. exact Ht. }
      assert (H4 : c * (1#2) + (u (Nat.max Nc M) - u n) < u (Nat.max Nc M)).
      { apply (Qlt_trans _ c _ H2 HcP). }
      apply (proj1 (Qplus_lt_r (c * (1#2)) (u n) (u (Nat.max Nc M) - u n))).
      assert (H5 : (u (Nat.max Nc M) - u n) + u n == u (Nat.max Nc M)) by ring.
      rewrite H5.
      assert (H6 : (u (Nat.max Nc M) - u n) + c * (1#2)
                   == c * (1#2) + (u (Nat.max Nc M) - u n)) by ring.
      rewrite H6. exact H4.
  - 
    apply inr. unfold real_lt. exists (c * (1#2)). split.
    + exact Hc2T.
    + exists (Nat.max Nc M). intros n HnPM.
      assert (HMn : NatLe M n).
      { apply NatLe_lift. apply Nat.le_trans with (Nat.max Nc M).
        - exact (NatLe_drop M (Nat.max Nc M) HMP).
        - exact (NatLe_drop (Nat.max Nc M) n HnPM). }
      specialize (HM n (Nat.max Nc M) HMn HMP).
      apply QltT_to_Qlt in HM.
      apply Qlt_to_QltT.
      assert (HabsP : Qabs (u (Nat.max Nc M)) == - u (Nat.max Nc M))
        by (apply qeqT_imp_qeq; apply q_abs_neg_eq; exact Hn).
      rewrite HabsP in HNc.
      
      assert (HuPn : u (Nat.max Nc M) < - c).
      { apply (proj1 (Qplus_lt_r (u (Nat.max Nc M)) (- c) c)).
        assert (Hr1 : c + - c == 0) by ring.
        rewrite Hr1.
        assert (Ht : u (Nat.max Nc M) + c < u (Nat.max Nc M) + - u (Nat.max Nc M))
          by (apply (proj2 (Qplus_lt_r c (- u (Nat.max Nc M))
                              (u (Nat.max Nc M)))); exact HNc).
        assert (Hr2 : u (Nat.max Nc M) + - u (Nat.max Nc M) == 0) by ring.
        rewrite Hr2 in Ht.
        assert (Hr3 : c + u (Nat.max Nc M) == u (Nat.max Nc M) + c) by ring.
        rewrite Hr3. exact Ht. }
      
      assert (H1 : u n - u (Nat.max Nc M) < c * (1#2)).
      { apply (Qle_lt_trans (u n - u (Nat.max Nc M))
                (Qabs (u n - u (Nat.max Nc M))) (c * (1#2))).
        - apply QleT'_to_Qle. apply lgwe_q_le_abs.
        - exact HM. }
      assert (H3 : u n < u (Nat.max Nc M) + c * (1#2)).
      { assert (Ht : u (Nat.max Nc M) + (u n - u (Nat.max Nc M))
                     < u (Nat.max Nc M) + c * (1#2))
          by (apply (proj2 (Qplus_lt_r (u n - u (Nat.max Nc M))
                              (c * (1#2)) (u (Nat.max Nc M)))); exact H1).
        assert (Hr : u (Nat.max Nc M) + (u n - u (Nat.max Nc M)) == u n) by ring.
        rewrite <- Hr. exact Ht. }
      assert (H4 : u (Nat.max Nc M) + c * (1#2) < - c * (1#2)).
      { assert (Ht : c * (1#2) + u (Nat.max Nc M) < c * (1#2) + - c)
          by (apply (proj2 (Qplus_lt_r (u (Nat.max Nc M)) (- c)
                              (c * (1#2)))); exact HuPn).
        assert (Hr1 : c * (1#2) + u (Nat.max Nc M)
                      == u (Nat.max Nc M) + c * (1#2)) by ring.
        rewrite Hr1 in Ht.
        assert (Hr2 : c * (1#2) + - c == - c * (1#2)) by ring.
        rewrite Hr2 in Ht. exact Ht. }
      assert (H5 : u n < - c * (1#2)) by (exact (Qlt_trans _ _ _ H3 H4)).
      
      assert (Hz0 : projT1 real_zero n == 0) by reflexivity.
      rewrite Hz0.
      assert (H6 : c * (1#2) + u n < 0).
      { assert (Ht : c * (1#2) + u n < c * (1#2) + - c * (1#2))
          by (apply (proj2 (Qplus_lt_r (u n) (- c * (1#2)) (c * (1#2)))); exact H5).
        assert (Hr : c * (1#2) + - c * (1#2) == 0) by ring.
        rewrite Hr in Ht. exact Ht. }
      apply (proj1 (Qplus_lt_r (c * (1#2)) (0 - u n) (u n))).
      assert (Hr2 : u n + (0 - u n) == 0) by ring.
      rewrite Hr2.
      assert (Hr3 : u n + c * (1#2) == c * (1#2) + u n) by ring.
      rewrite Hr3. exact H6.
Qed.

Lemma lgwd_test_refute_of_neg :
  forall (kappa TV0 budget : Real) (j : nat),
  real_lt (lgwe_diff kappa TV0 budget j) real_zero ->
  lgw_test kappa TV0 budget j -> Empty_set.
Proof.
  intros kappa TV0 budget j Hneg Htk.
  unfold lgw_test in Htk. unfold real_lt in Htk, Hneg.
  destruct Htk as [eps0 [Heps0 [N0 HN0]]].
  destruct Hneg as [eps [Heps [N HN]]].
  assert (Hm0 : NatLe N0 (Nat.max N0 N)) by (apply NatLe_lift; lia).
  assert (Hm1 : NatLe N (Nat.max N0 N)) by (apply NatLe_lift; lia).
  specialize (HN0 _ Hm0). specialize (HN _ Hm1).
  apply QltT_to_Qlt in HN0. apply QltT_to_Qlt in HN.
  apply QltT_to_Qlt in Heps0. apply QltT_to_Qlt in Heps.
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (lgw_rpow kappa j) TV0 (Nat.max N0 N))) in HN0.
  rewrite (qeqT_imp_qeq _ _
             (lgwe_diff_proj kappa TV0 budget j (Nat.max N0 N))) in HN.
  assert (Hz0 : projT1 real_zero (Nat.max N0 N) == 0) by reflexivity.
  rewrite Hz0 in HN.
  set (X := projT1 budget (Nat.max N0 N)
            - projT1 (lgw_rpow kappa j) (Nat.max N0 N) * projT1 TV0 (Nat.max N0 N)) in *.
  
  assert (HX : X < - eps).
  { apply (proj1 (Qplus_lt_r X (- eps) eps)).
    assert (Hr1 : eps + - eps == 0) by ring.
    rewrite Hr1.
    assert (Ht : X + eps < X + (0 - X))
      by (apply (proj2 (Qplus_lt_r eps (0 - X) X)); exact HN).
    assert (Hr2 : X + (0 - X) == 0) by ring.
    rewrite Hr2 in Ht.
    assert (Hr3 : eps + X == X + eps) by ring.
    rewrite Hr3. exact Ht. }
  assert (Hcol : eps0 < - eps) by (exact (Qlt_trans _ _ _ HN0 HX)).
  assert (Hsum : eps0 + eps < 0).
  { assert (Ht : eps + eps0 < 0).
    { assert (Ht2 : eps + eps0 < eps + - eps)
        by (apply (proj2 (Qplus_lt_r eps0 (- eps) eps)); exact Hcol).
      assert (Hr1 : eps + - eps == 0) by ring.
      rewrite Hr1 in Ht2. exact Ht2. }
    assert (Hr2 : eps + eps0 == eps0 + eps) by ring.
    rewrite Hr2 in Ht. exact Ht. }
  assert (Hpos : 0 < eps0 + eps).
  { assert (Ht : 0 + 0 < eps0 + eps) by (apply Qplus_lt_compat; assumption).
    assert (Hr : 0 + 0 == 0) by ring.
    rewrite Hr in Ht. exact Ht. }
  destruct (Qlt_irrefl (eps0 + eps)
             (Qlt_trans (eps0 + eps) 0 (eps0 + eps) Hsum Hpos)).
Qed.

Theorem lgwd_station_decide :
  forall (kappa TV0 budget : Real) (j : nat),
  rLPO -> lgwe_station_dec kappa TV0 budget j.
Proof.
  intros kappa TV0 budget j Hrlpo.
  destruct (Hrlpo (lgwe_diff kappa TV0 budget j)) as [Hap | Hzero].
  - destruct (lgwd_sign_of_apart _ Hap) as [Hpos | Hneg].
    + apply inl. exact (lgwe_test_of_diff kappa TV0 budget j Hpos).
    + apply inr. exact (lgwd_test_refute_of_neg kappa TV0 budget j Hneg).
  - apply inr. exact (lgwe_test_refute_of_zero kappa TV0 budget j Hzero).
Qed.

Definition lgwd_MinSelD : Set :=
  forall kappa TV0 budget : Real,
    real_lt real_zero kappa -> real_lt kappa real_one ->
    real_lt real_zero TV0 -> real_lt real_zero budget ->
    sigT (fun k : nat => lgw_min_sel_spec kappa TV0 budget k).

Theorem lgwd_inhabited : rLPO -> lgwd_MinSelD.
Proof.
  intros Hrlpo kappa TV0 budget Hk1 Hk2 Ha Hb.
  
  assert (Hale : real_le real_zero TV0).
  { apply (RealSetoid.real_lt_le_iff_req real_zero TV0). left. exact Ha. }
  destruct (mix_k_select kappa TV0 budget Hk1 Hk2 Hale Hb) as [kp Hmix].
  
  assert (Hpass : lgw_test kappa TV0 budget kp).
  { unfold lgw_test.
    apply (real_eq_lt_lt (real_mult (lgw_rpow kappa kp) TV0)
                         (real_mult (tv_rpow kappa kp) TV0) budget).
    - apply (RealSetoid.real_eq_mult_compat (lgw_rpow kappa kp) TV0
                (tv_rpow kappa kp) TV0).
      + exact (lgwe_rpow_eq_tv kappa kp).
      + apply real_eq_refl.
    - exact Hmix. }
  
  assert (Hdec : forall j : nat, lgwe_station_dec kappa TV0 budget j).
  { intros j. exact (lgwd_station_decide kappa TV0 budget j Hrlpo). }
  
  destruct (lgwe_scan kappa TV0 budget Hdec kp) as [[k [Hk Hspec]] | Hall].
  - exists k. exact Hspec.
  - assert (Hkk : NatLe kp kp) by (apply NatLe_lift; lia).
    destruct (Hall kp Hkk Hpass).
Qed.

Lemma lgwd_half_pos : real_lt real_zero lgw_half.
Proof.
  unfold real_lt. exists (1#4). split.
  - apply Qlt_to_QltT. exact (proj2 (Qlt_alt 0 (1#4)) (@eq_refl comparison Lt)).
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    exact (proj2 (Qlt_alt (1#4) (projT1 lgw_half n - projT1 real_zero n))
             (@eq_refl comparison Lt)).
Qed.

Lemma lgwd_half_lt_one : real_lt lgw_half real_one.
Proof.
  unfold real_lt. exists (1#4). split.
  - apply Qlt_to_QltT. exact (proj2 (Qlt_alt 0 (1#4)) (@eq_refl comparison Lt)).
  - exists 0%nat. intros n Hn.
    apply Qlt_to_QltT.
    exact (proj2 (Qlt_alt (1#4) (projT1 real_one n - projT1 lgw_half n))
             (@eq_refl comparison Lt)).
Qed.

Theorem lgwd_decision : lgwd_MinSelD ->
  forall x : Real, real_lt real_zero x -> real_le x real_one ->
    Or (real_lt x real_one) (real_eq x real_one).
Proof.
  intros HselD x Hx0 Hx1.
  destruct (HselD lgw_half x lgw_half
              lgwd_half_pos lgwd_half_lt_one Hx0 lgwd_half_pos) as [k Hacc].
  destruct Hacc as [Htk Hbel].
  destruct k as [| [| m]].
  - apply inl. exact (lgw_test0_lt_one x Htk).
  - apply inl. exact (lgw_test1_lt_one x Htk).
  - assert (Href1 : lgw_test lgw_half x lgw_half 1%nat -> Empty_set).
    { intros Ht1. apply (Hbel 1%nat).
      - apply NatLe_lift. lia.
      - exact Ht1. }
    destruct Hx1 as [Hlt1 | Heq1].
    + destruct (Href1 (lgw_test1_of_lt_one x Hlt1)).
    + apply inr. exact Heq1.
Qed.

Definition lgwd_station_decD (x : Real) : Set :=
  Or (real_lt x real_one) (real_lt x real_one -> Empty_set).

Theorem lgwd_decision_dec : lgwd_MinSelD ->
  forall x : Real, real_lt real_zero x -> lgwd_station_decD x.
Proof.
  intros HselD x Hx0.
  destruct (HselD lgw_half x lgw_half
              lgwd_half_pos lgwd_half_lt_one Hx0 lgwd_half_pos) as [k Hacc].
  destruct Hacc as [Htk Hbel].
  destruct k as [| [| m]].
  - apply inl. exact (lgw_test0_lt_one x Htk).
  - apply inl. exact (lgw_test1_lt_one x Htk).
  - assert (Href1 : lgw_test lgw_half x lgw_half 1%nat -> Empty_set).
    { intros Ht1. apply (Hbel 1%nat).
      - apply NatLe_lift. lia.
      - exact Ht1. }
    apply inr. intros Hlt1.
    destruct (Href1 (lgw_test1_of_lt_one x Hlt1)).
Qed.

Definition lgwd_lpo_family : Set :=
  forall x : Real, real_lt real_zero x -> real_le x real_one ->
    Or (real_lt x real_one) (real_eq x real_one).

Theorem lgwd_equivalence : forall kappa TV0 budget : Real,
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_lt real_zero TV0 -> real_lt real_zero budget ->
  And (lgwd_MinSelD -> lgwd_lpo_family)
      (rLPO -> sigT (fun k : nat => lgw_min_sel_spec kappa TV0 budget k)).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hb. split.
  - intros HselD x Hx0 Hx1. exact (lgwd_decision HselD x Hx0 Hx1).
  - intros Hrlpo. exact (lgwd_inhabited Hrlpo kappa TV0 budget Hk1 Hk2 Ha Hb).
Qed.

Theorem lgwd_contrast_refutable : lgw_MinSel -> Empty_set.
Proof. exact lgwe_minsel_refutable. Qed.

Print Assumptions lgwd_MinSelD.
Print Assumptions lgwd_station_decide.
Print Assumptions lgwd_inhabited.
Print Assumptions lgwd_decision.
Print Assumptions lgwd_decision_dec.
Print Assumptions lgwd_equivalence.
Print Assumptions lgwd_contrast_refutable.
Print Assumptions lgwd_sign_of_apart.
Print Assumptions lgwd_test_refute_of_neg.

(* ---- oracle Real-layer logarithmic selector: decidable per-station probe premises, monotonicity, accounts and the log-selector ---- *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.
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
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import UpReqMixLogB.
Require Import KLWallClosed.
Require Import RateTheoryAblation.
Require Import UpRealLeB.
Require Import G07_KLWall.

Lemma loso_le_b_compat : forall x y x' y' : Real,
  real_eq x x' -> real_eq y y' -> real_le_b x y -> real_le_b x' y'.
Proof.
  intros x y x' y' Hx Hy Hb. unfold real_le_b in *. intros eps Heps.
  apply (RealSetoid.real_lt_compat x x' (real_plus y eps) (real_plus y' eps)).
  - exact Hx.
  - exact (RealSetoid.real_eq_plus_compat y eps y' eps Hy (real_eq_refl eps)).
  - exact (Hb eps Heps).
Qed.

Definition loso_sem (kappa TV0 budget : Real) (b : bool) (k : nat) : Set :=
  And (Id b true -> real_lt (real_mult (tv_rpow kappa k) TV0) budget)
      (Id b false -> real_le budget (real_mult (tv_rpow kappa k) TV0)).

Definition loso_test_oracle (kappa TV0 budget : Real) : Set :=
  forall k : nat, sigT (fun b : bool => loso_sem kappa TV0 budget b k).

Definition loso_probe (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget) : nat -> bool :=
  fun k => projT1 (Htest k).

Lemma loso_oracle_true_lt : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget) (k : nat),
  loso_probe kappa TV0 budget Htest k = true ->
  real_lt (real_mult (tv_rpow kappa k) TV0) budget.
Proof.
  intros kappa TV0 budget Htest k H. unfold loso_probe in H.
  destruct (Htest k) as [b Hcert] eqn:EH.
  cbn [projT1] in H. subst b.
  destruct Hcert as [Hc1 Hc2]. exact (Hc1 (@id_refl bool true)).
Qed.

Lemma loso_oracle_false_le : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget) (k : nat),
  loso_probe kappa TV0 budget Htest k = false ->
  real_le budget (real_mult (tv_rpow kappa k) TV0).
Proof.
  intros kappa TV0 budget Htest k H. unfold loso_probe in H.
  destruct (Htest k) as [b Hcert] eqn:EH.
  cbn [projT1] in H. subst b.
  destruct Hcert as [Hc1 Hc2]. exact (Hc2 (@id_refl bool false)).
Qed.

Lemma loso_oracle_const : forall (a v b0 : Q),
  loso_test_oracle (real_const a) (real_const v) (real_const b0).
Proof.
  intros a v b0 k.
  pose (X := (Qmult (igr_qpow a k) v)%Q).
  assert (Heq : real_eq (real_mult (tv_rpow (real_const a) k) (real_const v))
                  (real_const X)).
  { apply (real_eq_trans
             (real_mult (tv_rpow (real_const a) k) (real_const v))
             (real_mult (real_const (igr_qpow a k)) (real_const v))
             (real_const X)).
    - exact (RealSetoid.real_eq_mult_compat (tv_rpow (real_const a) k)
               (real_const v) (real_const (igr_qpow a k)) (real_const v)
               (mixb_const_rpow_eq a k) (real_eq_refl (real_const v))).
    - exact (real_eq_sym (real_const (Qmult (igr_qpow a k) v))
               (real_mult (real_const (igr_qpow a k)) (real_const v))
               (mixb_const_mult (igr_qpow a k) v)). }
  assert (Heqs : real_eq (real_const X)
                   (real_mult (tv_rpow (real_const a) k) (real_const v))).
  { exact (real_eq_sym (real_mult (tv_rpow (real_const a) k) (real_const v))
             (real_const X) Heq). }
  destruct (Qcompare b0 X) eqn:E.
  - 
    unfold Qcompare in E.
    pose proof (proj1 (Z.compare_eq_iff (Qnum b0 * QDen X)%Z
                         (Qnum X * QDen b0)%Z) E) as Hze.
    exists false. split.
    + intro Hid. inversion Hid.
    + intro Hdead.
      exact (RealSetoid.real_le_compat (real_const b0) (real_const b0)
               (real_const X)
               (real_mult (tv_rpow (real_const a) k) (real_const v))
               (real_eq_refl (real_const b0)) Heqs
               (mixb_qle_const_le b0 X
            (QleT'_to_Qle _ _ (qeq_le b0 X (qeq_imp_qeqT b0 X Hze))))).
  - 
    unfold Qcompare in E.
    pose proof (proj1 (Z.compare_lt_iff (Qnum b0 * QDen X)%Z
                         (Qnum X * QDen b0)%Z) E) as Hzl.
    exists false. split.
    + intro Hid. inversion Hid.
    + intro Hdead.
      exact (RealSetoid.real_le_compat (real_const b0) (real_const b0)
               (real_const X)
               (real_mult (tv_rpow (real_const a) k) (real_const v))
               (real_eq_refl (real_const b0)) Heqs
               (mixb_qle_const_le b0 X (Qlt_le_weak b0 X Hzl))).
  - 
    unfold Qcompare in E.
    pose proof (proj1 (Z.compare_gt_iff (Qnum b0 * QDen X)%Z
                         (Qnum X * QDen b0)%Z) E) as Hzg.
    exists true. split.
    + intro Hdead.
      exact (RealSetoid.real_lt_compat (real_const X)
               (real_mult (tv_rpow (real_const a) k) (real_const v))
               (real_const b0) (real_const b0)
               (real_eq_sym (real_mult (tv_rpow (real_const a) k)
                                 (real_const v)) (real_const X) Heq)
               (real_eq_refl (real_const b0))
               (mixb_Qlt_const_lt X b0 Hzg)).
    + intro Hid. inversion Hid.
Qed.

Lemma loso_le_b_rpow_transport : forall (B : Real) (m n : nat),
  real_le_b (powb_pow B m) (powb_pow B n) ->
  real_le_b (tv_rpow B m) (tv_rpow B n).
Proof.
  intros B m n Hbb.
  apply (loso_le_b_compat (powb_pow B m) (powb_pow B n)).
  - exact (real_eq_sym (tv_rpow B m) (powb_pow B m) (rta_rpow_powb_eq B m)).
  - exact (real_eq_sym (tv_rpow B n) (powb_pow B n) (rta_rpow_powb_eq B n)).
  - exact Hbb.
Qed.

Lemma loso_powb_mono_b : forall (kappa : Real) (j j' : nat),
  real_le real_zero kappa -> real_le kappa real_one -> (j <= j')%nat ->
  real_le_b (tv_rpow (real_plus real_one (real_opp kappa)) j')
            (tv_rpow (real_plus real_one (real_opp kappa)) j).
Proof.
  intros kappa j j' H0 H1 Hjj.
  apply (loso_le_b_rpow_transport (real_plus real_one (real_opp kappa)) j' j).
  exact (klc_closed_powb_mono kappa j j' H0 H1 (NatLe_lift j j' Hjj)).
Qed.

Lemma loso_strict_shrink : forall (kappa : Real) (j j' : nat),
  real_le real_zero kappa -> real_lt kappa real_one -> (j <= j')%nat ->
  prod (real_lt real_zero (real_plus real_one (real_opp kappa)))
       (real_le_b (tv_rpow (real_plus real_one (real_opp kappa)) j')
                  (tv_rpow (real_plus real_one (real_opp kappa)) j)).
Proof.
  intros kappa j j' H0 Hlt Hjj.
  pose proof (rta_strict_branch_real kappa j j' H0 Hlt (NatLe_lift j j' Hjj))
    as [Hpos Hbb].
  split.
  - exact Hpos.
  - apply (loso_le_b_rpow_transport (real_plus real_one (real_opp kappa)) j' j).
    exact Hbb.
Qed.

Lemma loso_rpow_nonneg : forall (kappa : Real) (k : nat),
  real_le real_zero kappa -> real_le real_zero (tv_rpow kappa k).
Proof.
  intros kappa k H0. induction k as [| m IH].
  - exact (inl real_lt_zero_one).
  - cbn [tv_rpow].
    apply (real_le_trans real_zero (real_mult real_zero (tv_rpow kappa m))
             (real_mult kappa (tv_rpow kappa m))).
    + apply (RealSetoid.real_eq_le real_zero
               (real_mult real_zero (tv_rpow kappa m))).
      exact (real_eq_sym (real_mult real_zero (tv_rpow kappa m)) real_zero
               (real_eq_trans (real_mult real_zero (tv_rpow kappa m))
                  (real_mult (tv_rpow kappa m) real_zero) real_zero
                  (real_mult_comm real_zero (tv_rpow kappa m))
                  (real_mult_zero (tv_rpow kappa m)))).
    + exact (real_le_mult_compat_weak real_zero kappa (tv_rpow kappa m) IH H0).
Qed.

Lemma loso_rpow_step_le : forall (kappa : Real) (m : nat),
  real_le real_zero kappa -> real_le kappa real_one ->
  real_le (tv_rpow kappa (Datatypes.S m)) (tv_rpow kappa m).
Proof.
  intros kappa m H0 H1.
  pose proof (loso_rpow_nonneg kappa m H0) as Hnn.
  cbn [tv_rpow].
  apply (real_le_trans (real_mult kappa (tv_rpow kappa m))
           (real_mult real_one (tv_rpow kappa m)) (tv_rpow kappa m)).
  - exact (real_le_mult_compat_weak kappa real_one (tv_rpow kappa m) Hnn H1).
  - exact (RealSetoid.real_eq_le (real_mult real_one (tv_rpow kappa m))
             (tv_rpow kappa m)
             (real_eq_trans (real_mult real_one (tv_rpow kappa m))
                (real_mult (tv_rpow kappa m) real_one) (tv_rpow kappa m)
                (real_mult_comm real_one (tv_rpow kappa m))
                (real_mult_one (tv_rpow kappa m)))).
Qed.

Lemma loso_rpow_dec_le : forall (kappa : Real) (j j' : nat),
  real_le real_zero kappa -> real_le kappa real_one -> NatLe j j' ->
  real_le (tv_rpow kappa j') (tv_rpow kappa j).
Proof.
  intros kappa j j' H0 H1. revert j. induction j' as [| m IH]; intros j Hjj.
  - 
    destruct j as [| n].
    + exact (real_le_refl (tv_rpow kappa 0%nat)).
    + exfalso.
      unfold NatLe in Hjj.
      pose proof (@id_trans bool (Nat.leb (Datatypes.S n) 0%nat) false true
                    (@id_refl bool false) Hjj) as Hbad.
      inversion Hbad.
  - 
    destruct (Nat.leb j m) eqn:E2.
    + apply (real_le_trans (tv_rpow kappa (Datatypes.S m))
               (tv_rpow kappa m) (tv_rpow kappa j)).
      * exact (loso_rpow_step_le kappa m H0 H1).
      * apply IH. apply (NatLe_lift j m).
        exact (proj1 (Nat.leb_le j m) E2).
    + pose proof (proj1 (Nat.leb_gt j m) E2) as Hgt.
      pose proof (NatLe_drop j (Datatypes.S m) Hjj) as Hjle.
      assert (Heq : j = Datatypes.S m) by lia.
      rewrite Heq. exact (real_le_refl (tv_rpow kappa (Datatypes.S m))).
Qed.

Lemma loso_probe_mono : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget),
  real_le real_zero kappa -> real_le kappa real_one ->
  real_le real_zero TV0 ->
  mixb_mono (loso_probe kappa TV0 budget Htest).
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha j j' Hjj Hj.
  pose proof (loso_rpow_dec_le kappa j j' Hk0 Hk1 (NatLe_lift j j' Hjj))
    as Hdec.
  
  assert (Hltj : real_lt (real_mult (tv_rpow kappa j) TV0) budget).
  { exact (loso_oracle_true_lt kappa TV0 budget Htest j Hj). }
  
  destruct (Htest j') as [b Hcert] eqn:Ej'.
  unfold loso_probe. rewrite Ej'. cbn [projT1].
  destruct b as [].
  - reflexivity.
  - exfalso.
    
    destruct Hcert as [Hc1 Hc2].
    pose proof (Hc2 (@id_refl bool false)) as Hlej'.
    
    assert (Hmul : real_le (real_mult (tv_rpow kappa j') TV0)
                     (real_mult (tv_rpow kappa j) TV0))
      by exact (real_le_mult_compat_weak (tv_rpow kappa j')
                  (tv_rpow kappa j) TV0 Ha Hdec).
    assert (Hbl : real_le budget (real_mult (tv_rpow kappa j) TV0))
      by exact (real_le_trans budget (real_mult (tv_rpow kappa j') TV0)
                  (real_mult (tv_rpow kappa j) TV0) Hlej' Hmul).
    unfold real_le in Hbl. destruct Hbl as [Hltb | Heqb].
    + exact (match (real_lt_irrefl (real_mult (tv_rpow kappa j) TV0)
                     (real_lt_trans (real_mult (tv_rpow kappa j) TV0) budget
                        (real_mult (tv_rpow kappa j) TV0) Hltj Hltb)) with end).
    + exact (match (real_lt_irrefl (real_mult (tv_rpow kappa j) TV0)
                     (RealSetoid.real_lt_compat
                        (real_mult (tv_rpow kappa j) TV0)
                        (real_mult (tv_rpow kappa j) TV0)
                        budget (real_mult (tv_rpow kappa j) TV0)
                        (real_eq_refl (real_mult (tv_rpow kappa j) TV0))
                        Heqb Hltj)) with end).
Qed.

Theorem loso_sel_accounts : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K r c : nat),
  (2 <= K)%nat ->
  loso_probe kappa TV0 budget Htest 0%nat = false ->
  (exists k : nat, (k <= K)%nat /\
                   loso_probe kappa TV0 budget Htest k = true) ->
  mixb_sel (loso_probe kappa TV0 budget Htest)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  loso_probe kappa TV0 budget Htest r = true /\
  (forall j : nat, (j < r)%nat ->
                   loso_probe kappa TV0 budget Htest j = false) /\
  (c <= 2 * (Nat.log2 K) + 5)%nat.
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha K r c HK2 Hmiss0 Hhit Hsel.
  pose proof (loso_probe_mono kappa TV0 budget Htest Hk0 Hk1 Ha) as Hmono.
  destruct Hhit as [k0 [Hk0K Hk0pass]].
  destruct (igr_k_enum (loso_probe kappa TV0 budget Htest) K) as [kmin|]
    eqn:Eenum.
  - 
    pose proof (igr_k_enum_sound _ _ _ Eenum) as Hpassmin.
    pose proof (igr_k_enum_min _ _ _ Eenum) as Hminmin.
    pose proof (mixb_enum_le _ _ _ Eenum) as HminK.
    assert (Hkmin1 : (1 <= kmin)%nat).
    { destruct kmin as [| m].
      - rewrite Hmiss0 in Hpassmin. discriminate Hpassmin.
      - exact (le_n_S 0 m (le_0_n m)). }
    destruct (mixb_sel_scale (loso_probe kappa TV0 budget Htest) K kmin r c
                Hmono Hmiss0 Hpassmin Hminmin Hkmin1 HminK HK2 Hsel)
      as [Hr Hc].
    rewrite Hr. split.
    + exact Hpassmin.
    + split.
      * exact Hminmin.
      * exact Hc.
  - 
    exfalso.
    pose proof (igr_k_enum_none (loso_probe kappa TV0 budget Htest) K Eenum
                  k0 Hk0K) as HF.
    rewrite Hk0pass in HF. discriminate HF.
Qed.

Theorem loso_sel_pass : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K r c : nat),
  (2 <= K)%nat ->
  loso_probe kappa TV0 budget Htest 0%nat = false ->
  (exists k : nat, (k <= K)%nat /\
                   loso_probe kappa TV0 budget Htest k = true) ->
  mixb_sel (loso_probe kappa TV0 budget Htest)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  real_lt (real_mult (tv_rpow kappa r) TV0) budget.
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha K r c HK2 Hmiss0 Hhit Hsel.
  destruct (loso_sel_accounts kappa TV0 budget Htest Hk0 Hk1 Ha K r c
               HK2 Hmiss0 Hhit Hsel) as [Hpass _].
  exact (loso_oracle_true_lt kappa TV0 budget Htest r Hpass).
Qed.

Theorem loso_sel_below_fail : forall (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K r c : nat),
  (2 <= K)%nat ->
  loso_probe kappa TV0 budget Htest 0%nat = false ->
  (exists k : nat, (k <= K)%nat /\
                   loso_probe kappa TV0 budget Htest k = true) ->
  mixb_sel (loso_probe kappa TV0 budget Htest)
    (Datatypes.S (Datatypes.S (Nat.log2 K)))
    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  forall j : nat, (j < r)%nat ->
    real_le budget (real_mult (tv_rpow kappa j) TV0).
Proof.
  intros kappa TV0 budget Htest Hk0 Hk1 Ha K r c HK2 Hmiss0 Hhit Hsel
    j Hj.
  destruct (loso_sel_accounts kappa TV0 budget Htest Hk0 Hk1 Ha K r c
               HK2 Hmiss0 Hhit Hsel) as [Hpass Hrest].
  destruct Hrest as [Hmin _].
  exact (loso_oracle_false_le kappa TV0 budget Htest j (Hmin j Hj)).
Qed.

Definition loso_k_select_log (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K : nat) (HK2 : (2 <= K)%nat)
  (Hmiss0 : loso_probe kappa TV0 budget Htest 0%nat = false)
  (Hhit : exists k : nat, (k <= K)%nat /\
                          loso_probe kappa TV0 budget Htest k = true)
  : sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct (mixb_sel (loso_probe kappa TV0 budget Htest)
              (Datatypes.S (Datatypes.S (Nat.log2 K)))
              (Datatypes.S (Datatypes.S (Nat.log2 K)))) as [r c] eqn:Hsel.
  exists r.
  exact (loso_sel_pass kappa TV0 budget Htest Hk0 Hk1 Ha K r c
           HK2 Hmiss0 Hhit Hsel).
Defined.

Definition loso_k_select_log_le (kappa TV0 budget : Real)
  (Htest : loso_test_oracle kappa TV0 budget)
  (Hk0 : real_le real_zero kappa) (Hk1 : real_le kappa real_one)
  (Ha : real_le real_zero TV0)
  (K : nat) (HK2 : (2 <= K)%nat)
  (Hmiss0 : loso_probe kappa TV0 budget Htest 0%nat = false)
  (Hhit : exists k : nat, (k <= K)%nat /\
                          loso_probe kappa TV0 budget Htest k = true)
  : sigT (fun k : nat => real_le (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct (loso_k_select_log kappa TV0 budget Htest Hk0 Hk1 Ha K HK2
              Hmiss0 Hhit) as [k Hk].
  exists k.
  exact (RealSetoid.real_lt_le_iff_req (real_mult (tv_rpow kappa k) TV0)
           budget (inl Hk)).
Defined.

Print Assumptions loso_sem.
Print Assumptions loso_test_oracle.
Print Assumptions loso_probe.
Print Assumptions loso_oracle_true_lt.
Print Assumptions loso_oracle_false_le.
Print Assumptions loso_oracle_const.
Print Assumptions loso_powb_mono_b.
Print Assumptions loso_strict_shrink.
Print Assumptions loso_rpow_nonneg.
Print Assumptions loso_rpow_step_le.
Print Assumptions loso_rpow_dec_le.
Print Assumptions loso_probe_mono.
Print Assumptions loso_sel_accounts.
Print Assumptions loso_sel_pass.
Print Assumptions loso_sel_below_fail.
Print Assumptions loso_k_select_log.
Print Assumptions loso_k_select_log_le.

(* ---- binary decision tree inductive infrastructure: leaf, internal and depth counts, and the counting lower bound ---- *)
From Stdlib Require Import Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Inductive dtree : Type :=
| dt_leaf : nat -> dtree              
| dt_node : dtree -> dtree -> dtree.  

Fixpoint dt_leaves (t : dtree) : nat :=
  match t with
  | dt_leaf _ => 1
  | dt_node l r => dt_leaves l + dt_leaves r
  end.

Fixpoint dt_internal (t : dtree) : nat :=
  match t with
  | dt_leaf _ => 0
  | dt_node l r => Datatypes.S (dt_internal l + dt_internal r)
  end.

Fixpoint dt_depth (t : dtree) : nat :=
  match t with
  | dt_leaf _ => 0
  | dt_node l r => Datatypes.S (Nat.max (dt_depth l) (dt_depth r))
  end.

Fixpoint dt_leafvals (t : dtree) : list nat :=
  match t with
  | dt_leaf a => [a]
  | dt_node l r => dt_leafvals l ++ dt_leafvals r
  end.

Fixpoint dt_run_val (route : dtree -> bool) (t : dtree) : nat :=
  match t with
  | dt_leaf a => a
  | dt_node l r => if route (dt_node l r)
                   then dt_run_val route l
                   else dt_run_val route r
  end.

Lemma dt_leaves_pos : forall t, (1 <= dt_leaves t)%nat.
Proof.
  induction t as [a | l IHl r IHr]; simpl; lia.
Qed.

Lemma dt_leaves_eq : forall t, dt_leaves t = (dt_internal t + 1)%nat.
Proof.
  induction t as [a | l IHl r IHr]; simpl.
  - reflexivity.
  - simpl in IHl, IHr. lia.
Qed.

Lemma dt_depth_ge_log2 : forall t,
  (1 <= dt_leaves t)%nat -> (Nat.log2 (dt_leaves t) <= dt_depth t)%nat.
Proof.
  induction t as [a | l IHl r IHr]; intros Hle.
  - cbn [dt_leaves dt_depth]. rewrite Nat.log2_1. lia.
  - assert (Hpl : (1 <= dt_leaves l)%nat) by apply dt_leaves_pos.
    assert (Hpr : (1 <= dt_leaves r)%nat) by apply dt_leaves_pos.
    specialize (IHl Hpl). specialize (IHr Hpr).
    cbn [dt_leaves dt_depth].
    set (m := Nat.max (dt_depth l) (dt_depth r)) in *.
    assert (Hml : (Nat.log2 (dt_leaves l) <= m)%nat) by (unfold m; lia).
    assert (Hmr : (Nat.log2 (dt_leaves r) <= m)%nat) by (unfold m; lia).
    
    destruct (Nat.log2_spec (dt_leaves l) Hpl) as [A1 B1].
    destruct (Nat.log2_spec (dt_leaves r) Hpr) as [A2 B2].
    assert (P1 : (2 ^ (Datatypes.S (Nat.log2 (dt_leaves l))) <= 2 ^ (Datatypes.S m))%nat)
      by (apply Nat.pow_le_mono_r; lia).
    assert (P2 : (2 ^ (Datatypes.S (Nat.log2 (dt_leaves r))) <= 2 ^ (Datatypes.S m))%nat)
      by (apply Nat.pow_le_mono_r; lia).
    assert (Hlt : (dt_leaves l + dt_leaves r
                   < 2 ^ (Datatypes.S (Datatypes.S m)))%nat).
    { rewrite !Nat.pow_succ_r'.
      rewrite !Nat.pow_succ_r' in B1. rewrite !Nat.pow_succ_r' in B2.
      rewrite !Nat.pow_succ_r' in P1. rewrite !Nat.pow_succ_r' in P2.
      lia. }
    
    assert (Hpos : (0 < dt_leaves l + dt_leaves r)%nat) by lia.
    assert (Hlog := proj1
      (Nat.log2_lt_pow2 (dt_leaves l + dt_leaves r) (Datatypes.S (Datatypes.S m)) Hpos) Hlt).
    lia.
Qed.

Lemma dt_run_val_leaf : forall (route : dtree -> bool) (t : dtree),
  In (dt_run_val route t) (dt_leafvals t).
Proof.
  intros route. induction t as [a | l IHl r IHr].
  - simpl. left. reflexivity.
  - simpl. destruct (route (dt_node l r)).
    + apply in_or_app. left. exact IHl.
    + apply in_or_app. right. exact IHr.
Qed.

Lemma dt_leafvals_len : forall t, length (dt_leafvals t) = dt_leaves t.
Proof.
  induction t as [a | l IHl r IHr]; simpl.
  - reflexivity.
  - rewrite length_app, IHl, IHr. reflexivity.
Qed.

Lemma nodup_map_inj_range : forall (f : nat -> nat) (len start : nat),
  (forall i j, (i < start + len)%nat -> (j < start + len)%nat ->
               f i = f j -> i = j) ->
  NoDup (map f (seq start len)).
Proof.
  intros f len. induction len as [| len IHlen]; intros start Hinj.
  - simpl. constructor.
  - simpl. constructor.
    + intros HIn. apply in_map_iff in HIn. destruct HIn as [j [Hf Hj]].
      apply in_seq in Hj.
      assert (Hjs : j = start) by (apply Hinj; lia).
      lia.
    + apply IHlen. intros i j Hi Hj Hf. apply Hinj; lia.
Qed.

Lemma dt_leaves_ge_distinct : forall (t : dtree) (f : nat -> nat) (K : nat),
  (forall i, (i <= K)%nat -> In (f i) (dt_leafvals t)) ->
  (forall i j, (i <= K)%nat -> (j <= K)%nat -> f i = f j -> i = j) ->
  (Datatypes.S K <= dt_leaves t)%nat.
Proof.
  intros t f K Hcov Hinj.
  assert (Hnd : NoDup (map f (seq 0 (Datatypes.S K)))).
  { apply nodup_map_inj_range. intros i j Hi Hj Hf. apply Hinj; lia. }
  assert (Hincl : incl (map f (seq 0 (Datatypes.S K))) (dt_leafvals t)).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as [i [Heq Hi]].
    apply in_seq in Hi. subst y. apply Hcov. lia. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
  rewrite length_map, length_seq in Hlen.
  rewrite <- dt_leafvals_len. exact Hlen.
Qed.

Theorem dt_lb_count : forall (t : dtree) (f : nat -> nat) (K : nat),
  (forall i, (i <= K)%nat -> In (f i) (dt_leafvals t)) ->
  (forall i j, (i <= K)%nat -> (j <= K)%nat -> f i = f j -> i = j) ->
  (Nat.log2 (Datatypes.S K) <= dt_depth t)%nat.
Proof.
  intros t f K Hcov Hinj.
  assert (Hge : (Datatypes.S K <= dt_leaves t)%nat)
    by (apply (dt_leaves_ge_distinct t f K); assumption).
  assert (Hp : (1 <= dt_leaves t)%nat) by apply dt_leaves_pos.
  pose proof (dt_depth_ge_log2 t Hp) as H0.
  assert (Hmono : (Nat.log2 (Datatypes.S K) <= Nat.log2 (dt_leaves t))%nat)
    by (apply Nat.log2_le_mono; exact Hge).
  lia.
Qed.

Print Assumptions dt_leaves_eq.
Print Assumptions dt_depth_ge_log2.
Print Assumptions dt_run_val_leaf.
Print Assumptions dt_leafvals_len.
Print Assumptions dt_leaves_ge_distinct.
Print Assumptions dt_lb_count.

(* ---- counting companion of the binary search: evaluation-count upper bounds and the Q-selector instance ---- *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.
Require Import UpReqMixLogA.

Local Open Scope Q_scope.

Fixpoint macnt_bsearch (test : nat -> bool) (f lo hi : nat) : nat * nat :=
  match f with
  | Datatypes.O => (lo, Datatypes.O)
  | Datatypes.S f' =>
      if Nat.eqb lo hi then (lo, Datatypes.O)
      else if test (Nat.div2 (Nat.add lo hi))
        then let r := macnt_bsearch test f' lo (Nat.div2 (Nat.add lo hi)) in
             (fst r, Datatypes.S (snd r))
        else let r := macnt_bsearch test f' (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi in
             (fst r, Datatypes.S (snd r))
  end.

Lemma macnt_bsearch_result : forall (test : nat -> bool) (f lo hi : nat),
  fst (macnt_bsearch test f lo hi) = mixa_bsearch test f lo hi.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - reflexivity.
  - cbn [macnt_bsearch mixa_bsearch]. cbv zeta. cbn [fst snd].
    destruct (Nat.eqb lo hi); [reflexivity |].
    destruct (test (Nat.div2 (Nat.add lo hi))); cbn [fst snd];
      rewrite IH; reflexivity.
Qed.

Lemma macnt_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  Nat.le (snd (macnt_bsearch test f lo hi)) f.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [macnt_bsearch snd]. lia.
  - cbn [macnt_bsearch]. destruct (Nat.eqb lo hi).
    + cbn [snd]. lia.
    + destruct (test (Nat.div2 (Nat.add lo hi))).
      * cbv zeta. cbn [snd].
        specialize (IH lo (Nat.div2 (Nat.add lo hi))). lia.
      * cbv zeta. cbn [snd].
        specialize (IH (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi). lia.
Qed.

Theorem macnt_win_count : forall (test : nat -> bool) (K : nat),
  Nat.le (snd (macnt_bsearch test (Datatypes.S (Nat.log2 (Datatypes.S K))) 0 K))
         (Datatypes.S (Nat.log2 (Datatypes.S K))).
Proof.
  intros test K.
  pose proof (macnt_bsearch_c_le test
               (Datatypes.S (Nat.log2 (Datatypes.S K))) 0 K).
  lia.
Qed.

Theorem macnt_k_log_of_exec : forall (k0 v b0 : Q),
  mixa_k_log_of k0 v b0 =
  fst (macnt_bsearch (mixa_test k0 v b0)
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
         0 (mixa_win v (1 - k0) b0)).
Proof.
  intros k0 v b0. unfold mixa_k_log_of.
  symmetry. apply macnt_bsearch_result.
Qed.

Theorem macnt_k_log_of_count : forall (k0 v b0 : Q),
  Nat.le (snd (macnt_bsearch (mixa_test k0 v b0)
                (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
                0 (mixa_win v (1 - k0) b0)))
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0)))).
Proof.
  intros k0 v b0.
  apply (macnt_bsearch_c_le (mixa_test k0 v b0)
           (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
           0 (mixa_win v (1 - k0) b0)).
Qed.

Theorem macnt_sel_accounts_count : forall k0 v b0 : Q,
  Qlt 0 k0 -> Qlt k0 (1#1) -> Qlt 0 v -> Qlt 0 b0 ->
  mixa_test k0 v b0 (mixa_k_log_of k0 v b0) = true /\
  (forall j : nat, Nat.lt j (mixa_k_log_of k0 v b0) ->
     mixa_test k0 v b0 j = false) /\
  Nat.le (snd (macnt_bsearch (mixa_test k0 v b0)
                (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
                0 (mixa_win v (1 - k0) b0)))
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0)))).
Proof.
  intros k0 v b0 Hk0 Hk1 Hv Hb.
  pose proof (mixa_sel_accounts k0 v b0
              (Qlt_to_QltT _ _ Hk0) (Qlt_to_QltT _ _ Hk1)
              (Qlt_to_QltT _ _ Hv) (Qlt_to_QltT _ _ Hb)) as [Ht Hmin].
  pose proof (macnt_k_log_of_count k0 v b0) as Hc.
  assert (Hmin2 : forall j : nat, Nat.lt j (mixa_k_log_of k0 v b0) ->
            mixa_test k0 v b0 j = false).
  { intros j Hj.
    exact (Hmin j (NatLe_lift (Datatypes.S j)
                     (mixa_k_log_of k0 v b0) Hj)). }
  split; [exact Ht | split; [exact Hmin2 | exact Hc]].
Qed.

Print Assumptions macnt_bsearch_result.
Print Assumptions macnt_bsearch_c_le.
Print Assumptions macnt_win_count.
Print Assumptions macnt_k_log_of_exec.
Print Assumptions macnt_k_log_of_count.
Print Assumptions macnt_sel_accounts_count.

(* ---- tight evaluation-count bounds for mixb_bsearch/mixb_sel and the tight scale theorem ---- *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Require Import UpReqMixLogB.

Lemma msharp_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  (snd (mixb_bsearch test f lo hi) <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [mixb_bsearch fst snd]. lia.
  - cbn [mixb_bsearch]. destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)).
    + destruct (test (Nat.div2 (lo + hi)%nat)).
      * cbv zeta. cbn [fst snd].
        specialize (IH lo (Nat.div2 (lo + hi)%nat)). cbn [fst snd] in IH. lia.
      * cbv zeta. cbn [fst snd].
        specialize (IH (Nat.div2 (lo + hi)%nat) hi). cbn [fst snd] in IH. lia.
    + cbn [fst snd]. lia.
Qed.

Theorem msharp_sel_count : forall (test : nat -> bool) (f1 f2 : nat),
  (snd (mixb_sel test f1 f2) <= (f1 + f2))%nat.
Proof.
  intros test f1 f2.
  destruct (mixb_gallop test f1 0%nat 1%nat) as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test f2 l h) as [r c2] eqn:Eb.
  pose proof (mixb_gallop_c_le test f1 0%nat 1%nat) as H1.
  rewrite Eg in H1. cbn [fst snd] in H1.
  pose proof (msharp_bsearch_c_le test f2 l h) as H2.
  rewrite Eb in H2. cbn [fst snd] in H2.
  assert (Hs : mixb_sel test f1 f2 = (r, (c1 + c2)%nat))
    by exact (mixb_sel_eq test f1 f2 l h c1 r c2 Eg Eb).
  rewrite Hs. cbn [snd]. lia.
Qed.

Lemma msharp_bsearch_account : forall (test : nat -> bool) (f k lo hi r c : nat),
  mixb_mono test -> (lo < hi)%nat -> test lo = false -> test hi = true ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (hi - lo <= 2 ^ f)%nat ->
  mixb_bsearch test f lo hi = (r, c) ->
  (r = k /\ c <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros k lo hi r c
    Hmono Hlt Hlo Hhi Htk Hmin Hw Heq.
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    cbn [Nat.pow] in Hw. cbn [mixb_bsearch] in Heq.
    injection Heq; intros; subst.
    split; [lia | lia].
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    assert (H2 : (2 <> 0)%nat) by lia.
    pose proof (Nat.div_mod (lo + hi)%nat 2%nat H2) as Hdm.
    pose proof (Nat.mod_upper_bound (lo + hi)%nat 2%nat H2) as Hm.
    rewrite mixb_bsearch_S in Heq.
    destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)) eqn:Eltb.
    + assert (Hmidlo : (lo < Nat.div2 (lo + hi)%nat)%nat)
        by (apply Nat.ltb_lt; exact Eltb).
      assert (Hmidhi : (Nat.div2 (lo + hi)%nat < hi)%nat).
      { rewrite Nat.div2_div. lia. }
      assert (Hwd : (hi - lo <= 2 * 2 ^ f)%nat).
      { replace (2 ^ Datatypes.S f)%nat with (2 * 2 ^ f)%nat in Hw
          by (cbn [Nat.pow]; lia).
        lia. }
      destruct (test (Nat.div2 (lo + hi)%nat)) eqn:Emid.
      * assert (Hkmid : (k <= Nat.div2 (lo + hi)%nat)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exact Hc.
          - exfalso. rewrite (Hmin (Nat.div2 (lo + hi)%nat) Hc) in Emid.
            discriminate Emid. }
        assert (Hw2 : (Nat.div2 (lo + hi)%nat - lo <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (lo + Nat.div2 (hi - lo) - lo)%nat
            with (Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_le. exact Hwd. }
        destruct (mixb_bsearch test f lo (Nat.div2 (lo + hi)%nat))
          as [r1 c1] eqn:E1.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k lo (Nat.div2 (lo + hi)%nat) r1 c1
                    Hmono Hmidlo Hlo Emid Htk Hmin Hw2 E1) as [Hr1 Hc1].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr1 | lia].
      * assert (Hmidk : (Nat.div2 (lo + hi)%nat < k)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exfalso. rewrite (Hmono k (Nat.div2 (lo + hi)%nat) Hc Htk) in Emid.
            discriminate Emid.
          - exact Hc. }
        assert (Hw2 : (hi - Nat.div2 (lo + hi)%nat <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (hi - (lo + Nat.div2 (hi - lo)))%nat
            with ((hi - lo) - Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_split. exact Hwd. }
        destruct (mixb_bsearch test f (Nat.div2 (lo + hi)%nat) hi)
          as [r2 c2] eqn:E2.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k (Nat.div2 (lo + hi)%nat) hi r2 c2
                    Hmono Hmidhi Emid Hhi Htk Hmin Hw2 E2) as [Hr2 Hc2].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr2 | lia].
    + assert (Hmle : (Nat.div2 (lo + hi)%nat <= lo)%nat)
        by (apply Nat.ltb_ge; exact Eltb).
      rewrite Nat.div2_div in Hmle.
      assert (Hheq : (hi = lo + 1)%nat) by lia.
      cbn [fst snd] in Heq. injection Heq; intros; subst.
      split; [lia | lia].
Qed.

Theorem msharp_sel_scale : forall (test : nat -> bool) (K k r c : nat),
  mixb_mono test -> test 0%nat = false ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (1 <= k -> k <= K -> 2 <= K ->
  mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
           (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  r = k /\ c <= 2 * (Nat.log2 K) + 4)%nat.
Proof.
  intros test K k r c Hmono H0 Htk Hmin Hk1 HkK HK2 Hsel.
  pose proof (Nat.log2_spec K) as Hspec.
  assert (HK0 : (0 < K)%nat) by lia.
  specialize (Hspec HK0).
  assert (Hlt01 : (0 < 1)%nat) by exact (Nat.lt_0_succ 0).
  destruct (mixb_gallop test (Datatypes.S (Datatypes.S (Nat.log2 K))) 0%nat 1%nat)
    as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test (Datatypes.S (Datatypes.S (Nat.log2 K))) l h)
    as [r2 c2] eqn:Eb.
  assert (Hselc : mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r2, (c1 + c2)%nat))
    by exact (mixb_sel_eq test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                (Datatypes.S (Datatypes.S (Nat.log2 K))) l h c1 r2 c2 Eg Eb).
  rewrite Hselc in Hsel. injection Hsel; intros; subst.
  assert (Hreach : (k <= 1 + (1 - 0) * 2 ^ (Datatypes.S (Nat.log2 K)))%nat).
  { replace (2 ^ Datatypes.S (Nat.log2 K))%nat
      with (2 * 2 ^ Nat.log2 K)%nat by (cbn [Nat.pow]; lia).
    destruct Hspec as [_ Hup]. cbn [Nat.pow] in Hup. lia. }
  pose proof (mixb_gallop_account test (Datatypes.S (Nat.log2 K)) k 0%nat 1%nat
                l h c1 Hmono Hlt01 H0 Htk Hmin Hreach Eg) as Hgl.
  destruct Hgl as [Hgl1 [Hgl2 [Hgl3 Hgl4]]].
  pose proof (mixb_gallop_width_le test (Datatypes.S (Nat.log2 K)) 0%nat 1%nat
                l h c1 Hlt01 Eg) as Hwd.
  replace (1 - 0)%nat with 1%nat in Hwd by lia.
  replace (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)) * 1)%nat
    with (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)))%nat in Hwd by lia.
  pose proof (msharp_bsearch_account test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                k l h r c2 Hmono Hgl1 Hgl3 Hgl2 Htk Hmin Hwd Eb) as Hbs.
  destruct Hbs as [Hbs1 Hbs2].
  split; [exact Hbs1 | lia].
Qed.

Print Assumptions msharp_bsearch_c_le.
Print Assumptions msharp_sel_count.
Print Assumptions msharp_bsearch_account.
Print Assumptions msharp_sel_scale.

(* ---- kernel row algebra at step one: machine refutation of the unmixed lower-bound inference ---- *)
From Stdlib Require Import List.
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
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpReqConcFin2.
Import RealInterfaceEnhancedMod.

Lemma mtl_mult_zero_l : forall a : Real, req (mult zero a) zero.
Proof.
  intro a.
  apply (req_trans _ (mult a zero) zero).
  - exact (mult_comm zero a).
  - exact (mult_zero a).
Defined.

Lemma mtl_sum2 : forall g : bool -> Real,
  req (cf2_sumf g) (plus (g true) (g false)).
Proof.
  intro g.
  apply (req_trans _ (plus (g true) (plus (g false) zero)) _).
  - exact (req_refl (plus (g true) (plus (g false) zero))).
  - exact (req_plus_compat (g true) (g true) (plus (g false) zero) (g false)
             (req_refl (g true)) (plus_zero (g false))).
Defined.

Lemma mtl_row_alg : forall (f : Real) (Hf : lt zero f),
  req (mult f (inv_pos (plus f f) (plus_positive f f Hf Hf))) cf2_inv_two.
Proof.
  intros f Hf.
  apply (req_trans _
           (mult f (mult (inv_pos f Hf) (inv_pos (plus one one) req_two_pos)))
           cf2_inv_two).
  - apply (req_mult_compat f f _ _ (req_refl f)).
    apply (req_trans _
             (inv_pos (mult f (plus one one))
                      (mult_positive f (plus one one) Hf req_two_pos)) _).
    + apply (inv_pos_ext (plus f f) (mult f (plus one one))
               (plus_positive f f Hf Hf)
               (mult_positive f (plus one one) Hf req_two_pos)).
      apply (req_sym _ _).
      apply (req_trans _ (mult (plus one one) f) _).
      * exact (mult_comm f (plus one one)).
      * exact (req_two_mult f).
    + exact (req_inv_pos_mult_distr f (plus one one) Hf req_two_pos).
  - apply (req_trans _
             (mult (mult f (inv_pos f Hf))
                   (inv_pos (plus one one) req_two_pos)) _).
    + exact (mult_assoc f (inv_pos f Hf) (inv_pos (plus one one) req_two_pos)).
    + apply (req_trans _
               (mult one (inv_pos (plus one one) req_two_pos)) cf2_inv_two).
      * apply (req_mult_compat _ _ _ _).
        -- exact (inv_pos_correct f Hf).
        -- exact (req_refl (inv_pos (plus one one) req_two_pos)).
      * exact (req_mult_one_l (inv_pos (plus one one) req_two_pos)).
Defined.

Definition mtl_fac_t : Real :=
  rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos) one).

Definition mtl_fac_f : Real :=
  rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos) (opp one)).

Lemma mtl_fac_t_pos : lt zero mtl_fac_t.
Proof. exact (epp_pos (mult (inv_pos cf2_temp cf2_temp_pos) one)). Defined.

Lemma mtl_fac_f_pos : lt zero mtl_fac_f.
Proof. exact (epp_pos (mult (inv_pos cf2_temp cf2_temp_pos) (opp one))). Defined.

Lemma mtl_kernel_val_t : forall s' : bool, req (cf2_kernel true s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (mult mtl_fac_t
              (inv_pos (plus mtl_fac_t mtl_fac_t)
                 (plus_positive mtl_fac_t mtl_fac_t
                    mtl_fac_t_pos mtl_fac_t_pos)))
           cf2_inv_two).
  - apply (req_mult_compat _ _ _ _ (req_refl _)).
    apply (inv_pos_ext (cf2_Zrow true) (plus mtl_fac_t mtl_fac_t)
             (cf2_Zrow_pos true)
             (plus_positive mtl_fac_t mtl_fac_t
                mtl_fac_t_pos mtl_fac_t_pos)).
    apply (req_trans _
             (plus (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z true true)))
                   (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z true false)))) _).
    + exact (mtl_sum2 (fun s0 : bool =>
                rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                   (cf2_z true s0)))).
    + exact (req_plus_compat _ _ _ _ (req_refl _) (req_refl _)).
  - exact (mtl_row_alg mtl_fac_t mtl_fac_t_pos).
Defined.

Lemma mtl_kernel_val_f : forall s' : bool, req (cf2_kernel false s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (mult mtl_fac_f
              (inv_pos (plus mtl_fac_f mtl_fac_f)
                 (plus_positive mtl_fac_f mtl_fac_f
                    mtl_fac_f_pos mtl_fac_f_pos)))
           cf2_inv_two).
  - apply (req_mult_compat _ _ _ _ (req_refl _)).
    apply (inv_pos_ext (cf2_Zrow false) (plus mtl_fac_f mtl_fac_f)
             (cf2_Zrow_pos false)
             (plus_positive mtl_fac_f mtl_fac_f
                mtl_fac_f_pos mtl_fac_f_pos)).
    apply (req_trans _
             (plus (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z false true)))
                   (rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                      (cf2_z false false)))) _).
    + exact (mtl_sum2 (fun s0 : bool =>
                rsq_exp_pos_fn (mult (inv_pos cf2_temp cf2_temp_pos)
                                   (cf2_z false s0)))).
    + exact (req_plus_compat _ _ _ _ (req_refl _) (req_refl _)).
  - exact (mtl_row_alg mtl_fac_f mtl_fac_f_pos).
Defined.

Lemma mtl_pt_t : forall s' : bool, req (cf2_k_step cf2_mu0 s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (plus (mult (cf2_mu0 true) (cf2_kernel true s'))
                 (plus (mult (cf2_mu0 false) (cf2_kernel false s')) zero))
           cf2_inv_two).
  - exact (req_refl _).
  - apply (req_trans _
             (plus (cf2_kernel true s') (plus zero zero)) _).
    + exact (req_plus_compat _ _ _ _
               (req_mult_one_l (cf2_kernel true s'))
               (req_plus_compat _ _ _ _
                  (mtl_mult_zero_l (cf2_kernel false s')) (req_refl zero))).
    + apply (req_trans _ (plus (cf2_kernel true s') zero) _).
      * exact (req_plus_compat _ _ _ _ (req_refl _) (plus_zero zero)).
      * apply (req_trans _ (cf2_kernel true s') cf2_inv_two).
        -- exact (plus_zero (cf2_kernel true s')).
        -- exact (mtl_kernel_val_t s').
Defined.

Lemma mtl_pt_n : forall s' : bool, req (cf2_k_step cf2_nu0 s') cf2_inv_two.
Proof.
  intro s'.
  apply (req_trans _
           (plus (mult (cf2_nu0 true) (cf2_kernel true s'))
                 (plus (mult (cf2_nu0 false) (cf2_kernel false s')) zero))
           cf2_inv_two).
  - exact (req_refl _).
  - apply (req_trans _
             (plus zero (plus (cf2_kernel false s') zero)) _).
    + exact (req_plus_compat _ _ _ _
               (mtl_mult_zero_l (cf2_kernel true s'))
               (req_plus_compat _ _ _ _
                  (req_mult_one_l (cf2_kernel false s'))
                  (req_refl zero))).
    + apply (req_trans _ (plus (cf2_kernel false s') zero) _).
      * exact (req_plus_zero_l (plus (cf2_kernel false s') zero)).
      * apply (req_trans _ (cf2_kernel false s') cf2_inv_two).
        -- exact (plus_zero (cf2_kernel false s')).
        -- exact (mtl_kernel_val_f s').
Defined.

Lemma mtl_t1_t : forall s' : bool, req (cf2_titer 1%nat cf2_mu0 s') cf2_inv_two.
Proof. intro s'. exact (mtl_pt_t s'). Defined.

Lemma mtl_t1_n : forall s' : bool, req (cf2_titer 1%nat cf2_nu0 s') cf2_inv_two.
Proof. intro s'. exact (mtl_pt_n s'). Defined.

Lemma mtl_pt_abs : forall s : bool,
  req (abs (req_minus (cf2_titer 1%nat cf2_mu0 s) (cf2_titer 1%nat cf2_nu0 s)))
      zero.
Proof.
  intro s.
  assert (Hd : req (req_minus (cf2_titer 1%nat cf2_mu0 s)
                              (cf2_titer 1%nat cf2_nu0 s)) zero).
  { apply (req_trans _ (req_minus cf2_inv_two cf2_inv_two) zero).
    - exact (reqd_minus_compat _ _ _ _ (mtl_t1_t s) (mtl_t1_n s)).
    - exact (plus_opp cf2_inv_two). }
  apply (req_trans _
             (req_minus (cf2_titer 1%nat cf2_mu0 s)
                        (cf2_titer 1%nat cf2_nu0 s)) zero).
  - exact (cf2_bs_abs _ (lt_le_iff _ _ (inr (req_sym _ _ Hd)))).
  - exact Hd.
Defined.

Lemma mtl_tv_one_zero :
  req (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0)) zero.
Proof.
  apply (req_trans _
           (mult cf2_inv_two
              (cf2_sumf (fun s : bool =>
                   abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                  (cf2_titer 1%nat cf2_nu0 s)))))
           zero).
  - exact (req_refl (mult cf2_inv_two
                (cf2_sumf (fun s : bool =>
                     abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                    (cf2_titer 1%nat cf2_nu0 s)))))).
  - exact (req_trans _ _ _
             (req_mult_compat cf2_inv_two cf2_inv_two
                (cf2_sumf (fun s : bool =>
                     abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                    (cf2_titer 1%nat cf2_nu0 s))))
                (cf2_sumf (fun _ : bool => zero))
                (req_refl cf2_inv_two)
                (req_trans _ _ _
                   (mtl_sum2 (fun s : bool =>
                        abs (req_minus (cf2_titer 1%nat cf2_mu0 s)
                                       (cf2_titer 1%nat cf2_nu0 s))))
                   (req_trans _ _ _
                      (req_plus_compat
                         (abs (req_minus (cf2_titer 1%nat cf2_mu0 true)
                                     (cf2_titer 1%nat cf2_nu0 true)))
                         zero
                         (abs (req_minus (cf2_titer 1%nat cf2_mu0 false)
                                     (cf2_titer 1%nat cf2_nu0 false)))
                         zero
                         (mtl_pt_abs true) (mtl_pt_abs false))
                      (req_plus_zero_l zero))))
             (req_trans _ _ _
                (req_mult_compat cf2_inv_two cf2_inv_two
                   (cf2_sumf (fun _ : bool => zero)) zero
                   (req_refl cf2_inv_two)
                   (req_trans _ _ _
                      (mtl_sum2 (fun _ : bool => zero))
                      (req_plus_zero_l zero)))
                (mult_zero cf2_inv_two))).
Defined.

Lemma mtl_tv0_one : req (cf2_tv cf2_mu0 cf2_nu0) one.
Proof.
  apply (req_trans _ (mult cf2_inv_two (plus one one)) one).
  - exact (req_mult_compat cf2_inv_two cf2_inv_two
             (cf2_sumf (fun s : bool =>
                  abs (req_minus (cf2_mu0 s) (cf2_nu0 s))))
             (plus one one) (req_refl cf2_inv_two) cf2_tv_sum_one).
  - apply (req_trans _ (mult (plus one one) cf2_inv_two) one).
    + exact (mult_comm cf2_inv_two (plus one one)).
    + exact (inv_pos_correct (plus one one) req_two_pos).
Defined.

Lemma mtl_rpow1_omd : req (req_r_pow cf2_omd 1%nat) cf2_omd.
Proof.
  apply (req_trans _ (mult cf2_omd (req_r_pow cf2_omd 0%nat)) cf2_omd).
  - exact (req_refl _).
  - exact (req_mult_one_r cf2_omd).
Defined.

Definition mtl_W : Real :=
  mult (req_r_pow cf2_omd 1%nat) (cf2_tv cf2_mu0 cf2_nu0).

Lemma mtl_W_omd : req mtl_W cf2_omd.
Proof.
  apply (req_trans _ (mult cf2_omd one) cf2_omd).
  - exact (req_mult_compat _ _ _ _ mtl_rpow1_omd mtl_tv0_one).
  - exact (req_mult_one_r cf2_omd).
Defined.

Lemma mtl_W_pos : lt zero mtl_W.
Proof.
  exact (mult_positive _ _
           (lt_id_r zero cf2_omd (req_r_pow cf2_omd 1%nat)
              (req_sym _ _ mtl_rpow1_omd) cf2_omd_pos)
           cf2_tv_pos).
Defined.

Lemma mtl_B_lt_W : lt (mult cf2_delta_star mtl_W) mtl_W.
Proof.
  exact (lt_id_r (mult cf2_delta_star mtl_W) (mult one mtl_W) mtl_W
           (req_mult_one_l mtl_W)
           (lt_mult_compat cf2_delta_star one mtl_W mtl_W_pos cf2_ds_lt_one)).
Defined.

Lemma mtl_B_pos : lt zero (mult cf2_delta_star mtl_W).
Proof.
  exact (mult_positive cf2_delta_star mtl_W cf2_ds_pos mtl_W_pos).
Defined.

Theorem mtl_refute_lower :
  Not (le (mult (req_r_pow cf2_omd 1%nat) (cf2_tv cf2_mu0 cf2_nu0))
          (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))).
Proof.
  intro H.
  assert (Hle0 : le mtl_W zero).
  { apply (le_trans mtl_W
              (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0)) zero).
    - exact (le_id_l mtl_W
               (mult (req_r_pow cf2_omd 1%nat) (cf2_tv cf2_mu0 cf2_nu0))
               (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
               (req_refl (mult (req_r_pow cf2_omd 1%nat)
                               (cf2_tv cf2_mu0 cf2_nu0))) H).
    - exact (le_id_r
               (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
               zero zero (req_refl zero)
               (le_id_r
                  (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
                  (cf2_tv (cf2_titer 1%nat cf2_mu0) (cf2_titer 1%nat cf2_nu0))
                  zero mtl_tv_one_zero
                  (le_refl
                     (cf2_tv (cf2_titer 1%nat cf2_mu0)
                             (cf2_titer 1%nat cf2_nu0))))).
  }
  apply (lt_irrefl zero).
  exact (lt_id_r zero cf2_omd zero
           (le_antisym cf2_omd zero
              (le_trans cf2_omd mtl_W zero
                 (le_id_l cf2_omd mtl_W mtl_W
                    (req_sym _ _ mtl_W_omd) (le_refl mtl_W))
                 Hle0)
              (lt_le_iff zero cf2_omd (inl cf2_omd_pos)))
           cf2_omd_pos).
Defined.

Theorem mtl_no_mixing_refuted :
  Not (forall (n : nat) (B : Real),
    lt B (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0)) ->
    lt B (cf2_tv (cf2_titer n cf2_mu0) (cf2_titer n cf2_nu0))).
Proof.
  intro H.
  assert (Hc : lt (mult cf2_delta_star mtl_W)
                  (cf2_tv (cf2_titer 1%nat cf2_mu0)
                          (cf2_titer 1%nat cf2_nu0))).
  { exact (H 1%nat (mult cf2_delta_star mtl_W) mtl_B_lt_W). }
  apply (lt_irrefl zero).
  exact (lt_trans zero (mult cf2_delta_star mtl_W) zero
           mtl_B_pos (lt_id_r _ _ zero mtl_tv_one_zero Hc)).
Defined.

Print Assumptions mtl_sum2.
Print Assumptions mtl_row_alg.
Print Assumptions mtl_kernel_val_t.
Print Assumptions mtl_kernel_val_f.
Print Assumptions mtl_pt_t.
Print Assumptions mtl_pt_n.
Print Assumptions mtl_tv_one_zero.
Print Assumptions mtl_tv0_one.
Print Assumptions mtl_W_omd.
Print Assumptions mtl_B_lt_W.
Print Assumptions mtl_refute_lower.
Print Assumptions mtl_no_mixing_refuted.
