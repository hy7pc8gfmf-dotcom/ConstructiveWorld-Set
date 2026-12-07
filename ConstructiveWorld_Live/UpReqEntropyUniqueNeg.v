(* ========================================================================= *)
(* Module   : UpReqEntropyUniqueNeg                                          *)
(* Mission. Prove entropy maximization uniqueness at positive temperature    *)
(*   in three parts: (1) temperature-indexed equality core and two-point     *)
(*   boolean uniqueness, (2) Real-level closure certificates for nine        *)
(*   logarithm-compatibility arguments and their downstream instances, and   *)
(*   (3) the contrapositive divergence form via strict entropy deficit.      *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp, UpReqTempDefs,          *)
(*   UpReqEntropyDeficitTemp, UpReqKLSTangent, G08_Gibbs, UpRealLeB,         *)
(*   G05_LogSmall, UpReqAlgebra, UpReqAlign, UpReqAlign2, UpReqAlign3,       *)
(*   UpReqU2, UpReqFEPAttn, UpAlignIdReq, G07_KLWall; Stdlib List.           *)
(* References. Gibbs entropy inequality and uniqueness of the Boltzmann      *)
(*   distribution at fixed mean energy; finite list summation in Stdlib.     *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q . "" UpReqEntropyUniqueNeg.v      *)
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
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqKLSTangent.
Require Import G08_Gibbs.
Require Import UpRealLeB.
Require Import G05_LogSmall.
Require Import UpReqAlgebra.
Require Import UpReqAlign.
Require Import UpReqAlign2.
Require Import UpReqAlign3.
Require Import UpReqU2.
Require Import UpReqFEPAttn.
Require Import UpAlignIdReq.
Require Import G07_KLWall.

From Stdlib Require Import List.
Import ListNotations.

(* ========================================================================= *)
(* Part 1. Two-point boolean summation and temperature-indexed uniqueness    *)
(* ========================================================================= *)

Definition t22_bool_sumf (f : bool -> Real) : Real :=
  real_list_sum bool f [true; false].

Lemma t22_bool_sum_pos :
  forall f : bool -> Real,
    (forall w : bool, real_lt real_zero (f w)) ->
    real_lt real_zero (t22_bool_sumf f).
Proof.
  intros f Hf.
  unfold t22_bool_sumf.
  apply (real_list_sum_pos bool f [true; false] Hf).
  intro Hc.
  discriminate Hc.
Defined.

Lemma t22_bool_sum_ext :
  forall f g : bool -> Real,
    (forall s : bool, real_eq (f s) (g s)) ->
    real_eq (t22_bool_sumf f) (t22_bool_sumf g).
Proof.
  intros f g Hfg.
  unfold t22_bool_sumf.
  exact (real_list_sum_ext bool f g [true; false] Hfg).
Defined.

Lemma t22_bool_sum_linear :
  forall (a : Real) (f : bool -> Real),
    real_eq (t22_bool_sumf (fun s : bool => real_mult a (f s)))
            (real_mult a (t22_bool_sumf f)).
Proof.
  intros a f.
  unfold t22_bool_sumf.
  exact (real_list_sum_linear bool a f [true; false]).
Defined.

Lemma t22_bool_sum_add :
  forall f g : bool -> Real,
    real_eq (t22_bool_sumf (fun s : bool => real_plus (f s) (g s)))
            (real_plus (t22_bool_sumf f) (t22_bool_sumf g)).
Proof.
  intros f g.
  unfold t22_bool_sumf.
  exact (real_list_sum_add bool f g [true; false]).
Defined.

(* Section parameters match UpReqTempDefs in name and order. *)
Section RealEntropyUniqueTemp.

Variable S : Set.
Variable real_sum_over_S : (S -> Real) -> Real.
Variable real_sum_pos_preserved :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (real_sum_over_S f).
Variable real_sum_over_S_ext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_linear : forall (a : Real) (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
          (real_mult a (real_sum_over_S f)).
Variable real_sum_over_S_add : forall (f g : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
          (real_plus (real_sum_over_S f) (real_sum_over_S g)).
Variable T : Real.
Variable T_pos : real_lt real_zero T.
Variable energy : S -> Real.

(* Pointwise tangent equality predicate at state s (Set-valued real_eq). *)
Definition t22_tangent_eq
  (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)) (s : S) : Set :=
  real_eq
    (real_log
       (real_mult (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                     T T_pos energy s)
                  (real_inv_pos (p s) (Hp s)))
       (real_mult_positive
          (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
             T T_pos energy s)
          (real_inv_pos (p s) (Hp s))
          (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
             T T_pos energy s)
          (real_inv_pos_pos (p s) (Hp s))))
    (real_plus
       (real_mult (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                     T T_pos energy s)
                  (real_inv_pos (p s) (Hp s)))
       (real_opp real_one)).

(* Equal mean energy and equal entropy imply zero KL term sum. *)
Theorem t22_entropy_eq_kl_zero :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (real_sum_over_S (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy) ->
    real_eq (real_entropy_dist S real_sum_over_S p Hp)
            (real_entropy_dist S real_sum_over_S
               (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)
               (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)) ->
    real_eq (real_sum_over_S (fun s : S =>
               real_kl_term (p s)
                 (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                    T T_pos energy s)
                 (Hp s)
                 (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                    T T_pos energy s)))
            real_zero.
Proof.
  intros p Hp Hnp Henergy Hent.
  set (pT := real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy).
  set (HpT := real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                T T_pos energy).
  set (Sp := real_entropy_dist S real_sum_over_S p Hp).
  set (Spt := real_entropy_dist S real_sum_over_S pT HpT).
  set (KL := real_KL_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy p Hp).
  (* Step 1: temperature-indexed entropy deficit identity. *)
  assert (Hdef : real_eq (real_plus Spt (real_opp Sp)) KL).
  { exact (real_entropy_deficit_kl_temp S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
             T T_pos energy p Hp Hnp Henergy). }
  (* Step 2: equal entropy yields S[p_T] - S[p] == 0. *)
  assert (Hmz : real_eq (real_plus Spt (real_opp Sp)) real_zero).
  { apply (real_eq_trans
             (real_plus Spt (real_opp Sp))
             (real_plus Sp (real_opp Sp)) real_zero).
    - exact (RealSetoid.real_eq_plus_compat_adapt Spt Sp
               (real_opp Sp) (real_opp Sp)
               (real_eq_sym Sp Spt Hent) (real_eq_refl (real_opp Sp))).
    - exact (real_plus_opp Sp). }
  (* Step 3: conclude KL == 0 by transitivity. *)
  assert (Hkl : real_eq KL real_zero).
  { exact (real_eq_trans KL (real_plus Spt (real_opp Sp)) real_zero
             (real_eq_sym (real_plus Spt (real_opp Sp)) KL Hdef) Hmz). }
  (* Step 4: transport along the KL-term summation equivalence. *)
  apply (real_eq_trans
           (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
           KL real_zero).
  - exact (real_eq_sym KL
             (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
             (real_KL_temp_kl_term_bridge S real_sum_over_S real_sum_pos_preserved
                real_sum_over_S_ext T T_pos energy p Hp)).
  - exact Hkl.
Defined.

(* Equal mean energy and equal entropy imply zero real_KL_temp. *)
Theorem t22_entropy_eq_KL_zero :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (real_sum_over_S (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy) ->
    real_eq (real_entropy_dist S real_sum_over_S p Hp)
            (real_entropy_dist S real_sum_over_S
               (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)
               (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)) ->
    real_eq (real_KL_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy
               p Hp)
            real_zero.
Proof.
  intros p Hp Hnp Henergy Hent.
  apply (real_eq_trans
           (real_KL_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy p Hp)
           (real_sum_over_S (fun s : S =>
              real_kl_term (p s)
                (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                   T T_pos energy s)
                (Hp s)
                (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                   T T_pos energy s)))
           real_zero).
  - exact (real_KL_temp_kl_term_bridge S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext T T_pos energy p Hp).
  - exact (t22_entropy_eq_kl_zero p Hp Hnp Henergy Hent).
Defined.

(* Abstract uniqueness given a pointwise tangent extraction premise. *)
Theorem t22_entropy_max_unique_temp_explicit :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (real_sum_over_S (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy) ->
    real_eq (real_entropy_dist S real_sum_over_S p Hp)
            (real_entropy_dist S real_sum_over_S
               (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)
               (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)) ->
    (real_eq (real_sum_over_S (fun s : S =>
                real_kl_term (p s)
                  (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                     T T_pos energy s)
                  (Hp s)
                  (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                     T T_pos energy s)))
             real_zero ->
     forall s : S, t22_tangent_eq p Hp s) ->
    forall s : S,
      real_eq (p s)
              (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                 T T_pos energy s).
Proof.
  intros p Hp Hnp Henergy Hent Htan0 s.
  set (pT := real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy).
  set (HpT := real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                T T_pos energy).
  (* Step 1: zero KL term sum from equal energy and entropy. *)
  assert (Hkl0 : real_eq
                   (real_sum_over_S (fun s0 : S => real_kl_term (p s0) (pT s0)
                                       (Hp s0) (HpT s0)))
                   real_zero).
  { exact (t22_entropy_eq_kl_zero p Hp Hnp Henergy Hent). }
  (* Step 2: tangent equality forces the pointwise ratio to equal 1. *)
  assert (Hu1 : real_eq (real_mult (pT s) (real_inv_pos (p s) (Hp s))) real_one).
  { apply (t1_log_eq_linear_inject
             (real_mult (pT s) (real_inv_pos (p s) (Hp s)))
             (real_mult_positive (pT s) (real_inv_pos (p s) (Hp s))
                (HpT s) (real_inv_pos_pos (p s) (Hp s)))).
    exact (Htan0 Hkl0 s). }
  (* Step 3: cancel p s against its inverse to obtain p s == p_T s. *)
  apply (real_eq_trans (p s)
           (real_mult (p s) (real_mult (pT s) (real_inv_pos (p s) (Hp s))))
           (pT s)).
  - apply (real_eq_trans (p s) (real_mult (p s) real_one)
             (real_mult (p s) (real_mult (pT s) (real_inv_pos (p s) (Hp s))))).
    + exact (real_eq_sym (real_mult (p s) real_one) (p s) (real_mult_one (p s))).
    + exact (RealSetoid.real_eq_mult_compat (p s) real_one (p s)
               (real_mult (pT s) (real_inv_pos (p s) (Hp s)))
               (real_eq_refl (p s))
               (real_eq_sym (real_mult (pT s) (real_inv_pos (p s) (Hp s)))
                            real_one Hu1)).
  - exact (gibbsd_p_mult_ratio (p s) (pT s) (Hp s)).
Defined.

End RealEntropyUniqueTemp.

(* Concrete two-point boolean uniqueness without extra interface premises. *)
Theorem t22_entropy_max_unique_temp_bool :
  forall (energy : bool -> Real) (T : Real) (T_pos : real_lt real_zero T)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
    real_eq (t22_bool_sumf p) real_one ->
    real_eq (t22_bool_sumf (fun s : bool => real_mult (p s) (energy s)))
            (real_energy_exp_temp bool t22_bool_sumf t22_bool_sum_pos T T_pos energy) ->
    real_eq (real_entropy_dist bool t22_bool_sumf p Hp)
            (real_entropy_dist bool t22_bool_sumf
               (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                  T T_pos energy)
               (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
                  T T_pos energy)) ->
    forall s : bool,
      real_eq (p s)
              (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                 T T_pos energy s).
Proof.
  intros energy T T_pos p Hp Hnp Henergy Hent s.
  exact (t1_gibbe2_gibbs_equality_bool p
           (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
              T T_pos energy)
           Hp
           (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
              T T_pos energy)
           Hnp
           (real_boltzmann_dist_temp_normalized bool t22_bool_sumf t22_bool_sum_pos
              t22_bool_sum_ext t22_bool_sum_linear T T_pos energy)
           (t22_entropy_eq_kl_zero bool t22_bool_sumf t22_bool_sum_pos
              t22_bool_sum_ext t22_bool_sum_linear t22_bool_sum_add
              T T_pos energy p Hp Hnp Henergy Hent) s).
Defined.

(* ========================================================================= *)
(* Part 2. Real-level closure certificates for log_req_compat parameters     *)
(* ========================================================================= *)

Import RealInterfaceEnhancedMod.

(* Parameter 1: UpReqAlgebra ReqLogBridge *)
Theorem t26_s1_algebra_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 2: UpReqAlign ReqAlignCore *)
Theorem t26_s2_align_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 3: UpReqAlign ReqKLProjection *)
Theorem t26_s3_alignklp_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 4: UpReqAlign2 Req2AlignCore *)
Theorem t26_s4_align2_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 5: UpReqAlign3 Req3AlignCore *)
Theorem t26_s5_align3_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 6: UpReqU2 ReqU2FixedPoint *)
Theorem t26_s6_u2_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 7: UpReqFEPAttn ReqFEPAttn *)
Theorem t26_s7_fepattn_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 8: UpReqFEPAttn ReqFEPLogZ *)
Theorem t26_s8_feplogz_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Parameter 9: UpAlignIdReq AlignGapReq *)
Theorem t26_s9_alignid_log_compat :
  forall (x y : Real) (Hx : real_lt zero x) (Hy : real_lt zero y),
    real_eq x y -> real_eq (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Two-point boolean sum operator shared by downstream instances below. *)
Definition t26_bsum (f : bool -> Real) : Real := t22_bool_sumf f.

(* Downstream instances for UpReqAlgebra. *)
Theorem t26_s1_req_log_inv_one_inv :
  forall (x : Real) (Hx : real_lt zero x),
    real_eq (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlgebra.req_log_inv_one_inv logd_log_compat_real x Hx).
Defined.

Theorem t26_s1_req_log_div :
  forall (a b : Real) (Ha : real_lt zero a) (Hb : real_lt zero b),
    real_eq (log (mult a (inv_pos b Hb))
                 (mult_positive a (inv_pos b Hb) Ha (inv_pos_pos b Hb)))
            (req_minus (log a Ha) (log b Hb)).
Proof.
  intros a b Ha Hb.
  exact (UpReqAlgebra.req_log_div logd_log_compat_real a b Ha Hb).
Defined.

(* Downstream instance for UpReqAlign ReqAlignCore. *)
Theorem t26_s2_req_free_energy_align_ext :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (reward : bool -> Real) (beta : Real)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, real_lt zero (pi_ref s))
    (f g : bool -> Real)
    (Hf : UpReqAlign.pos_dist bool f) (Hg : UpReqAlign.pos_dist bool g),
    (forall s : bool, real_eq (f s) (g s)) ->
    real_eq (UpReqAlign.F_align_req bool t26_bsum reward beta pi_ref pi_ref_pos f Hf)
            (UpReqAlign.F_align_req bool t26_bsum reward beta pi_ref pi_ref_pos g Hg).
Proof.
  intros sum_ext reward beta pi_ref pi_ref_pos f g Hf Hg Hfg.
  exact (UpReqAlign.req_free_energy_align_ext
           bool t26_bsum sum_ext logd_log_compat_real
           reward beta pi_ref pi_ref_pos f g Hf Hg Hfg).
Defined.

(* Downstream instances for UpReqAlign ReqKLProjection. *)
Theorem t26_s3_rkl_log_inv_one_inv :
  forall (x : Real) (Hx : real_lt zero x),
    real_eq (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlign.rkl_log_inv_one_inv logd_log_compat_real x Hx).
Defined.

Theorem t26_s3_req_log_proj_pass :
  forall (post_aud : bool -> bool) (p : bool -> Real)
    (Hp_pos : forall s : bool, real_lt zero (p s))
    (HZ : real_lt zero (UpReqAlign.Z_aud_req bool t26_bsum post_aud p))
    (s : bool) (E : Id (post_aud s) true),
    real_eq (log (UpReqAlign.projected_distribution_req bool t26_bsum post_aud p HZ s)
                 (UpReqAlign.req_projected_pass_pos bool t26_bsum post_aud p Hp_pos HZ s
                    (match E in Id _ b return post_aud s = b with id_refl => eq_refl end)))
            (plus (log (p s) (Hp_pos s))
                  (log (inv_pos (UpReqAlign.Z_aud_req bool t26_bsum post_aud p) HZ)
                       (inv_pos_pos (UpReqAlign.Z_aud_req bool t26_bsum post_aud p) HZ))).
Proof.
  intros post_aud p Hp_pos HZ s E.
  exact (UpReqAlign.req_log_proj_pass
           bool t26_bsum logd_log_compat_real
           post_aud p Hp_pos HZ s
           (match E in Id _ b return post_aud s = b with id_refl => eq_refl end)).
Defined.

(* Downstream instance for UpReqAlign2 Req2AlignCore. *)
Theorem t26_s4_req2_log_inv_one_inv :
  forall (x : Real) (Hx : real_lt zero x),
    real_eq (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlign2.req2_log_inv_one_inv logd_log_compat_real x Hx).
Defined.

(* Downstream instances for UpReqAlign3 Req3AlignCore. *)
Theorem t26_s5_r2_log_inv_opp :
  forall (x : Real) (Hx : real_lt zero x),
    real_eq (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlign3.r2_log_inv_opp logd_log_compat_real x Hx).
Defined.

Theorem t26_s5_w_F_t_rel_decomp :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (sum_add : forall f g : bool -> Real,
            real_eq (t26_bsum (fun s => plus (f s) (g s)))
                    (plus (t26_bsum f) (t26_bsum g)))
    (sum_linear : forall (a : Real) (f : bool -> Real),
            real_eq (t26_bsum (fun s => mult a (f s))) (mult a (t26_bsum f)))
    (sum_pos : forall f : bool -> Real,
            (forall s : bool, real_lt zero (f s)) -> real_lt zero (t26_bsum f))
    (reward : bool -> Real) (beta : Real)
    (beta_pos : real_lt zero beta)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, real_lt zero (pi_ref s))
    (eta : Real)
    (pi_t : bool -> Real) (Hpi_t : UpReqAlign3.pos3 bool pi_t),
    UpReqAlign3.nrm bool t26_bsum pi_t ->
    real_eq (UpReqAlign3.FE bool t26_bsum
               (UpReqAlign3.ET bool reward beta pi_ref pi_ref_pos eta pi_t Hpi_t)
               beta pi_t Hpi_t)
            (plus (UpReqAlign3.FE bool t26_bsum
                     (UpReqAlign3.ET bool reward beta pi_ref pi_ref_pos eta pi_t Hpi_t)
                     beta
                     (UpReqAlign3.NPX bool t26_bsum sum_pos reward beta beta_pos
                        pi_ref pi_ref_pos eta pi_t Hpi_t)
                     (UpReqAlign3.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                        pi_ref pi_ref_pos eta pi_t Hpi_t))
                  (mult beta
                     (UpReqAlign3.KLE bool t26_bsum pi_t
                        (UpReqAlign3.NPX bool t26_bsum sum_pos reward beta beta_pos
                           pi_ref pi_ref_pos eta pi_t Hpi_t)
                        Hpi_t
                        (UpReqAlign3.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                           pi_ref pi_ref_pos eta pi_t Hpi_t)))).
Proof.
  intros sum_ext sum_add sum_linear sum_pos
         reward beta beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t Hnrm.
  exact (UpReqAlign3.w_F_t_rel_decomp
           bool t26_bsum sum_ext sum_add sum_linear sum_pos
           logd_log_compat_real logd_log_inv_exp_neg_real
           reward beta beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t Hnrm).
Defined.

(* Downstream instance for UpReqU2 ReqU2FixedPoint. *)
Theorem t26_s6_r2u_FA_witness_ext :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (reward : bool -> Real) (beta : Real)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, real_lt zero (pi_ref s))
    (p : bool -> Real) (Hp Hq : UpReqU2.pos3 bool p),
    real_eq (UpReqU2.FA bool t26_bsum reward beta pi_ref pi_ref_pos p Hp)
            (UpReqU2.FA bool t26_bsum reward beta pi_ref pi_ref_pos p Hq).
Proof.
  intros sum_ext reward beta pi_ref pi_ref_pos p Hp Hq.
  exact (UpReqU2.r2u_FA_witness_ext
           bool t26_bsum sum_ext logd_log_compat_real
           reward beta pi_ref pi_ref_pos p Hp Hq).
Defined.

(* Downstream instance for UpReqFEPAttn ReqFEPAttn. *)
Theorem t26_s7_req_fep_F_ext :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (z : bool -> Real) (T : Real) (p q : bool -> Real)
    (Hp : forall s : bool, real_lt zero (p s))
    (Hq : forall s : bool, real_lt zero (q s)),
    real_eq (t26_bsum p) one ->
    real_eq (t26_bsum q) one ->
    (forall s : bool, real_eq (p s) (q s)) ->
    real_eq (UpReqFEPAttn.F_attn bool t26_bsum z T p Hp)
            (UpReqFEPAttn.F_attn bool t26_bsum z T q Hq).
Proof.
  intros sum_ext z T p q Hp Hq Hnp Hnq Hpq.
  exact (UpReqFEPAttn.req_fep_F_ext
           bool t26_bsum sum_ext logd_log_compat_real
           z T p q Hp Hq Hnp Hnq Hpq).
Defined.

(* Downstream instance for UpReqFEPAttn ReqFEPLogZ. *)
Theorem t26_s8_req_fep_F_ext_logz :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (z : bool -> Real) (T : Real) (p q : bool -> Real)
    (Hp : forall s : bool, real_lt zero (p s))
    (Hq : forall s : bool, real_lt zero (q s)),
    (forall s : bool, real_eq (p s) (q s)) ->
    real_eq (UpReqFEPAttn.lz_F_attn bool t26_bsum z T p Hp)
            (UpReqFEPAttn.lz_F_attn bool t26_bsum z T q Hq).
Proof.
  intros sum_ext z T p q Hp Hq Hpq.
  exact (UpReqFEPAttn.req_fep_F_ext_logz
           bool t26_bsum sum_ext logd_log_compat_real
           z T p q Hp Hq Hpq).
Defined.

(* Downstream instances for UpAlignIdReq AlignGapReq. *)
Theorem t26_s9_w_gap_base :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (sum_add : forall f g : bool -> Real,
            real_eq (t26_bsum (fun s => plus (f s) (g s)))
                    (plus (t26_bsum f) (t26_bsum g)))
    (sum_linear : forall (a : Real) (f : bool -> Real),
            real_eq (t26_bsum (fun s => mult a (f s))) (mult a (t26_bsum f)))
    (sum_pos : forall f : bool -> Real,
            (forall s : bool, real_lt zero (f s)) -> real_lt zero (t26_bsum f))
    (reward : bool -> Real) (beta : Real)
    (beta_pos : real_lt zero beta)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, real_lt zero (pi_ref s))
    (eta : Real) (eta_pos : real_lt zero eta)
    (pi_t : bool -> Real) (Hpi_t : UpAlignIdReq.pos3 bool pi_t),
    UpAlignIdReq.nrm bool t26_bsum pi_t ->
    real_eq (req_minus
               (UpAlignIdReq.JJ bool t26_bsum reward beta pi_ref pi_ref_pos
                  (UpAlignIdReq.NPX bool t26_bsum sum_pos reward beta beta_pos
                     pi_ref pi_ref_pos eta pi_t Hpi_t)
                  (UpAlignIdReq.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                     pi_ref pi_ref_pos eta pi_t Hpi_t))
               (UpAlignIdReq.JJ bool t26_bsum reward beta pi_ref pi_ref_pos pi_t Hpi_t))
            (mult beta
               (plus (mult (req_minus (inv_pos eta eta_pos) one)
                        (UpAlignIdReq.KLE bool t26_bsum
                           (UpAlignIdReq.NPX bool t26_bsum sum_pos reward beta beta_pos
                              pi_ref pi_ref_pos eta pi_t Hpi_t)
                           pi_t
                           (UpAlignIdReq.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                              pi_ref pi_ref_pos eta pi_t Hpi_t)
                           Hpi_t))
                     (mult (inv_pos eta eta_pos)
                        (UpAlignIdReq.KLE bool t26_bsum pi_t
                           (UpAlignIdReq.NPX bool t26_bsum sum_pos reward beta beta_pos
                              pi_ref pi_ref_pos eta pi_t Hpi_t)
                           Hpi_t
                           (UpAlignIdReq.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                              pi_ref pi_ref_pos eta pi_t Hpi_t))))).
Proof.
  intros sum_ext sum_add sum_linear sum_pos
         reward beta beta_pos pi_ref pi_ref_pos eta eta_pos pi_t Hpi_t Hnrm.
  exact (UpAlignIdReq.w_gap_base
           bool t26_bsum sum_ext sum_add sum_linear sum_pos
           logd_log_compat_real logd_log_inv_exp_neg_real
           reward beta beta_pos pi_ref pi_ref_pos eta eta_pos pi_t Hpi_t Hnrm).
Defined.

Theorem t26_s9_w_subgap_base :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, real_eq (f s) (g s)) ->
            real_eq (t26_bsum f) (t26_bsum g))
    (sum_add : forall f g : bool -> Real,
            real_eq (t26_bsum (fun s => plus (f s) (g s)))
                    (plus (t26_bsum f) (t26_bsum g)))
    (sum_linear : forall (a : Real) (f : bool -> Real),
            real_eq (t26_bsum (fun s => mult a (f s))) (mult a (t26_bsum f)))
    (reward : bool -> Real) (beta : Real)
    (beta_pos : real_lt zero beta)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, real_lt zero (pi_ref s))
    (ZAL_pos : real_lt zero
                 (UpAlignIdReq.ZAL bool t26_bsum reward beta beta_pos pi_ref))
    (p : bool -> Real) (Hp : UpAlignIdReq.pos3 bool p),
    UpAlignIdReq.nrm bool t26_bsum p ->
    real_eq (req_minus
               (UpAlignIdReq.JJ bool t26_bsum reward beta pi_ref pi_ref_pos
                  (UpAlignIdReq.PSTR bool t26_bsum reward beta beta_pos pi_ref ZAL_pos)
                  (UpAlignIdReq.PSTR_pos bool t26_bsum reward beta beta_pos pi_ref
                     pi_ref_pos ZAL_pos))
               (UpAlignIdReq.JJ bool t26_bsum reward beta pi_ref pi_ref_pos p Hp))
            (mult beta
               (UpAlignIdReq.KLE bool t26_bsum p
                  (UpAlignIdReq.PSTR bool t26_bsum reward beta beta_pos pi_ref ZAL_pos)
                  Hp
                  (UpAlignIdReq.PSTR_pos bool t26_bsum reward beta beta_pos pi_ref
                     pi_ref_pos ZAL_pos))).
Proof.
  intros sum_ext sum_add sum_linear
         reward beta beta_pos pi_ref pi_ref_pos ZAL_pos p Hp Hnrm.
  exact (UpAlignIdReq.w_subgap_base
           bool t26_bsum sum_ext sum_add sum_linear
           logd_log_compat_real logd_log_inv_exp_neg_real
           reward beta beta_pos pi_ref pi_ref_pos ZAL_pos p Hp Hnrm).
Defined.

(* ========================================================================= *)
(* Part 3. Contrapositive divergence form via strict entropy deficit         *)
(* ========================================================================= *)

(* Weak order real_le a b combined with strict apartness yields real_lt a b. *)
Lemma t22b_lt_squeeze_le :
  forall a b : Real,
    real_le a b ->
    Or (real_lt a b) (real_lt b a) ->
    real_lt a b.
Proof.
  intros a b Hle Hdiv.
  destruct Hle as [Hlt | Heq].
  - exact Hlt.
  - destruct Hdiv as [Hlt | Hlt'].
    + exact Hlt.
    + exact (match real_lt_irrefl b
               (RealSetoid.real_lt_compat b b a b
                  (real_eq_refl b) Heq Hlt') with end).
Defined.

(* Symmetric squeeze lemma from real_le b a and strict apartness. *)
Lemma t22b_lt_squeeze_le_sym :
  forall a b : Real,
    real_le b a ->
    Or (real_lt a b) (real_lt b a) ->
    real_lt b a.
Proof.
  intros a b Hle Hdiv.
  destruct Hdiv as [Hab | Hba].
  - exact (t22b_lt_squeeze_le b a Hle (inr Hab)).
  - exact (t22b_lt_squeeze_le b a Hle (inl Hba)).
Defined.

(* Nonempty list summation preserves positivity. *)
Lemma t22b_list_sum_pos_ne :
  forall (X : Set) (l1 : list X) (s0 : X) (l2 : list X) (f : X -> Real),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (real_list_sum X f (l1 ++ s0 :: l2)).
Proof.
  intros X l1 s0 l2 f Hf.
  apply (real_list_sum_pos X f (l1 ++ s0 :: l2) Hf).
  intro Hc. destruct l1.
  - discriminate Hc.
  - discriminate Hc.
Defined.

(* Summation operator and positivity proof for nonempty list domains. *)
Definition t22b_list_sumf (X : Set) (l1 : list X) (s0 : X) (l2 : list X) :
  (X -> Real) -> Real :=
  fun f : X -> Real => real_list_sum X f (l1 ++ s0 :: l2).

Definition t22b_list_sum_pos_w (X : Set) (l1 : list X) (s0 : X) (l2 : list X) :
  forall f : X -> Real,
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (t22b_list_sumf X l1 s0 l2 f) :=
  fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
    t22b_list_sum_pos_ne X l1 s0 l2 f Hf.

(* Section parameters match UpReqTempDefs in name and order. *)
Section RealEntropyUniqueNeg.

Variable S : Set.
Variable real_sum_over_S : (S -> Real) -> Real.
Variable real_sum_pos_preserved :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (real_sum_over_S f).
Variable real_sum_over_S_ext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_linear : forall (a : Real) (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
          (real_mult a (real_sum_over_S f)).
Variable real_sum_over_S_add : forall (f g : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
          (real_plus (real_sum_over_S f) (real_sum_over_S g)).
Variable T : Real.
Variable T_pos : real_lt real_zero T.
Variable energy : S -> Real.

(* Strict KL positivity implies strictly positive entropy deficit S[p_T] - S[p]. *)
Theorem t22b_entropy_deficit_pos_of_kl_pos :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (real_sum_over_S (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy) ->
    real_lt real_zero
      (real_sum_over_S (fun s : S =>
         real_kl_term (p s)
           (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
              T T_pos energy s)
           (Hp s)
           (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
              T T_pos energy s))) ->
    real_lt real_zero
      (real_plus
         (real_entropy_dist S real_sum_over_S
            (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy)
            (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
               T T_pos energy))
         (real_opp (real_entropy_dist S real_sum_over_S p Hp))).
Proof.
  intros p Hp Hnormp Henergy Hkl.
  set (pT := real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy).
  set (HpT := real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                T T_pos energy).
  set (Sp := real_entropy_dist S real_sum_over_S p Hp).
  set (Spt := real_entropy_dist S real_sum_over_S pT HpT).
  set (KL := real_KL_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy p Hp).
  (* Step 1: equivalence between real_KL_temp and the KL-term sum. *)
  assert (Hbrid : real_eq KL
                    (real_sum_over_S (fun s : S =>
                       real_kl_term (p s) (pT s) (Hp s) (HpT s)))).
  { exact (real_KL_temp_kl_term_bridge S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext T T_pos energy p Hp). }
  (* Step 2: transport strict positivity to KL. *)
  assert (HKLpos : real_lt real_zero KL).
  { exact (RealSetoid.real_lt_compat real_zero real_zero
             (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
             KL
             (real_eq_refl real_zero)
             (real_eq_sym KL
                (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
                Hbrid)
             Hkl). }
  (* Step 3: temperature-indexed entropy deficit identity. *)
  assert (Hdef : real_eq (real_plus Spt (real_opp Sp)) KL).
  { exact (real_entropy_deficit_kl_temp S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
             T T_pos energy p Hp Hnormp Henergy). }
  (* Step 4: transport strict positivity to S[p_T] - S[p]. *)
  exact (RealSetoid.real_lt_compat real_zero real_zero
           KL (real_plus Spt (real_opp Sp))
           (real_eq_refl real_zero)
           (real_eq_sym (real_plus Spt (real_opp Sp)) KL Hdef) HKLpos).
Defined.

(* Strict KL positivity implies S[p] < S[p_T]. *)
Theorem t22b_not_optimal_of_kl_pos :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (real_sum_over_S (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
               T T_pos energy) ->
    real_lt real_zero
      (real_sum_over_S (fun s : S =>
         real_kl_term (p s)
           (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
              T T_pos energy s)
           (Hp s)
           (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
              T T_pos energy s))) ->
    real_lt (real_entropy_dist S real_sum_over_S p Hp)
            (real_entropy_dist S real_sum_over_S
               (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)
               (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                  T T_pos energy)).
Proof.
  intros p Hp Hnormp Henergy Hkl.
  apply (real_lt_zero_minus
           (real_entropy_dist S real_sum_over_S p Hp)
           (real_entropy_dist S real_sum_over_S
              (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
                 T T_pos energy)
              (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
                 T T_pos energy))).
  exact (t22b_entropy_deficit_pos_of_kl_pos p Hp Hnormp Henergy Hkl).
Defined.

End RealEntropyUniqueNeg.

(* Unidirectional list-domain divergence theorem: pointwise p <= p_T and strict apartness at s0. *)
Theorem t22b_entropy_strict_divergence_le :
  forall (X : Set) (l1 : list X) (s0 : X) (l2 : list X)
    (T : Real) (T_pos : real_lt real_zero T) (energy : X -> Real)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (t22b_list_sumf X l1 s0 l2 p) real_one ->
  real_eq (t22b_list_sumf X l1 s0 l2 (fun s : X => real_mult (p s) (energy s)))
          (real_energy_exp_temp X (t22b_list_sumf X l1 s0 l2)
             (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy) ->
  (forall s : X,
     real_le (p s)
             (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s)) ->
  (Or (real_lt (p s0)
               (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                  (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s0))
      (real_lt (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                  (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s0)
               (p s0))) ->
  real_lt
    (real_entropy_dist X (t22b_list_sumf X l1 s0 l2) p Hp)
    (real_entropy_dist X (t22b_list_sumf X l1 s0 l2)
       (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
          (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)
       (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l1 s0 l2)
          (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)).
Proof.
  intros X l1 s0 l2 T T_pos energy p Hp Hnormp Henergy Hpq Hdiv.
  (* Step 1: normalization of p_T on the nonempty list domain. *)
  assert (Hnormq : real_eq
                     (t22b_list_sumf X l1 s0 l2
                        (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                           (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy))
                     real_one).
  { exact (real_boltzmann_dist_temp_normalized X (t22b_list_sumf X l1 s0 l2)
             (t22b_list_sum_pos_w X l1 s0 l2)
             (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g (l1 ++ s0 :: l2) Hfg)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f (l1 ++ s0 :: l2))
             T T_pos energy). }
  (* Step 2: squeeze weak order and apartness to strict inequality at s0. *)
  assert (Hdiv' : real_lt (p s0)
                    (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                       (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s0)).
  { exact (t22b_lt_squeeze_le (p s0)
             (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s0)
             (Hpq s0) Hdiv). }
  (* Step 3: strict KL positivity from klst_kl_sum_strict. *)
  assert (Hkl : real_lt real_zero
                  (t22b_list_sumf X l1 s0 l2
                     (fun s : X =>
                        real_kl_term (p s)
                          (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                             (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s)
                          (Hp s)
                          (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l1 s0 l2)
                             (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s)))).
  { exact (klst_kl_sum_strict X l1 s0 l2 p
             (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)
             Hp
             (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l1 s0 l2)
                (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)
             Hpq Hnormp Hnormq Hdiv'). }
  (* Step 4: conclude S[p] < S[p_T]. *)
  exact (t22b_not_optimal_of_kl_pos X (t22b_list_sumf X l1 s0 l2)
           (t22b_list_sum_pos_w X l1 s0 l2)
           (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
              real_list_sum_ext X f g (l1 ++ s0 :: l2) Hfg)
           (fun (a : Real) (f : X -> Real) =>
              real_list_sum_linear X a f (l1 ++ s0 :: l2))
           (fun f g : X -> Real => real_list_sum_add X f g (l1 ++ s0 :: l2))
           T T_pos energy p Hp Hnormp Henergy Hkl).
Defined.

(* Bidirectional list-domain divergence theorem via klst_kl_energy_nonconst. *)
Theorem t22b_entropy_strict_divergence_or :
  forall (X : Set) (l1 : list X) (s0 : X) (l2 : list X)
    (T : Real) (T_pos : real_lt real_zero T) (energy : X -> Real)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (t22b_list_sumf X l1 s0 l2 p) real_one ->
  real_eq (t22b_list_sumf X l1 s0 l2 (fun s : X => real_mult (p s) (energy s)))
          (real_energy_exp_temp X (t22b_list_sumf X l1 s0 l2)
             (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy) ->
  (forall s : X,
     Or (real_le (p s)
                  (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                     (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s))
        (real_le (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                    (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s)
                 (p s))) ->
  (Or (real_lt (p s0)
               (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                  (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s0))
      (real_lt (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                  (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s0)
               (p s0))) ->
  real_lt
    (real_entropy_dist X (t22b_list_sumf X l1 s0 l2) p Hp)
    (real_entropy_dist X (t22b_list_sumf X l1 s0 l2)
       (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
          (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)
       (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l1 s0 l2)
          (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)).
Proof.
  intros X l1 s0 l2 T T_pos energy p Hp Hnormp Henergy Hpq Hdiv.
  assert (Hnormq : real_eq
                     (t22b_list_sumf X l1 s0 l2
                        (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                           (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy))
                     real_one).
  { exact (real_boltzmann_dist_temp_normalized X (t22b_list_sumf X l1 s0 l2)
             (t22b_list_sum_pos_w X l1 s0 l2)
             (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g (l1 ++ s0 :: l2) Hfg)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f (l1 ++ s0 :: l2))
             T T_pos energy). }
  assert (Hkl : real_lt real_zero
                  (t22b_list_sumf X l1 s0 l2
                     (fun s : X =>
                        real_kl_term (p s)
                          (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                             (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s)
                          (Hp s)
                          (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l1 s0 l2)
                             (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy s)))).
  { exact (klst_kl_energy_nonconst X l1 s0 l2 p
             (real_boltzmann_dist_temp X (t22b_list_sumf X l1 s0 l2)
                (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)
             Hp
             (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l1 s0 l2)
                (t22b_list_sum_pos_w X l1 s0 l2) T T_pos energy)
             Hpq Hnormp Hnormq Hdiv). }
  exact (t22b_not_optimal_of_kl_pos X (t22b_list_sumf X l1 s0 l2)
           (t22b_list_sum_pos_w X l1 s0 l2)
           (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
              real_list_sum_ext X f g (l1 ++ s0 :: l2) Hfg)
           (fun (a : Real) (f : X -> Real) =>
              real_list_sum_linear X a f (l1 ++ s0 :: l2))
           (fun f g : X -> Real => real_list_sum_add X f g (l1 ++ s0 :: l2))
           T T_pos energy p Hp Hnormp Henergy Hkl).
Defined.

(* Two-point boolean instance on [true; false] with s0 = true. *)
Theorem t22b_entropy_strict_divergence_bool :
  forall (energy : bool -> Real) (T : Real) (T_pos : real_lt real_zero T)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
  real_eq (t22_bool_sumf p) real_one ->
  real_eq (t22_bool_sumf (fun s : bool => real_mult (p s) (energy s)))
          (real_energy_exp_temp bool t22_bool_sumf t22_bool_sum_pos T T_pos energy) ->
  (forall s : bool,
     Or (real_le (p s)
                  (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                     T T_pos energy s))
        (real_le (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                    T T_pos energy s)
                 (p s))) ->
  (Or (real_lt (p true)
               (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                  T T_pos energy true))
      (real_lt (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                  T T_pos energy true)
               (p true))) ->
  real_lt
    (real_entropy_dist bool t22_bool_sumf p Hp)
    (real_entropy_dist bool t22_bool_sumf
       (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
          T T_pos energy)
       (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
          T T_pos energy)).
Proof.
  intros energy T T_pos p Hp Hnormp Henergy Hpq Hdiv.
  assert (Hnormq : real_eq
                     (t22_bool_sumf
                        (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                           T T_pos energy))
                     real_one).
  { exact (real_boltzmann_dist_temp_normalized bool t22_bool_sumf t22_bool_sum_pos
             t22_bool_sum_ext t22_bool_sum_linear T T_pos energy). }
  assert (Hkl : real_lt real_zero
                  (t22_bool_sumf
                     (fun s : bool =>
                        real_kl_term (p s)
                          (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                             T T_pos energy s)
                          (Hp s)
                          (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
                             T T_pos energy s)))).
  { exact (klst_kl_energy_nonconst bool [] true [false] p
             (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                T T_pos energy)
             Hp
             (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
                T T_pos energy)
             Hpq Hnormp Hnormq Hdiv). }
  exact (t22b_not_optimal_of_kl_pos bool t22_bool_sumf t22_bool_sum_pos
           t22_bool_sum_ext t22_bool_sum_linear t22_bool_sum_add
           T T_pos energy p Hp Hnormp Henergy Hkl).
Defined.

(* Combined Set-level product theorem pairing direct uniqueness and contrapositive divergence. *)
Theorem t22b_entropy_max_unique_neg :
  forall (energy : bool -> Real) (T : Real) (T_pos : real_lt real_zero T)
    (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
  real_eq (t22_bool_sumf p) real_one ->
  real_eq (t22_bool_sumf (fun s : bool => real_mult (p s) (energy s)))
          (real_energy_exp_temp bool t22_bool_sumf t22_bool_sum_pos T T_pos energy) ->
  prod
    (real_eq (real_entropy_dist bool t22_bool_sumf p Hp)
             (real_entropy_dist bool t22_bool_sumf
                (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                   T T_pos energy)
                (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
                   T T_pos energy)) ->
     forall s : bool,
       real_eq (p s)
               (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                  T T_pos energy s))
    ((forall s : bool,
        Or (real_le (p s)
                     (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                        T T_pos energy s))
           (real_le (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                       T T_pos energy s)
                    (p s))) ->
     Or (real_lt (p true)
                 (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                    T T_pos energy true))
        (real_lt (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                    T T_pos energy true)
                 (p true)) ->
     real_lt (real_entropy_dist bool t22_bool_sumf p Hp)
             (real_entropy_dist bool t22_bool_sumf
                (real_boltzmann_dist_temp bool t22_bool_sumf t22_bool_sum_pos
                   T T_pos energy)
                (real_boltzmann_dist_temp_pos bool t22_bool_sumf t22_bool_sum_pos
                   T T_pos energy))).
Proof.
  intros energy T T_pos p Hp Hnormp Henergy.
  split.
  - exact (t22_entropy_max_unique_temp_bool energy T T_pos p Hp Hnormp Henergy).
  - exact (t22b_entropy_strict_divergence_bool energy T T_pos p Hp Hnormp Henergy).
Defined.
