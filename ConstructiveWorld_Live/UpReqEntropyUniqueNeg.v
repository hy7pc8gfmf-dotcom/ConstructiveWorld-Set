(* ========================================================================= *)
(* Module   : UpReqEntropyUniqueNeg                                          *)
(* Mission. Entropy-maximization uniqueness at the temperature machine:      *)
(*   (1) the bool two-point sum machine (t22_bool_sum family), the equal-entropy  *)
(*   core (t22_entropy_eq_kl_zero/_KL_zero) and pointwise maximizer ==       *)
(*   Boltzmann on the bool carrier; (2) nine log-compatibility closure       *)
(*   certificates with named downstream Real instantiations (t26_s1..s9);    *)
(*   (3) the explicit-divergence contrapositive chain on list and bool       *)
(*   carriers: weak-order squeeze, sum positivity, KL>0 implies strict       *)
(*   entropy deficit and non-optimality, strict divergence (the t22b family).  *)
(* Dependencies. S01..S15 base chain, UpReqTempDefs, UpReqEntropyDeficitTemp, *)
(*   UpReqKLSTangent, G08_Gibbs, UpRealLeB, G05_LogSmall, G07_KLWall,        *)
(*   UpReqAlgebra, UpReqAlign, UpReqAlign2, UpReqAlign3, UpReqU2,            *)
(*   UpReqFEPAttn; Stdlib List.                                             *)
(* References. The Gibbs variational principle (the Boltzmann distribution   *)
(*   uniquely maximizes entropy at fixed mean energy; strict loss on strict  *)
(*   divergence); the UpReqTempDefs temperature family; G07_KLWall.          *)
(* Constructivity. All conclusion faces Set-carried: real_lt/real_eq/        *)
(*   real_le and the interface req/lt/le are Set-valued; Or/Not the Set-     *)
(*   level forms; zero axioms, zero classical logic, zero admits; every      *)
(*   constant ends in Defined, no Qed face exists (no statement face is      *)
(*   Prop). Prop occurs only in proof bodies (the dependency premise         *)
(*   l <> nil discharged by list constructor discrimination) and in the      *)
(*   mirrored interface premise (post_aud s = true); generic sum lemmas      *)
(*   enter only via concrete carrier specializations; no vm_compute.         *)
(* Build. coqc -native-compiler no -q -Q <Live root> (empty logical path)    *)
(*   UpReqEntropyUniqueNeg.v; one Print Assumptions per theorem, each        *)
(*   Closed under the global context.                                        *)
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
Require Import G07_KLWall.
Require Import UpReqAlgebra.
Require Import UpReqAlign.
Require Import UpReqAlign2.
Require Import UpReqAlign3.
Require Import UpReqU2.
Require Import UpReqFEPAttn.

From Stdlib Require Import List.
Import ListNotations.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Part 1 opener: the concrete bool two-point carrier (sum face = table  *)
(* sum over [true; false]).                                              *)
(* ============================================================ *)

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

(* ============================================================ *)
(* Section RealEntropyUniqueTemp: the sum interface / temperature / energy  *)
(* argument spine, matching the UpReqTempDefs section name and variable    *)
(* order (so the temperature-family members apply at full arity).          *)
(* ============================================================ *)
Section RealEntropyUniqueTemp.

Variable S : Type.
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

(* ---------------------------------------------------------- *)
(* Piece 0: the tangent equation predicate (pointwise conclusion face of   *)
(*   the explicit interface form; Set-valued real_eq shape). The pointwise *)
(*   statement consumed by the injectivity of log:                         *)
(*   log(p_T(s)/p(s)) == p_T(s)/p(s) - 1.                                  *)
(* ---------------------------------------------------------- *)
Definition t22_tangent_eq
  (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)) (s : S) :=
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

(* ---------------------------------------------------------- *)
(* Piece 1: the equal-value kernel (all Real): equal energy + equal entropy *)
(*   imply the summed KL term vanishes.                                    *)
(*   Chain: the temperature-version entropy deficit identity (main theorem *)
(*   of UpReqEntropyDeficitTemp, applied at full 13-argument arity) then    *)
(*   equal-entropy transport + real_plus_opp (the minus_self_zero slot),   *)
(*   giving KL == 0, then the bridge (piece 5 of the same file) transports  *)
(*   to the summed real_kl_term face.                                      *)
(* ---------------------------------------------------------- *)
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
  (* Step 1: the temperature-version entropy deficit identity (main theorem *)
  (* at full 13-argument arity; the real_minus_r slot unfolds definitionally *)
  (* to real_plus Spt (real_opp Sp)). *)
  assert (Hdef : real_eq (real_plus Spt (real_opp Sp)) KL).
  { exact (real_entropy_deficit_kl_temp S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
             T T_pos energy p Hp Hnp Henergy). }
  (* Step 2: equal entropy implies S[p_T] - S[p] == 0 (minus_self_zero slot: *)
  (* equal-entropy transport + real_plus_opp; the transport pair sits at     *)
  (* (Spt, Sp), the residual term verbatim). *)
  assert (Hmz : real_eq (real_plus Spt (real_opp Sp)) real_zero).
  { apply (real_eq_trans
             (real_plus Spt (real_opp Sp))
             (real_plus Sp (real_opp Sp)) real_zero).
    - exact (RealSetoid.real_eq_plus_compat_adapt Spt Sp
               (real_opp Sp) (real_opp Sp)
               (real_eq_sym Sp Spt Hent) (real_eq_refl (real_opp Sp))).
    - exact (real_plus_opp Sp). }
  (* Step 3: KL == 0 (transitivity through the deficit identity). *)
  assert (Hkl : real_eq KL real_zero).
  { exact (real_eq_trans KL (real_plus Spt (real_opp Sp)) real_zero
             (real_eq_sym (real_plus Spt (real_opp Sp)) KL Hdef) Hmz). }
  (* Step 4: the bridge (9-argument arity) transports to the summed        *)
  (* real_kl_term face. *)
  apply (real_eq_trans
           (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
           KL real_zero).
  - exact (real_eq_sym KL
             (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
             (real_KL_temp_kl_term_bridge S real_sum_over_S real_sum_pos_preserved
                real_sum_over_S_ext T T_pos energy p Hp)).
  - exact Hkl.
Defined.

(* ---------------------------------------------------------- *)
(* Piece 1b: the equal-value kernel in KL form.                            *)
(* ---------------------------------------------------------- *)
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

(* ---------------------------------------------------------- *)
(* Piece 2: attainability form (a) - the explicit-interface premise shape   *)
(*   (abstract carrier). Equal energy + equal entropy (hence the summed KL  *)
(*   term vanishes, Piece 1) + the explicit interface premise (the summed   *)
(*   KL term vanishes implies the pointwise tangent equation, Piece 0)      *)
(*   imply pointwise p s == p_T s, unconditionally, via log injectivity and *)
(*   the unit-ratio cancellation.                                           *)
(* ---------------------------------------------------------- *)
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
    (* explicit interface premise slot (honest interface): the summed KL
       term vanishes implies the pointwise tangent equation. *)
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
  (* Step 1: the equal-value kernel (Piece 1): the summed KL term vanishes. *)
  assert (Hkl0 : real_eq
                   (real_sum_over_S (fun s0 : S => real_kl_term (p s0) (pT s0)
                                       (Hp s0) (HpT s0)))
                   real_zero).
  { exact (t22_entropy_eq_kl_zero p Hp Hnp Henergy Hent). }
  (* Step 2: the tangent equation gives the unit ratio, by log injectivity. *)
  assert (Hu1 : real_eq (real_mult (pT s) (real_inv_pos (p s) (Hp s))) real_one).
  { apply (t1_log_eq_linear_inject
             (real_mult (pT s) (real_inv_pos (p s) (Hp s)))
             (real_mult_positive (pT s) (real_inv_pos (p s) (Hp s))
                (HpT s) (real_inv_pos_pos (p s) (Hp s)))). (* arity: u Hu *)
    exact (Htan0 Hkl0 s). }
  (* Step 3: unit ratio implies p s == p_T s (ratio-one cancellation). *)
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

(* ============================================================ *)
(* Piece 3: attainability form (a) completed on the bool carrier - the      *)
(* zero-interface-premise shape. The pointwise equality p == p_T follows    *)
(* directly from the vanishing summed KL term: the termwise clamp family    *)
(* of the Gibbs machinery supplies the vanishing-sum-implies-vanishing-     *)
(* terms extraction, and the injection slot is provided unconditionally by  *)
(* the log-linear injectivity lemma.                                        *)
(* ============================================================ *)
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

(* ============================================================ *)
(* Part A: nine log-compatibility closure certificates at the Real layer    *)
(*   (same-shape batch), then named downstream Real instantiations.         *)
(*   Statement shape (the source face of the dependency bridge):            *)
(*         RIS := the Real instance of the enhanced setoid interface.       *)
(* ============================================================ *)

(* Slot s1: UpReqAlgebra ReqLogBridge. *)
Theorem t26_s1_algebra_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s2: UpReqAlign ReqAlignCore. *)
Theorem t26_s2_align_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s3: UpReqAlign ReqKLProjection. *)
Theorem t26_s3_alignklp_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s4: UpReqAlign2 Req2AlignCore. *)
Theorem t26_s4_align2_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s5: UpReqAlign3 Req3AlignCore. *)
Theorem t26_s5_align3_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s6: UpReqU2 ReqU2FixedPoint. *)
Theorem t26_s6_u2_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s7: UpReqFEPAttn ReqFEPAttn. *)
Theorem t26_s7_fepattn_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s8: UpReqFEPAttn ReqFEPLogZ. *)
Theorem t26_s8_feplogz_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* Slot s9: the AlignGapReq face; certificate via the Real-layer log        *)
(*   compatibility lemma (slot carrier independent).                        *)
Theorem t26_s9_alignid_log_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* ============================================================ *)
(* Part B: the bool two-point sum carrier face (the sumf supply slot for    *)
(*   the downstream instantiations).                                       *)
(*   The carrier reuses t22_bool_sumf (= real_list_sum bool f [true;false], *)
(*   the temp section of this file); the raw real_eq/real_lt hypotheses    *)
(*   with all four structural lemmas on the same plate.                    *)
(* ============================================================ *)

Definition t26_bsum (f : bool -> Real) : Real := t22_bool_sumf f.

(* ============================================================ *)
(* Part C: named downstream Real-layer instantiations. The compat slot is   *)
(*   fed by the log-compatibility certificate (Part A s-batch); the         *)
(*   log_inv_exp_neg slot is fed by its certificate; sum-face slots of      *)
(*   interface type are fed by the concrete bool carrier of Part B.         *)
(* ============================================================ *)

(* ---- s1 UpReqAlgebra ReqLogBridge (named members req_log_inv_one_inv,   *)
(*      req_log_div; this dependency has no section premises beyond the    *)
(*      compat slot, applied with all-concrete arguments). ---- *)

Theorem t26_s1_req_log_inv_one_inv :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlgebra.req_log_inv_one_inv logd_log_compat_real x Hx).
Defined.

Theorem t26_s1_req_log_div :
  forall (a b : Real) (Ha : lt zero a) (Hb : lt zero b),
    req (log (mult a (inv_pos b Hb))
             (mult_positive a (inv_pos b Hb) Ha (inv_pos_pos b Hb)))
        (req_minus (log a Ha) (log b Hb)).
Proof.
  intros a b Ha Hb.
  exact (UpReqAlgebra.req_log_div logd_log_compat_real a b Ha Hb).
Defined.

(* ---- s2 UpReqAlign ReqAlignCore (named member req_free_energy_align_ext; *)
(*      carrier S := bool, sumf := t26_bsum; the sum_ext slot interface-    *)
(*      typed over the concrete carrier). ---- *)

Theorem t26_s2_req_free_energy_align_ext :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (reward : bool -> Real) (beta : Real)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, lt zero (pi_ref s))
    (f g : bool -> Real)
    (Hf : UpReqAlign.pos_dist bool f) (Hg : UpReqAlign.pos_dist bool g),
    (forall s : bool, req (f s) (g s)) ->
    req (UpReqAlign.F_align_req bool t26_bsum reward beta pi_ref pi_ref_pos f Hf)
        (UpReqAlign.F_align_req bool t26_bsum reward beta pi_ref pi_ref_pos g Hg).
Proof.
  intros sum_ext reward beta pi_ref pi_ref_pos f g Hf Hg Hfg.
  exact (UpReqAlign.req_free_energy_align_ext bool t26_bsum sum_ext
           logd_log_compat_real
           reward beta pi_ref pi_ref_pos f g Hf Hg Hfg).
Defined.

(* ---- s3 UpReqAlign ReqKLProjection (named members rkl_log_inv_one_inv    *)
(*      and req_log_proj_pass; the latter carries no sum slot, all          *)
(*      concrete). ---- *)

Theorem t26_s3_rkl_log_inv_one_inv :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlign.rkl_log_inv_one_inv logd_log_compat_real x Hx).
Defined.

Theorem t26_s3_req_log_proj_pass :
  forall (post_aud : bool -> bool) (p : bool -> Real)
    (Hp_pos : forall s : bool, lt zero (p s))
    (HZ : lt zero (UpReqAlign.Z_aud_req bool t26_bsum post_aud p))
    (s : bool) (E : post_aud s = true),
    req (log (UpReqAlign.projected_distribution_req bool t26_bsum post_aud p HZ s)
             (UpReqAlign.req_projected_pass_pos bool t26_bsum post_aud p Hp_pos HZ s E))
        (plus (log (p s) (Hp_pos s))
              (log (inv_pos (UpReqAlign.Z_aud_req bool t26_bsum post_aud p) HZ)
                   (inv_pos_pos (UpReqAlign.Z_aud_req bool t26_bsum post_aud p) HZ))).
Proof.
  intros post_aud p Hp_pos HZ s E.
  exact (UpReqAlign.req_log_proj_pass bool t26_bsum logd_log_compat_real
           post_aud p Hp_pos HZ s E).
Defined.

(* ---- s4 UpReqAlign2 Req2AlignCore (named member req2_log_inv_one_inv) -- *)

Theorem t26_s4_req2_log_inv_one_inv :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlign2.req2_log_inv_one_inv logd_log_compat_real x Hx).
Defined.

(* ---- s5 UpReqAlign3 Req3AlignCore (named members r2_log_inv_opp and      *)
(*      w_F_t_rel_decomp; the latter carries four sum slots of interface    *)
(*      type plus the log_inv_exp_neg slot, all fed explicitly). ---- *)

Theorem t26_s5_r2_log_inv_opp :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (UpReqAlign3.r2_log_inv_opp logd_log_compat_real x Hx).
Defined.

Theorem t26_s5_w_F_t_rel_decomp :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (sum_add : forall f g : bool -> Real,
            req (t26_bsum (fun s => plus (f s) (g s)))
                (plus (t26_bsum f) (t26_bsum g)))
    (sum_linear : forall (a : Real) (f : bool -> Real),
            req (t26_bsum (fun s => mult a (f s))) (mult a (t26_bsum f)))
    (sum_pos : forall f : bool -> Real,
            (forall s : bool, lt zero (f s)) -> lt zero (t26_bsum f))
    (reward : bool -> Real) (beta : Real)
    (beta_pos : lt zero beta)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, lt zero (pi_ref s))
    (eta : Real)
    (pi_t : bool -> Real) (Hpi_t : UpReqAlign3.pos3 bool pi_t),
    UpReqAlign3.nrm bool t26_bsum pi_t ->
    req (UpReqAlign3.FE bool t26_bsum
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
  exact (UpReqAlign3.w_F_t_rel_decomp bool t26_bsum sum_ext sum_add sum_linear
           sum_pos
           logd_log_compat_real logd_log_inv_exp_neg_real
           reward beta beta_pos pi_ref pi_ref_pos eta pi_t Hpi_t Hnrm).
Defined.

(* ---- s6 UpReqU2 ReqU2FixedPoint (named member r2u_FA_witness_ext) ---- *)

Theorem t26_s6_r2u_FA_witness_ext :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (reward : bool -> Real) (beta : Real)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, lt zero (pi_ref s))
    (p : bool -> Real) (Hp Hq : UpReqU2.pos3 bool p),
    req (UpReqU2.FA bool t26_bsum reward beta pi_ref pi_ref_pos p Hp)
        (UpReqU2.FA bool t26_bsum reward beta pi_ref pi_ref_pos p Hq).
Proof.
  intros sum_ext reward beta pi_ref pi_ref_pos p Hp Hq.
  exact (UpReqU2.r2u_FA_witness_ext bool t26_bsum sum_ext logd_log_compat_real
           reward beta pi_ref pi_ref_pos p Hp Hq).
Defined.

(* ---- s7 UpReqFEPAttn ReqFEPAttn (named member req_fep_F_ext) ---- *)

Theorem t26_s7_req_fep_F_ext :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (z : bool -> Real) (T : Real) (p q : bool -> Real)
    (Hp : forall s : bool, lt zero (p s))
    (Hq : forall s : bool, lt zero (q s)),
    req (t26_bsum p) one ->
    req (t26_bsum q) one ->
    (forall s : bool, req (p s) (q s)) ->
    req (UpReqFEPAttn.F_attn bool t26_bsum z T p Hp)
        (UpReqFEPAttn.F_attn bool t26_bsum z T q Hq).
Proof.
  intros sum_ext z T p q Hp Hq Hnp Hnq Hpq.
  exact (UpReqFEPAttn.req_fep_F_ext bool t26_bsum sum_ext logd_log_compat_real
           z T p q Hp Hq Hnp Hnq Hpq).
Defined.

(* ---- s8 UpReqFEPAttn ReqFEPLogZ (named member req_fep_F_ext_logz) ---- *)

Theorem t26_s8_req_fep_F_ext_logz :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (z : bool -> Real) (T : Real) (p q : bool -> Real)
    (Hp : forall s : bool, lt zero (p s))
    (Hq : forall s : bool, lt zero (q s)),
    (forall s : bool, req (p s) (q s)) ->
    req (UpReqFEPAttn.lz_F_attn bool t26_bsum z T p Hp)
        (UpReqFEPAttn.lz_F_attn bool t26_bsum z T q Hq).
Proof.
  intros sum_ext z T p q Hp Hq Hpq.
  exact (UpReqFEPAttn.req_fep_F_ext_logz bool t26_bsum sum_ext
           logd_log_compat_real
           z T p q Hp Hq Hpq).
Defined.

(* ---- s9 the AlignGapReq face: the single-step gap decomposition and the  *)
(*      suboptimality-gap theorems of UpReqAlign3 Req3AlignCore (the        *)
(*      named members w_gap_base / w_subgap_base of the same development    *)
(*      are delta-transparent restatements of exactly these two theorems at *)
(*      identically defined wrappers; the former carries four sum slots of  *)
(*      interface type plus the log_inv_exp_neg slot, all fed explicitly) --*)

Theorem t26_s9_w_gap_base :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (sum_add : forall f g : bool -> Real,
            req (t26_bsum (fun s => plus (f s) (g s)))
                (plus (t26_bsum f) (t26_bsum g)))
    (sum_linear : forall (a : Real) (f : bool -> Real),
            req (t26_bsum (fun s => mult a (f s))) (mult a (t26_bsum f)))
    (sum_pos : forall f : bool -> Real,
            (forall s : bool, lt zero (f s)) -> lt zero (t26_bsum f))
    (reward : bool -> Real) (beta : Real)
    (beta_pos : lt zero beta)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, lt zero (pi_ref s))
    (eta : Real) (eta_pos : lt zero eta)
    (pi_t : bool -> Real) (Hpi_t : UpReqAlign3.pos3 bool pi_t),
    UpReqAlign3.nrm bool t26_bsum pi_t ->
    req (req_minus
           (UpReqAlign3.JJ bool t26_bsum reward beta pi_ref pi_ref_pos
              (UpReqAlign3.NPX bool t26_bsum sum_pos reward beta beta_pos
                 pi_ref pi_ref_pos eta pi_t Hpi_t)
              (UpReqAlign3.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                 pi_ref pi_ref_pos eta pi_t Hpi_t))
           (UpReqAlign3.JJ bool t26_bsum reward beta pi_ref pi_ref_pos pi_t Hpi_t))
        (mult beta
           (plus (mult (req_minus (inv_pos eta eta_pos) one)
                    (UpReqAlign3.KLE bool t26_bsum
                       (UpReqAlign3.NPX bool t26_bsum sum_pos reward beta beta_pos
                          pi_ref pi_ref_pos eta pi_t Hpi_t)
                       pi_t
                       (UpReqAlign3.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                          pi_ref pi_ref_pos eta pi_t Hpi_t)
                       Hpi_t))
                 (mult (inv_pos eta eta_pos)
                    (UpReqAlign3.KLE bool t26_bsum pi_t
                       (UpReqAlign3.NPX bool t26_bsum sum_pos reward beta beta_pos
                          pi_ref pi_ref_pos eta pi_t Hpi_t)
                       Hpi_t
                       (UpReqAlign3.npx_pos bool t26_bsum sum_pos reward beta beta_pos
                          pi_ref pi_ref_pos eta pi_t Hpi_t))))).
Proof.
  intros sum_ext sum_add sum_linear sum_pos
         reward beta beta_pos pi_ref pi_ref_pos eta eta_pos pi_t Hpi_t Hnrm.
  exact (UpReqAlign3.r2_gap_diff bool t26_bsum sum_ext sum_add sum_linear
           sum_pos
           logd_log_compat_real logd_log_inv_exp_neg_real
           reward beta beta_pos pi_ref pi_ref_pos eta eta_pos pi_t Hpi_t Hnrm).
Defined.

Theorem t26_s9_w_subgap_base :
  forall (sum_ext : forall f g : bool -> Real,
            (forall s : bool, req (f s) (g s)) ->
            req (t26_bsum f) (t26_bsum g))
    (sum_add : forall f g : bool -> Real,
            req (t26_bsum (fun s => plus (f s) (g s)))
                (plus (t26_bsum f) (t26_bsum g)))
    (sum_linear : forall (a : Real) (f : bool -> Real),
            req (t26_bsum (fun s => mult a (f s))) (mult a (t26_bsum f)))
    (reward : bool -> Real) (beta : Real)
    (beta_pos : lt zero beta)
    (pi_ref : bool -> Real)
    (pi_ref_pos : forall s : bool, lt zero (pi_ref s))
    (ZAL_pos : lt zero
                 (UpReqAlign3.ZAL bool t26_bsum reward beta beta_pos pi_ref))
    (p : bool -> Real) (Hp : UpReqAlign3.pos3 bool p),
    UpReqAlign3.nrm bool t26_bsum p ->
    req (req_minus
           (UpReqAlign3.JJ bool t26_bsum reward beta pi_ref pi_ref_pos
              (UpReqAlign3.PSTR bool t26_bsum reward beta beta_pos pi_ref ZAL_pos)
              (UpReqAlign3.PSTR_pos bool t26_bsum reward beta beta_pos pi_ref
                 pi_ref_pos ZAL_pos))
           (UpReqAlign3.JJ bool t26_bsum reward beta pi_ref pi_ref_pos p Hp))
        (mult beta
           (UpReqAlign3.KLE bool t26_bsum p
              (UpReqAlign3.PSTR bool t26_bsum reward beta beta_pos pi_ref ZAL_pos)
              Hp
              (UpReqAlign3.PSTR_pos bool t26_bsum reward beta beta_pos pi_ref
                 pi_ref_pos ZAL_pos))).
Proof.
  intros sum_ext sum_add sum_linear
         reward beta beta_pos pi_ref pi_ref_pos ZAL_pos p Hp Hnrm.
  exact (UpReqAlign3.r2_rlhf_suboptimality_gap bool t26_bsum sum_ext sum_add
           sum_linear
           logd_log_compat_real logd_log_inv_exp_neg_real
           reward beta beta_pos pi_ref pi_ref_pos ZAL_pos p Hp Hnrm).
Defined.

(* ============================================================ *)
(* Part 3 opener: real_le a b (the Set-layer Or (real_lt a b) (real_eq a b)) *)
(* plus a divergence Or witness implies real_lt a b. Three branches: the    *)
(* strict branch directly; the equality branch with a forward strict        *)
(* witness directly; the equality branch with a backward strict witness     *)
(* transported by real_lt_compat and closed by irreflexivity (the symmetric *)
(* branch is absorbed inside).                                              *)
(* ============================================================ *)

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

(* Symmetric companion: the reversed weak order (real_le b a) plus the     *)
(* divergence Or witness imply the backward strict order. *)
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

(* ============================================================ *)
(* Piece N0b: list-carrier sum positivity (the list l1 ++ s0 :: l2 is       *)
(* non-empty; the structural slot is discharged inside).                    *)
(* ============================================================ *)

Lemma t22b_list_sum_pos_ne :
  forall (X : Type) (l₁ : list X) (s₀ : X) (l₂ : list X) (f : X -> Real),
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (real_list_sum X f (l₁ ++ s₀ :: l₂)).
Proof.
  intros X l₁ s₀ l₂ f Hf.
  apply (real_list_sum_pos X f (l₁ ++ s₀ :: l₂) Hf).
  intro Hc. destruct l₁.
  - discriminate Hc.
  - discriminate Hc.
Defined.

(* The list-carrier sum face and the positivity structural slot (shared    *)
(* instantiation of piece N1, no interface premises). *)
Definition t22b_list_sumf (X : Type) (l₁ : list X) (s₀ : X) (l₂ : list X) :
  (X -> Real) -> Real :=
  fun f : X -> Real => real_list_sum X f (l₁ ++ s₀ :: l₂).

Definition t22b_list_sum_pos_w (X : Type) (l₁ : list X) (s₀ : X) (l₂ : list X) :
  forall f : X -> Real,
    (forall s : X, real_lt real_zero (f s)) ->
    real_lt real_zero (t22b_list_sumf X l₁ s₀ l₂ f) :=
  fun (f : X -> Real) (Hf : forall s : X, real_lt real_zero (f s)) =>
    t22b_list_sum_pos_ne X l₁ s₀ l₂ f Hf.

(* ============================================================ *)
(* Section RealEntropyUniqueNeg: the sum interface / temperature / energy   *)
(* argument spine, matching the UpReqTempDefs section name and variable    *)
(* order (so both temperature-family members apply at full arity; members  *)
(* defined earlier in the same section are used at their own universal      *)
(* shapes).                                                                *)
(* ============================================================ *)
Section RealEntropyUniqueNeg.

Variable S : Type.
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

(* ---------------------------------------------------------- *)
(* Piece N1a: the strict entropy deficit tail - a positive summed KL term   *)
(*   implies a strictly positive entropy deficit S[p_T] - S[p].             *)
(*   Chain: the KL distributional bridge (the canonical sum-zero normal     *)
(*   form) then transport by real_lt_compat, giving KL > 0; the entropy     *)
(*   deficit identity (real_minus_r unfolds definitionally to               *)
(*   real_plus Spt (real_opp Sp)); transport again gives the strict deficit. *)
(* ---------------------------------------------------------- *)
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
  (* Step 1: the KL distributional bridge (9-argument arity). *)
  assert (Hbrid : real_eq KL
                    (real_sum_over_S (fun s : S =>
                       real_kl_term (p s) (pT s) (Hp s) (HpT s)))).
  { exact (real_KL_temp_kl_term_bridge S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext T T_pos energy p Hp). }
  (* Step 2: KL > 0 (transported along the bridge from the summed face). *)
  assert (HKLpos : real_lt real_zero KL).
  { exact (RealSetoid.real_lt_compat real_zero real_zero
             (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
             KL
             (real_eq_refl real_zero)
             (real_eq_sym KL
                (real_sum_over_S (fun s : S => real_kl_term (p s) (pT s) (Hp s) (HpT s)))
                Hbrid)
             Hkl). }
  (* Step 3: the entropy deficit identity (13-argument arity;              *)
  (* real_minus_r unfolds definitionally to real_plus Spt (real_opp Sp)). *)
  assert (Hdef : real_eq (real_plus Spt (real_opp Sp)) KL).
  { exact (real_entropy_deficit_kl_temp S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
             T T_pos energy p Hp Hnormp Henergy). }
  (* Step 4: transport along the deficit identity: S[p_T] - S[p] > 0. *)
  exact (RealSetoid.real_lt_compat real_zero real_zero
           KL (real_plus Spt (real_opp Sp))
           (real_eq_refl real_zero)
           (real_eq_sym (real_plus Spt (real_opp Sp)) KL Hdef) HKLpos).
Defined.

(* ---------------------------------------------------------- *)
(* Piece N1b: the non-optimality tail - a positive summed KL term implies   *)
(*   S[p] < S[p_T] (strictly smaller entropy).                              *)
(*   One hop: real_lt_zero_minus (0 < y - x implies x < y, same witness).   *)
(* ---------------------------------------------------------- *)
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

(* ============================================================ *)
(* Piece N2: attainability form (b), one-sided comparable version (list     *)
(*   carrier, klst_kl_sum_strict input). Termwise p <= p_T (honest          *)
(*   interface premise) plus a divergence Or witness at s0 gives, through   *)
(*   the squeeze, the forward strict witness, hence KL > 0 (G07), hence     *)
(*   piece N1b, hence p is not optimal.                                     *)
(*   Direction alignment: the G07 lemma consumes p <= q with p s0 < q s0;   *)
(*   here p := p and q := p_T, matching the sign of the entropy deficit     *)
(*   identity KL(p || p_T).                                                 *)
(* ============================================================ *)
Theorem t22b_entropy_strict_divergence_le :
  forall (X : Type) (l₁ : list X) (s₀ : X) (l₂ : list X)
    (T : Real) (T_pos : real_lt real_zero T) (energy : X -> Real)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (t22b_list_sumf X l₁ s₀ l₂ p) real_one ->
  real_eq (t22b_list_sumf X l₁ s₀ l₂ (fun s : X => real_mult (p s) (energy s)))
          (real_energy_exp_temp X (t22b_list_sumf X l₁ s₀ l₂)
             (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy) ->
  (forall s : X,
     real_le (p s)
             (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s)) ->
  (Or (real_lt (p s₀)
               (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                  (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s₀))
      (real_lt (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                  (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s₀)
               (p s₀))) ->
  real_lt
    (real_entropy_dist X (t22b_list_sumf X l₁ s₀ l₂) p Hp)
    (real_entropy_dist X (t22b_list_sumf X l₁ s₀ l₂)
       (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
          (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)
       (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l₁ s₀ l₂)
          (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)).
Proof.
  intros X l₁ s₀ l₂ T T_pos energy p Hp Hnormp Henergy Hpq Hdiv.
  (* Step 1: normalization of p_T (list-carrier instance, 8-argument arity). *)
  assert (Hnormq : real_eq
                     (t22b_list_sumf X l₁ s₀ l₂
                        (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                           (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy))
                     real_one).
  { exact (real_boltzmann_dist_temp_normalized X (t22b_list_sumf X l₁ s₀ l₂)
             (t22b_list_sum_pos_w X l₁ s₀ l₂)
             (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g (l₁ ++ s₀ :: l₂) Hfg)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f (l₁ ++ s₀ :: l₂))
             T T_pos energy). }
  (* Step 2: the strict squeeze (piece N0): the divergence Or witness gives *)
  (* the forward strict witness. *)
  assert (Hdiv' : real_lt (p s₀)
                    (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                       (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s₀)).
  { exact (t22b_lt_squeeze_le (p s₀)
             (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s₀)
             (Hpq s₀) Hdiv). }
  (* Step 3: KL > 0 (explicit application of the G07 strict lemma: termwise *)
  (* p <= p_T with strictness at s0). *)
  assert (Hkl : real_lt real_zero
                  (t22b_list_sumf X l₁ s₀ l₂
                     (fun s : X =>
                        real_kl_term (p s)
                          (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                             (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s)
                          (Hp s)
                          (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l₁ s₀ l₂)
                             (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s)))).
  { exact (klst_kl_sum_strict X l₁ s₀ l₂ p
             (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)
             Hp
             (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l₁ s₀ l₂)
                (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)
             Hpq Hnormp Hnormq Hdiv'). }
  (* Step 4: non-optimality (piece N1b at the list instance: KL > 0 gives   *)
  (* strictly smaller entropy). *)
  exact (t22b_not_optimal_of_kl_pos X (t22b_list_sumf X l₁ s₀ l₂)
           (t22b_list_sum_pos_w X l₁ s₀ l₂)
           (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
              real_list_sum_ext X f g (l₁ ++ s₀ :: l₂) Hfg)
           (fun (a : Real) (f : X -> Real) =>
              real_list_sum_linear X a f (l₁ ++ s₀ :: l₂))
           (fun f g : X -> Real => real_list_sum_add X f g (l₁ ++ s₀ :: l₂))
           T T_pos energy p Hp Hnormp Henergy Hkl).
Defined.

(* ============================================================ *)
(* Piece N3: attainability form (b), two-sided witness version (list        *)
(*   carrier, klst_kl_energy_nonconst input). Termwise two-sided            *)
(*   comparability (Or-carried, honest interface slot) plus a divergence Or *)
(*   witness at s0: the explicit application of the G07 two-sided lemma      *)
(*   (the q > p branch is absorbed inside that lemma, no squeeze needed),   *)
(*   hence KL > 0, hence piece N1b, hence p is not optimal.                 *)
(* ============================================================ *)
Theorem t22b_entropy_strict_divergence_or :
  forall (X : Type) (l₁ : list X) (s₀ : X) (l₂ : list X)
    (T : Real) (T_pos : real_lt real_zero T) (energy : X -> Real)
    (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)),
  real_eq (t22b_list_sumf X l₁ s₀ l₂ p) real_one ->
  real_eq (t22b_list_sumf X l₁ s₀ l₂ (fun s : X => real_mult (p s) (energy s)))
          (real_energy_exp_temp X (t22b_list_sumf X l₁ s₀ l₂)
             (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy) ->
  (forall s : X,
     Or (real_le (p s)
                  (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                     (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s))
        (real_le (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                    (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s)
                 (p s))) ->
  (Or (real_lt (p s₀)
               (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                  (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s₀))
      (real_lt (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                  (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s₀)
               (p s₀))) ->
  real_lt
    (real_entropy_dist X (t22b_list_sumf X l₁ s₀ l₂) p Hp)
    (real_entropy_dist X (t22b_list_sumf X l₁ s₀ l₂)
       (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
          (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)
       (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l₁ s₀ l₂)
          (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)).
Proof.
  intros X l₁ s₀ l₂ T T_pos energy p Hp Hnormp Henergy Hpq Hdiv.
  assert (Hnormq : real_eq
                     (t22b_list_sumf X l₁ s₀ l₂
                        (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                           (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy))
                     real_one).
  { exact (real_boltzmann_dist_temp_normalized X (t22b_list_sumf X l₁ s₀ l₂)
             (t22b_list_sum_pos_w X l₁ s₀ l₂)
             (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
                real_list_sum_ext X f g (l₁ ++ s₀ :: l₂) Hfg)
             (fun (a : Real) (f : X -> Real) =>
                real_list_sum_linear X a f (l₁ ++ s₀ :: l₂))
             T T_pos energy). }
  assert (Hkl : real_lt real_zero
                  (t22b_list_sumf X l₁ s₀ l₂
                     (fun s : X =>
                        real_kl_term (p s)
                          (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                             (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s)
                          (Hp s)
                          (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l₁ s₀ l₂)
                             (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy s)))).
  { exact (klst_kl_energy_nonconst X l₁ s₀ l₂ p
             (real_boltzmann_dist_temp X (t22b_list_sumf X l₁ s₀ l₂)
                (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)
             Hp
             (real_boltzmann_dist_temp_pos X (t22b_list_sumf X l₁ s₀ l₂)
                (t22b_list_sum_pos_w X l₁ s₀ l₂) T T_pos energy)
             Hpq Hnormp Hnormq Hdiv). }
  exact (t22b_not_optimal_of_kl_pos X (t22b_list_sumf X l₁ s₀ l₂)
           (t22b_list_sum_pos_w X l₁ s₀ l₂)
           (fun (f g : X -> Real) (Hfg : forall s : X, real_eq (f s) (g s)) =>
              real_list_sum_ext X f g (l₁ ++ s₀ :: l₂) Hfg)
           (fun (a : Real) (f : X -> Real) =>
              real_list_sum_linear X a f (l₁ ++ s₀ :: l₂))
           (fun f g : X -> Real => real_list_sum_add X f g (l₁ ++ s₀ :: l₂))
           T T_pos energy p Hp Hnormp Henergy Hkl).
Defined.

(* ============================================================ *)
(* Piece N4: attainability form (b) completed on the bool carrier - piece   *)
(*   N3 instantiated at the [true; false] carrier (s0 := true, l1 := [],    *)
(*   l2 := [false]; the structural slot groups applied explicitly through   *)
(*   the t22_bool helper lemmas; [] ++ true :: [false] is definitionally    *)
(*   convertible with [true; false], so the exact applications pass).       *)
(* ============================================================ *)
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

(* ============================================================ *)
(* Piece N5: the assembly (bool carrier, a product record of the two        *)
(*   functions - the Set-layer And shape, zero Prop). The two faces of the  *)
(*   uniqueness theorem: the (a) branch is the equal-entropy equal-energy   *)
(*   pointwise-equality chain (the zero-interface-premise full chain), and  *)
(*   the (b) branch is piece N4 (termwise comparability plus a divergence   *)
(*   witness gives strictly smaller entropy). The contrapositive of (b)     *)
(*   meets the (a) face here and closes.                                    *)
(* ============================================================ *)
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

(* ============================================================ *)
(* Tail section: assumption audit (one Print Assumptions per theorem).      *)
(* ============================================================ *)

Print Assumptions t22_bool_sum_pos.
Print Assumptions t22_bool_sum_ext.
Print Assumptions t22_bool_sum_linear.
Print Assumptions t22_bool_sum_add.
Print Assumptions t22_entropy_eq_kl_zero.
Print Assumptions t22_entropy_eq_KL_zero.
Print Assumptions t22_entropy_max_unique_temp_explicit.
Print Assumptions t22_entropy_max_unique_temp_bool.
Print Assumptions t26_s1_algebra_log_compat.
Print Assumptions t26_s2_align_log_compat.
Print Assumptions t26_s3_alignklp_log_compat.
Print Assumptions t26_s4_align2_log_compat.
Print Assumptions t26_s5_align3_log_compat.
Print Assumptions t26_s6_u2_log_compat.
Print Assumptions t26_s7_fepattn_log_compat.
Print Assumptions t26_s8_feplogz_log_compat.
Print Assumptions t26_s9_alignid_log_compat.
Print Assumptions t26_s1_req_log_inv_one_inv.
Print Assumptions t26_s1_req_log_div.
Print Assumptions t26_s2_req_free_energy_align_ext.
Print Assumptions t26_s3_rkl_log_inv_one_inv.
Print Assumptions t26_s3_req_log_proj_pass.
Print Assumptions t26_s4_req2_log_inv_one_inv.
Print Assumptions t26_s5_r2_log_inv_opp.
Print Assumptions t26_s5_w_F_t_rel_decomp.
Print Assumptions t26_s6_r2u_FA_witness_ext.
Print Assumptions t26_s7_req_fep_F_ext.
Print Assumptions t26_s8_req_fep_F_ext_logz.
Print Assumptions t26_s9_w_gap_base.
Print Assumptions t26_s9_w_subgap_base.
Print Assumptions t22b_lt_squeeze_le.
Print Assumptions t22b_lt_squeeze_le_sym.
Print Assumptions t22b_list_sum_pos_ne.
Print Assumptions t22b_entropy_deficit_pos_of_kl_pos.
Print Assumptions t22b_not_optimal_of_kl_pos.
Print Assumptions t22b_entropy_strict_divergence_le.
Print Assumptions t22b_entropy_strict_divergence_or.
Print Assumptions t22b_entropy_strict_divergence_bool.
Print Assumptions t22b_entropy_max_unique_neg.
