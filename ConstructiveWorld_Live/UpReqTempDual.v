(* ========================================================================= *)
(* Module   : UpReqTempDual                                                  *)
(* Mission. The closed form of the temperature/energy duality for a Gibbs    *)
(*           model on a finite state space: for the temperature-scaled      *)
(*           Boltzmann distribution p_T, [temp_energy_dual_closed_real]     *)
(*           (abstract finite-sum carrier) and [temp_energy_dual_closed_bool]*)
(*           (two-state bool carrier, Gibbs limb discharged internally)      *)
(*           pack the distribution, its pointwise positivity witness, its   *)
(*           normalization, its energy agreement, the maximality branch     *)
(*           (entropy at most S[p_T] + eps for every eps > 0), and the      *)
(*           uniqueness branch (equal entropy forces pointwise agreement,  *)
(*           the KL divergence being zero).                                 *)
(* Dependencies. [S01_BaseRing]..[S15_TailFEPUp] (Real layer with           *)
(*           Set-valued [real_lt]/[real_eq]/[real_le], Setoid algebra),     *)
(*           [UpReqTempDefs], [UpReqEntropyDeficitTemp], [UpReqKLSTangent]. *)
(* References. The Gibbs variational principle: at fixed expected energy   *)
(*           entropy is maximized exactly at the Gibbs law, the deficit    *)
(*           being the KL divergence; a discrete Legendre-type dual pair.   *)
(* Constructivity. Every statement face is Set-carried: [real_lt],          *)
(*           [real_eq], [real_le] are Set-valued relations (S02), and the  *)
(*           [sigT] packs of both assemblies have only Set-typed components *)
(*           (positivity witnesses included), so no Prop component enters  *)
(*           an embedded face and no Qlt-mirror clause is needed. Every    *)
(*           proof ends in [Defined]; no pure-Prop bridge occurs, so       *)
(*           nothing is closed opaquely. Zero axioms, zero admits.          *)
(* Build. rocq c -native-compiler no -q -Q <live world root> ""            *)
(*           UpReqTempDual.v (single shot).                                 *)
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

(* ============================================================ *)
(* Section RealTempDual: abstract carrier skeleton.  The sum    *)
(* interface carries positivity preservation, extensionality,  *)
(* linearity, and additivity; the section variables are kept   *)
(* in a fixed order so that every full-arity application below *)
(* names the slots explicitly.                                 *)
(* ============================================================ *)
Section RealTempDual.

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

(* Shorthands (full-arity applications; after the section closes *)
(* every occurrence expands to the complete term).               *)
Let tB : S -> Real :=
  real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy.
Let tBpos : forall s : S, real_lt real_zero (tB s) :=
  real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved T T_pos energy.
Let tE : Real :=
  real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy.
Let tKL (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)) : Real :=
  real_KL_temp S real_sum_over_S real_sum_pos_preserved T T_pos energy p Hp.
Let tH (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s)) : Real :=
  real_entropy_dist S real_sum_over_S q Hq.
Let tEen (q : S -> Real) : Real :=
  real_sum_over_S (fun s : S => real_mult (q s) (energy s)).

(* ---------------------------------------------------------- *)
(* Auxiliary lemma 1: difference shift [0 <= z - x -> x <= z]. *)
(*   Strict branch: [real_lt_zero_minus] (witness preserved);  *)
(*   equality branch: the Setoid chain [x == x + 0 ==          *)
(*   x + (z - x) == x + ((-x) + z) == 0 + z == z].             *)
(* ---------------------------------------------------------- *)
Lemma t13_le_plus_opp_shift :
  forall (x z : Real),
    real_le real_zero (real_plus z (real_opp x)) -> real_le x z.
Proof.
  intros x z H. unfold real_le in H. destruct H as [Hlt | Heq].
  - apply (RealSetoid.real_lt_le_iff_req x z). left.
    exact (real_lt_zero_minus x z Hlt).
  - apply (RealSetoid.real_lt_le_iff_req x z). right.
    apply (real_eq_trans x (real_plus x real_zero) z).
    + apply real_eq_sym. exact (real_plus_zero x).
    + apply (real_eq_trans (real_plus x real_zero)
               (real_plus x (real_plus z (real_opp x))) z).
      * apply (RealSetoid.real_eq_plus_compat_adapt x x real_zero
                 (real_plus z (real_opp x)) (real_eq_refl x) Heq).
      * apply (real_eq_trans (real_plus x (real_plus z (real_opp x)))
                 (real_plus x (real_plus (real_opp x) z)) z).
        -- apply (RealSetoid.real_eq_plus_compat_adapt x x
                     (real_plus z (real_opp x)) (real_plus (real_opp x) z)
                     (real_eq_refl x) (real_plus_comm z (real_opp x))).
        -- apply (real_eq_trans (real_plus x (real_plus (real_opp x) z))
                     (real_plus (real_plus x (real_opp x)) z) z).
           ++ exact (real_plus_assoc x (real_opp x) z).
           ++ apply (real_eq_trans (real_plus (real_plus x (real_opp x)) z)
                        (real_plus real_zero z) z).
              ** apply (RealSetoid.real_eq_plus_compat_adapt
                           (real_plus x (real_opp x)) real_zero z z
                           (real_plus_opp x) (real_eq_refl z)).
              ** apply (real_eq_trans (real_plus real_zero z)
                           (real_plus z real_zero) z).
                 --- exact (real_plus_comm real_zero z).
                 --- exact (real_plus_zero z).
Defined.

(* ---------------------------------------------------------- *)
(* Auxiliary lemma 2 (uniqueness branch): entropy equality      *)
(* implies KL zero.  Chain: the entropy-deficit identity       *)
(* [KL == S[p_T] - S[p]] read backwards, then transport along  *)
(* the entropy equality and cancel [x + (-x) == 0].            *)
(* ---------------------------------------------------------- *)
Lemma t13_entropy_eq_kl_zero :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (tEen p) tE ->
    real_eq (tH p Hp) (tH tB tBpos) ->
    real_eq (tKL p Hp) real_zero.
Proof.
  intros p Hp Hnormp Henergy HeqH.
  apply (real_eq_trans (tKL p Hp)
           (real_plus (tH tB tBpos) (real_opp (tH p Hp))) real_zero).
  - apply real_eq_sym.
    exact (real_entropy_deficit_kl_temp S real_sum_over_S real_sum_pos_preserved
             real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
             T T_pos energy p Hp Hnormp Henergy).
  - apply (real_eq_trans (real_plus (tH tB tBpos) (real_opp (tH p Hp)))
             (real_plus (tH p Hp) (real_opp (tH p Hp))) real_zero).
    + apply (RealSetoid.real_eq_plus_compat_adapt (tH tB tBpos) (tH p Hp)
               (real_opp (tH p Hp)) (real_opp (tH p Hp))
               (real_eq_sym _ _ HeqH)
               (real_eq_refl (real_opp (tH p Hp)))).
    + exact (real_plus_opp (tH p Hp)).
Defined.

(* ---------------------------------------------------------- *)
(* Auxiliary lemma 3 (maximality branch): equal normalization   *)
(* and equal expected energy imply [S[p] <= S[p_T] + eps] for  *)
(* every eps > 0.  The Gibbs limb [0 <= KL + eps] is an        *)
(* honest interface premise here; it is discharged for the     *)
(* bool carrier below.  Chain: Gibbs limb, transport of the    *)
(* deficit identity, then auxiliary lemma 1 with [z :=         *)
(* S[p_T] + eps].                                              *)
(* ---------------------------------------------------------- *)
Lemma t13_max_entropy_le_eps :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    real_eq (tEen p) tE ->
    (forall eps : Real, real_lt real_zero eps ->
       real_le real_zero (real_plus (tKL p Hp) eps)) ->
    forall eps : Real, real_lt real_zero eps ->
    real_le (tH p Hp) (real_plus (tH tB tBpos) eps).
Proof.
  intros p Hp Hnormp Henergy Hgibbs eps Heps.
  apply (t13_le_plus_opp_shift (tH p Hp) (real_plus (tH tB tBpos) eps)).
  apply (RealSetoid.real_le_id_r real_zero
           (real_plus (tKL p Hp) eps)
           (real_plus (real_plus (tH tB tBpos) eps) (real_opp (tH p Hp)))).
  - apply (real_eq_trans
             (real_plus (tKL p Hp) eps)
             (real_plus (real_plus (tH tB tBpos) (real_opp (tH p Hp))) eps)
             (real_plus (real_plus (tH tB tBpos) eps) (real_opp (tH p Hp)))).
    + apply (RealSetoid.real_eq_plus_compat_adapt (tKL p Hp)
               (real_plus (tH tB tBpos) (real_opp (tH p Hp))) eps eps).
      * apply real_eq_sym.
        exact (real_entropy_deficit_kl_temp S real_sum_over_S real_sum_pos_preserved
                 real_sum_over_S_ext real_sum_over_S_linear real_sum_over_S_add
                 T T_pos energy p Hp Hnormp Henergy).
      * apply real_eq_refl.
    + apply (real_eq_trans
               (real_plus (real_plus (tH tB tBpos) (real_opp (tH p Hp))) eps)
               (real_plus (tH tB tBpos) (real_plus (real_opp (tH p Hp)) eps))
               (real_plus (real_plus (tH tB tBpos) eps) (real_opp (tH p Hp)))).
      * apply real_eq_sym.
        exact (real_plus_assoc (tH tB tBpos) (real_opp (tH p Hp)) eps).
      * apply (real_eq_trans
                 (real_plus (tH tB tBpos) (real_plus (real_opp (tH p Hp)) eps))
                 (real_plus (tH tB tBpos) (real_plus eps (real_opp (tH p Hp))))
                 (real_plus (real_plus (tH tB tBpos) eps) (real_opp (tH p Hp)))).
        -- apply (RealSetoid.real_eq_plus_compat_adapt (tH tB tBpos) (tH tB tBpos)
                    (real_plus (real_opp (tH p Hp)) eps)
                    (real_plus eps (real_opp (tH p Hp)))
                    (real_eq_refl (tH tB tBpos))
                    (real_plus_comm (real_opp (tH p Hp)) eps)).
        -- exact (real_plus_assoc (tH tB tBpos) eps (real_opp (tH p Hp))).
  - exact (Hgibbs eps Heps).
Defined.

(* ---------------------------------------------------------- *)
(* Assembly over the abstract carrier: the witness p_T with    *)
(* its pointwise positivity witness lifted into the second     *)
(* [sigT] slot (required by the entropy definition's premise   *)
(* position), the normalized sum, the definitional energy      *)
(* agreement, the maximality branch, and the uniqueness        *)
(* branch, all packed with Set-typed components only.          *)
(* ---------------------------------------------------------- *)
Theorem temp_energy_dual_closed_real :
  sigT (fun pb : S -> Real =>
    sigT (fun Hpb : forall s : S, real_lt real_zero (pb s) =>
      prod (real_eq (real_sum_over_S pb) real_one)
        (prod (real_eq (tEen pb) tE)
          (prod (forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
                  real_eq (real_sum_over_S p) real_one ->
                  real_eq (tEen p) tE ->
                  (forall eps : Real, real_lt real_zero eps ->
                     real_le real_zero (real_plus (tKL p Hp) eps)) ->
                  forall eps : Real, real_lt real_zero eps ->
                  real_le (tH p Hp) (real_plus (tH pb Hpb) eps))
                (forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
                  real_eq (real_sum_over_S p) real_one ->
                  real_eq (tEen p) tE ->
                  real_eq (tH p Hp) (tH pb Hpb) ->
                  real_eq (tKL p Hp) real_zero))))).
Proof.
  exists tB. exists tBpos.
  split.
  - exact (real_boltzmann_dist_temp_normalized S real_sum_over_S
             real_sum_pos_preserved real_sum_over_S_ext real_sum_over_S_linear
             T T_pos energy).
  - split.
    + exact (real_eq_refl (tEen tB)).
    + split.
      * intros p Hp Hnormp Henergy Hgibbs eps Heps.
        exact (t13_max_entropy_le_eps p Hp Hnormp Henergy Hgibbs eps Heps).
      * intros p Hp Hnormp Henergy HeqH.
        exact (t13_entropy_eq_kl_zero p Hp Hnormp Henergy HeqH).
Defined.

End RealTempDual.

(* ============================================================ *)
(* Section RealTempDualBool: the two-state bool carrier.  The   *)
(* sum interface is instantiated at the explicit two-element    *)
(* list [true; false]; the Gibbs limb is discharged by the KL  *)
(* positivity theorem at this carrier; the uniqueness branch   *)
(* closes pointwise through the KL-sum-zero injection.          *)
(* ============================================================ *)

(* The two-state list, written with explicit cons cells (the   *)
(* same list as [true; false]).                                 *)
Definition t13_bstate : list bool := cons true (cons false (@nil bool)).

Section RealTempDualBool.

Variable T0 : Real.
Variable T0_pos : real_lt real_zero T0.
Variable e0 : bool -> Real.

Let bsumf : (bool -> Real) -> Real :=
  fun f : bool -> Real => real_list_sum bool f t13_bstate.
Let bpos : forall f : bool -> Real,
    (forall s : bool, real_lt real_zero (f s)) -> real_lt real_zero (bsumf f) :=
  fun (f : bool -> Real) (Hf : forall s : bool, real_lt real_zero (f s)) =>
    real_list_sum_pos bool f t13_bstate Hf ltac:(discriminate).
Let bext : forall (f g : bool -> Real),
    (forall s : bool, real_eq (f s) (g s)) -> real_eq (bsumf f) (bsumf g) :=
  fun (f g : bool -> Real) (Hfg : forall s : bool, real_eq (f s) (g s)) =>
    real_list_sum_ext bool f g t13_bstate Hfg.
Let blinear : forall (a : Real) (f : bool -> Real),
    real_eq (bsumf (fun s : bool => real_mult a (f s)))
            (real_mult a (bsumf f)) :=
  fun (a : Real) (f : bool -> Real) => real_list_sum_linear bool a f t13_bstate.
Let badd : forall (f g : bool -> Real),
    real_eq (bsumf (fun s : bool => real_plus (f s) (g s)))
            (real_plus (bsumf f) (bsumf g)) :=
  fun (f g : bool -> Real) => real_list_sum_add bool f g t13_bstate.

Let bB : bool -> Real :=
  real_boltzmann_dist_temp bool bsumf bpos T0 T0_pos e0.
Let bBpos : forall s : bool, real_lt real_zero (bB s) :=
  real_boltzmann_dist_temp_pos bool bsumf bpos T0 T0_pos e0.
Let bE_T : Real :=
  real_energy_exp_temp bool bsumf bpos T0 T0_pos e0.
Let bH (q : bool -> Real) (Hq : forall s : bool, real_lt real_zero (q s)) : Real :=
  real_entropy_dist bool bsumf q Hq.
Let bKL (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)) : Real :=
  real_KL_temp bool bsumf bpos T0 T0_pos e0 p Hp.
Let bEen (q : bool -> Real) : Real :=
  bsumf (fun s : bool => real_mult (q s) (e0 s)).

Let bBnorm : real_eq (bsumf bB) real_one :=
  real_boltzmann_dist_temp_normalized bool bsumf bpos bext blinear
    T0 T0_pos e0.

Let bBridge (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)) :
    real_eq (bKL p Hp)
            (bsumf (fun s : bool =>
               real_kl_term (p s) (bB s) (Hp s) (bBpos s))) :=
  real_KL_temp_kl_term_bridge bool bsumf bpos bext T0 T0_pos e0 p Hp.

(* ---------------------------------------------------------- *)
(* Gibbs limb at the bool carrier: normalization of p yields    *)
(* [0 <= KL(p || p_T) + eps] for every eps > 0 (KL positivity  *)
(* at a concrete finite carrier, transported through the       *)
(* canonical KL-term bridge).                                   *)
(* ---------------------------------------------------------- *)
Lemma t13_bool_gibbs_leg :
  forall (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
    real_eq (bsumf p) real_one ->
    forall eps : Real, real_lt real_zero eps ->
    real_le real_zero (real_plus (bKL p Hp) eps).
Proof.
  intros p Hp Hnormp eps Heps.
  apply (RealSetoid.real_le_id_r real_zero
           (real_plus
              (bsumf (fun s : bool => real_kl_term (p s) (bB s) (Hp s) (bBpos s)))
              eps)
           (real_plus (bKL p Hp) eps)).
  - apply (RealSetoid.real_eq_plus_compat_adapt
             (bsumf (fun s : bool => real_kl_term (p s) (bB s) (Hp s) (bBpos s)))
             (bKL p Hp) eps eps).
    + exact (real_eq_sym _ _ (bBridge p Hp)).
    + apply real_eq_refl.
  - exact (real_gibbs_inequality_eps bool t13_bstate p bB Hp bBpos
             Hnormp bBnorm eps Heps).
Defined.

(* ---------------------------------------------------------- *)
(* Maximality at the bool carrier: the abstract maximality      *)
(* branch instantiated at this sum interface, with the Gibbs   *)
(* limb supplied by the limb lemma above.                       *)
(* ---------------------------------------------------------- *)
Lemma t13_bool_max_entropy_le_eps :
  forall (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
    real_eq (bsumf p) real_one ->
    real_eq (bEen p) bE_T ->
    forall eps : Real, real_lt real_zero eps ->
    real_le (bH p Hp) (real_plus (bH bB bBpos) eps).
Proof.
  intros p Hp Hnormp Henergy eps Heps.
  exact (t13_max_entropy_le_eps bool bsumf bpos bext blinear badd
           T0 T0_pos e0 p Hp Hnormp Henergy
           (t13_bool_gibbs_leg p Hp Hnormp) eps Heps).
Defined.

(* ---------------------------------------------------------- *)
(* Uniqueness at the bool carrier: entropy equality forces      *)
(* KL == 0 (abstract uniqueness branch), the canonical bridge  *)
(* transports that to the KL-term sum, and the Gibbs equality  *)
(* injection turns a zero KL sum into pointwise agreement.      *)
(* ---------------------------------------------------------- *)
Lemma t13_bool_entropy_eq_pointwise :
  forall (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
    real_eq (bsumf p) real_one ->
    real_eq (bEen p) bE_T ->
    real_eq (bH p Hp) (bH bB bBpos) ->
    forall s : bool, real_eq (p s) (bB s).
Proof.
  intros p Hp Hnormp Henergy HeqH s.
  apply (t1_gibbe2_gibbs_equality_bool p bB Hp bBpos Hnormp bBnorm).
  apply (real_eq_trans
           (bsumf (fun s0 : bool =>
              real_kl_term (p s0) (bB s0) (Hp s0) (bBpos s0)))
           (bKL p Hp) real_zero).
  - exact (real_eq_sym _ _ (bBridge p Hp)).
  - exact (t13_entropy_eq_kl_zero bool bsumf bpos bext blinear badd
             T0 T0_pos e0 p Hp Hnormp Henergy HeqH).
Defined.

(* ---------------------------------------------------------- *)
(* Assembly over the bool carrier: the same four components as *)
(* the abstract assembly, with no interface premise left.      *)
(* ---------------------------------------------------------- *)
Theorem temp_energy_dual_closed_bool :
  sigT (fun pb : bool -> Real =>
    sigT (fun Hpb : forall s : bool, real_lt real_zero (pb s) =>
      prod (real_eq (bsumf pb) real_one)
        (prod (real_eq (bEen pb) bE_T)
          (prod (forall (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
                  real_eq (bsumf p) real_one ->
                  real_eq (bEen p) bE_T ->
                  forall eps : Real, real_lt real_zero eps ->
                  real_le (bH p Hp) (real_plus (bH pb Hpb) eps))
                (forall (p : bool -> Real) (Hp : forall s : bool, real_lt real_zero (p s)),
                  real_eq (bsumf p) real_one ->
                  real_eq (bEen p) bE_T ->
                  real_eq (bH p Hp) (bH pb Hpb) ->
                  forall s : bool, real_eq (p s) (pb s)))))).
Proof.
  exists bB. exists bBpos.
  split.
  - exact bBnorm.
  - split.
    + exact (real_eq_refl (bEen bB)).
    + split.
      * intros p Hp Hnormp Henergy eps Heps.
        exact (t13_bool_max_entropy_le_eps p Hp Hnormp Henergy eps Heps).
      * intros p Hp Hnormp Henergy HeqH.
        exact (t13_bool_entropy_eq_pointwise p Hp Hnormp Henergy HeqH).
Defined.

End RealTempDualBool.

(* ============================================================ *)
(* Assumption audit: every named result is closed under the     *)
(* global context.                                              *)
(* ============================================================ *)
Print Assumptions temp_energy_dual_closed_real.
Print Assumptions temp_energy_dual_closed_bool.
Print Assumptions t13_le_plus_opp_shift.
Print Assumptions t13_entropy_eq_kl_zero.
Print Assumptions t13_max_entropy_le_eps.
Print Assumptions t13_bool_gibbs_leg.
Print Assumptions t13_bool_max_entropy_le_eps.
Print Assumptions t13_bool_entropy_eq_pointwise.
