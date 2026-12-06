(* ========================================================================== *)
(* Module   : SecondLawQuantified                                             *)
(* Mission. Quantitative form of the second law of thermodynamics. The       *)
(*   entropy gain of one Gibbs heat-bath step, S[p_T] - S[p], equals the     *)
(*   relative entropy KL(p || p_T) of the current distribution against the   *)
(*   Boltzmann distribution at temperature T; one Gibbs step fixes p_T       *)
(*   pointwise; for every eps > 0 both the deficit KL - gain and the gain    *)
(*   minus KL difference stay below eps; the implemented entropy increase    *)
(*   of one step stays within eps of the deficit; the closed list-carried    *)
(*   eps form is supplied together with the receiver interface bridges and   *)
(*   the concrete instance reading of the summation machine.                 *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,             *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,            *)
(*   S14_B5BatchBlock, S15_TailFEPUp, UpReqTempDefs,                         *)
(*   UpReqEntropyDeficitTemp, UpReqTempDual, TempSoftmaxInstantiation,       *)
(*   UpReqSumD, UpReqConcSoftmax, ConcMixSelFeed, UpReqConcFin2; Stdlib List. *)
(* References. Boltzmann distribution at temperature T; Gibbs sampling step; *)
(*   Gibbs inequality; entropy versus relative entropy deficit.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" SecondLawQuantified.v *)
(* ========================================================================== *)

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
Require Import UpReqTempDual.
Require Import TempSoftmaxInstantiation.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Section 0. Set-carried list nonemptiness witness and its     *)
(*   bridge to the premise form used by the summation supply.   *)
(*   The witness is the boolean reflection form: the head test  *)
(*   of the list equals true.                                   *)
(* ============================================================ *)

Definition slq_list_nonnil (X : Type) (l : list X) : Set :=
  Id (match l with nil => false | cons _ _ => true end) true.

(* Pure Prop erasure bridge: the witness implies the negation   *)
(* premise expected by real_list_sum_pos.                       *)
Lemma slq_nonnil_ne : forall (X : Type) (l : list X),
  slq_list_nonnil X l -> l <> nil.
Proof.
  intros X l Hne Heq. destruct l as [| x l'].
  - unfold slq_list_nonnil in Hne. simpl in Hne. inversion Hne.
  - discriminate Heq.
Qed.

Definition slq_list_sum_pos_inst (X : Type) (l : list X)
           (Hne : slq_list_nonnil X l)
  : forall (f : X -> Real),
      (forall s : X, real_lt real_zero (f s)) ->
      real_lt real_zero (real_list_sum X f l) :=
  fun f Hf => real_list_sum_pos X f l Hf (slq_nonnil_ne X l Hne).

(* ============================================================ *)
(* Section 1. Order transport helpers: rewriting along real_eq  *)
(*   on the left and the right argument of real_le. This lifts  *)
(*   an exact real_eq equation into a per-eps real_le shift,    *)
(*   the key step for eps-form upgrades of exact statements.    *)
(* ============================================================ *)
Lemma slq_le_resp_req_l : forall (a b c : Real),
  real_eq a b -> real_le b c -> real_le a c.
Proof. intros a b c Hab Hbc. exact (RealSetoid.real_le_compat b a c c (real_eq_sym a b Hab) (real_eq_refl c) Hbc). Defined.

Lemma slq_le_resp_req_r : forall (a b c : Real),
  real_eq b c -> real_le a b -> real_le a c.
Proof. intros a b c Hbc Hab. exact (RealSetoid.real_le_compat a a b c (real_eq_refl a) Hbc Hab). Defined.

(* ============================================================ *)
(* Section 2. Main block: the quantitative upgrade of the       *)
(*   receiver Second Law block, carried by the concrete Real    *)
(*   carrier; the summation machine keeps the abstract          *)
(*   argument slots of its defining section.                    *)
(* ============================================================ *)

Section SlqSecondLaw.

(* Honest argument slots of the summation machine (same shape   *)
(* and order as the defining section: S sumf sumpos ext linear  *)
(* add).                                                        *)
Variable S : Type.
Variable sumf : (S -> Real) -> Real.
Hypothesis sumpos :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (sumf f).
Hypothesis sumext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g).
Hypothesis sumlinear : forall (a : Real) (f : S -> Real),
  real_eq (sumf (fun s : S => real_mult a (f s))) (real_mult a (sumf f)).
Hypothesis sumadd : forall (f g : S -> Real),
  real_eq (sumf (fun s : S => real_plus (f s) (g s)))
          (real_plus (sumf f) (sumf g)).

(* Temperature and energy data at the mirrored positions. *)
Variable T : Real.
Hypothesis T_pos : real_lt real_zero T.
Variable energy : S -> Real.

(* Boltzmann equilibrium distribution, the resampling target of *)
(* the one-step kernel of the receiver dynamics.                *)
Definition slq_boltz : S -> Real :=
  real_boltzmann_dist_temp S sumf sumpos T T_pos energy.
Definition slq_boltz_pos : forall s : S, real_lt real_zero (slq_boltz s) :=
  real_boltzmann_dist_temp_pos S sumf sumpos T T_pos energy.

(* Distribution entropy: the sum of p * (- log p), the          *)
(* distribution-level entropy coordinate.                       *)
Definition slq_entropy (p : S -> Real)
           (Hp : forall s : S, real_lt real_zero (p s)) : Real :=
  real_entropy_dist S sumf p Hp.

(* Entropy gain, the entropy increase witness of the one-step   *)
(* heat-bath evolution: S[p_T] - S[p].                          *)
Definition slq_entropy_gain (p : S -> Real)
           (Hp : forall s : S, real_lt real_zero (p s)) : Real :=
  real_minus_r (slq_entropy slq_boltz slq_boltz_pos) (slq_entropy p Hp).

(* The entropy gain equals KL(current || Boltzmann), given by   *)
(* real_KL_temp: sum p * (log p - log p_T).                     *)
Definition slq_kl_cur_boltz (p : S -> Real)
           (Hp : forall s : S, real_lt real_zero (p s)) : Real :=
  real_KL_temp S sumf sumpos T T_pos energy p Hp.

(* One-step kernel coordinate of the receiver dynamics: the     *)
(* Gibbs heat-bath resampling map, step p s' := sum_s p s *     *)
(* p_T s', the heat-bath limit at the Doeblin center.           *)
Definition slq_gibbs_step (p : S -> Real) : S -> Real :=
  fun s' : S => sumf (fun s : S => real_mult (p s) (slq_boltz s')).

(* ---------------------------------------------------------- *)
(* Step 1. Fixed point of the one-step Gibbs heat-bath kernel: *)
(*   the one-step heat-bath update of a normalized distribution*)
(*   agrees with p_T pointwise.                                *)
(* ---------------------------------------------------------- *)
Theorem slq_gibbs_step_fixed :
  forall (p : S -> Real) (Hnp : real_eq (sumf p) real_one) (s' : S),
    real_eq (slq_gibbs_step p s') (slq_boltz s').
Proof.
  intros p Hnp s'.
  unfold slq_gibbs_step.
  apply (real_eq_trans
           (sumf (fun s : S => real_mult (p s) (slq_boltz s')))
           (real_mult (slq_boltz s') (sumf p))
           (slq_boltz s')).
  - apply (real_eq_trans
             (sumf (fun s : S => real_mult (p s) (slq_boltz s')))
             (sumf (fun s : S => real_mult (slq_boltz s') (p s)))
             (real_mult (slq_boltz s') (sumf p))).
    + apply sumext. intro s. apply real_mult_comm.
    + exact (sumlinear (slq_boltz s') p).
  - apply (real_eq_trans
             (real_mult (slq_boltz s') (sumf p))
             (real_mult (slq_boltz s') real_one)
             (slq_boltz s')).
    + apply (RealSetoid.real_eq_mult_compat (slq_boltz s') (sumf p)
               (slq_boltz s') real_one (real_eq_refl (slq_boltz s')) Hnp).
    + exact (real_mult_one (slq_boltz s')).
Defined.

(* Step 1b. Pointwise positivity of the one-step updated        *)
(* distribution: the positivity of p_T transported along req.   *)
Lemma slq_step_pos :
  forall (p : S -> Real) (Hnp : real_eq (sumf p) real_one) (s' : S),
    real_lt real_zero (slq_gibbs_step p s').
Proof.
  intros p Hnp s'.
  pose proof (slq_gibbs_step_fixed p Hnp s') as Hfix.
  pose proof (real_eq_sym (slq_gibbs_step p s') (slq_boltz s') Hfix) as Hsym.
  exact (RealSetoid.real_lt_compat real_zero real_zero
           (slq_boltz s') (slq_gibbs_step p s')
           (real_eq_refl real_zero) Hsym
           (slq_boltz_pos s')).
Defined.

(* Step 2b. Pointwise real_eq extensionality of the             *)
(* distribution entropy.                                        *)
Lemma slq_entropy_dist_ext :
  forall (q r : S -> Real)
         (Hq : forall s : S, real_lt real_zero (q s))
         (Hr : forall s : S, real_lt real_zero (r s)),
    (forall s : S, real_eq (q s) (r s)) ->
    real_eq (slq_entropy q Hq) (slq_entropy r Hr).
Proof.
  intros q r Hq Hr Hwd.
  unfold slq_entropy, real_entropy_dist.
  apply sumext. intro s.
  apply (RealSetoid.real_eq_mult_compat (q s)
           (real_opp (real_log (q s) (Hq s)))
           (r s)
           (real_opp (real_log (r s) (Hr s))) (Hwd s)).
  apply (RealSetoid.real_eq_opp_compat (real_log (q s) (Hq s))
           (real_log (r s) (Hr s))).
  exact (real_log_wd (q s) (r s) (Hq s) (Hr s) (Hwd s)).
Defined.

(* Step 1c. The implemented entropy of the one-step updated     *)
(* distribution equals the equilibrium entropy, the entropy     *)
(* reading of the fixed point.                                  *)
Theorem slq_step_entropy_eq_boltz :
  forall (p : S -> Real) (Hnp : real_eq (sumf p) real_one),
    real_eq (slq_entropy (slq_gibbs_step p) (slq_step_pos p Hnp))
            (slq_entropy slq_boltz slq_boltz_pos).
Proof.
  intros p Hnp.
  unfold slq_entropy, real_entropy_dist.
  apply sumext. intro s.
  apply (RealSetoid.real_eq_mult_compat
           (slq_gibbs_step p s)
           (real_opp (real_log (slq_gibbs_step p s) (slq_step_pos p Hnp s)))
           (slq_boltz s)
           (real_opp (real_log (slq_boltz s) (slq_boltz_pos s)))
           (slq_gibbs_step_fixed p Hnp s)).
  apply (RealSetoid.real_eq_opp_compat
           (real_log (slq_gibbs_step p s) (slq_step_pos p Hnp s))
           (real_log (slq_boltz s) (slq_boltz_pos s))).
  exact (real_log_wd (slq_gibbs_step p s) (slq_boltz s)
           (slq_step_pos p Hnp s) (slq_boltz_pos s)
           (slq_gibbs_step_fixed p Hnp s)).
Defined.

(* ---------------------------------------------------------- *)
(* Main theorem (lower). KL(current || Boltzmann) - entropy     *)
(*   gain <= eps: the entropy increase of one Gibbs kernel step *)
(*   is at least the deficit minus eps, where the deficit is    *)
(*   the KL. Chain: the exact upstream equation                 *)
(*   real_entropy_deficit_kl_temp (deficit equals KL), then the *)
(*   opp/plus compat shift, then plus_opp reduction to zero,    *)
(*   then lt_le_iff.                                            *)
(* ---------------------------------------------------------- *)
Theorem slq_entropy_gain_kl_lower :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (real_minus_r (slq_kl_cur_boltz p Hp) (slq_entropy_gain p Hp)) eps.
Proof.
  intros p Hp Hnp Henergy eps Heps.
  pose proof (real_entropy_deficit_kl_temp S sumf sumpos sumext sumlinear sumadd
                T T_pos energy p Hp Hnp Henergy) as Hdef.
  apply (slq_le_resp_req_l
           (real_minus_r (slq_kl_cur_boltz p Hp) (slq_entropy_gain p Hp))
           real_zero eps).
  - apply (real_eq_trans
             (real_minus_r (slq_kl_cur_boltz p Hp) (slq_entropy_gain p Hp))
             (real_minus_r (slq_kl_cur_boltz p Hp) (slq_kl_cur_boltz p Hp))
             real_zero).
    + apply (RealSetoid.real_eq_plus_compat
               (slq_kl_cur_boltz p Hp) (real_opp (slq_entropy_gain p Hp))
               (slq_kl_cur_boltz p Hp) (real_opp (slq_kl_cur_boltz p Hp))).
      * exact (real_eq_refl (slq_kl_cur_boltz p Hp)).
      * exact (RealSetoid.real_eq_opp_compat
                 (slq_entropy_gain p Hp) (slq_kl_cur_boltz p Hp) Hdef).
    + exact (real_plus_opp (slq_kl_cur_boltz p Hp)).
  - exact (real_lt_le_iff real_zero eps (inl Heps)).
Defined.

(* Main theorem (upper). Entropy gain - KL <= eps, the          *)
(* complementary direction: the entropy increase is at most     *)
(* the deficit plus eps.                                        *)
Theorem slq_entropy_gain_kl_upper :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (real_minus_r (slq_entropy_gain p Hp) (slq_kl_cur_boltz p Hp)) eps.
Proof.
  intros p Hp Hnp Henergy eps Heps.
  pose proof (real_entropy_deficit_kl_temp S sumf sumpos sumext sumlinear sumadd
                T T_pos energy p Hp Hnp Henergy) as Hdef.
  apply (slq_le_resp_req_l
           (real_minus_r (slq_entropy_gain p Hp) (slq_kl_cur_boltz p Hp))
           real_zero eps).
  - apply (real_eq_trans
             (real_minus_r (slq_entropy_gain p Hp) (slq_kl_cur_boltz p Hp))
             (real_minus_r (slq_entropy_gain p Hp) (slq_entropy_gain p Hp))
             real_zero).
    + apply (RealSetoid.real_eq_plus_compat
               (slq_entropy_gain p Hp) (real_opp (slq_kl_cur_boltz p Hp))
               (slq_entropy_gain p Hp) (real_opp (slq_entropy_gain p Hp))).
      * exact (real_eq_refl (slq_entropy_gain p Hp)).
      * exact (RealSetoid.real_eq_opp_compat
                 (slq_kl_cur_boltz p Hp) (slq_entropy_gain p Hp)
                 (real_eq_sym (slq_entropy_gain p Hp) (slq_kl_cur_boltz p Hp)
                              Hdef)).
    + exact (real_plus_opp (slq_entropy_gain p Hp)).
  - exact (real_lt_le_iff real_zero eps (inl Heps)).
Defined.

(* ---------------------------------------------------------- *)
(* Main theorem (implemented form). The implemented entropy     *)
(*   increase of one heat-bath step, S[step p] - S[p], is at    *)
(*   least the deficit minus eps. The implemented increase      *)
(*   equals the deficit by the fixed point reading of Step 1c,  *)
(*   shifted along req into the lower bound.                    *)
(* ---------------------------------------------------------- *)
Theorem slq_step_gain_kl_lower :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s))
         (Hnp : real_eq (sumf p) real_one)
         (Henergy : real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
                      (real_energy_exp_temp S sumf sumpos T T_pos energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_minus_r (slq_kl_cur_boltz p Hp)
                          (real_minus_r
                             (slq_entropy (slq_gibbs_step p) (slq_step_pos p Hnp))
                             (slq_entropy p Hp)))
            eps.
Proof.
  intros p Hp Hnp Henergy eps Heps.
  apply (slq_le_resp_req_l
           (real_minus_r (slq_kl_cur_boltz p Hp)
                         (real_minus_r
                            (slq_entropy (slq_gibbs_step p) (slq_step_pos p Hnp))
                            (slq_entropy p Hp)))
           (real_minus_r (slq_kl_cur_boltz p Hp) (slq_entropy_gain p Hp))
           eps).
  - (* The implemented increase equals the deficit: Step 1c at  *)
    (* the new carrier.                                         *)
    apply (RealSetoid.real_eq_plus_compat
             (slq_kl_cur_boltz p Hp)
             (real_opp (real_minus_r
                          (slq_entropy (slq_gibbs_step p) (slq_step_pos p Hnp))
                          (slq_entropy p Hp)))
             (slq_kl_cur_boltz p Hp)
             (real_opp (slq_entropy_gain p Hp))).
    + exact (real_eq_refl (slq_kl_cur_boltz p Hp)).
    + apply (RealSetoid.real_eq_opp_compat
               (real_minus_r (slq_entropy (slq_gibbs_step p) (slq_step_pos p Hnp))
                             (slq_entropy p Hp))
               (slq_entropy_gain p Hp)).
      apply (RealSetoid.real_eq_plus_compat
               (slq_entropy (slq_gibbs_step p) (slq_step_pos p Hnp))
               (real_opp (slq_entropy p Hp))
               (slq_entropy slq_boltz slq_boltz_pos)
               (real_opp (slq_entropy p Hp))).
      * exact (slq_step_entropy_eq_boltz p Hnp).
      * exact (real_eq_refl (real_opp (slq_entropy p Hp))).
  - exact (slq_entropy_gain_kl_lower p Hp Hnp Henergy eps Heps).
Defined.

(* ---------------------------------------------------------- *)
(* Support 1. eps form of the nonnegativity lemma for the       *)
(*   entropy deficit, with the Gibbs limb as a per-branch       *)
(*   interface premise: S[p] <= S[p_T] + eps, the quantitative  *)
(*   reading of the second law, upgraded from the receiver lt   *)
(*   conclusion to a per-eps le form via t13_max_entropy_le_eps.*)
(* ---------------------------------------------------------- *)
Theorem slq_entropy_deficit_nonneg_eps :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (sumf p) real_one ->
    real_eq (sumf (fun s : S => real_mult (p s) (energy s)))
            (real_energy_exp_temp S sumf sumpos T T_pos energy) ->
    (forall eps : Real, real_lt real_zero eps ->
       real_le real_zero
         (real_plus (slq_kl_cur_boltz p Hp) eps)) ->
    forall eps : Real, real_lt real_zero eps ->
      real_le (slq_entropy p Hp)
              (real_plus (slq_entropy slq_boltz slq_boltz_pos) eps).
Proof.
  intros p Hp Hnp Henergy Hgibbs eps Heps.
  apply (t13_le_plus_opp_shift (slq_entropy p Hp) (real_plus (slq_entropy slq_boltz slq_boltz_pos) eps)).
  apply (RealSetoid.real_le_id_r real_zero
           (real_plus (slq_kl_cur_boltz p Hp) eps)
           (real_plus (real_plus (slq_entropy slq_boltz slq_boltz_pos) eps) (real_opp (slq_entropy p Hp)))).
  - apply (real_eq_trans
             (real_plus (slq_kl_cur_boltz p Hp) eps)
             (real_plus (real_plus (slq_entropy slq_boltz slq_boltz_pos) (real_opp (slq_entropy p Hp))) eps)
             (real_plus (real_plus (slq_entropy slq_boltz slq_boltz_pos) eps) (real_opp (slq_entropy p Hp)))).
    + apply (RealSetoid.real_eq_plus_compat_adapt (slq_kl_cur_boltz p Hp)
               (real_plus (slq_entropy slq_boltz slq_boltz_pos) (real_opp (slq_entropy p Hp))) eps eps).
      * apply real_eq_sym.
        exact (real_entropy_deficit_kl_temp S sumf sumpos sumext sumlinear sumadd
                 T T_pos energy p Hp Hnp Henergy).
      * apply real_eq_refl.
    + apply (real_eq_trans
               (real_plus (real_plus (slq_entropy slq_boltz slq_boltz_pos) (real_opp (slq_entropy p Hp))) eps)
               (real_plus (slq_entropy slq_boltz slq_boltz_pos) (real_plus (real_opp (slq_entropy p Hp)) eps))
               (real_plus (real_plus (slq_entropy slq_boltz slq_boltz_pos) eps) (real_opp (slq_entropy p Hp)))).
      * apply real_eq_sym.
        exact (real_plus_assoc (slq_entropy slq_boltz slq_boltz_pos) (real_opp (slq_entropy p Hp)) eps).
      * apply (real_eq_trans
                 (real_plus (slq_entropy slq_boltz slq_boltz_pos) (real_plus (real_opp (slq_entropy p Hp)) eps))
                 (real_plus (slq_entropy slq_boltz slq_boltz_pos) (real_plus eps (real_opp (slq_entropy p Hp))))
                 (real_plus (real_plus (slq_entropy slq_boltz slq_boltz_pos) eps) (real_opp (slq_entropy p Hp)))).
        -- apply (RealSetoid.real_eq_plus_compat_adapt (slq_entropy slq_boltz slq_boltz_pos) (slq_entropy slq_boltz slq_boltz_pos)
                    (real_plus (real_opp (slq_entropy p Hp)) eps)
                    (real_plus eps (real_opp (slq_entropy p Hp)))
                    (real_eq_refl (slq_entropy slq_boltz slq_boltz_pos))
                    (real_plus_comm (real_opp (slq_entropy p Hp)) eps)).
        -- exact (real_plus_assoc (slq_entropy slq_boltz slq_boltz_pos) eps (real_opp (slq_entropy p Hp))).
  - exact (Hgibbs eps Heps).
Defined.

End SlqSecondLaw.

(* ============================================================ *)
(* Section 3. Fully closed eps form of the entropy deficit      *)
(*   nonnegativity lemma on a list carrier. The four-argument   *)
(*   real_list_sum instantiates the summation machine; the      *)
(*   Gibbs limb is assembled in closed form from the engine     *)
(*   real_gibbs_inequality_eps together with                    *)
(*   real_KL_temp_kl_term_bridge, and the plain KL >= 0 form    *)
(*   stays unused: everything is per-eps throughout.            *)
(* ============================================================ *)

Theorem slq_gibbs_leg_list :
  forall (X : Type) (l : list X) (Hne : slq_list_nonnil X l)
         (T : Real) (Ht : real_lt real_zero T) (energy : X -> Real)
         (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s))
         (Hnp : real_eq (real_list_sum X p l) real_one)
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le real_zero
      (real_plus
         (real_KL_temp X (fun g : X -> Real => real_list_sum X g l)
            (slq_list_sum_pos_inst X l Hne)
            T Ht energy p Hp)
         eps).
Proof.
  intros X l Hne T Ht energy p Hp Hnp eps Heps.
  pose proof (real_KL_temp_kl_term_bridge X (fun g : X -> Real => real_list_sum X g l)
                (slq_list_sum_pos_inst X l Hne)
                (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l)
                T Ht energy p Hp) as Hbridge.
  pose proof (real_gibbs_inequality_eps X l p
                (real_boltzmann_dist_temp X (fun g : X -> Real => real_list_sum X g l)
                   (slq_list_sum_pos_inst X l Hne)
                   T Ht energy)
                Hp
                (real_boltzmann_dist_temp_pos X (fun g : X -> Real => real_list_sum X g l)
                   (slq_list_sum_pos_inst X l Hne)
                   T Ht energy)
                Hnp
                (real_boltzmann_dist_temp_normalized X (fun g : X -> Real => real_list_sum X g l)
                   (slq_list_sum_pos_inst X l Hne)
                   (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l) (fun a0 : Real => fun f0 : X -> Real => real_list_sum_linear X a0 f0 l)
                   T Ht energy)
                eps Heps) as Heng.
  (* KL_temp equals the sum of the real_kl_term coordinates;    *)
  (* shift along req into the le goal.                          *)
  apply (slq_le_resp_req_r
           real_zero
           (real_plus
              (real_list_sum X
                 (fun s : X =>
                    real_kl_term (p s)
                      (real_boltzmann_dist_temp X (fun g : X -> Real => real_list_sum X g l)
                         (slq_list_sum_pos_inst X l Hne)
                         T Ht energy s)
                      (Hp s)
                      (real_boltzmann_dist_temp_pos X (fun g : X -> Real => real_list_sum X g l)
                         (slq_list_sum_pos_inst X l Hne)
                         T Ht energy s)) l)
              eps)
           (real_plus
              (real_KL_temp X (fun g : X -> Real => real_list_sum X g l)
                 (slq_list_sum_pos_inst X l Hne)
                 T Ht energy p Hp)
              eps)).
  - apply (real_eq_sym).
    apply (RealSetoid.real_eq_plus_compat
             (real_KL_temp X (fun g : X -> Real => real_list_sum X g l)
                (slq_list_sum_pos_inst X l Hne)
                T Ht energy p Hp)
             eps
             (real_list_sum X
                (fun s : X =>
                   real_kl_term (p s)
                     (real_boltzmann_dist_temp X (fun g : X -> Real => real_list_sum X g l)
                        (slq_list_sum_pos_inst X l Hne)
                        T Ht energy s)
                     (Hp s)
                     (real_boltzmann_dist_temp_pos X (fun g : X -> Real => real_list_sum X g l)
                        (slq_list_sum_pos_inst X l Hne)
                        T Ht energy s)) l)
             eps Hbridge (real_eq_refl eps)).
  - exact Heng.
Defined.

(* Section 3 closed: fully closed quantitative reading of the   *)
(* second law, with the Gibbs limb supplied in closed form to   *)
(* t13.                                                         *)
Theorem slq_second_law_eps_list :
  forall (X : Type) (l : list X) (Hne : slq_list_nonnil X l)
         (T : Real) (Ht : real_lt real_zero T) (energy : X -> Real)
         (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s))
         (Hnp : real_eq (real_list_sum X p l) real_one)
         (Henergy : real_eq
                      (real_list_sum X
                         (fun s : X => real_mult (p s) (energy s)) l)
                      (real_energy_exp_temp X (fun g : X -> Real => real_list_sum X g l)
                         (slq_list_sum_pos_inst X l Hne)
                         T Ht energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_entropy_dist X (fun g : X -> Real => real_list_sum X g l) p Hp)
            (real_plus
               (real_entropy_dist X (fun g : X -> Real => real_list_sum X g l)
                  (real_boltzmann_dist_temp X (fun g : X -> Real => real_list_sum X g l)
                     (slq_list_sum_pos_inst X l Hne)
                     T Ht energy)
                  (real_boltzmann_dist_temp_pos X (fun g : X -> Real => real_list_sum X g l)
                     (slq_list_sum_pos_inst X l Hne)
                     T Ht energy))
               eps).
Proof.
  intros X l Hne T Ht energy p Hp Hnp Henergy eps Heps.
  exact (t13_max_entropy_le_eps X (fun g : X -> Real => real_list_sum X g l)
           (slq_list_sum_pos_inst X l Hne)
           (fun f0 g0 : X -> Real => real_list_sum_ext X f0 g0 l) (fun a0 : Real => fun f0 : X -> Real => real_list_sum_linear X a0 f0 l) (fun f0 g0 : X -> Real => real_list_sum_add X f0 g0 l)
           T Ht energy p Hp Hnp Henergy
           (fun (e : Real) (He : real_lt real_zero e) =>
              slq_gibbs_leg_list X l Hne T Ht energy p Hp Hnp e He)
           eps Heps).
Defined.

(* ============================================================ *)
(* Section 4. Receiver coordinate bridges on the Enhanced side, *)
(*   exported through the thin shell over the base ring. Every  *)
(*   interface face is fully qualified over @S01_BaseRing       *)
(*   arguments: bare lt/le/R under the module notation would    *)
(*   project to the wrong setoid class, avoided here on purpose.*)
(* ============================================================ *)

(* Bridge 1. Out-of-section unfolding bridge for the receiver   *)
(* entropy_ent coordinate, closed by definitional equality.     *)
Theorem slq_entropy_ent_unfold :
  forall (RI : RealInterfaceEnhanced)
         (Omega_A : @S01_BaseRing.R RI -> @S01_BaseRing.R RI)
         (Omega_B : @S01_BaseRing.R RI -> @S01_BaseRing.R RI)
         (E_total k_B E_A : @S01_BaseRing.R RI),
    Id (@entropy_ent RI Omega_A Omega_B E_total k_B E_A)
       (@S01_BaseRing.mult RI k_B
          (@S01_BaseRing.log RI
             (@S01_BaseRing.mult RI (Omega_A E_A)
                (Omega_B (@S01_BaseRing.minus RI E_total E_A))))).
Proof.
  intros RI Omega_A Omega_B E_total k_B E_A.
  unfold entropy_ent, Omega_total_ent.
  exact (@id_refl _ _).
Defined.

(* Bridge 2. Quantitative upgrade of the receiver               *)
(* second_law_irreversible, using the receiver theorem itself:  *)
(* the strictly increasing lt conclusion becomes a per-eps le,  *)
(* entropy x <= entropy (dynamics x) + eps. The exit face is    *)
(* @le RI in the canonical reading of the le field of the base  *)
(* ring instance; the shift limb reuses tsi_le_plus_eps_r. The  *)
(* premise face uses Not, the Set-carried negation of the base  *)
(* ring (Not A := A -> Empty_set).                              *)
Theorem slq_receiver_second_law_quant :
  forall (RI : RealInterfaceEnhanced)
         (entropy dynamics : @S01_BaseRing.R RI -> @S01_BaseRing.R RI)
         (Hstrict : forall x : @S01_BaseRing.R RI,
            Not (Id (dynamics x) x) ->
            @S01_BaseRing.lt RI (entropy x) (entropy (dynamics x)))
         (x : @S01_BaseRing.R RI) (Hx : Not (Id (dynamics x) x))
         (eps : @S01_BaseRing.R RI)
         (Heps : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) eps),
    @S01_BaseRing.le RI (entropy x)
      (@S01_BaseRing.plus RI (entropy (dynamics x)) eps).
Proof.
  intros RI entropy dynamics Hstrict x Hx eps Heps.
  pose proof (@S06_DiffSamplingGibbs.second_law_irreversible
                RI entropy dynamics Hstrict x Hx) as Hs.
  pose proof (tsi_le_plus_eps_r RI (entropy (dynamics x)) eps Heps) as Hp.
  exact (@S01_BaseRing.lt_le_iff RI
           (entropy x)
           (@S01_BaseRing.plus RI (entropy (dynamics x)) eps)
           (inl (@S01_BaseRing.lt_le_trans RI
                   (entropy x) (entropy (dynamics x))
                   (@S01_BaseRing.plus RI (entropy (dynamics x)) eps)
                   Hs Hp))).
Defined.

(* Bridge 2b. Direct lt premise form of the same quantitative   *)
(* conclusion.                                                  *)
Theorem slq_lt_to_le_eps :
  forall (RI : RealInterfaceEnhanced)
         (a b eps : @S01_BaseRing.R RI),
    @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) eps ->
    @S01_BaseRing.lt RI a b ->
    @S01_BaseRing.le RI a (@S01_BaseRing.plus RI b eps).
Proof.
  intros RI a b eps Heps Hlt.
  pose proof (@S01_BaseRing.lt_le_trans RI
                a b (@S01_BaseRing.plus RI b eps) Hlt
                (tsi_le_plus_eps_r RI b eps Heps)) as Hchain.
  exact (@S01_BaseRing.lt_le_iff RI
           a (@S01_BaseRing.plus RI b eps) (inl Hchain)).
Defined.

(* Bridge 3. Load-bearing exit face: the same quantitative      *)
(* conclusion stated through the bridge definition slq_bridge_le*)
(* over the le field of the base ring instance, closed from the *)
(* lt premise and the eps shift via lt_le_iff.                  *)
Definition slq_bridge_le (RI : RealInterfaceEnhanced)
           (a b : @S01_BaseRing.R RI) : Set :=
  @S01_BaseRing.le RI a b.

Theorem slq_second_law_setoid_frame :
  forall (RI : RealInterfaceEnhanced)
         (entropy dynamics : @S01_BaseRing.R RI -> @S01_BaseRing.R RI)
         (x : @S01_BaseRing.R RI) (eps : @S01_BaseRing.R RI)
         (Heps : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) eps)
         (Hlt : @S01_BaseRing.lt RI (entropy x) (entropy (dynamics x))),
    slq_bridge_le RI (entropy x)
      (@S01_BaseRing.plus RI (entropy (dynamics x)) eps).
Proof.
  intros RI entropy dynamics x eps Heps Hlt.
  unfold slq_bridge_le.
  apply (@S01_BaseRing.lt_le_iff RI
           (entropy x) (@S01_BaseRing.plus RI (entropy (dynamics x)) eps)).
  exact (inl (@S01_BaseRing.lt_le_trans RI
           (entropy x) (entropy (dynamics x))
           (@S01_BaseRing.plus RI (entropy (dynamics x)) eps)
           Hlt (tsi_le_plus_eps_r RI (entropy (dynamics x)) eps Heps))).
Defined.

(* ============================================================ *)
(* Kernel evidence: Print Assumptions.                          *)
(* ============================================================ *)
Print Assumptions slq_entropy_gain_kl_lower.
Print Assumptions slq_step_gain_kl_lower.
Print Assumptions slq_second_law_eps_list.
Print Assumptions slq_receiver_second_law_quant.
Print Assumptions slq_second_law_setoid_frame.

(* Assumption resolution block: concrete instance reading of    *)
(* the summation machine. sumf is read as the csm_sumf list     *)
(* fold of ConcMixSelFeed; the four summation argument slots    *)
(* and the temperature instance are supplied under this         *)
(* reading. The sumpos position carries nonemptiness in         *)
(* cons form: the head witness of the list is supplied          *)
(* directly, with no Prop premise; the export for arbitrary     *)
(* nonempty enumeration forms is out of scope here.             *)

From Stdlib Require Import List.
Require Import UpReqSumD.
Require Import UpReqConcSoftmax.
Require Import ConcMixSelFeed.
Require Import UpReqConcFin2.

(* Instance reading of the sumf position: the alias of csm_sumf *)
(* in this module, transparent by delta.                        *)
Definition slqr_sumf (S0 : Set) (en : list S0) (f : S0 -> Real) : Real :=
  csm_sumf S0 en f.

(* sumext position: pointwise extensionality in the req form of *)
(* the same constant family as the supply.                      *)
Theorem slqr_sumext : forall (S0 : Set) (en : list S0) (f g : S0 -> Real),
  (forall s : S0, req (f s) (g s)) ->
  req (slqr_sumf S0 en f) (slqr_sumf S0 en g).
Proof.
  intros S0 en f g H.
  exact (cms_sum_ext S0 en f g H).
Defined.

(* sumlinear position: coefficient extraction in the req/mult   *)
(* form.                                                        *)
Theorem slqr_sumlinear :
  forall (S0 : Set) (en : list S0) (a : Real) (f : S0 -> Real),
    req (slqr_sumf S0 en (fun s : S0 => mult a (f s)))
            (mult a (slqr_sumf S0 en f)).
Proof.
  intros S0 en a f.
  exact (cms_sum_linear S0 en a f).
Defined.

(* sumadd position: pointwise additivity in the req/plus form.  *)
Theorem slqr_sumadd : forall (S0 : Set) (en : list S0) (f g : S0 -> Real),
  req (slqr_sumf S0 en (fun s : S0 => plus (f s) (g s)))
          (plus (slqr_sumf S0 en f) (slqr_sumf S0 en g)).
Proof.
  intros S0 en f g.
  exact (cms_sum_add S0 en f g).
Defined.

(* sumpos position, cons form: nonemptiness is carried by the   *)
(* head witness of the list, with no Prop premise; the          *)
(* statement uses the same lt zero form as the supply.          *)
Theorem slqr_sumpos_cons :
  forall (S0 : Set) (f : S0 -> Real) (x : S0) (l : list S0),
    (forall s : S0, lt zero (f s)) ->
    lt zero (slqr_sumf S0 (cons x l) f).
Proof.
  intros S0 f x l H.
  exact (sumd_list_sum_pos_cons S0 f x l H).
Defined.

(* The temperature positivity of the abstract T stays an        *)
(* explicit interface obligation and is not proved here. What   *)
(* follows is the concrete instance certificate T := one,       *)
(* supplied by real_lt_zero_one.                                *)
Definition slqr_T : Real := one.

Theorem slqr_T_pos : real_lt real_zero slqr_T.
Proof.
  exact real_lt_zero_one.
Defined.

(* Kernel evidence for the resolution block, expected Closed    *)
(* throughout.                                                  *)
Print Assumptions slqr_sumext.
Print Assumptions slqr_sumlinear.
Print Assumptions slqr_sumadd.
Print Assumptions slqr_sumpos_cons.
Print Assumptions slqr_T_pos.
