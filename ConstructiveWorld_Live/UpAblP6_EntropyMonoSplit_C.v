(* ========================================================================= *)
(* Module   : UpAblP6_EntropyMonoSplit_C                                    *)
(* Mission. Interface audit for the finite-temperature entropy cluster:    *)
(*   the eleven clauses of the pinned-temperature interface (Boltzmann     *)
(*   face, pointwise positivity, KL renaming, pinned energy, difference    *)
(*   and epsilon lemmas, epsilon-relaxed KL nonnegativity, three           *)
(*   certificate-loading clauses) are redeclared under a fresh namespace   *)
(*   (c_ shorthands) and discharged by explicit applications of the two    *)
(*   library families of UpAblP6_EntropyMonoSplit_B; a five-component      *)
(*   dependent pair assembles the discharges, and a concrete two-element   *)
(*   (bool) carrier supplies the five summation certificates plus two      *)
(*   peak-temperature positivity witnesses.                                *)
(* Dependencies. S02_CauchyComplete, S07_RealSetoidExpLog, UpReqTempDefs,  *)
(*   UpReqEntropyDeficitTemp, UpAblP6_EntropyMonoSplit_B, UpReqSumD,       *)
(*   UpReqConcSoftmax, ConcMixSelFeed, UpReqConcFin2.                      *)
(* References. Clause set follows the upstream temperature interfaces in   *)
(*   UpReqTempDefs/UpReqEntropyDeficitTemp; discharge and supply families  *)
(*   are those of UpAblP6_EntropyMonoSplit_B; the QeqT/QltT bridge family  *)
(*   (S01_BaseRing/LW0LeibWindow) is not needed on this face.              *)
(* Constructivity. The carrier Real is the S02 Cauchy-sequence sigT type;  *)
(*   every predicate position carries the library's Set-sorted forms:      *)
(*   real_eq (per-eps QltT tail), real_lt (witnessed eps over QltT plus    *)
(*   an eventual tail), real_le (Or of the two). These pre-existing S02    *)
(*   mirror forms are the only sigT-over-order embeddings; none is newly   *)
(*   defined here and no Prop component enters a statement or a carrier.   *)
(*   Conclusion faces are Set-sorted and extractable; bodies are exact     *)
(*   applications of library theorems; all discharges are Defined.         *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""              *)
(*   UpAblP6_EntropyMonoSplit_C.v (single shot, pre-compiled tree).        *)
(* ========================================================================= *)
Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpAblP6_EntropyMonoSplit_B.
Require Import UpReqSumD.
Require Import UpReqConcSoftmax.
Require Import ConcMixSelFeed.
Require Import UpReqConcFin2.

(* ============================================================ *)
(* Section UpAblP6EmsC: the interface face restates the eleven clauses in *)
(*   the same name and order as the upstream temperature section (seven   *)
(*   summation-face positions + peak temperature T_star + energy); the    *)
(*   shorthand constructions are rebuilt with a c_ prefix (same shape and *)
(*   order as the B-piece uab_ shorthands, term-for-term aligned).        *)
(* ============================================================ *)
Section UpAblP6EmsC.

Variable S : Type.
Variable real_sum_over_S : (S -> Real) -> Real.
Variable real_sum_pos_preserved :
  forall (f : S -> Real),
    (forall s : S, real_lt real_zero (f s)) -> real_lt real_zero (real_sum_over_S f).
Variable real_sum_over_S_ext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_le : forall (f g : S -> Real),
  (forall s : S, real_le (f s) (g s)) -> real_le (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_linear : forall (a : Real) (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
          (real_mult a (real_sum_over_S f)).
Variable real_sum_over_S_add : forall (f g : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
          (real_plus (real_sum_over_S f) (real_sum_over_S g)).
Variable T_star : Real.
Variable T_star_pos : real_lt real_zero T_star.
Variable energy : S -> Real.

(* ---- Shorthand rebuild: c_bt / c_bt_pos / c_kl mirror the upstream *)
(*   definitions verbatim under new names; the KL orientation matches the *)
(*   upstream one (p_u in the first distribution slot, not swapped). ---- *)
Let c_bt (u : Real) (Hu : real_lt real_zero u) : S -> Real :=
  real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let c_bt_pos (u : Real) (Hu : real_lt real_zero u) :
  forall s : S, real_lt real_zero (c_bt u Hu s) :=
  real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let c_kl (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_KL_temp S real_sum_over_S real_sum_pos_preserved T_star T_star_pos energy
               (c_bt u Hu) (c_bt_pos u Hu).

(* ---------------------------------------------------------- *)
(* Clause 1 (shorthand face): c_bt agrees pointwise with the upstream *)
(*   definition real_boltzmann_dist_temp (real_eq on the Real carrier, so *)
(*   stated pointwise at s; real_eq_refl gives it at the renaming layer). *)
(* ---------------------------------------------------------- *)
Corollary uac_e1_bt_face :
  forall (u : Real) (Hu : real_lt real_zero u) (s : S),
    real_eq (c_bt u Hu s)
            (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
               u Hu energy s).
Proof.
  intros u Hu s.
  exact (real_eq_refl
           (real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved
              u Hu energy s)).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 2: pointwise positivity of c_bt, given directly by the upstream *)
(*   positivity theorem.                                                  *)
(* ---------------------------------------------------------- *)
Corollary uac_e2_bt_pos_face :
  forall (u : Real) (Hu : real_lt real_zero u) (s : S),
    real_lt real_zero (c_bt u Hu s).
Proof.
  intros u Hu s.
  exact (real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved
           u Hu energy s).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 3 (KL renaming face): c_kl agrees with the upstream KL applied *)
(*   to c_bt / c_bt_pos (definitional at the renaming layer).             *)
(* ---------------------------------------------------------- *)
Corollary uac_e3_kl_face :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq (c_kl u Hu)
            (real_KL_temp S real_sum_over_S real_sum_pos_preserved
               T_star T_star_pos energy (c_bt u Hu) (c_bt_pos u Hu)).
Proof.
  intros u Hu.
  exact (real_eq_refl
           (real_KL_temp S real_sum_over_S real_sum_pos_preserved
              T_star T_star_pos energy (c_bt u Hu) (c_bt_pos u Hu))).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 4 (pinned energy identity): the expectation of energy under the *)
(*   Boltzmann distribution at temperature u equals the upstream pinned   *)
(*   energy expression (explicit six-argument application of the          *)
(*   pinned-expectation family).                                          *)
(* ---------------------------------------------------------- *)
Corollary uac_e4_energy_pin_self :
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (real_sum_over_S (fun s : S => real_mult (c_bt u Hu s) (energy s)))
      (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
         u Hu energy).
Proof.
  intros u Hu.
  exact (uap63_pin_self_updirect S real_sum_over_S real_sum_pos_preserved
           energy u Hu).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 5: a <= b implies 0 <= b + (-a), via reflexivity of zero under  *)
(*   the addition-compatible order.                                      *)
(* ---------------------------------------------------------- *)
Corollary uac_e5_diff_ge_zero :
  forall a b : Real,
    real_le a b -> real_le real_zero (real_plus b (real_opp a)).
Proof.
  intros a b Hab.
  apply (real_le_trans real_zero
           (real_plus a (real_opp a))
           (real_plus b (real_opp a))).
  exact (RealSetoid.real_eq_le real_zero
           (real_plus a (real_opp a))
           (real_eq_sym (real_plus a (real_opp a)) real_zero
              (real_plus_opp a))).
  exact (real_le_plus_compat a b (real_opp a) (real_opp a) Hab
           (real_le_refl (real_opp a))).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 5, second route: the same statement discharged through the      *)
(*   left-identity lemma of the order setoid (compatibility + identity    *)
(*   chain), an independent overlap check of the clause face.             *)
(* ---------------------------------------------------------- *)
Corollary uac_e5b_diff_ge_zero_b :
  forall a b : Real,
    real_le a b -> real_le real_zero (real_plus b (real_opp a)).
Proof.
  intros a b Hab.
  exact (RealSetoid.real_le_id_l real_zero
           (real_plus a (real_opp a))
           (real_plus b (real_opp a))
           (real_eq_sym (real_plus a (real_opp a)) real_zero
              (real_plus_opp a))
           (real_le_plus_compat a b (real_opp a) (real_opp a) Hab
              (real_le_refl (real_opp a)))).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 6: 0 <= X and 0 < eps imply 0 <= X + eps (compatibility plus    *)
(*   left-identity chain; strict-to-nonstrict one-injection from the      *)
(*   pinned-expectation family).                                          *)
(* ---------------------------------------------------------- *)
Corollary uac_e6_plus_eps :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  intros X eps HX Heps.
  apply (RealSetoid.real_le_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus X eps)
           (real_eq_sym (real_plus real_zero real_zero) real_zero
              (real_plus_zero real_zero))).
  exact (real_le_plus_compat real_zero X real_zero eps HX
           (uap63_le_from_lt real_zero eps Heps)).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 6, second route: the same statement via a transitivity chain    *)
(*   through 0 + eps (nonneg-r detour), an independent overlap check.     *)
(* ---------------------------------------------------------- *)
Corollary uac_e6b_plus_eps_b :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  intros X eps HX Heps.
  exact (real_le_trans real_zero
           (real_plus real_zero eps)
           (real_plus X eps)
           (RealSetoid.real_le_id_l real_zero
              (real_plus real_zero real_zero)
              (real_plus real_zero eps)
              (real_eq_sym (real_plus real_zero real_zero) real_zero
                 (real_plus_zero real_zero))
              (real_le_plus_compat real_zero real_zero real_zero eps
                 (real_le_refl real_zero)
                 (uap63_le_from_lt real_zero eps Heps)))
           (real_le_plus_compat real_zero X eps eps HX
              (real_le_refl eps))).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 7 (epsilon-relaxed KL nonnegativity): for a strictly positive   *)
(*   pointwise-normalized distribution p and any eps > 0,                 *)
(*   0 <= KL(p) + eps; discharged by the sixteen-argument explicit        *)
(*   application of the pinned-temperature family.                        *)
(* ---------------------------------------------------------- *)
Corollary uac_e7_kl_ge_zero_eps_mirror :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
    real_eq (real_sum_over_S p) real_one ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus
           (real_KL_temp S real_sum_over_S real_sum_pos_preserved
              T_star T_star_pos energy p Hp)
           eps).
Proof.
  intros p Hp Hnp eps Heps.
  exact (uab_kl_ge_zero_eps_mirror S real_sum_over_S real_sum_pos_preserved
           real_sum_over_S_ext real_sum_over_S_le real_sum_over_S_linear
           real_sum_over_S_add T_star T_star_pos energy p Hp Hnp eps Heps).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 8 (certificate loading, pinned family): given the slice-        *)
(*   transport premise, the pinned energy identity holds through the   *)
(*   c_bt shorthand (upstream discharge applied directly).                *)
(* ---------------------------------------------------------- *)
Corollary uac_e8_inst_pinned :
  (forall (u : Real) (Hu : real_lt real_zero u),
     real_eq
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          u Hu energy)
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          T_star T_star_pos energy)) ->
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (real_sum_over_S (fun s : S => real_mult (c_bt u Hu s) (energy s)))
      (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
         T_star T_star_pos energy).
Proof.
  intros Hslice.
  exact (uab_inst_pinned S real_sum_over_S real_sum_pos_preserved
           T_star T_star_pos energy Hslice).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 9: at the peak temperature the pinned identity closes with no   *)
(*   premise, in the direct orientation.                                  *)
(* ---------------------------------------------------------- *)
Corollary uac_e9_inst_pinned_at_peak :
  real_eq
    (real_sum_over_S
       (fun s : S => real_mult (c_bt T_star T_star_pos s) (energy s)))
    (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
       T_star T_star_pos energy).
Proof.
  exact (uab_inst_pinned_at_peak S real_sum_over_S real_sum_pos_preserved
           T_star T_star_pos energy).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 9, dual orientation (E at the peak equals the c_bt-summed       *)
(*   form): the symmetric direction of the same identity, discharged by   *)
(*   the pinned-expectation assembly.                                     *)
(* ---------------------------------------------------------- *)
Corollary uac_e9b_peak_sym :
  real_eq
    (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
       T_star T_star_pos energy)
    (real_sum_over_S
       (fun s : S => real_mult (c_bt T_star T_star_pos s) (energy s))).
Proof.
  exact (uap63_pin_at_peak_sym_assembly S real_sum_over_S real_sum_pos_preserved
           energy T_star T_star_pos).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 10 (certificate loading, growth premise): if KL is monotone     *)
(*   under T_star <= u <= v, then for every eps > 0,                      *)
(*   0 <= (KL(v) - KL(u)) + eps; orientation kept as upstream             *)
(*   (KL_v first, KL_u under real_opp).                                   *)
(* ---------------------------------------------------------- *)
Corollary uac_e10_inst_kl_right :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le T_star u -> real_le u v ->
     real_le (c_kl u Hu) (c_kl v Hv)) ->
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (c_kl v Hv) (real_opp (c_kl u Hu))) eps).
Proof.
  intros Hgrowth.
  exact (uab_inst_kl_right S real_sum_over_S real_sum_pos_preserved
           T_star T_star_pos energy Hgrowth).
Defined.

(* ---------------------------------------------------------- *)
(* Clause 11 (certificate loading, decay premise): the dual right leg,    *)
(*   if KL decays under u <= v <= T_star, then for every eps > 0,         *)
(*   0 <= (KL(u) - KL(v)) + eps.                                          *)
(* ---------------------------------------------------------- *)
Corollary uac_e11_inst_kl_left :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le u v -> real_le v T_star ->
     real_le (c_kl v Hv) (c_kl u Hu)) ->
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (c_kl u Hu) (real_opp (c_kl v Hv))) eps).
Proof.
  intros Hdecay.
  exact (uab_inst_kl_left S real_sum_over_S real_sum_pos_preserved
           T_star T_star_pos energy Hdecay).
Defined.

(* ---------------------------------------------------------- *)
(* Five-component assembly (completeness of the clause set): the only     *)
(*   premises are the three certificate positions (slice transport /      *)
(*   growth / decay); the conclusion is a nested five-component sigT --   *)
(*   component 1 the pinned family (clause 8), component 2 the right leg  *)
(*   (clause 10), component 3 the left leg (clause 11), component 4 the   *)
(*   peak-temperature dual symmetry (clause 9 dual), component 5 the      *)
(*   concrete KL-difference-plus-one assembly (clauses 5 and 6 combined,  *)
(*   eps := real_one).  Every component points at the exported            *)
(*   discharges above, so a misplaced clause face fails type checking.    *)
(* ---------------------------------------------------------- *)
Corollary uac_e11_full_muster :
  (forall (u : Real) (Hu : real_lt real_zero u),
     real_eq
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          u Hu energy)
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          T_star T_star_pos energy)) ->
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le T_star u -> real_le u v ->
     real_le (c_kl u Hu) (c_kl v Hv)) ->
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le u v -> real_le v T_star ->
     real_le (c_kl v Hv) (c_kl u Hu)) ->
  sigT (fun hp1 :
          (forall (u : Real) (Hu : real_lt real_zero u),
             real_eq
               (real_sum_over_S
                  (fun s : S => real_mult (c_bt u Hu s) (energy s)))
               (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
                  T_star T_star_pos energy)) =>
        sigT (fun hp2 :
                (forall (u v : Real)
                        (Hu : real_lt real_zero u)
                        (Hv : real_lt real_zero v),
                   real_le T_star u -> real_le u v ->
                   forall eps : Real,
                     real_lt real_zero eps ->
                     real_le real_zero
                       (real_plus
                          (real_plus (c_kl v Hv) (real_opp (c_kl u Hu))) eps)) =>
          sigT (fun hp3 :
                  (forall (u v : Real)
                          (Hu : real_lt real_zero u)
                          (Hv : real_lt real_zero v),
                     real_le u v -> real_le v T_star ->
                     forall eps : Real,
                       real_lt real_zero eps ->
                       real_le real_zero
                         (real_plus
                            (real_plus (c_kl u Hu) (real_opp (c_kl v Hv)))
                            eps)) =>
            sigT (fun hp4 :
                    real_eq
                      (real_energy_exp_temp S real_sum_over_S
                         real_sum_pos_preserved T_star T_star_pos energy)
                      (real_sum_over_S
                         (fun s : S =>
                            real_mult (c_bt T_star T_star_pos s) (energy s))) =>
              forall a b : Real,
                real_le a b ->
                real_le real_zero
                  (real_plus (real_plus b (real_opp a)) real_one))))).
Proof.
  intros Hslice Hgrowth Hdecay.
  exact (existT _
           (uac_e8_inst_pinned Hslice)
           (existT _
              (uac_e10_inst_kl_right Hgrowth)
              (existT _
                 (uac_e11_inst_kl_left Hdecay)
                 (existT _
                    uac_e9b_peak_sym
                    (fun a b Hab =>
                       uac_e6_plus_eps (real_plus b (real_opp a)) real_one
                         (uac_e5_diff_ge_zero a b Hab) real_lt_zero_one))))).
Defined.

End UpAblP6EmsC.

(* ---- Assumption audit of the interface section (one line per clause) ---- *)
Print Assumptions uac_e1_bt_face.
Print Assumptions uac_e2_bt_pos_face.
Print Assumptions uac_e3_kl_face.
Print Assumptions uac_e4_energy_pin_self.
Print Assumptions uac_e5_diff_ge_zero.
Print Assumptions uac_e5b_diff_ge_zero_b.
Print Assumptions uac_e6_plus_eps.
Print Assumptions uac_e6b_plus_eps_b.
Print Assumptions uac_e7_kl_ge_zero_eps_mirror.
Print Assumptions uac_e8_inst_pinned.
Print Assumptions uac_e9_inst_pinned_at_peak.
Print Assumptions uac_e9b_peak_sym.
Print Assumptions uac_e10_inst_kl_right.
Print Assumptions uac_e11_inst_kl_left.
Print Assumptions uac_e11_full_muster.

(* ============================================================ *)
(* Supply section (signature-preserving instantiation on a concrete       *)
(*   carrier): the five summation-interface positions are instantiated on *)
(*   the enumerated two-element boolean carrier with sum operator         *)
(*   csm_sumf: extensionality / order / linearity / additivity come from  *)
(*   cms_sum_ext / cms_sum_le / cms_sum_linear / cms_sum_add, and strict  *)
(*   positivity from sumd_list_sum_pos (a nonempty list of pointwise      *)
(*   strictly positive values has strictly positive sum).  The abstract   *)
(*   positions keep premise status for an arbitrary summation         *)
(*   operator; this section provides the discharge certificates on the    *)
(*   concrete instance, for downstream use as interface fields.           *)
(* ============================================================ *)

Definition uabp6c_enum : list bool := true :: false :: nil.

Theorem uabp6c_sum_pos_supply :
  forall f : bool -> Real,
    (forall s : bool, real_lt real_zero (f s)) ->
    real_lt real_zero (csm_sumf bool uabp6c_enum f).
Proof.
  intros f Hpt.
  unfold csm_sumf.
  apply (sumd_list_sum_pos bool f uabp6c_enum).
  - intros Hnil.
    discriminate Hnil.
  - exact Hpt.
Defined.

Theorem uabp6c_sum_ext_supply :
  forall f g : bool -> Real,
    (forall s : bool, real_eq (f s) (g s)) ->
    real_eq (csm_sumf bool uabp6c_enum f) (csm_sumf bool uabp6c_enum g).
Proof.
  intros f g H.
  exact (cms_sum_ext bool uabp6c_enum f g H).
Defined.

Theorem uabp6c_sum_le_supply :
  forall f g : bool -> Real,
    (forall s : bool, real_le (f s) (g s)) ->
    real_le (csm_sumf bool uabp6c_enum f) (csm_sumf bool uabp6c_enum g).
Proof.
  intros f g H.
  exact (cms_sum_le bool uabp6c_enum f g H).
Defined.

Theorem uabp6c_sum_linear_supply :
  forall (a : Real) (f : bool -> Real),
    real_eq (csm_sumf bool uabp6c_enum (fun s : bool => real_mult a (f s)))
            (real_mult a (csm_sumf bool uabp6c_enum f)).
Proof.
  intros a f.
  exact (cms_sum_linear bool uabp6c_enum a f).
Defined.

Theorem uabp6c_sum_add_supply :
  forall f g : bool -> Real,
    real_eq (csm_sumf bool uabp6c_enum (fun s : bool => real_plus (f s) (g s)))
            (real_plus (csm_sumf bool uabp6c_enum f)
                  (csm_sumf bool uabp6c_enum g)).
Proof.
  intros f g.
  exact (cms_sum_add bool uabp6c_enum f g).
Defined.

(* ---- Assumption audit of the supply section ---- *)
Print Assumptions uabp6c_sum_pos_supply.
Print Assumptions uabp6c_sum_ext_supply.
Print Assumptions uabp6c_sum_le_supply.
Print Assumptions uabp6c_sum_linear_supply.
Print Assumptions uabp6c_sum_add_supply.

(* ============================================================ *)
(* Supply section two (peak-temperature positivity witnesses): the        *)
(*   positivity premise of the peak temperature is a free argument of    *)
(*   the interface section and cannot be derived for an abstract value;   *)
(*   on concrete witnesses it discharges in-tree, so downstream can plug  *)
(*   the concrete value into the T_star position together with the        *)
(*   matching witness:                                                   *)
(*   witness one T_star := real_one (positivity of one, already proved    *)
(*   upstream); witness two T_star := cf2_temp (definitionally one, from  *)
(*   the two-point concrete carrier family; cf2_temp_pos has type         *)
(*   real_lt zero cf2_temp with zero the instance field, definitionally   *)
(*   real_zero).                                                         *)
(* ============================================================ *)

Theorem uabp6c_tstar_one_pos_supply : real_lt real_zero real_one.
Proof.
  exact real_lt_zero_one.
Defined.

Theorem uabp6c_tstar_cf2temp_pos_supply : real_lt real_zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Defined.

(* ---- Assumption audit of supply section two ---- *)
Print Assumptions uabp6c_tstar_one_pos_supply.
Print Assumptions uabp6c_tstar_cf2temp_pos_supply.
