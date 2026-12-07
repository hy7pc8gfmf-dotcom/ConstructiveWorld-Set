(* ========================================================================= *)
(* Module   : UpAblP6_EntropyMonoSplit_B                                    *)
(* Mission. The entropy-monotonicity split family on the Set-carried        *)
(*            constructive real layer: pinned-expectation assembly          *)
(*            identities (both orientations, general and pinned peak        *)
(*            temperature), difference and epsilon relaxation               *)
(*            inequalities, the KL-nonnegativity epsilon mirror, the        *)
(*            pinned-growth/decay certificate loaders, and the concrete     *)
(*            boolean-carrier sum supply (positivity, extensionality,       *)
(*            order, linearity, additivity) with the two peak-temperature   *)
(*            positivity witnesses (T* = 1 and T* = cf2_temp).              *)
(* Dependencies. S02_CauchyComplete; S07_RealSetoidExpLog (module           *)
(*            RealSetoid, module RealInterfaceEnhancedMod); UpReqTempDefs;  *)
(*            UpReqEntropyDeficitTemp; UpReqEntropyMaxTemp;                 *)
(*            UpReqConcSoftmax; UpReqSumD; UpReqConcFin2.                   *)
(* References. mathlib's entropy-monotonicity decomposition instances; the  *)
(*            temperature-definition family and the conc/mix/select        *)
(*            enumerated-sum feed of this development.                      *)
(* Constructivity. All statement faces Set-valued: order/equality atoms are *)
(*            the decidable real_lt/real_le/real_eq of S02 (Prop-free);     *)
(*            every proof ends Defined (no opaque bridge, no Prop-faced     *)
(*            result).  Carrier specialization declared here: Section 3     *)
(*            re-points the bare slot tokens req/lt/le to the concrete S02  *)
(*            carriers by three transparent Notations, statement tokens     *)
(*            byte-identical (precedent: UpReqConcFin2); the KL mirror      *)
(*            consumes real_KL_temp_ge_zero_eps; zero axioms/admits.        *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" this file.       *)
(* ========================================================================= *)

Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqEntropyMaxTemp.
Require Import UpReqConcSoftmax.
Require Import UpReqSumD.
Require Import UpReqConcFin2.

(* ================= Section 1: the pinned-expectation assembly family ================= *)
(* Polymorphic in the state carrier S and the positive-sum operator; the     *)
(* strict-order-to-nonstrict bridge is a transparent one-injection into the  *)
(* Or form of real_le.                                                       *)
Definition uap63_le_from_lt : forall a b : Real, real_lt a b -> real_le a b :=
  fun a b H => @inl (real_lt a b) (real_eq a b) H.

Theorem uap63_pin_self_updirect :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (energy : S -> Real) (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (rsu (fun s : S =>
              real_mult
                (real_boltzmann_dist_temp S rsu rsp u Hu energy s)
                (energy s)))
      (real_energy_exp_temp S rsu rsp u Hu energy).
Proof.
  intros S rsu rsp energy u Hu.
  exact (real_eq_refl
           (rsu (fun s : S =>
                   real_mult
                     (real_boltzmann_dist_temp S rsu rsp u Hu energy s)
                     (energy s)))).
Defined.

Theorem uap63_pin_at_peak_sym_assembly :
  forall (S : Type) (rsu : (S -> Real) -> Real)
         (rsp : forall f : S -> Real,
                  (forall s : S, real_lt real_zero (f s)) ->
                  real_lt real_zero (rsu f))
         (energy : S -> Real) (T : Real) (HT : real_lt real_zero T),
    real_eq
      (real_energy_exp_temp S rsu rsp T HT energy)
      (rsu (fun s : S =>
              real_mult
                (real_boltzmann_dist_temp S rsu rsp T HT energy s)
                (energy s))).
Proof.
  intros S rsu rsp energy T HT.
  exact (real_eq_refl
           (real_energy_exp_temp S rsu rsp T HT energy)).
Defined.

Theorem uap63_diff_ge_zero_indep :
  forall a b : Real,
    real_le a b -> real_le real_zero (real_plus b (real_opp a)).
Proof.
  intros a b Hab.
  exact (real_le_trans real_zero
           (real_plus a (real_opp a))
           (real_plus b (real_opp a))
           (RealSetoid.real_eq_le real_zero
              (real_plus a (real_opp a))
              (real_eq_sym (real_plus a (real_opp a)) real_zero
                 (real_plus_opp a)))
           (real_le_plus_compat a b (real_opp a) (real_opp a) Hab
              (real_le_refl (real_opp a)))).
Defined.

Theorem uap63_plus_eps_updirect :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  intros X eps HX Heps.
  exact (RealSetoid.real_le_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus X eps)
           (real_eq_sym (real_plus real_zero real_zero) real_zero
              (real_plus_zero real_zero))
           (real_le_plus_compat real_zero X real_zero eps HX
              (uap63_le_from_lt real_zero eps Heps))).
Defined.

Theorem uap63_eps_one_assembly :
  forall X : Real,
    real_le real_zero X -> real_le real_zero (real_plus X real_one).
Proof.
  intros X HX.
  exact (RealSetoid.real_le_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus X real_one)
           (real_eq_sym (real_plus real_zero real_zero) real_zero
              (real_plus_zero real_zero))
           (real_le_plus_compat real_zero X real_zero real_one HX
              (uap63_le_from_lt real_zero real_one real_lt_zero_one))).
Defined.

Theorem uap63_diff_eps_combo_indep :
  forall a b eps : Real,
    real_le a b -> real_lt real_zero eps ->
    real_le real_zero
      (real_plus (real_plus b (real_opp a)) eps).
Proof.
  intros a b eps Hab Heps.
  exact (real_le_trans real_zero
           (real_plus real_zero eps)
           (real_plus (real_plus b (real_opp a)) eps)
           (uap63_plus_eps_updirect real_zero eps
              (real_le_refl real_zero) Heps)
           (real_le_plus_compat real_zero
              (real_plus b (real_opp a)) eps eps
              (uap63_diff_ge_zero_indep a b Hab)
              (real_le_refl eps))).
Defined.

(* ---- assumption audit (Section 1) ---- *)
Print Assumptions uap63_pin_self_updirect.
Print Assumptions uap63_pin_at_peak_sym_assembly.
Print Assumptions uap63_diff_ge_zero_indep.
Print Assumptions uap63_plus_eps_updirect.
Print Assumptions uap63_eps_one_assembly.
Print Assumptions uap63_diff_eps_combo_indep.

(* ================= Section 2: the pinned-temperature interface family ================= *)
(* Interface: the seven sum-face certificates, the peak temperature and its  *)
(* positivity, and the energy field; the KL orientation is KL(p_u || p_{t*}) *)
(* with p_u in the first distribution slot.                                  *)
Section UpAblP6EmsB.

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

(* The Boltzmann distribution at temperature u, its pointwise positivity,   *)
(* and the KL divergence against the peak-temperature distribution.         *)
Let uab_bt (u : Real) (Hu : real_lt real_zero u) : S -> Real :=
  real_boltzmann_dist_temp S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let uab_bt_pos (u : Real) (Hu : real_lt real_zero u) :
  forall s : S, real_lt real_zero (uab_bt u Hu s) :=
  real_boltzmann_dist_temp_pos S real_sum_over_S real_sum_pos_preserved u Hu energy.
Let uab_kl (u : Real) (Hu : real_lt real_zero u) : Real :=
  real_KL_temp S real_sum_over_S real_sum_pos_preserved T_star T_star_pos energy
               (uab_bt u Hu) (uab_bt_pos u Hu).

Lemma uab_le_diff_ge_zero :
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

Lemma uab_le_plus_eps :
  forall X eps : Real,
    real_le real_zero X -> real_lt real_zero eps ->
    real_le real_zero (real_plus X eps).
Proof.
  intros X eps HX Heps.
  exact (real_le_trans real_zero
           (real_plus real_zero eps)
           (real_plus X eps)
           (uap63_plus_eps_updirect real_zero eps
              (real_le_refl real_zero) Heps)
           (real_le_plus_compat real_zero X eps eps HX
              (real_le_refl eps))).
Defined.

Theorem uab_kl_ge_zero_eps_mirror :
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
  exact (real_KL_temp_ge_zero_eps
           S real_sum_over_S real_sum_pos_preserved
           real_sum_over_S_ext real_sum_over_S_le real_sum_over_S_linear
           real_sum_over_S_add
           T_star T_star_pos energy p Hp Hnp eps Heps).
Defined.

Theorem uab_inst_pinned_at_peak :
  real_eq
    (real_sum_over_S
       (fun s : S => real_mult (uab_bt T_star T_star_pos s) (energy s)))
    (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
       T_star T_star_pos energy).
Proof.
  exact (real_eq_refl
           (real_sum_over_S
              (fun s : S => real_mult (uab_bt T_star T_star_pos s) (energy s)))).
Defined.

Theorem uab_inst_pinned :
  (forall (u : Real) (Hu : real_lt real_zero u),
     real_eq
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          u Hu energy)
       (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
          T_star T_star_pos energy)) ->
  forall (u : Real) (Hu : real_lt real_zero u),
    real_eq
      (real_sum_over_S (fun s : S => real_mult (uab_bt u Hu s) (energy s)))
      (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
         T_star T_star_pos energy).
Proof.
  intros Hslice u Hu.
  exact (real_eq_trans
           (real_sum_over_S
              (fun s : S => real_mult (uab_bt u Hu s) (energy s)))
           (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
              u Hu energy)
           (real_energy_exp_temp S real_sum_over_S real_sum_pos_preserved
              T_star T_star_pos energy)
           (real_eq_refl
              (real_sum_over_S
                 (fun s : S => real_mult (uab_bt u Hu s) (energy s))))
           (Hslice u Hu)).
Defined.

Theorem uab_inst_kl_right :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le T_star u -> real_le u v ->
     real_le (uab_kl u Hu) (uab_kl v Hv)) ->
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le T_star u -> real_le u v ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (uab_kl v Hv) (real_opp (uab_kl u Hu))) eps).
Proof.
  intros Hgrowth u v Hu Hv Htu Huv eps Heps.
  exact (uab_le_plus_eps
           (real_plus (uab_kl v Hv) (real_opp (uab_kl u Hu))) eps
           (uab_le_diff_ge_zero (uab_kl u Hu) (uab_kl v Hv)
              (Hgrowth u v Hu Hv Htu Huv))
           Heps).
Defined.

Theorem uab_inst_kl_left :
  (forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
     real_le u v -> real_le v T_star ->
     real_le (uab_kl v Hv) (uab_kl u Hu)) ->
  forall (u v : Real) (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
    real_le u v -> real_le v T_star ->
    forall eps : Real,
      real_lt real_zero eps ->
      real_le real_zero
        (real_plus (real_plus (uab_kl u Hu) (real_opp (uab_kl v Hv))) eps).
Proof.
  intros Hdecay u v Hu Hv Huv Hvt eps Heps.
  exact (uab_le_plus_eps
           (real_plus (uab_kl u Hu) (real_opp (uab_kl v Hv))) eps
           (uab_le_diff_ge_zero (uab_kl v Hv) (uab_kl u Hu)
              (Hdecay u v Hu Hv Huv Hvt))
           Heps).
Defined.

End UpAblP6EmsB.

(* ---- assumption audit (Section 2, discharged forms) ---- *)
Print Assumptions uab_le_diff_ge_zero.
Print Assumptions uab_le_plus_eps.
Print Assumptions uab_kl_ge_zero_eps_mirror.
Print Assumptions uab_inst_pinned_at_peak.
Print Assumptions uab_inst_pinned.
Print Assumptions uab_inst_kl_right.
Print Assumptions uab_inst_kl_left.

(* ================= Section 3: the concrete boolean-carrier sum supply ================= *)
(* The five sum-face certificates on the enumerated two-point carrier, plus  *)
(* the two concrete peak-temperature positivity witnesses.                  *)
Import RealInterfaceEnhancedMod.

(* Surgery note. The statement faces below are spelled with the bare slot
   tokens req/lt/le of the zero-argument class interface of
   RealInterfaceEnhancedMod; as plain projection names those tokens
   extract as erased type synonyms and every value position they carry
   would demand erasure glue on the extracted side. The three transparent
   abbreviations below re-point the tokens to the concrete informative
   S02 carriers (real_eq/real_lt/real_le) that the interface fields are
   made of: statement tokens stay byte-identical, and the proof bodies
   typecheck by the definitional unfolding of the instance fields. *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

Definition uabp6b_enum : list bool := true :: false :: nil.

Theorem uabp6b_sum_pos_supply :
  forall f : bool -> Real,
    (forall s : bool, lt zero (f s)) ->
    lt zero (csm_sumf bool uabp6b_enum f).
Proof.
  intros f Hpt.
  unfold csm_sumf.
  exact (sumd_list_sum_pos_cons bool f true (false :: nil) Hpt).
Defined.

Theorem uabp6b_sum_ext_supply :
  forall f g : bool -> Real,
    (forall s : bool, req (f s) (g s)) ->
    req (csm_sumf bool uabp6b_enum f) (csm_sumf bool uabp6b_enum g).
Proof.
  intros f g H.
  exact (csm_sum_ext bool uabp6b_enum f g H).
Defined.

Theorem uabp6b_sum_le_supply :
  forall f g : bool -> Real,
    (forall s : bool, le (f s) (g s)) ->
    le (csm_sumf bool uabp6b_enum f) (csm_sumf bool uabp6b_enum g).
Proof.
  intros f g H.
  exact (csm_sum_le bool uabp6b_enum f g H).
Defined.

Theorem uabp6b_sum_linear_supply :
  forall (a : Real) (f : bool -> Real),
    req (csm_sumf bool uabp6b_enum (fun s : bool => mult a (f s)))
            (mult a (csm_sumf bool uabp6b_enum f)).
Proof.
  intros a f.
  exact (csm_sum_linear bool uabp6b_enum a f).
Defined.

Theorem uabp6b_sum_add_supply :
  forall f g : bool -> Real,
    req (csm_sumf bool uabp6b_enum (fun s : bool => plus (f s) (g s)))
            (plus (csm_sumf bool uabp6b_enum f)
                  (csm_sumf bool uabp6b_enum g)).
Proof.
  intros f g.
  exact (csm_sum_add bool uabp6b_enum f g).
Defined.

Theorem uabp6b_tstar_one_pos_supply : real_lt real_zero real_one.
Proof.
  exact real_lt_zero_one.
Defined.

Theorem uabp6b_tstar_cf2temp_pos_supply : lt zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Defined.

(* ---- assumption audit (Section 3) ---- *)
Print Assumptions uabp6b_sum_pos_supply.
Print Assumptions uabp6b_sum_ext_supply.
Print Assumptions uabp6b_sum_le_supply.
Print Assumptions uabp6b_sum_linear_supply.
Print Assumptions uabp6b_sum_add_supply.
Print Assumptions uabp6b_tstar_one_pos_supply.
Print Assumptions uabp6b_tstar_cf2temp_pos_supply.
