(* ========================================================================== *)
(* Module   : MixTimeChainIface                                              *)
(* Mission. Interface layer for attention mixing time of the bounded-softmax *)
(*            slice: with T > 0, span Delta > 0 and the shrink factor        *)
(*            kappa := 1 - (e^(-Delta/T))^2 packaged as (0 < kappa) And      *)
(*            (kappa < 1), an adapter routes the package into ums_k_select;  *)
(*            the main theorem returns k with kappa^k * TV0 < budget (sigT   *)
(*            witness) for every TV0 >= 0 and positive budget, and a carrier *)
(*            section discharges the six interface premises at the canonical *)
(*            Real carrier (cf2_temp, cf2_Delta, uabd1x_expf).               *)
(* Dependencies. S01_BaseRing (RealInterfaceEnhanced :268, DecidableOrder    *)
(*            :382, Set-layer Id/And/minus); S02_CauchyComplete (Real and    *)
(*            the real_lt/eq/zero/one/plus/mult faces); S04_RealExpLogConv   *)
(*            (r_pow :342); Paper7Ablation (p7a_lo_lt_one :108, p7a_omd_pos  *)
(*            :158, p7a_omd_lt_one :172); UpReqUMixSelect (ums_k_select :561,*)
(*            ums_scale :97); UpReqConcFin2 (cf2_temp/cf2_Delta :85-91,      *)
(*            Required unimported (its lt abbreviation); uabd1x_expf :38.    *)
(* References. AttnDoeblin, Section BoundedSoftmax (delta_star := lo*lo);    *)
(*            its bs_delta_star_lt_one is stated over the fuller enumeration *)
(*            interface, so delta_star < 1 is re-derived here on the abstract*)
(*            order face from lo < 1 via lt_mult_compat: lo*lo < lo < 1.     *)
(* Constructivity. All statement faces are Set-carried (interface lt/le are  *)
(*            Set fields, Id/And are S01 Set-layer faces, sigT witnesses     *)
(*            range over nat with Set second components: no Prop component   *)
(*            enters a carrier position, no Qlt embedded in sigT). All       *)
(*            proofs are transparent Defined reference/constructor chains;   *)
(*            no Qed, hence no Prop proof-bridge exception; zero axioms,     *)
(*            zero classical logic, zero admits.                             *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" MixTimeChainIface  *)
(* ========================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S04_RealExpLogConv.
Require Import Paper7Ablation.
Require Import UpReqUMixSelect.
Require UpReqConcFin2.
Require Import UpAblD1_expf_pack.

(* ================== softmax-slice kappa premise package ================== *)
(* Let definitions mirroring the bounded-softmax slice: invT := 1/T,         *)
(* lo := expf (invT * opp Delta), delta_star := lo * lo,                     *)
(* kappa := 1 - delta_star.  The adapter and the main theorem share this     *)
(* single interface section.                                                 *)
Section MtiIface.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

Variable temp : R.
Variable temp_pos : lt zero temp.
Variable Delta : R.
Variable Delta_pos : lt zero Delta.
Variable expf : R -> R.
Variable expf_pos : forall x : R, lt zero (expf x).
Variable expf_zero : Id (expf zero) one.
Variable expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b)).
Variable expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b).

Let invT := inv_pos temp temp_pos.
Let lo := expf (mult invT (opp Delta)).
Let delta_star := mult lo lo.
Let kappa := minus one delta_star.

(* lo > 0: direct positivity of expf. *)
Theorem mti_lo_pos_if : lt zero lo.
Proof. exact (expf_pos (mult invT (opp Delta))). Defined.

(* lo < 1 at the literal invT := 1/T. *)
Theorem mti_lo_lt_one_if : lt lo one.
Proof.
  exact (@p7a_lo_lt_one RI Delta Delta_pos expf expf_zero expf_mono_lt
           (inv_pos temp temp_pos) (inv_pos_pos temp temp_pos)).
Defined.

(* delta* = lo^2 < 1: lo * lo < 1 * lo = lo < 1. *)
Theorem mti_delta_star_lt_one_if : lt delta_star one.
Proof.
  exact (lt_trans (mult lo lo) lo one
           (lt_id_r (mult lo lo) (mult one lo) lo
              (id_trans (mult_comm one lo) (mult_one lo))
              (lt_mult_compat lo one lo mti_lo_pos_if mti_lo_lt_one_if))
           mti_lo_lt_one_if).
Defined.

(* kappa > 0 (p7a_omd_pos takes no lo_pos premise). *)
Theorem mti_kappa_pos_if : lt zero kappa.
Proof. exact (@p7a_omd_pos RI DO lo mti_delta_star_lt_one_if). Defined.

(* kappa < 1 (p7a_omd_lt_one carries the lo_pos premise). *)
Theorem mti_kappa_lt_one_if : lt kappa one.
Proof. exact (@p7a_omd_lt_one RI DO lo mti_lo_pos_if). Defined.

(* Package form consumed by the adapter's single argument slot. *)
Theorem mti_kappa_package_if : And (lt zero kappa) (lt kappa one).
Proof. exact (pair mti_kappa_pos_if mti_kappa_lt_one_if). Defined.

(* Adapter: the abstract (0 < kappa0 < 1) package, the honest mixed strict  *)
(* /weak addition monotonicity premise lpc, and the nat-scale Archimedean   *)
(* premise feed ums_k_select; all face differences discharged explicitly.   *)
Theorem mti_select_of_package :
  forall kappa0 : R,
    And (lt zero kappa0) (lt kappa0 one) ->
    forall lpc : forall a b c d : R,
                 lt a b -> le c d -> lt (plus a c) (plus b d),
      forall TV0 budget : R,
        le zero TV0 -> lt zero budget ->
        (forall x : R, le zero x ->
           sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one))) ->
        sigT (fun k : nat => lt (mult (r_pow kappa0 k) TV0) budget).
Proof.
  intros kappa0 Hkp lpc TV0 budget HTV Hb Harch.
  destruct Hkp as [Hk1 Hk2].
  exact (ums_k_select lpc kappa0 TV0 budget Hk1 Hk2 HTV Hb Harch).
Defined.

(* Main theorem: the softmax-slice kappa package routed through the adapter *)
(* returns the step count k with kappa^k * TV0 < budget.                    *)
Theorem mti_amt_attention_mixing_time :
  forall lpc : forall a b c d : R,
               lt a b -> le c d -> lt (plus a c) (plus b d),
    forall TV0 budget : R,
      le zero TV0 -> lt zero budget ->
      (forall x : R, le zero x ->
         sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one))) ->
      sigT (fun k : nat => lt (mult (r_pow kappa k) TV0) budget).
Proof.
  intros lpc TV0 budget HTV Hb Harch.
  exact (mti_select_of_package kappa mti_kappa_package_if lpc
           TV0 budget HTV Hb Harch).
Defined.

End MtiIface.

(* ============ Carrier supply: the six interface premises at the ========== *)
(* ============ canonical Real carrier (temperature cf2_temp, span ========= *)
(* ============ cf2_Delta, exponential uabd1x_expf), field by field ======== *)
Section MtiCarrierSupply.

(* temp_pos slot: carrier temperature positivity. *)
Theorem mti_temp_pos_supply : real_lt real_zero UpReqConcFin2.cf2_temp.
Proof. exact UpReqConcFin2.cf2_temp_pos. Defined.

(* Delta_pos slot: carrier span positivity. *)
Theorem mti_Delta_pos_supply : real_lt real_zero UpReqConcFin2.cf2_Delta.
Proof. exact UpReqConcFin2.cf2_Delta_pos. Defined.

(* expf_pos slot: carrier exponential pointwise positivity. *)
Theorem mti_expf_pos_supply : forall x : Real, real_lt real_zero (uabd1x_expf x).
Proof. exact uabd1x_expf_pos. Defined.

(* expf_zero slot: carrier exponential unit value. *)
Theorem mti_expf_zero_supply : real_eq (uabd1x_expf real_zero) real_one.
Proof. exact uabd1x_expf_zero. Defined.

(* expf_plus slot: carrier exponential additivity. *)
Theorem mti_expf_plus_supply : forall a b : Real,
  real_eq (uabd1x_expf (real_plus a b))
          (real_mult (uabd1x_expf a) (uabd1x_expf b)).
Proof. exact uabd1x_expf_plus. Defined.

(* expf_mono_lt slot: carrier exponential strict monotonicity. *)
Theorem mti_expf_mono_lt_supply : forall a b : Real,
  real_lt a b -> real_lt (uabd1x_expf a) (uabd1x_expf b).
Proof. exact uabd1x_expf_mono_lt. Defined.

End MtiCarrierSupply.

(* ============ Assumption audit: one print per theorem ============ *)
Print Assumptions mti_lo_pos_if.
Print Assumptions mti_lo_lt_one_if.
Print Assumptions mti_delta_star_lt_one_if.
Print Assumptions mti_kappa_pos_if.
Print Assumptions mti_kappa_lt_one_if.
Print Assumptions mti_kappa_package_if.
Print Assumptions mti_select_of_package.
Print Assumptions mti_amt_attention_mixing_time.
Print Assumptions mti_temp_pos_supply.
Print Assumptions mti_Delta_pos_supply.
Print Assumptions mti_expf_pos_supply.
Print Assumptions mti_expf_zero_supply.
Print Assumptions mti_expf_plus_supply.
Print Assumptions mti_expf_mono_lt_supply.
