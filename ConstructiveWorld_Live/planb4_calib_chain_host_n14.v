(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n14                                    *)
(* Mission. Calibration-table agreement anchors at window point n = 14 for   *)
(*   both the A-channel and B-channel rational assemblies: certifies that    *)
(*   the canonicalized numerator Qnum (planb4_abqA 14) equals planb3_g1_A 14 *)
(*   and Qnum (planb4_abqB 14) equals planb3_g1_B 14 on the Set-valued       *)
(*   identity carrier zzId, rewriting through the imported chain-tail        *)
(*   certificates pb4cwin_abqAeq_n14 and pb4cwin_abqBeq_n14 so neither proof *)
(*   re-evaluates the Laurent expansion or the principal-part fold.          *)
(* Dependencies. zzm1_gauss (zzId, zzIdR, zzId_bool); planb4_g1_ab_def       *)
(*   (planb4_abqA, planb4_abqB); planb3_g1_calib (planb3_g1_A, planb3_g1_B); *)
(*   planb4_calib_chain_build_n14 (pb4cwin_abqAeq_n14, pb4cwin_abqBeq_n14);  *)
(*   Stdlib QArith.QArith, ZArith.ZArith.                                    *)
(* References. planb4_g1_ab_def.v:157-181 (group-(c) calibration anchor      *)
(*   shape for n = 1..6); planb4_calib_chain_build_n14.v:266-295 (imported   *)
(*   chain-tail rational equality certificates at n = 14).                   *)
(* Constructivity. Both statement faces are Set-borne on the zzId carrier    *)
(*   with boolean Z.eqb predicates; zero Prop statements, zero axioms, zero  *)
(*   classical logic, zero admits. Constructive Prop equality is used solely *)
(*   inside the proof bodies via zzId_bool and local carrier elimination;    *)
(*   both proofs are transparent (Defined); vm_compute is confined to the    *)
(*   concrete integer equality checks after rewriting.                       *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                 *)
(*   planb4_calib_chain_host_n14.v.                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n14.

(* ========================================================================= *)
(* Calibration-table anchors at n = 14                                       *)
(* ========================================================================= *)

(* A-channel anchor: the assembled numerator matches the frozen table row. *)
Example pb4cwin_ab_Acal_n14 :
  zzId (Z.eqb (Qnum (planb4_abqA 14)) (planb3_g1_A 14)) true.
Proof.
  apply zzId_bool.
  rewrite (match pb4cwin_abqAeq_n14 in zzId _ y return planb4_abqA 14 = y with
           | zzIdR => eq_refl
           end).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n14 :
  zzId (Z.eqb (Qnum (planb4_abqB 14)) (planb3_g1_B 14)) true.
Proof.
  apply zzId_bool.
  rewrite (match pb4cwin_abqBeq_n14 in zzId _ y return planb4_abqB 14 = y with
           | zzIdR => eq_refl
           end).
  vm_compute. reflexivity.
Defined.

(* ========================================================================= *)
(* Assumption audit                                                          *)
(* ========================================================================= *)

Print Assumptions pb4cwin_ab_Acal_n14.
Print Assumptions pb4cwin_ab_Bcal_n14.
