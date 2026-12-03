(* ========================================================================= *)
(* Module  : planb4_calib_chain_host_n16                                     *)
(* Mission.  Calibration anchors at index n = 16 for the A- and B-channel    *)
(*   rational assemblies [planb4_abqA 16] and [planb4_abqB 16]. Each anchor  *)
(*   certifies on the Set-level equality carrier [zzId] that the canonical   *)
(*   numerator [Qnum] of the assembled value matches the tabulated integer   *)
(*   entry [planb3_g1_A 16] or [planb3_g1_B 16], closing from the imported   *)
(*   chain-tail literal certificates [pb4cwin_abqAeq_n16] and                *)
(*   [pb4cwin_abqBeq_n16] with one concrete integer comparison rather than   *)
(*   re-evaluating the Laurent expansion or summation fold.                  *)
(* Dependencies.  Stdlib [QArith.QArith], [ZArith.ZArith]; [zzm1_gauss]      *)
(*   ([zzId], [zzIdR]); [planb4_g1_ab_def] ([planb4_abqA], [planb4_abqB]);   *)
(*   [planb3_g1_calib] ([planb3_g1_A], [planb3_g1_B]);                       *)
(*   [planb4_calib_chain_build_n16] ([pb4cwin_abqAeq_n16],                   *)
(*   [pb4cwin_abqBeq_n16]).                                                  *)
(* References.  [planb4_calib_chain_build_n16.v] (chain-tail certificates    *)
(*   at n = 16); [planb4_g1_ab_def.v] (rational assembly definitions);       *)
(*   [planb3_g1_calib.v] (tabulated calibration integers for n = 1..40).     *)
(* Constructivity.  Every statement face is Set-carried via [zzId] over      *)
(*   [bool] with zero [Prop] statements and zero [Prop] components; both     *)
(*   anchors are transparent ([Defined]) via direct Set-level transport      *)
(*   along [zzId] plus one concrete integer comparison ([vm_compute]         *)
(*   confined to the concrete numeral pins). Zero axioms, zero admits;       *)
(*   all proofs close transparently with [Defined]; [Print Assumptions]      *)
(*   audits both anchors below.                                              *)
(* Build.  rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""      *)
(*   planb4_calib_chain_host_n16.v (Rocq 9.3.0).                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n16.

(* A-channel anchor: the assembled numerator at n = 16 matches the
   tabulated integer entry. *)
Example pb4cwin_ab_Acal_n16 :
  zzId (Z.eqb (Qnum (planb4_abqA 16)) (planb3_g1_A 16)) true.
Proof.
  refine (match pb4cwin_abqAeq_n16 in zzId _ q
            return zzId (Z.eqb (Qnum q) (planb3_g1_A 16)) true ->
                   zzId (Z.eqb (Qnum (planb4_abqA 16)) (planb3_g1_A 16)) true
          with
          | zzIdR => fun h => h
          end _).
  vm_compute. exact zzIdR.
Defined.

(* B-channel anchor: the s-channel twin at n = 16. *)
Example pb4cwin_ab_Bcal_n16 :
  zzId (Z.eqb (Qnum (planb4_abqB 16)) (planb3_g1_B 16)) true.
Proof.
  refine (match pb4cwin_abqBeq_n16 in zzId _ q
            return zzId (Z.eqb (Qnum q) (planb3_g1_B 16)) true ->
                   zzId (Z.eqb (Qnum (planb4_abqB 16)) (planb3_g1_B 16)) true
          with
          | zzIdR => fun h => h
          end _).
  vm_compute. exact zzIdR.
Defined.

(* ========================================================================= *)
(* Assumption audit                                                          *)
(* ========================================================================= *)

Print Assumptions pb4cwin_ab_Acal_n16.
Print Assumptions pb4cwin_ab_Bcal_n16.
