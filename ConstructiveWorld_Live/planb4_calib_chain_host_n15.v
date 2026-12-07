(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n15                                *)
(* Mission. Host calibration anchors at window index n = 15, closed from *)
(*          the chain-tail literal certificates rather than re-running   *)
(*          the Laurent expansion or fold. Each anchor certifies on the  *)
(*          Set-borne zzId carrier that Z.eqb (Qnum (planb4_abqX 15))    *)
(*          (planb3_g1_X 15) evaluates to true by rewriting with         *)
(*          pb4cwin_abqXeq_n15 and discharging one integer comparison.   *)
(* Dependencies. zzm1_gauss (zzId Set carrier, zzId_from_eq);            *)
(*          planb4_g1_ab_def (planb4_abqA, planb4_abqB);                 *)
(*          planb3_g1_calib (planb3_g1_A, planb3_g1_B);                  *)
(*          planb4_calib_chain_build_n15 (pb4cw_eq_of,                   *)
(*          pb4cwin_abqAeq_n15, pb4cwin_abqBeq_n15);                     *)
(*          Stdlib QArith.QArith, QArith.Qcanon, ZArith.ZArith, List.    *)
(* References. planb4_g1_ab_def.v (group-(c) calibration anchor block);  *)
(*          planb4_calib_chain_build_n15.v (chain-tail certificates).    *)
(* Constructivity. Both statement faces are Set-borne on the zzId        *)
(*          carrier with zero Prop-sorted statements; both proofs close  *)
(*          transparently with Defined; Leibniz equality appears only    *)
(*          inside proof bodies via the constructive one-match           *)
(*          projection pb4cw_eq_of; vm_compute is confined to the        *)
(*          concrete integer comparison pins; axiom-free, audited below. *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""   *)
(*          planb4_calib_chain_host_n15.v (Rocq 9.3.0).                  *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n15.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n15 :
  zzId (Z.eqb (Qnum (planb4_abqA 15)) (planb3_g1_A 15)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cw_eq_of pb4cwin_abqAeq_n15).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n15 :
  zzId (Z.eqb (Qnum (planb4_abqB 15)) (planb3_g1_B 15)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cw_eq_of pb4cwin_abqBeq_n15).
  vm_compute. reflexivity.
Defined.

(* ===================================================================== *)
(* Assumption audit                                                      *)
(* ===================================================================== *)

Print Assumptions pb4cwin_ab_Acal_n15.
Print Assumptions pb4cwin_ab_Bcal_n15.
