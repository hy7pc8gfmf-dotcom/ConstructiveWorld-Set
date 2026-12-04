(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n11                                    *)
(* Mission. Host calibration anchors at window index n = 11 for the A and B  *)
(*   channels, verifying that the rational numerators of planb4_abqA 11 and  *)
(*   planb4_abqB 11 match the frozen calibration table rows planb3_g1_A 11   *)
(*   and planb3_g1_B 11 via the chain-tail certificates imported from        *)
(*   planb4_calib_chain_build_n11.                                           *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qcanon, ZArith.ZArith, List;   *)
(*   zzm1_gauss; planb4_g1_ab_def; planb3_g1_calib;                          *)
(*   planb4_calib_chain_glue_qred; planb4_calib_chain_build_n11.             *)
(* References. Frozen calibration tables in planb3_g1_calib; assembly        *)
(*   definitions in planb4_g1_ab_def; window-point certificates in           *)
(*   planb4_calib_chain_build_n11.                                           *)
(* Constructivity. All conclusions live in Set on the zzId carrier; proofs   *)
(*   are constructive, ending Defined, assumption-free, with no classical    *)
(*   extensions.                                                             *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   planb4_calib_chain_host_n11.v                                           *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n11.

(* A-channel calibration anchor at n = 11 against the frozen table row. *)
Example pb4cwin_ab_Acal_n11 :
  zzId (Z.eqb (Qnum (planb4_abqA 11)) (planb3_g1_A 11)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n11).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n11.

(* B-channel calibration anchor at n = 11 against the frozen table row. *)
Example pb4cwin_ab_Bcal_n11 :
  zzId (Z.eqb (Qnum (planb4_abqB 11)) (planb3_g1_B 11)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n11).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n11.
