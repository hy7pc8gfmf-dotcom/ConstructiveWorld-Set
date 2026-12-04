(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n25                                    *)
(* Mission. The two calibration anchors at the window point n = 25: the     *)
(*   numerator faces of the assembled channel values planb4_abqA 25 and     *)
(*   planb4_abqB 25 agree with the frozen integer rows planb3_g1_A 25 and   *)
(*   planb3_g1_B 25, stated on the zzId Set-level equality carrier.         *)
(* Dependencies. zzm1_gauss (zzId carrier, zzIdR, zzId_bool);               *)
(*   planb4_g1_ab_def (planb4_abqA, planb4_abqB); planb3_g1_calib (the      *)
(*   frozen integer tables planb3_g1_A, planb3_g1_B);                       *)
(*   planb4_calib_chain_glue_qred (canonicalization bridges);               *)
(*   planb4_calib_chain_build_n25 (the chain-tail certificates              *)
(*   pb4cwin_abqAeq_n25, pb4cwin_abqBeq_n25 and the projector               *)
(*   pb4cwin_projQ); Stdlib QArith.QArith, QArith.Qcanon, ZArith, List.     *)
(* References. planb4_g1_ab_def.v, group (c) anchor block (the anchor face  *)
(*   restated here at n = 25); planb4_calib_chain_build_n25.v, lines 371    *)
(*   and 391 (the chain-tail certificates each proof closes from).          *)
(* Constructivity. All conclusions live in Set on the zzId carrier; each    *)
(*   proof rewrites once from an imported chain-tail certificate and        *)
(*   closes with one small integer comparison, so no anchor re-triggers     *)
(*   the Laurent chain or the fold; zero axioms, zero admits, no classical  *)
(*   extensions; both anchors end Defined.                                  *)
(* Build. rocq c -native-compiler no -q -Q <vo pool> "" -Q <rolling vo> ""  *)
(*   planb4_calib_chain_host_n25.v                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n25.

(* Section 1. A-channel anchor at n = 25: the numerator of the assembled A
   value agrees with the frozen row, through the chain-tail certificate. *)
Example pb4cwin_ab_Acal_n25 :
  zzId (Z.eqb (Qnum (planb4_abqA 25)) (planb3_g1_A 25)) true.
Proof.
  apply zzId_bool.
  rewrite (pb4cwin_projQ pb4cwin_abqAeq_n25).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n25.

(* Section 2. B-channel anchor at n = 25: the same closure from the
   B-channel chain-tail certificate. *)
Example pb4cwin_ab_Bcal_n25 :
  zzId (Z.eqb (Qnum (planb4_abqB 25)) (planb3_g1_B 25)) true.
Proof.
  apply zzId_bool.
  rewrite (pb4cwin_projQ pb4cwin_abqBeq_n25).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n25.
