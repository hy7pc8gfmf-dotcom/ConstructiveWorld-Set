(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n19                                    *)
(* Mission. Calibwin group-(c) anchor twins at the window point n = 19: each *)
(*   anchor states the Set boolean face zzId (Z.eqb (Qnum (planb4_abqA 19))  *)
(*   (planb3_g1_A 19)) true, with the B-channel twin stated the same way,    *)
(*   and is closed from the chain-tail literal certificates                  *)
(*   pb4cwin_abqAeq_n19 and pb4cwin_abqBeq_n19 imported from the build file  *)
(*   plus one small integer comparison, so no anchor here re-triggers the    *)
(*   Laurent chain or the fold.                                              *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA, planb4_abqB);                *)
(*   planb3_g1_calib (planb3_g1_A, planb3_g1_B frozen tables);               *)
(*   planb4_calib_chain_build_n19 (pb4cwin_abqAeq_n19, pb4cwin_abqBeq_n19);  *)
(*   planb4_calib_chain_glue_qred (pb4cwin_zzId_eq); zzm1_gauss (zzId,       *)
(*   zzId_from_eq); Stdlib QArith.QArith, QArith.Qcanon, ZArith.ZArith, List.*)
(* References. planb4_g1_calibwin_b1.v / planb4_g1_calibwin_b2.v (the landed *)
(*   anchor face this file twins); planb4_g1_ab_def.v:157-181 (the group-(c) *)
(*   anchor block); planb4_calib_chain_glue_qred.v:24-27 (zzId projector).   *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" planb4_calib_chain_host_n19.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n19.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n19 :
  zzId (Z.eqb (Qnum (planb4_abqA 19)) (planb3_g1_A 19)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n19).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n19.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n19 :
  zzId (Z.eqb (Qnum (planb4_abqB 19)) (planb3_g1_B 19)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n19).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n19.
