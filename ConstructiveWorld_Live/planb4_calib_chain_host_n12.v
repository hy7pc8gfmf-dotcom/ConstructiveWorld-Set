(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n12                                    *)
(* Mission. Prove the A-channel and B-channel calibration anchors at index   *)
(*   n = 12 in Set, certifying that the numerators of planb4_abqA 12 and     *)
(*   planb4_abqB 12 match the frozen table entries planb3_g1_A 12 and        *)
(*   planb3_g1_B 12 via the chain-tail certificates from                     *)
(*   planb4_calib_chain_build_n12 without re-evaluating the Laurent chain.   *)
(* Dependencies. zzm1_gauss; planb4_g1_ab_def; planb3_g1_calib;              *)
(*   planb4_calib_chain_glue_qred; planb4_calib_chain_build_n12;             *)
(*   Stdlib QArith, Qcanon, ZArith, List.                                    *)
(* References. planb4_g1_ab_def (group-(c) calibration anchors);             *)
(*   planb3_g1_calib (frozen calibration tables);                            *)
(*   planb4_calib_chain_build_n12 (chain-tail rational certificates).        *)
(* Constructivity. All conclusions live in Set on the zzId equality carrier; *)
(*   proofs are constructive, transparent, and complete, ending Defined,     *)
(*   assumption-free, with no classical extensions.                          *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live ""         *)
(*   planb4_calib_chain_host_n12.v                                           *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n12.

(* A-channel anchor: numerator of planb4_abqA 12 matches planb3_g1_A 12. *)
Lemma pb4cwin_ab_Acal_n12 :
  zzId (Z.eqb (Qnum (planb4_abqA 12)) (planb3_g1_A 12)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n12).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n12.

(* B-channel anchor: numerator of planb4_abqB 12 matches planb3_g1_B 12. *)
Lemma pb4cwin_ab_Bcal_n12 :
  zzId (Z.eqb (Qnum (planb4_abqB 12)) (planb3_g1_B 12)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n12).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n12.
