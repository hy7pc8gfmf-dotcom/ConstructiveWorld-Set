(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n14                                    *)
(* Mission. Host the two landed calibwin group-(c) anchor twins at n = 14:   *)
(*   each anchor states the boolean face on the zzId Set carrier,            *)
(*   zzId (Z.eqb (Qnum (planb4_abqX 14)) (planb3_g1_X 14)) true for X = A,B, *)
(*   rewrites the assembled rational with the chain-tail literal certificate *)
(*   pb4cwin_abqXeq_n14, and closes with one small integer comparison, so    *)
(*   no anchor re-triggers the Laurent chain or the principal fold.          *)
(* Dependencies. zzm1_gauss (zzId, zzIdR, zzId_from_eq); planb4_g1_ab_def    *)
(*   (planb4_abqA, planb4_abqB); planb3_g1_calib (planb3_g1_A, planb3_g1_B); *)
(*   planb4_calib_chain_build_n14 (pb4cwin_abqAeq_n14, pb4cwin_abqBeq_n14,   *)
(*   pb4cwin_carrier_eqQ); Stdlib QArith, Qcanon, ZArith, List.              *)
(* References. planb4_g1_calibwin_b1.v / planb4_g1_calibwin_b2.v (the landed *)
(*   anchor faces twinned here); planb4_g1_ab_def.v:60-67;                   *)
(*   planb3_g1_calib.v:36,83 (the frozen integer table rows).                *)
(* Constructivity. Both anchor statements live in Set on the zzId carrier;   *)
(*   Prop equality survives only inside proof bodies (zzId_from_eq and the   *)
(*   carrier projection pb4cwin_carrier_eqQ); both proofs end Defined and    *)
(*   are assumption-free, with no classical extensions.                      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   planb4_calib_chain_host_n14.v                                           *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n14.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n14 :
  zzId (Z.eqb (Qnum (planb4_abqA 14)) (planb3_g1_A 14)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_carrier_eqQ pb4cwin_abqAeq_n14).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n14.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n14 :
  zzId (Z.eqb (Qnum (planb4_abqB 14)) (planb3_g1_B 14)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_carrier_eqQ pb4cwin_abqBeq_n14).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n14.
