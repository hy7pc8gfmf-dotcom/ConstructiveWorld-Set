(* ===================================================================== *)
(* Module   : planb4_g1_calibwin_b2                                      *)
(* Mission. The calibration-window anchors at n = 13..18 on the Set-     *)
(*   level identity carrier zzId.  Group (b), integrality: each          *)
(*   assembled value planb4_abqA/abqB n is integer-valued, its boolean   *)
(*   self-test Qeq_bool (inject_Z (Qnum v)) v returning true; each       *)
(*   proof rewrites the point's chain-tail literal certificate and       *)
(*   closes by one concrete boolean evaluation.  Group (c), the frozen   *)
(*   tables: Z.eqb (Qnum (planb4_abqA/abqB n)) (planb3_g1_A/B n)         *)
(*   returns true; each anchor is the matching host twin certificate     *)
(*   taken verbatim, no computation of its own.                          *)
(* Dependencies. zzm1_gauss (zzId, zzIdR, zzId_from_eq);                 *)
(*   planb4_g1_ab_def (planb4_abqA, planb4_abqB); planb3_g1_calib        *)
(*   (planb3_g1_A, planb3_g1_B); planb4_calib_chain_build_n13..n18       *)
(*   (chain-tail literal certificates); planb4_calib_chain_host_n13..n18 *)
(*   (calibration twins); Stdlib QArith.QArith, ZArith.ZArith.           *)
(* References. planb4_g1_ab_def.v (the same shapes at n = 1..6);         *)
(*   planb3_g1_calib (frozen tables); planb4_g1_calibwin_b1.v (n = 7..12). *)
(* Constructivity. Every statement face is a Set-carried zzId            *)
(*   certificate over a decidable boolean test (Qeq_bool / Z.eqb), the   *)
(*   single-constructor genus of the QeqT family; zero Prop statements,  *)
(*   zero Prop components inside the carrier, zero axioms.  Prop         *)
(*   equality survives only inside proof bodies, through the transparent *)
(*   bridges zzId_from_eq and the use-site constructor projection.  All  *)
(*   proofs end Defined: the conclusions are Set-carried, so no          *)
(*   pure-Prop bridge face arises and no opaque terminator is used; the  *)
(*   confined to the concrete n = 13..18 pins.                           *)
(* Build. rocq c -native-compiler no -q -Q <module tree root> ""         *)
(*   planb4_g1_calibwin_b2.v (products land beside this file).           *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n13.
Require Import planb4_calib_chain_build_n14.
Require Import planb4_calib_chain_build_n15.
Require Import planb4_calib_chain_build_n16.
Require Import planb4_calib_chain_build_n17.
Require Import planb4_calib_chain_build_n18.
Require Import planb4_calib_chain_host_n13.
Require Import planb4_calib_chain_host_n14.
Require Import planb4_calib_chain_host_n15.
Require Import planb4_calib_chain_host_n16.
Require Import planb4_calib_chain_host_n17.
Require Import planb4_calib_chain_host_n18.

(* Use-site projection: the Leibniz face of a carrier certificate,
   assembled by matching the single constructor zzIdR (the library
   use-site idiom).  Every rewrite below goes through this transparent
   Definition; no generic lemma touches a statement face. *)
Definition pb4win_leib {A : Set} {x y : A} (p : zzId x y) : x = y :=
  match p in zzId _ y' return x = y' with
  | zzIdR => eq_refl
  end.

(* ================================================================== *)
(* Group (b): both assembled channels are integer-valued at every n   *)
(* of the window points 13..18, stated on the carrier: the boolean    *)
(* round trip Qeq_bool (inject_Z (Qnum v)) v returns true; each proof *)
(* rewrites the point's chain-tail literal certificate onto the       *)
(* integer literal, then one concrete boolean evaluation.             *)
(* ================================================================== *)

Example planb4_abqA_int_13 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 13))) (planb4_abqA 13)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqAeq_n13).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_13 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 13))) (planb4_abqB 13)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqBeq_n13).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_14 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 14))) (planb4_abqA 14)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqAeq_n14).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_14 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 14))) (planb4_abqB 14)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqBeq_n14).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_15 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 15))) (planb4_abqA 15)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqAeq_n15).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_15 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 15))) (planb4_abqB 15)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqBeq_n15).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_16 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 16))) (planb4_abqA 16)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqAeq_n16).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_16 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 16))) (planb4_abqB 16)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqBeq_n16).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_17 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 17))) (planb4_abqA 17)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqAeq_n17).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_17 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 17))) (planb4_abqB 17)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqBeq_n17).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_18 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 18))) (planb4_abqA 18)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqAeq_n18).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_18 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 18))) (planb4_abqB 18)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4win_leib pb4cwin_abqBeq_n18).
  vm_compute. reflexivity.
Defined.

(* ================================================================== *)
(* Group (c): the assembled numerators bite the frozen calibration    *)
(* tables over the window points, stated on the carrier: Z.eqb of the *)
(* numerator against the table row returns true.  Each anchor is the  *)
(* matching host twin certificate taken verbatim, zero computation.   *)
(* ================================================================== *)

Example planb4_ab_Acal_13 :
  zzId (Z.eqb (Qnum (planb4_abqA 13)) (planb3_g1_A 13)) true :=
  pb4cwin_ab_Acal_n13_carrier.

Example planb4_ab_Bcal_13 :
  zzId (Z.eqb (Qnum (planb4_abqB 13)) (planb3_g1_B 13)) true :=
  pb4cwin_ab_Bcal_n13_carrier.

Example planb4_ab_Acal_14 :
  zzId (Z.eqb (Qnum (planb4_abqA 14)) (planb3_g1_A 14)) true :=
  pb4cwin_ab_Acal_n14.

Example planb4_ab_Bcal_14 :
  zzId (Z.eqb (Qnum (planb4_abqB 14)) (planb3_g1_B 14)) true :=
  pb4cwin_ab_Bcal_n14.

Example planb4_ab_Acal_15 :
  zzId (Z.eqb (Qnum (planb4_abqA 15)) (planb3_g1_A 15)) true :=
  pb4cwin_ab_Acal_n15.

Example planb4_ab_Bcal_15 :
  zzId (Z.eqb (Qnum (planb4_abqB 15)) (planb3_g1_B 15)) true :=
  pb4cwin_ab_Bcal_n15.

Example planb4_ab_Acal_16 :
  zzId (Z.eqb (Qnum (planb4_abqA 16)) (planb3_g1_A 16)) true :=
  pb4cwin_ab_Acal_n16.

Example planb4_ab_Bcal_16 :
  zzId (Z.eqb (Qnum (planb4_abqB 16)) (planb3_g1_B 16)) true :=
  pb4cwin_ab_Bcal_n16.

Example planb4_ab_Acal_17 :
  zzId (Z.eqb (Qnum (planb4_abqA 17)) (planb3_g1_A 17)) true :=
  pb4cwin_ab_Acal_n17.

Example planb4_ab_Bcal_17 :
  zzId (Z.eqb (Qnum (planb4_abqB 17)) (planb3_g1_B 17)) true :=
  pb4cwin_ab_Bcal_n17.

Example planb4_ab_Acal_18 :
  zzId (Z.eqb (Qnum (planb4_abqA 18)) (planb3_g1_A 18)) true :=
  pb4cwin_ab_Acal_n18.

Example planb4_ab_Bcal_18 :
  zzId (Z.eqb (Qnum (planb4_abqB 18)) (planb3_g1_B 18)) true :=
  pb4cwin_ab_Bcal_n18.

(* ================================================================== *)
(* Assumption audit over the window anchors.                          *)
(* ================================================================== *)

Print Assumptions planb4_abqA_int_13.
Print Assumptions planb4_abqB_int_13.
Print Assumptions planb4_ab_Acal_13.
Print Assumptions planb4_ab_Bcal_13.
Print Assumptions planb4_abqA_int_14.
Print Assumptions planb4_abqB_int_14.
Print Assumptions planb4_ab_Acal_14.
Print Assumptions planb4_ab_Bcal_14.
Print Assumptions planb4_abqA_int_15.
Print Assumptions planb4_abqB_int_15.
Print Assumptions planb4_ab_Acal_15.
Print Assumptions planb4_ab_Bcal_15.
Print Assumptions planb4_abqA_int_16.
Print Assumptions planb4_abqB_int_16.
Print Assumptions planb4_ab_Acal_16.
Print Assumptions planb4_ab_Bcal_16.
Print Assumptions planb4_abqA_int_17.
Print Assumptions planb4_abqB_int_17.
Print Assumptions planb4_ab_Acal_17.
Print Assumptions planb4_ab_Bcal_17.
Print Assumptions planb4_abqA_int_18.
Print Assumptions planb4_abqB_int_18.
Print Assumptions planb4_ab_Acal_18.
Print Assumptions planb4_ab_Bcal_18.
