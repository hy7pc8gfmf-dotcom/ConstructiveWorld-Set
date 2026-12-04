(* ===================================================================== *)
(* Mission. Twelve pins at the window points n = 31..36 for the two      *)
(*            assembled rational channels planb4_abqA / planb4_abqB      *)
(*            (the ZZ2020 integer assembly 2^(-floor(5n/2)+2) L_n        *)
(*            (-1)^(n+1) r_n and its s-channel twin), continuing the     *)
(*            n = 1..6 anchors of planb4_g1_ab_def: group (b) each       *)
(*            channel value is an integer-valued rational (the           *)
(*            Qnum/inject_Z round trip through Qeq_bool); group (c)      *)
(*            the numerators land on the frozen tables                   *)
(*            planb3_g1_A / planb3_g1_B (Z.eqb).                         *)
(* Dependencies. planb4_g1_ab_def; planb3_g1_calib (frozen tables);      *)
(*            zzm1_gauss (zzId Set carrier);                             *)
(*            planb4_calib_chain_build_n31..n36 (integer literal         *)
(*            certificates); planb4_calib_chain_host_n31..n36 (twin      *)
(*            pins); Stdlib QArith/ZArith.                               *)
(* References. planb4_g1_ab_def.v Sections 3-4 (the anchor faces         *)
(*            continued here); planb4_calib_chain_host_n31.v (idiom).    *)
(* Constructivity. Every statement face is Set-valued on the zzId        *)
(*            carrier, equivalent to a decidable boolean pin (Qeq_bool   *)
(*            or Z.eqb against true): zero Prop statements, zero         *)
(*            Prop-valued predicates, zero sig-with-Prop components.     *)
(*            All proofs are transparent Defined or verbatim term        *)
(*            reuses, no Qed (no opaque Prop bridge face); the only      *)
(*            propositional content is the single-constructor zzId       *)
(*            elimination inside proof bodies.  Zero                     *)
(*            axioms/admits/premises; vm_compute on concrete pins.       *)
(* Build. rocq c -native-compiler no -q -Q <module tree                  *)
(*            ConstructiveWorld_Live> "" planb4_g1_calibwin_b5.v         *)
(*            (Rocq 9.3.0; products stay beside the piece).              *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n31.
Require Import planb4_calib_chain_build_n32.
Require Import planb4_calib_chain_build_n33.
Require Import planb4_calib_chain_build_n34.
Require Import planb4_calib_chain_build_n35.
Require Import planb4_calib_chain_build_n36.
Require Import planb4_calib_chain_host_n31.
Require Import planb4_calib_chain_host_n32.
Require Import planb4_calib_chain_host_n33.
Require Import planb4_calib_chain_host_n34.
Require Import planb4_calib_chain_host_n35.
Require Import planb4_calib_chain_host_n36.

(* ================================================================== *)
(* Group (b): both assembled channels are integer-valued rationals    *)
(* at every point n = 31..36 (Q representation free: Qeq_bool through *)
(* the Qnum/inject_Z round trip, carried on the zzId Set carrier).    *)
(* Each proof trades the point's integer literal certificate from the *)
(* small-step calibration chain for one concrete numeral, then closes *)
(* by computation on that numeral.                                    *)
(* ================================================================== *)

Example planb4_abqA_int_31 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 31))) (planb4_abqA 31)) true.
Proof.
  assert (Hq : planb4_abqA 31 = inject_Z pb4cwin_litA_n31).
  { exact (match pb4cwin_abqAeq_n31 in zzId _ y'
           return planb4_abqA 31 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_31 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 31))) (planb4_abqB 31)) true.
Proof.
  assert (Hq : planb4_abqB 31 = inject_Z pb4cwin_litB_n31).
  { exact (match pb4cwin_abqBeq_n31 in zzId _ y'
           return planb4_abqB 31 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_32 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 32))) (planb4_abqA 32)) true.
Proof.
  assert (Hq : planb4_abqA 32 = inject_Z pb4cwin_litA_n32).
  { exact (match pb4cwin_abqAeq_n32 in zzId _ y'
           return planb4_abqA 32 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_32 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 32))) (planb4_abqB 32)) true.
Proof.
  assert (Hq : planb4_abqB 32 = inject_Z pb4cwin_litB_n32).
  { exact (match pb4cwin_abqBeq_n32 in zzId _ y'
           return planb4_abqB 32 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_33 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 33))) (planb4_abqA 33)) true.
Proof.
  assert (Hq : planb4_abqA 33 = inject_Z pb4cwin_litA_n33).
  { exact (match pb4cwin_abqAeq_n33 in zzId _ y'
           return planb4_abqA 33 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_33 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 33))) (planb4_abqB 33)) true.
Proof.
  assert (Hq : planb4_abqB 33 = inject_Z pb4cwin_litB_n33).
  { exact (match pb4cwin_abqBeq_n33 in zzId _ y'
           return planb4_abqB 33 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_34 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 34))) (planb4_abqA 34)) true.
Proof.
  assert (Hq : planb4_abqA 34 = inject_Z pb4cwin_litA_n34).
  { exact (match pb4cwin_abqAeq_n34 in zzId _ y'
           return planb4_abqA 34 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_34 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 34))) (planb4_abqB 34)) true.
Proof.
  assert (Hq : planb4_abqB 34 = inject_Z pb4cwin_litB_n34).
  { exact (match pb4cwin_abqBeq_n34 in zzId _ y'
           return planb4_abqB 34 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_35 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 35))) (planb4_abqA 35)) true.
Proof.
  assert (Hq : planb4_abqA 35 = inject_Z pb4cwin_litA_n35).
  { exact (match pb4cwin_abqAeq_n35 in zzId _ y'
           return planb4_abqA 35 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_35 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 35))) (planb4_abqB 35)) true.
Proof.
  assert (Hq : planb4_abqB 35 = inject_Z pb4cwin_litB_n35).
  { exact (match pb4cwin_abqBeq_n35 in zzId _ y'
           return planb4_abqB 35 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_36 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 36))) (planb4_abqA 36)) true.
Proof.
  assert (Hq : planb4_abqA 36 = inject_Z pb4cwin_litA_n36).
  { exact (match pb4cwin_abqAeq_n36 in zzId _ y'
           return planb4_abqA 36 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_36 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 36))) (planb4_abqB 36)) true.
Proof.
  assert (Hq : planb4_abqB 36 = inject_Z pb4cwin_litB_n36).
  { exact (match pb4cwin_abqBeq_n36 in zzId _ y'
           return planb4_abqB 36 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

(* ================================================================== *)
(* Group (c): the assembled numerators land on the frozen calibration *)
(* tables (the exact machine verification of the assembly formula at  *)
(* n = 31..36, carried on the zzId Set carrier).  n = 32..36 reuse    *)
(* the landed twin pins verbatim, zero computation here; n = 31       *)
(* re-folds its boolean-faced twin onto the carrier with the          *)
(* transparent single-constructor bridge zzId_from_eq.                *)
(* ================================================================== *)

Example planb4_ab_Acal_31 :
  zzId (Z.eqb (Qnum (planb4_abqA 31)) (planb3_g1_A 31)) true :=
  zzId_from_eq pb4cwin_ab_Acal_n31.

Example planb4_ab_Bcal_31 :
  zzId (Z.eqb (Qnum (planb4_abqB 31)) (planb3_g1_B 31)) true :=
  zzId_from_eq pb4cwin_ab_Bcal_n31.

Example planb4_ab_Acal_32 :
  zzId (Z.eqb (Qnum (planb4_abqA 32)) (planb3_g1_A 32)) true :=
  pb4cwin_ab_Acal_n32.

Example planb4_ab_Bcal_32 :
  zzId (Z.eqb (Qnum (planb4_abqB 32)) (planb3_g1_B 32)) true :=
  pb4cwin_ab_Bcal_n32.

Example planb4_ab_Acal_33 :
  zzId (Z.eqb (Qnum (planb4_abqA 33)) (planb3_g1_A 33)) true :=
  pb4cwin_ab_Acal_n33.

Example planb4_ab_Bcal_33 :
  zzId (Z.eqb (Qnum (planb4_abqB 33)) (planb3_g1_B 33)) true :=
  pb4cwin_ab_Bcal_n33.

Example planb4_ab_Acal_34 :
  zzId (Z.eqb (Qnum (planb4_abqA 34)) (planb3_g1_A 34)) true :=
  pb4cwin_ab_Acal_n34.

Example planb4_ab_Bcal_34 :
  zzId (Z.eqb (Qnum (planb4_abqB 34)) (planb3_g1_B 34)) true :=
  pb4cwin_ab_Bcal_n34.

Example planb4_ab_Acal_35 :
  zzId (Z.eqb (Qnum (planb4_abqA 35)) (planb3_g1_A 35)) true :=
  pb4cwin_ab_Acal_n35.

Example planb4_ab_Bcal_35 :
  zzId (Z.eqb (Qnum (planb4_abqB 35)) (planb3_g1_B 35)) true :=
  pb4cwin_ab_Bcal_n35.

Example planb4_ab_Acal_36 :
  zzId (Z.eqb (Qnum (planb4_abqA 36)) (planb3_g1_A 36)) true :=
  pb4cwin_ab_Acal_n36.

Example planb4_ab_Bcal_36 :
  zzId (Z.eqb (Qnum (planb4_abqB 36)) (planb3_g1_B 36)) true :=
  pb4cwin_ab_Bcal_n36.

(* ================================================================== *)
(* Assumption audit: one line per anchor of this piece.               *)
(* ================================================================== *)

Print Assumptions planb4_abqA_int_31.
Print Assumptions planb4_abqB_int_31.
Print Assumptions planb4_abqA_int_32.
Print Assumptions planb4_abqB_int_32.
Print Assumptions planb4_abqA_int_33.
Print Assumptions planb4_abqB_int_33.
Print Assumptions planb4_abqA_int_34.
Print Assumptions planb4_abqB_int_34.
Print Assumptions planb4_abqA_int_35.
Print Assumptions planb4_abqB_int_35.
Print Assumptions planb4_abqA_int_36.
Print Assumptions planb4_abqB_int_36.
Print Assumptions planb4_ab_Acal_31.
Print Assumptions planb4_ab_Bcal_31.
Print Assumptions planb4_ab_Acal_32.
Print Assumptions planb4_ab_Bcal_32.
Print Assumptions planb4_ab_Acal_33.
Print Assumptions planb4_ab_Bcal_33.
Print Assumptions planb4_ab_Acal_34.
Print Assumptions planb4_ab_Bcal_34.
Print Assumptions planb4_ab_Acal_35.
Print Assumptions planb4_ab_Bcal_35.
Print Assumptions planb4_ab_Acal_36.
Print Assumptions planb4_ab_Bcal_36.
