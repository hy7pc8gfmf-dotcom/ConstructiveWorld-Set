(* ===================================================================== *)
(* Module   : planb4_g1_calibwin_b3                                      *)
(* Mission. Anchors for the A/B assembly on the segment n = 19..24, on   *)
(*            the decidable Set identity carrier zzId.  Group (b): each  *)
(*            assembled channel is integer-valued -- the Qeq_bool round  *)
(*            trip of its own numerator; each proof rewrites the         *)
(*            chain-tail certificate of the small-step calibration chain *)
(*            onto the pinned integer literal, then one vm_compute bite. *)
(*            Group (c): each assembled numerator bites the frozen       *)
(*            planb3_g1_A / planb3_g1_B table entry; each anchor is the  *)
(*            matching Set-carried twin certificate verbatim, except at  *)
(*            n = 21, re-established from the chain-tail certificate.    *)
(* Dependencies. zzm1_gauss (zzId, zzIdR); planb4_g1_ab_def;             *)
(*            planb3_g1_calib; planb4_calib_chain_build_n19..n24 (the    *)
(*            chain-tail certificates, consumed throughout); the         *)
(*            Set-carried twins of planb4_calib_chain_host_n19/n20/n22/  *)
(*            n23/n24; Stdlib QArith/ZArith.                             *)
(* References. ZZ2020 Prop 1 (2^(-floor(5n/2)+2) L_n I_n integer);       *)
(*            planb3_g1_calib frozen A/B tables, n = 1..40;              *)
(*            planb4_g1_calibwin_b1.v (segment 1, continued).            *)
(* Constructivity. Every statement face is Set-carried on zzId with a    *)
(*            decidable boolean comparator (Qeq_bool/Z.eqb -- the QeqT-  *)
(*            family decidable Set form): zero Prop statement atoms,     *)
(*            zero axioms, zero premises; the only Prop equality is the  *)
(*            one-step carrier projection of an imported certificate in  *)
(*            a proof body; every proof closes transparently.            *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""   *)
(*            planb4_g1_calibwin_b3.v (Rocq 9.3.0, single pass).         *)
(* ===================================================================== *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n19.
Require Import planb4_calib_chain_build_n20.
Require Import planb4_calib_chain_build_n21.
Require Import planb4_calib_chain_build_n22.
Require Import planb4_calib_chain_build_n23.
Require Import planb4_calib_chain_build_n24.
Require Import planb4_calib_chain_host_n19.
Require Import planb4_calib_chain_host_n20.
Require Import planb4_calib_chain_host_n22.
Require Import planb4_calib_chain_host_n23.
Require Import planb4_calib_chain_host_n24.

(* ================================================================== *)
(* Group (b): both assembled channels are integer-valued at every n    *)
(* of the segment (Q representation free: Qeq_bool through the         *)
(* Qnum/inject_Z round trip; the ab_def statement shape, per n, on     *)
(* the zzId carrier; each proof rewrites the build file's chain-tail   *)
(* equality certificate to the point's integer literal, then one       *)
(* small bite).                                                        *)
(* ================================================================== *)

Example planb4_abqA_int_19 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 19))) (planb4_abqA 19)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n19 in zzId _ y'
           return planb4_abqA 19 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_19 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 19))) (planb4_abqB 19)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n19 in zzId _ y'
           return planb4_abqB 19 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_20 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 20))) (planb4_abqA 20)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n20 in zzId _ y'
           return planb4_abqA 20 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_20 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 20))) (planb4_abqB 20)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n20 in zzId _ y'
           return planb4_abqB 20 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_21 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 21))) (planb4_abqA 21)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n21 in zzId _ y'
           return planb4_abqA 21 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_21 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 21))) (planb4_abqB 21)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n21 in zzId _ y'
           return planb4_abqB 21 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_22 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 22))) (planb4_abqA 22)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n22 in zzId _ y'
           return planb4_abqA 22 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_22 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 22))) (planb4_abqB 22)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n22 in zzId _ y'
           return planb4_abqB 22 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_23 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 23))) (planb4_abqA 23)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n23 in zzId _ y'
           return planb4_abqA 23 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_23 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 23))) (planb4_abqB 23)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n23 in zzId _ y'
           return planb4_abqB 23 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqA_int_24 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 24))) (planb4_abqA 24)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n24 in zzId _ y'
           return planb4_abqA 24 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_abqB_int_24 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 24))) (planb4_abqB 24)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n24 in zzId _ y'
           return planb4_abqB 24 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

(* ================================================================== *)
(* Group (c): the assembled Qnum values bite the frozen calibration    *)
(* tables (the exact machine verification of the assembly formula on  *)
(* the segment; the ab_def statement shape, per n, on the zzId         *)
(* carrier).  At n = 19, 20, 22, 23, 24 each anchor is the host       *)
(* file's Set-carried twin certificate, taken verbatim, zero          *)
(* computation here; at n = 21 the landed twin sits on a              *)
(* propositional bridge face, so both anchors are re-established      *)
(* here from the build file's chain-tail certificate (one carrier     *)
(* projection, one small bite).                                        *)
(* ================================================================== *)

Example planb4_ab_Acal_19 :
  zzId (Z.eqb (Qnum (planb4_abqA 19)) (planb3_g1_A 19)) true :=
  pb4cwin_ab_Acal_n19.

Example planb4_ab_Bcal_19 :
  zzId (Z.eqb (Qnum (planb4_abqB 19)) (planb3_g1_B 19)) true :=
  pb4cwin_ab_Bcal_n19.

Example planb4_ab_Acal_20 :
  zzId (Z.eqb (Qnum (planb4_abqA 20)) (planb3_g1_A 20)) true :=
  pb4cwin_ab_Acal_n20.

Example planb4_ab_Bcal_20 :
  zzId (Z.eqb (Qnum (planb4_abqB 20)) (planb3_g1_B 20)) true :=
  pb4cwin_ab_Bcal_n20.

Example planb4_ab_Acal_21 :
  zzId (Z.eqb (Qnum (planb4_abqA 21)) (planb3_g1_A 21)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n21 in zzId _ y'
           return planb4_abqA 21 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_ab_Bcal_21 :
  zzId (Z.eqb (Qnum (planb4_abqB 21)) (planb3_g1_B 21)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n21 in zzId _ y'
           return planb4_abqB 21 = y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

Example planb4_ab_Acal_22 :
  zzId (Z.eqb (Qnum (planb4_abqA 22)) (planb3_g1_A 22)) true :=
  pb4cwin_ab_Acal_n22.

Example planb4_ab_Bcal_22 :
  zzId (Z.eqb (Qnum (planb4_abqB 22)) (planb3_g1_B 22)) true :=
  pb4cwin_ab_Bcal_n22.

Example planb4_ab_Acal_23 :
  zzId (Z.eqb (Qnum (planb4_abqA 23)) (planb3_g1_A 23)) true :=
  pb4cwin_ab_Acal_n23.

Example planb4_ab_Bcal_23 :
  zzId (Z.eqb (Qnum (planb4_abqB 23)) (planb3_g1_B 23)) true :=
  pb4cwin_ab_Bcal_n23.

Example planb4_ab_Acal_24 :
  zzId (Z.eqb (Qnum (planb4_abqA 24)) (planb3_g1_A 24)) true :=
  pb4cwin_ab_Acal_n24.

Example planb4_ab_Bcal_24 :
  zzId (Z.eqb (Qnum (planb4_abqB 24)) (planb3_g1_B 24)) true :=
  pb4cwin_ab_Bcal_n24.

(* ================================================================== *)
(* Assumption audit over the segment anchors.                          *)
(* ================================================================== *)

Print Assumptions planb4_abqA_int_19.
Print Assumptions planb4_abqB_int_19.
Print Assumptions planb4_abqA_int_20.
Print Assumptions planb4_abqB_int_20.
Print Assumptions planb4_abqA_int_21.
Print Assumptions planb4_abqB_int_21.
Print Assumptions planb4_abqA_int_22.
Print Assumptions planb4_abqB_int_22.
Print Assumptions planb4_abqA_int_23.
Print Assumptions planb4_abqB_int_23.
Print Assumptions planb4_abqA_int_24.
Print Assumptions planb4_abqB_int_24.
Print Assumptions planb4_ab_Acal_19.
Print Assumptions planb4_ab_Bcal_19.
Print Assumptions planb4_ab_Acal_20.
Print Assumptions planb4_ab_Bcal_20.
Print Assumptions planb4_ab_Acal_21.
Print Assumptions planb4_ab_Bcal_21.
Print Assumptions planb4_ab_Acal_22.
Print Assumptions planb4_ab_Bcal_22.
Print Assumptions planb4_ab_Acal_23.
Print Assumptions planb4_ab_Bcal_23.
Print Assumptions planb4_ab_Acal_24.
Print Assumptions planb4_ab_Bcal_24.
