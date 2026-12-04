(* ===================================================================== *)
(*  planb4_calib_chain_host_n36.v - A/B calibration anchors at n = 36,   *)
(*  carried on the zzId Set-level identity carrier.                      *)
(* ===================================================================== *)
(** * planb4_calib_chain_host_n36: the A/B integer-assembly anchors at the sample point n = 36, on the Set-level identity carrier.

    Mission.  the A/B rational assemblies planb4_abqA, planb4_abqB (nat -> Q, Qred-canonicalized,
      Qnum-projected) land on the frozen calibration table rows planb3_g1_A, planb3_g1_B at
      n = 36; each anchor states Z.eqb (Qnum (assembly 36)) (table row 36) = true on the zzId
      carrier, proved by substituting a literal certificate of planb4_calib_chain_build_n36
      through the carrier (single-constructor projection at the use site) plus one small
      integer comparison; no proof re-runs the assembly fold.

    Dependencies.  zzm1_gauss (zzId carrier, zzIdR, zzId_from_eq); planb4_g1_ab_def (planb4_abqA,
      planb4_abqB); planb3_g1_calib (frozen match tables); planb4_calib_chain_glue_qred (carrier
      bridge family); planb4_calib_chain_build_n36 (pb4cwin_abqAeq_n36, pb4cwin_abqBeq_n36,
      pb4cwin_litA_n36/pb4cwin_litB_n36); Stdlib QArith.QArith, ZArith.ZArith.

    References.  planb4_g1_ab_def.v:60-74 (assembly definitions);
      planb4_calib_chain_build_n36.v:482-517 (certificates consumed);
      planb4_calib_chain_glue_qred.v:26-46 (use-site projection idiom).

    Constructivity.  both statement faces live in Set on the zzId carrier; predicate positions
      are boolean decidable equalities (Z.eqb); propositional equalities occur only inside
      proof bodies (use-site carrier projection), never as exported faces.  Zero axioms, zero
      admits, zero hypotheses; both anchors end Defined (transparent, extractable); vm_compute
      confined to the single table-vs-literal comparison after the substitution.

    Build.  coqc -native-compiler no -q -Q <tree root> "" planb4_calib_chain_host_n36.v (Rocq
      9.3.0, single shot; leaf consumer of planb4_calib_chain_build_n36, nothing modified). *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n36.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Lemma pb4cwin_ab_Acal_n36 :
  zzId (Z.eqb (Qnum (planb4_abqA 36)) (planb3_g1_A 36)) true.
Proof.
  refine (zzId_from_eq _).
  rewrite (match pb4cwin_abqAeq_n36 in zzId _ y'
             return planb4_abqA 36 = y' with
           | zzIdR => eq_refl end).
  vm_compute.
  reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Lemma pb4cwin_ab_Bcal_n36 :
  zzId (Z.eqb (Qnum (planb4_abqB 36)) (planb3_g1_B 36)) true.
Proof.
  refine (zzId_from_eq _).
  rewrite (match pb4cwin_abqBeq_n36 in zzId _ y'
             return planb4_abqB 36 = y' with
           | zzIdR => eq_refl end).
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit. *)
Print Assumptions pb4cwin_ab_Acal_n36.
Print Assumptions pb4cwin_ab_Bcal_n36.
