(* ===================================================================== *)
(** * planb4_g1_calibwin_b6: point-wise calibration anchors, n = 37..40.
    Mission.  Certifies the assembled channels [planb4_abqA] and
      [planb4_abqB] at n = 37..40 on the Set-level carrier [zzId]:
      group (b) the integer round trip [Qeq_bool (inject_Z (Qnum q))
      q = true] for both channels, each proof rewriting the point's
      chain-tail carrier certificate onto its integer literal with one
      small bite; group (c) agreement of [Qnum] with the frozen tables
      [planb3_g1_A]/[planb3_g1_B], each anchor the host twin verbatim.
    Dependencies.  zzm1_gauss (zzId, zzId_from_eq); planb4_g1_ab_def;
      planb3_g1_calib; planb4_calib_chain_glue_qred;
      planb4_calib_chain_build_n37..n40 (pb4cwin_abqAeq/abqBeq_nNN);
      planb4_calib_chain_host_n37..n40 (pb4cwin_ab_Acal/Bcal_nNN); Stdlib QArith/ZArith.
    References.  Zeilberger and Zudilin (2020), Proposition 1;
      planb3_g1_calib A/B channels n = 1..40;
      planb4_g1_calibwin_b5.v (segment n = 31..36, continued).
    Constructivity.  All sixteen statement faces are Set-borne on zzId
      with the decidable Qeq_bool/Z.eqb predicates at the predicate
      position; zero Prop statements, zero Prop components in carried
      terms; the propositional equality each group-(b) rewrite consumes
      is fabricated inside the proof body by matching the single-
      constructor carrier.  Every statement closes Defined (group (c)
      anchors are direct host twin terms); Qed nowhere; zero axioms.
    Build.  coqc -native-compiler no -q -Q . "" planb4_g1_calibwin_b6.v (Rocq 9.3.0). *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n37.
Require Import planb4_calib_chain_build_n38.
Require Import planb4_calib_chain_build_n39.
Require Import planb4_calib_chain_build_n40.
Require Import planb4_calib_chain_host_n37.
Require Import planb4_calib_chain_host_n38.
Require Import planb4_calib_chain_host_n39.
Require Import planb4_calib_chain_host_n40.

(* Group (b): integer-valued rational round trip for both channels,
   n = 37..40 (each proof rewrites the chain-tail carrier certificate
   onto the integer literal, then one concrete bite). *)

Example planb4_abqA_int_37 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 37))) (planb4_abqA 37)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqAeq_n37 in zzId _ y'
           return planb4_abqA 37 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_37 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 37))) (planb4_abqB 37)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqBeq_n37 in zzId _ y'
           return planb4_abqB 37 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_38 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 38))) (planb4_abqA 38)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqAeq_n38 in zzId _ y'
           return planb4_abqA 38 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_38 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 38))) (planb4_abqB 38)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqBeq_n38 in zzId _ y'
           return planb4_abqB 38 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_39 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 39))) (planb4_abqA 39)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqAeq_n39 in zzId _ y'
           return planb4_abqA 39 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_39 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 39))) (planb4_abqB 39)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqBeq_n39 in zzId _ y'
           return planb4_abqB 39 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqA_int_40 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 40))) (planb4_abqA 40)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqAeq_n40 in zzId _ y'
           return planb4_abqA 40 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

Example planb4_abqB_int_40 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 40))) (planb4_abqB 40)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqBeq_n40 in zzId _ y'
           return planb4_abqB 40 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

(* Group (c): the assembled Qnum values agree with the frozen calibration
   tables (each anchor is the matching host twin certificate verbatim;
   zero computation here). *)

Example planb4_ab_Acal_37 :
  zzId (Z.eqb (Qnum (planb4_abqA 37)) (planb3_g1_A 37)) true :=
  pb4cwin_ab_Acal_n37.

Example planb4_ab_Bcal_37 :
  zzId (Z.eqb (Qnum (planb4_abqB 37)) (planb3_g1_B 37)) true :=
  pb4cwin_ab_Bcal_n37.

Example planb4_ab_Acal_38 :
  zzId (Z.eqb (Qnum (planb4_abqA 38)) (planb3_g1_A 38)) true :=
  pb4cwin_ab_Acal_n38.

Example planb4_ab_Bcal_38 :
  zzId (Z.eqb (Qnum (planb4_abqB 38)) (planb3_g1_B 38)) true :=
  pb4cwin_ab_Bcal_n38.

Example planb4_ab_Acal_39 :
  zzId (Z.eqb (Qnum (planb4_abqA 39)) (planb3_g1_A 39)) true :=
  pb4cwin_ab_Acal_n39.

Example planb4_ab_Bcal_39 :
  zzId (Z.eqb (Qnum (planb4_abqB 39)) (planb3_g1_B 39)) true :=
  pb4cwin_ab_Bcal_n39.

Example planb4_ab_Acal_40 :
  zzId (Z.eqb (Qnum (planb4_abqA 40)) (planb3_g1_A 40)) true :=
  pb4cwin_ab_Acal_n40.

Example planb4_ab_Bcal_40 :
  zzId (Z.eqb (Qnum (planb4_abqB 40)) (planb3_g1_B 40)) true :=
  pb4cwin_ab_Bcal_n40.

(* Assumption audit over the segment anchors. *)

Print Assumptions planb4_abqA_int_37.
Print Assumptions planb4_abqB_int_37.
Print Assumptions planb4_abqA_int_38.
Print Assumptions planb4_abqB_int_38.
Print Assumptions planb4_abqA_int_39.
Print Assumptions planb4_abqB_int_39.
Print Assumptions planb4_abqA_int_40.
Print Assumptions planb4_abqB_int_40.
Print Assumptions planb4_ab_Acal_37.
Print Assumptions planb4_ab_Bcal_37.
Print Assumptions planb4_ab_Acal_38.
Print Assumptions planb4_ab_Bcal_38.
Print Assumptions planb4_ab_Acal_39.
Print Assumptions planb4_ab_Bcal_39.
Print Assumptions planb4_ab_Acal_40.
Print Assumptions planb4_ab_Bcal_40.
