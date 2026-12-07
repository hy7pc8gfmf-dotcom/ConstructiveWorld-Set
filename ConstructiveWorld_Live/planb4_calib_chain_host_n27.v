(* planb4_calib_chain_host_n27 - the two calibration anchors at the window point n = 27, carried on the zzId Set-level equality carrier. *)
(** * planb4_calib_chain_host_n27: the calibration anchors at the window point n = 27, closed from the chain tail instead of a full-chain bite: each anchor carries the boolean equality of the assembled A/B numerator with its frozen calibration table row, restated on the Set-level carrier as zzId (Z.eqb (Qnum (planb4_abqX 27)) (planb3_g1_X 27)) true; each proof rewrites with the chain-tail carrier certificate pb4cwin_abqXeq_n27 imported from the assembly file (matched in-term into a propositional equality that stays inside the proof body) and closes with one small integer bite, so no anchor here re-triggers the Laurent chain or the fold.

    Mission.  the calibration anchors at the window point n = 27 closed from the chain tail: each anchor carries the boolean equality Z.eqb (Qnum (planb4_abqX 27)) (planb3_g1_X 27) = true on the zzId carrier; the proof rewrites with the imported carrier certificate plus one small integer comparison, so no anchor re-triggers the Laurent chain or the fold.

    Dependencies.  zzm1_gauss (zzId, zzId_from_eq); planb4_g1_ab_def (planb4_abqA, planb4_abqB); planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B); planb4_calib_chain_build_n27 (pb4cwin_abqAeq_n27, pb4cwin_abqBeq_n27); Stdlib QArith.QArith, ZArith.ZArith.

    References.  planb4_g1_ab_def.v:60-67 (the A/B assemblies these anchors compare); planb3_g1_calib.v:36-80,83-127 (the frozen A/B table rows the anchors land on); planb4_calib_chain_build_n27.v:367-401 (the chain-tail carrier certificates).

    Constructivity.  both statement faces are Set-borne on the zzId carrier with the decidable Z.eqb predicate at the predicate position; zero Prop statements and zero Prop components inside the carried terms; the propositional equality each rewrite consumes is fabricated inside the proof body by matching the single-constructor carrier (constructive Prop derivation inside proof bodies); both anchors close with the transparent, extractable Defined; no anchor is closed opaquely, hence no pure-Prop proof bridge needing a declared closure reason; axiom-free; the tail audit reports Closed at every anchor.

    Build.  rocq c -native-compiler no -q -Q <tree root ConstructiveWorld_Live> "" planb4_calib_chain_host_n27.v (single shot, this directory as workdir; Rocq 9.3.0; products stay in this directory, the module tree is read-only). *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n27.

(* A-channel anchor: the assembled numerator lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n27 :
  zzId (Z.eqb (Qnum (planb4_abqA 27)) (planb3_g1_A 27)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqAeq_n27 in zzId _ y'
           return planb4_abqA 27 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n27 :
  zzId (Z.eqb (Qnum (planb4_abqB 27)) (planb3_g1_B 27)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqBeq_n27 in zzId _ y'
           return planb4_abqB 27 = y'
           with zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

(* Assumption audit: one line per anchor of this piece. *)
Print Assumptions pb4cwin_ab_Acal_n27.
Print Assumptions pb4cwin_ab_Bcal_n27.
