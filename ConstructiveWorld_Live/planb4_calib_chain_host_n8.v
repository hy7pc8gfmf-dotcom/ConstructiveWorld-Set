(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n8                                     *)
(* Mission. Statement twins of the landed calibwin group-(c) anchors at      *)
(*   n = 8: each anchor asserts that the numerator of the assembled A- or    *)
(*   B-channel rational at 8 equals the frozen calibration table row, in    *)
(*   boolean face Z.eqb (Qnum (planb4_abqX 8)) (planb3_g1_X 8) recast as    *)
(*   zzId on that boolean. Every proof rewrites with the chain-tail literal *)
(*   certificate pb4cwin_abqXeq_n8 and closes with one small integer        *)
(*   comparison, so no anchor re-triggers the Laurent chain or the fold.    *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA, planb4_abqB);                *)
(*   planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B);               *)
(*   planb4_calib_chain_build_n8 (pb4cwin_abqAeq_n8, pb4cwin_abqBeq_n8);     *)
(*   planb4_calib_chain_glue_qred; zzm1_gauss (zzId carrier); Stdlib         *)
(*   QArith, ZArith, List.                                                  *)
(* References. planb4_g1_calibwin_b1.v / planb4_g1_calibwin_b2.v (the        *)
(*   landed anchor face this file twins); planb4_g1_ab_def.v, group-(c)      *)
(*   anchor block.                                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   -Q <vo pool> "" -Q <rolling vo> "" planb4_calib_chain_host_n8.v        *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n8.

(* Section 1 : Set-carried equality plumbing for the anchor faces. *)

(* Congruence of zzId under any function on a Set carrier, by dependent
   elimination on the certificate. *)
Definition pb4cwin_zzId_map {A B : Set} (f : A -> B) {x y : A}
  (h : zzId x y) : zzId (f x) (f y) :=
  match h as h0 in zzId _ a return zzId (f x) (f a) with
  | zzIdR => zzIdR
  end.

(* Transitivity of zzId, by dependent elimination on the second link. *)
Definition pb4cwin_zzId_trans {A : Set} {x y z : A}
  (h1 : zzId x y) (h2 : zzId y z) : zzId x z :=
  match h2 as h2' in zzId _ a return zzId x a with
  | zzIdR => h1
  end.

(* The numerator of an injected integer is that integer, at zzId face. *)
Definition pb4cwin_zzId_Qnum_lit {z : Z} : zzId (Qnum (inject_Z z)) z :=
  zzIdR.

(* A Q-level certificate against an injected integer lifts to the numerators. *)
Definition pb4cwin_zzId_Qnum_inj {q : Q} {z : Z}
  (h : zzId q (inject_Z z)) : zzId (Qnum q) z :=
  pb4cwin_zzId_trans (pb4cwin_zzId_map Qnum h) pb4cwin_zzId_Qnum_lit.

(* Section 2 : A-channel anchor; the assembled value lands on the frozen table row. *)

Example pb4cwin_ab_Acal_n8 :
  zzId (Z.eqb (Qnum (planb4_abqA 8)) (planb3_g1_A 8)) true.
Proof.
  apply (pb4cwin_zzId_trans
           (pb4cwin_zzId_map (fun w => Z.eqb w (planb3_g1_A 8))
              (pb4cwin_zzId_Qnum_inj pb4cwin_abqAeq_n8))).
  vm_compute. exact zzIdR.
Defined.
Print Assumptions pb4cwin_ab_Acal_n8.

(* Section 3 : B-channel anchor; the s-channel twin. *)

Example pb4cwin_ab_Bcal_n8 :
  zzId (Z.eqb (Qnum (planb4_abqB 8)) (planb3_g1_B 8)) true.
Proof.
  apply (pb4cwin_zzId_trans
           (pb4cwin_zzId_map (fun w => Z.eqb w (planb3_g1_B 8))
              (pb4cwin_zzId_Qnum_inj pb4cwin_abqBeq_n8))).
  vm_compute. exact zzIdR.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n8.
