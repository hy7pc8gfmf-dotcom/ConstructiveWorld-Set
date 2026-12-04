(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n11                                *)
(* Mission. The group-(c) A/B anchors of the calibwin small-step chain   *)
(*           at n = 11, on the zzId Set-level identity carrier: each     *)
(*           anchor pins the assembled numerator against the frozen      *)
(*           calibration table row in the landed boolean face            *)
(*           Z.eqb (Qnum (planb4_abqX 11)) (planb3_g1_X 11) = true,      *)
(*           transported to the bool-sorted carrier zzId _ true; each    *)
(*           proof rewrites with the chain-tail literal certificate      *)
(*           pb4cwin_abqXeq_n11 from the build file and closes with one  *)
(*           small integer comparison, so no anchor re-triggers the      *)
(*           Laurent chain or the fold.                                  *)
(* Dependencies. zzm1_gauss (zzId, zzIdR, zzId_from_eq);                 *)
(*           planb4_g1_ab_def (planb4_abqA, planb4_abqB);                *)
(*           planb3_g1_calib (frozen tables planb3_g1_A/B);              *)
(*           planb4_calib_chain_glue_qred (pb4cwin_zzId_eq);             *)
(*           planb4_calib_chain_build_n11 (pb4cwin_abqAeq_n11,           *)
(*           pb4cwin_abqBeq_n11); Stdlib QArith.QArith ZArith.ZArith.    *)
(* References. planb4_g1_ab_def.v:60-67 (the group-(c) assembly faces);  *)
(*           planb4_calib_chain_build_n11.v:204-238 (the two chain-tail  *)
(*           certificates); planb3_g1_calib.v:36,83 (the table rows).    *)
(* Constructivity. Both statement faces are Set-borne on the zzId        *)
(*           carrier over bool: the landed propositional = true face     *)
(*           moved to the carrier, no predicate or Qlt/sigT face occurs, *)
(*           propositional equalities survive only inside proof bodies;  *)
(*           every closer is transparent, nothing to declare; vm_compute *)
(*           stays on closed numeric pins; axiom-free.                   *)
(* Build. rocq c -native-compiler no -q -Q <this directory> "" -Q <tree>  *)
(*           "" <this stem>.v (Rocq 9.3.0; compile-driver verdict).       *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n11.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n11 :
  zzId (Z.eqb (Qnum (planb4_abqA 11)) (planb3_g1_A 11)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n11).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n11.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n11 :
  zzId (Z.eqb (Qnum (planb4_abqB 11)) (planb3_g1_B 11)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n11).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n11.
