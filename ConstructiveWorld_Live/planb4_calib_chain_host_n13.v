(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n13                                    *)
(* Mission. Set-carried statement twins of the landed calibwin group-(c)     *)
(*    anchors at n = 13: each anchor is zzId (Z.eqb (Qnum (planb4_abqX 13))  *)
(*    (planb3_g1_X 13)) true on the zzId Set-level equality carrier; the     *)
(*    proof rewrites with the chain-tail literal certificate                 *)
(*    pb4cwin_abqXeq_n13 imported from the build file and closes with one    *)
(*    small integer comparison, so no anchor re-triggers the Laurent chain   *)
(*    or the fold.                                                           *)
(* Dependencies. zzm1_gauss (zzId carrier, zzId_from_eq); planb4_g1_ab_def   *)
(*    (planb4_abqA, planb4_abqB); planb3_g1_calib (frozen tables             *)
(*    planb3_g1_A, planb3_g1_B); planb4_calib_chain_glue_qred                *)
(*    (pb4cwin_zzId_eq); planb4_calib_chain_build_n13 (pb4cwin_abqAeq_n13,   *)
(*    pb4cwin_abqBeq_n13); Stdlib QArith.QArith, QArith.Qcanon,              *)
(*    ZArith.ZArith, List.                                                   *)
(* References. planb4_g1_calibwin_b1.v / planb4_g1_calibwin_b2.v (the landed *)
(*    anchor faces this file twins); planb4_g1_ab_def.v (the group-(c)       *)
(*    anchor block); planb4_calib_chain_glue_qred.v (the zzId carrier and    *)
(*    rewrite conventions).                                                  *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*    ending Defined; zero premises, zero admits, no classical extensions.   *)
(*    Both statement faces are Set-borne on the zzId carrier; propositional  *)
(*    equalities occur only inside proof bodies; Print Assumptions reports   *)
(*    Closed under the global context at both anchors.                       *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*    planb4_calib_chain_host_n13.v (Rocq 9.3.0).                            *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n13.

(* A-channel anchor: the assembled value lands on the frozen table row,
   carried on the zzId Set-level equality carrier. *)
Example pb4cwin_ab_Acal_n13 :
  zzId (Z.eqb (Qnum (planb4_abqA 13)) (planb3_g1_A 13)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n13).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n13.

(* B-channel anchor: the s-channel twin, same carrier face. *)
Example pb4cwin_ab_Bcal_n13 :
  zzId (Z.eqb (Qnum (planb4_abqB 13)) (planb3_g1_B 13)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n13).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n13.
