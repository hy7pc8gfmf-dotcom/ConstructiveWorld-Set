(* ===================================================================== *)
(*  planb4_calib_chain_host_n17.v - the calibwin group-(c) anchor pair    *)
(*  at the window point n = 17, carried on the zzId Set-level equality    *)
(*  carrier.                                                              *)
(** * planb4_calib_chain_host_n17: statement twins of the calibwin group-(c) anchors at 17, closed from the chain tail instead of a full-chain bite: each anchor carries the boolean face Z.eqb (Qnum (planb4_abqX 17)) (planb3_g1_X 17) one-to-one onto the zzId carrier as zzId (Z.eqb (Qnum (planb4_abqX 17)) (planb3_g1_X 17)) true, and the proof rewrites with the chain-tail literal certificate pb4cwin_abqXeq_n17 imported from the build file (its Leibniz projection assembled at the use site by matching the carrier) and closes with one small integer comparison against the frozen table row, so no anchor re-triggers the Laurent chain or the fold.

    Mission.  the two point-17 anchor faces above, one per channel: the A-channel assembly planb4_abqA 17 and the s-channel twin planb4_abqB 17 land on the frozen calibration rows planb3_g1_A 17 / planb3_g1_B 17, certified at the decidable Z.eqb boolean face on the Set carrier.

    Dependencies.  zzm1_gauss (zzId carrier, zzIdR); planb4_g1_ab_def (planb4_abqA, planb4_abqB); planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B); planb4_calib_chain_glue_qred (pb4cwin_zzId_eq); planb4_calib_chain_build_n17 (pb4cwin_abqAeq_n17, pb4cwin_abqBeq_n17); stdlib QArith.QArith, ZArith.ZArith.

    References.  planb4_g1_ab_def.v:59-74 (the assembled channels and the anchor block this file twins); planb3_g1_calib.v:36-104 (the frozen table rows hit at 17); planb4_calib_chain_build_n17.v:333-379 (the chain-tail literal certificates consumed here); planb4_calib_chain_glue_qred.v:23-29 (the carrier projector and the use-site matching idiom).

    Constructivity.  both statement faces are Set-borne on the zzId carrier over the decidable boolean Z.eqb; zero Prop components on any statement face, zero axioms, zero hypotheses.  The Leibniz projection of each imported carrier certificate is assembled inside the proof bodies only (match on zzIdR, the glue/build consumption idiom); the closing bite is one vm_compute confined to the point-17 literals and frozen table rows.  All definitions transparent (Defined); no purely propositional bridge lemma occurs, so no Qed is used.

    Build.  rocq c -native-compiler no -q -Q <this sandbox> "" -Q <module tree ConstructiveWorld_Live> "" planb4_calib_chain_host_n17.v (Rocq 9.3.0); products stay in the sandbox, the module tree is read-only. *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n17.

(* A-channel anchor: the assembled value lands on the frozen table row,
   carried on the zzId Set-level equality carrier. *)
Example pb4cwin_ab_Acal_n17 :
  zzId (Z.eqb (Qnum (planb4_abqA 17)) (planb3_g1_A 17)) true.
Proof.
  rewrite (match pb4cwin_zzId_eq pb4cwin_abqAeq_n17 in zzId _ y' return
             planb4_abqA 17 = y' with
           zzIdR => eq_refl end).
  vm_compute. apply zzIdR.
Defined.
Print Assumptions pb4cwin_ab_Acal_n17.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n17 :
  zzId (Z.eqb (Qnum (planb4_abqB 17)) (planb3_g1_B 17)) true.
Proof.
  rewrite (match pb4cwin_zzId_eq pb4cwin_abqBeq_n17 in zzId _ y' return
             planb4_abqB 17 = y' with
           zzIdR => eq_refl end).
  vm_compute. apply zzIdR.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n17.
