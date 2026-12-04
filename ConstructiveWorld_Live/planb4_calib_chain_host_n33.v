(* ===================================================================== *)
(** * planb4_calib_chain_host_n33: the two channel anchors of the
    calibration window at the point n = 33.  Each anchor states, on the
    Set-level identity carrier zzId, that the assembled channel value
    lands on the frozen calibration table row: the boolean readout
    Z.eqb (Qnum (planb4_abqX 33)) (planb3_g1_X 33) (X = A, B) evaluates
    to true.  The proof projects the integer identity out of the imported
    chain-tail literal certificate pb4cwin_abqXeq_n33 (assembled once in
    planb4_calib_chain_build_n33 from the Laurent chain) by the
    single-constructor carrier match, rewrites with it, and closes with
    one concrete integer comparison, so no anchor re-triggers the
    Laurent chain or the fold.
    Mission.  the two channel anchors at n = 33 on the zzId-carried
    boolean face above: one certificate projection, one rewrite, one
    concrete integer comparison per anchor.
    Dependencies.  zzm1_gauss (zzId, zzIdR); planb4_g1_ab_def (planb4_abqA,
    planb4_abqB); planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B);
    planb4_calib_chain_build_n33 (pb4cwin_abqAeq_n33, pb4cwin_abqBeq_n33,
    pb4cwin_litA_n33, pb4cwin_litB_n33); stdlib QArith, ZArith.
    References.  planb4_g1_ab_def.v (the group-(c) anchor block);
    planb3_g1_calib.v (the frozen table rows); zzm1_gauss.v (the zzId
    carrier); planb4_calib_chain_host_n32.v (the same-family host).
    Constructivity.  Both statement faces are Set-borne on the zzId
    carrier around a decidable boolean readout (Z.eqb on concrete
    integers); conclusions close with Defined and stay extractable; the
    only propositional move is the single-constructor carrier projection
    inside each proof body; no axioms, no admits, no Qed (no pure-Prop
    statement face remains); vm_compute confined to the n = 33 pins.
    Build.  rocq c -native-compiler no -q -Q <this directory> "" -Q
    <module tree ConstructiveWorld_Live> "" planb4_calib_chain_host_n33.v. *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n33.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n33 :
  zzId (Z.eqb (Qnum (planb4_abqA 33)) (planb3_g1_A 33)) true.
Proof.
  assert (Hq : planb4_abqA 33 = inject_Z pb4cwin_litA_n33).
  { exact (match pb4cwin_abqAeq_n33 in zzId _ y'
           return planb4_abqA 33 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n33 :
  zzId (Z.eqb (Qnum (planb4_abqB 33)) (planb3_g1_B 33)) true.
Proof.
  assert (Hq : planb4_abqB 33 = inject_Z pb4cwin_litB_n33).
  { exact (match pb4cwin_abqBeq_n33 in zzId _ y'
           return planb4_abqB 33 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. exact zzIdR.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem of this piece.         *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_Acal_n33.
Print Assumptions pb4cwin_ab_Bcal_n33.
