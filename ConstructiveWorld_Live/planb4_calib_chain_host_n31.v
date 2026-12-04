(* ===================================================================== *)
(** * planb4_calib_chain_host_n31: the two channel anchors at the window
    point n = 31, each stated on the exact landed boolean face
    Z.eqb (Qnum (planb4_abqX 31)) (planb3_g1_X 31) = true (X = A, B).
    Every anchor harvests the propositional bite out of the imported
    chain-tail literal certificate pb4cwin_abqXeq_n31 (carried on the
    zzId Set-level equality carrier) and closes with one concrete
    integer comparison, so no anchor re-triggers the Laurent chain or
    the fold.
    Mission.  the two channel anchors at the window point n = 31 on the
    exact landed boolean face above: one carrier-certificate elimination,
    one rewrite, one concrete integer comparison per anchor.
    Dependencies.  zzm1_gauss (zzId, zzIdR); planb4_g1_ab_def (planb4_abqA,
    planb4_abqB); planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B);
    planb4_calib_chain_build_n31 (pb4cwin_abqAeq_n31, pb4cwin_abqBeq_n31);
    stdlib QArith/ZArith.
    References.  planb4_g1_ab_def.v:60-74 (the group-(c) anchor block this
    file pins); planb4_calib_chain_glue_qred.v (the carrier-elimination
    match idiom reused here at both use sites); planb3_g1_calib.v:36,83
    (the frozen table rows the anchors land on).
    Constructivity.  Both faces are boolean-decidable (Z.eqb on concrete
    integers); no Qlt, no sig, no classical logic, no axioms.  The only
    propositional move is the single-constructor carrier elimination
    inside each proof body.  Qed appears on the two anchors alone, each a
    pure Prop bridge over a decidable boolean face; no data-bearing
    Definition is opaque; vm_compute confined to concrete-numeral pins.
    Build.  rocq c -native-compiler no -q -Q <this sandbox> "" -Q
    <module tree ConstructiveWorld_Live> "" planb4_calib_chain_host_n31.v
    (sandbox-only products; the module tree is read-only). *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n31.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n31 :
  Z.eqb (Qnum (planb4_abqA 31)) (planb3_g1_A 31) = true.
Proof.
  assert (Hq : planb4_abqA 31 = inject_Z pb4cwin_litA_n31).
  { exact (match pb4cwin_abqAeq_n31 in zzId _ y'
           return planb4_abqA 31 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. reflexivity.
Qed.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n31 :
  Z.eqb (Qnum (planb4_abqB 31)) (planb3_g1_B 31) = true.
Proof.
  assert (Hq : planb4_abqB 31 = inject_Z pb4cwin_litB_n31).
  { exact (match pb4cwin_abqBeq_n31 in zzId _ y'
           return planb4_abqB 31 = y' with
           | zzIdR => eq_refl end). }
  rewrite Hq.
  vm_compute. reflexivity.
Qed.

(* Assumption audit: one line per theorem of this piece. *)
Print Assumptions pb4cwin_ab_Acal_n31.
Print Assumptions pb4cwin_ab_Bcal_n31.
