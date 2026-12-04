(* ===================================================================== *)
(* Mission.  The two window-point calibration anchors at n = 23: the      *)
(*   assembled rational channel values planb4_abqA 23 / planb4_abqB 23    *)
(*   are integers that land on the frozen calibration rows planb3_g1_A 23 *)
(*   / planb3_g1_B 23.  Each anchor rides the Set-level zzId identity     *)
(*   carrier as zzId (Z.eqb (Qnum (planb4_abqX 23)) (planb3_g1_X 23))     *)
(*   true, the carrier twin of the landed boolean face Z.eqb ... = true.  *)
(*   Each proof transports along the chain-tail literal certificate       *)
(*   pb4cwin_abqXeq_n23 from planb4_calib_chain_build_n23 and closes      *)
(*   with one small integer comparison, so no anchor re-triggers the      *)
(*   Laurent chain or the fold.                                           *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA, planb4_abqB);             *)
(*   planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B);            *)
(*   planb4_calib_chain_build_n23 (pb4cwin_abqAeq_n23, pb4cwin_abqBeq_n23,*)
(*   pb4cwin_litA_n23, pb4cwin_litB_n23); zzm1_gauss (zzId, zzIdR);       *)
(*   Stdlib QArith.QArith, ZArith.ZArith.                                 *)
(* References. planb4_calib_chain_build_n23.v:62-67,312-345 (the chain-   *)
(*   tail literal certificates); planb4_calib_chain_glue_qred.v (zzId     *)
(*   carrier conventions: the projection face is assembled at use sites). *)
(* Constructivity. Every statement face is Set-carried on zzId with the   *)
(*   decidable Z.eqb at the predicate position: zero Prop statements,     *)
(*   zero axioms, zero premises.  The carrier projection is assembled at  *)
(*   this use site by direct zzIdR matching inside the two concrete       *)
(*   pb4cwin_ab_cal_rwX Definitions, so no polymorphic bridge is consumed *)
(*   at the extraction face.  vm_compute is confined to the two concrete  *)
(*   n = 23 integer pins; every constant is transparent (Defined).        *)
(* Build. coqc -native-compiler no -q -Q <this sandbox> "" -Q <module     *)
(*   tree ConstructiveWorld_Live> "" planb4_calib_chain_host_n23.v        *)
(*   (Rocq 9.3.0).                                                        *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n23.

(* ============================================================ *)
(* Section 1: use-site carrier projection faces.  The zzId       *)
(*   carrier exports no Leibniz projector; per the carrier       *)
(*   conventions it is assembled here, concretely, by matching   *)
(*   the single constructor zzIdR.                               *)
(* ============================================================ *)

Definition pb4cwin_ab_cal_rwA
  (g : zzId (Z.eqb (Qnum (inject_Z pb4cwin_litA_n23)) (planb3_g1_A 23)) true)
  : zzId (Z.eqb (Qnum (planb4_abqA 23)) (planb3_g1_A 23)) true :=
  (match pb4cwin_abqAeq_n23 in zzId _ y
           return zzId (Z.eqb (Qnum y) (planb3_g1_A 23)) true
                  -> zzId (Z.eqb (Qnum (planb4_abqA 23)) (planb3_g1_A 23)) true
   with
   | zzIdR => fun g' => g'
   end) g.

Definition pb4cwin_ab_cal_rwB
  (g : zzId (Z.eqb (Qnum (inject_Z pb4cwin_litB_n23)) (planb3_g1_B 23)) true)
  : zzId (Z.eqb (Qnum (planb4_abqB 23)) (planb3_g1_B 23)) true :=
  (match pb4cwin_abqBeq_n23 in zzId _ y
           return zzId (Z.eqb (Qnum y) (planb3_g1_B 23)) true
                  -> zzId (Z.eqb (Qnum (planb4_abqB 23)) (planb3_g1_B 23)) true
   with
   | zzIdR => fun g' => g'
   end) g.

(* ============================================================ *)
(* Section 2: chain-tail integer pins, one small comparison      *)
(*   each: the injected literal against the frozen table row.    *)
(* ============================================================ *)

Definition pb4cwin_ab_Acal_tail :
  zzId (Z.eqb (Qnum (inject_Z pb4cwin_litA_n23)) (planb3_g1_A 23)) true.
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_ab_Bcal_tail :
  zzId (Z.eqb (Qnum (inject_Z pb4cwin_litB_n23)) (planb3_g1_B 23)) true.
Proof. vm_compute. exact zzIdR. Defined.

(* ============================================================ *)
(* Section 3: the two window-point anchors, Set-carried twin     *)
(*   faces of the landed boolean anchors Z.eqb ... = true.       *)
(* ============================================================ *)

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Definition pb4cwin_ab_Acal_n23 :
  zzId (Z.eqb (Qnum (planb4_abqA 23)) (planb3_g1_A 23)) true :=
  pb4cwin_ab_cal_rwA pb4cwin_ab_Acal_tail.

(* B-channel anchor: the s-channel twin. *)
Definition pb4cwin_ab_Bcal_n23 :
  zzId (Z.eqb (Qnum (planb4_abqB 23)) (planb3_g1_B 23)) true :=
  pb4cwin_ab_cal_rwB pb4cwin_ab_Bcal_tail.

(* ============================================================ *)
(* Section 4: assumption audit (every constant of this piece,    *)
(*   one line each)                                              *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_cal_rwA.
Print Assumptions pb4cwin_ab_cal_rwB.
Print Assumptions pb4cwin_ab_Acal_tail.
Print Assumptions pb4cwin_ab_Bcal_tail.
Print Assumptions pb4cwin_ab_Acal_n23.
Print Assumptions pb4cwin_ab_Bcal_n23.
