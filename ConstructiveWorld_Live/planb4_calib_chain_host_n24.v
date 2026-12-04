(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n24                                 *)
(* Mission.  The two window-point calibration anchors at n = 24: the      *)
(*   assembled rational channel values planb4_abqA 24 / planb4_abqB 24    *)
(*   are integers landing on the frozen calibration rows planb3_g1_A 24   *)
(*   / planb3_g1_B 24.  Each anchor rides the Set-level zzId identity     *)
(*   carrier as zzId (Z.eqb (Qnum (planb4_abqX 24)) (planb3_g1_X 24))     *)
(*   true, the carrier twin of the boolean face Z.eqb ... = true; the     *)
(*   proof transports along the chain-tail literal certificate            *)
(*   pb4cwin_abqXeq_n24 and closes with one small integer comparison, so  *)
(*   no anchor re-triggers the Laurent chain or the fold.                 *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA, planb4_abqB);             *)
(*   planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B);            *)
(*   planb4_calib_chain_build_n24 (pb4cwin_abqAeq_n24, pb4cwin_abqBeq_n24,*)
(*   pb4cwin_litA_n24, pb4cwin_litB_n24); zzm1_gauss (zzId, zzIdR);       *)
(*   Stdlib QArith.QArith, ZArith.ZArith.                                 *)
(* References. planb4_calib_chain_build_n24.v:67-68,372-401 (the chain-   *)
(*   tail literal certificates); planb4_calib_chain_glue_qred.v (zzId     *)
(*   carrier conventions: the projection face is assembled at use sites). *)
(* Constructivity. Every statement face is Set-carried on zzId with the   *)
(*   decidable Z.eqb at the predicate position: zero Prop statements,     *)
(*   zero axioms, zero premises; zero Qed (every constant is Defined and  *)
(*   extraction-transparent).  The carrier projection is assembled at     *)
(*   this use site by direct zzIdR matching inside the two concrete       *)
(*   pb4cwin_ab_cal_rwX Definitions, so no polymorphic bridge is consumed *)
(*   at the extraction face.  vm_compute is confined to the two concrete  *)
(*   n = 24 integer pins; no Qlt-embedded sigT form occurs.               *)
(* Build. rocq c -native-compiler no -q -Q <tree ConstructiveWorld_Live>  *)
(*   "" planb4_calib_chain_host_n24.v (Rocq 9.3.0).                       *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n24.

(* ============================================================ *)
(* Section 1: use-site carrier projection faces.  The zzId       *)
(*   carrier exports no Leibniz projector; per the carrier       *)
(*   conventions it is assembled here, concretely, by matching   *)
(*   the single constructor zzIdR.                               *)
(* ============================================================ *)

Definition pb4cwin_ab_cal_rwA
  (g : zzId (Z.eqb (Qnum (inject_Z pb4cwin_litA_n24)) (planb3_g1_A 24)) true)
  : zzId (Z.eqb (Qnum (planb4_abqA 24)) (planb3_g1_A 24)) true :=
  (match pb4cwin_abqAeq_n24 in zzId _ y
           return zzId (Z.eqb (Qnum y) (planb3_g1_A 24)) true
                  -> zzId (Z.eqb (Qnum (planb4_abqA 24)) (planb3_g1_A 24)) true
   with
   | zzIdR => fun g' => g'
   end) g.

Definition pb4cwin_ab_cal_rwB
  (g : zzId (Z.eqb (Qnum (inject_Z pb4cwin_litB_n24)) (planb3_g1_B 24)) true)
  : zzId (Z.eqb (Qnum (planb4_abqB 24)) (planb3_g1_B 24)) true :=
  (match pb4cwin_abqBeq_n24 in zzId _ y
           return zzId (Z.eqb (Qnum y) (planb3_g1_B 24)) true
                  -> zzId (Z.eqb (Qnum (planb4_abqB 24)) (planb3_g1_B 24)) true
   with
   | zzIdR => fun g' => g'
   end) g.

(* ============================================================ *)
(* Section 2: chain-tail integer pins, one small comparison      *)
(*   each: the injected literal against the frozen table row.    *)
(* ============================================================ *)

Definition pb4cwin_ab_Acal_tail :
  zzId (Z.eqb (Qnum (inject_Z pb4cwin_litA_n24)) (planb3_g1_A 24)) true.
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_ab_Bcal_tail :
  zzId (Z.eqb (Qnum (inject_Z pb4cwin_litB_n24)) (planb3_g1_B 24)) true.
Proof. vm_compute. exact zzIdR. Defined.

(* ============================================================ *)
(* Section 3: the two window-point anchors, Set-carried twin     *)
(*   faces of the boolean anchors Z.eqb ... = true.              *)
(* ============================================================ *)

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Definition pb4cwin_ab_Acal_n24 :
  zzId (Z.eqb (Qnum (planb4_abqA 24)) (planb3_g1_A 24)) true :=
  pb4cwin_ab_cal_rwA pb4cwin_ab_Acal_tail.

(* B-channel anchor: the s-channel twin. *)
Definition pb4cwin_ab_Bcal_n24 :
  zzId (Z.eqb (Qnum (planb4_abqB 24)) (planb3_g1_B 24)) true :=
  pb4cwin_ab_cal_rwB pb4cwin_ab_Bcal_tail.

(* ============================================================ *)
(* Section 4: assumption audit (every constant of this piece,    *)
(*   one line each)                                              *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_cal_rwA.
Print Assumptions pb4cwin_ab_cal_rwB.
Print Assumptions pb4cwin_ab_Acal_tail.
Print Assumptions pb4cwin_ab_Bcal_tail.
Print Assumptions pb4cwin_ab_Acal_n24.
Print Assumptions pb4cwin_ab_Bcal_n24.
