(* ========================================================================= *)
(* Module   : sl4_w2_growth_anchor                                         *)
(* Mission. Pin-6 bit-growth anchors on the B channel of the integer A/B   *)
(*            assembly: for n = 13..18, Z.abs (planb4_g1_B n) dominates the *)
(*            scale 2 ^ Z.of_nat (6 * (n - 1)); plus the certified window   *)
(*            face over 1 <= n <= 18, extending the twelve-level window of  *)
(*            sl4_d3_growth_anchor.  Every statement sits on the decidable  *)
(*            Set carrier Id (Z.leb ..) true, window bounds on NatLe; the   *)
(*            born forall-n face is consumed by name only, unclaimed here.  *)
(* Dependencies. S01_BaseRing (Id/NatLe/NatLe_drop_le); planb3_g1_calib     *)
(*            (frozen table); planb4_g1_ab_def (planb4_g1_B);               *)
(*            planb4_g1_calibwin_b2 (frozen certificates planb4_ab_Bcal_13  *)
(*            .._18, use-site projection pb4win_leib); planb4_sl4_skeleton  *)
(*            (born face); sl4_d3_growth_anchor (anchors over 1..12);       *)
(*            Stdlib QArith/ZArith/Arith/Lia.                               *)
(* References. ZZ2020 Prop 1, integer assembly 2^(-floor(5n/2)+2) L_n I_n;  *)
(*            frozen machine table of planb3_g1_calib, n = 1..40.           *)
(* Constructivity. Every named statement is a Set-carried leaf: Id over the *)
(*            decidable Z.leb face, NatLe over Nat.leb; zero Prop           *)
(*            statements, zero axioms, zero premises.  Each level 13..18    *)
(*            anchor goes through a per-level value specialization          *)
(*            Definition (the stdlib Z.eqb_eq read-out applied only inside  *)
(*            those six bridge Definitions, never on a statement face) and  *)
(*            one vm_compute on plain Z, so the Q assembly chains are never *)
(*            evaluated; the window face is a 20-case dispatch onto the     *)
(*            eighteen anchors, Lia only for the two out-of-window cases    *)
(*            via NatLe_drop_le.  All proof bodies close transparently.     *)
(* Build. rocq c -native-compiler no -q -Q <this directory> ""              *)
(*            sl4_w2_growth_anchor.v (Rocq 9.3.0).                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import S01_BaseRing.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.
Require Import planb4_g1_calibwin_b2.
Require Import planb4_sl4_skeleton.
Require Import sl4_d3_growth_anchor.

(* ================================================================== *)
(* Section 1. Per-level value specializations: each frozen table      *)
(*            certificate is read out once, at its concrete level,    *)
(*            into a transparent Leibniz equation over the carrier    *)
(*            values.  The stdlib Z.eqb_eq read-out touches only      *)
(*            these six bridge Definitions, never a statement face.   *)
(* ================================================================== *)

Definition planb4_sl4_bgrow_val_13 : planb4_g1_B 13 = planb3_g1_B 13 :=
  proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_13).

Definition planb4_sl4_bgrow_val_14 : planb4_g1_B 14 = planb3_g1_B 14 :=
  proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_14).

Definition planb4_sl4_bgrow_val_15 : planb4_g1_B 15 = planb3_g1_B 15 :=
  proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_15).

Definition planb4_sl4_bgrow_val_16 : planb4_g1_B 16 = planb3_g1_B 16 :=
  proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_16).

Definition planb4_sl4_bgrow_val_17 : planb4_g1_B 17 = planb3_g1_B 17 :=
  proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_17).

Definition planb4_sl4_bgrow_val_18 : planb4_g1_B 18 = planb3_g1_B 18 :=
  proj1 (Z.eqb_eq _ _) (pb4win_leib planb4_ab_Bcal_18).

(* ================================================================== *)
(* Section 2. Point anchors n = 13..18: the pin-6 lower bound on the  *)
(*            B channel, each one rewrite with the specialized value  *)
(*            equation followed by one machine reduction of plain Z   *)
(*            (the Q assembly chains are never evaluated here).       *)
(* ================================================================== *)

(* n = 13: |B 13| >= 2^(6(13-1)). *)
Example planb4_sl4_bgrow_13 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (13 - 1))%nat))
            (Z.abs (planb4_g1_B 13))) true.
Proof.
  rewrite planb4_sl4_bgrow_val_13.
  vm_compute.
  exact id_refl.
Defined.

(* n = 14: |B 14| >= 2^(6(14-1)). *)
Example planb4_sl4_bgrow_14 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (14 - 1))%nat))
            (Z.abs (planb4_g1_B 14))) true.
Proof.
  rewrite planb4_sl4_bgrow_val_14.
  vm_compute.
  exact id_refl.
Defined.

(* n = 15: |B 15| >= 2^(6(15-1)). *)
Example planb4_sl4_bgrow_15 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (15 - 1))%nat))
            (Z.abs (planb4_g1_B 15))) true.
Proof.
  rewrite planb4_sl4_bgrow_val_15.
  vm_compute.
  exact id_refl.
Defined.

(* n = 16: |B 16| >= 2^(6(16-1)). *)
Example planb4_sl4_bgrow_16 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (16 - 1))%nat))
            (Z.abs (planb4_g1_B 16))) true.
Proof.
  rewrite planb4_sl4_bgrow_val_16.
  vm_compute.
  exact id_refl.
Defined.

(* n = 17: |B 17| >= 2^(6(17-1)). *)
Example planb4_sl4_bgrow_17 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (17 - 1))%nat))
            (Z.abs (planb4_g1_B 17))) true.
Proof.
  rewrite planb4_sl4_bgrow_val_17.
  vm_compute.
  exact id_refl.
Defined.

(* n = 18: |B 18| >= 2^(6(18-1)). *)
Example planb4_sl4_bgrow_18 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (18 - 1))%nat))
            (Z.abs (planb4_g1_B 18))) true.
Proof.
  rewrite planb4_sl4_bgrow_val_18.
  vm_compute.
  exact id_refl.
Defined.

(* ================================================================== *)
(* Section 3. The certified window face: the pin-6 bound holds for    *)
(*            every 1 <= n <= 18.  Levels 1..12 consume the twelve    *)
(*            anchors of sl4_d3_growth_anchor by name; levels 13..18  *)
(*            consume Section 2; the window bounds themselves sit on  *)
(*            the Set carrier NatLe, and the two out-of-window cases  *)
(*            are discharged as arithmetic contradictions.            *)
(* ================================================================== *)

Example planb4_sl4_bgrowth_table_18 :
  forall n : nat, NatLe 1 n -> NatLe n 18 ->
    Id (Z.leb (2 ^ Z.of_nat ((6 * (n - 1))%nat))
              (Z.abs (planb4_g1_B n))) true.
Proof.
  intros n H1 H2.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]]]]]]]].
  - (* n = 0 contradicts NatLe 1 0 *)
    exfalso. pose proof (NatLe_drop_le _ _ H1). lia.
  - apply planb4_sl4_bgrow_1.
  - apply planb4_sl4_bgrow_2.
  - apply planb4_sl4_bgrow_3.
  - apply planb4_sl4_bgrow_4.
  - apply planb4_sl4_bgrow_5.
  - apply planb4_sl4_bgrow_6.
  - apply planb4_sl4_bgrow_7.
  - apply planb4_sl4_bgrow_8.
  - apply planb4_sl4_bgrow_9.
  - apply planb4_sl4_bgrow_10.
  - apply planb4_sl4_bgrow_11.
  - apply planb4_sl4_bgrow_12.
  - apply planb4_sl4_bgrow_13.
  - apply planb4_sl4_bgrow_14.
  - apply planb4_sl4_bgrow_15.
  - apply planb4_sl4_bgrow_16.
  - apply planb4_sl4_bgrow_17.
  - apply planb4_sl4_bgrow_18.
  - (* n >= 19 contradicts NatLe n 18 *)
    exfalso. pose proof (NatLe_drop_le _ _ H2). lia.
Defined.

(* ================================================================== *)
(* Section 4. Born-face consumption, honest scope.  The forall-n      *)
(*            body is NOT claimed here: the born face below is        *)
(*            re-typechecked by name, and the machine-certified       *)
(*            window after this file is exactly 1..18.  Beyond n = 18 *)
(*            the total carrier still computes, but neither machine   *)
(*            anchors nor certificates exist there; the forall-n body *)
(*            needs the general-n Laurent product structure or a      *)
(*            decay-coupled route.                                    *)
(* ================================================================== *)

Check planb4_sl4_bgrowth.

(* ================================================================== *)
(* Section 5. Assumption audit over the six bridge Definitions and    *)
(*            the seven named statements.                             *)
(* ================================================================== *)

Print Assumptions planb4_sl4_bgrow_val_13.
Print Assumptions planb4_sl4_bgrow_val_14.
Print Assumptions planb4_sl4_bgrow_val_15.
Print Assumptions planb4_sl4_bgrow_val_16.
Print Assumptions planb4_sl4_bgrow_val_17.
Print Assumptions planb4_sl4_bgrow_val_18.
Print Assumptions planb4_sl4_bgrow_13.
Print Assumptions planb4_sl4_bgrow_14.
Print Assumptions planb4_sl4_bgrow_15.
Print Assumptions planb4_sl4_bgrow_16.
Print Assumptions planb4_sl4_bgrow_17.
Print Assumptions planb4_sl4_bgrow_18.
Print Assumptions planb4_sl4_bgrowth_table_18.

(* = end of the pin-6 growth anchors (window extension 13..18 and certified window face 1..18) = *)
