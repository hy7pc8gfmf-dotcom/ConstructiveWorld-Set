(* ===================================================================== *)
(* Module   : sl4_d3_growth_anchor                                       *)
(* Mission. Machine bit-growth anchors on the B channel of the planB G1  *)
(*            A/B assembly: for every anchored level n = 1..12,          *)
(*            Z.abs (planb4_g1_B n) dominates the pin-6 scale            *)
(*            2 ^ Z.of_nat (6 * (n - 1)): twelve per-level anchors plus  *)
(*            the window face over 1 <= n <= 12; every statement sits on *)
(*            the decidable Set carrier Id (Z.leb ..) true, the          *)
(*            window bounds on the Set carrier NatLe.  Levels 13..40     *)
(*            and the forall-n face stay unclaimed here.                 *)
(* Dependencies. planb4_g1_ab_def (planb4_g1_B); S01_BaseRing (Id,       *)
(*            NatLe, NatLe_drop_le); Stdlib ZArith/Arith/Lia.            *)
(* References. ZZ2020 Prop 1 (the integer assembly 2^(-floor(5n/2)+2)    *)
(*            L_n I_n); the frozen B table of planb3_g1_calib n = 1..40, *)
(*            machine cross-checked against the same assembly values in  *)
(*            planb4_g1_ab_def and planb4_g1_calibwin_b1.                *)
(* Constructivity. Every statement is a Set-carried leaf: Id over the    *)
(*            decidable Z.leb face, NatLe over Nat.leb; zero Prop        *)
(*            statements, zero axioms, zero premises.  Each anchor is    *)
(*            one vm_compute reduction of the assembly chain at a        *)
(*            concrete level (the same reduction the int anchors of      *)
(*            planb4_g1_calibwin_b1 perform); the window face is a       *)
(*            14-case dispatch onto the twelve anchors, Lia only for the *)
(*            out-of-window cases (n = 0, n >= 13) via NatLe_drop_le.    *)
(*            All proofs close transparently (Defined); vm_compute       *)
(*            confined to concrete per-level pins, so no exception.      *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""   *)
(*            sl4_d3_growth_anchor.v (Rocq 9.3.0).                       *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.ZArith Arith.Arith Lia.
Require Import S01_BaseRing.
Require Import planb4_g1_ab_def.

(* ================================================================== *)
(* Section 1. Per-level anchors: the pin-6 lower bound on the B        *)
(*            channel numerator, n = 1..12, each one machine reduction *)
(*            of the assembly chain at a concrete level.               *)
(* ================================================================== *)

(* n = 1: |B 1| >= 2^(6(1-1)). *)
Example planb4_sl4_bgrow_1 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (1 - 1))%nat))
                 (Z.abs (planb4_g1_B 1))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 2: |B 2| >= 2^(6(2-1)). *)
Example planb4_sl4_bgrow_2 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (2 - 1))%nat))
                 (Z.abs (planb4_g1_B 2))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 3: |B 3| >= 2^(6(3-1)). *)
Example planb4_sl4_bgrow_3 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (3 - 1))%nat))
                 (Z.abs (planb4_g1_B 3))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 4: |B 4| >= 2^(6(4-1)). *)
Example planb4_sl4_bgrow_4 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (4 - 1))%nat))
                 (Z.abs (planb4_g1_B 4))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 5: |B 5| >= 2^(6(5-1)). *)
Example planb4_sl4_bgrow_5 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (5 - 1))%nat))
                 (Z.abs (planb4_g1_B 5))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 6: |B 6| >= 2^(6(6-1)). *)
Example planb4_sl4_bgrow_6 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (6 - 1))%nat))
                 (Z.abs (planb4_g1_B 6))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 7: |B 7| >= 2^(6(7-1)). *)
Example planb4_sl4_bgrow_7 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (7 - 1))%nat))
                 (Z.abs (planb4_g1_B 7))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 8: |B 8| >= 2^(6(8-1)). *)
Example planb4_sl4_bgrow_8 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (8 - 1))%nat))
                 (Z.abs (planb4_g1_B 8))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 9: |B 9| >= 2^(6(9-1)). *)
Example planb4_sl4_bgrow_9 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (9 - 1))%nat))
                 (Z.abs (planb4_g1_B 9))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 10: |B 10| >= 2^(6(10-1)). *)
Example planb4_sl4_bgrow_10 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (10 - 1))%nat))
                 (Z.abs (planb4_g1_B 10))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 11: |B 11| >= 2^(6(11-1)). *)
Example planb4_sl4_bgrow_11 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (11 - 1))%nat))
                 (Z.abs (planb4_g1_B 11))) true.
Proof. vm_compute. exact id_refl. Defined.

(* n = 12: |B 12| >= 2^(6(12-1)). *)
Example planb4_sl4_bgrow_12 :
  Id (Z.leb (2 ^ Z.of_nat ((6 * (12 - 1))%nat))
                 (Z.abs (planb4_g1_B 12))) true.
Proof. vm_compute. exact id_refl. Defined.

(* ================================================================== *)
(* Section 2. The window face over the anchored window: the pin-6     *)
(*            bound holds for every 1 <= n <= 12, with the window     *)
(*            bounds themselves carried on the Set carrier NatLe.     *)
(*            This is the proven fragment over 1..12; the levels      *)
(*            13..40 and the forall-n face stay unclaimed here.       *)
(* ================================================================== *)

Example planb4_sl4_bgrowth_table :
  forall n : nat, NatLe 1 n -> NatLe n 12 ->
    Id (Z.leb (2 ^ Z.of_nat ((6 * (n - 1))%nat))
                   (Z.abs (planb4_g1_B n))) true.
Proof.
  intros n H1 H2.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]].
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
  - (* n >= 13 contradicts NatLe n 12 *)
    exfalso. pose proof (NatLe_drop_le _ _ H2). lia.
Defined.

(* ================================================================== *)
(* Section 3. Assumption audit over all thirteen statements.           *)
(* ================================================================== *)

Print Assumptions planb4_sl4_bgrow_1.
Print Assumptions planb4_sl4_bgrow_2.
Print Assumptions planb4_sl4_bgrow_3.
Print Assumptions planb4_sl4_bgrow_4.
Print Assumptions planb4_sl4_bgrow_5.
Print Assumptions planb4_sl4_bgrow_6.
Print Assumptions planb4_sl4_bgrow_7.
Print Assumptions planb4_sl4_bgrow_8.
Print Assumptions planb4_sl4_bgrow_9.
Print Assumptions planb4_sl4_bgrow_10.
Print Assumptions planb4_sl4_bgrow_11.
Print Assumptions planb4_sl4_bgrow_12.
Print Assumptions planb4_sl4_bgrowth_table.

(* = end of the pin-6 growth anchors (window 1..12) = *)
