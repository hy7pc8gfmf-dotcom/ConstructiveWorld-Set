(* ========================================================================= *)
(* zt21_probe_calibcheck.v - ZT21 transcription verification probe.          *)
(*                                                                           *)
(* Mission. Machine-verify the frozen-window tables of zt21_hesc_narrowed    *)
(*   against the true total carrier planb4_g1_A / planb4_g1_B at the born    *)
(*   window n = 1..6 (receipt face for the calib chain; the dependency       *)
(*   .vo chain is loaded read-only, nothing in that tree is written).        *)
(*                                                                           *)
(* Source routing. zt21_hesc_narrowed (the local tables and the Id           *)
(*   carrier); planb3_g1_calib (the transcription source);                   *)
(*   planb4_g1_ab_def (the total carrier). All resolved via the tree         *)
(*   loadpath.                                                               *)
(*                                                                           *)
(* Compile. coqc -Q <LiveTree> "" -Q <TierA> "" zt21_probe_calibcheck.v      *)
(*                                                                           *)
(* Linked registrations. FUSE-001 verdict volume row 20 (zt21 calib chain    *)
(*   14/14 receipt, chain type CERT); zt21 dual-pin md5 errata carry-over    *)
(*   (FUSE-001 errata item 1: the seat-computed md5 governs at refresh).     *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith.
Require Import zt21_hesc_narrowed.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.

(* the born-window equality: the local frozen tables against the total     *)
(* carrier values (per the ab_def bites :157-168, re-run here first-hand). *)
Example zt21_probe_A1 :
  zt21_Id bool (Z.eqb (planb4_g1_A 1%nat) (zt21_g1_A 1%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_A2 :
  zt21_Id bool (Z.eqb (planb4_g1_A 2%nat) (zt21_g1_A 2%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_A3 :
  zt21_Id bool (Z.eqb (planb4_g1_A 3%nat) (zt21_g1_A 3%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_A4 :
  zt21_Id bool (Z.eqb (planb4_g1_A 4%nat) (zt21_g1_A 4%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_A5 :
  zt21_Id bool (Z.eqb (planb4_g1_A 5%nat) (zt21_g1_A 5%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_A6 :
  zt21_Id bool (Z.eqb (planb4_g1_A 6%nat) (zt21_g1_A 6%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_B1 :
  zt21_Id bool (Z.eqb (planb4_g1_B 1%nat) (zt21_g1_B 1%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_B2 :
  zt21_Id bool (Z.eqb (planb4_g1_B 2%nat) (zt21_g1_B 2%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_B3 :
  zt21_Id bool (Z.eqb (planb4_g1_B 3%nat) (zt21_g1_B 3%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_B4 :
  zt21_Id bool (Z.eqb (planb4_g1_B 4%nat) (zt21_g1_B 4%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_B5 :
  zt21_Id bool (Z.eqb (planb4_g1_B 5%nat) (zt21_g1_B 5%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_B6 :
  zt21_Id bool (Z.eqb (planb4_g1_B 6%nat) (zt21_g1_B 6%nat)) true.
Proof. vm_compute. constructor. Defined.

(* the transcription source spot check: the calib table itself against the *)
(* local table (the rows were spliced from planb3_g1_calib.v by the        *)
(* casting script).                                                        *)
Example zt21_probe_src_A40 :
  zt21_Id bool (Z.eqb (planb3_g1_A 40%nat) (zt21_g1_A 40%nat)) true.
Proof. vm_compute. constructor. Defined.
Example zt21_probe_src_B40 :
  zt21_Id bool (Z.eqb (planb3_g1_B 40%nat) (zt21_g1_B 40%nat)) true.
Proof. vm_compute. constructor. Defined.

Print Assumptions zt21_probe_A1.
Print Assumptions zt21_probe_src_A40.
