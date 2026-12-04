(* ===================================================================== *)
(* Module   : planb4_g1_calibwin_b1                                      *)
(* Mission. Anchors for the A/B assembly on the segment n = 7..12,      *)
(*            carried on the decidable Set carrier QeqT: group (b)      *)
(*            each assembled channel equals a pinned integer (the       *)
(*            inject_Z round trip of its numerator); group (c) each     *)
(*            pinned numerator equals the frozen planb3_g1_A /          *)
(*            planb3_g1_B table entry. One anchor per channel per n;    *)
(*            the int and cal anchors on one pin compose into           *)
(*            assembly numerator = table entry.                         *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA/planb4_abqB),            *)
(*            planb3_g1_calib (planb3_g1_A/planb3_g1_B),                *)
(*            S02_CauchyComplete (QeqT); Stdlib QArith/ZArith.          *)
(* References. ZZ2020 Prop 1 (2^(-floor(5n/2)+2) L_n I_n integer);      *)
(*            planb3_g1_calib frozen A/B tables, n = 1..40.             *)
(* Constructivity. Every statement is a Set-carried leaf (QeqT : Set,   *)
(*            the boolean-comparison identity form); zero Prop          *)
(*            statements, zero axioms, zero premises. Each assembly     *)
(*            value is computed exactly once: the int anchor reduces    *)
(*            planb4_abqA/B n by one vm_compute step against the pinned *)
(*            numerator, and the cal anchor re-checks that pin against  *)
(*            the frozen table entry at literal cost. All proofs close  *)
(*            transparently (Defined); no generic lemma touches a       *)
(*            statement face; no pure-Prop proof bridge occurs, so no   *)
(*            Qed exception is claimed.                                 *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""  *)
(*            planb4_g1_calibwin_b1.v (Rocq 9.3.0, single pass).        *)
(* ===================================================================== *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
Require Import S02_CauchyComplete.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.

(* ================================================================== *)
(* Section P. Pinned numerators of the two assembled channels at      *)
(* n = 7..12. Each pin is machine-checked twice below: against the    *)
(* assembly itself (int anchors) and against the frozen table (cal    *)
(* anchors), so a mistyped pin fails loudly at compile time.          *)
(* ================================================================== *)

Definition planb4_Anum_7 : Z := 1347172462953838057496096076267520%Z.
Definition planb4_Anum_8 : Z := 68100481825849942917038479960850196070400%Z.
Definition planb4_Anum_9 : Z := 268291249986503741300139391472573324642484224%Z.
Definition planb4_Anum_10 : Z := 1354133153103621265219656119343503679599270690816%Z.
Definition planb4_Anum_11 : Z := 1776717192655809973715531712942507171769967540923531264%Z.
Definition planb4_Anum_12 : Z := 1130050022478355843389594407333460371479208703173241822248960%Z.

Definition planb4_Bnum_7 : Z := (-428818313352773146987517929596000)%Z.
Definition planb4_Bnum_8 : Z := (-21677056619047600469847519849617811672000)%Z.
Definition planb4_Bnum_9 : Z := (-85399757247310936434547446993881556250886400)%Z.
Definition planb4_Bnum_10 : Z := (-431033969842111272679713625800004336371600806400)%Z.
Definition planb4_Bnum_11 : Z := (-565546647375054955941962293513669761210560446724169600)%Z.
Definition planb4_Bnum_12 : Z := (-359706094037075538479341958504245342201097233184198048155200)%Z.

(* ================================================================== *)
(* Group (b): each assembled channel is integer-valued: it equals     *)
(* the inject_Z lift of its pinned numerator, stated on the Set       *)
(* carrier QeqT (the machine verification of the assembly formula,    *)
(* one vm_compute reduction per channel value).                       *)
(* ================================================================== *)

Example planb4_abqA_int_7 : QeqT (inject_Z planb4_Anum_7) (planb4_abqA 7).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqA_int_8 : QeqT (inject_Z planb4_Anum_8) (planb4_abqA 8).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqA_int_9 : QeqT (inject_Z planb4_Anum_9) (planb4_abqA 9).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqA_int_10 : QeqT (inject_Z planb4_Anum_10) (planb4_abqA 10).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqA_int_11 : QeqT (inject_Z planb4_Anum_11) (planb4_abqA 11).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqA_int_12 : QeqT (inject_Z planb4_Anum_12) (planb4_abqA 12).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqB_int_7 : QeqT (inject_Z planb4_Bnum_7) (planb4_abqB 7).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqB_int_8 : QeqT (inject_Z planb4_Bnum_8) (planb4_abqB 8).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqB_int_9 : QeqT (inject_Z planb4_Bnum_9) (planb4_abqB 9).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqB_int_10 : QeqT (inject_Z planb4_Bnum_10) (planb4_abqB 10).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqB_int_11 : QeqT (inject_Z planb4_Bnum_11) (planb4_abqB 11).
Proof. vm_compute. reflexivity. Defined.

Example planb4_abqB_int_12 : QeqT (inject_Z planb4_Bnum_12) (planb4_abqB 12).
Proof. vm_compute. reflexivity. Defined.

(* ================================================================== *)
(* Group (c): the pinned numerators bite the frozen calibration       *)
(* tables (literal-cost checks composing with group (b) into          *)
(* assembly numerator = table entry).                                 *)
(* ================================================================== *)

Example planb4_ab_Acal_7 :
  QeqT (inject_Z planb4_Anum_7) (inject_Z (planb3_g1_A 7)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Acal_8 :
  QeqT (inject_Z planb4_Anum_8) (inject_Z (planb3_g1_A 8)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Acal_9 :
  QeqT (inject_Z planb4_Anum_9) (inject_Z (planb3_g1_A 9)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Acal_10 :
  QeqT (inject_Z planb4_Anum_10) (inject_Z (planb3_g1_A 10)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Acal_11 :
  QeqT (inject_Z planb4_Anum_11) (inject_Z (planb3_g1_A 11)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Acal_12 :
  QeqT (inject_Z planb4_Anum_12) (inject_Z (planb3_g1_A 12)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Bcal_7 :
  QeqT (inject_Z planb4_Bnum_7) (inject_Z (planb3_g1_B 7)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Bcal_8 :
  QeqT (inject_Z planb4_Bnum_8) (inject_Z (planb3_g1_B 8)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Bcal_9 :
  QeqT (inject_Z planb4_Bnum_9) (inject_Z (planb3_g1_B 9)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Bcal_10 :
  QeqT (inject_Z planb4_Bnum_10) (inject_Z (planb3_g1_B 10)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Bcal_11 :
  QeqT (inject_Z planb4_Bnum_11) (inject_Z (planb3_g1_B 11)).
Proof. vm_compute. reflexivity. Defined.

Example planb4_ab_Bcal_12 :
  QeqT (inject_Z planb4_Bnum_12) (inject_Z (planb3_g1_B 12)).
Proof. vm_compute. reflexivity. Defined.

(* ================================================================== *)
(* Assumption audit over the segment anchors.                         *)
(* ================================================================== *)

Print Assumptions planb4_abqA_int_7.
Print Assumptions planb4_abqB_int_7.
Print Assumptions planb4_ab_Acal_7.
Print Assumptions planb4_ab_Bcal_7.
Print Assumptions planb4_abqA_int_8.
Print Assumptions planb4_abqB_int_8.
Print Assumptions planb4_ab_Acal_8.
Print Assumptions planb4_ab_Bcal_8.
Print Assumptions planb4_abqA_int_9.
Print Assumptions planb4_abqB_int_9.
Print Assumptions planb4_ab_Acal_9.
Print Assumptions planb4_ab_Bcal_9.
Print Assumptions planb4_abqA_int_10.
Print Assumptions planb4_abqB_int_10.
Print Assumptions planb4_ab_Acal_10.
Print Assumptions planb4_ab_Bcal_10.
Print Assumptions planb4_abqA_int_11.
Print Assumptions planb4_abqB_int_11.
Print Assumptions planb4_ab_Acal_11.
Print Assumptions planb4_ab_Bcal_11.
Print Assumptions planb4_abqA_int_12.
Print Assumptions planb4_abqB_int_12.
Print Assumptions planb4_ab_Acal_12.
Print Assumptions planb4_ab_Bcal_12.
