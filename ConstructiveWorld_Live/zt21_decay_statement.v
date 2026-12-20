(* zt21_decay_statement.v - D-SL4-6 decay-half statement face (ZT21 carry).  *)
(* Mission. Pin the machine face |l2_dv (A n) (B n)| = |A n + B n| on the    *)
(*  SL2 carrier and the exact integer census anchors of the decay survey     *)
(*  (born window n = 1..6; the census envelope n = 1..72 with its tables     *)
(*  lives in the survey receipt _receipt/zt21_decay_survey.md).              *)
(*  Born zero-premise: no global assumption, no proof surrender, no named    *)
(*  premise; every statement closes by vm_compute inside the global          *)
(*  context. The forall-n strict linear-form DECAY HALF with a usable        *)
(*  certificate stays a named breakthrough debt (sl2_w2_rint_decay_chain.v   *)
(*  :31-33: piu_zz_gauss_pair + zzm1b_linform_bridge certified tables, the   *)
(*  ZZ2020 v2 source absent on disk): this face pins neither a decay claim   *)
(*  nor its certificate inputs - registered, not discharged. The machine     *)
(*  census verdict on the pinned face (exponential growth, no sign change    *)
(*  on n = 1..72) is carried by the survey receipt, not asserted here.       *)
(* Source routing. planb4_g1_ab_def (planb4_g1_A/B), planb4_l2_dv_cast       *)
(*  (l2_dv := planb3_dv = Qabs (a + b)), planb3_g1_calib (frozen tables).    *)
(*  Set world ConstructiveWorld_Live .vo closure on the load path.           *)
(* Linked registrations. ZT21 ticket-3 carry of ZT20E D-SL4-6;               *)
(*  planb3_g1_g2_design.v:45 (planb3_dv); planb4_g1_ab_def.v:72-74 (A/B);    *)
(*  zt21_decay_census.py (the machine census this face anchors).             *)
(* Constructivity. All statements Set-carried (Z.eqb / Qeq_bool faces);      *)
(*  zero new Prop statements; transparent Definitions; no solver;            *)
(*  auxiliary anchors are one vm_compute steps (house form of                *)
(*  planb4_g1_ab_def.v Section 2-4).                                         *)
(* Compile. coqc -Q <LiveTree> "" -Q <TierA> ""                              *)
(*  zt21_decay_statement.v (Rocq 9.3.0 facade, single lane).                 *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
Require Import planb4_g1_ab_def.
Require Import planb4_l2_dv_cast.

(* ================================================================== *)
(* Section 1. The pinned face: l2_dv (A n) (B n) on the SL2 carrier.   *)
(* ================================================================== *)

Definition zt21_decay_face (n : nat) : Q :=
  l2_dv (planb4_g1_A n) (planb4_g1_B n).

(* the carrier expansion: |l2_dv (A n) (B n)| = |A n + B n| (the outer  *)
(* absolute value is redundant on the Qabs carrier; instance at n=1).   *)
Example zt21_face_sum_abs_1 :
  Qeq_bool (zt21_decay_face 1)
    (Qabs ((planb4_g1_A 1 + planb4_g1_B 1)%Z # 1)) = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_face_sum_abs_2 :
  Qeq_bool (zt21_decay_face 2)
    (Qabs ((planb4_g1_A 2 + planb4_g1_B 2)%Z # 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 2. Census anchors n = 1..6: the face value equals the       *)
(* exact integer |A+B| of the machine census (zt21_decay_census.json). *)
(* ================================================================== *)

Example zt21_census_AB_1 :
  Z.eqb (planb4_g1_A 1 + planb4_g1_B 1)%Z 15368 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_census_AB_2 :
  Z.eqb (planb4_g1_A 2 + planb4_g1_B 2)%Z 2098273888 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_census_AB_3 :
  Z.eqb (planb4_g1_A 3 + planb4_g1_B 3)%Z 309840333369280 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_census_AB_4 :
  Z.eqb (planb4_g1_A 4 + planb4_g1_B 4)%Z 2726617910445207328 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_census_AB_5 :
  Z.eqb (planb4_g1_A 5 + planb4_g1_B 5)%Z 30151187399759909482989696 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_census_AB_6 :
  Z.eqb (planb4_g1_A 6 + planb4_g1_B 6)%Z 157295528430136854910924612384 = true.
Proof. vm_compute. reflexivity. Qed.

(* the face numerator readout bites the same integers. *)
Example zt21_face_num_1 :
  Z.eqb (Qnum (zt21_decay_face 1)) 15368 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_face_num_6 :
  Z.eqb (Qnum (zt21_decay_face 6)) 157295528430136854910924612384 = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 3. Frozen-table tie: the A/B channels bite the calibration  *)
(* package (the born window of planb4_g1_ab_def.v, kept here so the    *)
(* face carries its supply anchors).                                   *)
(* ================================================================== *)

Example zt21_A_calib_1 : Z.eqb (planb4_g1_A 1) 22544 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_B_calib_1 : Z.eqb (planb4_g1_B 1) (-7176)%Z = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_A_calib_6 : Z.eqb (planb4_g1_A 6) 230743449614622617907786072064 = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_B_calib_6 : Z.eqb (planb4_g1_B 6) (-73447921184485762996861459680)%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 4. Assumption audit.                                        *)
(* ================================================================== *)

Print Assumptions zt21_decay_face.
Print Assumptions zt21_face_sum_abs_1.
Print Assumptions zt21_face_sum_abs_2.
Print Assumptions zt21_census_AB_1.
Print Assumptions zt21_census_AB_2.
Print Assumptions zt21_census_AB_3.
Print Assumptions zt21_census_AB_4.
Print Assumptions zt21_census_AB_5.
Print Assumptions zt21_census_AB_6.
Print Assumptions zt21_face_num_1.
Print Assumptions zt21_face_num_6.
Print Assumptions zt21_A_calib_1.
Print Assumptions zt21_B_calib_1.
Print Assumptions zt21_A_calib_6.
Print Assumptions zt21_B_calib_6.
