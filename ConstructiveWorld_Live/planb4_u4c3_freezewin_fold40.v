(* ConstructiveWorld-Main - U4-C3: the mandated k = 40 fold anchors,      *)
(* recast as pointwise bites through the cert intro lemmas: 29 verbatim   *)
(* quotes from the landed belt (s1 = 1..8, s2n9..21 = 9..21, s4 = 25..32; *)
(* the s2n14 zzId_true_inv bridge over the zzId pins) and 11 fz bridges   *)
(* from the frozen faces (s3 = 22..24, s5 = 33..40); per point only the   *)
(* two Laurent pole specs vm_compute once; statements verbatim-unchanged. *)
(* The 11 fz bridges ride the three split leaves a/b/c (Require Imported). *)

(** * planb4_u4c3_freezewin_fold40: the k = 40 fold anchors.
    Mission.  One pointwise bite census assembled through the intro
      Lemmas: [planb4_g1_awin_40], [planb4_g1_bwin_40],
      [planb4_g1_symwin_40] (each [apply intro] plus 40 pointwise
      bites: 29 verbatim quotes from the landed belt, 11 fz-bridge
      casts from the frozen faces) and [planb4_g1_allb_nz_40]
      (transferred from [bwin_40] and the frozen-table nonzero
      census via the mono Lemma; slot verbatim-unchanged).
    Dependencies. planb4_u4c3_freezewin_cert (the census Fixpoints,
      the mono Lemma, the three intro Lemmas, the calib census
      Example); the landed belt s1, s2n9..s2n21, s3, s4, s5 (the 29
      direct bites, the s2n14 zzId_true_inv bridge, the frozen
      fz_* faces); planb3_g1_calib (the frozen comparison arm).
    References. ZZ2020 Prop 1; planb3_g1_calib A/B tables n = 1..40;
      E-CI-VMCOMPUTE-LETSHARE card (single shared-binding law).
    Constructivity.  Pointwise bites and Lemma applications;
      admission-free and postulate-free throughout.
    Build. coqc -native-compiler no -q -Q . "" planb4_u4c3_freezewin_fold40.v
      (Rocq 9.3.0, single lane under cpu_guard_v3). *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
Require Import zzm1_gauss.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import planb4_u4c3_freezewin_cert.
Require Import planb4_u4c3_freezewin_s1.
Require Import planb4_u4c3_freezewin_s2n9.
Require Import planb4_u4c3_freezewin_s2n10.
Require Import planb4_u4c3_freezewin_s2n11.
Require Import planb4_u4c3_freezewin_s2n12.
Require Import planb4_u4c3_freezewin_s2n13.
Require Import planb4_u4c3_freezewin_s2n14.
Require Import planb4_u4c3_freezewin_s2n15.
Require Import planb4_u4c3_freezewin_s2n16.
Require Import planb4_u4c3_freezewin_s2n17.
Require Import planb4_u4c3_freezewin_s2n18.
Require Import planb4_u4c3_freezewin_s2n19.
Require Import planb4_u4c3_freezewin_s2n20.
Require Import planb4_u4c3_freezewin_s2n21.
Require Import planb4_u4c3_freezewin_s3.
Require Import planb4_u4c3_freezewin_s4.
Require Import planb4_u4c3_freezewin_s5.
Require Import planb4_u4c3_freezewin_fold40_aux_a.
Require Import planb4_u4c3_freezewin_fold40_aux_b.
Require Import planb4_u4c3_freezewin_fold40_aux_c1.
Require Import planb4_u4c3_freezewin_fold40_aux_c2.
Require Import planb4_u4c3_freezewin_fold40_aux_c3.

(* ============================================================ *)
(* Section EX. The three census Examples: statement faces verbatim  *)
(* from the vm_compute fold of record; proof faces = apply intro +  *)
(* 40 pointwise bites (29 verbatim quotes + 11 fz bridges from the  *)
(* split leaves).                                                   *)
(* ============================================================ *)

(* heavy fold 1: the full A-channel table bite census, pointwise. *)

Example planb4_g1_awin_40 : planb4_g1_awin 40%nat = true.
Proof. apply planb4_g1_awin_intro.
  intros n H1 H2.
  destruct (Nat.eq_dec n 1%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_1). }
  destruct (Nat.eq_dec n 2%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_2). }
  destruct (Nat.eq_dec n 3%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_3). }
  destruct (Nat.eq_dec n 4%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_4). }
  destruct (Nat.eq_dec n 5%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_5). }
  destruct (Nat.eq_dec n 6%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_6). }
  destruct (Nat.eq_dec n 7%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_7). }
  destruct (Nat.eq_dec n 8%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_A_pt_8). }
  destruct (Nat.eq_dec n 9%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n9.planb4_u4c3_A_pt_9). }
  destruct (Nat.eq_dec n 10%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n10.planb4_u4c3_A_pt_10). }
  destruct (Nat.eq_dec n 11%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n11.planb4_u4c3_A_pt_11). }
  destruct (Nat.eq_dec n 12%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n12.planb4_u4c3_A_pt_12). }
  destruct (Nat.eq_dec n 13%nat). { subst n. exact planb4_u4c3_freezewin_s2n13.planb4_u4c3_A_pt_13. }
  destruct (Nat.eq_dec n 14%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n14.planb4_u4c3_A_pt_14). }
  destruct (Nat.eq_dec n 15%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n15.planb4_u4c3_A_pt_15). }
  destruct (Nat.eq_dec n 16%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n16.planb4_u4c3_A_pt_16). }
  destruct (Nat.eq_dec n 17%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n17.planb4_u4c3_A_pt_17). }
  destruct (Nat.eq_dec n 18%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n18.planb4_u4c3_A_pt_18). }
  destruct (Nat.eq_dec n 19%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n19.planb4_u4c3_A_pt_19). }
  destruct (Nat.eq_dec n 20%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n20.planb4_u4c3_A_pt_20). }
  destruct (Nat.eq_dec n 21%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n21.planb4_u4c3_A_pt_21). }
  destruct (Nat.eq_dec n 22%nat). { subst n. exact fold40_A_pt_22. }
  destruct (Nat.eq_dec n 23%nat). { subst n. exact fold40_A_pt_23. }
  destruct (Nat.eq_dec n 24%nat). { subst n. exact fold40_A_pt_24. }
  destruct (Nat.eq_dec n 25%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_25). }
  destruct (Nat.eq_dec n 26%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_26). }
  destruct (Nat.eq_dec n 27%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_27). }
  destruct (Nat.eq_dec n 28%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_28). }
  destruct (Nat.eq_dec n 29%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_29). }
  destruct (Nat.eq_dec n 30%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_30). }
  destruct (Nat.eq_dec n 31%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_31). }
  destruct (Nat.eq_dec n 32%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_A_pt_32). }
  destruct (Nat.eq_dec n 33%nat). { subst n. exact fold40_A_pt_33. }
  destruct (Nat.eq_dec n 34%nat). { subst n. exact fold40_A_pt_34. }
  destruct (Nat.eq_dec n 35%nat). { subst n. exact fold40_A_pt_35. }
  destruct (Nat.eq_dec n 36%nat). { subst n. exact fold40_A_pt_36. }
  destruct (Nat.eq_dec n 37%nat). { subst n. exact fold40_A_pt_37. }
  destruct (Nat.eq_dec n 38%nat). { subst n. exact fold40_A_pt_38. }
  destruct (Nat.eq_dec n 39%nat). { subst n. exact fold40_A_pt_39. }
  destruct (Nat.eq_dec n 40%nat). { subst n. exact fold40_A_pt_40. }
  exfalso. lia.
Qed.

(* heavy fold 2: the full B-channel twin census, pointwise. *)

Example planb4_g1_bwin_40 : planb4_g1_bwin 40%nat = true.
Proof. apply planb4_g1_bwin_intro.
  intros n H1 H2.
  destruct (Nat.eq_dec n 1%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_1). }
  destruct (Nat.eq_dec n 2%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_2). }
  destruct (Nat.eq_dec n 3%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_3). }
  destruct (Nat.eq_dec n 4%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_4). }
  destruct (Nat.eq_dec n 5%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_5). }
  destruct (Nat.eq_dec n 6%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_6). }
  destruct (Nat.eq_dec n 7%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_7). }
  destruct (Nat.eq_dec n 8%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_B_pt_8). }
  destruct (Nat.eq_dec n 9%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n9.planb4_u4c3_B_pt_9). }
  destruct (Nat.eq_dec n 10%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n10.planb4_u4c3_B_pt_10). }
  destruct (Nat.eq_dec n 11%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n11.planb4_u4c3_B_pt_11). }
  destruct (Nat.eq_dec n 12%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n12.planb4_u4c3_B_pt_12). }
  destruct (Nat.eq_dec n 13%nat). { subst n. exact planb4_u4c3_freezewin_s2n13.planb4_u4c3_B_pt_13. }
  destruct (Nat.eq_dec n 14%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n14.planb4_u4c3_B_pt_14). }
  destruct (Nat.eq_dec n 15%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n15.planb4_u4c3_B_pt_15). }
  destruct (Nat.eq_dec n 16%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n16.planb4_u4c3_B_pt_16). }
  destruct (Nat.eq_dec n 17%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n17.planb4_u4c3_B_pt_17). }
  destruct (Nat.eq_dec n 18%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n18.planb4_u4c3_B_pt_18). }
  destruct (Nat.eq_dec n 19%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n19.planb4_u4c3_B_pt_19). }
  destruct (Nat.eq_dec n 20%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n20.planb4_u4c3_B_pt_20). }
  destruct (Nat.eq_dec n 21%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n21.planb4_u4c3_B_pt_21). }
  destruct (Nat.eq_dec n 22%nat). { subst n. exact fold40_B_pt_22. }
  destruct (Nat.eq_dec n 23%nat). { subst n. exact fold40_B_pt_23. }
  destruct (Nat.eq_dec n 24%nat). { subst n. exact fold40_B_pt_24. }
  destruct (Nat.eq_dec n 25%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_25). }
  destruct (Nat.eq_dec n 26%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_26). }
  destruct (Nat.eq_dec n 27%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_27). }
  destruct (Nat.eq_dec n 28%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_28). }
  destruct (Nat.eq_dec n 29%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_29). }
  destruct (Nat.eq_dec n 30%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_30). }
  destruct (Nat.eq_dec n 31%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_31). }
  destruct (Nat.eq_dec n 32%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_B_pt_32). }
  destruct (Nat.eq_dec n 33%nat). { subst n. exact fold40_B_pt_33. }
  destruct (Nat.eq_dec n 34%nat). { subst n. exact fold40_B_pt_34. }
  destruct (Nat.eq_dec n 35%nat). { subst n. exact fold40_B_pt_35. }
  destruct (Nat.eq_dec n 36%nat). { subst n. exact fold40_B_pt_36. }
  destruct (Nat.eq_dec n 37%nat). { subst n. exact fold40_B_pt_37. }
  destruct (Nat.eq_dec n 38%nat). { subst n. exact fold40_B_pt_38. }
  destruct (Nat.eq_dec n 39%nat). { subst n. exact fold40_B_pt_39. }
  destruct (Nat.eq_dec n 40%nat). { subst n. exact fold40_B_pt_40. }
  exfalso. lia.
Qed.

(* heavy fold 3: the full pole-symmetry census, pointwise. *)

Example planb4_g1_symwin_40 : planb4_g1_symwin 40%nat = true.
Proof. apply planb4_g1_symwin_intro.
  intros n H1 H2.
  destruct (Nat.eq_dec n 1%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_1). }
  destruct (Nat.eq_dec n 2%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_2). }
  destruct (Nat.eq_dec n 3%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_3). }
  destruct (Nat.eq_dec n 4%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_4). }
  destruct (Nat.eq_dec n 5%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_5). }
  destruct (Nat.eq_dec n 6%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_6). }
  destruct (Nat.eq_dec n 7%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_7). }
  destruct (Nat.eq_dec n 8%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s1.planb4_u4c3_sym_pt_8). }
  destruct (Nat.eq_dec n 9%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n9.planb4_u4c3_sym_pt_9). }
  destruct (Nat.eq_dec n 10%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n10.planb4_u4c3_sym_pt_10). }
  destruct (Nat.eq_dec n 11%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n11.planb4_u4c3_sym_pt_11). }
  destruct (Nat.eq_dec n 12%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n12.planb4_u4c3_sym_pt_12). }
  destruct (Nat.eq_dec n 13%nat). { subst n. exact planb4_u4c3_freezewin_s2n13.planb4_u4c3_sym_pt_13. }
  destruct (Nat.eq_dec n 14%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n14.planb4_u4c3_sym_pt_14). }
  destruct (Nat.eq_dec n 15%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n15.planb4_u4c3_sym_pt_15). }
  destruct (Nat.eq_dec n 16%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n16.planb4_u4c3_sym_pt_16). }
  destruct (Nat.eq_dec n 17%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n17.planb4_u4c3_sym_pt_17). }
  destruct (Nat.eq_dec n 18%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n18.planb4_u4c3_sym_pt_18). }
  destruct (Nat.eq_dec n 19%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n19.planb4_u4c3_sym_pt_19). }
  destruct (Nat.eq_dec n 20%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n20.planb4_u4c3_sym_pt_20). }
  destruct (Nat.eq_dec n 21%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s2n21.planb4_u4c3_sym_pt_21). }
  destruct (Nat.eq_dec n 22%nat). { subst n. exact fold40_sym_pt_22. }
  destruct (Nat.eq_dec n 23%nat). { subst n. exact fold40_sym_pt_23. }
  destruct (Nat.eq_dec n 24%nat). { subst n. exact fold40_sym_pt_24. }
  destruct (Nat.eq_dec n 25%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_25). }
  destruct (Nat.eq_dec n 26%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_26). }
  destruct (Nat.eq_dec n 27%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_27). }
  destruct (Nat.eq_dec n 28%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_28). }
  destruct (Nat.eq_dec n 29%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_29). }
  destruct (Nat.eq_dec n 30%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_30). }
  destruct (Nat.eq_dec n 31%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_31). }
  destruct (Nat.eq_dec n 32%nat). { subst n. exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s4.planb4_u4c3_sym_pt_32). }
  destruct (Nat.eq_dec n 33%nat). { subst n. exact fold40_sym_pt_33. }
  destruct (Nat.eq_dec n 34%nat). { subst n. exact fold40_sym_pt_34. }
  destruct (Nat.eq_dec n 35%nat). { subst n. exact fold40_sym_pt_35. }
  destruct (Nat.eq_dec n 36%nat). { subst n. exact fold40_sym_pt_36. }
  destruct (Nat.eq_dec n 37%nat). { subst n. exact fold40_sym_pt_37. }
  destruct (Nat.eq_dec n 38%nat). { subst n. exact fold40_sym_pt_38. }
  destruct (Nat.eq_dec n 39%nat). { subst n. exact fold40_sym_pt_39. }
  destruct (Nat.eq_dec n 40%nat). { subst n. exact fold40_sym_pt_40. }
  exfalso. lia.
Qed.
(* the assembled-B nonzero census at k = 40: transfer from the
   table bite fold plus the frozen nonzero census (the mono Lemma;
   the B pipeline is not recomputed). *)
Example planb4_g1_allb_nz_40 : planb4_g1_allb_nz 40%nat = true.
Proof. apply planb4_g1_allb_nz_mono.
  - exact planb4_g1_bwin_40.
  - exact planb4_u4c3_calib_allb_nz_40.
Qed.

Print Assumptions planb4_g1_awin_40.
Print Assumptions planb4_g1_bwin_40.
Print Assumptions planb4_g1_symwin_40.
Print Assumptions planb4_g1_allb_nz_40.
