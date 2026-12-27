(* ConstructiveWorld-Main - U4-C3: the k = 40 fold-anchor bridges.   *)
(* Split leaf: per point only the two Laurent pole specs vm_compute  *)
(* once; pq/norm are cheap specs; aq/bq assemble by pure rewrite;    *)
(* the pipeline-face bites rewrite to the landed frozen pins.        *)

(** * window B (n = 33..36): the fz bridges of its window.
    Mission.  The frozen-form bridges feeding the fold40 census
      assembly: 6 specs and 3 pipeline-face bites per point.
    Dependencies. zzm1_gauss; planb3_g1_calib; zzm1b_linform_bridge;
      planb4_g1_laur_extract; planb4_g1_rs_assembly; the landed
      belt s2n14 (the zzId_true_inv bridge) and the frozen-face
      segment carrying this window.
    References. ZZ2020 Prop 1; E-CI-VMCOMPUTE-LETSHARE card.
    Constructivity.  Rewrite chains and one kernel evaluation per
      point; admission-free and postulate-free throughout.
    Build. rocq compile -native-compiler no -q -Q . "" <this file>
      (Rocq 9.3.0, single lane; per-point evaluations only). *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
Require Import zzm1_gauss.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import planb4_u4c3_freezewin_s2n14.
Require Import planb4_u4c3_freezewin_s5.

(* --- fz bridge at n = 33 --- *)

Lemma fold40_fz_poleA_33_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_33 = planb4_g1_poleA 33%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_33_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_33 = planb4_g1_poleB 33%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_33_spec :
  planb4_u4c3_freezewin_s5.fz_pq_33 = planb4_g1_pq 33%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_33_spec :
  planb4_u4c3_freezewin_s5.fz_norm_33 = planb4_g1_norm 33%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_33_spec :
  planb4_u4c3_freezewin_s5.fz_aq_33 = planb4_g1_aq 33%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_33, planb4_u4c3_freezewin_s5.fz_r_33.
  rewrite <- fold40_fz_norm_33_spec, <- fold40_fz_pq_33_spec,
    <- fold40_fz_poleA_33_spec, <- fold40_fz_poleB_33_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_33_spec :
  planb4_u4c3_freezewin_s5.fz_bq_33 = planb4_g1_bq 33%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_33, planb4_u4c3_freezewin_s5.fz_s_33.
  rewrite <- fold40_fz_norm_33_spec,
    <- fold40_fz_poleA_33_spec, <- fold40_fz_poleB_33_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_33 :
  Z.eqb (planb4_g1_A 33%nat) (planb3_g1_A 33%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_33_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_33).
Qed.

Lemma fold40_B_pt_33 :
  Z.eqb (planb4_g1_B 33%nat) (planb3_g1_B 33%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_33_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_33).
Qed.

Lemma fold40_sym_pt_33 :
  zz_lqeqb (planb4_g1_poleA 33%nat) (planb4_g1_poleB 33%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_33_spec, <- fold40_fz_poleB_33_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_33).
Qed.

(* --- fz bridge at n = 34 --- *)

Lemma fold40_fz_poleA_34_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_34 = planb4_g1_poleA 34%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_34_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_34 = planb4_g1_poleB 34%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_34_spec :
  planb4_u4c3_freezewin_s5.fz_pq_34 = planb4_g1_pq 34%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_34_spec :
  planb4_u4c3_freezewin_s5.fz_norm_34 = planb4_g1_norm 34%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_34_spec :
  planb4_u4c3_freezewin_s5.fz_aq_34 = planb4_g1_aq 34%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_34, planb4_u4c3_freezewin_s5.fz_r_34.
  rewrite <- fold40_fz_norm_34_spec, <- fold40_fz_pq_34_spec,
    <- fold40_fz_poleA_34_spec, <- fold40_fz_poleB_34_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_34_spec :
  planb4_u4c3_freezewin_s5.fz_bq_34 = planb4_g1_bq 34%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_34, planb4_u4c3_freezewin_s5.fz_s_34.
  rewrite <- fold40_fz_norm_34_spec,
    <- fold40_fz_poleA_34_spec, <- fold40_fz_poleB_34_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_34 :
  Z.eqb (planb4_g1_A 34%nat) (planb3_g1_A 34%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_34_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_34).
Qed.

Lemma fold40_B_pt_34 :
  Z.eqb (planb4_g1_B 34%nat) (planb3_g1_B 34%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_34_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_34).
Qed.

Lemma fold40_sym_pt_34 :
  zz_lqeqb (planb4_g1_poleA 34%nat) (planb4_g1_poleB 34%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_34_spec, <- fold40_fz_poleB_34_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_34).
Qed.

(* --- fz bridge at n = 35 --- *)

Lemma fold40_fz_poleA_35_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_35 = planb4_g1_poleA 35%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_35_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_35 = planb4_g1_poleB 35%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_35_spec :
  planb4_u4c3_freezewin_s5.fz_pq_35 = planb4_g1_pq 35%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_35_spec :
  planb4_u4c3_freezewin_s5.fz_norm_35 = planb4_g1_norm 35%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_35_spec :
  planb4_u4c3_freezewin_s5.fz_aq_35 = planb4_g1_aq 35%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_35, planb4_u4c3_freezewin_s5.fz_r_35.
  rewrite <- fold40_fz_norm_35_spec, <- fold40_fz_pq_35_spec,
    <- fold40_fz_poleA_35_spec, <- fold40_fz_poleB_35_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_35_spec :
  planb4_u4c3_freezewin_s5.fz_bq_35 = planb4_g1_bq 35%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_35, planb4_u4c3_freezewin_s5.fz_s_35.
  rewrite <- fold40_fz_norm_35_spec,
    <- fold40_fz_poleA_35_spec, <- fold40_fz_poleB_35_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_35 :
  Z.eqb (planb4_g1_A 35%nat) (planb3_g1_A 35%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_35_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_35).
Qed.

Lemma fold40_B_pt_35 :
  Z.eqb (planb4_g1_B 35%nat) (planb3_g1_B 35%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_35_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_35).
Qed.

Lemma fold40_sym_pt_35 :
  zz_lqeqb (planb4_g1_poleA 35%nat) (planb4_g1_poleB 35%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_35_spec, <- fold40_fz_poleB_35_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_35).
Qed.

(* --- fz bridge at n = 36 --- *)

Lemma fold40_fz_poleA_36_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_36 = planb4_g1_poleA 36%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_36_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_36 = planb4_g1_poleB 36%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_36_spec :
  planb4_u4c3_freezewin_s5.fz_pq_36 = planb4_g1_pq 36%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_36_spec :
  planb4_u4c3_freezewin_s5.fz_norm_36 = planb4_g1_norm 36%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_36_spec :
  planb4_u4c3_freezewin_s5.fz_aq_36 = planb4_g1_aq 36%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_36, planb4_u4c3_freezewin_s5.fz_r_36.
  rewrite <- fold40_fz_norm_36_spec, <- fold40_fz_pq_36_spec,
    <- fold40_fz_poleA_36_spec, <- fold40_fz_poleB_36_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_36_spec :
  planb4_u4c3_freezewin_s5.fz_bq_36 = planb4_g1_bq 36%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_36, planb4_u4c3_freezewin_s5.fz_s_36.
  rewrite <- fold40_fz_norm_36_spec,
    <- fold40_fz_poleA_36_spec, <- fold40_fz_poleB_36_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_36 :
  Z.eqb (planb4_g1_A 36%nat) (planb3_g1_A 36%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_36_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_36).
Qed.

Lemma fold40_B_pt_36 :
  Z.eqb (planb4_g1_B 36%nat) (planb3_g1_B 36%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_36_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_36).
Qed.

Lemma fold40_sym_pt_36 :
  zz_lqeqb (planb4_g1_poleA 36%nat) (planb4_g1_poleB 36%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_36_spec, <- fold40_fz_poleB_36_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_36).
Qed.

