(* ConstructiveWorld-Main - U4-C3: the k = 40 fold-anchor bridges.   *)
(* Split leaf: per point only the two Laurent pole specs vm_compute  *)
(* once; pq/norm are cheap specs; aq/bq assemble by pure rewrite;    *)
(* the pipeline-face bites rewrite to the landed frozen pins.        *)

(** * window A (n = 22..24): the fz bridges of its window.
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
Require Import planb4_u4c3_freezewin_s3.

(* --- fz bridge at n = 22 --- *)

Lemma fold40_fz_poleA_22_spec :
  planb4_u4c3_freezewin_s3.fz_poleA_22 = planb4_g1_poleA 22%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_22_spec :
  planb4_u4c3_freezewin_s3.fz_poleB_22 = planb4_g1_poleB 22%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_22_spec :
  planb4_u4c3_freezewin_s3.fz_pq_22 = planb4_g1_pq 22%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_22_spec :
  planb4_u4c3_freezewin_s3.fz_norm_22 = planb4_g1_norm 22%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_22_spec :
  planb4_u4c3_freezewin_s3.fz_aq_22 = planb4_g1_aq 22%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s3.fz_aq_22, planb4_u4c3_freezewin_s3.fz_r_22.
  rewrite <- fold40_fz_norm_22_spec, <- fold40_fz_pq_22_spec,
    <- fold40_fz_poleA_22_spec, <- fold40_fz_poleB_22_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_22_spec :
  planb4_u4c3_freezewin_s3.fz_bq_22 = planb4_g1_bq 22%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s3.fz_bq_22, planb4_u4c3_freezewin_s3.fz_s_22.
  rewrite <- fold40_fz_norm_22_spec,
    <- fold40_fz_poleA_22_spec, <- fold40_fz_poleB_22_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_22 :
  Z.eqb (planb4_g1_A 22%nat) (planb3_g1_A 22%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_22_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_A_pt_22).
Qed.

Lemma fold40_B_pt_22 :
  Z.eqb (planb4_g1_B 22%nat) (planb3_g1_B 22%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_22_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_B_pt_22).
Qed.

Lemma fold40_sym_pt_22 :
  zz_lqeqb (planb4_g1_poleA 22%nat) (planb4_g1_poleB 22%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_22_spec, <- fold40_fz_poleB_22_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_sym_pt_22).
Qed.

(* --- fz bridge at n = 23 --- *)

Lemma fold40_fz_poleA_23_spec :
  planb4_u4c3_freezewin_s3.fz_poleA_23 = planb4_g1_poleA 23%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_23_spec :
  planb4_u4c3_freezewin_s3.fz_poleB_23 = planb4_g1_poleB 23%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_23_spec :
  planb4_u4c3_freezewin_s3.fz_pq_23 = planb4_g1_pq 23%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_23_spec :
  planb4_u4c3_freezewin_s3.fz_norm_23 = planb4_g1_norm 23%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_23_spec :
  planb4_u4c3_freezewin_s3.fz_aq_23 = planb4_g1_aq 23%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s3.fz_aq_23, planb4_u4c3_freezewin_s3.fz_r_23.
  rewrite <- fold40_fz_norm_23_spec, <- fold40_fz_pq_23_spec,
    <- fold40_fz_poleA_23_spec, <- fold40_fz_poleB_23_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_23_spec :
  planb4_u4c3_freezewin_s3.fz_bq_23 = planb4_g1_bq 23%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s3.fz_bq_23, planb4_u4c3_freezewin_s3.fz_s_23.
  rewrite <- fold40_fz_norm_23_spec,
    <- fold40_fz_poleA_23_spec, <- fold40_fz_poleB_23_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_23 :
  Z.eqb (planb4_g1_A 23%nat) (planb3_g1_A 23%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_23_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_A_pt_23).
Qed.

Lemma fold40_B_pt_23 :
  Z.eqb (planb4_g1_B 23%nat) (planb3_g1_B 23%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_23_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_B_pt_23).
Qed.

Lemma fold40_sym_pt_23 :
  zz_lqeqb (planb4_g1_poleA 23%nat) (planb4_g1_poleB 23%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_23_spec, <- fold40_fz_poleB_23_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_sym_pt_23).
Qed.

(* --- fz bridge at n = 24 --- *)

Lemma fold40_fz_poleA_24_spec :
  planb4_u4c3_freezewin_s3.fz_poleA_24 = planb4_g1_poleA 24%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_24_spec :
  planb4_u4c3_freezewin_s3.fz_poleB_24 = planb4_g1_poleB 24%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_24_spec :
  planb4_u4c3_freezewin_s3.fz_pq_24 = planb4_g1_pq 24%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_24_spec :
  planb4_u4c3_freezewin_s3.fz_norm_24 = planb4_g1_norm 24%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_24_spec :
  planb4_u4c3_freezewin_s3.fz_aq_24 = planb4_g1_aq 24%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s3.fz_aq_24, planb4_u4c3_freezewin_s3.fz_r_24.
  rewrite <- fold40_fz_norm_24_spec, <- fold40_fz_pq_24_spec,
    <- fold40_fz_poleA_24_spec, <- fold40_fz_poleB_24_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_24_spec :
  planb4_u4c3_freezewin_s3.fz_bq_24 = planb4_g1_bq 24%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s3.fz_bq_24, planb4_u4c3_freezewin_s3.fz_s_24.
  rewrite <- fold40_fz_norm_24_spec,
    <- fold40_fz_poleA_24_spec, <- fold40_fz_poleB_24_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_24 :
  Z.eqb (planb4_g1_A 24%nat) (planb3_g1_A 24%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_24_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_A_pt_24).
Qed.

Lemma fold40_B_pt_24 :
  Z.eqb (planb4_g1_B 24%nat) (planb3_g1_B 24%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_24_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_B_pt_24).
Qed.

Lemma fold40_sym_pt_24 :
  zz_lqeqb (planb4_g1_poleA 24%nat) (planb4_g1_poleB 24%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_24_spec, <- fold40_fz_poleB_24_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s3.planb4_u4c3_sym_pt_24).
Qed.

