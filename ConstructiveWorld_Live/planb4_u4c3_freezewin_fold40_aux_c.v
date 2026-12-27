(* ConstructiveWorld-Main - U4-C3: the k = 40 fold-anchor bridges.   *)
(* Split leaf: per point only the two Laurent pole specs vm_compute  *)
(* once; pq/norm are cheap specs; aq/bq assemble by pure rewrite;    *)
(* the pipeline-face bites rewrite to the landed frozen pins.        *)

(** * window C (n = 37..40): the fz bridges of its window.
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

(* --- fz bridge at n = 37 --- *)

Lemma fold40_fz_poleA_37_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_37 = planb4_g1_poleA 37%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_37_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_37 = planb4_g1_poleB 37%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_37_spec :
  planb4_u4c3_freezewin_s5.fz_pq_37 = planb4_g1_pq 37%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_37_spec :
  planb4_u4c3_freezewin_s5.fz_norm_37 = planb4_g1_norm 37%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_37_spec :
  planb4_u4c3_freezewin_s5.fz_aq_37 = planb4_g1_aq 37%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_37, planb4_u4c3_freezewin_s5.fz_r_37.
  rewrite <- fold40_fz_norm_37_spec, <- fold40_fz_pq_37_spec,
    <- fold40_fz_poleA_37_spec, <- fold40_fz_poleB_37_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_37_spec :
  planb4_u4c3_freezewin_s5.fz_bq_37 = planb4_g1_bq 37%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_37, planb4_u4c3_freezewin_s5.fz_s_37.
  rewrite <- fold40_fz_norm_37_spec,
    <- fold40_fz_poleA_37_spec, <- fold40_fz_poleB_37_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_37 :
  Z.eqb (planb4_g1_A 37%nat) (planb3_g1_A 37%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_37_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_37).
Qed.

Lemma fold40_B_pt_37 :
  Z.eqb (planb4_g1_B 37%nat) (planb3_g1_B 37%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_37_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_37).
Qed.

Lemma fold40_sym_pt_37 :
  zz_lqeqb (planb4_g1_poleA 37%nat) (planb4_g1_poleB 37%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_37_spec, <- fold40_fz_poleB_37_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_37).
Qed.

(* --- fz bridge at n = 38 --- *)

Lemma fold40_fz_poleA_38_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_38 = planb4_g1_poleA 38%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_38_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_38 = planb4_g1_poleB 38%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_38_spec :
  planb4_u4c3_freezewin_s5.fz_pq_38 = planb4_g1_pq 38%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_38_spec :
  planb4_u4c3_freezewin_s5.fz_norm_38 = planb4_g1_norm 38%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_38_spec :
  planb4_u4c3_freezewin_s5.fz_aq_38 = planb4_g1_aq 38%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_38, planb4_u4c3_freezewin_s5.fz_r_38.
  rewrite <- fold40_fz_norm_38_spec, <- fold40_fz_pq_38_spec,
    <- fold40_fz_poleA_38_spec, <- fold40_fz_poleB_38_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_38_spec :
  planb4_u4c3_freezewin_s5.fz_bq_38 = planb4_g1_bq 38%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_38, planb4_u4c3_freezewin_s5.fz_s_38.
  rewrite <- fold40_fz_norm_38_spec,
    <- fold40_fz_poleA_38_spec, <- fold40_fz_poleB_38_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_38 :
  Z.eqb (planb4_g1_A 38%nat) (planb3_g1_A 38%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_38_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_38).
Qed.

Lemma fold40_B_pt_38 :
  Z.eqb (planb4_g1_B 38%nat) (planb3_g1_B 38%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_38_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_38).
Qed.

Lemma fold40_sym_pt_38 :
  zz_lqeqb (planb4_g1_poleA 38%nat) (planb4_g1_poleB 38%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_38_spec, <- fold40_fz_poleB_38_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_38).
Qed.

(* --- fz bridge at n = 39 --- *)

Lemma fold40_fz_poleA_39_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_39 = planb4_g1_poleA 39%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_39_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_39 = planb4_g1_poleB 39%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_39_spec :
  planb4_u4c3_freezewin_s5.fz_pq_39 = planb4_g1_pq 39%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_39_spec :
  planb4_u4c3_freezewin_s5.fz_norm_39 = planb4_g1_norm 39%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_39_spec :
  planb4_u4c3_freezewin_s5.fz_aq_39 = planb4_g1_aq 39%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_39, planb4_u4c3_freezewin_s5.fz_r_39.
  rewrite <- fold40_fz_norm_39_spec, <- fold40_fz_pq_39_spec,
    <- fold40_fz_poleA_39_spec, <- fold40_fz_poleB_39_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_39_spec :
  planb4_u4c3_freezewin_s5.fz_bq_39 = planb4_g1_bq 39%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_39, planb4_u4c3_freezewin_s5.fz_s_39.
  rewrite <- fold40_fz_norm_39_spec,
    <- fold40_fz_poleA_39_spec, <- fold40_fz_poleB_39_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_39 :
  Z.eqb (planb4_g1_A 39%nat) (planb3_g1_A 39%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_39_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_39).
Qed.

Lemma fold40_B_pt_39 :
  Z.eqb (planb4_g1_B 39%nat) (planb3_g1_B 39%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_39_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_39).
Qed.

Lemma fold40_sym_pt_39 :
  zz_lqeqb (planb4_g1_poleA 39%nat) (planb4_g1_poleB 39%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_39_spec, <- fold40_fz_poleB_39_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_39).
Qed.

(* --- fz bridge at n = 40 --- *)

Lemma fold40_fz_poleA_40_spec :
  planb4_u4c3_freezewin_s5.fz_poleA_40 = planb4_g1_poleA 40%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_poleB_40_spec :
  planb4_u4c3_freezewin_s5.fz_poleB_40 = planb4_g1_poleB 40%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_pq_40_spec :
  planb4_u4c3_freezewin_s5.fz_pq_40 = planb4_g1_pq 40%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_norm_40_spec :
  planb4_u4c3_freezewin_s5.fz_norm_40 = planb4_g1_norm 40%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma fold40_fz_aq_40_spec :
  planb4_u4c3_freezewin_s5.fz_aq_40 = planb4_g1_aq 40%nat.
Proof.
  unfold planb4_g1_aq, planb4_g1_r, planb4_u4c3_freezewin_s5.fz_aq_40, planb4_u4c3_freezewin_s5.fz_r_40.
  rewrite <- fold40_fz_norm_40_spec, <- fold40_fz_pq_40_spec,
    <- fold40_fz_poleA_40_spec, <- fold40_fz_poleB_40_spec.
  reflexivity.
Qed.

Lemma fold40_fz_bq_40_spec :
  planb4_u4c3_freezewin_s5.fz_bq_40 = planb4_g1_bq 40%nat.
Proof.
  unfold planb4_g1_bq, planb4_g1_s, planb4_u4c3_freezewin_s5.fz_bq_40, planb4_u4c3_freezewin_s5.fz_s_40.
  rewrite <- fold40_fz_norm_40_spec,
    <- fold40_fz_poleA_40_spec, <- fold40_fz_poleB_40_spec.
  reflexivity.
Qed.

Lemma fold40_A_pt_40 :
  Z.eqb (planb4_g1_A 40%nat) (planb3_g1_A 40%nat) = true.
Proof.
  unfold planb4_g1_A.
  rewrite <- fold40_fz_aq_40_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_A_pt_40).
Qed.

Lemma fold40_B_pt_40 :
  Z.eqb (planb4_g1_B 40%nat) (planb3_g1_B 40%nat) = true.
Proof.
  unfold planb4_g1_B.
  rewrite <- fold40_fz_bq_40_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_B_pt_40).
Qed.

Lemma fold40_sym_pt_40 :
  zz_lqeqb (planb4_g1_poleA 40%nat) (planb4_g1_poleB 40%nat) = true.
Proof.
  rewrite <- fold40_fz_poleA_40_spec, <- fold40_fz_poleB_40_spec.
  exact (planb4_u4c3_freezewin_s2n14.zzId_true_inv _ planb4_u4c3_freezewin_s5.planb4_u4c3_sym_pt_40).
Qed.

