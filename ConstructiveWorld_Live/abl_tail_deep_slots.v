(* ========================================================================= *)
(* Mission. Module abl_tail_deep_slots. Ten closed-form supply theorems in two regions. Interface *)
(*   faces: [tspy_walleps_temp_pos_one], [tspy_walleps_delta_pos_one]; z-bound faces *)
(*   [tspy_p7d_z_lb_zero], [tspy_p7d_z_ub_zero], [tspy_p7d_z_lb_zero_band], *)
(*   [tspy_p7d_z_ub_zero_band]; Real faces [tspy_tmw_log_exp_neg_real], *)
(*   [tspy_frd_log_exp_neg_real], [tspy_up01_beta_pos_one], [tspy_up01_pi_ref_pos_fa52]. Each *)
(*   is discharged from the landed interface fields [one_pos], [lt_zero_opp], *)
(*   [lt_le_iff] (left sum branch) or the landed roots [logd_log_exp_neg_real], *)
(*   [real_lt_zero_one], [fa52_dpo_pi_ref_pos]. *)
(* Dependencies. S01_BaseRing ([RealInterfaceEnhanced], [StateSpace]); S02_CauchyComplete *)
(*   ([Real], [real_lt], [real_zero], [real_one]); S03_QExp-S15_TailFEPUp base chain; *)
(*   S07_RealSetoidExpLog ([real_lt_zero_one]); G05_LogSmall ([logd_log_exp_neg_real]); *)
(*   ToyR_fa56b_ext ([fa52_dpo_pi_ref_pos]); PA_TempMonoW2Mark, Arch_PA_02, *)
(*   UpAblP7_WallEpsChain_B, P7BoundedSoftmaxDeep, Arch_Up_01. *)
(* References. G05_LogSmall root logarithm lemma; ToyR_fa56b_ext DPO witnesses; S01_BaseRing *)
(*   interface fields; the Main baseline. *)
(* Constructivity. Every statement is Set-carried (interface [lt]/[le], concrete *)
(*   [real_lt]/[real_eq]); zero axiom declarations, zero acknowledged statements, zero *)
(*   classical logic; every proof closes transparently with [Defined]. *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" abl_tail_deep_slots.v (single shot; *)
(*   dependencies pre-seeded). *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import ToyR_fa56b_ext.
Require Import PA_TempMonoW2Mark.
Require Import Arch_PA_02.
Require Import UpAblP7_WallEpsChain_B.
Require Import P7BoundedSoftmaxDeep.
Require Import Arch_Up_01.

(* ============================================================ *)
(* Region one: abstract interface faces (S01 class projections). *)
(* This region precedes the G05_LogSmall import so the bare order *)
(* names keep the class-projection reading of the source slots.  *)
(* ============================================================ *)

Section TspyWallEpsFaces.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Theorem tspy_walleps_temp_pos_one : lt zero one.
Proof.
  exact one_pos.
Defined.

Theorem tspy_walleps_delta_pos_one : lt zero one.
Proof.
  exact one_pos.
Defined.

End TspyWallEpsFaces.

Section TspyP7DFaces.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.

Theorem tspy_p7d_z_lb_zero : forall s s' : S, le (opp one) zero.
Proof.
  intros s s'.
  exact (lt_le_iff (opp one) zero (inl (lt_zero_opp one one_pos))).
Defined.

Theorem tspy_p7d_z_ub_zero : forall s s' : S, le zero one.
Proof.
  intros s s'.
  exact (lt_le_iff zero one (inl one_pos)).
Defined.

Theorem tspy_p7d_z_lb_zero_band : forall s s' : S, le (opp one) zero.
Proof.
  intros s s'.
  exact (lt_le_iff (opp one) zero (inl (lt_zero_opp one one_pos))).
Defined.

Theorem tspy_p7d_z_ub_zero_band : forall s s' : S, le zero one.
Proof.
  intros s s'.
  exact (lt_le_iff zero one (inl one_pos)).
Defined.

End TspyP7DFaces.

(* ============================================================ *)
(* Region two: concrete Real faces. From here the landed notation *)
(* layer of G05_LogSmall binds the bare order names to the Cauchy *)
(* real constants, matching the source slot reading.              *)
(* ============================================================ *)

Require Import G05_LogSmall.

Theorem tspy_tmw_log_exp_neg_real :
  forall u : Real, req (log (exp_neg u) (exp_neg_pos u)) (opp u).
Proof.
  intro u.
  exact (logd_log_exp_neg_real u).
Defined.

Theorem tspy_frd_log_exp_neg_real :
  forall u : Real, req (log (exp_neg u) (exp_neg_pos u)) (opp u).
Proof.
  intro u.
  exact (logd_log_exp_neg_real u).
Defined.

Theorem tspy_up01_beta_pos_one : real_lt real_zero real_one.
Proof.
  exact real_lt_zero_one.
Defined.

Theorem tspy_up01_pi_ref_pos_fa52 :
  forall s : bool, real_lt real_zero (fa52_dpo_pi_ref s).
Proof.
  exact fa52_dpo_pi_ref_pos.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem.                        *)
(* ============================================================ *)

Print Assumptions tspy_walleps_temp_pos_one.
Print Assumptions tspy_walleps_delta_pos_one.
Print Assumptions tspy_p7d_z_lb_zero.
Print Assumptions tspy_p7d_z_ub_zero.
Print Assumptions tspy_p7d_z_lb_zero_band.
Print Assumptions tspy_p7d_z_ub_zero_band.
Print Assumptions tspy_tmw_log_exp_neg_real.
Print Assumptions tspy_frd_log_exp_neg_real.
Print Assumptions tspy_up01_beta_pos_one.
Print Assumptions tspy_up01_pi_ref_pos_fa52.
