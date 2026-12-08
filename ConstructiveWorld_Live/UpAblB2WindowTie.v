(* ===================================================================== *)
(* Mission. Degenerate-end window instance tie for the single-point B2   *)
(*   world (carrier unit, enum [tt], kernel cbt_kernel): prove the       *)
(*   kernel-row premise faces (row sum = one, all rows equal, point      *)
(*   mass), use the generic degenerate collapse branch literally on the  *)
(*   embedded constant-row kernel ubt_Klift over the bool carrier, and   *)
(*   give the intrinsic one-step and zero-step total-variation collapse  *)
(*   of this world as the window conjunction ubt_b2_window_degenerate.   *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp chain (req comparator of    *)
(*   the enhanced real interface), UpReqAlgebra, UpReqSampling           *)
(*   (rsq_bs_kernel_row, rsq_bs_list_sum), UpReqConcSoftmax              *)
(*   (csm_sum_ext, csm_sum_linear), UpAblMetaWorld3, UpAblMetaWindow     *)
(*   (mwi_step, mwi_collapse_row_equal, mtw_tv), UpReqConcB2Time         *)
(*   (cbt_* faces); Stdlib List.                                         *)
(* References. Finite Markov chain degenerate-end window instance over   *)
(*   the constructive Cauchy setoid real line; no stdlib counterpart.    *)
(* Constructivity. Statement faces Set-carried throughout: req is the    *)
(*   Set comparator Real -> Real -> Set, And is the Set product          *)
(*   And (A B : Set) : Set := A * B, lt/le are Set faces; zero axioms,   *)
(*   zero assumptions, zero classical logic; every face closes Defined   *)
(*   so the piece is extractable; the embedding kernel ubt_Klift is an   *)
(*   explicitly carrier-annotated Definition (Real valued).              *)
(* Build. coqc -native-compiler no -q -Q <tree root> ""                  *)
(*   UpAblB2WindowTie.v (single shot, this directory as workdir).        *)
(* ===================================================================== *)

From Stdlib Require Import List.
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
Require Import UpReqAlgebra.
Require Import UpReqSampling.
Require Import UpReqConcSoftmax.
Require Import UpAblMetaWorld3.
Require Import UpAblMetaWindow.
Require Import UpReqConcB2Time.
Import RealInterfaceEnhancedMod.
Import ListNotations.

(* Notation re-point (the landed carrier form of the family): bare req   *)
(* resolves to the concrete informative real_eq face, not the erasable   *)
(* interface field slot of the imported enhanced class.                  *)
Notation req := real_eq.

(* ============================================================ *)
(* Section P: premise branch — kernel row faces of the single-point world  *)
(* ============================================================ *)

(* Row stochasticity, kernel row sum = one: direct substitution into the *)
(* generic rsq_bs_kernel_row branch, fully explicit on the unit world.   *)
Lemma ubt_row_sum_tt : req (cbt_sumf (fun s' : unit => cbt_kernel tt s')) one.
Proof.
  exact (rsq_bs_kernel_row unit cbt_sumf
           (csm_sum_ext unit [tt]) (csm_sum_linear unit [tt])
           [tt] cbt_enum_ne
           cbt_temp cbt_temp_pos cbt_Delta cbt_z cbt_z_lb cbt_sum_eq_list tt).
Defined.

(* Kernel value = one: single-point softmax normalization, the single *)
(* row sum equals the unique entry.                                    *)
Lemma ubt_kernel_pt : req (cbt_kernel tt tt) one.
Proof.
  assert (B : req (plus (cbt_kernel tt tt) zero) one).
  { apply (req_trans (plus (cbt_kernel tt tt) zero)
             (cbt_sumf (fun s' : unit => cbt_kernel tt s'))).
    - exact (req_trans (plus (cbt_kernel tt tt) zero)
               (rsq_bs_list_sum unit (fun s' : unit => cbt_kernel tt s') [tt])
               (cbt_sumf (fun s' : unit => cbt_kernel tt s'))
               (req_refl _)
               (req_sym (cbt_sumf (fun s' : unit => cbt_kernel tt s'))
                  (rsq_bs_list_sum unit (fun s' : unit => cbt_kernel tt s') [tt])
                  (cbt_sum_eq_list (fun s' : unit => cbt_kernel tt s')))).
    - exact ubt_row_sum_tt. }
  exact (req_trans (cbt_kernel tt tt) (plus (cbt_kernel tt tt) zero) one
           (req_sym _ _ (plus_zero (cbt_kernel tt tt))) B).
Defined.

(* All rows equal: the single-point world has one row, trivial pointwise *)
(* reduction over unit.                                                  *)
Lemma ubt_rows_eq : forall s s' : unit, req (cbt_kernel s s') (cbt_kernel tt tt).
Proof.
  intros s s'. destruct s. destruct s'.
  exact (req_refl (cbt_kernel tt tt)).
Defined.

(* Row stochasticity, per-row form. *)
Lemma ubt_row_stoch : forall s : unit, req (cbt_sumf (cbt_kernel s)) one.
Proof.
  intro s. destruct s.
  exact ubt_row_sum_tt.
Defined.

(* ============================================================ *)
(* Section E: literal use of the generic degenerate collapse branch —      *)
(* the unique row embedded into the bool carrier as a point mass           *)
(* ============================================================ *)

(* Embedding kernel: the unique row of the B2 kernel (single entry = one) *)
(* maps to the tt-point-mass constant row over bool.                      *)
Definition ubt_Klift (s s' : bool) : Real := mult (cbt_kernel tt tt) (mtw_mu0 s').

Lemma ubt_Klift_row : forall s : bool,
  req (plus (ubt_Klift s true) (ubt_Klift s false)) one.
Proof.
  intro s.
  assert (Ht : req (ubt_Klift s true) (cbt_kernel tt tt)).
  { exact (mult_one (cbt_kernel tt tt)). }
  assert (Hf : req (ubt_Klift s false) zero).
  { exact (mult_zero (cbt_kernel tt tt)). }
  apply (req_trans (plus (ubt_Klift s true) (ubt_Klift s false))
                   (plus (cbt_kernel tt tt) zero)).
  - exact (req_plus_compat (ubt_Klift s true) (cbt_kernel tt tt)
                           (ubt_Klift s false) zero Ht Hf).
  - exact (req_trans (plus (cbt_kernel tt tt) zero) (cbt_kernel tt tt) one
             (plus_zero (cbt_kernel tt tt)) ubt_kernel_pt).
Defined.

Lemma ubt_Klift_rows_eq : forall s s' : bool,
  req (ubt_Klift s s') (ubt_Klift true s').
Proof.
  intros s s'. exact (req_refl (mult (cbt_kernel tt tt) (mtw_mu0 s'))).
Defined.

(* Generic degenerate collapse branch used literally: the total variation *)
(* of the one-step evolution of the embedded kernel equals zero.          *)
Theorem ubt_b2_m4_collapse_instance :
  req (mtw_tv (mwi_step ubt_Klift mtw_mu0) (mwi_step ubt_Klift mtw_nu0)) zero.
Proof.
  exact (mwi_collapse_row_equal ubt_Klift ubt_Klift_row ubt_Klift_rows_eq).
Defined.

(* ============================================================ *)
(* Section N: intrinsic branch — single-point mass faces and the one-step  *)
(* total-variation collapse, read alongside the cbt_tv identity            *)
(* ============================================================ *)

(* One-element fold prescription: sumf g = g tt + 0, the cbt_sum_eq_list *)
(* bridge closed by iota reduction.                                       *)
Lemma ubt_sumf_of_point : forall g : unit -> Real,
  req (g tt) one -> req (cbt_sumf g) one.
Proof.
  intros g Hgt.
  apply (req_trans (cbt_sumf g) (plus (g tt) zero) one).
  - exact (req_trans (cbt_sumf g)
             (rsq_bs_list_sum unit g [tt]) (plus (g tt) zero)
             (cbt_sum_eq_list g) (req_refl _)).
  - exact (req_trans (plus (g tt) zero) (g tt) one (plus_zero (g tt)) Hgt).
Defined.

(* One-element mass resolution: sumf mu = one implies mu tt = one, the *)
(* converse walk along the cbt_tv0 track.                               *)
Lemma ubt_mass_point : forall mu : unit -> Real,
  req (cbt_sumf mu) one -> req (mu tt) one.
Proof.
  intros mu Hm.
  exact (req_trans (mu tt) (plus (mu tt) zero) one
           (req_sym _ _ (plus_zero (mu tt)))
           (req_trans (plus (mu tt) zero) (cbt_sumf mu) one
              (req_trans (plus (mu tt) zero)
                 (rsq_bs_list_sum unit mu [tt]) (cbt_sumf mu)
                 (req_refl _)
                 (req_sym _ _ (cbt_sum_eq_list mu)))
              Hm)).
Defined.

(* Value of the one-step evolution at the unique state: titer 1 mu tt = *)
(* mu tt * K(tt,tt), direct computation on the exported one-step form.  *)
Lemma ubt_titer_one_tt : forall mu : unit -> Real,
  req (cbt_titer 1%nat mu tt) (mult (mu tt) (cbt_kernel tt tt)).
Proof.
  intro mu.
  change (cbt_titer 1%nat mu tt) with
    (cbt_sumf (fun s : unit => mult (mu s) (cbt_kernel s tt))).
  apply (req_trans (cbt_sumf (fun s : unit => mult (mu s) (cbt_kernel s tt)))
                   (plus (mult (mu tt) (cbt_kernel tt tt)) zero)).
  - exact (cbt_sum_eq_list (fun s : unit => mult (mu s) (cbt_kernel s tt))).
  - exact (plus_zero (mult (mu tt) (cbt_kernel tt tt))).
Defined.

(* The one-step evolution preserves mass: titer 1 mu tt = one, resolved *)
(* by the kernel value = one face.                                       *)
Lemma ubt_titer_one_mass : forall mu : unit -> Real,
  req (cbt_sumf mu) one -> req (cbt_titer 1%nat mu tt) one.
Proof.
  intros mu Hm.
  pose proof (ubt_titer_one_tt mu) as Hpt.
  assert (Hk1 : req (mult (mu tt) (cbt_kernel tt tt)) one).
  { exact (req_trans (mult (mu tt) (cbt_kernel tt tt))
                     (mult one (cbt_kernel tt tt)) one
             (req_mult_compat (mu tt) one (cbt_kernel tt tt) (cbt_kernel tt tt)
                (ubt_mass_point mu Hm) (req_refl (cbt_kernel tt tt)))
             (req_trans (mult one (cbt_kernel tt tt)) (cbt_kernel tt tt) one
                (req_mult_one_l (cbt_kernel tt tt))
                ubt_kernel_pt)). }
  exact (req_trans _ _ _ Hpt Hk1).
Defined.

(* One-element total-variation vanishing: the unique-state difference = 0 *)
(* forces sumf of the absolute differences = 0, hence TV = inv_two * 0.   *)
Lemma ubt_tv_point_zero : forall mu nu : unit -> Real,
  req (mu tt) one -> req (nu tt) one -> req (cbt_tv mu nu) zero.
Proof.
  intros mu nu Hmu Hnu.
  assert (Hd : req (req_minus (mu tt) (nu tt)) zero).
  { exact (req_trans (req_minus (mu tt) (nu tt))
                     (plus one (opp one)) zero
                     (req_plus_compat (mu tt) one (opp (nu tt)) (opp one)
                        Hmu (req_opp_compat (nu tt) one Hnu))
                     (plus_opp one)). }
  assert (Hsum : req (cbt_sumf (fun s : unit => abs (req_minus (mu s) (nu s)))) zero).
  { exact (req_trans
             (cbt_sumf (fun s : unit => abs (req_minus (mu s) (nu s))))
             (plus (abs (req_minus (mu tt) (nu tt))) zero) zero
             (req_trans
                (cbt_sumf (fun s : unit => abs (req_minus (mu s) (nu s))))
                (rsq_bs_list_sum unit
                   (fun s : unit => abs (req_minus (mu s) (nu s))) [tt])
                (plus (abs (req_minus (mu tt) (nu tt))) zero)
                (cbt_sum_eq_list (fun s : unit => abs (req_minus (mu s) (nu s))))
                (req_refl _))
             (req_trans (plus (abs (req_minus (mu tt) (nu tt))) zero)
                (abs (req_minus (mu tt) (nu tt))) zero
                (plus_zero (abs (req_minus (mu tt) (nu tt))))
                (req_trans (abs (req_minus (mu tt) (nu tt))) (abs zero) zero
                   (req_abs_compat (req_minus (mu tt) (nu tt)) zero Hd)
                   abs_zero))). }
  unfold cbt_tv.
  exact (req_trans
           (mult cbt_inv_two
              (cbt_sumf (fun s : unit => abs (req_minus (mu s) (nu s)))))
           (mult cbt_inv_two zero) zero
           (req_mult_compat cbt_inv_two cbt_inv_two
              (cbt_sumf (fun s : unit => abs (req_minus (mu s) (nu s)))) zero
              (req_refl cbt_inv_two) Hsum)
           (mult_zero cbt_inv_two)).
Defined.

(* Named instance, intrinsic branch: one-step collapse of the B2 world. *)
Theorem ubt_b2_one_step_collapse :
  forall mu nu : unit -> Real,
    req (cbt_sumf mu) one -> req (cbt_sumf nu) one ->
    req (cbt_tv (cbt_titer 1%nat mu) (cbt_titer 1%nat nu)) zero.
Proof.
  intros mu nu Hmu Hnu.
  apply ubt_tv_point_zero.
  - exact (ubt_titer_one_mass mu Hmu).
  - exact (ubt_titer_one_mass nu Hnu).
Defined.

(* Total variation of the single-point world vanishes at zero steps too, *)
(* read alongside the assembly-path verification role of the B2 module.  *)
Theorem ubt_b2_tv0_zero :
  forall mu nu : unit -> Real,
    req (cbt_sumf mu) one -> req (cbt_sumf nu) one ->
    req (cbt_tv mu nu) zero.
Proof.
  intros mu nu Hmu Hnu.
  apply ubt_tv_point_zero.
  - exact (ubt_mass_point mu Hmu).
  - exact (ubt_mass_point nu Hnu).
Defined.

(* Degenerate-end window: Set-level conjunction of the intrinsic zero-step *)
(* branch and the intrinsic one-step branch.                                *)
Theorem ubt_b2_window_degenerate :
  And (forall mu nu : unit -> Real,
         req (cbt_sumf mu) one -> req (cbt_sumf nu) one ->
         req (cbt_tv mu nu) zero)
      (forall mu nu : unit -> Real,
         req (cbt_sumf mu) one -> req (cbt_sumf nu) one ->
         req (cbt_tv (cbt_titer 1%nat mu) (cbt_titer 1%nat nu)) zero).
Proof.
  split.
  - exact ubt_b2_tv0_zero.
  - exact ubt_b2_one_step_collapse.
Defined.

(* ============================================================ *)
(* Section A: assumption audit (every lemma and theorem face of this piece) *)
(* ============================================================ *)

Print Assumptions ubt_row_sum_tt.
Print Assumptions ubt_kernel_pt.
Print Assumptions ubt_rows_eq.
Print Assumptions ubt_row_stoch.
Print Assumptions ubt_Klift_row.
Print Assumptions ubt_Klift_rows_eq.
Print Assumptions ubt_b2_m4_collapse_instance.
Print Assumptions ubt_sumf_of_point.
Print Assumptions ubt_mass_point.
Print Assumptions ubt_titer_one_tt.
Print Assumptions ubt_titer_one_mass.
Print Assumptions ubt_tv_point_zero.
Print Assumptions ubt_b2_one_step_collapse.
Print Assumptions ubt_b2_tv0_zero.
Print Assumptions ubt_b2_window_degenerate.
