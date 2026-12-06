(* ========================================================================= *)
(* Module   : abl9leaf_abl912                                                *)
(* Mission. Final audit face of the atan-difference A2 module: an assumption *)
(*   census of the 28 upstream conclusions (abl9b2_q_convex_rho through      *)
(*   abl9_atan_diff_formula), the contract lemma                             *)
(*   abl9_atan_diff_formula_contract restating abl9_atan_diff_formula under  *)
(*   its published name, and Recursive Extraction checks of abl9b2_tel and   *)
(*   abl9b2_gap_eps.                                                         *)
(* Dependencies. S02_CauchyComplete (Real, real_eq, real_lt, real_plus,      *)
(*   real_opp, real_const, QleT'), S03_QExp (real_abs), S11_TP3B5            *)
(*   (cauchy_real_arctan), abl9b_skeleton_30 (abl9b_wc, abl9b_dom_pos,       *)
(*   abl9b_w, abl9b_w_clamp_dom), abl9leaf_abl901 through abl9leaf_abl911    *)
(*   (the audited conclusions); Stdlib QArith, ZArith, Extraction.           *)
(* References. Final audit section of the source module                      *)
(*   abl9_atan_diff_a2_56 (L2365-2421); the abl9b assembly statement in      *)
(*   abl9b_skeleton_30; the abl9_atan_diff_formula statement in              *)
(*   abl9leaf_abl911.                                                        *)
(* Constructivity. The contract lemma is a transparent alias of              *)
(*   abl9_atan_diff_formula and ends Defined; its conclusion real_eq lives   *)
(*   in Set. Proofs are constructive; zero axioms, zero admits, no           *)
(*   classical extensions.                                                   *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <seat dir> ""       *)
(*   abl9leaf_abl912.v                                                       *)
(* ========================================================================= *)

Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S11_TP3B5.
Require Import abl9b_skeleton_30.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
Require Import abl9leaf_abl901.
Require Import abl9leaf_abl902.
Require Import abl9leaf_abl903.
Require Import abl9leaf_abl904.
Require Import abl9leaf_abl905.
Require Import abl9leaf_abl906.
Require Import abl9leaf_abl907.
Require Import abl9leaf_abl908.
Require Import abl9leaf_abl909.
Require Import abl9leaf_abl910.
Require Import abl9leaf_abl911.

(* ============================================================ *)
(* Section 1. Assumption census: one Print Assumptions for each  *)
(*   upstream conclusion audited by this leaf. Every command is  *)
(*   required to report Closed under the global context; the 28  *)
(*   conclusions here plus the contract lemma of Section 2 give  *)
(*   29 checks in total.                                         *)
(* ============================================================ *)
Print Assumptions abl9b2_q_convex_rho.
Print Assumptions abl9b2_qs_Z.
Print Assumptions abl9b2_wnode_bnd.
Print Assumptions abl9b2_winc_bnd.
Print Assumptions abl9_atan_diff_formula_skel.
Print Assumptions abl9b2_qs_nonneg.
Print Assumptions abl9b2_uk_bnd.
Print Assumptions abl9b2_uk_delta.
Print Assumptions abl9b2_wk_bnd.
Print Assumptions abl9b2_nz_of_pos.
Print Assumptions abl9b2_qle_transfer_l.
Print Assumptions abl9b2_wf_wd.
Print Assumptions abl9b2_arith_split.
Print Assumptions abl9b2_step_chain.
Print Assumptions abl9b2_at_zero.
Print Assumptions abl9b2_ap_zero.
Print Assumptions abl9b2_share.
Print Assumptions abl9b2_tel.
Print Assumptions abl9b2_totbnd_eq.
Print Assumptions abl9b2_gap_final.
Print Assumptions abl9b2_gap_eps.
Print Assumptions abl9b2_scaled_point_bnd.
Print Assumptions abl9b2_scaled_gap_conv.
Print Assumptions abl9b2_inpoint_formula.
Print Assumptions abl9b2_ws_dom_eq.
Print Assumptions abl9b2_quad_split.
Print Assumptions abl9b2_opp_split.
Print Assumptions abl9_atan_diff_formula.

(* ============================================================ *)
(* Section 2. Contract face, direct-name form: the statement is  *)
(*   exactly the abl9_atan_diff_formula interface, and the proof *)
(*   discharges it by that formula itself, ending Defined so the *)
(*   alias stays transparent. The parameterized variant          *)
(*   exact (abl9b_rehearse2_merge_check_61 abl9_atan_diff_formula) *)
(*   is checked in the merged pool; abl9b_rehearse2_merge_check_61 *)
(*   lives in that pool and is not imported here.                *)
(* ============================================================ *)
Lemma abl9_atan_diff_formula_contract :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof. exact abl9_atan_diff_formula. Defined.

Print Assumptions abl9_atan_diff_formula_contract.

(* ============================================================ *)
(* Section 3. Extraction checks on the two Q-topped conclusions  *)
(*   abl9b2_tel and abl9b2_gap_eps; their extracted code carries *)
(*   zero Obj.magic occurrences. Recursive Extraction of the     *)
(*   contract lemma itself is omitted: instantiating the And     *)
(*   component of the real_lt antecedent raises a prod           *)
(*   instantiation error in the extraction printer. The same     *)
(*   omission is recorded in abl9b_ext_chain_54 and              *)
(*   abl9b_rhs_chain_59; for the contract lemma the audit        *)
(*   criteria are the assumption census of Section 1 and the     *)
(*   transparency of Section 2.                                  *)
(* ============================================================ *)
Recursive Extraction abl9b2_tel.
Recursive Extraction abl9b2_gap_eps.
