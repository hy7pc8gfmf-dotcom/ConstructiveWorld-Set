(* ========================================================================= *)
(* Module   : abl9leaf_abl909                                                *)
(* Mission. Interior-point form of the A2 arctangent difference identity:    *)
(*   for a corridor pair x, h on the closed unit domain and a radius rho     *)
(*   with 0 < rho < 1 such that every coordinate satisfies |x_n| <= rho and  *)
(*   |x_n + h_n| <= rho, the main identity real_eq between the projected     *)
(*   arctangent difference arctan(x+h) - arctan(x) and the clamped-weight    *)
(*   arctan cauchy module over abl9b_wc holds with no residual tail.         *)
(* Dependencies. S01_BaseRing through S11_TP3B5 (frozen base chain),         *)
(*   abl_arctan_diff_19/20/45/41/47, abl9b_skeleton_30, abl9b_rho_chain_53,  *)
(*   abl9b_ext_chain_54, abl9b_rhs_chain_59, Stdlib QArith, Arith, List,     *)
(*   Bool, Setoid, Morphisms, Lia, Qminmax, GenericMinMax, Qfield, ZArith,   *)
(*   Extraction; earlier leaves abl9leaf_abl902 (interface skeleton          *)
(*   abl9_atan_diff_formula_skel) and abl9leaf_abl908 (scaled-pair uniform   *)
(*   convergence abl9b2_scaled_gap_conv).                                    *)
(* References. Source module abl9_atan_diff_a2_56.v, Section D statement     *)
(*   face (verbatim slice); the abl9b2_scaled_gap_conv certificate shape     *)
(*   matches the skeleton premise slot for slot.                             *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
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
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_diff_45.
Require Import abl_arctan_diff_41.
Require Import abl_arctan_diff_47.
Require Import abl9b_skeleton_30.
Require Import abl9b_rho_chain_53.
Require Import abl9b_ext_chain_54.
Require Import abl9b_rhs_chain_59.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.
Require Import abl9leaf_abl902.
Require Import abl9leaf_abl908.

(* Section 1: the interior-point main formula (source Section D). With the  *)
(* domain strengthened to the closed corridor |x_n| <= rho < 1 together     *)
(* with the endpoint bound |x_n + h_n| <= rho, the main identity real_eq    *)
(* closes outright: the uniform tail certificate demanded by the interface  *)
(* skeleton is produced directly by the scaled-pair convergence certificate *)
(* abl9b2_scaled_gap_conv instantiated at k := rho and tail witness         *)
(* N4 := 0, whose shape matches the skeleton premise slot for slot.         *)
Lemma abl9b2_inpoint_formula :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  forall (rho : Q), Qlt 0 rho -> Qlt rho 1 ->
  (forall n : nat, Qle (Qabs (projT1 x n)) rho) ->
  (forall n : nat, Qle (Qabs (projT1 x n + projT1 h n)) rho) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx h Hh4 Hxh rho Hr0 Hr1 Hxr Hxhr.
  apply (abl9_atan_diff_formula_skel x Hx h Hh4 Hxh).
  intros eps Heps.
  exact (abl9b2_scaled_gap_conv x h rho 0%nat Hx Hh4 Hxh Hr0 Hr1 Hxr Hxhr
           eps Heps).
Defined.
