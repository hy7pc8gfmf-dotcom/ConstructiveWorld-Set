(* ========================================================================= *)
(* Module   : abl9leaf_abl902                                                *)
(* Mission. Section B of the A2 arctan difference identity: the pointwise    *)
(*   Q-projection difference term abl9_atan_diff_gap_pt on the closed        *)
(*   domain |x| <= 1, and the interface skeleton theorem                     *)
(*   abl9_atan_diff_formula_skel turning a uniform tail certificate (for     *)
(*   every eps > 0 some N bounds the projected gap for all n >= N) into      *)
(*   real_eq between the projected arctan difference and the clamped-weight  *)
(*   arctan cauchy module over abl9b_wc.                                     *)
(* Dependencies. S01_BaseRing through S11_TP3B5 (frozen base chain),         *)
(*   abl_arctan_diff_20, abl9b_skeleton_30; Stdlib QArith, Arith, List,      *)
(*   Bool, Setoid, Morphisms, Lia, Qminmax, GenericMinMax, Qfield,           *)
(*   ZArith, Extraction.                                                     *)
(* References. abl9_atan_diff_a2_56.v Section B statement face (verbatim);   *)
(*   abl9b_skeleton_30 Hdiff slot baseline for the quantifier order.         *)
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
Require Import abl_arctan_diff_20.
Require Import abl9b_skeleton_30.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.

(* Section 1: A2 main formula Q-projection gap term and the closed-domain  *)
(* interface skeleton. Quantifier order follows the Hdiff slot baseline of *)
(* abl9b_skeleton_30: x Hx first, then h Hh4 Hxh. The three domain         *)
(* hypotheses keep their source wording; the Hd proof term is exactly      *)
(* abl9b_dom_pos x h Hx Hh4, since real_inv_pos matches on that proof      *)
(* term and any equivalent-term substitution would break conversion.       *)

(* B1: pointwise Q-projection difference term of the A2 main formula on    *)
(* the closed-domain |x| <= 1 statement face; this carries the level-2     *)
(* closure certificate and is slot-for-slot isomorphic to the expanded     *)
(* shape of real_eq (the four slots eps / N / n >= N / QltT).              *)
Definition abl9_atan_diff_gap_pt (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (n : nat) : Q :=
  arctan_partial n (projT1 (real_plus x h) n)
  - arctan_partial n (projT1 x n)
  - arctan_partial n (projT1 (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4)) n).

(* B2: closed-domain interface skeleton with the level-2 extension closure *)
(* certificate (per-eps tail bounds) stated explicitly in an argument      *)
(* position of the theorem; translating the certificate slot by slot gives *)
(* the main formula real_eq (link proof: projection chain real_plus_proj / *)
(* real_opp_proj / arctan_real_proj bridged by qeqT_imp_qeq and closed     *)
(* under Qabs_wd over Qeq, feeding abl9_QltT_transfer_l).                  *)
Lemma abl9_atan_diff_formula_skel :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall n : nat, NatLe N n ->
       QltT (Qabs (abl9_atan_diff_gap_pt x h Hx Hh4 Hxh n)) eps)) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx h Hh4 Hxh Hconv eps Heps.
  unfold real_eq.
  destruct (Hconv eps Heps) as [N HN].
  exists N. intros n Hn.
  apply (abl9_QltT_transfer_l
     (Qabs (projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                      (real_opp (cauchy_real_arctan x Hx))) n
            - projT1 (cauchy_real_arctan
                        (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
                        (abl9b_w_clamp_dom
                           (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))) n))
     (Qabs (abl9_atan_diff_gap_pt x h Hx Hh4 Hxh n)) eps).
  - apply Qabs_wd.
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (cauchy_real_arctan (real_plus x h) Hxh)
                  (real_opp (cauchy_real_arctan x Hx)) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (real_plus x h) Hxh n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (cauchy_real_arctan x Hx) n)).
    rewrite (qeqT_imp_qeq _ _ (arctan_real_proj x Hx n)).
    rewrite (qeqT_imp_qeq _ _
               (arctan_real_proj
                  (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
                  (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))) n)).
    unfold abl9_atan_diff_gap_pt. ring.
  - exact (HN n Hn).
Defined.

Print Assumptions abl9_atan_diff_gap_pt.
Print Assumptions abl9_atan_diff_formula_skel.
