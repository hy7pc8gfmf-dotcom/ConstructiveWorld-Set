(* ========================================================================= *)
(* Module   : LW3GenFill                                                     *)
(* Mission. general-rank fill of the joint bearing form lw381_joint_target:  *)
(*   the weighted total of the factorial-reciprocal scaled family at source  *)
(*   p, depth N and rank m decomposes into the unscaled growth B(p,N) times  *)
(*   the rank-m factorial reciprocal; the threshold B(p,N) < q_fact m (a     *)
(*   QltT datum) reverses the weighted total strictly below one, the         *)
(*   functional value follows on both faces, and the certified instances     *)
(*   p381 at depths 1 and 0 specialize the general fill.                     *)
(* Dependencies. S01_BaseRing (Id/And/NatLe), S02_CauchyComplete (QltT/QeqT/ *)
(*   QleT' faces and bridges), S03_QExp, LW0QPoly, LW1ZPoly, LW2Hermite      *)
(*   (lw2_qsum0 family), LW2IntegMachine, LW0FactGrowth (q_fact),            *)
(*   LW2UpperBound (lw2u_qleT'_eq bridges), LW2NivenInt, LW3ETranscendental  *)
(*   (lw3_fbuild/deg/nodecount, lw3_Qabs_congr), LW3DualBridge (lw387),      *)
(*   LW3JointFill (lw384_pt_le_nodewsum), LW3VarTSumBound                    *)
(*   (lw384_lambda_upper_nodes_vt), LW3FamScale (lw381 faces, required       *)
(*   last); Stdlib QArith, ZArith, Arith, List, Lia, QArith_base, QArith.Qabs. *)
(* References. NsepBudgetVerify.v (grounding layout: fielded header, Require *)
(*   style, tail assumption audit); S01_BaseRing (Id/NatLe carrier faces);   *)
(*   LW0LeibWindow (decidable-bridge family precedent).                      *)
(* Constructivity. every statement face is Set-sorted: predicate positions   *)
(*   carry the decidable faces QltT/QeqT/QleT'/NatLe, node-grid bounds carry *)
(*   NatLe, value pins the Qeq_bool match form; zero Prop statements, zero   *)
(*   Qed - every face ends Defined, transparent for extraction; Prop         *)
(*   derivations stay inside proof bodies; zero axioms/admits; vm_compute    *)
(*   confined to the two instance pins; extraction union p381 m381 n1_381    *)
(*   n0_381.                                                                 *)
(* Build. rocq c -native-compiler no -q -Q <live tree root> '' LW3GenFill.v  *)
(*   (single shot, this directory as workdir).                               *)
(* ========================================================================= *)
From Stdlib Require Import QArith Lia Arith ZArith List.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import QArith_base.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW0QPoly.
Require Import LW1ZPoly.
Require Import LW2Hermite.
Require Import LW2IntegMachine.
Require Import LW0FactGrowth.
Require Import LW2UpperBound.
Require Import LW2NivenInt.
Require Import LW3ETranscendental.
Require Import LW3DualBridge.
Require Import LW3JointFill.
Require Import LW3VarTSumBound.
Require Import LW3FamScale.
(* LW1ZPoly opens Z_scope at file level and the open leaks through the      *)
(* Require chain, so the bare product default lands on Z.mul; reopen the    *)
(* rational scope for this file.  Every nat/Z arithmetic occurrence in      *)
(* this file carries an explicit scope annotation, so no reading changes.   *)
Local Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Section 1.  Scalar linearity of the per-node full sum.              *)
(* ------------------------------------------------------------------ *)

(* The scalar recursion preserves the length of a polynomial: the build    *)
(* copies one entry per step, so the two lengths advance together.         *)
Lemma lw391_length_scalar : forall (a : Q) (f : QPoly),
  Id (length (qpoly_scalar a f)) (length f).
Proof.
  intros a f. induction f as [| b f IH].
  - exact id_refl.
  - cbn [qpoly_scalar length]. exact (id_cong (fun n => Datatypes.S n) IH).
Defined.

(* The factorial rank is strictly positive, so the scale constant is       *)
(* strictly positive as well.                                              *)
Lemma lw391_qfact_pos : forall (m : nat), QltT (0#1)%Q (q_fact m).
Proof.
  intro m. apply (qltT_leT'_ltT (0#1)%Q (1#1)%Q (q_fact m)).
  - apply qltT_0_1.
  - apply lw0_q_fact_ge_one.
Defined.

(* The per-node full sum is linear in the scalar, in absolute-value form:  *)
(* differentiating passes through the scalar at every order, and the       *)
(* absolute value of a product splits into the product of absolute values. *)
Lemma lw391_nodewsum_scalar : forall (a : Q) (f : QPoly) (j : nat),
  QeqT (lw381_nodewsum (qpoly_scalar a f) j) (Qabs a * lw381_nodewsum f j)%Q.
Proof.
  intros a f j. apply (qeq_imp_qeqT _ _).
  unfold lw381_nodewsum.
  rewrite (id_eq_SI _ _ _ (lw391_length_scalar a f)).
  rewrite <- (qeqT_imp_qeq _ _ (lw2_qsum0_scale (length f)
    (fun k => Qabs (qpoly_eval (qpoly_deriv_iter k f) (lw2_node j))) (Qabs a))).
  assert (Hpt : forall k : nat,
            Qabs (qpoly_eval (qpoly_deriv_iter k (qpoly_scalar a f)) (lw2_node j)) ==
            (Qabs a * Qabs (qpoly_eval (qpoly_deriv_iter k f) (lw2_node j)))%Q).
  { intro k. rewrite lw387_deriv_iter_eval_scalar. rewrite Qabs_Qmult. reflexivity. }
  rewrite (qeqT_imp_qeq _ _ (lw2_qsum0_ext (length f)
    (fun k => Qabs (qpoly_eval (qpoly_deriv_iter k (qpoly_scalar a f)) (lw2_node j)))
    (fun k => (Qabs a * Qabs (qpoly_eval (qpoly_deriv_iter k f) (lw2_node j)))%Q)
    (fun k _ => qeq_imp_qeqT _ _ (Hpt k)))).
  reflexivity.
Defined.

(* The node-summed form of the same linearity: summing the per-node full   *)
(* sums of the scaled family yields the scale constant times the sum over  *)
(* the unscaled family.                                                    *)
Lemma lw391_nodewsum_sum_scalar : forall (a : Q) (f : QPoly) (n : nat),
  QeqT (lw2_qsum0 (fun j => lw381_nodewsum (qpoly_scalar a f) j) n)
       (Qabs a * lw2_qsum0 (fun j => lw381_nodewsum f j) n)%Q.
Proof.
  intros a f n. apply (qeq_imp_qeqT _ _).
  rewrite <- (qeqT_imp_qeq _ _ (lw2_qsum0_scale n (fun j => lw381_nodewsum f j) (Qabs a))).
  rewrite (qeqT_imp_qeq _ _ (lw2_qsum0_ext n
    (fun j => lw381_nodewsum (qpoly_scalar a f) j)
    (fun j => (Qabs a * lw381_nodewsum f j)%Q)
    (fun k _ => lw391_nodewsum_scalar a f k))).
  reflexivity.
Defined.

(* ------------------------------------------------------------------ *)
(* Section 2.  The weighted total of the scaled family decomposes into  *)
(* the unscaled growth quantity times the factorial reciprocal.         *)
(* ------------------------------------------------------------------ *)

(* The growth quantity of the family at p and N: the order count of the    *)
(* unscaled build times the node-summed bound over the node grid.          *)
Definition lw391_wsum_unscaled (p : zpoly) (N : nat) : Q :=
  lw0_q_of_nat (length (lw3_fbuild p (lw3_deg p) N)) *
  lw2_qsum0 (fun j => lw381_nodewsum (lw3_fbuild p (lw3_deg p) N) j)
            (Datatypes.S (Datatypes.S (lw3_nodecount p N))).

(* Decomposition: weighting the per-node full sums of the scaled family    *)
(* equals the growth quantity times the factorial reciprocal.              *)
Lemma lw391_wsum_scaled_decomp : forall (p : zpoly) (N m : nat),
  QeqT (lw381_wsum p N m (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j))
       (lw391_wsum_unscaled p N * lw381_scale_const m)%Q.
Proof.
  intros p N m. apply (qeq_imp_qeqT _ _).
  unfold lw381_wsum, lw391_wsum_unscaled, lw381_fbuild_scaled. cbv beta.
  rewrite (id_eq_SI _ _ _ (lw391_length_scalar (lw381_scale_const m)
             (lw3_fbuild p (lw3_deg p) N))).
  rewrite (qeqT_imp_qeq _ _ (lw391_nodewsum_sum_scalar (lw381_scale_const m)
             (lw3_fbuild p (lw3_deg p) N)
             (Datatypes.S (Datatypes.S (lw3_nodecount p N))))).
  assert (Hab : Qabs (lw381_scale_const m) == lw381_scale_const m).
  { unfold lw381_scale_const. apply Qabs_pos.
    apply Qlt_le_weak. apply Qinv_lt_0_compat.
    exact (QltT_to_Qlt _ _ (lw391_qfact_pos m)). }
  rewrite Hab. ring.
Defined.

(* Conditional strict reversal of the weighted total: once the growth      *)
(* quantity falls below the rank-m factorial, the weighted total of the    *)
(* scaled family falls below one.                                          *)
Theorem lw391_wsum_lt1_cond : forall (p : zpoly) (N m : nat),
  QltT (lw391_wsum_unscaled p N) (q_fact m) ->
  QltT (lw381_wsum p N m (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j))
       (1#1)%Q.
Proof.
  intros p N m Hcond.
  assert (Hpos : Qlt (0#1)%Q (q_fact m))
    by exact (QltT_to_Qlt _ _ (lw391_qfact_pos m)).
  apply Qlt_to_QltT.
  rewrite (qeqT_imp_qeq _ _ (lw391_wsum_scaled_decomp p N m)).
  assert (Hinv : q_fact m * lw381_scale_const m == (1#1)%Q).
  { unfold lw381_scale_const. apply Qmult_inv_r. intro Heq. symmetry in Heq.
    exact (Qlt_not_eq (0#1)%Q (q_fact m) Hpos Heq). }
  rewrite <- Hinv.
  apply (Qmult_lt_compat_r (lw391_wsum_unscaled p N) (q_fact m) (lw381_scale_const m)).
  - unfold lw381_scale_const. apply Qinv_lt_0_compat. exact Hpos.
  - exact (QltT_to_Qlt _ _ Hcond).
Defined.

(* ------------------------------------------------------------------ *)
(* Section 3.  The general-p fill of the joint target.                 *)
(* ------------------------------------------------------------------ *)

(* The per-node bound premise in general form: any family dominating the   *)
(* per-node full sums of the scaled build covers every derivative value at *)
(* every node (the absorption route, rank-general).  The node-grid bounds  *)
(* carry the decidable NatLe face, matching the bearing form.              *)
Lemma lw391_pnode_fam_gen : forall (p : zpoly) (N m : nat) (Ef : nat -> Q),
  (forall (j : nat), NatLe j (Datatypes.S (lw3_nodecount p N)) ->
     QleT' (lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j) (Ef j)) ->
  lw381_pnode_fam p N m Ef.
Proof.
  intros p N m Ef H. unfold lw381_pnode_fam. intros j k Hj Hk.
  apply (qleT'_trans _ (lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j)).
  - apply (lw384_pt_le_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j k
             (NatLe_drop (Datatypes.S k)
                (length (lw381_fbuild_scaled p (lw3_deg p) N m)) Hk)).
  - apply H. exact Hj.
Defined.

(* The general-p fill: the joint target holds at every source polynomial   *)
(* and every rank, conditional on the growth quantity staying below the    *)
(* factorial of the chosen rank.                                           *)
Theorem lw391_joint_gen : forall (p : zpoly) (N m : nat),
  QltT (lw391_wsum_unscaled p N) (q_fact m) ->
  lw381_joint_target p N m.
Proof.
  intros p N m Hcond.
  exists (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j).
  split.
  - intros j k Hj Hk.
    exact (lw384_pt_le_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j k
             (NatLe_drop (Datatypes.S k)
                (length (lw381_fbuild_scaled p (lw3_deg p) N m)) Hk)).
  - exact (lw391_wsum_lt1_cond p N m Hcond).
Defined.

(* ------------------------------------------------------------------ *)
(* Section 4.  The functional-value face: upper bounds and the         *)
(* conditional strict reversal.                                        *)
(* ------------------------------------------------------------------ *)

(* The functional value of the scaled family is covered by its weighted    *)
(* total at every source polynomial, rank and scale.                       *)
Corollary lw391_lambda_upper_scaled : forall (p : zpoly) (N m : nat),
  QleT' (Qabs (lw2_lambda (lw3_nodecount p N) (lw381_fbuild_scaled p (lw3_deg p) N m)))
        (lw381_wsum p N m (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j)).
Proof.
  intros p N m. unfold lw381_wsum. cbv beta.
  apply (lw384_lambda_upper_nodes_vt (lw3_nodecount p N)
          (lw381_fbuild_scaled p (lw3_deg p) N m)
          (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j)).
  intros j k Hj Hk. apply (lw384_pt_le_nodewsum _ j k Hk).
Defined.

(* Conditional strict reversal on the functional-value face: under the     *)
(* same rank threshold, the absolute functional value of the scaled family *)
(* falls below one.                                                        *)
Corollary lw391_lambda_lt1_cond : forall (p : zpoly) (N m : nat),
  QltT (lw391_wsum_unscaled p N) (q_fact m) ->
  QltT (Qabs (lw2_lambda (lw3_nodecount p N) (lw381_fbuild_scaled p (lw3_deg p) N m)))
       (1#1)%Q.
Proof.
  intros p N m Hcond. apply Qlt_to_QltT.
  apply (Qle_lt_trans _
          (lw381_wsum p N m (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N m) j))).
  - apply QleT'_to_Qle. apply lw391_lambda_upper_scaled.
  - apply QltT_to_Qlt. apply lw391_wsum_lt1_cond. exact Hcond.
Defined.

(* The unscaled functional value is covered by the growth quantity itself, *)
(* unconditionally in the rank: the scaled value at rank zero carries the  *)
(* unscaled family back, and the factorial reciprocal is one there.        *)
Corollary lw391_lambda_upper_unscaled : forall (p : zpoly) (N : nat),
  QleT' (Qabs (lw2_lambda (lw3_nodecount p N) (lw3_fbuild p (lw3_deg p) N)))
        (lw391_wsum_unscaled p N).
Proof.
  intros p N.
  assert (Hq0 : q_fact 0 == (1#1)%Q) by reflexivity.
  assert (Hlu : lw2_lambda (lw3_nodecount p N) (lw3_fbuild p (lw3_deg p) N) ==
                lw2_lambda (lw3_nodecount p N)
                           (lw381_fbuild_scaled p (lw3_deg p) N 0)).
  { rewrite <- (lw387_bridge_scaled_gen p (lw3_deg p) N 0 (lw3_nodecount p N)).
    rewrite Hq0. apply Qmult_1_l. }
  assert (Hmid : lw381_wsum p N 0
           (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N 0) j) ==
                 (lw391_wsum_unscaled p N)).
  { rewrite (qeqT_imp_qeq _ _ (lw391_wsum_scaled_decomp p N 0)).
    assert (Hs0 : lw381_scale_const 0 == (1#1)%Q) by reflexivity.
    rewrite Hs0. apply Qmult_1_r. }
  assert (Hstep1 : QleT' (Qabs (lw2_lambda (lw3_nodecount p N)
                            (lw3_fbuild p (lw3_deg p) N)))
                    (lw381_wsum p N 0
                      (fun j => lw381_nodewsum (lw381_fbuild_scaled p (lw3_deg p) N 0) j))).
  { apply (lw2u_qleT'_eq_l _ (Qabs (lw2_lambda (lw3_nodecount p N)
              (lw381_fbuild_scaled p (lw3_deg p) N 0)))).
    - apply (lw391_lambda_upper_scaled p N 0).
    - exact (qeqT_imp_qeq _ _ (lw3_Qabs_congr _ _ Hlu)). }
  exact (lw2u_qleT'_eq_r _ _ _ Hstep1 Hmid).
Defined.

(* ------------------------------------------------------------------ *)
(* Section 5.  Instance pins and specializations at the two certified   *)
(* scales.                                                             *)
(* ------------------------------------------------------------------ *)

(* Growth quantity at depth one equals 2452: the per-node full sums of the *)
(* unscaled build sum to 613 and the order count is 4.                     *)
Definition lw391_cond_val1 :
  match Qeq_bool (lw391_wsum_unscaled p381 N1_381) (2452 # 1)%Q with
  | true => unit
  | false => Empty_set
  end := tt.

(* Growth quantity at depth zero equals 102.                               *)
Definition lw391_cond_val0 :
  match Qeq_bool (lw391_wsum_unscaled p381 N0_381) (102 # 1)%Q with
  | true => unit
  | false => Empty_set
  end := tt.

(* The general fill specializes to the certified instance at depth one.    *)
Corollary lw391_anchor_fill1 : lw381_joint_target p381 N1_381 m381.
Proof. apply (lw391_joint_gen p381 N1_381 m381). vm_compute. constructor. Defined.

(* The general fill specializes to the certified instance at depth zero.   *)
Corollary lw391_anchor_fill0 : lw381_joint_target p381 N0_381 m381.
Proof. apply (lw391_joint_gen p381 N0_381 m381). vm_compute. constructor. Defined.

Print Assumptions lw391_length_scalar.
Print Assumptions lw391_qfact_pos.
Print Assumptions lw391_nodewsum_scalar.
Print Assumptions lw391_nodewsum_sum_scalar.
Print Assumptions lw391_wsum_unscaled.
Print Assumptions lw391_wsum_scaled_decomp.
Print Assumptions lw391_wsum_lt1_cond.
Print Assumptions lw391_pnode_fam_gen.
Print Assumptions lw391_joint_gen.
Print Assumptions lw391_lambda_upper_scaled.
Print Assumptions lw391_lambda_lt1_cond.
Print Assumptions lw391_lambda_upper_unscaled.
Print Assumptions lw391_cond_val1.
Print Assumptions lw391_cond_val0.
Print Assumptions lw391_anchor_fill1.
Print Assumptions lw391_anchor_fill0.

From Stdlib Require Import Extraction.
Separate Extraction p381 m381 n1_381 n0_381.
