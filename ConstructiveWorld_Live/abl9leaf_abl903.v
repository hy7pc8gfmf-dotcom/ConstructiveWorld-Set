(* ========================================================================= *)
(* Module   : abl9leaf_abl903                                                *)
(* Mission. Interior-corridor helpers and step-band definitions for the     *)
(*   rho-parameterized arctan difference closure: the step-index sum qs is  *)
(*   nonnegative; the uniform walk nodes u_K = u + qs K * (s * inv(N)) stay *)
(*   in the rho ball; the node increment stays within 1/4; the w-corridor  *)
(*   images (u_K - u) * inv(1 + u_K * u) stay within 1/3; positivity      *)
(*   yields rational nonzero; Qle transfers along Qeq; plus the drift band *)
(*   dwb, the step band stepbnd, the w image function wf with its equality *)
(*   well-definedness, and the abstract step-split identity arith_split.   *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (QltT, QleT', QeqT and  *)
(*   the bridge kit), S03_QExp (q_pow), S11_TP3B5 (b3_qmult_le_l,         *)
(*   b3rr_C2), abl_arctan_diff_20 (abl9_Qlt_transfer_r, *)
(*   abl9_Qabs_wd), abl_arctan_diff_41 (qs, abl9_qs_pos, abl9_qs_Z), and  *)
(*   abl9leaf_abl901 (rho-ball convexity and the w-node bound); Stdlib    *)
(*   QArith, ZArith, Lia.                                                  *)
(* References. Source module abl9_atan_diff_a2_56 Section C interior      *)
(*   corridor assembly; the step band regularizes the item 53 phistep     *)
(*   machine and the item 51 telescoping endpoint term.                   *)
(* Constructivity. Conclusions are carried by the Set-level QleT'/QeqT/  *)
(*   Empty_set faces; premises keep the scalar Qle/Qlt faces per the      *)
(*   family convention; proofs are constructive, ending Defined; zero     *)
(*   axioms, zero admits, no classical extensions.                        *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""            *)
(*   abl9leaf_abl903.v                                                    *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qfield.
From Stdlib Require Import ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_diff_41.
Require Import abl9leaf_abl901.

(* ============================================================ *)
(* Section 1: corridor helpers. The walk corridor fixes the      *)
(*   uniform partition of step size t = s / N with nodes         *)
(*   u_K = u + qs K * t, and the w image of each node is taken   *)
(*   at the reference point v = u. Step positivity grounds the   *)
(*   node bounds; the rho-ball convexity fact and the w-node    *)
(*   bound are supplied by abl9leaf_abl901.                      *)
(* ============================================================ *)

(* Section 1a: nonnegativity of the step-index sum. *)
Lemma abl9b2_qs_nonneg : forall k : nat, QleT' 0 (qs k).
Proof.
  induction k as [| m IH].
  - cbn [qs]. apply Qle_to_QleT'. apply Qle_refl.
  - cbn [qs]. apply (qleT'_plus_compat 0 (qs m) 0 1).
    + exact IH.
    + apply Qle_to_QleT'. unfold Qle. simpl. lia.
Defined.

(* Section 1b: monotonicity of the step-index sum (the abl9_qs_mono *)
(* slot of the source slice, restated locally against the local kit). *)
Lemma abl9b2_qs_mono : forall k N : nat, (k <= N)%nat -> QleT' (qs k) (qs N).
Proof.
  intros k N. revert N.
  induction k as [| j IHj]; intros N Hk.
  - destruct N as [| m].
    + apply Qle_to_QleT'. cbn [qs]. apply Qle_refl.
    + cbn [qs]. apply (qleT'_plus_compat 0 (qs m) 0 1).
      * apply abl9b2_qs_nonneg.
      * apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - destruct N as [| m].
    + destruct (Nat.nle_succ_0 j Hk).
    + cbn [qs]. apply (qleT'_plus_compat (qs j) (qs m) 1 1).
      * apply IHj. exact (proj2 (Nat.succ_le_mono j m) Hk).
      * apply Qle_to_QleT'. apply Qle_refl.
Defined.

(* Section 1c: the walk node stays in the rho ball (the A1 convexity *)
(* fact instantiated at lam := qs K * inv(N)). *)
Lemma abl9b2_uk_bnd : forall (rho u s : Q) (N K : nat),
  (1 <= N)%nat -> (K <= N)%nat ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho ->
  QleT' (Qabs (u + qs K * (s * Qinv (Z.of_nat N # 1)))) rho.
Proof.
  intros rho u s N K HN HKN Hu Hus.
  assert (HNzT : QltT 0 (Z.of_nat N # 1)).
  { apply (abl9_Qlt_transfer_r 0 (qs N) (Z.of_nat N # 1)).
    - apply qeqT_imp_qeq. apply abl9_qs_Z.
    - apply QltT_to_Qlt. apply abl9_qs_pos. apply NatLe_lift. exact HN. }
  assert (Hinv0 : Qle 0 (Qinv (Z.of_nat N # 1))).
  { apply Qinv_le_0_compat. apply Qlt_le_weak. apply QltT_to_Qlt. exact HNzT. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (u + qs K * (s * Qinv (Z.of_nat N # 1))))
                   (Qabs ((1 - qs K * Qinv (Z.of_nat N # 1)) * u
                          + qs K * Qinv (Z.of_nat N # 1) * (u + s))) rho).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. ring.
  - apply QleT'_to_Qle.
    apply (abl9b2_q_convex_rho (qs K * Qinv (Z.of_nat N # 1)) u (u + s) rho).
    + apply Qmult_le_0_compat.
      * apply QleT'_to_Qle. exact (abl9b2_qs_nonneg K).
      * exact Hinv0.
    + apply (Qle_trans (qs K * Qinv (Z.of_nat N # 1))
                       (Qinv (Z.of_nat N # 1) * qs N) 1).
      * apply (Qle_trans (qs K * Qinv (Z.of_nat N # 1))
                         (Qinv (Z.of_nat N # 1) * qs K)
                         (Qinv (Z.of_nat N # 1) * qs N)).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
        -- apply QleT'_to_Qle.
           apply (b3_qmult_le_l (qs K) (qs N) (Qinv (Z.of_nat N # 1))).
           ++ exact Hinv0.
           ++ apply QleT'_to_Qle. exact (abl9b2_qs_mono K N HKN).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
        rewrite (Qmult_comm (Qinv (Z.of_nat N # 1))).
        rewrite (Qmult_inv_r (Z.of_nat N # 1)).
        -- ring.
        -- intro Hz. apply (Qlt_not_le 0 (Z.of_nat N # 1)).
           ++ apply QltT_to_Qlt. exact HNzT.
           ++ rewrite Hz. apply Qle_refl.
    + exact Hu.
    + exact Hus.
Defined.

(* Section 1d: the node increment stays within 1/4. *)
Lemma abl9b2_uk_delta : forall (u s : Q) (N K : nat),
  (1 <= N)%nat -> (K <= N)%nat -> Qle (Qabs s) (1 # 4) ->
  QleT' (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1))) - u)) (1 # 4).
Proof.
  intros u s N K HN HKN Hs.
  assert (HNzT : QltT 0 (Z.of_nat N # 1)).
  { apply (abl9_Qlt_transfer_r 0 (qs N) (Z.of_nat N # 1)).
    - apply qeqT_imp_qeq. apply abl9_qs_Z.
    - apply QltT_to_Qlt. apply abl9_qs_pos. apply NatLe_lift. exact HN. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1))) - u))
                   (Qabs (qs K * (s * Qinv (Z.of_nat N # 1)))) (1 # 4)).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. ring.
  - apply (Qle_trans (Qabs (qs K * (s * Qinv (Z.of_nat N # 1))))
                     (qs N * (Qabs s * Qinv (Z.of_nat N # 1))) (1 # 4)).
    + apply (Qle_trans (Qabs (qs K * (s * Qinv (Z.of_nat N # 1))))
                       (qs K * Qabs (s * Qinv (Z.of_nat N # 1)))
                       (qs N * (Qabs s * Qinv (Z.of_nat N # 1)))).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
        rewrite Qabs_Qmult.
        rewrite (Qabs_pos (qs K) (QleT'_to_Qle _ _ (abl9b2_qs_nonneg K))).
        ring.
      * apply (Qle_trans (qs K * Qabs (s * Qinv (Z.of_nat N # 1)))
                         (Qabs (s * Qinv (Z.of_nat N # 1)) * qs N)
                         (qs N * (Qabs s * Qinv (Z.of_nat N # 1)))).
        -- apply (Qle_trans (qs K * Qabs (s * Qinv (Z.of_nat N # 1)))
                            (Qabs (s * Qinv (Z.of_nat N # 1)) * qs K)
                            (Qabs (s * Qinv (Z.of_nat N # 1)) * qs N)).
           ++ apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
           ring.
           ++ apply QleT'_to_Qle.
           apply (b3_qmult_le_l (qs K) (qs N)
                        (Qabs (s * Qinv (Z.of_nat N # 1)))).
              ** apply Qabs_nonneg.
              ** apply QleT'_to_Qle. exact (abl9b2_qs_mono K N HKN).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
           rewrite Qabs_Qmult.
           rewrite (Qabs_pos (Qinv (Z.of_nat N # 1))
                      (Qlt_le_weak 0 (Qinv (Z.of_nat N # 1))
                         (Qinv_lt_0_compat (Z.of_nat N # 1)
                            (QltT_to_Qlt _ _ HNzT)))).
           ring.
    + apply (Qle_trans (qs N * (Qabs s * Qinv (Z.of_nat N # 1)))
                       (Qabs s) (1 # 4)).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (abl9_qs_Z N)).
        rewrite Qmult_assoc.
        rewrite (Qmult_comm (Z.of_nat N # 1) (Qabs s)).
        rewrite <- Qmult_assoc.
        rewrite (Qmult_inv_r (Z.of_nat N # 1)).
        -- ring.
        -- intro Hz. apply (Qlt_not_le 0 (Z.of_nat N # 1)).
           ++ apply QltT_to_Qlt. exact HNzT.
           ++ rewrite Hz. apply Qle_refl.
      * exact Hs.
Defined.

(* Section 1e: the w-corridor image stays within 1/3; the A3 w-node *)
(* bound applies verbatim at the node pair (u_K, u). *)
Lemma abl9b2_wk_bnd : forall (rho u s : Q) (N K : nat),
  (1 <= N)%nat -> (K <= N)%nat ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho -> Qlt rho 1 ->
  Qle (Qabs s) (1 # 4) ->
  QleT' (Qabs ((u + qs K * (s * Qinv (Z.of_nat N # 1)) - u)
             * Qinv (1 + (u + qs K * (s * Qinv (Z.of_nat N # 1))) * u)))
      (1 # 3).
Proof.
  intros rho u s N K HN HKN Hu Hus Hr1 Hs.
  apply (abl9b2_wnode_bnd (u + qs K * (s * Qinv (Z.of_nat N # 1))) u).
  - apply (Qle_trans (Qabs (u + qs K * (s * Qinv (Z.of_nat N # 1)))) rho 1).
    + apply QleT'_to_Qle. apply (abl9b2_uk_bnd rho u s N K HN HKN Hu Hus).
    + exact (Qlt_le_weak rho 1 Hr1).
  - exact (Qle_trans (Qabs u) rho 1 Hu (Qlt_le_weak rho 1 Hr1)).
  - apply QleT'_to_Qle. apply (abl9b2_uk_delta u s N K HN HKN Hs).
Defined.

(* Section 1f: positivity yields rational nonzero, carried as the *)
(* Set-level Empty_set elimination face of the negation. *)
Lemma abl9b2_nz_of_pos : forall X : Q, Qlt 0 X -> X == 0 -> Empty_set.
Proof.
  intros X Hq H0.
  assert (Hf : False).
  { apply (Qlt_not_le 0 X).
    - exact Hq.
    - rewrite H0. apply Qle_refl. }
  destruct Hf.
Defined.

(* Section 1g: Qle transfer along Qeq. *)
Lemma abl9b2_qle_transfer_l : forall a b c : Q, a == b -> Qle b c -> QleT' a c.
Proof.
  intros a b c Hab Hbc. apply Qle_to_QleT'.
  apply (Qle_trans a b c).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hab.
  - exact Hbc.
Defined.

(* ============================================================ *)
(* Section 2: step-band definitions. dwb is the per-step drift  *)
(* bound 2|t| / (1 - rho)^2; stepbnd is the regularized band B  *)
(* assembled from the item 53 phistep machine with rw := 1/3;   *)
(* wf is the w-corridor image function.                          *)
(* ============================================================ *)
Definition abl9b2_dwb (rho t : Q) : Q :=
  2 * Qabs t * Qinv ((1 - rho) * (1 - rho)).

Definition abl9b2_stepbnd (rho t : Q) (n0 : nat) : Q :=
  b3rr_C2 ((1 # 2) * (1 + rho)) * (Qabs t * Qabs t)
  + Qabs t * q_pow rho (2 * Nat.succ n0)
  + b3rr_C2 ((1 # 2) * (1 + (1 # 3))) * (abl9b2_dwb rho t * abl9b2_dwb rho t)
  + abl9b2_dwb rho t * q_pow (1 # 3) (2 * Nat.succ n0)
  + Qinv (1 - rho) * (Qabs t * Qabs t).

Definition abl9b2_wf (u v : Q) : Q := (u - v) * Qinv (1 + u * v).

(* Section 2a: the w image respects Qeq in its first argument. *)
Lemma abl9b2_wf_wd : forall u1 u2 v : Q,
  u1 == u2 -> QeqT (abl9b2_wf u1 v) (abl9b2_wf u2 v).
Proof.
  intros u1 u2 v Hab. apply qeq_imp_qeqT. unfold abl9b2_wf.
  rewrite Hab. reflexivity.
Defined.

(* Section 2b: the step-split identity (abstract variable form, so *)
(* that ring never has to see through composite atomic shapes). *)
Lemma abl9b2_arith_split : forall pa pk pu pw1 pw0 : Q,
  QeqT (pa - pu - pw1)
       ((pa - pk - (pw1 - pw0)) + (pk - pu - pw0)).
Proof.
  intros pa pk pu pw1 pw0. apply qeq_imp_qeqT. ring.
Defined.
