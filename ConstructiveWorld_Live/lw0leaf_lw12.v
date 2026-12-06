(* ========================================================================= *)
(* Module   : lw0leaf_lw12                                                   *)
(* Mission. Adjacent-difference lower bound for the W band slot sequence at  *)
(*   its first two indices: under 0 <= b, 0 < q <= 10/3 and 2 <= n the ratio *)
(*   bound on lw0_Wb yields                                                  *)
(*   (2/27) * lw0_Wb b q n 0 <= lw0_Wb b q n 0 - lw0_Wb b q n 1,             *)
(*   so one step loses at most the factor 25/27. Alongside this, comparison  *)
(*   lemmas for division and multiplication on Q: equal denominators give    *)
(*   equal quotients; positive denominators reduce quotient comparison to    *)
(*   cross multiplication and preserve nonnegativity; multiplication is      *)
(*   monotone in each argument on the nonnegative quadrant.                  *)
(* Dependencies. LW0PiIrrational (lw0_Wb, lw0_Wb_ratio_bound, lw0_QltT_le);  *)
(*   S02_CauchyComplete (QltT, QleT', Qle_to_QleT', QleT'_to_Qle);           *)
(*   S01_BaseRing, S03_QExp, S10_KVQuantTrig, PiEnvelope,                    *)
(*   UpReqIrrationalCriterion, UpReqAltSumPos, LW2TrigBridge,                *)
(*   LW0MLicBridge; Stdlib QArith, Qabs, Qminmax, Lia, ZArith, Lqa.          *)
(* References. The pair separation module LW0LeibSeparation.v, source lines  *)
(*   4027-4113; the ratio bound 25/27 form of lw0_Wb_ratio_bound.            *)
(* Constructivity. Comparison conclusions are carried by the Set faces       *)
(*   QleT'/QltT and end Defined; the pure comparison lemmas on Qeq, Qle and  *)
(*   Qlt keep their logical faces and end Qed; proofs are constructive,      *)
(*   zero axioms, zero admits, no classical extensions.                      *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" -Q <leaf dir> "" *)
(*   lw0leaf_lw12.v                                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.

(* ============================================================ *)
(* Section 1. Scope.                                                        *)
(*                                                                          *)
(* Three families of comparison facts used by the W band separation         *)
(* argument:                                                                *)
(*   a  leibsep_Wb01_diff_lower: adjacent-difference lower bound for the    *)
(*      W band at the first two indices. The ratio bound gives              *)
(*      lw0_Wb b q n 1 <= (25/27) * lw0_Wb b q n 0 whenever 0 <= b,         *)
(*      0 < q <= 10/3 and 2 <= n, so the step from index 0 to index 1       *)
(*      retains at least the factor 2/27 of the opening value.              *)
(*   b  lw62_qdiv_den_id, lw62_qdiv_le, lw62_qdiv_nonneg: division on Q     *)
(*      unfolds to multiplication by the inverse; a shared positive         *)
(*      denominator cancels, cross multiplication compares quotients of     *)
(*      positive denominators, and division by a positive denominator       *)
(*      preserves nonnegativity.                                            *)
(*   c  lw95_mul0, lw95_mul_le_compat: multiplication on Q is monotone in   *)
(*      each argument on the nonnegative quadrant.                          *)
(* ============================================================ *)

(* Shorthand rational constant shared by the tail statements of this chain. *)
From Stdlib Require Import Lqa.
Notation S973 := (1 + (121 # 18) + (73205 # 5364))%Q.

(* ===== Section 2. The W band keeps at least the factor 2/27 across one step ===== *)
Lemma leibsep_Wb01_diff_lower : forall (b q : Q) (n : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 # 3) -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n 0 * (2 # 27))%Q
        (lw0_Wb b q n 0 - lw0_Wb b q n 1)%Q.
Proof.
  intros b q n Hb0 Hq Hq103 Hn.
  pose proof (lw0_Wb_ratio_bound b q n 0 Hb0 Hq Hq103 Hn) as Hratio.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  apply Qle_to_QleT'.
  assert (Heq : (lw0_Wb b q n 0 * (2 # 27))%Q ==
                (lw0_Wb b q n 0 - lw0_Wb b q n 0 * (25 # 27))%Q) by ring.
  rewrite Heq.
  apply QleT'_to_Qle in Hratio.
  lra.
Defined.

(* ===== Section 3. Division on Q: equal denominators, cross multiplication, sign ===== *)
Lemma lw62_qdiv_den_id : forall x y z : Q,
  Qlt 0 y -> Qlt 0 z -> (x / y == x * z * (/ (y * z)))%Q.
Proof.
  intros x y z Hy Hz.
  assert (Hz0 : (~ z == 0)%Q)
    by (intro Hc; apply (Qlt_not_eq 0 z Hz); symmetry; exact Hc).
  unfold Qdiv.
  rewrite (Qinv_mult_distr y z), <- (Qmult_assoc x z (/ y * / z)),
          (Qmult_assoc z (/ y) (/ z)), (Qmult_comm z (/ y)),
          <- (Qmult_assoc (/ y) z (/ z)), (Qmult_inv_r z Hz0), Qmult_1_r.
  reflexivity.
Qed.

Lemma lw62_qdiv_le : forall a b c d : Q,
  Qlt 0 b -> Qlt 0 d -> Qle (a * d) (c * b) -> Qle (a / b) (c / d).
Proof.
  intros a b c d Hb Hd Hle.
  assert (Hbd : Qlt 0 (b * d)%Q) by (apply Qmult_lt_0_compat; assumption).
  assert (Hinv : Qle 0 (/ (b * d))%Q).
  { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hbd. }
  assert (Hdb : Qlt 0 (d * b)%Q) by (apply Qmult_lt_0_compat; [exact Hd | exact Hb]).
  assert (Heq1 : (a / b)%Q == (a * d * (/ (b * d)))%Q)
    by (apply lw62_qdiv_den_id; assumption).
  assert (Heq2 : (c / d)%Q == (c * b * (/ (b * d)))%Q).
  { rewrite (Qmult_comm b d).
    apply lw62_qdiv_den_id; assumption. }
  rewrite Heq1. apply (Qle_trans _ (c * b * (/ (b * d)))%Q).
  - apply Qmult_le_compat_r; assumption.
  - rewrite Heq2. apply Qle_refl.
Qed.

Lemma lw62_qdiv_nonneg : forall a b : Q,
  QleT' 0 a -> Qlt 0 b -> QleT' 0 (a / b).
Proof.
  intros a b Ha Hb. apply Qle_to_QleT'. unfold Qdiv.
  apply (Qle_trans _ (0 * / b)%Q).
  - rewrite Qmult_0_l. apply Qle_refl.
  - apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Ha).
    + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hb.
Defined.

(* ===== Section 4. Multiplication is monotone on the nonnegative quadrant ===== *)
Lemma lw95_mul0 : forall x y : Q,
  Qle 0 x -> Qle 0 y -> Qle 0 (x * y).
Proof.
  intros x y Hx Hy.
  apply (Qle_trans 0 (0 * y) (x * y)).
  - rewrite Qmult_0_l. apply Qle_refl.
  - apply Qmult_le_compat_r; assumption.
Qed.

Lemma lw95_mul_le_compat : forall w x y z : Q,
  Qle 0 w -> Qle w x -> Qle 0 y -> Qle y z -> Qle (w * y) (x * z).
Proof.
  intros w x y z Hw0 Hwx Hy0 Hyz.
  apply (Qle_trans (w * y) (x * y) (x * z)).
  - apply Qmult_le_compat_r; assumption.
  - rewrite (Qmult_comm x y), (Qmult_comm x z).
    apply Qmult_le_compat_r;
      [exact Hyz | exact (Qle_trans 0 w x Hw0 Hwx)].
Qed.

(* Export check: the public pieces of this module. *)
Check leibsep_Wb01_diff_lower.
Check lw62_qdiv_den_id.
Check lw62_qdiv_le.
Check lw62_qdiv_nonneg.
Check lw95_mul0.
Check lw95_mul_le_compat.

(* Assumption check: every piece must report Closed under the global context. *)
Print Assumptions leibsep_Wb01_diff_lower.
Print Assumptions lw62_qdiv_den_id.
Print Assumptions lw62_qdiv_le.
Print Assumptions lw62_qdiv_nonneg.
Print Assumptions lw95_mul0.
Print Assumptions lw95_mul_le_compat.
