(* ===================================================================== *)
(* File        : cwb_rs_induct_qkit.v                                    *)
(* Mission. The rational kit: the rational images rsi_QofN and          *)
(*   rsi_QofZ with their positivity, additivity and nonzero faces, the  *)
(*   Q order bridges (rsi_qeq_imp_le, rsi_Qle_double,                   *)
(*   rsi_Qplus_le_compat, rsi_Qred_le), the reciprocal rsi_recipQ and   *)
(*   rational power rsi_qpow_nat with positivity, the pointwise         *)
(*   monotone running sum rsi_sumf0, and the certified per-depth        *)
(*   atanh bracket kit (rsi_atanhQ_sum with Qred accumulation,          *)
(*   rsi_atanhQ_tail, rsi_atanhQ_tail_pos, rsi_atanhQ_refine,           *)
(*   rsi_atanhQ_sum_pos).                                               *)
(* Source. Lines 363-575 of the retired monolith cwb_rs_induct.v        *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Leaf dep: cwb_rs_induct_carriers (rsiQleT,             *)
(*   rsi_le_imp_qleT).                                                  *)
(* Constructivity. Pure constructive face over nat, Z and Q; no Reals and*)
(*   no classical imports; kernel-closed (Print Assumptions clean);     *)
(*   coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer than        *)
(*   source; registered in order.txt.                                   *)
(* Custodian. wall9 landing line.                                       *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the             *)
(*   -Q tree mapping; rc=0 gate, vo magic 436f7121 000160bc,         *)
(*   .vo newer than source (comment-only edits since build).         *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_carriers.

Open Scope Q_scope.

(* ==================== Section 4. The Q kit ==================== *)

(* The rational image of the naturals. *)
Definition rsi_QofN (k : nat) : Q := Qmake (Z.of_nat k) 1%positive.

Lemma rsi_QofN_pos : forall k : nat, (0 <= rsi_QofN k)%Q.
Proof. intro k. unfold rsi_QofN, Qle, Qnum, Qden. cbn. lia. Qed.

Lemma rsi_QofN_ge1 : forall k : nat, (1 <= k)%nat -> (1 <= rsi_QofN k)%Q.
Proof.
  intros k Hk. unfold rsi_QofN, Qle, Qnum, Qden. cbn.
  rewrite !Z.mul_1_r.
  intro Hc. apply Z.compare_gt_iff in Hc. lia.
Qed.

Lemma rsi_QofN_nz : forall k : nat, rsi_QofN (S k) <> 0%Q.
Proof.
  intros k Hc. unfold rsi_QofN in Hc.
  vm_compute in Hc. discriminate.
Qed.

Lemma rsi_QofN_add_eq : forall a b : nat,
  (rsi_QofN (a + b) == rsi_QofN a + rsi_QofN b)%Q.
Proof.
  intros a b. unfold rsi_QofN, Qplus, Qeq, Qnum, Qden.
  cbn [Qnum Qden].
  rewrite Nat2Z.inj_add.
  lia.
Qed.

(* The rational image of the binary integers: the image of the unit
   track accumulators at Q grain. *)
Definition rsi_QofZ (z : Z) : Q := Qmake z 1%positive.

Lemma rsi_QofZ_pos : forall z : Z, (0 <= z)%Z -> (0 <= rsi_QofZ z)%Q.
Proof. intros z Hz. unfold rsi_QofZ, Qle, Qnum, Qden. cbn. lia. Qed.

Lemma rsi_QofZ_add_eq : forall a b : Z,
  (rsi_QofZ (a + b) == rsi_QofZ a + rsi_QofZ b)%Q.
Proof.
  intros a b. unfold rsi_QofZ, Qplus, Qeq, Qnum, Qden. cbn.
  rewrite !Z.mul_1_r. lia.
Qed.

(* The value bridge for the reduced carriers. *)
Lemma rsi_qeq_imp_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof.
  intros x y Hxy. unfold Qle, Qeq, Qnum, Qden in *.
  destruct x as [x1 x2]; destruct y as [y1 y2]; cbn in *.
  lia.
Qed.

Lemma rsi_Qle_double : forall x : Q, (0 <= x)%Q -> (x <= 2 * x)%Q.
Proof. intros x Hx. lra. Qed.

Lemma rsi_Qplus_le_compat : forall a b c d : Q,
  (a <= b)%Q -> (c <= d)%Q -> (a + c <= b + d)%Q.
Proof. intros a b c d H1 H2. lra. Qed.



Lemma rsi_Qred_le : forall x y : Q, (x <= y)%Q -> (Qred x <= y)%Q.
Proof.
  intros x y Hle.
  pose proof (proj2 (Qred_le x y) Hle) as H1.
  pose proof (Qred_correct y) as Hv.
  apply (Qle_trans _ (Qred y)).
  - exact H1.
  - apply rsi_qeq_imp_le. exact Hv.
Qed.

(* The certified per-depth atanh bracket kit: partial sums of the
   all-positive series and the certified geometric tail. *)
Definition rsi_recipQ (k : nat) : Q := / rsi_QofN (S k).

Lemma rsi_QofN_lt : forall k : nat, (0 < rsi_QofN (S k))%Q.
Proof.
  intro k. unfold rsi_QofN, Qlt, Qnum, Qden. cbn.
  apply Z.compare_lt_iff. lia.
Qed.

Lemma rsi_recipQ_pos : forall k : nat, (0 <= rsi_recipQ k)%Q.
Proof.
  intro k. unfold rsi_recipQ. apply Qinv_le_0_compat.
  apply Qlt_le_weak. apply rsi_QofN_lt.
Qed.

Fixpoint rsi_qpow_nat (q : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => q * rsi_qpow_nat q k'
  end.

Lemma rsi_qpow_nat_pos : forall (q : Q) (k : nat),
  (0 <= q)%Q -> (0 <= rsi_qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [rsi_qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

(* Pointwise monotone running sum encoding. *)
Fixpoint rsi_sumf0 (f : nat -> Q) (N : nat) : Q :=
  match N with
  | O => 0%Q
  | S k => f k + rsi_sumf0 f k
  end.

Lemma rsi_sumf0_mono : forall (f g : nat -> Q) (M : nat),
  (forall k : nat, (f k <= g k)%Q) -> (rsi_sumf0 f M <= rsi_sumf0 g M)%Q.
Proof.
  intros f g M Hpt. induction M as [|M IHM]; cbn [rsi_sumf0].
  - apply Qle_refl.
  - assert (Hk := Hpt M). lra.
Qed.

(* Partial sums of the all-positive artanh series:
   sum_{j<K} t ^ (2j+1) / (2j+1).  Real-layer reading (annotation): the
   lower bracket of artanh t = ln((1+t)/(1-t)) at 0 <= t < 1. *)
(* Each accumulation step is reduced by Qred: without it, the
   unnormalized Qmake products and sums would drive the accumulator
   denominators into products of term denominators, reaching tens of
   thousands of digits over the depth-20 march at the large candidate
   arguments, and the kernel decisions below would grind on them.
   Qred is value preserving (Qred_correct), so every face below keeps
   its real-layer reading. *)
Fixpoint rsi_atanhQ_sum (K : nat) (t : Q) : Q :=
  match K with
  | O => 0%Q
  | S k =>
      Qred (rsi_atanhQ_sum k t
            + rsi_qpow_nat t (2 * k + 1) * rsi_recipQ (2 * k))
  end.

(* The certified geometric tail bound after depth K:
   t ^ (2K+1) / (2K+1) / (1 - t ^ 2). *)
Definition rsi_atanhQ_tail (K : nat) (t : Q) : Q :=
  rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K) / (1 - rsi_qpow_nat t 2).

(* The certified tail bound is nonnegative on the substitution range. *)
Lemma rsi_atanhQ_tail_pos : forall (K : nat) (t : Q),
  (0 <= t)%Q -> (t < 1)%Q -> (0 <= rsi_atanhQ_tail K t)%Q.
Proof.
  intros K t Ht Ht1. unfold rsi_atanhQ_tail.
  change (rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K)
          / (1 - rsi_qpow_nat t 2))%Q
    with (rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K)
          * / (1 - rsi_qpow_nat t 2))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply rsi_qpow_nat_pos. exact Ht.
    + apply rsi_recipQ_pos.
  - apply Qinv_le_0_compat.
    assert (H2 : (t * t <= t * 1)%Q).
    { apply (Qmult_le_compat_nonneg t t t 1%Q). split; lra. split; lra. }
    rewrite Qmult_1_r in H2.
    cbn [rsi_qpow_nat].
    lra.
Qed.

(* The certified one-step refinement: marching the series depth from K
   to S K costs at most the certified tail at K. *)
Lemma rsi_atanhQ_refine : forall (K : nat) (t : Q),
  (0 <= t)%Q -> (t < 1)%Q ->
  rsiQleT (rsi_atanhQ_sum (S K) t)
          (rsi_atanhQ_sum K t + rsi_atanhQ_tail K t).
Proof.
  intros K t Ht Ht1.
  cbn [rsi_atanhQ_sum]. unfold rsi_atanhQ_tail.
  apply rsi_le_imp_qleT. apply rsi_Qred_le.
  assert (Hq2 : (0 <= rsi_qpow_nat t 2 <= t)%Q).
  { split.
    - cbn [rsi_qpow_nat]. apply Qmult_le_0_compat; lra.
    - cbn [rsi_qpow_nat].
      assert (H3 : (t * t <= t * 1)%Q).
      { apply (Qmult_le_compat_nonneg t t t 1%Q); lra. }
      rewrite Qmult_1_r in H3.
      lra. }
  assert (Hd : (0 < 1 - rsi_qpow_nat t 2)%Q) by lra.
  assert (Hw0 : (0 <= rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K))%Q).
  { apply Qmult_le_0_compat.
    - apply rsi_qpow_nat_pos. exact Ht.
    - apply rsi_recipQ_pos. }
  assert (Hshift1 : (rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K)
                     * (1 - rsi_qpow_nat t 2)
                     <= rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K) * 1)%Q).
  { apply (Qmult_le_compat_nonneg _ _ _ 1%Q); lra. }
  rewrite Qmult_1_r in Hshift1.
  pose proof (Qle_shift_div_l _ _ _ Hd Hshift1) as Hshift2.
  lra.
Qed.

(* The reduced accumulation stays nonnegative: Qred preserves the order
   (Qred_le), so the reduced fold of nonnegative terms is nonnegative. *)
Lemma rsi_atanhQ_sum_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
  (0 <= rsi_atanhQ_sum K t)%Q.
Proof.
  intros K t Ht. induction K as [|k IH]; cbn [rsi_atanhQ_sum].
  - apply Qle_refl.
  - assert (Hterm : (0 <= rsi_qpow_nat t (2 * k + 1) * rsi_recipQ (2 * k))%Q)
      by (apply Qmult_le_0_compat;
          [ apply rsi_qpow_nat_pos; exact Ht | apply rsi_recipQ_pos ]).
    assert (Hsum : (0 <= rsi_atanhQ_sum k t
                    + rsi_qpow_nat t (2 * k + 1) * rsi_recipQ (2 * k))%Q)
      by lra.
    pose proof (proj2 (Qred_le 0 (rsi_atanhQ_sum k t
                                   + rsi_qpow_nat t (2 * k + 1)
                                   * rsi_recipQ (2 * k))) Hsum) as Hred0.
    pose proof (Qred_correct 0) as Hc0.
    apply (Qle_trans _ (Qred 0)).
    + apply rsi_qeq_imp_le. apply Qeq_sym. exact Hc0.
    + exact Hred0.
Qed.
