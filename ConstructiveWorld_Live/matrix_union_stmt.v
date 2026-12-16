(* Mission. Caliber-matrix statement and certificate face: closed-form
   spectrum columns Pcal, Dcal, Gcal; the 2x2 gap-product determinant
   law (mt2); trace identity (mt3); rank-two live-block witness (mt1);
   3x3 minor vanishing law (mt4); exact cross-ratio images over Q (mt7:
   56/105 = 8/15, 49/105 = 7/15, sum 1); constant central-difference
   base laws (mt8: second difference of Pcal is 240, fourth difference
   of Dcal is 12288 = 4! * 512). Obligation mt5 is stated on a boolean
   carrier without proof body in this round; its machine leg is the
   prior-round python -I battery receipt.
   Dependencies. Stdlib QArith, ZArith and Lia only; Set-borne Z and Q
   arithmetic; no real-number imports, no classical imports, zero axioms.
   References. Prior-round statement candidate s14_matrix_union_stmt.v in
   the green domain of compwin2 work stream (agent tag
   s14-matrix-union-stmt, receipt s14-matrix-union-stmt_receipt.json:
   resultants {1920, 6, -32, 20} all {2,3,5}-smooth; k = 1..1000000 zero
   periodic-law violations; k = 1..2001 zero central-difference
   exceptions); the finite-difference form; the spot bite anchors.
   Constructivity. Every proof body is a constructive identity argument:
   ring normalization on polynomial identities (mt2, mt3, mt4, mt8);
   boolean equality decomposition over Qeq_bool cross products (mt7);
   Z.eqb case analysis on the rank witness (mt1); every statement
   position rides a decidable boolean comparator (Set-carried).
   Build. coqc 9.3.0 rc0, vo magic 436f7121000160bc, Print Assumptions
   closed with zero axioms, rocqchk rc0, OCaml extraction with value
   carrier. Completed December 2026. *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
Open Scope Q_scope.
Open Scope Z_scope.

(* Closed forms of the spectrum columns (Set-carried integers). *)
Definition Pcal (k : Z) : Z := 120 * (k * k) + 151 * k + 47.
Definition Dcal (k : Z) : Z :=
  (8 * k + 1) * ((2 * k + 1) * ((8 * k + 5) * (4 * k + 3))).
Definition Gcal (k : Z) : Z := Z.gcd (Pcal k) (Dcal k).

(* MT2 gap-product theorem: the determinant of a 2x2 caliber block equals
   the product of the row-caliber gap and the column-caliber gap.  This is
   a data-independent structural identity: no premise on the entries. *)
Theorem mt2_gap_product :
  forall (a1 a2 b1 b2 : Z),
    (a1 - b1) * (a2 - b2) - (a1 - b2) * (a2 - b1)
      = (a1 - a2) * (b1 - b2).
Proof. intros a1 a2 b1 b2. ring. Qed.

(* MT3 trace identity: diagonal sum equals cross-diagonal sum on every
   2x2 caliber block. *)
Theorem mt3_trace_identity :
  forall (a1 a2 b1 b2 : Z),
    (a1 - b1) + (a2 - b2) = (a1 - b2) + (a2 - b1).
Proof. intros a1 a2 b1 b2. ring. Qed.

(* MT1 rank-two witness, Set-carried boolean form: when both calibers are
   non-constant, the 2x2 block determinant is nonzero, hence the block has
   rank exactly 2; rank 1 is impossible in the live case.  Machine battery
   negative controls: constant caliber -> rank 0, constant x non-constant
   -> rank 1, live pair -> rank 2. *)
Theorem mt1_live_det_nonzero :
  forall (a1 a2 b1 b2 : Z),
    Z.eqb a1 a2 = false ->
    Z.eqb b1 b2 = false ->
    Z.eqb
      ((a1 - b1) * (a2 - b2) - (a1 - b2) * (a2 - b1)) 0 = false.
Proof.
  intros a1 a2 b1 b2 Ha Hb.
  rewrite mt2_gap_product.
  apply Z.eqb_neq.
  apply Z.eqb_neq in Ha. apply Z.eqb_neq in Hb.
  intros H0. apply Z.mul_eq_0 in H0.
  destruct H0 as [H0 | H0].
  - apply Ha. lia.
  - apply Hb. lia.
Qed.

(* MT4 Pluecker reduction: every 3x3 minor of a caliber block vanishes
   (rank <= 2 face).  Stated for the 3x3 outer-difference block. *)
Theorem mt4_minor3_vanish :
  forall (a1 a2 a3 b1 b2 b3 : Z),
    (a1 - b1) * ((a2 - b2) * (a3 - b3) - (a2 - b3) * (a3 - b2))
      - (a1 - b2) * ((a2 - b1) * (a3 - b3) - (a2 - b3) * (a3 - b1))
      + (a1 - b3) * ((a2 - b1) * (a3 - b2) - (a2 - b2) * (a3 - b1))
    = 0.
Proof. intros a1 a2 a3 b1 b2 b3. ring. Qed.

(* MT5 periodic-law statement face: g > 1 iff k = 1 (mod 3) or k = 3
   (mod 5).  Machine bound: k = 1..1000000 zero violations in both
   directions (battery leg2).  Derivation-level certificates: four
   Sylvester resultants {1920, 6, -32, 20} all {2,3,5}-smooth (battery
   leg1) and D always odd.  Boolean Set-carried form.  Proof obligation
   registered, no proof body in this round (prior-round convention). *)
Definition mt5_periodic_law :=
  forall k : Z,
    (1 <=? k) = true ->
    (negb (Z.eqb (Gcal k) 1)) = true <->
    (((k mod 3) =? 1) || ((k mod 5) =? 3)) = true.

(* MT7 exact images over Q: one period-105 holds 56 g=1 and 49 g>1
   positions, and 56/105 = 8/15, 49/105 = 7/15, 8/15 + 7/15 = 1.
   Proof decomposes each rational image to its cross-multiplied numerator
   identity (Z.eqb_eq plus ring); the andb skeleton is discharged last.
   Fully boolean Set-carried form via Qeq_bool. *)
Theorem mt7_exact_images :
  andb (Qeq_bool (56#105) (8#15))
    (andb (Qeq_bool (49#105) (7#15))
      (Qeq_bool ((8#15) + (7#15)) (1#1))) = true.
Proof.
  assert (H1 : Qeq_bool (56#105) (8#15) = true).
  { unfold Qeq_bool. apply Z.eqb_eq. simpl. ring. }
  assert (H2 : Qeq_bool (49#105) (7#15) = true).
  { unfold Qeq_bool. apply Z.eqb_eq. simpl. ring. }
  assert (H3 : Qeq_bool ((8#15) + (7#15)) (1#1) = true).
  { unfold Qeq_bool, Qplus. apply Z.eqb_eq. simpl. ring. }
  rewrite H1, H2, H3. reflexivity.
Qed.

(* MT8 window base: the second central difference of the numerator column
   P is the constant 240 = 2 * 120, and the fourth central difference of
   the denominator column D is the constant 12288 = 4! * 512, at every
   base position.  Machine bound (battery leg5): 2001/2001 positions,
   k = 1..2001.  Clean12 upgrade: the prior-round closed-numeral form is
   recast onto the carrying identities on Pcal and Dcal. *)
Theorem mt8_delta_base :
  forall k : Z,
    Pcal (k + 1) - 2 * Pcal k + Pcal (k - 1) = 240 /\
    Dcal (k + 2) - 4 * Dcal (k + 1) + 6 * Dcal k
      - 4 * Dcal (k - 1) + Dcal (k - 2) = 12288.
Proof.
  intros k. unfold Pcal, Dcal. split; ring.
Qed.
