(* zt49_s04_delta_stmt.v
 * Mission. Proves the forward difference form of the integer endpoint columns of the Bailey, Borwein and Plouffe series for pi: the second forward difference of any integer quadratic with leading coefficient a is the constant 2 * a, the fourth forward difference of any integer quartic with leading coefficient a is the constant 24 * a, the third difference of any integer quadratic and the fifth difference of any integer quartic vanish, and the concrete columns satisfy Delta^2 P = 240 and Delta^4 D = 12288 with the differences one order higher equal to 0.
 * Dependencies. Coq ZArith for integer and natural arithmetic; no other library code is required.
 * References. The s04 statement registry entries delta2_general_form, delta4_general_form, delta2_P_endpoint, delta4_D_endpoint, delta3_P_zero, delta5_D_zero, delta4_reads_leading; columns P_k = 120 k^2 + 151 k + 47 and D_k = (8k+1)(2k+1)(8k+5)(4k+3) of the Bailey, Borwein and Plouffe series.
 * Constructivity. Carried entirely by Set level nat and Z arithmetic. Every proof is closed under the global context: no axioms, no admits, no classical reasoning, no real number library.
 * Build. coqc 9.3.0 compiles the file with exit code 0; the object file carries the 60bc magic; rocqchk rechecks the object with exit code 0; Print Assumptions reports every lemma closed; extraction of the difference engine and the two columns yields a standalone OCaml file above 400 bytes.
 * Date. December 2026.
 *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* Forward difference operator on integer sequences. *)
Definition fd (f : nat -> Z) (k : nat) : Z := f (S k) - f k.

(* Iterated forward difference: fdn f 0 = f, fdn f (S n) = fd (fdn f n). *)
Fixpoint fdn (f : nat -> Z) (n : nat) : nat -> Z :=
  match n with
  | O => f
  | S n' => fd (fdn f n')
  end.

(* Quartic integer polynomial with arbitrary leading coefficient a. *)
Definition quartic (a b c d e : Z) (k : nat) : Z :=
  (((a * Z.of_nat k + b) * Z.of_nat k + c) * Z.of_nat k + d) * Z.of_nat k + e.

(* Quadratic integer polynomial with arbitrary leading coefficient a. *)
Definition quadratic (a b c : Z) (k : nat) : Z :=
  (a * Z.of_nat k + b) * Z.of_nat k + c.

(* Endpoint numerator column: P_k = 120 k^2 + 151 k + 47 (BBP pair). *)
Definition Pcol (k : nat) : Z :=
  120 * Z.of_nat k * Z.of_nat k + 151 * Z.of_nat k + 47.

(* Endpoint denominator column: D_k = (8k+1)(2k+1)(8k+5)(4k+3) (BBP pair). *)
Definition Dcol (k : nat) : Z :=
  (8 * Z.of_nat k + 1) * (2 * Z.of_nat k + 1)
    * (8 * Z.of_nat k + 5) * (4 * Z.of_nat k + 3).

(* Iterator unfolding: the difference of order zero is the sequence itself. *)
Lemma fdn_zero : forall (f : nat -> Z) (k : nat), fdn f O k = f k.
Proof. intros f k. reflexivity. Qed.

(* Iterator unfolding: one more difference at k is the difference at k+1
   minus the difference at k. *)
Lemma fdn_step : forall (f : nat -> Z) (n k : nat),
  fdn f (S n) k = fdn f n (S k) - fdn f n k.
Proof. intros f n k. reflexivity. Qed.

(* The integer image of a successor is the image plus one. *)
Lemma zsucc : forall n : nat, Z.of_nat (S n) = Z.of_nat n + 1.
Proof. intros n. rewrite Nat2Z.inj_succ. reflexivity. Qed.

(* Second forward difference of any integer quadratic is twice the
   leading coefficient. *)
Lemma delta2_general_form : forall (a b c : Z) (k : nat),
  fdn (quadratic a b c) 2 k = 2 * a.
Proof.
  intros a b c k.
  rewrite !fdn_step, !fdn_zero. unfold quadratic. rewrite !zsucc. ring.
Qed.

(* Third forward difference of any integer quadratic vanishes. *)
Lemma delta3_quadratic_zero : forall (a b c : Z) (k : nat),
  fdn (quadratic a b c) 3 k = 0.
Proof.
  intros a b c k.
  rewrite !fdn_step, !fdn_zero. unfold quadratic. rewrite !zsucc. ring.
Qed.

(* Fourth forward difference of any integer quartic is 24 times the
   leading coefficient. *)
Lemma delta4_general_form : forall (a b c d e : Z) (k : nat),
  fdn (quartic a b c d e) 4 k = 24 * a.
Proof.
  intros a b c d e k.
  rewrite !fdn_step, !fdn_zero. unfold quartic. rewrite !zsucc. ring.
Qed.

(* Fifth forward difference of any integer quartic vanishes. *)
Lemma delta5_quartic_zero : forall (a b c d e : Z) (k : nat),
  fdn (quartic a b c d e) 5 k = 0.
Proof.
  intros a b c d e k.
  rewrite !fdn_step, !fdn_zero. unfold quartic. rewrite !zsucc. ring.
Qed.

(* The iterator consumes its sequence pointwise, so pointwise equal
   sequences have equal iterated differences. *)
Lemma fdn_ext : forall (f g : nat -> Z) (n : nat),
  (forall j : nat, f j = g j) -> forall k : nat, fdn f n k = fdn g n k.
Proof.
  intros f g n Heq. induction n as [| n IH]; intros k.
  - rewrite !fdn_zero. apply Heq.
  - rewrite !fdn_step, !IH. reflexivity.
Qed.

(* The numerator column is the quadratic with coefficients 120, 151, 47. *)
Lemma Pcol_is_quadratic : forall k : nat, Pcol k = quadratic 120 151 47 k.
Proof. intros k. unfold Pcol, quadratic. ring. Qed.

(* The denominator column is the quartic with coefficients 512, 1024,
   712, 194, 15. *)
Lemma Dcol_is_quartic :
  forall k : nat, Dcol k = quartic 512 1024 712 194 15 k.
Proof. intros k. unfold Dcol, quartic. ring. Qed.

(* Second difference of the numerator column is 240 = 2 * 120. *)
Lemma delta2_P_endpoint : forall k : nat, fdn Pcol 2 k = 240.
Proof.
  intros k.
  rewrite (fdn_ext Pcol (quadratic 120 151 47) 2 Pcol_is_quadratic k).
  rewrite delta2_general_form. ring.
Qed.

(* Fourth difference of the denominator column is 12288 = 24 * 512. *)
Lemma delta4_D_endpoint : forall k : nat, fdn Dcol 4 k = 12288.
Proof.
  intros k.
  rewrite (fdn_ext Dcol (quartic 512 1024 712 194 15) 4 Dcol_is_quartic k).
  rewrite delta4_general_form. ring.
Qed.

(* Third difference of the numerator column vanishes. *)
Lemma delta3_P_zero : forall k : nat, fdn Pcol 3 k = 0.
Proof.
  intros k.
  rewrite (fdn_ext Pcol (quadratic 120 151 47) 3 Pcol_is_quadratic k).
  apply delta3_quadratic_zero.
Qed.

(* Fifth difference of the denominator column vanishes. *)
Lemma delta5_D_zero : forall k : nat, fdn Dcol 5 k = 0.
Proof.
  intros k.
  rewrite (fdn_ext Dcol (quartic 512 1024 712 194 15) 5 Dcol_is_quartic k).
  apply delta5_quartic_zero.
Qed.

(* The fourth difference reads off the leading coefficient alone. *)
Lemma delta4_reads_leading : forall a : Z,
  fdn (quartic a 0 0 0 0) 4 0 = 24 * a.
Proof. intros a. exact (delta4_general_form a 0 0 0 0 0). Qed.
