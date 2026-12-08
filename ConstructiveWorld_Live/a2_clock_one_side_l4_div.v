(* ========================================================================= *)
(* Mission:        Clock-order leaf 2 (f1, ticket NMATH-EXEC-20261206, d1    *)
(*                 recipe): the unconditional one-sided law for the clock of *)
(*                 the rational head layer.  For every k >= 1 the lcm of the *)
(*                 four factor orders divides the order of 16 modulo D(k):   *)
(*                 lcm4 | ord_{D(k)}(16).  This is the corrected law's       *)
(*                 unconditional half (d1 SS1.3 step 4 one-sided law; the    *)
(*                 full four-factor equality needs the pairwise coprimality  *)
(*                 side condition and is leaf 3's face).                     *)
(*                 Registered deviation from the d1 draft face a2_lcm4_     *)
(*                 divides: the draft's mod order (lcm4 mod ordD = 0) states *)
(*                 ordD | lcm4; the law (d1 SS1.3 step 4, SHARED SS4 name    *)
(*                 "one-sided L4 | ord_D") is lcm4 | ordD, so the canonical  *)
(*                 face here uses ordD mod lcm4 = 0.                         *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, Lia, List),  *)
(*                 C0_SetOrderQ (BoolEq carrier), leaf 1 (ord16b machinery). *)
(* References:     d1-clock-structure.md SS1.3 step 4 and SS3 draft; SHARED  *)
(*                 SS4 canonical name a2_clock_one_side_l4_div.              *)
(* Constructivity: Zero assumption imports, zero Admitted, zero Coq.Reals.  Canonical    *)
(*                 statement faces are Set-carried BoolEq and end Defined.   *)
(*                 Supporting lemmas are Prop-face proof bridges and end Qed *)
(*                 with this inline registration (pn0 convention).           *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" a2_clock_one_side_l4_div.v           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith Arith Lia List.
Require Import C0_SetOrderQ.
Require Import a2_clock_prime_pow_lcm.

Close Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Section 1.  Pinned numerator/denominator and the four-factor lcm    *)
(* ------------------------------------------------------------------ *)

Definition a1P (k : nat) : nat := 120 * (k * k) + 151 * k + 47.
Definition a1D (k : nat) : nat :=
  (8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3).

Definition lcm4 (a b c d : nat) : nat :=
  Nat.lcm (Nat.lcm (Nat.lcm a b) c) d.

(* ------------------------------------------------------------------ *)
(* Section 2.  Positivity, oddness, and size of D(k) (Prop bridges)    *)
(* ------------------------------------------------------------------ *)

Lemma mul_pos : forall x y : nat, 0 < x -> 0 < y -> 0 < x * y.
Proof. intros [|x] [|y]; simpl; lia. Qed.

Lemma a1D_pos : forall k : nat, 1 <= k -> 0 < a1D k.
Proof.
  intros k Hk. unfold a1D.
  assert (H1 : 0 < 8 * k + 1) by lia.
  assert (H2 : 0 < 2 * k + 1) by lia.
  assert (H3 : 0 < 8 * k + 5) by lia.
  assert (H4 : 0 < 4 * k + 3) by lia.
  apply mul_pos.
  { apply mul_pos.
    { apply mul_pos; assumption. }
    { exact H3. } }
  { exact H4. }
Qed.

Lemma factor_odd : forall k : nat,
  Nat.odd (8 * k + 1) = true /\
  Nat.odd (2 * k + 1) = true /\
  Nat.odd (8 * k + 5) = true /\
  Nat.odd (4 * k + 3) = true.
Proof.
  intros k.
  assert (Ho1 : Nat.odd (8 * k + 1) = true).
  { rewrite Nat.odd_add, Nat.odd_mul. simpl. reflexivity. }
  assert (Ho2 : Nat.odd (2 * k + 1) = true).
  { rewrite Nat.odd_add, Nat.odd_mul. simpl. reflexivity. }
  assert (Ho3 : Nat.odd (8 * k + 5) = true).
  { rewrite Nat.odd_add, Nat.odd_mul. simpl. reflexivity. }
  assert (Ho4 : Nat.odd (4 * k + 3) = true).
  { rewrite Nat.odd_add, Nat.odd_mul. simpl. reflexivity. }
  split; [exact Ho1 | split; [exact Ho2 | split; [exact Ho3 | exact Ho4]]].
Qed.

Lemma a1D_odd : forall k : nat, Nat.odd (a1D k) = true.
Proof.
  intros k. unfold a1D.
  destruct (factor_odd k) as [Ho1 [Ho2 [Ho3 Ho4]]].
  rewrite Nat.odd_mul, Nat.odd_mul, Nat.odd_mul.
  rewrite Ho1, Ho2, Ho3, Ho4.
  reflexivity.
Qed.

(* D(k) >= 2457 for k >= 1, hence all bounds used downstream. *)
Lemma a1D_big : forall k : nat, 1 <= k -> 2457 <= a1D k.
Proof.
  intros k Hk. unfold a1D.
  assert (Hg1 : 9 <= 8 * k + 1) by lia.
  assert (Hg2 : 3 <= 2 * k + 1) by lia.
  assert (Hg3 : 13 <= 8 * k + 5) by lia.
  assert (Hg4 : 7 <= 4 * k + 3) by lia.
  assert (Hassoc : ((8 * k + 1) * (2 * k + 1)) * (8 * k + 5) * (4 * k + 3)
                 = ((8 * k + 1) * (2 * k + 1)) * ((8 * k + 5) * (4 * k + 3)))
    by (rewrite (Nat.mul_assoc ((8 * k + 1) * (2 * k + 1)) (8 * k + 5) (4 * k + 3)); reflexivity).
  assert (H93 : 9 * 3 <= (8 * k + 1) * (2 * k + 1))
    by (apply Nat.mul_le_mono; assumption).
  assert (H137 : 13 * 7 <= (8 * k + 5) * (4 * k + 3))
    by (apply Nat.mul_le_mono; assumption).
  assert (Hbig : 9 * 3 * (13 * 7) <= ((8 * k + 1) * (2 * k + 1)) * ((8 * k + 5) * (4 * k + 3)))
    by (apply Nat.mul_le_mono; assumption).
  assert (H2457 : 2457 <= 9 * 3 * (13 * 7)) by lia.
  unfold a1D. lia.
Qed.

Lemma a1D_ge2 : forall k : nat, 1 <= k -> 2 <= a1D k.
Proof.
  intros k Hk. pose proof (a1D_big k Hk) as Hb. unfold a1D in *. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3.  Each factor divides D(k) (Prop bridge)                  *)
(* ------------------------------------------------------------------ *)

Lemma factor_divides : forall k : nat,
  Nat.divide (8 * k + 1) (a1D k) /\
  Nat.divide (2 * k + 1) (a1D k) /\
  Nat.divide (8 * k + 5) (a1D k) /\
  Nat.divide (4 * k + 3) (a1D k).
Proof.
  intros k. unfold a1D.
  split.
  { exists ((2 * k + 1) * (8 * k + 5) * (4 * k + 3)). ring. }
  split.
  { exists ((8 * k + 1) * ((8 * k + 5) * (4 * k + 3))). ring. }
  split.
  { exists ((8 * k + 1) * (2 * k + 1) * (4 * k + 3)). ring. }
  { exists ((8 * k + 1) * (2 * k + 1) * (8 * k + 5)). ring. }
Qed.

(* ------------------------------------------------------------------ *)
(* Section 4.  The canonical face: lcm4 | ord16b (a1D k)               *)
(* ------------------------------------------------------------------ *)

Theorem a2_clock_one_side_l4_div : forall k : nat, 1 <= k ->
  BoolEq (Nat.eqb (ord16b (a1D k)
                   mod (lcm4 (ord16b (8 * k + 1)) (ord16b (2 * k + 1))
                             (ord16b (8 * k + 5)) (ord16b (4 * k + 3)))) 0) true.
Proof.
  intros k Hk.
  destruct (factor_odd k) as [Hf1 [Hf2 [Hf3 Hf4]]].
  assert (Hb1 : 2 <= 8 * k + 1) by lia.
  assert (Hb2 : 2 <= 2 * k + 1) by lia.
  assert (Hb3 : 2 <= 8 * k + 5) by lia.
  assert (Hb4 : 2 <= 4 * k + 3) by lia.
  assert (Hodd : Nat.odd (a1D k) = true) by (apply a1D_odd).
  assert (HD2 : 2 <= a1D k) by (apply a1D_ge2; exact Hk).
  destruct (ord16b_spec (a1D k) Hodd HD2) as [HhitT [HT1 _]].
  destruct (factor_divides k) as [Hd1 [Hd2 [Hd3 Hd4]]].
  (* congruence transfers down to each factor, hence each factor order divides T *)
  assert (Hh1 : hit16 (8 * k + 1) (ord16b (a1D k)) = true)
    by (apply (hit16_down (a1D k) (8 * k + 1) (ord16b (a1D k)) HD2 Hb1 Hd1 HhitT)).
  assert (Hh2 : hit16 (2 * k + 1) (ord16b (a1D k)) = true)
    by (apply (hit16_down (a1D k) (2 * k + 1) (ord16b (a1D k)) HD2 Hb2 Hd2 HhitT)).
  assert (Hh3 : hit16 (8 * k + 5) (ord16b (a1D k)) = true)
    by (apply (hit16_down (a1D k) (8 * k + 5) (ord16b (a1D k)) HD2 Hb3 Hd3 HhitT)).
  assert (Hh4 : hit16 (4 * k + 3) (ord16b (a1D k)) = true)
    by (apply (hit16_down (a1D k) (4 * k + 3) (ord16b (a1D k)) HD2 Hb4 Hd4 HhitT)).
  assert (HAT : Nat.divide (ord16b (8 * k + 1)) (ord16b (a1D k)))
    by (apply (ord16b_char (8 * k + 1) (ord16b (a1D k)) Hf1 Hb1 Hh1)).
  assert (HBT : Nat.divide (ord16b (2 * k + 1)) (ord16b (a1D k)))
    by (apply (ord16b_char (2 * k + 1) (ord16b (a1D k)) Hf2 Hb2 Hh2)).
  assert (HCT : Nat.divide (ord16b (8 * k + 5)) (ord16b (a1D k)))
    by (apply (ord16b_char (8 * k + 5) (ord16b (a1D k)) Hf3 Hb3 Hh3)).
  assert (HDT : Nat.divide (ord16b (4 * k + 3)) (ord16b (a1D k)))
    by (apply (ord16b_char (4 * k + 3) (ord16b (a1D k)) Hf4 Hb4 Hh4)).
  (* fold the lcm up the association chain *)
  assert (HAB : Nat.divide (Nat.lcm (ord16b (8 * k + 1)) (ord16b (2 * k + 1))) (ord16b (a1D k)))
    by (apply Nat.lcm_least; assumption).
  assert (HABC : Nat.divide (Nat.lcm (Nat.lcm (ord16b (8 * k + 1)) (ord16b (2 * k + 1)))
                                     (ord16b (8 * k + 5))) (ord16b (a1D k)))
    by (apply Nat.lcm_least; assumption).
  assert (HL4 : Nat.divide (lcm4 (ord16b (8 * k + 1)) (ord16b (2 * k + 1))
                                 (ord16b (8 * k + 5)) (ord16b (4 * k + 3))) (ord16b (a1D k)))
    by (apply Nat.lcm_least; assumption).
  apply eqb_true_intro.
  apply (proj2 (Nat.Lcm0.mod_divide (ord16b (a1D k))
    (lcm4 (ord16b (8 * k + 1)) (ord16b (2 * k + 1))
          (ord16b (8 * k + 5)) (ord16b (4 * k + 3))))).
  exact HL4.
Defined.
