(* ========================================================================= *)
(* Mission:        Clock-order leaf 3 (f1, ticket NMATH-EXEC-20261206, d1    *)
(*                 recipe): the pairwise-coprime sufficient half of the      *)
(*                 corrected four-factor law.  When k carries no shared      *)
(*                 prime (k not congruent 1 mod 3 and not congruent 3 mod 5  *)
(*                 per coprime4B), the four factors of D(k) are pairwise     *)
(*                 coprime and the one-sided law promotes to the equality    *)
(*                 ord_{D(k)}(16) = lcm4 of the four factor orders.          *)
(*                 The always-coprime pair bounds close the coprimality      *)
(*                 closure: four of the six pairs are coprime for every k    *)
(*                 (linear-combination gcd route), and the two shared-prime  *)
(*                 residue classes are exactly the coprime4B side condition. *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, Arith, Lia,  *)
(*                 List), C0_SetOrderQ (BoolEq carrier), leaf 1 (ord16b +    *)
(*                 multiplicativity face), leaf 2 (a1D/lcm4 definitions).    *)
(* References:     d1-clock-structure.md SS1.3 steps 3-4 and SS3 draft       *)
(*                 (a2_coprime_pair_bounds, a2_clock_ord_lcm_four); SHARED   *)
(*                 SS4 canonical name a2_clock_pair_coprime_lcm.             *)
(* Constructivity: Zero assumption imports, zero Admitted, zero Coq.Reals.  Canonical    *)
(*                 statement faces are Set-carried BoolEq and end Defined.   *)
(*                 Supporting lemmas are Prop-face proof bridges and end Qed *)
(*                 with this inline registration (pn0 convention).           *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" a2_clock_pair_coprime_lcm.v          *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith Arith Lia List.
Require Import C0_SetOrderQ.
Require Import pn0_carrier_toolbox.
Require Import a2_clock_prime_pow_lcm.
Require Import a2_clock_one_side_l4_div.

Close Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Section 1.  The always-coprime pair bounds (Prop bridges)           *)
(* ------------------------------------------------------------------ *)

(* Common divisor d of m and n with n - m = c: d divides c (n >= m). *)
Lemma divides_sub_shift : forall d m n c : nat,
  Nat.divide d m -> Nat.divide d n -> n = m + c -> Nat.divide d c.
Proof.
  intros d m n c Hm Hn Heq.
  rewrite Heq in Hn.
  apply Nat.divide_add_cancel_r in Hn.
  - exact Hn.
  - exact Hm.
Qed.

Lemma gcd_ac_one : forall k : nat, Nat.gcd (8 * k + 1) (8 * k + 5) = 1.
Proof.
  intros k.
  pose proof (Nat.gcd_divide_l (8 * k + 1) (8 * k + 5)) as HdA.
  pose proof (Nat.gcd_divide_r (8 * k + 1) (8 * k + 5)) as HdC.
  set (d := Nat.gcd (8 * k + 1) (8 * k + 5)) in *.
  assert (Hd4 : Nat.divide d 4).
  { apply (divides_sub_shift d (8 * k + 1) (8 * k + 5) 4); [exact HdA | exact HdC | lia]. }
  assert (Hdpos : 0 < d).
  { assert (Hd0 : forall q : nat, Nat.divide d q -> q <> 0 -> 1 <= d).
    { intros q Hdq Hq0.
      destruct d as [|d'].
      - apply Nat.divide_0_l in Hdq. contradiction.
      - lia. }
    destruct d as [|d'].
    - exfalso.
      assert (Hbad : 1 <= 0) by (apply (Hd0 (8 * k + 1) HdA); lia).
      lia.
    - lia. }
  assert (Hle : d <= 4) by (apply Nat.divide_pos_le; [lia | exact Hd4]).
  destruct d as [|d0].
  - exfalso. destruct HdA as [z Hz]. simpl in Hz. lia.
  - destruct d0 as [|d1].
    + reflexivity.
    + destruct d1 as [|d2].
      * exfalso. destruct HdA as [q Hq]. lia.
      * destruct d2 as [|d3].
        -- exfalso. destruct Hd4 as [w Hw]. lia.
        -- exfalso. destruct Hd4 as [w Hw]. destruct HdA as [qq Hqq]. lia.
Qed.

Lemma gcd_bc_one : forall k : nat, Nat.gcd (2 * k + 1) (8 * k + 5) = 1.
Proof.
  intros k.
  pose proof (Nat.gcd_divide_l (2 * k + 1) (8 * k + 5)) as HdB.
  pose proof (Nat.gcd_divide_r (2 * k + 1) (8 * k + 5)) as HdC.
  set (d := Nat.gcd (2 * k + 1) (8 * k + 5)) in *.
  assert (HdB4 : Nat.divide d ((2 * k + 1) * 4))
    by (apply (Nat.divide_mul_l d (2 * k + 1) 4); exact HdB).
  assert (Hd1 : Nat.divide d 1).
  { apply (divides_sub_shift d ((2 * k + 1) * 4) (8 * k + 5) 1); [exact HdB4 | exact HdC | lia]. }
  apply Nat.divide_1_r. exact Hd1.
Qed.

Lemma gcd_bd_one : forall k : nat, Nat.gcd (2 * k + 1) (4 * k + 3) = 1.
Proof.
  intros k.
  pose proof (Nat.gcd_divide_l (2 * k + 1) (4 * k + 3)) as HdB.
  pose proof (Nat.gcd_divide_r (2 * k + 1) (4 * k + 3)) as HdD.
  set (d := Nat.gcd (2 * k + 1) (4 * k + 3)) in *.
  assert (HdB2 : Nat.divide d ((2 * k + 1) * 2))
    by (apply (Nat.divide_mul_l d (2 * k + 1) 2); exact HdB).
  assert (Hd1 : Nat.divide d 1).
  { apply (divides_sub_shift d ((2 * k + 1) * 2) (4 * k + 3) 1); [exact HdB2 | exact HdD | lia]. }
  apply Nat.divide_1_r. exact Hd1.
Qed.

Lemma gcd_cd_one : forall k : nat, Nat.gcd (8 * k + 5) (4 * k + 3) = 1.
Proof.
  intros k.
  pose proof (Nat.gcd_divide_l (8 * k + 5) (4 * k + 3)) as HdC.
  pose proof (Nat.gcd_divide_r (8 * k + 5) (4 * k + 3)) as HdD.
  set (d := Nat.gcd (8 * k + 5) (4 * k + 3)) in *.
  assert (HdD2 : Nat.divide d ((4 * k + 3) * 2))
    by (apply (Nat.divide_mul_l d (4 * k + 3) 2); exact HdD).
  assert (Hd1 : Nat.divide d 1).
  { apply (divides_sub_shift d (8 * k + 5) ((4 * k + 3) * 2) 1); [exact HdC | exact HdD2 | lia]. }
  apply Nat.divide_1_r. exact Hd1.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 2.  The coprime4B side condition (definition face)          *)
(* ------------------------------------------------------------------ *)

Definition coprime4B (k : nat) : bool :=
  andb (Nat.eqb (Nat.gcd (8 * k + 1) (2 * k + 1)) 1)
       (Nat.eqb (Nat.gcd (8 * k + 1) (4 * k + 3)) 1).

Lemma coprime4B_elims : forall k : nat, coprime4B k = true ->
  Nat.gcd (8 * k + 1) (2 * k + 1) = 1 /\ Nat.gcd (8 * k + 1) (4 * k + 3) = 1.
Proof.
  intros k H. unfold coprime4B in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  split.
  - apply Nat.eqb_eq. exact H1.
  - apply Nat.eqb_eq. exact H2.
Qed.

(* ------------------------------------------------------------------ *)
(* Section 3.  The canonical face: pairwise coprimality gives equality *)
(* ------------------------------------------------------------------ *)

Theorem a2_clock_pair_coprime_lcm : forall k : nat, 1 <= k -> coprime4B k = true ->
  BoolEq (Nat.eqb (ord16b (a1D k))
                  (lcm4 (ord16b (8 * k + 1)) (ord16b (2 * k + 1))
                        (ord16b (8 * k + 5)) (ord16b (4 * k + 3)))) true.
Proof.
  intros k Hk Hcop.
  destruct (coprime4B_elims k Hcop) as [HgAB HgAD].
  (* factor odds and bounds *)
  destruct (factor_odd k) as [Hf1 [Hf2 [Hf3 Hf4]]].
  assert (Hb1 : 2 <= 8 * k + 1) by lia.
  assert (Hb2 : 2 <= 2 * k + 1) by lia.
  assert (Hb3 : 2 <= 8 * k + 5) by lia.
  assert (Hb4 : 2 <= 4 * k + 3) by lia.
  assert (Hodd : Nat.odd (a1D k) = true) by (apply a1D_odd).
  assert (HD2 : 2 <= a1D k) by (apply a1D_ge2; exact Hk).
  (* pairwise coprimality closure: gcd A C, B C, B D, C D are one *)
  assert (HgAC : Nat.gcd (8 * k + 1) (8 * k + 5) = 1) by (apply gcd_ac_one).
  assert (HgBC : Nat.gcd (2 * k + 1) (8 * k + 5) = 1) by (apply gcd_bc_one).
  assert (HgBD : Nat.gcd (2 * k + 1) (4 * k + 3) = 1) by (apply gcd_bd_one).
  assert (HgCD : Nat.gcd (8 * k + 5) (4 * k + 3) = 1) by (apply gcd_cd_one).
  (* product coprimality: gcd (A*B) (C*D) = 1 *)
  assert (HgAB_CD : Nat.gcd ((8 * k + 1) * (2 * k + 1)) ((8 * k + 5) * (4 * k + 3)) = 1).
  { assert (H1 : Nat.gcd (8 * k + 1) ((8 * k + 5) * (4 * k + 3)) = 1).
    { rewrite (Nat.gcd_comm (8 * k + 1) ((8 * k + 5) * (4 * k + 3))).
      apply gcd_mul_coprime; [rewrite Nat.gcd_comm; exact HgAC | rewrite Nat.gcd_comm; exact HgAD]. }
    assert (H2 : Nat.gcd (2 * k + 1) ((8 * k + 5) * (4 * k + 3)) = 1).
    { rewrite (Nat.gcd_comm (2 * k + 1) ((8 * k + 5) * (4 * k + 3))).
      apply gcd_mul_coprime; [rewrite Nat.gcd_comm; exact HgBC | rewrite Nat.gcd_comm; exact HgBD]. }
    apply gcd_mul_coprime; [exact H1 | exact H2]. }
  (* leaf-1 multiplicativity applied twice along the association chain *)
  assert (Hmul1 : BoolEq (Nat.eqb (ord16b ((8 * k + 1) * (2 * k + 1)))
                (Nat.lcm (ord16b (8 * k + 1)) (ord16b (2 * k + 1)))) true).
  { apply (a2_clock_prime_pow_lcm (8 * k + 1) (2 * k + 1) Hf1 Hf2 Hb1 Hb2 HgAB). }
  assert (Hmul2 : BoolEq (Nat.eqb (ord16b ((8 * k + 5) * (4 * k + 3)))
                (Nat.lcm (ord16b (8 * k + 5)) (ord16b (4 * k + 3)))) true).
  { apply (a2_clock_prime_pow_lcm (8 * k + 5) (4 * k + 3) Hf3 Hf4 Hb3 Hb4 HgCD). }
  assert (Hassoc2 : a1D k = ((8 * k + 1) * (2 * k + 1)) * ((8 * k + 5) * (4 * k + 3)))
    by (unfold a1D; rewrite Nat.mul_assoc; reflexivity).
  assert (Hmul0 : BoolEq (Nat.eqb (ord16b (((8 * k + 1) * (2 * k + 1)) * ((8 * k + 5) * (4 * k + 3))))
                (Nat.lcm (ord16b ((8 * k + 1) * (2 * k + 1)))
                          (ord16b ((8 * k + 5) * (4 * k + 3))))) true).
  { apply (a2_clock_prime_pow_lcm ((8 * k + 1) * (2 * k + 1)) ((8 * k + 5) * (4 * k + 3))).
    - rewrite Nat.odd_mul, Hf1, Hf2. reflexivity.
    - rewrite Nat.odd_mul, Hf3, Hf4. reflexivity.
    - pose proof (Nat.mul_le_mono 2 (8 * k + 1) 2 (2 * k + 1) ltac:(lia) ltac:(lia)) as Hpp. lia.
    - pose proof (Nat.mul_le_mono 2 (8 * k + 5) 2 (4 * k + 3) ltac:(lia) ltac:(lia)) as Hpp. lia.
    - exact HgAB_CD. }
  pose proof (proj1 (Nat.eqb_eq (ord16b (((8 * k + 1) * (2 * k + 1)) * ((8 * k + 5) * (4 * k + 3))))
    (Nat.lcm (ord16b ((8 * k + 1) * (2 * k + 1)))
             (ord16b ((8 * k + 5) * (4 * k + 3)))))
    (ctb_booleq_to_eq _ _ Hmul0)) as Hmul0r.
  pose proof (proj1 (Nat.eqb_eq (ord16b ((8 * k + 1) * (2 * k + 1)))
    (Nat.lcm (ord16b (8 * k + 1)) (ord16b (2 * k + 1))))
    (ctb_booleq_to_eq _ _ Hmul1)) as Hmul1r.
  pose proof (proj1 (Nat.eqb_eq (ord16b ((8 * k + 5) * (4 * k + 3)))
    (Nat.lcm (ord16b (8 * k + 5)) (ord16b (4 * k + 3))))
    (ctb_booleq_to_eq _ _ Hmul2)) as Hmul2r.
  apply eqb_true_intro.
  rewrite Hassoc2.
  unfold lcm4.
  rewrite <- (Nat.lcm_assoc (Nat.lcm (ord16b (8 * k + 1)) (ord16b (2 * k + 1)))
                            (ord16b (8 * k + 5)) (ord16b (4 * k + 3))).
  rewrite Hmul0r, Hmul1r, Hmul2r.
  reflexivity.
Defined.
