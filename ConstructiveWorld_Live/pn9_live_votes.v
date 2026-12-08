(* ========================================================================= *)
(* Mission:        BBP live-vote anti-freeze core, first level of the        *)
(*                 live-vote picture.  In the Bailey-Borwein-Plouffe vote    *)
(*                 picture the k-th vote of pi = sum_k 16^(-k) * a_k         *)
(*                 carries the four fractions 4/(8k+1), 2/(8k+4), 1/(8k+5),  *)
(*                 1/(8k+6); a vote freezes when the scaled numerator        *)
(*                 c * 16^ell is divisible by its denominator 8k+j.  This    *)
(*                 leaf proves that no freeze ever occurs: for every         *)
(*                 k >= 1 and every ell, each denominator (or its odd        *)
(*                 part) is odd and strictly above one, hence divides no     *)
(*                 power of two.  The conjunctive face merges the four       *)
(*                 branch theorems into one boolean statement.  The          *)
(*                 head-vote denominator face and the Stoneham comparison    *)
(*                 face belong to upstream leaves and are out of scope.      *)
(* Dependencies:   Rocq standard library only (PeanoNat); no leaf of this    *)
(*                 sandbox is required.                                      *)
(* References:     Bailey, Borwein, Plouffe, On the rapid computation of     *)
(*                 various polylogarithmic constants, Math. Comp. 66         *)
(*                 (1997) 903-913.                                           *)
(* Constructivity: All six certified statement faces are boolean equations   *)
(*                 on nat with explicit universal arithmetic premises;       *)
(*                 proofs combine a parity induction on powers of two,       *)
(*                 explicit divisibility transfer lemmas and the gcd         *)
(*                 family of the standard library; no nonconstructive        *)
(*                 principle and no solver closes any theorem; support       *)
(*                 lemmas carry witness faces for divisibility; every        *)
(*                 proof ends in Defined.                                    *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" pn9_live_votes.v                     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------ *)
(* Elementary cancellation and order facts used by the vote chain.     *)
(* ------------------------------------------------------------------ *)

(* A product equals one only when the right factor is one. *)
Lemma mul_eq_1_left :
  forall (z d : nat), 1 = z * d -> d = 1.
Proof.
  intros z d H.
  destruct z as [|z'].
  - simpl in H. discriminate H.
  - destruct d as [|d'].
    + simpl in H. rewrite Nat.mul_0_r in H. discriminate H.
    + simpl in H. injection H as H0.
      destruct d' as [|d''].
      * reflexivity.
      * simpl in H0. discriminate H0.
Defined.

(* Doubling on the left is injective. *)
Lemma two_mul_inj :
  forall (x y : nat), 2 * x = 2 * y -> x = y.
Proof.
  intros x y H.
  assert (Hx : Nat.div2 (2 * x) = x) by apply Nat.div2_double.
  assert (Hy : Nat.div2 (2 * y) = y) by apply Nat.div2_double.
  rewrite <- Hx, <- Hy.
  rewrite H.
  reflexivity.
Defined.

(* Adding a nonnegative summand preserves the lower bound. *)
Lemma le_keep_add :
  forall (n m p : nat), n <= m -> n <= m + p.
Proof.
  intros n m p H.
  induction p as [|p' IH].
  - rewrite Nat.add_0_r. exact H.
  - rewrite Nat.add_succ_r. apply le_S. exact IH.
Defined.

(* A number never exceeds itself shifted by an arbitrary summand. *)
Lemma le_add_right :
  forall (n m : nat), n <= m + n.
Proof.
  intros n m.
  induction m as [|m' IH].
  - rewrite Nat.add_0_l. apply le_n.
  - simpl. apply le_S. exact IH.
Defined.

(* A scaled vote denominator with scale at least two and vote index at    *)
(* least one stays strictly above one.                                    *)
Lemma one_lt_scale_plus :
  forall (a k c : nat), Nat.leb 2 a = true -> Nat.leb 1 k = true ->
    Nat.ltb 1 (a * k + c) = true.
Proof.
  intros a k c Ha Hk.
  destruct k as [|k'].
  - simpl in Hk. discriminate Hk.
  - apply Nat.leb_le in Ha.
    rewrite Nat.mul_succ_r.
    assert (Hfin : Nat.leb 2 (a * k' + a + c) = true).
    { apply Nat.leb_le.
      rewrite <- Nat.add_assoc.
      apply (Nat.le_trans 2 (a + c)).
      - apply le_keep_add. exact Ha.
      - apply le_add_right. }
    exact Hfin.
Defined.

(* ------------------------------------------------------------------ *)
(* Parity of the four BBP vote denominators and their odd parts.       *)
(* ------------------------------------------------------------------ *)

(* An even scale times a free index plus an odd summand stays odd. *)
Lemma odd_even_scale_plus_odd :
  forall (a k c : nat), Nat.odd a = false -> Nat.odd c = true ->
    Nat.odd (a * k + c) = true.
Proof.
  intros a k c Ha Hc.
  rewrite Nat.odd_add, Nat.odd_mul, Ha, Hc.
  reflexivity.
Defined.

Lemma odd_8k_plus_1 :
  forall k : nat, Nat.odd (8 * k + 1) = true.
Proof.
  intros k. apply (odd_even_scale_plus_odd 8 k 1); reflexivity.
Defined.

Lemma odd_2k_plus_1 :
  forall k : nat, Nat.odd (2 * k + 1) = true.
Proof.
  intros k. apply (odd_even_scale_plus_odd 2 k 1); reflexivity.
Defined.

Lemma odd_8k_plus_5 :
  forall k : nat, Nat.odd (8 * k + 5) = true.
Proof.
  intros k. apply (odd_even_scale_plus_odd 8 k 5); reflexivity.
Defined.

Lemma odd_4k_plus_3 :
  forall k : nat, Nat.odd (4 * k + 3) = true.
Proof.
  intros k. apply (odd_even_scale_plus_odd 4 k 3); reflexivity.
Defined.

(* ------------------------------------------------------------------ *)
(* Denominator decompositions and the power-of-two face of 16^ell.     *)
(* ------------------------------------------------------------------ *)

Lemma denom_8k4_eq :
  forall k : nat, 8 * k + 4 = 4 * (2 * k + 1).
Proof.
  intros k.
  rewrite Nat.mul_add_distr_l, Nat.mul_assoc.
  reflexivity.
Defined.

Lemma denom_8k6_eq :
  forall k : nat, 8 * k + 6 = 2 * (4 * k + 3).
Proof.
  intros k.
  rewrite Nat.mul_add_distr_l, Nat.mul_assoc.
  reflexivity.
Defined.

Lemma scale4_two_two :
  forall x : nat, 4 * x = 2 * (2 * x).
Proof.
  intros x.
  rewrite Nat.mul_assoc.
  reflexivity.
Defined.

Lemma pow16_eq_pow2 :
  forall ell : nat, Nat.pow 16 ell = Nat.pow 2 (4 * ell).
Proof.
  intros ell.
  rewrite Nat.pow_mul_r.
  assert (H16 : Nat.pow 2 4 = 16) by reflexivity.
  rewrite H16.
  reflexivity.
Defined.

(* ------------------------------------------------------------------ *)
(* Divisibility bookkeeping: transitivity, zero remainder, and the     *)
(* transfer of a factor two across an odd divisor.                     *)
(* ------------------------------------------------------------------ *)

Lemma divide_chain :
  forall (a b c : nat), Nat.divide a b -> Nat.divide b c -> Nat.divide a c.
Proof.
  intros a b c H1 H2.
  destruct H1 as [x Hx].
  destruct H2 as [y Hy].
  exists (y * x).
  rewrite Hy, Hx, Nat.mul_assoc.
  reflexivity.
Defined.

(* A zero remainder exhibits the divisor-witness pair. *)
Lemma mod_zero_divide :
  forall (a b : nat), Nat.modulo a b = 0 -> Nat.divide b a.
Proof.
  intros a b H.
  assert (Hdm := Nat.div_mod_eq a b).
  rewrite H in Hdm.
  rewrite Nat.add_0_r in Hdm.
  exists (a / b).
  rewrite (Nat.mul_comm (a / b) b).
  exact Hdm.
Defined.

(* If an odd d divides twice a value, it divides the value itself. *)
Lemma transfer_step :
  forall (t d z : nat), Nat.odd d = true -> 2 * t = z * d ->
    exists z', t = z' * d.
Proof.
  intros t d z Hod H.
  assert (Hed : Nat.even d = false).
  { rewrite <- Nat.negb_odd. rewrite Hod. reflexivity. }
  assert (Hpar : Nat.even (z * d) = Nat.even z).
  { rewrite Nat.even_mul. rewrite Hed.
    destruct (Nat.even z); reflexivity. }
  assert (Hez : Nat.even z = true).
  { rewrite <- Hpar. rewrite <- H. rewrite Nat.even_mul. reflexivity. }
  apply Nat.even_spec in Hez.
  destruct Hez as [z0 Hz0].
  rewrite Hz0 in H.
  rewrite <- Nat.mul_assoc in H.
  apply two_mul_inj in H.
  exists z0. exact H.
Defined.

(* The same transfer for the scale four of the first vote. *)
Lemma transfer_scale4 :
  forall (t d z : nat), Nat.odd d = true -> 4 * t = z * d ->
    exists z', t = z' * d.
Proof.
  intros t d z Hod H.
  rewrite scale4_two_two in H.
  destruct (transfer_step (2 * t) d z Hod H) as [z0 Hz0].
  destruct (transfer_step t d z0 Hod Hz0) as [z1 Hz1].
  exists z1. exact Hz1.
Defined.

(* ------------------------------------------------------------------ *)
(* The parity engine: an odd divisor of a power of two equals one.     *)
(* ------------------------------------------------------------------ *)

Lemma odd_div_pow2_eq1 :
  forall (s d z : nat), Nat.odd d = true -> Nat.pow 2 s = z * d -> d = 1.
Proof.
  induction s as [|s IH]; intros d z Hod H.
  - exact (mul_eq_1_left z d H).
  - rewrite Nat.pow_succ_r' in H.
    destruct (transfer_step (Nat.pow 2 s) d z Hod H) as [z1 Hz1].
    exact (IH d z1 Hod Hz1).
Defined.

(* ------------------------------------------------------------------ *)
(* Certified faces.  The general lemma rules out any odd denominator   *)
(* above one dividing a power of two; the four branch theorems carry   *)
(* each vote; the conjunctive face combines them.                      *)
(* ------------------------------------------------------------------ *)

Theorem odd_gt_one_not_dvd_pow2 :
  forall (m s : nat), 1 < m -> Nat.odd m = true ->
    Nat.eqb (Nat.modulo (Nat.pow 2 s) m) 0 = false.
Proof.
  intros m s Hm Hodd.
  apply Nat.eqb_neq.
  intros Hz.
  apply mod_zero_divide in Hz.
  assert (Hdv : Nat.divide m (Nat.pow 2 s)) by exact Hz.
  destruct Hz as [c Hc].
  destruct (Nat.gcd_divide_l m (Nat.pow 2 s)) as [g1 Hg1].
  assert (Hgcdodd : Nat.odd (Nat.gcd m (Nat.pow 2 s)) = true).
  { rewrite Hg1 in Hodd.
    rewrite Nat.odd_mul in Hodd.
    destruct (Nat.odd g1).
    - destruct (Nat.odd (Nat.gcd m (Nat.pow 2 s))).
      + reflexivity.
      + simpl in Hodd. discriminate Hodd.
    - simpl in Hodd. discriminate Hodd. }
  assert (Hgcd1 : Nat.gcd m (Nat.pow 2 s) = 1).
  { destruct (Nat.gcd_divide_r m (Nat.pow 2 s)) as [w Hw].
    exact (odd_div_pow2_eq1 s (Nat.gcd m (Nat.pow 2 s)) w Hgcdodd Hw). }
  assert (Hmg : Nat.divide m (Nat.gcd m (Nat.pow 2 s))).
  { apply (Nat.gcd_greatest m (Nat.pow 2 s) m).
    - exists 1. rewrite Nat.mul_1_l. reflexivity.
    - exact Hdv. }
  rewrite Hgcd1 in Hmg.
  destruct Hmg as [z Hz].
  rewrite (mul_eq_1_left z m Hz) in Hm.
  apply Nat.leb_le in Hm.
  vm_compute in Hm.
  discriminate Hm.
Defined.

Theorem bbp_antifreeze_j1 :
  forall (k ell : nat), 1 <= k ->
    Nat.eqb (Nat.modulo (4 * Nat.pow 16 ell) (8 * k + 1)) 0 = false.
Proof.
  intros k ell Hk.
  apply Nat.eqb_neq.
  intros Hz.
  apply mod_zero_divide in Hz.
  destruct Hz as [c Hc].
  assert (Hodd : Nat.odd (8 * k + 1) = true) by apply odd_8k_plus_1.
  assert (Hlow : Nat.ltb 1 (8 * k + 1) = true).
  { apply one_lt_scale_plus.
    - reflexivity.
    - apply Nat.leb_le. exact Hk. }
  destruct (transfer_scale4 (Nat.pow 16 ell) (8 * k + 1) c Hodd Hc) as [c1 Hc1].
  rewrite pow16_eq_pow2 in Hc1.
  rewrite (odd_div_pow2_eq1 (4 * ell) (8 * k + 1) c1 Hodd Hc1) in Hlow.
  vm_compute in Hlow.
  discriminate Hlow.
Defined.

Theorem bbp_antifreeze_j4 :
  forall (k ell : nat), 1 <= k ->
    Nat.eqb (Nat.modulo (2 * Nat.pow 16 ell) (8 * k + 4)) 0 = false.
Proof.
  intros k ell Hk.
  apply Nat.eqb_neq.
  intros Hz.
  apply mod_zero_divide in Hz.
  assert (Hodd : Nat.odd (2 * k + 1) = true) by apply odd_2k_plus_1.
  assert (Hlow : Nat.ltb 1 (2 * k + 1) = true).
  { apply one_lt_scale_plus.
    - reflexivity.
    - apply Nat.leb_le. exact Hk. }
  assert (Hdiv : Nat.divide (2 * k + 1) (8 * k + 4)).
  { exists 4. apply denom_8k4_eq. }
  assert (Htrans : Nat.divide (2 * k + 1) (2 * Nat.pow 16 ell)).
  { apply (divide_chain (2 * k + 1) (8 * k + 4) (2 * Nat.pow 16 ell)).
    - exact Hdiv.
    - exact Hz. }
  destruct Htrans as [w Hw].
  destruct (transfer_step (Nat.pow 16 ell) (2 * k + 1) w Hodd Hw) as [w1 Hw1].
  rewrite pow16_eq_pow2 in Hw1.
  rewrite (odd_div_pow2_eq1 (4 * ell) (2 * k + 1) w1 Hodd Hw1) in Hlow.
  vm_compute in Hlow.
  discriminate Hlow.
Defined.

Theorem bbp_antifreeze_j5 :
  forall (k ell : nat), 1 <= k ->
    Nat.eqb (Nat.modulo (1 * Nat.pow 16 ell) (8 * k + 5)) 0 = false.
Proof.
  intros k ell Hk.
  apply Nat.eqb_neq.
  intros Hz.
  apply mod_zero_divide in Hz.
  destruct Hz as [c Hc].
  rewrite Nat.mul_1_l in Hc.
  assert (Hodd : Nat.odd (8 * k + 5) = true) by apply odd_8k_plus_5.
  assert (Hlow : Nat.ltb 1 (8 * k + 5) = true).
  { apply one_lt_scale_plus.
    - reflexivity.
    - apply Nat.leb_le. exact Hk. }
  rewrite pow16_eq_pow2 in Hc.
  rewrite (odd_div_pow2_eq1 (4 * ell) (8 * k + 5) c Hodd Hc) in Hlow.
  vm_compute in Hlow.
  discriminate Hlow.
Defined.

Theorem bbp_antifreeze_j6 :
  forall (k ell : nat), 1 <= k ->
    Nat.eqb (Nat.modulo (1 * Nat.pow 16 ell) (8 * k + 6)) 0 = false.
Proof.
  intros k ell Hk.
  apply Nat.eqb_neq.
  intros Hz.
  apply mod_zero_divide in Hz.
  destruct Hz as [c Hc].
  rewrite Nat.mul_1_l in Hc.
  assert (Hodd : Nat.odd (4 * k + 3) = true) by apply odd_4k_plus_3.
  assert (Hlow : Nat.ltb 1 (4 * k + 3) = true).
  { apply one_lt_scale_plus.
    - reflexivity.
    - apply Nat.leb_le. exact Hk. }
  assert (Hdiv : Nat.divide (4 * k + 3) (8 * k + 6)).
  { exists 2. apply denom_8k6_eq. }
  assert (Htrans : Nat.divide (4 * k + 3) (Nat.pow 16 ell)).
  { apply (divide_chain (4 * k + 3) (8 * k + 6) (Nat.pow 16 ell)).
    - exact Hdiv.
    - exists c. exact Hc. }
  destruct Htrans as [w Hw].
  rewrite pow16_eq_pow2 in Hw.
  rewrite (odd_div_pow2_eq1 (4 * ell) (4 * k + 3) w Hodd Hw) in Hlow.
  vm_compute in Hlow.
  discriminate Hlow.
Defined.

(* The conjunctive face: all four liveness booleans hold at once, where   *)
(* each vote is alive exactly when its zero-remainder probe reads false.  *)
Theorem all_votes_alive :
  forall (k ell : nat), 1 <= k ->
    andb
      (andb (Bool.eqb (Nat.eqb (Nat.modulo (4 * Nat.pow 16 ell) (8 * k + 1)) 0) false)
            (Bool.eqb (Nat.eqb (Nat.modulo (2 * Nat.pow 16 ell) (8 * k + 4)) 0) false))
      (andb (Bool.eqb (Nat.eqb (Nat.modulo (1 * Nat.pow 16 ell) (8 * k + 5)) 0) false)
            (Bool.eqb (Nat.eqb (Nat.modulo (1 * Nat.pow 16 ell) (8 * k + 6)) 0) false))
    = true.
Proof.
  intros k ell Hk.
  rewrite (bbp_antifreeze_j1 k ell Hk), (bbp_antifreeze_j4 k ell Hk),
          (bbp_antifreeze_j5 k ell Hk), (bbp_antifreeze_j6 k ell Hk).
  reflexivity.
Defined.
