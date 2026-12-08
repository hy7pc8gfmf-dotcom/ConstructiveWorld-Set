(* ========================================================================= *)
(* C_WMAX_nat_closed.v                                                       *)
(* Mission.  the sharp window-width upper bound in closed nat form:          *)
(*           wmax(N) = Nat.log2 (8*N-1) / 2, with the two-sided sharp        *)
(*           domain  2^(2W) < 8*N  iff  W <= wmax(N)  for N >= 1, plus the   *)
(*           negative-control sample N=15 (wmax 15 = 3; the rejected first   *)
(*           draft (log2 N + 2)/2 reads 2 there).                            *)
(* Dependencies.   pn0_carrier_toolbox (BoolEq bridges); Stdlib Bool         *)
(*                 PeanoNat Arith Lia.                                       *)
(* References.     c1-transfer-refine.md section 3.4 (face four, control     *)
(*                 C8 and correction 3); pinned scale pn10_COMMON_DATA.md    *)
(*                 section 1.                                                *)
(* Constructivity. zero assumption imports, Set-carried BoolEq faces,        *)
(*                 nat-only proofs end Defined.                              *)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                 *)
(*           -q -Q <sandbox> "" C_WMAX_nat_closed.v                          *)
(* ========================================================================= *)
Require Import C0_SetOrderQ pn0_carrier_toolbox.
From Stdlib Require Import Bool PeanoNat Arith Lia.

(* Binary power of two on nat, kept leaf-local (independent-leaf rule).     *)
Fixpoint pow2n (k : nat) : nat :=
  match k return nat with
  | 0%nat => 1%nat
  | S k'%nat => 2%nat * pow2n k'%nat
  end.

Definition wmax (N : nat) : nat := Nat.log2 (8 * N - 1) / 2.

Lemma pow2n_npow : forall k : nat, pow2n k = Nat.pow 2 k.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - cbn [pow2n Nat.pow]. rewrite IH. reflexivity.
Defined.

(* The two half-arithmetic bridges used by the sharp-domain proof.          *)
Lemma div_half_even : forall k : nat, (2 * k) / 2 = k%nat.
Proof.
  intro k. rewrite Nat.mul_comm. rewrite Nat.div_mul by lia. lia.
Defined.

Lemma div_half_odd : forall k : nat, (2 * k + 1) / 2 = k%nat.
Proof.
  intro k.
  replace (2 * k + 1)%nat with (k * 2 + 1)%nat by lia.
  rewrite Nat.div_add_l by lia.
  assert (Ehalf : 1 / 2 = 0%nat) by (apply Nat.div_small; lia).
  rewrite Ehalf. lia.
Defined.

Lemma half_le_iff : forall (m W : nat), (2 * W <= m)%nat <-> (W <= m / 2)%nat.
Proof.
  intro m. split; intro Hw.
  - destruct (Nat.Even_or_Odd m) as [[k Hm] | [k Hm]].
    + subst m. rewrite div_half_even. lia.
    + subst m. rewrite div_half_odd. lia.
  - destruct (Nat.Even_or_Odd m) as [[k Hm] | [k Hm]].
    + subst m. rewrite div_half_even in Hw. lia.
    + subst m. rewrite div_half_odd in Hw. lia.
Defined.

Lemma wmax_closed_iff : forall (N W : nat), (1 <= N)%nat ->
  (pow2n (2 * W) < 8 * N)%nat <-> (W <= wmax N)%nat.
Proof.
  intros N W HN. unfold wmax.
  assert (Hpos : (0 < 8 * N - 1)%nat) by lia.
  split.
  - intro Hlt.
    assert (Hle : (pow2n (2 * W) <= 8 * N - 1)%nat) by lia.
    rewrite pow2n_npow in Hle.
    apply (proj1 (Nat.log2_le_pow2 (8 * N - 1) (2 * W) Hpos)) in Hle.
    apply half_le_iff. exact Hle.
  - intro Hw.
    apply half_le_iff in Hw.
    apply (proj2 (Nat.log2_le_pow2 (8 * N - 1) (2 * W) Hpos)) in Hw.
    rewrite <- pow2n_npow in Hw. lia.
Defined.

(* The closed-form face: two-sided sharp domain carried by BoolEq.          *)
Theorem C_WMAX_nat_closed : forall (N W : nat), (1 <= N)%nat ->
  prod (BoolEq (Nat.ltb (pow2n (2 * W)) (8 * N)) true ->
        BoolEq (Nat.leb W (wmax N)) true)
       (BoolEq (Nat.leb W (wmax N)) true ->
        BoolEq (Nat.ltb (pow2n (2 * W)) (8 * N)) true).
Proof.
  intros N W HN. split.
  - intro HB.
    pose proof (ctb_booleq_to_eq _ _ HB) as Hb.
    pose proof (proj1 (Nat.ltb_lt _ _) Hb) as Hlt.
    apply ctb_eq_to_booleq. apply (proj2 (Nat.leb_le W (wmax N))).
    exact (proj1 (wmax_closed_iff N W HN) Hlt).
  - intro HB.
    pose proof (ctb_booleq_to_eq _ _ HB) as Hb.
    pose proof (proj1 (Nat.leb_le _ _) Hb) as Hle.
    apply ctb_eq_to_booleq. apply (proj2 (Nat.ltb_lt (pow2n (2 * W)) (8 * N))).
    exact (proj2 (wmax_closed_iff N W HN) Hle).
Defined.

(* Negative-control backing sample (control C8): N = 15 gives wmax 15 = 3;  *)
(* the rejected first-draft form (Nat.log2 N + 2)/2 reads 2 there.          *)
Lemma wmax_sample_15 : BoolEq (Nat.eqb (wmax 15) 3) true.
Proof. apply ctb_eq_to_booleq. vm_compute. reflexivity. Defined.

Print Assumptions C_WMAX_nat_closed.
Print Assumptions wmax_closed_iff.
Print Assumptions half_le_iff.
Print Assumptions pow2n_npow.
Print Assumptions wmax_sample_15.

From Stdlib Require Import Extraction.
Separate Extraction wmax C_WMAX_nat_closed wmax_sample_15.
