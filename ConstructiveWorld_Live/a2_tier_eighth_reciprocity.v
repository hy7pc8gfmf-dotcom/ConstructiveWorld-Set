(* ========================================================================= *)
(* Mission:        Clock leaf 5 (f1, ticket NMATH-EXEC-20261206, d1          *)
(*                 recipe): the tier-8 half-reduction face cast ONLY in the  *)
(*                 conditional EulerTwo premise form (pre-authorized        *)
(*                 isolation, pn10 SS2 P2 precedent).  The quadratic-       *)
(*                 reciprocity content is carried entirely by the explicit  *)
(*                 premise 2^((p-1)/2) = 1 mod p; this leaf adds only the   *)
(*                 pure exponent arithmetic 16^((p-1)/8) = 2^((p-1)/2)      *)
(*                 under p = 1 mod 8.  The unconditional form (Gauss-lemma  *)
(*                 counting route) is deliberately NOT grounded here.       *)
(* Dependencies:   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, Lia, List), *)
(*                 C0_SetOrderQ (BoolEq carrier).                           *)
(* References:     d1-clock-structure.md SS1.3 step 5 (two-layer law,       *)
(*                 reciprocity tier) and SS3 draft a2_tier_eighth_; pn10    *)
(*                 SS2 P2 conditional-EulerTwo-premise precedent; SHARED    *)
(*                 SS4 canonical name a2_tier_eighth_reciprocity.           *)
(* Constructivity: Zero assumption imports, zero Admitted, zero Coq.Reals.  The         *)
(*                 canonical face is Set-carried BoolEq and ends Defined.   *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" a2_tier_eighth_reciprocity.v        *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith Lia List.
Require Import C0_SetOrderQ.

Close Scope Q_scope.

(* 16^k is 2^(4k). *)
Lemma pow16_is_pow2 : forall k : nat, Nat.pow 16 k = Nat.pow 2 (4 * k).
Proof. intros k. rewrite Nat.pow_mul_r. replace (2 ^ 4) with 16 by reflexivity. reflexivity. Qed.

Lemma div8q8 : forall q : nat, (8 * q) / 8 = q.
Proof.
  intros q. pose proof (Nat.div_mod (8 * q) 8 ltac:(lia)) as H.
  assert (Hz : (8 * q) mod 8 = 0).
  { rewrite (Nat.mul_comm 8 q). rewrite Nat.Div0.mod_mul. reflexivity. }
  rewrite Hz in H. lia.
Qed.

Lemma div8q2 : forall q : nat, (8 * q) / 2 = 4 * q.
Proof.
  intros q. pose proof (Nat.div_mod (8 * q) 2 ltac:(lia)) as H.
  assert (Hz : (8 * q) mod 2 = 0).
  { replace (8 * q) with ((4 * q) * 2) by lia.
    rewrite Nat.Div0.mod_mul. reflexivity. }
  rewrite Hz in H. lia.
Qed.

Lemma eqb_true_intro : forall a b : nat, a = b -> BoolEq (Nat.eqb a b) true.
Proof. intros a b H. rewrite H. rewrite Nat.eqb_refl. apply booleq_refl. Defined.

Theorem a2_tier_eighth_reciprocity : forall p : nat,
  Nat.eqb (Nat.pow 2 ((p - 1) / 2) mod p) 1 = true ->
  Nat.eqb (p mod 8) 1 = true ->
  BoolEq (Nat.eqb (Nat.pow 16 ((p - 1) / 8) mod p) 1) true.
Proof.
  intros p Heuler Hmod8.
  assert (Hmod8z : p mod 8 = 1) by (apply Nat.eqb_eq; exact Hmod8).
  assert (Hdm : p = 8 * (p / 8) + p mod 8).
  { pose proof (Nat.div_mod p 8 ltac:(lia)) as H. lia. }
  assert (Hp1 : 1 <= p) by lia.
  assert (Hz8 : (p - 1) mod 8 = 0).
  { replace (p - 1) with (8 * (p / 8)) by lia.
    rewrite (Nat.mul_comm 8 (p / 8)).
    rewrite Nat.Div0.mod_mul. reflexivity. }
  assert (Hq : (p - 1) / 8 = p / 8).
  { replace (p - 1) with (8 * (p / 8)) by lia.
    rewrite div8q8. reflexivity. }
  assert (Hhalf : (p - 1) / 2 = 4 * ((p - 1) / 8)).
  { replace (p - 1) with (8 * (p / 8)) by lia.
    rewrite div8q2, div8q8. reflexivity. }
  apply eqb_true_intro.
  rewrite (pow16_is_pow2 ((p - 1) / 8)).
  rewrite <- Hhalf.
  apply Nat.eqb_eq. exact Heuler.
Defined.
