(* ===================================================================== *)
(* File        : cwb_wall_outer_window_pow_bridge.v                      *)
(* Mission. Pow bridge kit over N: the step-bits pin                    *)
(*   (outer_step_bits_at), pow monotonicity in the base                 *)
(*   (outer_pow_le_mono_base), the pow product split                    *)
(*   (outer_pow_mul_base), the exponent-multiplication reassociation    *)
(*   (outer_pow_expo_mul) and the nat pow transfer                      *)
(*   (outer_nat_pow_transfer).                                          *)
(* Source. Lines 658-712 of the retired monolith                       *)
(*   cwb_wall_outer_window.v (892 lines, 42 statements), split into     *)
(*   five leaves; statement faces migrate verbatim.                     *)
(* Dependencies. Leaf dep: cwb_wall_outer_window_defs                   *)
(*   (outer_step_bits). Remaining statements consume Stdlib names only. *)
(* Constructivity. Pure constructive face over nat, Z and N; no Reals and*)
(*   no classical imports; kernel-closed (Print Assumptions clean);     *)
(*   coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer than        *)
(*   source; registered in order.txt and _CoqProject.                   *)
(* Custodian. wall9 landing line.                                       *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the             *)
(*   -Q tree mapping; rc=0 gate, vo magic 436f7121 000160bc,         *)
(*   .vo newer than source (comment-only edits since build).         *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import ZArith NArith QArith.QArith.

Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_fseg_upper.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12.
Require Import cwb_wall_outer_ppow.
Require Import cwb_wall_outer_strip_base.
Require Import cwb_wall_outer_strip1024.
Require Import cwb_wall_outer_window_defs.

Local Open Scope Q_scope.

Lemma outer_step_bits_at : forall (m : nat) (q : Z),
  rsi_baseZ m = Some q -> outer_step_bits m = outer_capB outer_B q.
Proof.
  intros m q H. unfold outer_step_bits. rewrite H. reflexivity.
Qed.

Lemma outer_pow_le_mono_base : forall (b0 c0 k : N),
  (b0 <= c0)%N -> (N.pow b0 k <= N.pow c0 k)%N.
Proof.
  intros b0 c0 k Hbc.
  induction k as [| k IH] using N.peano_ind.
  - rewrite !N.pow_0_r. apply N.le_refl.
  - rewrite (N.pow_succ_r b0 k (N.le_0_l k)), (N.pow_succ_r c0 k (N.le_0_l k)).
    apply (N.le_trans _ (c0 * N.pow b0 k)%N).
    + apply N.mul_le_mono_r. exact Hbc.
    + apply (N.mul_le_mono_l (N.pow b0 k) (N.pow c0 k) c0). exact IH.
Qed.

Lemma outer_pow_mul_base : forall (a b k : N),
  (N.pow (a * b) k = N.pow a k * N.pow b k)%N.
Proof.
  intros a b k.
  induction k as [| k IH] using N.peano_ind.
  - rewrite !N.pow_0_r. reflexivity.
  - rewrite (N.pow_succ_r (a * b) k (N.le_0_l k)),
            (N.pow_succ_r a k (N.le_0_l k)),
            (N.pow_succ_r b k (N.le_0_l k)), IH.
    ring.
Qed.

Lemma outer_pow_expo_mul : forall (a b c : N),
  (N.pow a (b * c) = N.pow (N.pow a b) c)%N.
Proof.
  intros a b c.
  induction b as [| b IH] using N.peano_ind.
  - rewrite N.mul_0_l, !N.pow_0_r. rewrite N.pow_1_l. reflexivity.
  - rewrite N.mul_succ_l.
    rewrite (N.pow_add_r a (b * c) c).
    rewrite IH, (N.pow_succ_r a b (N.le_0_l b)).
    rewrite outer_pow_mul_base.
    rewrite (N.mul_comm (N.pow (N.pow a b) c) (N.pow a c)).
    reflexivity.
Qed.

Lemma outer_nat_pow_transfer : forall (a k : nat),
  N.of_nat (Nat.pow a k) = N.pow (N.of_nat a) (N.of_nat k).
Proof.
  intros a k.
  induction k as [| k IH].
  - reflexivity.
  - cbn [Nat.pow].
    rewrite Nat2N.inj_mul, IH, Nat2N.inj_succ.
    rewrite (N.pow_succ_r (N.of_nat a) (N.of_nat k) (N.le_0_l (N.of_nat k))).
    reflexivity.
Qed.
