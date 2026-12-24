(* ===================================================================== *)
(* File.         qwall_cp89_pins.v                                       *)
(* Mission.      Leaf L1 of the qwall_cp89 split: the constant bounds.   *)
(*               The constant 649999998767 reaches Z through the         *)
(*               decimal evaluator, never through unary nat.  Proved     *)
(*               here: qw_pin_M_eq (wallcp89_M = 65 * 10^10 - 1233, the  *)
(*               strict bound behind the monotone step) and              *)
(*               qw_pin_B_128 (128 <= wallcp89_B = 10^10).               *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;      *)
(*               cwb_wall_cp89 (wallcp89_B, wallcp89_M).                 *)
(* References.   qwall_cp89.v Section 1 (the source of both bounds,      *)
(*               retired); cwb_wall_cp89.v:122-124 (the B and M          *)
(*               definitions).                                           *)
(* Constructivity. pure constructive; nat with a Z bridge for the        *)
(*                decimal constant only; no Reals and no classical       *)
(*                principles; both bounds are Prop proof bridges and     *)
(*                carry Qed.                                             *)
(* Build.        coqc -native-compiler no -bytecode-compiler yes -q,     *)
(*               passing -Q <root> with the empty logical prefix for     *)
(*               each root: ., ../tailchain-*,                           *)
(*               ../confluence-base-*/zero-axiom-leaves,                 *)
(*               ../confluence-base-*/shared-leaf, ../s6-*,              *)
(*               ../tailchain-*/p2leaves, kit/kit (shell globs, one      *)
(*               directory each), then this file.                        *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import List.

Require Import cwb_wall_cp89.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 1. Constant bounds.  The constant 649999998767 is             *)
(* transported through the decimal evaluator into Z, never evaluated in  *)
(* unary nat.                                                            *)
(* ===================================================================== *)

Fixpoint qw_Z_of_uint_acc (d : Decimal.uint) (acc : Z) : Z :=
  match d with
  | Decimal.Nil => acc
  | Decimal.D0 d0 => qw_Z_of_uint_acc d0 (10 * acc)%Z
  | Decimal.D1 d0 => qw_Z_of_uint_acc d0 (10 * acc + 1)%Z
  | Decimal.D2 d0 => qw_Z_of_uint_acc d0 (10 * acc + 2)%Z
  | Decimal.D3 d0 => qw_Z_of_uint_acc d0 (10 * acc + 3)%Z
  | Decimal.D4 d0 => qw_Z_of_uint_acc d0 (10 * acc + 4)%Z
  | Decimal.D5 d0 => qw_Z_of_uint_acc d0 (10 * acc + 5)%Z
  | Decimal.D6 d0 => qw_Z_of_uint_acc d0 (10 * acc + 6)%Z
  | Decimal.D7 d0 => qw_Z_of_uint_acc d0 (10 * acc + 7)%Z
  | Decimal.D8 d0 => qw_Z_of_uint_acc d0 (10 * acc + 8)%Z
  | Decimal.D9 d0 => qw_Z_of_uint_acc d0 (10 * acc + 9)%Z
  end.

Local Lemma qw_Z_of_nat_uint_acc : forall (d : Decimal.uint) (acc : nat),
  Z.of_nat (Nat.of_uint_acc d acc) = qw_Z_of_uint_acc d (Z.of_nat acc).
Proof.
  induction d as [|d IH|d IH|d IH|d IH|d IH|d IH|d IH|d IH|d IH|d IH];
    intro acc; cbn [Nat.of_uint_acc qw_Z_of_uint_acc];
    [reflexivity | ..];
    rewrite IH, ?Nat2Z.inj_succ, Nat.tail_mul_spec, Nat2Z.inj_mul;
    f_equal; lia.
Qed.

Local Lemma qw_Z_of_M : Z.of_nat 649999998767 = 649999998767%Z.
Proof.
  unfold Nat.of_num_uint, Nat.of_uint.
  rewrite qw_Z_of_nat_uint_acc.
  vm_compute. reflexivity.
Qed.

Lemma qw_pin_M_eq : wallcp89_M = 649999998767.
Proof.
  unfold wallcp89_M.
  apply (proj1 (Nat2Z.inj_iff (65 * Nat.pow 10 10 - 1233) 649999998767)).
  assert (Hp : (1233 <= Nat.pow 10 10)%nat).
  { apply Nat.le_trans with (Nat.pow 10 5).
    - apply Nat.leb_le. vm_compute. reflexivity.
    - apply Nat.pow_le_mono_r; lia. }
  assert (Hle : (1233 <= 65 * Nat.pow 10 10)%nat) by nia.
  rewrite (Nat2Z.inj_sub (65 * Nat.pow 10 10) 1233 Hle).
  rewrite Nat2Z.inj_mul, Nat2Z.inj_pow.
  (* all evaluation below is Z-side binary: the Z power closes against   *)
  (* the binary literal by conversion, and the statement's RHS decimal   *)
  (* term folds through the qw_Z_of_M evaluator.                         *)
  replace (Z.of_nat 10 ^ Z.of_nat 10)%Z with 10000000000%Z by reflexivity.
  cbn [Z.of_nat].
  rewrite qw_Z_of_M.
  lia.
Qed.

(* the scale bound 128 <= wallcp89_B: reached through the small power    *)
(* 10^5 only, so 10^10 is never evaluated in unary.                      *)
Lemma qw_pin_B_128 : (128 <= wallcp89_B)%nat.
Proof.
  apply Nat.le_trans with (Nat.pow 10 5).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - unfold wallcp89_B. apply Nat.le_trans with (Nat.pow 10 10).
    + apply Nat.pow_le_mono_r; lia.
    + lia.
Qed.

(* ==================== the assumption audit ==================== *)

Print Assumptions qw_pin_M_eq.
Print Assumptions qw_pin_B_128.
