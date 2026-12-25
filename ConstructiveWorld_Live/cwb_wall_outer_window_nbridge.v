(* ===================================================================== *)
(* File        : cwb_wall_outer_window_nbridge.v                         *)
(* Mission. N/nat bridge and gcd-lcm kit: Z.of_N/Z.to_N round trips,    *)
(*   the N.to_nat bridge and monotonicity, gcd commutativity and the    *)
(*   coprime-multiplication lemma, the divide-below and lcm             *)
(*   simplification lemmas, and the nat gcd/div/lcm transfer lemmas     *)
(*   (outer_gcd_transfer, outer_nat_div_transfer,                       *)
(*   outer_nat_lcm_transfer).                                           *)
(* Source. Lines 280-453 of the retired monolith                       *)
(*   cwb_wall_outer_window.v (892 lines, 42 statements), split into     *)
(*   five leaves; statement faces migrate verbatim.                     *)
(* Dependencies. Stdlib Bool, List, PeanoNat, Lia, Lqa, ZArith, NArith, *)
(*   QArith.QArith (self-contained require header). Every statement     *)
(*   consumes Stdlib names only. No leaf dependencies.                  *)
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

Local Open Scope Q_scope.

(* ==================== Section 4. The lcm machinery (G5-0) ==================== *)

Lemma outer_ZofN_ZtoN : forall z : Z, (0 <= z)%Z -> Z.of_N (Z.to_N z) = z.
Proof.
  intros z Hz. destruct z as [| zz | zz].
  - reflexivity.
  - reflexivity.
  - exfalso.
    assert (Hneg : (Zneg zz < 0)%Z) by apply Zlt_neg_0.
    lia.
Qed.

Lemma outer_ZtoN_of_nat : forall k : nat, Z.to_N (Z.of_nat k) = N.of_nat k.
Proof.
  intros [| k].
  - reflexivity.
  - cbn [Z.of_nat N.of_nat Z.to_N]. reflexivity.
Qed.

Lemma outer_N_Zto_nat_bridge : forall x : N, N.to_nat x = Z.to_nat (Z.of_N x).
Proof.
  intros [| p].
  - reflexivity.
  - cbn [N.to_nat Z.of_N Z.to_nat]. reflexivity.
Qed.

Lemma outer_Nto_nat_mono : forall x y : N,
  (x <= y)%N -> (N.to_nat x <= N.to_nat y)%nat.
Proof.
  intros x y Hxy.
  rewrite (outer_N_Zto_nat_bridge x), (outer_N_Zto_nat_bridge y).
  apply (proj1 (Z2Nat.inj_le (Z.of_N x) (Z.of_N y)
                  (proj1 (N2Z.inj_le 0%N x) (N.le_0_l x))
                  (proj1 (N2Z.inj_le 0%N y) (N.le_0_l y)))).
  apply (proj1 (N2Z.inj_le x y) Hxy).
Qed.

Lemma outer_gcd_comm_1 : forall a b : N, N.gcd a b = 1%N -> N.gcd b a = 1%N.
Proof.
  intros a b H.
  apply (N.divide_1_r (N.gcd b a)).
  apply N.divide_trans with (N.gcd a b).
  - apply N.gcd_greatest; [apply N.gcd_divide_r | apply N.gcd_divide_l].
  - rewrite H. apply N.divide_refl.
Qed.

Lemma outer_gcd_mul_dvd_1 : forall x y z : N,
  N.gcd x z = 1%N -> N.gcd y z = 1%N -> N.gcd (x * y) z = 1%N.
Proof.
  intros x y z Hxz Hyz.
  destruct (N.eq_dec (N.gcd (x * y) z) 1%N) as [H1 | HN1].
  - exact H1.
  - exfalso.
    set (d := N.gcd (x * y) z) in *.
    assert (Hdx1 : N.gcd d x = 1%N).
    { assert (Hgdx : (N.gcd d x | N.gcd x z)%N).
      { apply N.gcd_greatest.
        - apply N.gcd_divide_r.
        - apply N.divide_trans with d; [apply N.gcd_divide_l | unfold d;
                                         apply N.gcd_divide_r]. }
      rewrite Hxz in Hgdx.
        exact (N.divide_1_r (N.gcd d x) Hgdx). }
    assert (Hdy : (d | y)%N).
    { apply (N.gauss d x y).
      - unfold d. apply N.gcd_divide_l.
      - exact Hdx1. }
    assert (Hdgz : (d | N.gcd y z)%N)
      by (apply N.gcd_greatest; [exact Hdy | unfold d; apply N.gcd_divide_r]).
    rewrite Hyz in Hdgz.
    assert (Hd1 : d = 1%N) by (exact (N.divide_1_r d Hdgz)).
    rewrite Hd1 in HN1. lia.
Qed.

Lemma outer_divide_le : forall x y : N,
  (x | y)%N -> (1 <= y)%N -> (x <= y)%N.
Proof.
  intros x y Hd H1.
  destruct Hd as [t Ht].
  destruct (N.eq_dec t 0%N) as [Et0 | Et0].
  - rewrite Et0 in Ht. exfalso. lia.
  - assert (Ht1 : (1 <= t)%N) by lia.
    apply N.le_trans with (1 * x)%N.
    + rewrite N.mul_1_l. apply N.le_refl.
    + rewrite Ht. apply N.mul_le_mono_r. exact Ht1.
Qed.

Lemma outer_lcm_simplify : forall x L : N,
  (x | L)%N -> (1 <= L)%N -> N.lcm L x = L.
Proof.
  intros x L Hd H1.
  assert (Hx : x <> 0%N).
  { intro Hx0. destruct Hd as [t Ht]. rewrite Hx0, N.mul_0_r in Ht.
    rewrite Ht in H1. exfalso. lia. }
  assert (Hg : N.gcd L x = x%N).
  { apply N.divide_antisym.
    - exact (N.gcd_divide_r L x).
    - apply N.gcd_greatest; [exact Hd | apply N.divide_refl]. }
  unfold N.lcm. rewrite Hg.
  assert (Hxx : (x / x)%N = 1%N).
  { rewrite <- (N.mul_1_l x) at 1. rewrite N.div_mul by exact Hx. reflexivity. }
  rewrite Hxx. apply N.mul_1_r.
Qed.

Lemma outer_gcd_transfer : forall a b : nat,
  N.of_nat (Nat.gcd a b) = N.gcd (N.of_nat a) (N.of_nat b).
Proof.
  intros a b.
  destruct (Nat.gcd_divide_l a b) as [k Hk].
  destruct (Nat.gcd_divide_r a b) as [l Hl].
  pose proof (f_equal N.of_nat Hk) as HkN.
  rewrite Nat2N.inj_mul in HkN.
  pose proof (f_equal N.of_nat Hl) as HlN.
  rewrite Nat2N.inj_mul in HlN.
  apply N.divide_antisym.
  - apply N.gcd_greatest.
    + exists (N.of_nat k). exact HkN.
    + exists (N.of_nat l). exact HlN.
  - set (g := N.gcd (N.of_nat a) (N.of_nat b)) in *.
    pose proof (N.gcd_divide_l (N.of_nat a) (N.of_nat b)) as Hga.
    pose proof (N.gcd_divide_r (N.of_nat a) (N.of_nat b)) as Hgb.
    destruct Hga as [ma Hta]. destruct Hgb as [mb Htb].
    assert (Hna : Nat.divide (N.to_nat g) a).
    { exists (N.to_nat ma).
      rewrite <- (Nat2N.id a). rewrite Hta. rewrite N2Nat.inj_mul.
      reflexivity. }
    assert (Hnb : Nat.divide (N.to_nat g) b).
    { exists (N.to_nat mb).
      rewrite <- (Nat2N.id b). rewrite Htb. rewrite N2Nat.inj_mul.
      reflexivity. }
    pose proof (Nat.gcd_greatest a b (N.to_nat g) Hna Hnb) as Hgn.
    destruct Hgn as [mc Hmc].
    exists (N.of_nat mc).
    rewrite Hmc at 1. rewrite Nat2N.inj_mul. rewrite N2Nat.id.
    reflexivity.
Qed.

Lemma outer_nat_div_transfer : forall a b : nat, (0 < b)%nat ->
  N.of_nat (a / b)%nat = (N.of_nat a / N.of_nat b)%N.
Proof.
  intros a b Hb.
  apply N2Nat.inj.
  rewrite N2Nat.inj_div, !Nat2N.id. reflexivity.
Qed.

Lemma outer_nat_lcm_transfer : forall x y : nat, (0 < y)%nat ->
  N.of_nat (Nat.lcm x y) = N.lcm (N.of_nat x) (N.of_nat y).
Proof.
  intros x y Hy.
  assert (Hg : (0 < Nat.gcd x y)%nat).
  { pose proof (Nat.gcd_divide_r x y) as Hd.
    destruct Hd as [z Hz].
    assert (Hgz : (Nat.gcd x y <> 0)%nat).
    { intro Gc. rewrite Gc, Nat.mul_0_r in Hz. lia. }
    apply Nat.neq_0_lt_0. exact Hgz. }
  assert (Hd : (0 < y / Nat.gcd x y)%nat).
  { pose proof (Nat.gcd_divide_r x y) as Hd2.
    destruct Hd2 as [z Hz].
    assert (Hz1 : (1 <= z)%nat).
    { destruct z as [|z'].
      - rewrite Nat.mul_0_l in Hz. lia.
      - lia. }
    assert (Hley : (Nat.gcd x y <= y)%nat) by nia.
    apply Nat.div_str_pos. split.
    - exact Hg.
    - exact Hley. }
  change (Nat.lcm x y) with (Nat.mul x (Nat.div y (Nat.gcd x y))).
  change (N.lcm (N.of_nat x) (N.of_nat y))
    with (N.mul (N.of_nat x)
                (N.div (N.of_nat y) (N.gcd (N.of_nat x) (N.of_nat y)))).
  rewrite Nat2N.inj_mul.
  rewrite (outer_nat_div_transfer y (Nat.gcd x y) Hg).
  rewrite outer_gcd_transfer.
  reflexivity.
Qed.
