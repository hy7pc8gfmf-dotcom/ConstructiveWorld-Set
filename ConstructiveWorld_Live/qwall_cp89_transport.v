(* ===================================================================== *)
(* File.         qwall_cp89_transport.v                                  *)
(* Mission.      Leaf L3 of the qwall_cp89 split, recast from the        *)
(*               retired pre-split file qwall_cp89.v: the nat-to-N fold  *)
(*               migration statements, the N-to-nat order transport      *)
(*               qw_le_nat_of_N, the monotone step                       *)
(*               qwall_cp89_mono_transport and the corollary             *)
(*               qwall_cp89_rs12_from_form.                              *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;      *)
(*               cwb_wall_cp89 (hl_le_t, hl_lcm_upto, wallcp89_B/M);     *)
(*               cp89_lcm_kit_leaf_lcm, qwall_cp89_pins.                 *)
(* References.   qwall_cp89.v Sections 1b, 3, 4 (retired);               *)
(*               cwb_wall_cp89.v:159-178,184 (transport lemmas).         *)
(* Constructivity. pure constructive; nat and N; no Reals and no         *)
(*                classical principles; qwall_cp89_mono_transport and    *)
(*                qwall_cp89_rs12_from_form are transparent Defined,     *)
(*                the helper statements carry Qed.                       *)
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

Require Import qwall_cp89_pins.
Require Import cwb_wall_cp89.
Require Import cp89_lcm_kit_leaf_lcm.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 1b. The local nat-to-N fold migration.  The donor faces       *)
(* xfer_gcd_transfer, xfer_nat_div_transfer, xfer_nat_lcm_transfer and   *)
(* xfer_hl_bridge live in the kit module cwb_wall_xfer_lcm_fold          *)
(* (directory work/kit), which is not in the require closure of this     *)
(* leaf.  The four faces are recast here verbatim from the donor proofs  *)
(* (gcd transfer, division transfer, lcm-step transfer, fold migration)  *)
(* as local helpers, so the band scan and the N face close on their own  *)
(* require closure.  The fold migration is restated from the lcm_upto    *)
(* successor lemma of cp89_lcm_kit_leaf_lcm instead of the kit lcm_nat   *)
(* fold; the delivered statement is identical.                           *)
(* ===================================================================== *)

Local Lemma qw_xfer_gcd_transfer : forall a b : nat,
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

Local Lemma qw_xfer_nat_div_transfer : forall a b : nat, (0 < b)%nat ->
  N.of_nat (a / b) = (N.of_nat a / N.of_nat b)%N.
Proof.
  intros a b Hb.
  apply N2Nat.inj.
  rewrite N2Nat.inj_div, !Nat2N.id. reflexivity.
Qed.

Local Lemma qw_xfer_nat_lcm_transfer : forall x y : nat,
  (0 < y)%nat ->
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
  rewrite (qw_xfer_nat_div_transfer y (Nat.gcd x y) Hg).
  rewrite qw_xfer_gcd_transfer.
  reflexivity.
Qed.

Lemma qw_hl_bridge : forall n : nat,
  hl_lcm_upto n = N.to_nat (lcm_upto (N.of_nat n)).
Proof.
  intro n.
  assert (H : N.of_nat (hl_lcm_upto n) = lcm_upto (N.of_nat n)).
  { induction n as [|k IH].
    - reflexivity.
    - cbn [hl_lcm_upto].
      rewrite qw_xfer_nat_lcm_transfer by lia.
      rewrite IH.
      replace (N.of_nat (S k)) with (N.succ (N.of_nat k)) by lia.
      rewrite lcm_upto_succ.
      reflexivity. }
  apply Nat2N.inj.
  rewrite N2Nat.id.
  exact H.
Qed.

(* the monotone N-to-nat order transport, via the compare identity. *)
Lemma qw_le_nat_of_N : forall a b : N,
  (a <= b)%N -> (N.to_nat a <= N.to_nat b)%nat.
Proof.
  intros a b Hab.
  destruct (N.compare_spec a b) as [Heq | Hlt | Hgt].
  - rewrite Heq. apply Nat.le_refl.
  - apply Nat.lt_le_incl.
    apply (proj1 (Nat.compare_lt_iff (N.to_nat a) (N.to_nat b))).
    rewrite <- N2Nat.inj_compare.
    apply (proj2 (N.compare_lt_iff a b)).
    exact Hlt.
  - exfalso. unfold N.le in Hab. apply Hab.
    apply (proj2 (N.compare_gt_iff a b)). exact Hgt.
Qed.

(* ===================================================================== *)
(* Section 3. The exact monotone transport: the canonical strong form    *)
(* to the 65^n face.  The form multiplies both sides by (10^10)^n;       *)
(* cancelling that shared factor after the monotone step of the base is  *)
(* pure nat algebra, exact at every step.                                *)
(* ===================================================================== *)

Theorem qwall_cp89_mono_transport : forall n : nat,
  hl_le_t (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n)
          (Nat.pow wallcp89_M n) ->
  hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 65 n).
Proof.
  intros n H.
  assert (Hle : hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n
                <= Nat.pow wallcp89_M n)
    by exact (hl_le_t_to_le _ _ H).
  (* Set-carried goal: the case analysis uses the boolean Nat.leb, which  *)
  (* eliminates into Set; the Prop or of Nat.le_gt_cases cannot.  The     *)
  (* branch facts match the le_gt_cases form: the true branch gives       *)
  (* hl_lcm_upto (4 * n) <= Nat.pow 65 n, the false branch gives the      *)
  (* strict reversal Nat.pow 65 n < hl_lcm_upto (4 * n).                  *)
  destruct (Nat.leb (hl_lcm_upto (4 * n)) (Nat.pow 65 n)) eqn:Hb.
  - apply Nat.leb_le in Hb. exact (hl_le_to_le_t _ _ Hb).
  - exfalso. apply Nat.leb_gt in Hb.
    assert (HB : (0 < wallcp89_B)%nat)
      by (pose proof wallcp89_B_ge_2466; lia).
    assert (HBn : (0 < Nat.pow wallcp89_B n)%nat).
    { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
    assert (Hmul : Nat.pow 65 n * Nat.pow wallcp89_B n
                   < hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n).
    { apply (proj1 (Nat.mul_lt_mono_pos_r (Nat.pow wallcp89_B n)
                     (Nat.pow 65 n) (hl_lcm_upto (4 * n)) HBn)).
      exact Hb. }
    rewrite (wallcp89_mul_pow_distr 65 wallcp89_B n) in Hmul.
    (* The strict base bound: wallcp89_M = 65 * 10^10 - 1233 < 65 * 10^10. *)
    (* The bound goes through Nat.sub_lt, whose two side conditions stay   *)
    (* free of nat subtraction: lia's reification of a goal that still     *)
    (* contains a subtraction raises a Nat.leb side condition whose iota   *)
    (* evaluation would expand 65 * Nat.pow 10 10 as a unary nat.  nia     *)
    (* keeps Nat.pow 10 10 opaque, the same pattern as in qwall_cp89_pins. *)
    assert (HMle : wallcp89_M <= 65 * wallcp89_B).
    { unfold wallcp89_M.
      assert (Hp : (1233 <= Nat.pow 10 10)%nat).
      { apply Nat.le_trans with (Nat.pow 10 5).
        - apply Nat.leb_le. vm_compute. reflexivity.
        - apply Nat.pow_le_mono_r; lia. }
      assert (H1233 : (1233 <= 65 * Nat.pow 10 10)%nat).
      { apply Nat.le_trans with (Nat.mul 1 (Nat.pow 10 10)).
        - rewrite Nat.mul_1_l. exact Hp.
        - apply Nat.mul_le_mono_r. lia. }
      apply Nat.lt_le_incl. apply Nat.sub_lt.
      - exact H1233.
      - lia. }
    (* The bases differ on the two sides (wallcp89_M vs 65 * wallcp89_B),  *)
    (* so the bound goes through the base-monotone Nat.pow_le_mono_l.  The *)
    (* exponent-monotone Nat.pow_le_mono_r must not be applied here: its   *)
    (* unifier assigns the base evar from the left side and then chases    *)
    (* wallcp89_M against 65 * wallcp89_B by delta, evaluating the         *)
    (* subtraction against 65 * 10^10 in unary nat.                        *)
    assert (Hle2 : Nat.pow wallcp89_M n <= Nat.pow (65 * wallcp89_B) n).
    { apply Nat.pow_le_mono_l. exact HMle. }
    assert (Hlt1 : Nat.pow (65 * wallcp89_B) n < Nat.pow wallcp89_M n).
    { apply (Nat.lt_le_trans _ (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n)).
      - exact Hmul.
      - exact Hle. }
    apply (Nat.lt_irrefl (Nat.pow (65 * wallcp89_B) n)).
    apply (Nat.lt_le_trans (Nat.pow (65 * wallcp89_B) n)
                           (Nat.pow wallcp89_M n)).
    + exact Hlt1.
    + exact Hle2.
Defined.

(* Corollary statement: the statement compiled as wall_S_rs12 in         *)
(* qwall_rs12.v follows strictly from the canonical premise (128 <=      *)
(* wallcp89_B = 10^10 pointwise, and wallcp89_M rewritten to the         *)
(* decimal literal by qw_pin_M_eq).                                      *)
Theorem qwall_cp89_rs12_from_form : wall_S_cp89_form ->
  forall n : nat, 3001 <= n ->
    hl_le_t (hl_lcm_upto (4 * n) * Nat.pow 128 n)
            (Nat.pow 649999998767 n).
Proof.
  intros Hform n Hn. specialize (Hform n Hn).
  apply hl_le_to_le_t. apply hl_le_t_to_le in Hform.
  transitivity (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n).
  - apply Nat.mul_le_mono_l. apply Nat.pow_le_mono_l;
      exact qw_pin_B_128.
  - rewrite qw_pin_M_eq in Hform. exact Hform.
Defined.

(* ==================== the assumption audit ==================== *)

Print Assumptions qwall_cp89_mono_transport.
Print Assumptions qwall_cp89_rs12_from_form.
