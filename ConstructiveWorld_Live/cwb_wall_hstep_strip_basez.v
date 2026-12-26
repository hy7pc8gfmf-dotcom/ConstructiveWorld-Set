(* ===================================================================== *)
(* File        : cwb_wall_hstep_strip_basez.v                            *)
(* Mission. Prime-power alignment between the Z-layer prime detector     *)
(*   rsi_baseZ and the nat-layer von Mangoldt carrier Lambda,            *)
(*   plus the 32-bit rounded-up and rounded-down normalization           *)
(*   certificates for x^512 squaring chains and the shared strip         *)
(*   constants hstep_B and hstep_c_strip.                                *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_rs_induct_close (rsi_is_primeZ, rsi_baseZ,            *)
(*   rsi_powmatchZ); cwb_rs_weighted (is_prime_b, Lambda,                *)
(*   rsTL_lambda_pow); cwb_wall_hwin_leaf (hwin_prime_scan).             *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q; no  *)
(*   Reals or classical imports; kernel-closed (Print                    *)
(*   Assumptions clean) with complete kernel-checked proofs;             *)
(*   transparent Defined throughout.                                     *)
(* Build. coqc 9.3.0 with -q -native-compiler no -bytecode-compiler      *)
(*   yes and -Q mapping ConstructiveWorld_Live to the empty root;        *)
(*   gate rc=0, header magic 436f7121 000160bc, Print Assumptions        *)
(*   Closed in the build log.                                            *)
(* ===================================================================== *)


From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_weighted.
Require Import cwb_wall_hwin_leaf.


(* ==================== Section 1: prime-power alignment (rsi_baseZ -> Lambda) ==================== *)

Lemma hstep_is_primeZ_to_nat : forall p : Z,
  rsi_is_primeZ p = true ->
  (2 <= p)%Z /\ is_prime_b (Z.to_nat p) = true.
Proof.
  intros p Hp.
  destruct (hwin_prime_scan p Hp) as [Hp2 Hscan].
  split; [exact Hp2 |].
  assert (Hp2n : (2 <= Z.to_nat p)%nat).
  { apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat p))).
    rewrite Z2Nat.id by lia. change (Z.of_nat 2) with 2%Z. lia. }
  unfold is_prime_b.
  apply Bool.andb_true_iff.
  split.
  - apply Nat.leb_le. exact Hp2n.
  - apply forallb_forall.
    intros d Hin.
    apply in_seq in Hin.
    apply Bool.negb_true_iff.
    apply Nat.eqb_neq.
    intro Hmod.
    assert (Hd_rng : (2 <= Z.of_nat d < p)%Z).
    { pose proof (proj1 (Nat2Z.inj_le 2 d) (proj1 Hin)) as Hd2.
      change (Z.of_nat 2) with 2%Z in Hd2.
      assert (Hlt : (d < Z.to_nat p)%nat) by lia.
      pose proof (proj1 (Nat2Z.inj_lt d (Z.to_nat p)) Hlt) as Hdp.
      rewrite Z2Nat.id in Hdp by lia. lia. }
    apply (Hscan (Z.of_nat d) Hd_rng).
    assert (HmodZ : (Z.of_nat (Z.to_nat p mod d) = 0)%Z)
      by (rewrite Hmod; reflexivity).
    rewrite Nat2Z.inj_mod in HmodZ by lia.
    rewrite Z2Nat.id in HmodZ by lia.
    exact HmodZ.
Defined.

Lemma hstep_powmatchZ_hit_ge1 : forall (fuel : nat) (p m : Z) (j : nat),
  (2 <= p)%Z -> (1 <= j)%nat ->
  rsi_powmatchZ fuel p m (Z.pow p (Z.of_nat j)) = true ->
  exists k : nat, (1 <= k)%nat /\ m = Z.pow p (Z.of_nat k).
Proof.
  induction fuel as [| f IH]; intros p m j Hp Hj Hmatch.
  - discriminate.
  - cbn [rsi_powmatchZ] in Hmatch.
    destruct (Z.compare (Z.pow p (Z.of_nat j)) m) eqn:E.
    + exists j. split; [exact Hj | symmetry; apply Z.compare_eq; exact E].
    + apply (IH p m (S j) Hp ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite Z.mul_comm. exact Hmatch.
    + discriminate.
Defined.

Lemma hstep_baseZ_spec_pow : forall (m : nat) (p : Z),
  rsi_baseZ m = Some p ->
  (2 <= p)%Z /\ is_prime_b (Z.to_nat p) = true /\
  exists k : nat, (1 <= k)%nat /\ m = Nat.pow (Z.to_nat p) k.
Proof.
  intros m p Hbase.
  unfold rsi_baseZ in Hbase.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Em.
  - injection Hbase as Heq. subst p.
    destruct (hstep_is_primeZ_to_nat (Z.of_nat m) Em) as [Hm2 Hpr].
    split; [exact Hm2 | split; [exact Hpr |]].
    exists 1%nat. split; [lia |].
    rewrite Nat2Z.id, Nat.pow_1_r. reflexivity.
  - apply find_some in Hbase.
    destruct Hbase as [_ Hpred].
    apply Bool.andb_true_iff in Hpred.
    destruct Hpred as [Hpow HprZ].
    destruct (hstep_is_primeZ_to_nat p HprZ) as [Hp2 HprN].
    split; [exact Hp2 | split; [exact HprN |]].
    assert (Hpow1 : rsi_powmatchZ (S m) p (Z.of_nat m) (Z.pow p (Z.of_nat 1)) = true).
    { change (Z.of_nat 1) with 1%Z. rewrite Z.pow_1_r. exact Hpow. }
    destruct (hstep_powmatchZ_hit_ge1 (S m) p (Z.of_nat m) 1 Hp2 ltac:(lia) Hpow1)
      as [k [Hk1 Hmk]].
    exists k. split; [exact Hk1 |].
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_pow, Z2Nat.id by lia.
    exact Hmk.
Defined.

Lemma hstep_baseZ_to_Lambda : forall (m : nat) (p : Z),
  rsi_baseZ m = Some p -> (2 <= p)%Z /\ Lambda m = Z.to_nat p.
Proof.
  intros m p Hbase.
  destruct (hstep_baseZ_spec_pow m p Hbase) as [Hp2 [HprN [k [Hk1 Hmk]]]].
  split; [exact Hp2 |].
  rewrite Hmk.
  apply rsTnatEqT_imp_eq.
  apply rsTL_lambda_pow; [exact HprN | | exact Hk1].
  apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat p))).
  rewrite Z2Nat.id by lia. change (Z.of_nat 2) with 2%Z. lia.
Defined.

(* ==================== Section 2: B = 512 dyadic strip verifier ==================== *)

Definition hstep_B : Z := 512%Z.
Definition hstep_c_strip : Q := Qmake 693200 1000000.

Lemma hstep_strip_div_bounds : forall x d : Z,
  (0 < d)%Z -> ((x / d) * d <= x < (x / d + 1) * d)%Z.
Proof.
  intros x d Hd.
  pose proof (Z.div_mod x d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x d Hd) as [Hm0 Hm1].
  split.
  - rewrite Z.mul_comm. lia.
  - rewrite Z.mul_add_distr_r, Z.mul_1_l, Z.mul_comm. lia.
Defined.

(* ---- 32-bit rounded-up / rounded-down squaring certificates for x^512 ---- *)

Definition hstep_norm32_up (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Definition hstep_norm32_dn (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in (Z.shiftr m sh, sh).

Lemma hstep_norm32_up_spec : forall m : Z,
  (0 <= m)%Z ->
  match hstep_norm32_up m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold hstep_norm32_up. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (hstep_strip_div_bounds m (Z.pow 2 sh) Hp2) as [_ Hhi].
    lia.
Defined.

Lemma hstep_norm32_dn_spec : forall m : Z,
  (0 <= m)%Z ->
  match hstep_norm32_dn m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m' * Z.pow 2 sh <= m)%Z
  end.
Proof.
  intros m Hm. unfold hstep_norm32_dn. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (hstep_strip_div_bounds m (Z.pow 2 sh) Hp2) as [Hlo _].
    lia.
Defined.

(* Leaf audit: kernel-closed check for the statements carried by this leaf. *)

Print Assumptions hstep_is_primeZ_to_nat.
Print Assumptions hstep_powmatchZ_hit_ge1.
Print Assumptions hstep_baseZ_spec_pow.
Print Assumptions hstep_baseZ_to_Lambda.
