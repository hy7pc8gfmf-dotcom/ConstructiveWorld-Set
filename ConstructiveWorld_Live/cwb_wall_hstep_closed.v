(* ===================================================================== *)
(* File        : cwb_wall_hstep_closed.v                                 *)
(* Mission. final closure leaf for the Chebyshev psi recurrence step     *)
(*   cwb_wall_hstep_form (for all n >= 500000, rsi_psi_ub n <= rsi_QofN  *)
(*   n * rsil_slope1021 + rsi_psi_ub (n / 60)). Combines the pure        *)
(*   power-of-two right-hand side bound hstep_rhs_pow2 from              *)
(*   cwb_wall_hstep_wtu, the B = 512 per-prime logarithm pin             *)
(*   hstep_prime_lnub_B and prime-power alignment hstep_baseZ_to_Lambda  *)
(*   from cwb_wall_hstep_strip_basez, a mod-2 prime-power count sieve,   *)
(*   and the self-contained window telescope cwbh_reduce to discharge    *)
(*   cwb_wall_hstep_closed_thm with an empty premise set, plus           *)
(*   type-level verification against                                     *)
(*   cwb_rs_induct_leaf_crowns.psi_upper_all.                            *)
(* Statements. cwb_wall_hstep_form, cwbh_win, cwbh_reduce,               *)
(*   hstep_win_bits, hstep_win_cnt, hstep_win_bits_pow2,                 *)
(*   hstep_win_le_bits, hstep_win_cnt_mod2, hstep_margin_pin,            *)
(*   hstep_window_slope1021, cwb_wall_hstep_closed_thm,                  *)
(*   hstep_crowns_feed_check.                                            *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_rs_induct_close, cwb_rs_induct_leaf_analytic,         *)
(*   cwb_rs_induct_leaf_crowns, cwb_rs_weighted, cwb_wall_hwin_leaf,     *)
(*   cwb_wall_hstep_rec, cwb_wall_hstep_wtu,                             *)
(*   cwb_wall_hstep_strip_basez, cwb_wall_hstep_strip_applypin.          *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q;     *)
(*   zero Reals or classical imports; kernel-closed (Print Assumptions   *)
(*   clean) with complete kernel-checked proofs and no unchecked-cast    *)
(*   escapes; transparent Defined throughout.                            *)
(* Build. coqc 9.3.0 rc=0; magic 436f7121 000160bc; vo mtime > source.  *)
(* ===================================================================== *)

From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cwb_rs_induct_leaf_crowns.
Require Import cwb_rs_weighted.
Require Import cwb_wall_hwin_leaf.
Require Import cwb_wall_hstep_rec.
Require Import cwb_wall_hstep_wtu.
Require Import cwb_wall_hstep_strip_basez.
Require Import cwb_wall_hstep_strip_applypin.

Local Opaque Nat.of_num_uint hstep_csZ hstep_13smooth_base.

(* ==================== Section 0: self-contained target form & window reduction ==================== *)

Definition cwb_wall_hstep_form : Set :=
  forall n : nat, zzNatLeT 500000 n ->
    rsiQleT (rsi_psi_ub n)
      ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q).

Fixpoint cwbh_win (w c : nat) : Q :=
  match c with
  | O => 0%Q
  | S c' => (cwbh_win w c' + rsi_lambda_ub (w + S c'))%Q
  end.

Lemma cwbh_psi_telescope : forall w c : nat,
  (rsi_psi_ub (w + c) == rsi_psi_ub w + cwbh_win w c)%Q.
Proof.
  intros w c. induction c as [| c IH].
  - rewrite Nat.add_0_r. symmetry. apply Qplus_0_r.
  - cbn [cwbh_win].
    replace (w + S c)%nat with (S (w + c))%nat by lia.
    change (rsi_psi_ub (S (w + c)))
      with (rsi_psi_ub (w + c) + rsi_lambda_ub (S (w + c)))%Q.
    rewrite IH.
    replace (S (w + c))%nat with (w + S c)%nat by lia.
    symmetry. apply Qplus_assoc.
Defined.

Lemma cwbh_psi_split : forall n w : nat, (w <= n)%nat ->
  (rsi_psi_ub n == rsi_psi_ub w + cwbh_win w (n - w))%Q.
Proof.
  intros n w Hwn.
  assert (Hrw : n = (w + (n - w))%nat) by lia.
  rewrite Hrw at 1.
  exact (cwbh_psi_telescope w (n - w)).
Defined.

Theorem cwbh_reduce : forall n : nat,
  (cwbh_win (n / 60) (n - n / 60) <= rsi_QofN n * rsil_slope1021)%Q ->
  rsiQleT (rsi_psi_ub n)
    ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q).
Proof.
  intros n Hwinb.
  assert (Hwn : (n / 60 <= n)%nat)
    by (apply Nat.Div0.div_le_upper_bound; lia).
  pose proof (cwbh_psi_split n (n / 60) Hwn) as Hsp.
  apply rsi_le_imp_qleT.
  rewrite Hsp.
  rewrite (Qplus_comm (rsi_QofN n * rsil_slope1021)%Q
                      (rsi_psi_ub (n / 60))).
  apply (rsi_Qplus_le_compat (rsi_psi_ub (n / 60))
                             (rsi_psi_ub (n / 60))
                             (cwbh_win (n / 60) (n - n / 60))
                             (rsi_QofN n * rsil_slope1021)%Q).
  - apply Qle_refl.
  - exact Hwinb.
Defined.

(* ==================== Section 1: window bit-sum & count carriers ==================== *)

Fixpoint hstep_win_bits (w c : nat) : Z :=
  match c with
  | O => 0%Z
  | S c' =>
      (hstep_win_bits w c'
       + match rsi_baseZ (w + S c') with
         | Some p => Z.log2 (Z.pow p hstep_B)
         | None => 0%Z
         end)%Z
  end.

Fixpoint hstep_win_cnt (w c : nat) : nat :=
  match c with
  | O => 0%nat
  | S c' =>
      (hstep_win_cnt w c'
       + match rsi_baseZ (w + S c') with
         | Some _ => 1%nat
         | None => 0%nat
         end)%nat
  end.

Lemma hstep_win_bits_nonneg : forall w c : nat,
  (0 <= hstep_win_bits w c)%Z.
Proof.
  intros w c. induction c as [| c' IH].
  - cbn [hstep_win_bits]. lia.
  - cbn [hstep_win_bits].
    destruct (rsi_baseZ (w + S c')) as [p |].
    + pose proof (Z.log2_nonneg (Z.pow p hstep_B)) as Hlg. lia.
    + lia.
Defined.

Lemma hstep_win_bits_pow2 : forall w c : nat,
  (Z.pow 2 (hstep_win_bits w c)
   <= Z.pow (Z.of_nat (rsTL_prod (map Lambda (seq (S w) c)))) hstep_B)%Z.
Proof.
  intros w c. induction c as [| c' IH].
  - cbn [hstep_win_bits seq map rsTL_prod].
    change (Z.pow 2 0) with 1%Z.
    change (Z.of_nat 1) with 1%Z.
    rewrite Z.pow_1_l by (unfold hstep_B; lia).
    lia.
  - cbn [hstep_win_bits].
    rewrite seq_S, map_app, (rsTnatEqT_imp_eq _ _ (rsTL_prod_app _ _)).
    cbn [map rsTL_prod].
    replace (S w + c')%nat with (w + S c')%nat by lia.
    rewrite Nat.mul_1_r, Nat2Z.inj_mul, Z.pow_mul_l.
    destruct (rsi_baseZ (w + S c')) as [p |] eqn:Eb.
    + pose proof (hstep_baseZ_to_Lambda (w + S c') p Eb) as [Hp2 Hlam].
      rewrite Hlam, Z2Nat.id by lia.
      rewrite Z.pow_add_r by (first [apply hstep_win_bits_nonneg | apply Z.log2_nonneg]).
      apply Z.mul_le_mono_nonneg.
      * apply Z.pow_nonneg. lia.
      * exact IH.
      * apply Z.pow_nonneg. lia.
      * assert (HpB_pos : (0 < Z.pow p hstep_B)%Z)
          by (apply Z.pow_pos_nonneg; [lia | unfold hstep_B; lia]).
        destruct (Z.log2_spec (Z.pow p hstep_B) HpB_pos) as [Hlo _].
        exact Hlo.
    + rewrite Z.add_0_r.
      assert (Hlam1 : (1 <= Z.pow (Z.of_nat (Lambda (w + S c'))) hstep_B)%Z).
      { pose proof (rsTL_lambda_ge1 (w + S c')) as Hg1.
        assert (H1 : (1 <= Z.of_nat (Lambda (w + S c')))%Z) by lia.
        pose proof (Z.pow_le_mono_l 1%Z (Z.of_nat (Lambda (w + S c'))) hstep_B ltac:(lia)) as Hp1.
        rewrite Z.pow_1_l in Hp1 by (unfold hstep_B; lia). exact Hp1. }
      apply (Z.le_trans _ (Z.pow (Z.of_nat (rsTL_prod (map Lambda (seq (S w) c')))) hstep_B * 1)%Z).
      * rewrite Z.mul_1_r. exact IH.
      * apply Z.mul_le_mono_nonneg.
        -- apply Z.pow_nonneg. apply Nat2Z.is_nonneg.
        -- apply Z.le_refl.
        -- lia.
        -- exact Hlam1.
Defined.

Local Opaque rsTL_prod.

Lemma hstep_QofN_eq_QofZ : forall k : nat, rsi_QofN k = rsi_QofZ (Z.of_nat k).
Proof. intro k. reflexivity. Defined.

Lemma hstep_win_le_bits : forall w c : nat,
  (cwbh_win w c
   <= (rsi_QofZ (hstep_win_bits w c) + rsi_QofN (hstep_win_cnt w c))
      * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros w c. induction c as [| c' IH].
  - cbn [cwbh_win hstep_win_bits hstep_win_cnt].
    change (rsi_QofZ 0%Z) with 0%Q.
    change (rsi_QofN 0%nat) with 0%Q.
    lra.
  - cbn [cwbh_win hstep_win_bits hstep_win_cnt].
    unfold rsi_lambda_ub.
    destruct (rsi_baseZ (w + S c')) as [p |] eqn:Eb.
    + destruct (hstep_baseZ_to_Lambda (w + S c') p Eb) as [Hp2 _].
      pose proof (hstep_prime_lnub_B p Hp2) as Hln.
      assert (Hstep :
        (rsi_QofZ (hstep_win_bits w c' + Z.log2 (Z.pow p hstep_B))%Z
         + rsi_QofN (hstep_win_cnt w c' + 1)%nat
         == (rsi_QofZ (hstep_win_bits w c') + rsi_QofN (hstep_win_cnt w c'))
            + rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z)%Q).
      { rewrite !hstep_QofN_eq_QofZ, Nat2Z.inj_add.
        change (Z.of_nat 1) with 1%Z.
        rewrite !rsi_QofZ_add_eq. ring. }
      rewrite Hstep. lra.
    + rewrite Z.add_0_r, Nat.add_0_r. lra.
Defined.

(* ==================== Section 2: mod-2 prime-power count sieve ==================== *)

Lemma hstep_Z_odd_pow : forall (q : Z) (k : nat),
  (q mod 2 = 1)%Z -> (Z.pow q (Z.of_nat k) mod 2 = 1)%Z.
Proof.
  intros q k Hq. induction k as [| k' IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.div_mod q 2%Z ltac:(lia)) as Hq1.
    pose proof (Z.div_mod (Z.pow q (Z.of_nat k')) 2%Z ltac:(lia)) as Hk1.
    rewrite Hq in Hq1. rewrite IH in Hk1.
    set (u := (q / 2)%Z) in *.
    set (v := (Z.pow q (Z.of_nat k') / 2)%Z) in *.
    assert (Hmul : (q * Z.pow q (Z.of_nat k') = 1 + (2 * u * v + u + v) * 2)%Z)
      by (rewrite Hk1, Hq1; ring).
    rewrite Hmul, Z.mod_add by lia. reflexivity.
Defined.

Lemma hstep_even_baseZ_pow2 : forall (m : nat) (p : Z),
  rsi_baseZ m = Some p -> Nat.odd m = false ->
  Z.pow 2 (Z.log2 (Z.of_nat m)) = Z.of_nat m.
Proof.
  intros m p Hbase Hodd.
  destruct (hstep_baseZ_spec_pow m p Hbase) as [Hp2 [Hpr [k [Hk1 Hmk]]]].
  assert (Heven : Nat.even m = true).
  { unfold Nat.odd in Hodd. destruct (Nat.even m); [reflexivity | discriminate]. }
  destruct (proj1 (Nat.even_spec m) Heven) as [q Hq].
  assert (Hm_mod2 : (Z.of_nat m mod 2 = 0)%Z).
  { rewrite Hq, Nat2Z.inj_mul.
    replace (Z.of_nat 2 * Z.of_nat q)%Z with (0 + Z.of_nat q * 2)%Z
      by (change (Z.of_nat 2) with 2%Z; lia).
    rewrite Z.mod_add by lia. reflexivity. }
  assert (Hp_eq2 : p = 2%Z).
  { destruct (Z.eq_dec p 2%Z) as [Heq | Hne]; [exact Heq |].
    exfalso.
    assert (Hp3 : (3 <= Z.to_nat p)%nat).
    { apply (proj2 (Nat2Z.inj_le 3 (Z.to_nat p))).
      rewrite Z2Nat.id by lia. change (Z.of_nat 3) with 3%Z. lia. }
    unfold is_prime_b in Hpr.
    apply Bool.andb_true_iff in Hpr. destruct Hpr as [_ Hall].
    assert (Hin2 : In 2%nat (seq 2 (Z.to_nat p - 2))).
    { apply in_seq. lia. }
    pose proof (proj1 (forallb_forall _ _) Hall 2%nat Hin2) as Hn2.
    apply Bool.negb_true_iff in Hn2. apply Nat.eqb_neq in Hn2.
    assert (HpmodZ : (p mod 2 <> 0)%Z).
    { intro Hz. apply Hn2. apply Nat2Z.inj.
      rewrite Nat2Z.inj_mod by lia.
      rewrite Z2Nat.id by lia.
      change (Z.of_nat 2) with 2%Z. change (Z.of_nat 0) with 0%Z. exact Hz. }
    pose proof (Z.mod_pos_bound p 2%Z ltac:(lia)) as [Hb0 Hb1].
    assert (Hp1 : (p mod 2 = 1)%Z) by lia.
    pose proof (hstep_Z_odd_pow p k Hp1) as Hpk1.
    assert (HmZ : Z.of_nat m = Z.pow p (Z.of_nat k)).
    { rewrite Hmk, Nat2Z.inj_pow, Z2Nat.id by lia. reflexivity. }
    rewrite HmZ in Hm_mod2. lia. }
  subst p.
  assert (Hm2k : Z.of_nat m = Z.pow 2 (Z.of_nat k)).
  { rewrite Hmk, Nat2Z.inj_pow. change (Z.of_nat (Z.to_nat 2)) with 2%Z. reflexivity. }
  rewrite Hm2k, Z.log2_pow2 by lia. reflexivity.
Defined.

Fixpoint hstep_cnt_odd (n : nat) : nat :=
  match n with
  | O => 0%nat
  | S k => (hstep_cnt_odd k + if Nat.odd (S k) then 1%nat else 0%nat)%nat
  end.

Fixpoint hstep_cnt_pow2 (n : nat) : nat :=
  match n with
  | O => 0%nat
  | S k =>
      (hstep_cnt_pow2 k
       + if Z.eqb (Z.pow 2 (Z.log2 (Z.of_nat (S k)))) (Z.of_nat (S k))
         then 1%nat else 0%nat)%nat
  end.

Lemma hstep_odd_S : forall k : nat, Nat.odd (S k) = negb (Nat.odd k).
Proof.
  intro k. rewrite Nat.odd_succ. unfold Nat.odd.
  rewrite Bool.negb_involutive. reflexivity.
Defined.

Lemma hstep_cnt_odd_bound : forall n : nat,
  (2 * hstep_cnt_odd n <= n + if Nat.odd n then 1%nat else 0%nat)%nat.
Proof.
  induction n as [| k IH].
  - cbn [hstep_cnt_odd Nat.odd Nat.even]. lia.
  - cbn [hstep_cnt_odd]. rewrite hstep_odd_S.
    destruct (Nat.odd k); cbn [negb] in *; lia.
Defined.

Lemma hstep_cnt_pow2_bound : forall n : nat,
  (1 <= n)%nat ->
  (Z.of_nat (hstep_cnt_pow2 n) <= Z.log2 (Z.of_nat n) + 1)%Z.
Proof.
  induction n as [| k IH]; intro Hn.
  - lia.
  - destruct k as [| k'].
    + cbn [hstep_cnt_pow2].
      change (Z.of_nat 1) with 1%Z.
      change (Z.log2 1%Z) with 0%Z.
      change (Z.pow 2 0) with 1%Z.
      cbn. lia.
    + set (m := S k') in *.
      cbn [hstep_cnt_pow2].
      pose proof (IH ltac:(lia)) as IHm.
      rewrite Nat2Z.inj_add.
      destruct (Z.eqb (Z.pow 2 (Z.log2 (Z.of_nat (S m)))) (Z.of_nat (S m))) eqn:Ep2.
      * apply Z.eqb_eq in Ep2.
        change (Z.of_nat 1) with 1%Z.
        assert (Hlt : (Z.log2 (Z.of_nat m) < Z.log2 (Z.of_nat (S m)))%Z).
        { destruct (Z_lt_ge_dec (Z.log2 (Z.of_nat m)) (Z.log2 (Z.of_nat (S m)))) as [H | Hge].
          - exact H.
          - exfalso.
            assert (Hge' : (Z.log2 (Z.of_nat (S m)) <= Z.log2 (Z.of_nat m))%Z) by lia.
            pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hge') as Hpow.
            rewrite Ep2 in Hpow.
            pose proof (Z.log2_spec (Z.of_nat m) ltac:(lia)) as [Hmlo _].
            lia. }
        lia.
      * change (Z.of_nat 0) with 0%Z.
        pose proof (Z.log2_le_mono (Z.of_nat m) (Z.of_nat (S m)) ltac:(lia)) as Hmono.
        lia.
Defined.

Lemma hstep_win_cnt_le_prefix : forall w c : nat,
  (hstep_win_cnt w c <= hstep_win_cnt 0 (w + c))%nat.
Proof.
  intros w c. induction c as [| c' IH].
  - cbn [hstep_win_cnt]. lia.
  - cbn [hstep_win_cnt].
    replace (w + S c')%nat with (S (w + c'))%nat by lia.
    cbn [hstep_win_cnt].
    replace (0 + S (w + c'))%nat with (S (w + c'))%nat by lia.
    lia.
Defined.

Lemma hstep_win_cnt_0_split : forall n : nat,
  (hstep_win_cnt 0 n <= hstep_cnt_odd n + hstep_cnt_pow2 n)%nat.
Proof.
  induction n as [| k IH].
  - cbn [hstep_win_cnt hstep_cnt_odd hstep_cnt_pow2]. lia.
  - cbn [hstep_win_cnt hstep_cnt_odd hstep_cnt_pow2].
    change (0 + S k)%nat with (S k).
    destruct (rsi_baseZ (S k)) as [p |] eqn:Eb.
    + destruct (Nat.odd (S k)) eqn:Eodd.
      * lia.
      * pose proof (hstep_even_baseZ_pow2 (S k) p Eb Eodd) as Hp2.
        rewrite Hp2, Z.eqb_refl. lia.
    + lia.
Defined.

Lemma hstep_win_cnt_mod2 : forall n : nat,
  (500000 <= n)%nat ->
  (Z.of_nat (hstep_win_cnt (n / 60) (n - n / 60))
   <= Z.of_nat n / 2 + Z.log2 (Z.of_nat n) + 2)%Z.
Proof.
  intros n Hn5.
  pose proof (proj1 (Nat2Z.inj_le 500000 n) Hn5) as HnZ.
  rewrite hstep_Z_of_nat_500000 in HnZ.
  assert (Hn1 : (1 <= n)%nat).
  { apply (proj2 (Nat2Z.inj_le 1 n)). change (Z.of_nat 1) with 1%Z. lia. }
  assert (Hdiv_le : (n / 60 <= n)%nat) by (apply Nat.Div0.div_le_upper_bound; lia).
  pose proof (hstep_win_cnt_le_prefix (n / 60) (n - n / 60)) as Hpref.
  replace (n / 60 + (n - n / 60))%nat with n in Hpref by lia.
  pose proof (hstep_win_cnt_0_split n) as Hspl.
  pose proof (hstep_cnt_odd_bound n) as Hodd.
  pose proof (hstep_cnt_pow2_bound n Hn1) as Hpow2.
  assert (HoddZ : (2 * Z.of_nat (hstep_cnt_odd n) <= Z.of_nat n + 1)%Z).
  { destruct (Nat.odd n); lia. }
  pose proof (Z.div_mod (Z.of_nat n) 2%Z ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.of_nat n) 2%Z ltac:(lia)) as [Hm0 Hm1].
  lia.
Defined.

(* ==================== Section 3: margin pin & final Hstep closure ==================== *)

Lemma hstep_pow2_exp_le : forall a b : Z,
  (0 <= a)%Z -> (0 <= b)%Z -> (Z.pow 2 a <= Z.pow 2 b)%Z -> (a <= b)%Z.
Proof.
  intros a b Ha Hb Hle.
  pose proof (Z.log2_le_mono _ _ Hle) as Hlg.
  rewrite !Z.log2_pow2 in Hlg by assumption.
  exact Hlg.
Defined.

Lemma hstep_margin_pin :
  ((rsi_QofZ hstep_rhs_bit_num / rsi_QofZ (1000000 * 360360 * 10000)%Z
    + rsi_QofZ (169132032 * 5)%Z / rsi_QofZ (1000000 * 131072)%Z) * hstep_c_strip
   + ((1 # 2) + (5 # 131072) + (2 # 500000)) * (hstep_c_strip / rsi_QofZ hstep_B)
   <= rsil_slope1021)%Q.
Proof.
  apply (proj1 (Qle_bool_iff _ _)).
  vm_compute. reflexivity.
Defined.

Lemma hstep_win_bits_linear : forall n : nat,
  (500000 <= n)%nat ->
  (hstep_win_bits (n / 60) (n - n / 60) * (1000000 * 360360 * 10000)
   <= hstep_rhs_bits (Z.of_nat n) * hstep_B)%Z.
Proof.
  intros n Hn5.
  pose proof (hstep_win_bits_pow2 (n / 60) (n - n / 60)) as Hlo.
  pose proof (hstep_rhs_pow2 n Hn5) as Hhi.
  set (R := Z.of_nat (rsTL_prod (map Lambda (seq (S (n / 60)) (n - n / 60))))) in *.
  set (bits := hstep_win_bits (n / 60) (n - n / 60)) in *.
  assert (Hbits0 : (0 <= bits)%Z) by (unfold bits; apply hstep_win_bits_nonneg).
  assert (Hrhs0 : (0 <= hstep_rhs_bits (Z.of_nat n))%Z).
  { unfold hstep_rhs_bits, hstep_rhs_bit_num.
    pose proof (Z.log2_nonneg (Z.of_nat n)) as Hlg0.
    clear - Hlg0. lia. }
  assert (Hstep1 :
    (Z.pow 2 (bits * (1000000 * 360360 * 10000))
     <= Z.pow R (hstep_B * (1000000 * 360360 * 10000)))%Z).
  { pose proof (Z.pow_le_mono_l _ _ (1000000 * 360360 * 10000)%Z
                  (conj (Z.pow_nonneg 2 bits ltac:(clear; lia)) Hlo)) as Hp.
    rewrite <- Z.pow_mul_r in Hp by (clear - Hbits0; lia).
    rewrite <- Z.pow_mul_r in Hp by (clear; unfold hstep_B; lia).
    exact Hp. }
  assert (Hstep2 :
    (Z.pow R ((1000000 * 360360 * 10000) * hstep_B)
     <= Z.pow 2 (hstep_rhs_bits (Z.of_nat n) * hstep_B))%Z).
  { assert (HR0 : (0 <= R)%Z) by (unfold R; apply Nat2Z.is_nonneg).
    pose proof (Z.pow_le_mono_l _ _ hstep_B
                  (conj (Z.pow_nonneg R _ HR0) Hhi)) as Hp.
    rewrite <- Z.pow_mul_r in Hp by (clear; unfold hstep_B; lia).
    rewrite <- Z.pow_mul_r in Hp by (clear - Hrhs0; unfold hstep_B; lia).
    exact Hp. }
  rewrite (Z.mul_comm hstep_B (1000000 * 360360 * 10000)%Z) in Hstep1.
  pose proof (Z.le_trans _ _ _ Hstep1 Hstep2) as Hpow2.
  apply hstep_pow2_exp_le;
    [clear - Hbits0; lia | clear - Hrhs0; unfold hstep_B; lia | exact Hpow2].
Defined.

Lemma hstep_window_slope1021 : forall n : nat,
  (500000 <= n)%nat ->
  (cwbh_win (n / 60) (n - n / 60) <= rsi_QofN n * rsil_slope1021)%Q.
Proof.
  intros n Hn5.
  pose proof (proj1 (Nat2Z.inj_le 500000 n) Hn5) as HnZ.
  rewrite hstep_Z_of_nat_500000 in HnZ.
  pose proof (hstep_win_le_bits (n / 60) (n - n / 60)) as Hwin.
  pose proof (hstep_win_bits_linear n Hn5) as Hlin.
  pose proof (hstep_x_log2_ratio (Z.of_nat n) HnZ) as Hlog.
  pose proof (hstep_win_cnt_mod2 n Hn5) as Hcnt.
  set (bits := hstep_win_bits (n / 60) (n - n / 60)) in *.
  set (cnt := hstep_win_cnt (n / 60) (n - n / 60)) in *.
  assert (Hrhs_lin :
    (131072 * hstep_rhs_bits (Z.of_nat n)
     <= (131072 * hstep_rhs_bit_num + 10000 * 360360 * 169132032 * 5) * Z.of_nat n)%Z).
  { unfold hstep_rhs_bits.
    assert (Heq :
      (131072 * (hstep_rhs_bit_num * Z.of_nat n
                 + 10000 * 360360 * 169132032 * (Z.log2 (Z.of_nat n) + 1))
       = 131072 * hstep_rhs_bit_num * Z.of_nat n
         + 10000 * 360360 * 169132032 * (131072 * (Z.log2 (Z.of_nat n) + 1)))%Z) by ring.
    rewrite Heq.
    clear - Hlog. lia. }
  assert (Hbits_Q :
    (rsi_QofZ bits * (hstep_c_strip / rsi_QofZ hstep_B)
     <= rsi_QofN n
        * ((rsi_QofZ hstep_rhs_bit_num / rsi_QofZ (1000000 * 360360 * 10000)%Z
            + rsi_QofZ (169132032 * 5)%Z / rsi_QofZ (1000000 * 131072)%Z)
           * hstep_c_strip))%Q).
  { assert (Hbits_Z :
      (131072 * (1000000 * 360360 * 10000) * bits
       <= (131072 * hstep_rhs_bit_num + 10000 * 360360 * 169132032 * 5)
          * Z.of_nat n * hstep_B)%Z).
    { clear - Hlin Hrhs_lin. unfold hstep_B in *. lia. }
    pose proof (hwin_QofZ_le _ _ Hbits_Z) as HQ.
    rewrite !hwin_QofZ_mul, !rsi_QofZ_add_eq, !hwin_QofZ_mul in HQ.
    rewrite hstep_QofN_eq_QofZ.
    set (z := rsi_QofZ (Z.of_nat n)) in *.
    set (bq := rsi_QofZ bits) in *.
    assert (Hfac :
      (bq * (hstep_c_strip / rsi_QofZ hstep_B)
       == (rsi_QofZ 131072 * (rsi_QofZ 1000000 * rsi_QofZ 360360 * rsi_QofZ 10000) * bq)
          * (hstep_c_strip / (rsi_QofZ 131072 * (rsi_QofZ 1000000 * rsi_QofZ 360360 * rsi_QofZ 10000)
                              * rsi_QofZ hstep_B)))%Q).
    { unfold hstep_B, rsi_QofZ. field. }
    assert (Hrhs_fac :
      (z * ((rsi_QofZ hstep_rhs_bit_num / rsi_QofZ (1000000 * 360360 * 10000)%Z
             + rsi_QofZ (169132032 * 5)%Z / rsi_QofZ (1000000 * 131072)%Z)
            * hstep_c_strip)
       == ((rsi_QofZ 131072 * rsi_QofZ hstep_rhs_bit_num
            + rsi_QofZ 10000 * rsi_QofZ 360360 * rsi_QofZ 169132032 * rsi_QofZ 5)
           * z * rsi_QofZ hstep_B)
          * (hstep_c_strip / (rsi_QofZ 131072 * (rsi_QofZ 1000000 * rsi_QofZ 360360 * rsi_QofZ 10000)
                              * rsi_QofZ hstep_B)))%Q).
    { rewrite !hwin_QofZ_mul. unfold hstep_B, rsi_QofZ. field. }
    rewrite Hfac, Hrhs_fac.
    apply Qmult_le_compat_r; [exact HQ |].
    unfold hstep_c_strip, hstep_B, rsi_QofZ, Qdiv, Qinv, Qmult, Qle. cbn. lia. }
  assert (Hcnt_Q :
    (rsi_QofN cnt * (hstep_c_strip / rsi_QofZ hstep_B)
     <= rsi_QofN n
        * (((1 # 2) + (5 # 131072) + (2 # 500000))
           * (hstep_c_strip / rsi_QofZ hstep_B)))%Q).
  { assert (Hdiv2 : (2 * (Z.of_nat n / 2) <= Z.of_nat n)%Z).
    { pose proof (Z.div_mod (Z.of_nat n) 2%Z ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (Z.of_nat n) 2%Z ltac:(lia)) as [Hm0 _]. lia. }
    assert (Hcnt_Z :
      (131072 * 500000 * Z.of_nat cnt
       <= (65536 * 500000 + 5 * 500000 + 2 * 131072) * Z.of_nat n)%Z).
    { clear - Hcnt Hdiv2 Hlog HnZ. lia. }
    pose proof (hwin_QofZ_le _ _ Hcnt_Z) as HQc.
    rewrite !hwin_QofZ_mul, !rsi_QofZ_add_eq, !hwin_QofZ_mul in HQc.
    rewrite !hstep_QofN_eq_QofZ.
    assert (Hcnt_le :
      (rsi_QofZ (Z.of_nat cnt)
       <= rsi_QofZ (Z.of_nat n) * ((1 # 2) + (5 # 131072) + (2 # 500000)))%Q).
    { assert (EL :
        (rsi_QofZ (Z.of_nat cnt)
         == (rsi_QofZ 131072 * rsi_QofZ 500000 * rsi_QofZ (Z.of_nat cnt))
            * / (rsi_QofZ 131072 * rsi_QofZ 500000))%Q)
        by (unfold rsi_QofZ; field).
      assert (ER :
        (rsi_QofZ (Z.of_nat n) * ((1 # 2) + (5 # 131072) + (2 # 500000))
         == ((rsi_QofZ 65536 * rsi_QofZ 500000 + rsi_QofZ 5 * rsi_QofZ 500000
              + rsi_QofZ 2 * rsi_QofZ 131072) * rsi_QofZ (Z.of_nat n))
            * / (rsi_QofZ 131072 * rsi_QofZ 500000))%Q)
        by (unfold rsi_QofZ; field).
      rewrite EL, ER.
      apply Qmult_le_compat_r; [exact HQc |].
      unfold rsi_QofZ, Qinv, Qmult, Qle. cbn. lia. }
    rewrite Qmult_assoc.
    apply Qmult_le_compat_r; [exact Hcnt_le |].
    unfold hstep_c_strip, hstep_B, rsi_QofZ, Qdiv, Qinv, Qmult, Qle. cbn. lia. }
  apply (Qle_trans _ _ _ Hwin).
  assert (Hdist :
    ((rsi_QofZ bits + rsi_QofN cnt) * (hstep_c_strip / rsi_QofZ hstep_B)
     == rsi_QofZ bits * (hstep_c_strip / rsi_QofZ hstep_B)
        + rsi_QofN cnt * (hstep_c_strip / rsi_QofZ hstep_B))%Q) by ring.
  rewrite Hdist.
  apply (Qle_trans _
    (rsi_QofN n *
       ((rsi_QofZ hstep_rhs_bit_num / rsi_QofZ (1000000 * 360360 * 10000)%Z
         + rsi_QofZ (169132032 * 5)%Z / rsi_QofZ (1000000 * 131072)%Z) * hstep_c_strip
        + ((1 # 2) + (5 # 131072) + (2 # 500000)) * (hstep_c_strip / rsi_QofZ hstep_B)))%Q).
  - assert (Hsum :
      (rsi_QofN n
       * ((rsi_QofZ hstep_rhs_bit_num / rsi_QofZ (1000000 * 360360 * 10000)%Z
           + rsi_QofZ (169132032 * 5)%Z / rsi_QofZ (1000000 * 131072)%Z) * hstep_c_strip)
       + rsi_QofN n
         * (((1 # 2) + (5 # 131072) + (2 # 500000)) * (hstep_c_strip / rsi_QofZ hstep_B))
       == rsi_QofN n
          * ((rsi_QofZ hstep_rhs_bit_num / rsi_QofZ (1000000 * 360360 * 10000)%Z
              + rsi_QofZ (169132032 * 5)%Z / rsi_QofZ (1000000 * 131072)%Z) * hstep_c_strip
             + ((1 # 2) + (5 # 131072) + (2 # 500000)) * (hstep_c_strip / rsi_QofZ hstep_B)))%Q)
      by ring.
    rewrite <- Hsum.
    exact (rsi_Qplus_le_compat _ _ _ _ Hbits_Q Hcnt_Q).
  - rewrite (Qmult_comm (rsi_QofN n) _), (Qmult_comm (rsi_QofN n) rsil_slope1021).
    apply Qmult_le_compat_r; [exact hstep_margin_pin | apply rsi_QofN_pos].
Defined.

Theorem cwb_wall_hstep_closed_thm : cwb_wall_hstep_form.
Proof.
  intros n Hn.
  apply cwbh_reduce.
  apply hstep_window_slope1021.
  exact (rsil_zzNatLeT_imp_le 500000 n Hn).
Defined.

(* Direct consumer type-alignment check against the second argument of psi_upper_all. *)
Definition hstep_crowns_feed_check :=
  fun Hwin => psi_upper_all Hwin cwb_wall_hstep_closed_thm.

(* ==================== Section 4: assumption audit ==================== *)

Print Assumptions hstep_win_bits_pow2.
Print Assumptions hstep_win_le_bits.
Print Assumptions hstep_win_cnt_mod2.
Print Assumptions hstep_margin_pin.
Print Assumptions hstep_window_slope1021.
Print Assumptions cwb_wall_hstep_closed_thm.
Print Assumptions hstep_crowns_feed_check.
