(* ===================================================================== *)
(* File        : cwb_wall_outer_ppow.v                                   *)
(* Mission. WP-A2-1 (G2) of the B=1024 outer window closure: full-range  *)
(*   prime-power coupling bridge connecting the N-level structural prime *)
(*   predicate cp89c_primespec of s6/cp89n_div_kit directly to the       *)
(*   binary-Z prime/base search rsi_is_primeZ, rsi_baseZ, and von        *)
(*   Mangoldt upper bracket rsi_lambda_ub of work/cwb_rs_induct.         *)
(*   Independent leaf: zero import of the legacy bridge module.          *)
(* Statements. bridge_Z_of_nat_N_to_nat, bridge_find_unique,             *)
(*   bridge_pow_ge_exp, bridge_powmatchZ_complete,                       *)
(*   bridge_primespec_iff_rsi_prime, bridge_ppow_baseZ,                  *)
(*   bridge_lambda_at_ppow, bridge_baseZ_ge2, bridge_prime_lnub_ge0,     *)
(*   bridge_lambda_ge0.                                                  *)
(* Dependencies. Stdlib (Bool, List, PeanoNat, NArith, ZArith,           *)
(*   QArith.QArith, Lia, Lqa); cp89n_div_kit (s6); cwb_rs_induct (work). *)
(* Constructivity. pure constructive kernel proofs; every exported face  *)
(*   closes under the global context (Print Assumptions clean).          *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import NArith ZArith QArith.QArith.

Require Import cp89n_div_kit.
Require Import cwb_rs_induct_close.

(* ==================== Section 1. Generic helpers ==================== *)

Lemma bridge_Z_of_nat_N_to_nat : forall a : N,
  Z.of_nat (N.to_nat a) = Z.of_N a.
Proof.
  intro a. rewrite <- nat_N_Z, N2Nat.id. reflexivity.
Qed.

Lemma bridge_find_unique : forall (A : Type) (f : A -> bool) (l : list A) (x : A),
  In x l ->
  f x = true ->
  (forall y : A, In y l -> f y = true -> y = x) ->
  find f l = Some x.
Proof.
  intros A f l x.
  induction l as [|a l' IH]; intros Hin Hfx Huniq.
  - destruct Hin.
  - cbn [find].
    destruct (f a) eqn:Efa.
    + f_equal. apply Huniq.
      * left. reflexivity.
      * exact Efa.
    + destruct Hin as [Hax | Hin'].
      * rewrite Hax in Efa. rewrite Hfx in Efa. discriminate Efa.
      * apply IH.
        -- exact Hin'.
        -- exact Hfx.
        -- intros y Hy Hfy. apply Huniq; [right; exact Hy | exact Hfy].
Qed.

Lemma bridge_pow_ge_exp : forall p e : N,
  (2 <= p)%N -> (e <= N.pow p e)%N.
Proof.
  intros p e Hp.
  induction e as [|e IH] using N.peano_ind.
  - rewrite N.pow_0_r. lia.
  - rewrite cp89c_pow_succ.
    assert (Hpos : (1 <= N.pow p e)%N).
    { pose proof (N.pow_le_mono_r p 0%N e ltac:(lia) (N.le_0_l e)) as H0.
      rewrite N.pow_0_r in H0. exact H0. }
    assert (H2 : (2 * N.pow p e <= p * N.pow p e)%N)
      by (apply N.mul_le_mono_r; exact Hp).
    lia.
Qed.

Lemma bridge_powmatchZ_complete : forall (d fuel : nat) (q j : Z),
  (2 <= q)%Z -> (0 <= j)%Z -> (d < fuel)%nat ->
  rsi_powmatchZ fuel q (Z.pow q (j + Z.of_nat d)%Z) (Z.pow q j) = true.
Proof.
  induction d as [|d IH]; intros fuel q j Hq Hj Hlt.
  - destruct fuel as [|f]; [lia |].
    cbn [rsi_powmatchZ].
    replace (j + Z.of_nat 0%nat)%Z with j by lia.
    rewrite Z.compare_refl.
    reflexivity.
  - destruct fuel as [|f]; [lia |].
    cbn [rsi_powmatchZ].
    assert (Hcmp : Z.compare (Z.pow q j) (Z.pow q (j + Z.of_nat (S d))%Z) = Lt).
    { apply (proj2 (Z.compare_lt_iff _ _)).
      apply Z.pow_lt_mono_r; lia. }
    rewrite Hcmp.
    replace (Z.pow q j * q)%Z with (Z.pow q (Z.succ j)).
    2:{ rewrite Z.pow_succ_r by lia. apply Z.mul_comm. }
    replace (j + Z.of_nat (S d))%Z with (Z.succ j + Z.of_nat d)%Z by lia.
    apply IH; lia.
Qed.

(* ==================== Section 2. Full-range prime-power coupling bridge (G2) ==================== *)

(* G2-1: Exact equivalence between N-level cp89c_primespec and Z-level rsi_is_primeZ. *)
Lemma bridge_primespec_iff_rsi_prime : forall p : N,
  cp89c_primespec p <-> rsi_is_primeZ (Z.of_N p) = true.
Proof.
  intro p. split.
  - intro Hp.
    destruct Hp as [Hp2 Hfac].
    assert (Hp_spec : cp89c_primespec p) by (split; [exact Hp2 | exact Hfac]).
    assert (Hp2Z : (2 <= Z.of_N p)%Z).
    { pose proof (proj1 (N2Z.inj_le 2%N p) Hp2) as Hle.
      change (Z.of_N 2%N) with 2%Z in Hle. exact Hle. }
    unfold rsi_is_primeZ.
    apply (proj2 (andb_true_iff _ _)). split.
    + apply (proj2 (Z.leb_le 2%Z (Z.of_N p))). exact Hp2Z.
    + apply (proj2 (forallb_forall _ _)).
      intros d Hin.
      pose proof (rsi_seqZ_in (Z.to_nat (Z.of_N p - 2)%Z) 2%Z d Hin) as Hrng.
      rewrite Z2Nat.id in Hrng by lia.
      apply (proj2 (negb_true_iff _)).
      apply (proj2 (Z.eqb_neq (Z.modulo (Z.of_N p) d) 0%Z)).
      intro Hmod.
      assert (HdivZ : (d | Z.of_N p)%Z).
      { apply (proj1 (Z.mod_divide (Z.of_N p) d ltac:(lia))). exact Hmod. }
      assert (HdivN : (Z.to_N d | p)%N).
      { rewrite <- (N2Z.id p).
        apply cp89c_Ndivide_of; [lia | lia | exact HdivZ]. }
      destruct (cp89n_divisor_of_prime p (Z.to_N d) Hp_spec HdivN) as [Hd1 | Hdp].
      * assert (Hd1Z : d = 1%Z).
        { rewrite <- (Z2N.id d ltac:(lia)), Hd1. reflexivity. }
        lia.
      * assert (HdpZ : Z.of_N p = d).
        { rewrite Hdp. rewrite Z2N.id by lia. reflexivity. }
        lia.
  - intro Hpr.
    unfold rsi_is_primeZ in Hpr.
    apply andb_true_iff in Hpr. destruct Hpr as [Hp2b Hall].
    apply (proj1 (Z.leb_le 2%Z (Z.of_N p))) in Hp2b.
    assert (Hp2N : (2 <= p)%N).
    { apply (proj2 (N2Z.inj_le 2%N p)).
      change (Z.of_N 2%N) with 2%Z. exact Hp2b. }
    split; [exact Hp2N |].
    intros d e Hd He Hde.
    destruct (N.eq_dec d 1%N) as [Ed | Hnd]; [left; exact Ed |].
    destruct (N.eq_dec e 1%N) as [Ee | Hne]; [right; exact Ee |].
    exfalso.
    assert (Hlt : (d < p)%N).
    { rewrite <- Hde. apply cp89n_lt_mul; lia. }
    assert (Hd2 : (2 <= d)%N) by lia.
    assert (Hd2Z : (2 <= Z.of_N d)%Z).
    { pose proof (proj1 (N2Z.inj_le 2%N d) Hd2) as Hle.
      change (Z.of_N 2%N) with 2%Z in Hle. exact Hle. }
    assert (HltZ : (Z.of_N d < Z.of_N p)%Z)
      by (exact (proj1 (N2Z.inj_lt d p) Hlt)).
    assert (Hin : In (Z.of_N d) (rsi_seqZ (Z.to_nat (Z.of_N p - 2)%Z) 2%Z)).
    { apply rsi_seqZ_all. rewrite Z2Nat.id by lia. lia. }
    pose proof (proj1 (forallb_forall _ _) Hall (Z.of_N d) Hin) as Hchk.
    apply (proj1 (negb_true_iff _)) in Hchk.
    apply (proj1 (Z.eqb_neq (Z.modulo (Z.of_N p) (Z.of_N d)) 0%Z)) in Hchk.
    apply Hchk.
    apply (proj2 (Z.mod_divide (Z.of_N p) (Z.of_N d) ltac:(lia))).
    apply cp89c_Zdivide_of.
    exists e. rewrite <- Hde. apply N.mul_comm.
Qed.

(* G2-2: Full-range prime-power base identification for rsi_baseZ. *)
Lemma bridge_ppow_baseZ : forall p e : N,
  cp89c_primespec p -> (1 <= e)%N ->
  rsi_baseZ (N.to_nat (N.pow p e)) = Some (Z.of_N p).
Proof.
  intros p e Hp He.
  pose proof (proj1 Hp) as Hp2.
  assert (Hp2Z : (2 <= Z.of_N p)%Z).
  { pose proof (proj1 (N2Z.inj_le 2%N p) Hp2) as Hle.
    change (Z.of_N 2%N) with 2%Z in Hle. exact Hle. }
  assert (Hp_prime : rsi_is_primeZ (Z.of_N p) = true)
    by (exact (proj1 (bridge_primespec_iff_rsi_prime p) Hp)).
  destruct (N.eq_dec e 1%N) as [Ee1 | Hne1].
  - rewrite Ee1, N.pow_1_r.
    unfold rsi_baseZ.
    rewrite bridge_Z_of_nat_N_to_nat.
    rewrite Hp_prime.
    reflexivity.
  - assert (He2 : (2 <= e)%N) by lia.
    set (m := N.to_nat (N.pow p e)).
    assert (HZm : Z.of_nat m = Z.of_N (N.pow p e))
      by (unfold m; apply bridge_Z_of_nat_N_to_nat).
    assert (Hpe_ge2 : (2 <= N.pow p e)%N).
    { pose proof (N.pow_le_mono_r p 1%N e ltac:(lia) He) as H1.
      rewrite N.pow_1_r in H1. lia. }
    assert (Hpe_ge2Z : (2 <= Z.of_N (N.pow p e))%Z).
    { pose proof (proj1 (N2Z.inj_le 2%N (N.pow p e)) Hpe_ge2) as Hle.
      change (Z.of_N 2%N) with 2%Z in Hle. exact Hle. }
    assert (Hnotprime : rsi_is_primeZ (Z.of_nat m) = false).
    { destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Epm; [| reflexivity].
      exfalso.
      rewrite HZm in Epm.
      pose proof (proj2 (bridge_primespec_iff_rsi_prime (N.pow p e)) Epm) as Hspec.
      destruct Hspec as [_ Hfac].
      assert (He_pred : N.succ (N.pred e) = e) by (apply N.succ_pred; lia).
      assert (Hmul : (p * N.pow p (N.pred e) = N.pow p e)%N).
      { rewrite <- cp89c_pow_succ, He_pred. reflexivity. }
      assert (Hpred_ge2 : (2 <= N.pow p (N.pred e))%N).
      { pose proof (N.pow_le_mono_r p 1%N (N.pred e) ltac:(lia) ltac:(lia)) as H1.
        rewrite N.pow_1_r in H1. lia. }
      destruct (Hfac p (N.pow p (N.pred e)) ltac:(lia) ltac:(lia) Hmul) as [H1 | H2]; lia. }
    unfold rsi_baseZ.
    rewrite Hnotprime.
    apply bridge_find_unique.
    + (* Candidate Z.of_N p lies in rsi_seqZ (Nat.div2 m) 2%Z *)
      apply rsi_seqZ_all.
      assert (H2p_le : (2 * p <= N.pow p e)%N).
      { pose proof (N.pow_le_mono_r p 2%N e ltac:(lia) He2) as Hsq.
        assert (Hp2eq : N.pow p 2%N = (p * p)%N).
        { change 2%N with (N.succ (N.succ 0%N)).
          rewrite cp89c_pow_succ, cp89c_pow_succ, N.pow_0_r, N.mul_1_r.
          reflexivity. }
        rewrite Hp2eq in Hsq.
        assert (H2pp : (2 * p <= p * p)%N)
          by (apply N.mul_le_mono_r; exact Hp2).
        lia. }
      assert (Hp_le_div2N : (p <= N.div2 (N.pow p e))%N).
      { rewrite N.div2_div.
        pose proof (N.div_mod (N.pow p e) 2%N ltac:(lia)) as Hdm.
        pose proof (N.mod_lt (N.pow p e) 2%N ltac:(lia)) as Hml.
        lia. }
      assert (Hp_le_div2Z : (Z.of_N p <= Z.of_nat (Nat.div2 m))%Z).
      { unfold m. rewrite <- N2Nat.inj_div2, bridge_Z_of_nat_N_to_nat.
        exact (proj1 (N2Z.inj_le p (N.div2 (N.pow p e))) Hp_le_div2N). }
      lia.
    + (* Candidate Z.of_N p satisfies the search predicate *)
      apply (proj2 (andb_true_iff _ _)). split; [| exact Hp_prime].
      assert (He_split : Z.of_N e = (1 + Z.of_nat (N.to_nat (e - 1)%N))%Z).
      { rewrite bridge_Z_of_nat_N_to_nat.
        pose proof (N2Z.inj_add 1%N (e - 1)%N) as Hadd.
        replace (1 + (e - 1))%N with e in Hadd by lia.
        change (Z.of_N 1%N) with 1%Z in Hadd.
        exact Hadd. }
      assert (Hd_lt : (N.to_nat (e - 1)%N < S m)%nat).
      { assert (HleN : ((e - 1)%N <= N.pow p e)%N).
        { pose proof (bridge_pow_ge_exp p e Hp2) as Hge. lia. }
        assert (Hle_nat : (N.to_nat (e - 1)%N <= m)%nat).
        { apply (proj2 (Nat2Z.inj_le _ _)). unfold m.
          rewrite !bridge_Z_of_nat_N_to_nat.
          exact (proj1 (N2Z.inj_le (e - 1)%N (N.pow p e)) HleN). }
        lia. }
      pose proof (bridge_powmatchZ_complete (N.to_nat (e - 1)%N) (S m)
                    (Z.of_N p) 1%Z Hp2Z ltac:(lia) Hd_lt) as Hpm.
      rewrite Z.pow_1_r in Hpm.
      rewrite <- He_split in Hpm.
      rewrite <- N2Z.inj_pow in Hpm.
      rewrite <- HZm in Hpm.
      exact Hpm.
    + (* Uniqueness: any prime power base hitting p^e equals Z.of_N p *)
      intros y Hin Hpred.
      apply andb_true_iff in Hpred. destruct Hpred as [Hpm Hypr].
      pose proof (rsi_seqZ_in (Nat.div2 m) 2%Z y Hin) as [Hy2 _].
      assert (Hpm1 : rsi_powmatchZ (S m) y (Z.of_nat m) (Z.pow y 1%Z) = true).
      { rewrite Z.pow_1_r. exact Hpm. }
      destruct (rsi_powmatchZ_hit (S m) y (Z.of_nat m) 1%Z Hy2 ltac:(lia) Hpm1)
        as [k Hmk].
      rewrite HZm in Hmk.
      assert (Hk1 : (1 <= k)%Z).
      { destruct k as [|kp|kn].
        - rewrite Z.pow_0_r in Hmk. lia.
        - lia.
        - rewrite Z.pow_neg_r in Hmk by lia. lia. }
      assert (HdivZ : (y | Z.of_N (N.pow p e))%Z).
      { exists (Z.pow y (k - 1)%Z).
        assert (Hkp : Z.pow y k = (y * Z.pow y (k - 1)%Z)%Z).
        { rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
        rewrite Hmk, Hkp. apply Z.mul_comm. }
      assert (HdivN : (Z.to_N y | N.pow p e)%N).
      { rewrite <- (N2Z.id (N.pow p e)).
        apply cp89c_Ndivide_of; [lia | lia | exact HdivZ]. }
      assert (Hy_spec : cp89c_primespec (Z.to_N y)).
      { apply (proj2 (bridge_primespec_iff_rsi_prime (Z.to_N y))).
        rewrite Z2N.id by lia. exact Hypr. }
      pose proof (cp89c_ppow_prime_eq p e (Z.to_N y) Hp Hy_spec He HdivN) as HeqN.
      rewrite <- (Z2N.id y ltac:(lia)), HeqN.
      reflexivity.
Qed.

(* G2-3: Pointwise von Mangoldt coupling at every prime power p^e. *)
Lemma bridge_lambda_at_ppow : forall p e : N,
  cp89c_primespec p -> (1 <= e)%N ->
  rsi_lambda_ub (N.to_nat (N.pow p e)) = rsi_prime_lnub (Z.of_N p).
Proof.
  intros p e Hp He.
  unfold rsi_lambda_ub.
  rewrite (bridge_ppow_baseZ p e Hp He).
  reflexivity.
Qed.

(* ==================== Section 3. Positivity & base lower bound ==================== *)

Lemma bridge_baseZ_ge2 : forall (m : nat) (p : Z),
  rsi_baseZ m = Some p -> (2 <= p)%Z.
Proof.
  intros m p E. unfold rsi_baseZ in E.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Ep.
  - injection E as E'. subst p.
    unfold rsi_is_primeZ in Ep.
    apply andb_true_iff in Ep. destruct Ep as [E2 _].
    apply (proj1 (Z.leb_le 2%Z (Z.of_nat m))) in E2. exact E2.
  - apply find_some in E. destruct E as [Hin _].
    pose proof (rsi_seqZ_in (Nat.div2 m) 2%Z p Hin) as Hrng. lia.
Qed.

Lemma bridge_prime_lnub_ge0 : forall p : Z, (0 < p)%Z ->
  (0 <= rsi_prime_lnub p)%Q.
Proof.
  intros p Hp. unfold rsi_prime_lnub.
  assert (Hk : (0 <= rsi_QofZ (Z.log2 p))%Q)
    by (apply rsi_QofZ_pos; apply Z.log2_nonneg).
  assert (Hl2 : (0 <= rsi_ln2_hi)%Q).
  { pose proof (rsi_qleT_imp_le 0%Q (rsi_merc_half 40%nat) rsi_merc_pos) as Hm.
    pose proof (rsi_qleT_imp_le rsi_ln2_lo rsi_ln2_hi
                  rsi_ln2_pair_valid) as Hlv.
    unfold rsi_ln2_lo in Hlv.
    exact (Qle_trans _ _ _ Hm Hlv). }
  assert (Ht0 := rsi_tq_p_ge0 p Hp).
  assert (Ht1 := rsi_tq_p_lt1 p Hp).
  assert (Hs : (0 <= rsi_atanhQ_sum 20%nat (rsi_tq_p p))%Q)
    by (apply rsi_atanhQ_sum_pos; exact Ht0).
  assert (Hta : (0 <= rsi_atanhQ_tail 20%nat (rsi_tq_p p))%Q)
    by (apply rsi_atanhQ_tail_pos; [ exact Ht0 | exact Ht1 ]).
  assert (Hab : (0 <= rsi_QofZ (Z.log2 p) * rsi_ln2_hi)%Q)
    by (apply Qmult_le_0_compat; assumption).
  assert (Hnn : (0 <= rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                 + 2 * (rsi_atanhQ_sum 20%nat (rsi_tq_p p)
                        + rsi_atanhQ_tail 20%nat (rsi_tq_p p)))%Q) by lra.
  rewrite Qred_correct.
  exact Hnn.
Qed.

Lemma bridge_lambda_ge0 : forall m : nat, (0 <= rsi_lambda_ub m)%Q.
Proof.
  intro m. unfold rsi_lambda_ub.
  destruct (rsi_baseZ m) as [p|] eqn:E.
  - pose proof (bridge_baseZ_ge2 m p E) as Hp2.
    apply bridge_prime_lnub_ge0. lia.
  - apply Qle_refl.
Qed.

(* ==================== Section 4. Assumption audit ==================== *)

Print Assumptions bridge_Z_of_nat_N_to_nat.
Print Assumptions bridge_find_unique.
Print Assumptions bridge_pow_ge_exp.
Print Assumptions bridge_powmatchZ_complete.
Print Assumptions bridge_primespec_iff_rsi_prime.
Print Assumptions bridge_ppow_baseZ.
Print Assumptions bridge_lambda_at_ppow.
Print Assumptions bridge_baseZ_ge2.
Print Assumptions bridge_prime_lnub_ge0.
Print Assumptions bridge_lambda_ge0.
