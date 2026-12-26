(* ===================================================================== *)
(* File        : cwb_wall_outer_window_defs.v                            *)
(* Mission. Band-scan definition face of the outer window:              *)
(*   outer_step_bits/outer_step_cnt, the fold carriers outer_scanB and  *)
(*   outer_cnt, the ge0 family (outer_capB_ge0, outer_step_bits_ge0,    *)
(*   outer_scanB_ge0, outer_baseZ_some_ge2), the psi splice             *)
(*   (outer_strip_lb_pin_plus, outer_QofN_one, outer_splice_psi) and    *)
(*   the budget theorem outer_budget_N with its counting and margin     *)
(*   pins (outer_cnt_le_id, outer_margin_pin, outer_QofZ_le_inv).       *)
(* Source. Lines 43-278 of the retired monolith                        *)
(*   cwb_wall_outer_window.v (892 lines, 42 statements), split into     *)
(*   five leaves; statement faces migrate verbatim.                     *)
(* Dependencies. Stdlib Bool, List, PeanoNat, Lia, Lqa, ZArith, NArith, *)
(*   QArith.QArith; cwb_rs_induct; cwb_rs_induct_leaf_analytic;         *)
(*   cp89n_div_kit; cp89c_s6_leaf_fseg_upper; cwb_wall_cp89;            *)
(*   cwb_wall_rs12; cwb_wall_outer_ppow; cwb_wall_outer_strip_base;     *)
(*   cwb_wall_outer_strip1024. No leaf dependencies (head of the DAG).  *)
(* Constructivity. Pure constructive face over nat, Z, N and Q; no       *)
(*   Reals and no classical imports; kernel-closed (Print Assumptions   *)
(*   clean); coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer     *)
(*   than source; registered in order.txt and _CoqProject.              *)
(* Build. coqc 9.3.0, -native-compiler no -q, -Q tree mapping; rc=0     *)
(*   gate, .vo newer than source; custodian: wall9 landing line.        *)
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

(* ==================== Section 1. The band scan over nat ==================== *)

Definition outer_step_bits (m : nat) : Z :=
  match rsi_baseZ m with
  | Some q => outer_capB outer_B q
  | None => 0%Z
  end.

Definition outer_step_cnt (m : nat) : nat :=
  match rsi_baseZ m with
  | Some _ => 1%nat
  | None => 0%nat
  end.

Fixpoint outer_scanB (M : nat) : Z :=
  match M with
  | O => 0%Z
  | S k => (outer_scanB k + outer_step_bits (S k))%Z
  end.

Fixpoint outer_cnt (M : nat) : nat :=
  match M with
  | O => 0%nat
  | S k => (outer_cnt k + outer_step_cnt (S k))%nat
  end.

Lemma outer_capB_ge0 : forall p : Z, (0 <= outer_capB outer_B p)%Z.
Proof.
  intros p. unfold outer_capB, outer_B.
  pose proof (Z.log2_nonneg (Z.pow p (Z.of_N 1024%N))) as Hl.
  apply Z.le_trans with (m := Z.log2 (Z.pow p (Z.of_N 1024%N))).
  - exact Hl.
  - rewrite Z.add_1_r. apply Z.le_succ_diag_r.
Qed.

Lemma outer_step_bits_ge0 : forall m : nat, (0 <= outer_step_bits m)%Z.
Proof.
  intros m. unfold outer_step_bits.
  destruct (rsi_baseZ m) as [q |].
  - exact (outer_capB_ge0 q).
  - lia.
Qed.

Lemma outer_scanB_ge0 : forall M : nat, (0 <= outer_scanB M)%Z.
Proof.
  induction M as [| k IH]; cbn [outer_scanB].
  - lia.
  - pose proof (outer_step_bits_ge0 (S k)) as Hb. lia.
Qed.

Lemma outer_baseZ_some_ge2 : forall (m : nat) (q : Z),
  rsi_baseZ m = Some q -> (2 <= q)%Z.
Proof.
  intros m q Hsome. unfold rsi_baseZ in Hsome.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Ep.
  - injection Hsome as Heq. subst q.
    unfold rsi_is_primeZ in Ep.
    apply andb_true_iff in Ep as [Hle _].
    apply (proj1 (Z.leb_le 2%Z (Z.of_nat m))). exact Hle.
  - apply find_some in Hsome. destruct Hsome as [_ Hfound].
    apply andb_true_iff in Hfound as [Hpow Hpr].
    unfold rsi_is_primeZ in Hpr. apply andb_true_iff in Hpr as [Hle _].
    apply (proj1 (Z.leb_le 2%Z q)). exact Hle.
Qed.

(* ==================== Section 2. The psi splice (G4-1) ==================== *)

Lemma outer_strip_lb_pin_plus : forall p : Z, (2 <= p)%Z ->
  (rsi_QofZ (outer_capB outer_B p) * outer_c_lo
   <= 1024 * rsi_prime_lnub p + outer_c_lo)%Q.
Proof.
  intros p Hp2.
  pose proof (outer_strip_lb_pin p Hp2) as Hpin.
  assert (Hclo0 : (0 < outer_c_lo)%Q)
    by (unfold Qlt, outer_c_lo; cbn [Qnum Qden]; lia).
  assert (Hsplit : (rsi_QofZ (outer_capB outer_B p - 1) + 1
                    == rsi_QofZ (outer_capB outer_B p))%Q).
  { unfold Qeq, rsi_QofZ, Qplus. cbn [Qnum Qden Qmult]. lia. }
  rewrite <- Hsplit.
  rewrite (Qmult_comm (rsi_QofZ (outer_capB outer_B p - 1) + 1) outer_c_lo).
  rewrite Qmult_plus_distr_r.
  rewrite (Qmult_comm outer_c_lo (rsi_QofZ (outer_capB outer_B p - 1))).
  rewrite (Qmult_comm outer_c_lo 1%Q).
  rewrite (Qmult_1_l outer_c_lo).
  apply (Qplus_le_compat (rsi_QofZ (outer_capB outer_B p - 1) * outer_c_lo)
           (1024 * rsi_prime_lnub p) outer_c_lo outer_c_lo).
  - exact Hpin.
  - apply Qle_refl.
Qed.

Lemma outer_QofN_one : (rsi_QofN 1%nat == 1)%Q.
Proof. unfold rsi_QofN, Qeq; cbn [Qnum Qden]; lia. Qed.

Lemma outer_splice_psi : forall M : nat,
  (rsi_QofZ (outer_scanB M) * outer_c_lo
   <= 1024 * rsi_psi_ub M + rsi_QofN (outer_cnt M) * outer_c_lo)%Q.
Proof.
  induction M as [| k IH]; cbn [outer_scanB outer_cnt rsi_psi_ub].
  - (* base: scanB 0 = 0, cnt 0 = 0, psi_ub 0 = 0 *)
    unfold rsi_QofZ, rsi_QofN. cbn [Qnum Qden].
    unfold outer_c_lo. cbn [Qnum Qden]. unfold Qle, Qmult, Qplus.
    cbn [Qnum Qden Qmult Qplus]. lia.
  - destruct (rsi_baseZ (S k)) as [q |] eqn:Hbase.
    + assert (Hq2 : (2 <= q)%Z) by (apply (outer_baseZ_some_ge2 (S k)); exact Hbase).
      unfold rsi_lambda_ub, outer_step_bits, outer_step_cnt.
      rewrite Hbase.
      cbn [outer_scanB outer_cnt rsi_psi_ub].
      pose proof (outer_strip_lb_pin_plus q Hq2) as Hcap.
      rewrite (rsi_QofZ_add_eq (outer_scanB k) (outer_capB outer_B q)).
      rewrite (rsi_QofN_add_eq (outer_cnt k) 1%nat).
      rewrite (id_qeq (outer_Qmult_distr_r (rsi_QofZ (outer_scanB k))
                         (rsi_QofZ (outer_capB outer_B q)) outer_c_lo)),
              (id_qeq (outer_Qmult_distr_r (rsi_QofN (outer_cnt k))
                          (rsi_QofN 1%nat) outer_c_lo)).
      assert (Hreorder : (1024 * (rsi_psi_ub k + rsi_prime_lnub q))
                         + (rsi_QofN (outer_cnt k) * outer_c_lo
                            + rsi_QofN 1%nat * outer_c_lo)
                         == (1024 * rsi_psi_ub k
                             + rsi_QofN (outer_cnt k) * outer_c_lo)
                            + (1024 * rsi_prime_lnub q
                               + rsi_QofN 1%nat * outer_c_lo))
        by ring.
      rewrite Hreorder.
      apply rsi_Qplus_le_compat.
      * exact IH.
      * rewrite outer_QofN_one, (Qmult_1_l outer_c_lo).
        exact Hcap.
    + unfold rsi_lambda_ub, outer_step_bits, outer_step_cnt.
      rewrite Hbase.
      cbn [outer_scanB outer_cnt rsi_psi_ub].
      rewrite Z.add_0_r, Nat.add_0_r, Qplus_0_r.
      exact IH.
Qed.
(* ==================== Section 3. The budget theorem (G4-2) ==================== *)

Lemma outer_cnt_le_id : forall M : nat, (outer_cnt M <= M)%nat.
Proof.
  induction M as [| k IH]; cbn [outer_cnt].
  - lia.
  - unfold outer_step_cnt. destruct (rsi_baseZ (S k)); lia.
Qed.

Lemma outer_margin_pin : (4 * outer_c_lo
                          <= 1024 * (6 * outer_c_lo - 4 * rsil_c0))%Q.
Proof.
  apply (proj1 (Qle_bool_iff (4 * outer_c_lo)
                (1024 * (6 * outer_c_lo - 4 * rsil_c0)))).
  vm_compute. reflexivity.
Qed.

Lemma outer_QofZ_le_inv : forall a b : Z,
  (rsi_QofZ a <= rsi_QofZ b)%Q -> (a <= b)%Z.
Proof.
  intros a b H.
  apply (proj2 (Qle_bool_iff (rsi_QofZ a) (rsi_QofZ b))) in H.
  unfold rsi_QofZ in H. cbn [Qnum Qden Qle_bool] in H.
  apply Z.leb_le in H. rewrite !Z.mul_1_r in H. exact H.
Qed.

Theorem outer_budget_N : forall n : nat,
  rsiQleT (rsi_psi_ub (4 * n)) (rsi_QofN (4 * n) * rsil_c0)%Q ->
  (outer_scanB (4 * n) <= 6 * 1024 * Z.of_nat n)%Z.
Proof.
  intros n Hq.
  pose proof (rsi_qleT_imp_le _ _ Hq) as Hpsi.
  pose proof (outer_splice_psi (4 * n)) as Hsp.
  assert (Hclo : (0 < outer_c_lo)%Q)
    by (unfold Qlt, outer_c_lo; cbn [Qnum Qden]; lia).
  assert (HNn : (0 <= rsi_QofZ (Z.of_nat n))%Q)
    by (apply rsi_QofZ_pos; lia).
  assert (HQ4 : (rsi_QofZ (Z.of_nat (4 * n)) == 4 * rsi_QofZ (Z.of_nat n))%Q).
  { unfold Qeq, rsi_QofN, rsi_QofZ. cbn [Qnum Qden Qmult].
    rewrite Nat2Z.inj_mul. lia. }
  change (rsi_QofN (4 * n)) with (rsi_QofZ (Z.of_nat (4 * n))) in Hpsi.
  rewrite HQ4 in Hpsi.
  assert (HcntQ : (rsi_QofN (outer_cnt (4 * n))
                   <= 4 * rsi_QofZ (Z.of_nat n))%Q).
  { apply (Qle_trans _ (rsi_QofZ (Z.of_nat (4 * n)))).
    - change (rsi_QofN (outer_cnt (4 * n)))
        with (rsi_QofZ (Z.of_nat (outer_cnt (4 * n)))).
      apply id_qle, outer_QofZ_le.
      apply (proj1 (Nat2Z.inj_le (outer_cnt (4 * n)) (4 * n))).
      apply outer_cnt_le_id.
    - rewrite HQ4. apply Qle_refl. }
  assert (HQ64 : (6144 * rsi_QofZ (Z.of_nat n)
                  == rsi_QofZ (6 * 1024 * Z.of_nat n))%Q).
  { unfold Qeq, rsi_QofZ. cbn [Qnum Qden Qmult]. lia. }
  assert (Hms : (4096 * (rsi_QofZ (Z.of_nat n) * rsil_c0)
                 + 4 * rsi_QofZ (Z.of_nat n) * outer_c_lo
                 <= 6144 * (rsi_QofZ (Z.of_nat n) * outer_c_lo))%Q).
  { assert (Hms_rw : (6144 * (rsi_QofZ (Z.of_nat n) * outer_c_lo)
                      == 4096 * (rsi_QofZ (Z.of_nat n) * rsil_c0)
                         + rsi_QofZ (Z.of_nat n)
                           * (1024 * (6 * outer_c_lo - 4 * rsil_c0)))%Q)
      by ring.
    rewrite Hms_rw.
    apply Qplus_le_compat.
    - apply Qle_refl.
    - assert (Hms_rw2 : (4 * rsi_QofZ (Z.of_nat n) * outer_c_lo
                         == (4 * outer_c_lo) * rsi_QofZ (Z.of_nat n))%Q)
        by ring.
      assert (Hms_rw3 : (rsi_QofZ (Z.of_nat n)
                         * (1024 * (6 * outer_c_lo - 4 * rsil_c0))
                         == (1024 * (6 * outer_c_lo - 4 * rsil_c0))
                            * rsi_QofZ (Z.of_nat n))%Q)
        by ring.
      rewrite Hms_rw2, Hms_rw3.
      apply Qmult_le_compat_r.
      + exact outer_margin_pin.
      + exact HNn. }
  assert (Hchain : (rsi_QofZ (outer_scanB (4 * n)) * outer_c_lo
                    <= rsi_QofZ (6 * 1024 * Z.of_nat n) * outer_c_lo)%Q).
  { rewrite <- HQ64.
    apply (Qle_trans _ (1024 * rsi_psi_ub (4 * n)
                        + rsi_QofN (outer_cnt (4 * n)) * outer_c_lo)).
    - exact Hsp.
    - apply (Qle_trans _ (1024 * (4 * rsi_QofZ (Z.of_nat n) * rsil_c0)
                          + 4 * rsi_QofZ (Z.of_nat n) * outer_c_lo)).
      + apply Qplus_le_compat.
        * rewrite (Qmult_comm 1024 (rsi_psi_ub (4 * n))).
          rewrite (Qmult_comm 1024 (4 * rsi_QofZ (Z.of_nat n) * rsil_c0)).
          apply Qmult_le_compat_r; [exact Hpsi |].
          apply (proj1 (Qle_bool_iff 0%Q 1024%Q)); vm_compute; reflexivity.
        * apply Qmult_le_compat_r; [exact HcntQ |].
          unfold Qle, outer_c_lo. cbn [Qnum Qden]. lia.
      + assert (Hrw1 : (1024 * (4 * rsi_QofZ (Z.of_nat n) * rsil_c0)
                        == 4096 * (rsi_QofZ (Z.of_nat n) * rsil_c0))%Q)
          by ring.
        assert (Hrw2 : (6144 * rsi_QofZ (Z.of_nat n) * outer_c_lo
                        == 6144 * (rsi_QofZ (Z.of_nat n) * outer_c_lo))%Q)
          by ring.
        rewrite Hrw1, Hrw2.
        exact Hms. }
  assert (Hdiv : (outer_scanB (4 * n) <= 6 * 1024 * Z.of_nat n)%Z).
  { unfold rsi_QofZ, Qle, outer_c_lo in Hchain.
    cbn [Qmult Qnum Qden] in Hchain.
    lia. }
  exact Hdiv.
Qed.
