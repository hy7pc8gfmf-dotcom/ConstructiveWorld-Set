(* Mission. Tailchain leaf/corollary face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_stirling_error.
Require Import tlS_estep_leaf.

Open Scope Q_scope.

(* ==================== 1. the step pieces at depth five ==================== *)

(* The odd denominator d = 2n + 1 of the substitution value at the step. *)
Definition tlS_d_d (n : nat) : Q := 2 * inject_Z (Z.of_nat n) + 1.

(* The weight n + 1/2 of the elementary step. *)
Definition tlS_d_wt (n : nat) : Q := inject_Z (Z.of_nat n) + (1 # 2).

(* The substitution value 1/d at the step argument. *)
Definition tlS_d_t (n : nat) : Q := 1 / tlS_d_d n.

(* The depth-five upper edge in closed form at the substitution value. *)
Definition tlS_d_e5 (n : nat) : Q :=
  2 * (tlS_d_t n
         + tlS_d_t n * tlS_d_t n * tlS_d_t n * (1 # 3)
         + tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n
             * (1 # 5)
         + tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n
             * tlS_d_t n * tlS_d_t n * (1 # 7)
         + tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n
             * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n * (1 # 9)
         + tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n
             * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n * tlS_d_t n
             * tlS_d_t n * (1 # 11)
             * (1 / (1 - tlS_d_t n * tlS_d_t n))).

(* The five rational pieces of the depth-five gap g(n), in the order
   1/(3d^2), 1/(5d^4), 1/(7d^6), 1/(9d^8), 1/(11 d^8 (d-1)(d+1)). *)
Definition tlS_d_glo (n : nat) : Q :=
  1 / (3 * tlS_d_d n * tlS_d_d n).
Definition tlS_d_gq (n : nat) : Q :=
  1 / (5 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n).
Definition tlS_d_gs6 (n : nat) : Q :=
  1 / (7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
         * tlS_d_d n * tlS_d_d n).
Definition tlS_d_gs8 (n : nat) : Q :=
  1 / (9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
         * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n).
Definition tlS_d_gep (n : nat) : Q :=
  1 / (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
         * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
         * (tlS_d_d n - 1) * (tlS_d_d n + 1)).

(* The depth-five gap itself. *)
Definition tlS_d_gedge5 (n : nat) : Q :=
  tlS_d_glo n + tlS_d_gq n + tlS_d_gs6 n + tlS_d_gs8 n + tlS_d_gep n.

(* The step width 1/(4n(n+1)). *)
Definition tlS_d_wub (n : nat) : Q :=
  1 / (4 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)).

(* ==================== 2. congruence plumbing for the carriers ==================== *)

(* The power respects the rational equality. *)
Lemma tlS_d_qpow_congr : forall (k : nat) (u v : Q),
  u == v -> qpow_nat u k == qpow_nat v k.
Proof.
  induction k as [|k IH]; intros u v H; cbn [qpow_nat].
  - reflexivity.
  - apply Qmult_comp. exact H. apply IH. exact H.
Qed.

(* The odd partial sum respects the rational equality. *)
Lemma tlS_d_sum_congr : forall (K : nat) (u v : Q),
  u == v -> atanhQ_sum K u == atanhQ_sum K v.
Proof.
  induction K as [|K IH]; intros u v H; cbn [atanhQ_sum].
  - reflexivity.
  - apply Qplus_comp.
    + apply IH. exact H.
    + apply Qmult_comp.
      * apply tlS_d_qpow_congr. exact H.
      * reflexivity.
Qed.

(* The remainder respects the rational equality. *)
Lemma tlS_d_tail_congr : forall (K : nat) (u v : Q),
  u == v -> atanhQ_tail K u == atanhQ_tail K v.
Proof.
  intros K u v H. unfold atanhQ_tail. unfold Qdiv.
  apply Qmult_comp.
  - apply Qmult_comp.
    + apply tlS_d_qpow_congr. exact H.
    + reflexivity.
  - apply Qinv_comp. apply Qplus_comp.
    + reflexivity.
    + apply Qopp_comp. apply tlS_d_qpow_congr. exact H.
Qed.

(* The closed form of the depth-five odd partial sum. *)
Lemma tlS_d_sum5_form : forall t : Q,
  QeqT (atanhQ_sum 5 t)
       (t
          + t * t * t * (1 # 3)
          + t * t * t * t * t * (1 # 5)
          + t * t * t * t * t * t * t * (1 # 7)
          + t * t * t * t * t * t * t * t * t * (1 # 9)).
Proof.
  intro t. apply qeq_imp_qeqT.
  unfold atanhQ_sum, qpow_nat, rcp, recip1, rpn.
  cbn -[Qeq].
  ring.
Qed.

(* The closed form of the depth-five remainder. *)
Lemma tlS_d_tail5_form : forall t : Q,
  QeqT (atanhQ_tail 5 t)
       (t * t * t * t * t * t * t * t * t * t * t
          * (1 # 11) * (1 / (1 - t * t))).
Proof.
  intro t. apply qeq_imp_qeqT.
  unfold atanhQ_tail, qpow_nat, rcp, recip1, rpn, Qdiv.
  cbn -[Qeq].
  rewrite !Qmult_1_r.
  apply Qmult_comp.
  - ring.
  - rewrite Qmult_1_l. reflexivity.
Qed.

(* The bridge: the canonical depth-five upper edge at the step argument
   equals the closed form at the substitution value 1/d. *)
Lemma tlS_d_ub5_form : forall n : nat, (1 <= n)%nat ->
  QeqT (tlS_ub 5 (tlS_e2_arg n)) (tlS_d_e5 n).
Proof.
  intros n Hn.
  assert (Ht : (tlS_at (tlS_e2_arg n) == tlS_d_t n)%Q).
  { replace (tlS_d_t n) with (1 / (2 * inject_Z (Z.of_nat n) + 1)) by reflexivity.
    exact (qeqT_imp_qeq _ _ (tlS_e2_at_form n Hn)). }
  apply qeq_imp_qeqT.
  unfold tlS_ub, tlS_d_e5, tlS_d_t.
  rewrite (tlS_d_sum_congr 5 _ _ Ht).
  rewrite (tlS_d_tail_congr 5 _ _ Ht).
  rewrite (qeqT_imp_qeq _ _ (tlS_d_sum5_form (tlS_d_t n))).
  rewrite (qeqT_imp_qeq _ _ (tlS_d_tail5_form (tlS_d_t n))).
  reflexivity.
Qed.

(* ==================== 3. the order plumbing ==================== *)

(* The denominator stays at 3 or above at every integer point. *)
Lemma tlS_d_d_ge3 : forall n : nat, (1 <= n)%nat -> QleT' 3 (tlS_d_d n).
Proof.
  intros n Hn. apply le_imp_qleT. unfold tlS_d_d.
  assert (Hq : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  lra.
Qed.

(* The weight equals d / 2. *)
Lemma tlS_d_wt_form : forall n : nat, QeqT (tlS_d_wt n) (tlS_d_d n / 2).
Proof.
  intro n. apply qeq_imp_qeqT. unfold tlS_d_wt, tlS_d_d. field.
Qed.

(* ==================== 4. the closed form of the weighted upper edge ==================== *)

(* The exact closed form: the weighted depth-five upper edge of the step
   bracket equals 1 + g(n) with the five explicit pieces. *)
Lemma tlS_d_gform : forall n : nat, (1 <= n)%nat ->
  QeqT (tlS_d_wt n * tlS_ub 5 (tlS_e2_arg n))
       (1 + tlS_d_gedge5 n).
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd1 : (1 <= 2 * inject_Z (Z.of_nat n) + 1)%Q) by (unfold tlS_d_d; lra).
  assert (Hd0 : (0 <= 2 * inject_Z (Z.of_nat n) + 1)%Q) by (unfold tlS_d_d; lra).
  assert (Hd2 : (0 < (2 * inject_Z (Z.of_nat n) + 1) * (2 * inject_Z (Z.of_nat n) + 1) - 1)%Q).
  { pose proof (tlS_e2_sq_ge_self _ Hd0 Hd1) as Hs. lra. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (tlS_d_ub5_form n Hn)).
  unfold tlS_d_wt, tlS_d_e5, tlS_d_t, tlS_d_gedge5, tlS_d_glo,
         tlS_d_gq, tlS_d_gs6, tlS_d_gs8, tlS_d_gep, tlS_d_d.
  field; repeat split; intro Hbad; lra.
Qed.

(* ==================== 5. positivity of the pieces ==================== *)

(* All five pieces of the gap are positive at every integer point. *)
Lemma tlS_d_parts_pos : forall n : nat, (1 <= n)%nat ->
  (QltT 0 (tlS_d_glo n)) * (QltT 0 (tlS_d_gq n)) *
  (QltT 0 (tlS_d_gs6 n)) * (QltT 0 (tlS_d_gs8 n)) *
  (QltT 0 (tlS_d_gep n)).
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd0 : (0 < tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hp2 : (0 < tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hg1 : (0 < 3 * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; lra).
  assert (Hg2 : (0 < 3 * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hg1 | exact Hd0 ]).
  assert (Hf1 : (0 < 5 * tlS_d_d n)%Q) by (apply Qmult_lt_0_compat; lra).
  assert (Hf2 : (0 < 5 * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hf1 | exact Hd0 ]).
  assert (Hf3 : (0 < 5 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hf2 | exact Hd0 ]).
  assert (Hf4 : (0 < 5 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hf3 | exact Hd0 ]).
  assert (Hs1 : (0 < 7 * tlS_d_d n)%Q) by (apply Qmult_lt_0_compat; lra).
  assert (Hs2 : (0 < 7 * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hs1 | exact Hd0 ]).
  assert (Hs3 : (0 < 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hs2 | exact Hd0 ]).
  assert (Hs4 : (0 < 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hs3 | exact Hd0 ]).
  assert (Hs5 : (0 < 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hs4 | exact Hd0 ]).
  assert (Hs6 : (0 < 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hs5 | exact Hd0 ]).
  assert (He1 : (0 < 9 * tlS_d_d n)%Q) by (apply Qmult_lt_0_compat; lra).
  assert (He2 : (0 < 9 * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He1 | exact Hd0 ]).
  assert (He3 : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He2 | exact Hd0 ]).
  assert (He4 : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He3 | exact Hd0 ]).
  assert (He5 : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He4 | exact Hd0 ]).
  assert (He6 : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He5 | exact Hd0 ]).
  assert (He7 : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He6 | exact Hd0 ]).
  assert (He8 : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact He7 | exact Hd0 ]).
  assert (Hl1 : (0 < 11 * tlS_d_d n)%Q) by (apply Qmult_lt_0_compat; lra).
  assert (Hl2 : (0 < 11 * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl1 | exact Hd0 ]).
  assert (Hl3 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl2 | exact Hd0 ]).
  assert (Hl4 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl3 | exact Hd0 ]).
  assert (Hl5 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl4 | exact Hd0 ]).
  assert (Hl6 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl5 | exact Hd0 ]).
  assert (Hl7 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl6 | exact Hd0 ]).
  assert (Hl8 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl7 | exact Hd0 ]).
  assert (Hl9 : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * (tlS_d_d n - 1))%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl8 | unfold tlS_d_d; lra ]).
  assert (HlA : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * (tlS_d_d n - 1) * (tlS_d_d n + 1))%Q)
    by (apply Qmult_lt_0_compat; [ exact Hl9 | unfold tlS_d_d; lra ]).
  repeat split.
  - apply qlt_imp_qltT. apply tlS_e2_inv_pos. exact Hg2.
  - apply qlt_imp_qltT. apply tlS_e2_inv_pos. exact Hf4.
  - apply qlt_imp_qltT. apply tlS_e2_inv_pos. exact Hs6.
  - apply qlt_imp_qltT. apply tlS_e2_inv_pos. exact He8.
  - apply qlt_imp_qltT. apply tlS_e2_inv_pos. exact HlA.
Qed.

(* The weighted upper edge is strictly above one: the gap is strict. *)
Lemma tlS_d_gpos : forall n : nat, (1 <= n)%nat ->
  QltT 1 (tlS_d_wt n * tlS_ub 5 (tlS_e2_arg n)).
Proof.
  intros n Hn.
  destruct (tlS_d_parts_pos n Hn) as [[[[Hp1 Hp2] Hp3] Hp4] Hp5].
  apply qltT_imp_lt in Hp1. apply qltT_imp_lt in Hp2.
  apply qltT_imp_lt in Hp3. apply qltT_imp_lt in Hp4.
  apply qltT_imp_lt in Hp5.
  pose proof (tlS_d_gform n Hn) as H.
  apply qeqT_imp_qeq in H.
  unfold tlS_d_gedge5 in H.
  apply qlt_imp_qltT. lra.
Qed.

(* The width face: the weighted upper edge stays below 1 + 1/(4n(n+1)). *)
Lemma tlS_d_gwidth : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_wt n * tlS_ub 5 (tlS_e2_arg n)) (1 + tlS_d_wub n).
Proof.
  intros n Hn. unfold tlS_d_wub.
  apply (tlS_e2_step_ub_le1p n 5 Hn); lia.
Qed.

