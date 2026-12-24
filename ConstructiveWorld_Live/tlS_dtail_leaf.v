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
Require Import tlS_dseq_leaf.

Open Scope Q_scope.

(* ==================== 1. the shifted reciprocal difference ==================== *)

(* The shifted reciprocal difference at the integer point n. *)
Definition tlS_d_telterm (n : nat) : Q :=
  1 / (inject_Z (Z.of_nat n) - (1 # 2))
    - 1 / (inject_Z (Z.of_nat n) + (1 # 2)).

(* The difference equals the reciprocal of the adjacent product. *)
Lemma tlS_d_tel1 : forall n : nat, (1 <= n)%nat ->
  QeqT (tlS_d_telterm n)
       (1 / ((inject_Z (Z.of_nat n) - (1 # 2))
               * (inject_Z (Z.of_nat n) + (1 # 2)))).
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  apply qeq_imp_qeqT. unfold tlS_d_telterm.
  field; repeat split; intro Hbad; lra.
Qed.

(* The adjacent product equals d (d - 2) / 4 with d = 2n + 1. *)
Lemma tlS_d_tel_prod : forall n : nat, (1 <= n)%nat ->
  QeqT ((inject_Z (Z.of_nat n) - (1 # 2))
          * (inject_Z (Z.of_nat n) + (1 # 2)))
       (tlS_d_d n * (tlS_d_d n - 2) / 4).
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  apply qeq_imp_qeqT.
  unfold tlS_d_d.
  field; repeat split; intro Hbad; lra.
Qed.

(* ==================== 2. the telescoping partial sums ==================== *)

(* The partial sums of the shifted reciprocal difference from 1 to m. *)
Fixpoint tlS_d_telsum (m : nat) : Q :=
  match m with
  | O => 0%Q
  | S m' => tlS_d_telsum m' + tlS_d_telterm (S m')
  end.

(* The exact telescoping identity. *)
Lemma tlS_d_telsum_head : forall m : nat,
  QeqT (tlS_d_telsum m)
       (2 - 1 / (inject_Z (Z.of_nat m) + (1 # 2))).
Proof.
  intro m. apply qeq_imp_qeqT.
  induction m as [|m IH]; cbn [tlS_d_telsum].
  - vm_compute. reflexivity.
  - destruct m as [|m'].
    + vm_compute. reflexivity.
    + assert (Hq0 : (0 <= inject_Z (Z.of_nat (S m')))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      assert (Hj1 : (0 < inject_Z 1)%Q)
        by exact (tlS_e2_inj_lt0 1 (Nat.lt_0_succ 0)).
      rewrite IH.
      unfold tlS_d_telterm.
      replace (Z.of_nat (S (S m'))) with (Z.of_nat (S m') + 1)%Z by lia.
      rewrite inject_Z_plus.
      field; repeat split; intro Hbad; lra.
Qed.

(* The partial sum stays below its head value 2. *)
Lemma tlS_d_telsum_step : forall m : nat, QleT' (tlS_d_telsum m) 2.
Proof.
  intro m.
  assert (Hq0 : (0 <= inject_Z (Z.of_nat m))%Q) by (apply tlS_e2_inj_ge0; lia).
  assert (Hpos : (0 < 1 / (inject_Z (Z.of_nat m) + (1 # 2)))%Q)
    by (apply tlS_e2_inv_pos; lra).
  pose proof (tlS_d_telsum_head m) as H.
  apply qeqT_imp_qeq in H.
  apply le_imp_qleT. lra.
Qed.

(* ==================== 3. the square piece against the difference ==================== *)

(* The square piece of the gap is at most one twelfth of the shifted
   reciprocal difference: 1/(3d^2) <= (1/12)(1/(k-1/2) - 1/(k+1/2)). *)
Lemma tlS_d_glo_tel : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_glo n) ((1 # 12) * tlS_d_telterm n).
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd1 : (1 <= tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hd0 : (0 <= tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hdm2 : (0 < tlS_d_d n - 2)%Q) by (unfold tlS_d_d; lra).
  assert (Hd2 : (0 < tlS_d_d n * (tlS_d_d n - 2))%Q)
    by (apply Qmult_lt_0_compat; [ unfold tlS_d_d; lra | exact Hdm2 ]).
  assert (Ha : (0 < inject_Z (Z.of_nat n) - (1 # 2))%Q) by lra.
  assert (Hb : (0 < inject_Z (Z.of_nat n) + (1 # 2))%Q) by lra.
  assert (Hw : (0 < 3 * tlS_d_d n * tlS_d_d n
                  * (tlS_d_d n * (tlS_d_d n - 2)))%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  (* cross identities *)
  assert (I1 : (tlS_d_glo n
                  * (3 * tlS_d_d n * tlS_d_d n
                       * (tlS_d_d n * (tlS_d_d n - 2)))
                == tlS_d_d n * (tlS_d_d n - 2))%Q).
  { unfold tlS_d_glo. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  assert (I2 : ((1 # 12) * tlS_d_telterm n
                  * (3 * tlS_d_d n * tlS_d_d n
                       * (tlS_d_d n * (tlS_d_d n - 2)))
                == tlS_d_d n * tlS_d_d n)%Q).
  { rewrite (qeqT_imp_qeq _ _ (tlS_d_tel1 n Hn)).
    rewrite (qeqT_imp_qeq _ _ (tlS_d_tel_prod n Hn)).
    unfold tlS_d_d. field; repeat split; intro Hbad; lra. }
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_glo n) ((1 # 12) * tlS_d_telterm n)
           (3 * tlS_d_d n * tlS_d_d n
              * (tlS_d_d n * (tlS_d_d n - 2))) Hw).
  rewrite I1, I2. lra.
Qed.

(* ==================== 4. the depth-two lower edge ==================== *)

(* The closed form of the depth-two odd partial sum. *)
Lemma tlS_d_sum2_form : forall t : Q,
  QeqT (atanhQ_sum 2 t) (t + t * t * t * (1 # 3)).
Proof.
  intro t. apply qeq_imp_qeqT.
  unfold atanhQ_sum, qpow_nat, rcp, recip1, rpn.
  cbn -[Qeq].
  ring.
Qed.

(* The weighted depth-two lower edge of the step has the closed form
   1 + 1/(3d^2). *)
Lemma tlS_d_lb2_form : forall n : nat, (1 <= n)%nat ->
  QeqT (tlS_d_wt n * tlS_lb 2 (tlS_e2_arg n))
       (1 + tlS_d_glo n).
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd1 : (0 < tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hd2 : (0 < tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ unfold tlS_d_d; lra | exact Hd1 ]).
  assert (Hd3 : (0 < tlS_d_d n * (tlS_d_d n * tlS_d_d n))%Q)
    by (apply Qmult_lt_0_compat; [ exact Hd1 | exact Hd2 ]).
  assert (Ht : (tlS_at (tlS_e2_arg n) == tlS_d_t n)%Q).
  { replace (tlS_d_t n) with (1 / (2 * inject_Z (Z.of_nat n) + 1)) by reflexivity.
    exact (qeqT_imp_qeq _ _ (tlS_e2_at_form n Hn)). }
  apply qeq_imp_qeqT.
  unfold tlS_lb, tlS_d_wt.
  rewrite (tlS_d_sum_congr 2 _ _ Ht).
  rewrite (qeqT_imp_qeq _ _ (tlS_d_sum2_form (tlS_d_t n))).
  unfold tlS_d_t, tlS_d_glo, tlS_d_d.
  field; repeat split; intro Hbad; lra.
Qed.

(* The canonical lower edge increases with the depth. *)
Lemma tlS_d_lb_mono : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_lb 2 (tlS_e2_arg n)) (tlS_lb 5 (tlS_e2_arg n)).
Proof.
  intros n Hn.
  destruct (tlS_e2_at_bounds n Hn) as [Ht0 Ht1].
  assert (Ht0' : (0 <= tlS_at (tlS_e2_arg n))%Q) by (apply qleT_imp_le; exact Ht0).
  unfold tlS_lb. apply le_imp_qleT.
  apply (Qmult_le_compat_nonneg 2 2
           (atanhQ_sum 2 (tlS_at (tlS_e2_arg n)))
           (atanhQ_sum 5 (tlS_at (tlS_e2_arg n)))).
  - split; [ apply Qlt_le_weak; exact (tlS_e2_inj_lt 0 2 (Nat.lt_0_succ 1))
           | apply Qle_refl ].
  - split; [ apply (cp89_atanhQ_sum_pos (tlS_at (tlS_e2_arg n)) 2 Ht0')
           | apply qleT_imp_le;
             apply (cp89_atanhQ_mono (tlS_at (tlS_e2_arg n)) 2 3 Ht0') ].
Qed.

(* The depth-five weighted lower edge dominates one plus the square
   piece: the D-sequence lower gap gbar dominates g_lo in additive form. *)
Lemma tlS_d_gbar_dom : forall n : nat, (1 <= n)%nat ->
  QleT' (1 + tlS_d_glo n) (tlS_d_wt n * tlS_lb 5 (tlS_e2_arg n)).
Proof.
  intros n Hn.
  pose proof (tlS_d_lb_mono n Hn) as Hm.
  apply qleT_imp_le in Hm.
  assert (Hw : (tlS_d_wt n * tlS_lb 2 (tlS_e2_arg n) <= tlS_d_wt n * tlS_lb 5 (tlS_e2_arg n))%Q).
  { apply (tlS_arith.mult_le_l (tlS_lb 2 (tlS_e2_arg n))
             (tlS_lb 5 (tlS_e2_arg n)) (tlS_d_wt n)).
    - assert (Hq0 : (0 <= inject_Z (Z.of_nat n))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      unfold tlS_d_wt. lra.
    - exact Hm. }
  pose proof (tlS_d_lb2_form n Hn) as Hf.
  apply qeqT_imp_qeq in Hf.
  unfold tlS_d_wt.
  apply le_imp_qleT.
  rewrite <- Hf.
  exact Hw.
Qed.

(* ==================== 5. the one-ninth chain over the pieces ==================== *)

(* Helper: the square of d stays at least nine at every integer point. *)
Lemma tlS_d_sq9 : forall n : nat, (1 <= n)%nat ->
  (9 <= tlS_d_d n * tlS_d_d n)%Q.
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd3 : (3 <= tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hd0 : (0 <= tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hm : (3 * tlS_d_d n <= tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_le_compat_r; lra).
  assert (Hm2 : (3 * 3 <= tlS_d_d n * 3)%Q)
    by (apply Qmult_le_compat_r; lra).
  lra.
Qed.

(* Helper: nine times k stays below k times the square of d, so the
   printed numerators of the gap pieces ride the square face. *)
Lemma tlS_d_sq9_mul : forall (n : nat) (k : Q), (1 <= n)%nat -> (0 < k)%Q ->
  (9 * k <= k * (tlS_d_d n * tlS_d_d n))%Q.
Proof.
  intros n k Hn Hk.
  pose proof (tlS_d_sq9 n Hn) as Hx.
  pose proof (Qmult_le_compat_r 9 (tlS_d_d n * tlS_d_d n) k Hx
               (Qlt_le_weak 0 k Hk)) as Hm.
  assert (E : (k * (tlS_d_d n * tlS_d_d n)
               == (tlS_d_d n * tlS_d_d n) * k)%Q) by ring.
  rewrite E. exact Hm.
Qed.

(* The even powers of d are nonnegative at every integer point. *)
Lemma tlS_d_pow_nonneg : forall n : nat, (1 <= n)%nat ->
  (0 <= tlS_d_d n)%Q * (0 <= tlS_d_d n * tlS_d_d n)%Q *
  (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q *
  (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
     * tlS_d_d n * tlS_d_d n)%Q *
  (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q.
Proof.
  intros n Hn.
  assert (Hd3 : (3 <= tlS_d_d n)%Q)
    by exact (qleT_imp_le _ _ (tlS_d_d_ge3 n Hn)).
  assert (Hd0 : (0 <= tlS_d_d n)%Q) by lra.
  assert (Hd2 : (0 <= tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_le_0_compat; exact Hd0).
  assert (Hd3p : (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_le_0_compat; [ exact Hd2 | exact Hd0 ]).
  assert (Hd4 : (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_le_0_compat; [ exact Hd3p | exact Hd0 ]).
  assert (Hd5p : (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                    * tlS_d_d n)%Q)
    by (apply Qmult_le_0_compat; [ exact Hd4 | exact Hd0 ]).
  assert (Hd6 : (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_le_0_compat; [ exact Hd5p | exact Hd0 ]).
  assert (Hd7p : (0 <= tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                    * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_le_0_compat; [ exact Hd6 | exact Hd0 ]).
  repeat split.
  - exact Hd0.
  - exact Hd2.
  - exact Hd4.
  - exact Hd6.
  - apply Qmult_le_0_compat; [ exact Hd7p | exact Hd0 ].
Qed.

(* The fourth-power piece is at most one ninth of the square piece. *)
Lemma tlS_d_gq_rel : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gq n) ((1 # 9) * tlS_d_glo n).
Proof.
  intros n Hn.
  destruct (tlS_d_pow_nonneg n Hn) as [[[[Hp0 Hp2] Hp4] Hp6] Hp8].
  assert (Hdp : (0 < tlS_d_d n)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    unfold tlS_d_d. lra. }
  assert (Hx9 := tlS_d_sq9 n Hn).
  assert (Ha1 : (9 * 5 <= tlS_d_d n * tlS_d_d n * 5)%Q)
    by (apply Qmult_le_compat_r; [ exact Hx9 | apply Qlt_le_weak; exact (tlS_e2_inj_lt 0 5 (Nat.lt_0_succ 4)) ]).
  assert (H5 : (0 < 5)%Q) by lra.
  assert (Hnum : (27 <= 5 * tlS_d_d n * tlS_d_d n)%Q).
  { assert (E : (5 * tlS_d_d n * tlS_d_d n
                 == 5 * (tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E.
    apply (Qle_trans 27 (9 * 5) (5 * (tlS_d_d n * tlS_d_d n))).
    - lra.
    - exact (tlS_d_sq9_mul n 5 Hn H5).
  }
  assert (Hr : (27 * tlS_d_d n <= 5 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hnum | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hw : (0 < 5 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * 27 * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  assert (I1 : (tlS_d_gq n
                  * (5 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * 27 * tlS_d_d n)
                == 27 * tlS_d_d n)%Q).
  { unfold tlS_d_gq. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  assert (I2 : ((1 # 9) * tlS_d_glo n
                  * (5 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * 27 * tlS_d_d n)
                == 5 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_glo. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_gq n) ((1 # 9) * tlS_d_glo n)
           (5 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * 27 * tlS_d_d n) Hw).
  rewrite I1, I2. exact Hr.
Qed.

(* The sixth-power piece is at most one ninth of the fourth-power piece. *)
Lemma tlS_d_gs6_rel : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gs6 n) ((1 # 9) * tlS_d_gq n).
Proof.
  intros n Hn.
  destruct (tlS_d_pow_nonneg n Hn) as [[[[Hp0 Hp2] Hp4] Hp6] Hp8].
  assert (Hdp : (0 < tlS_d_d n)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    unfold tlS_d_d. lra. }
  assert (Hx9 := tlS_d_sq9 n Hn).
  assert (Ha1 : (9 * 7 <= tlS_d_d n * tlS_d_d n * 7)%Q)
    by (apply Qmult_le_compat_r; [ exact Hx9 | apply Qlt_le_weak; exact (tlS_e2_inj_lt 0 5 (Nat.lt_0_succ 4)) ]).
  assert (H7 : (0 < 7)%Q) by lra.
  assert (Hnum : (45 <= 7 * tlS_d_d n * tlS_d_d n)%Q).
  { assert (E : (7 * tlS_d_d n * tlS_d_d n
                 == 7 * (tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E.
    apply (Qle_trans 45 (9 * 7) (7 * (tlS_d_d n * tlS_d_d n))).
    - lra.
    - exact (tlS_d_sq9_mul n 7 Hn H7). }
  assert (Hr0 : (45 * tlS_d_d n <= 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hnum | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr : (45 * tlS_d_d n * tlS_d_d n
                  <= 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr0 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hw : (0 < 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * 45 * tlS_d_d n * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  assert (I1 : (tlS_d_gs6 n
                  * (7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * 45 * tlS_d_d n * tlS_d_d n)
                == 45 * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_gs6. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  assert (I2 : ((1 # 9) * tlS_d_gq n
                  * (7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * 45 * tlS_d_d n * tlS_d_d n)
                == 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_gq. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_gs6 n) ((1 # 9) * tlS_d_gq n)
           (7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * 45 * tlS_d_d n * tlS_d_d n) Hw).
  rewrite I1, I2. exact Hr.
Qed.

(* The eighth-power piece is at most one ninth of the sixth-power piece. *)
Lemma tlS_d_gs8_rel : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gs8 n) ((1 # 9) * tlS_d_gs6 n).
Proof.
  intros n Hn.
  destruct (tlS_d_pow_nonneg n Hn) as [[[[Hp0 Hp2] Hp4] Hp6] Hp8].
  assert (Hdp : (0 < tlS_d_d n)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    unfold tlS_d_d. lra. }
  assert (Hx9 := tlS_d_sq9 n Hn).
  assert (Ha1 : (9 * 9 <= tlS_d_d n * tlS_d_d n * 9)%Q)
    by (apply Qmult_le_compat_r; [ exact Hx9 | apply Qlt_le_weak; exact (tlS_e2_inj_lt 0 5 (Nat.lt_0_succ 4)) ]).
  assert (H9 : (0 < 9)%Q) by lra.
  assert (Hnum : (63 <= 9 * tlS_d_d n * tlS_d_d n)%Q).
  { assert (E : (9 * tlS_d_d n * tlS_d_d n
                 == 9 * (tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E.
    apply (Qle_trans 63 (9 * 9) (9 * (tlS_d_d n * tlS_d_d n))).
    - lra.
    - exact (tlS_d_sq9_mul n 9 Hn H9). }
  assert (Hr1 : (63 * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hnum | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr2 : (63 * tlS_d_d n * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr1 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr3 : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr2 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr4 : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr3 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr5 : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n
                <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr4 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n
                <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr5 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hw : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  assert (I1 : (tlS_d_gs8 n
                  * (9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n)
                == 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_gs8. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  assert (I2 : ((1 # 9) * tlS_d_gs6 n
                  * (9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n)
                == 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_gs6. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_gs8 n) ((1 # 9) * tlS_d_gs6 n)
           (9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n) Hw).
  rewrite I1, I2. exact Hr.
Qed.

(* The remainder piece is at most one ninth of the eighth-power piece. *)
Lemma tlS_d_gep_rel : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gep n) ((1 # 9) * tlS_d_gs8 n).
Proof.
  intros n Hn.
  assert (Hx9 := tlS_d_sq9 n Hn).
  assert (H11 : (0 < 11)%Q) by lra.
  assert (Hnum : (81 <= 11 * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { apply (Qle_trans 81 (11 * 8) (11 * (tlS_d_d n * tlS_d_d n - 1))).
    - lra.
    - assert (Hz : (8 <= tlS_d_d n * tlS_d_d n - 1)%Q).
      { pose proof (Qplus_le_compat 9 (tlS_d_d n * tlS_d_d n) (- 1) (- 1)
                     Hx9 (Qle_refl (- 1))) as Hz0.
        assert (E : (9 + (- 1) == 8)%Q) by ring.
        assert (E2 : (tlS_d_d n * tlS_d_d n + (- 1)
                      == tlS_d_d n * tlS_d_d n - 1)%Q) by ring.
        rewrite E, E2 in Hz0. exact Hz0. }
      assert (H88 : (8 * 11
                     <= (tlS_d_d n * tlS_d_d n - 1) * 11)%Q).
      { apply Qmult_le_compat_r; [ exact Hz | apply Qlt_le_weak; exact H11 ]. }
      assert (E3 : (11 * (tlS_d_d n * tlS_d_d n - 1)
                    == (tlS_d_d n * tlS_d_d n - 1) * 11)%Q) by ring.
      rewrite E3. exact H88. }
  destruct (tlS_d_pow_nonneg n Hn) as [[[[Hp0 Hp2] Hp4] Hp6] Hp8].
  assert (Hdp : (0 < tlS_d_d n)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    unfold tlS_d_d. lra. }
  assert (Hdm : (0 < tlS_d_d n * tlS_d_d n - 1)%Q).
  { assert (Hd3 : (3 <= tlS_d_d n)%Q)
      by exact (qleT_imp_le _ _ (tlS_d_d_ge3 n Hn)).
    assert (Hs : (3 * 3 <= tlS_d_d n * tlS_d_d n)%Q).
    { assert (H03 : (0 < 3)%Q) by lra.
      pose proof (Qmult_le_compat_r 3 (tlS_d_d n) 3 Hd3
                   (Qlt_le_weak 0 3 H03)) as Hm1.
      pose proof (Qmult_le_compat_r 3 (tlS_d_d n) (tlS_d_d n) Hd3
                   (Qlt_le_weak 0 (tlS_d_d n) Hdp)) as Hm2.
      apply (Qle_trans (3 * 3) (tlS_d_d n * 3) (tlS_d_d n * tlS_d_d n)).
      - exact Hm1.
      - rewrite (Qmult_comm (tlS_d_d n) 3). exact Hm2. }
    pose proof (Qplus_le_compat (3 * 3) (tlS_d_d n * tlS_d_d n) (- 1) (- 1)
                 Hs (Qle_refl (- 1))) as Hz0.
    assert (E : (3 * 3 + (- 1) == 8)%Q) by ring.
    assert (E2 : (tlS_d_d n * tlS_d_d n + (- 1)
                  == tlS_d_d n * tlS_d_d n - 1)%Q) by ring.
    rewrite E, E2 in Hz0.
    apply (Qlt_le_trans 0 8 (tlS_d_d n * tlS_d_d n - 1)).
    - lra.
    - exact Hz0. }
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd1 : (1 <= tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hd0p : (0 < tlS_d_d n)%Q) by lra.
  assert (Hd2p : (0 < tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; exact Hd0p).
  assert (Hd3p : (0 < tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hd2p | exact Hd0p ]).
  assert (Hd4p : (0 < tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hd3p | exact Hd0p ]).
  assert (Hd5p : (0 < tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hd4p | exact Hd0p ]).
  assert (Hd6p : (0 < tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hd5p | exact Hd0p ]).
  assert (Hd7p : (0 < tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (apply Qmult_lt_0_compat; [ exact Hd6p | exact Hd0p ]).
  assert (Hd8p : (0 < tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                   * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_lt_0_compat; [ exact Hd7p | exact Hd0p ]. }
  assert (Hr1 : (81 * tlS_d_d n
                <= 11 * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1) * tlS_d_d n)%Q) by ring.
    rewrite E.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n) Hnum (Qlt_le_weak 0 (tlS_d_d n) Hdp)). }
  assert (Hr2 : (81 * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n))%Q) by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n) Hnum Hp2). }
  assert (Hr3 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q) by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n * tlS_d_d n) Hnum (Qlt_le_weak 0 (tlS_d_d n * tlS_d_d n * tlS_d_d n) Hd3p)). }
  assert (Hr4 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q)
      by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q)
      by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hnum (Qlt_le_weak 0 (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hd4p)). }
  assert (Hr5 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                         * tlS_d_d n))%Q) by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n))%Q) by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)
             Hnum (Qlt_le_weak 0 (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hd5p)). }
  assert (Hr6 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                         * tlS_d_d n * tlS_d_d n))%Q) by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                * tlS_d_d n * tlS_d_d n) Hnum (Qlt_le_weak 0 (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hd6p)). }
  assert (Hr7 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                         * tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q) by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q) by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hnum (Qlt_le_weak 0 (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hd7p)). }
  assert (Hr : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { assert (E : (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * (tlS_d_d n * tlS_d_d n - 1)
                 == 11 * (tlS_d_d n * tlS_d_d n - 1)
                      * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                         * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q)
      by ring.
    assert (E2 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  == 81 * (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n))%Q)
      by ring.
    rewrite E, E2.
    exact (Qmult_le_compat_r 81 (11 * (tlS_d_d n * tlS_d_d n - 1))
             (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)
             Hnum (Qlt_le_weak 0 (tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hd8p)). }
  assert (Hw : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * (tlS_d_d n * tlS_d_d n - 1)
                  * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption; exact Hd8p).
  assert (I1 : (tlS_d_gep n
                  * (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * (tlS_d_d n * tlS_d_d n - 1)
                       * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)
                == 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_gep.
    field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  assert (I2 : ((1 # 9) * tlS_d_gs8 n
                  * (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * (tlS_d_d n * tlS_d_d n - 1)
                       * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                       * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)
                == 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * (tlS_d_d n * tlS_d_d n - 1))%Q).
  { unfold tlS_d_gs8.
    field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_gep n) ((1 # 9) * tlS_d_gs8 n)
           (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * (tlS_d_d n * tlS_d_d n - 1)
              * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hw).
  rewrite I1, I2. exact Hr.
Qed.

(* ==================== 6. the whole gap against the difference ==================== *)

(* The whole depth-five gap is at most one tenth of the shifted
   reciprocal difference. *)
Lemma tlS_d_g5_tel : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gedge5 n) ((1 # 10) * tlS_d_telterm n).
Proof.
  intros n Hn.
  destruct (tlS_d_parts_pos n Hn) as [[[[H1 H2] H3] H4] H5].
  apply qltT_imp_lt in H1. apply qltT_imp_lt in H2.
  apply qltT_imp_lt in H3. apply qltT_imp_lt in H4.
  apply qltT_imp_lt in H5.
  pose proof (tlS_d_glo_tel n Hn) as H6. apply qleT_imp_le in H6.
  pose proof (tlS_d_gq_rel n Hn) as H7. apply qleT_imp_le in H7.
  pose proof (tlS_d_gs6_rel n Hn) as H8. apply qleT_imp_le in H8.
  pose proof (tlS_d_gs8_rel n Hn) as H9. apply qleT_imp_le in H9.
  pose proof (tlS_d_gep_rel n Hn) as H10. apply qleT_imp_le in H10.
  apply le_imp_qleT. unfold tlS_d_gedge5. lra.
Qed.
