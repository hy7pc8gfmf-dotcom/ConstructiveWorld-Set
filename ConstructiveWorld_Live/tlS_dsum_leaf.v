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

(* ==================== 1. the carriers ==================== *)

(* The certified depth of the log bracket at the integer point m. *)
Definition tlS_s_depth (m : nat) : nat := 8 * m * (m + 1) + 24.

(* The sixth piece of the depth-six lower edge at the step n: 1/(11d^10). *)
Definition tlS_s_e10 (n : nat) : Q :=
  1 / (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
        * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
        * tlS_d_d n * tlS_d_d n).

(* The depth-six lower-edge piece sum at the integer point n: the exact
   weighted depth-six lower edge minus one. *)
Definition tlS_s_lampieces (n : nat) : Q :=
  tlS_d_glo n + tlS_d_gq n + tlS_d_gs6 n + tlS_d_gs8 n + tlS_s_e10 n.

(* The rational certificate sum of the lower-edge pieces. *)
Fixpoint tlS_s_lam (m : nat) : Q :=
  match m with
  | O => 0%Q
  | S m' => tlS_s_lam m' + tlS_s_lampieces (S m')
  end.

(* The square-piece sum. *)
Fixpoint tlS_s_lam2 (m : nat) : Q :=
  match m with
  | O => 0%Q
  | S m' => tlS_s_lam2 m' + tlS_d_glo (S m')
  end.

(* The certified rational pair of the Stirling constant: twice one minus
   the certificate sum at the certificate depth 50000. *)
Definition tlS_s_w : Q := 2 - 2 * tlS_s_lam 50000.

(* The reciprocal respects the injective form. *)
Lemma tlS_s_rcp_form : forall k : nat,
  QeqT (rcp k) (1 / (inject_Z (Z.of_nat k) + 1)).
Proof.
  intro k. apply qeq_imp_qeqT.
  assert (H1 : (inject_Z 1 == 1)%Q) by reflexivity.
  rewrite <- H1.
  rewrite <- inject_Z_plus.
  rewrite <- cp89_Zpos_rpn.
  unfold inject_Z, rcp, recip1, Qdiv, Qmult, Qinv.
  cbn [Qmult Qinv Z.mul Pos.mul].
  reflexivity.
Qed.

(* ==================== 2. the power plumbing ==================== *)

(* Powers split over a product of indices. *)
Lemma tlS_s_qpow_split : forall (t : Q) (a b : nat),
  QeqT (qpow_nat t (a * b)) (qpow_nat (qpow_nat t a) b).
Proof.
  intros t a b. induction b as [|b IH].
  - replace (a * 0)%nat with 0%nat by lia. apply qeq_imp_qeqT.
    change (qpow_nat (qpow_nat t a) 0) with 1%Q. reflexivity.
  - replace (a * S b)%nat with (a * b + a)%nat by lia.
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add t (a * b) a)).
    change (qpow_nat (qpow_nat t a) (S b))
      with (qpow_nat t a * qpow_nat (qpow_nat t a) b)%Q.
    rewrite <- (qeqT_imp_qeq _ _ IH).
    ring.
Qed.

(* ==================== 3. the inner arithmetic module ==================== *)

Module tlS_s_arith.

  (* Powers of a rational in [0,1] stay below one. *)
  Lemma qpow_le1 : forall (t : Q) (k : nat), (0 <= t)%Q -> (t <= 1)%Q ->
    (qpow_nat t k <= 1)%Q.
  Proof.
    intros t k H0 H1. induction k as [|k IH].
    - change (qpow_nat t 0) with 1%Q. apply Qle_refl.
    - change (qpow_nat t (S k)) with (t * qpow_nat t k)%Q.
      assert (Hle : (t * qpow_nat t k <= 1 * qpow_nat t k)%Q)
        by (apply (Qmult_le_compat_r t 1 (qpow_nat t k));
            [ exact H1 | apply cp89_qpow_nat_pos; exact H0 ]).
      rewrite Qmult_1_l in Hle.
      apply (Qle_trans (t * qpow_nat t k) (qpow_nat t k) 1); [ exact Hle | exact IH ].
  Qed.

  (* Powers shrink as the exponent grows on [0,1]. *)
  Lemma qpow_dec : forall (t : Q) (a b : nat), (0 <= t)%Q -> (t <= 1)%Q ->
    (a <= b)%nat -> (qpow_nat t b <= qpow_nat t a)%Q.
  Proof.
    intros t a b H0 H1 Hab.
    replace b with (a + (b - a))%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add t a (b - a))).
    change (qpow_nat t (a + (b - a)))
      with (qpow_nat t a * qpow_nat t (b - a))%Q.
    assert (Hp : (qpow_nat t (b - a) <= 1)%Q) by (apply qpow_le1; assumption).
    assert (Hle : (qpow_nat t (b - a) * qpow_nat t a
                    <= 1 * qpow_nat t a)%Q)
      by (apply (Qmult_le_compat_r (qpow_nat t (b - a)) 1 (qpow_nat t a));
          [ exact Hp | apply cp89_qpow_nat_pos; exact H0 ]).
    rewrite Qmult_1_l in Hle.
    rewrite (Qmult_comm (qpow_nat t (b - a)) (qpow_nat t a)) in Hle.
    exact Hle.
  Qed.

  (* Powers grow with the base on the nonnegative half line. *)
  Lemma qpow_mono : forall (u v : Q) (k : nat), (0 <= u)%Q -> (u <= v)%Q ->
    (qpow_nat u k <= qpow_nat v k)%Q.
  Proof.
    intros u v k H0 Huv. induction k as [|k IH].
    - change (qpow_nat u 0) with 1%Q. change (qpow_nat v 0) with 1%Q.
      apply Qle_refl.
    - change (qpow_nat u (S k)) with (u * qpow_nat u k)%Q.
      change (qpow_nat v (S k)) with (v * qpow_nat v k)%Q.
      apply (Qle_trans (u * qpow_nat u k) (v * qpow_nat u k)
                       (v * qpow_nat v k)).
      * apply (Qmult_le_compat_r u v (qpow_nat u k)).
        -- exact Huv.
        -- apply cp89_qpow_nat_pos. exact H0.
      * rewrite (Qmult_comm v (qpow_nat u k)), (Qmult_comm v (qpow_nat v k)).
        apply (Qmult_le_compat_r (qpow_nat u k) (qpow_nat v k) v).
        -- exact IH.
        -- lra.
  Qed.

End tlS_s_arith.


(* The square of d stays at least nine at every integer point. *)
Lemma tlS_s_sq9 : forall n : nat, (1 <= n)%nat ->
  (9 <= tlS_d_d n * tlS_d_d n)%Q.
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd3 : (3 <= tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  replace 9%Q with (3 * 3)%Q by (vm_compute; reflexivity).
  apply (Qmult_le_compat_nonneg 3 (tlS_d_d n) 3 (tlS_d_d n)).
  - split; [ lra | exact Hd3 ].
  - split; [ lra | exact Hd3 ].
Qed.

(* ==================== 4. the one-ninth chain ==================== *)

(* The fourth-power piece is at most one ninth of the square piece. *)
Lemma tlS_s_relq : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gq n) ((1 # 9) * tlS_d_glo n).
Proof.
  intros n Hn.
  assert (Hdp : (0 < tlS_d_d n)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    unfold tlS_d_d. lra. }
  assert (Hx9 := tlS_s_sq9 n Hn).
  assert (Hnum : (27 <= 5 * tlS_d_d n * tlS_d_d n)%Q) by lra.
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
Lemma tlS_s_rels6 : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gs6 n) ((1 # 9) * tlS_d_gq n).
Proof.
  intros n Hn.
  assert (Hx9 := tlS_s_sq9 n Hn).
  assert (Hr : (45 <= 7 * (tlS_d_d n * tlS_d_d n))%Q) by lra.
  destruct (tlS_d_parts_pos n Hn) as [[[[Hp1 Hp2] Hp3] Hp4] Hp5].
  apply qltT_imp_lt in Hp2.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd0p : (0 < tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hw : (0 < 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * 45 * tlS_d_d n * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_gs6 n) ((1 # 9) * tlS_d_gq n)
           (7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * 45 * tlS_d_d n * tlS_d_d n) Hw).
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
  assert (Hnum : (45 <= 7 * tlS_d_d n * tlS_d_d n)%Q) by lra.
  assert (Hr0 : (45 * tlS_d_d n <= 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hnum | apply Qlt_le_weak; exact Hd0p ]. }
  assert (Hrm : (45 * tlS_d_d n * tlS_d_d n
                  <= 7 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr0 | apply Qlt_le_weak; exact Hd0p ]. }
  rewrite I1, I2. exact Hrm.
Qed.

(* The eighth-power piece is at most one ninth of the sixth-power piece. *)
Lemma tlS_s_rels8 : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_d_gs8 n) ((1 # 9) * tlS_d_gs6 n).
Proof.
  intros n Hn.
  assert (Hx9 := tlS_s_sq9 n Hn).
  assert (Hr : (63 <= 9 * (tlS_d_d n * tlS_d_d n))%Q) by lra.
  destruct (tlS_d_parts_pos n Hn) as [[[[Hp1 Hp2] Hp3] Hp4] Hp5].
  apply qltT_imp_lt in Hp3.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hd0p : (0 < tlS_d_d n)%Q) by (unfold tlS_d_d; lra).
  assert (Hw : (0 < 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_d_gs8 n) ((1 # 9) * tlS_d_gs6 n)
           (9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * 63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n) Hw).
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
  assert (Hnum : (63 <= 9 * tlS_d_d n * tlS_d_d n)%Q) by lra.
  assert (Hr1 : (63 * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hnum | apply Qlt_le_weak; exact Hd0p ]. }
  assert (Hr2 : (63 * tlS_d_d n * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr1 | apply Qlt_le_weak; exact Hd0p ]. }
  assert (Hr3 : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr2 | apply Qlt_le_weak; exact Hd0p ]. }
  assert (Hr4 : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr3 | apply Qlt_le_weak; exact Hd0p ]. }
  assert (Hr5 : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n
                <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr4 | apply Qlt_le_weak; exact Hd0p ]. }
  assert (Hrm : (63 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n
                <= 9 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr5 | apply Qlt_le_weak; exact Hd0p ]. }
  rewrite I1, I2. exact Hrm.
Qed.

(* The tenth-power piece is at most one ninth of the eighth-power piece. *)
Lemma tlS_s_rele10 : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_s_e10 n) ((1 # 9) * tlS_d_gs8 n).
Proof.
  intros n Hn.
  assert (Hx9 := tlS_s_sq9 n Hn).
  assert (Hdp : (0 < tlS_d_d n)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    unfold tlS_d_d. lra. }
  assert (Hnum : (81 <= 11 * tlS_d_d n * tlS_d_d n)%Q) by lra.
  assert (Hr1 : (81 * tlS_d_d n
                  <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hnum | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr2 : (81 * tlS_d_d n * tlS_d_d n
                  <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr1 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr3 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr2 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr4 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr3 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr5 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr4 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr6 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr5 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hr7 : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr6 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hrm : (81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                  * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                <= 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                     * tlS_d_d n * tlS_d_d n)%Q).
  { apply Qmult_le_compat_r; [ exact Hr7 | apply Qlt_le_weak; exact Hdp ]. }
  assert (Hw : (0 < 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n
                 * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
  apply le_imp_qleT.
  apply (tlS_arith.cancel_le (tlS_s_e10 n) ((1 # 9) * tlS_d_gs8 n)
           (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n
              * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
              * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n) Hw).
  assert (I1 : (tlS_s_e10 n
                 * (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n
                      * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)
               == 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                    * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_s_e10. field; repeat split; intro Hbad;
      unfold tlS_d_d in *; lra. }
  assert (I2 : ((1 # 9) * tlS_d_gs8 n
                 * (11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n
                      * 81 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                      * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n)
               == 11 * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                    * tlS_d_d n * tlS_d_d n * tlS_d_d n * tlS_d_d n
                    * tlS_d_d n * tlS_d_d n)%Q).
  { unfold tlS_d_gs8. field; repeat split; intro Hbad; unfold tlS_d_d in *; lra. }
  rewrite I1, I2. exact Hrm.
Qed.

(* The depth-six piece sum is at most nine eighths of the square piece. *)
Lemma tlS_s_lamp_le : forall n : nat, (1 <= n)%nat ->
  QleT' (tlS_s_lampieces n) ((9 # 8) * tlS_d_glo n).
Proof.
  intros n Hn.
  pose proof (tlS_s_relq n Hn) as R1. apply qleT_imp_le in R1.
  pose proof (tlS_s_rels6 n Hn) as R2. apply qleT_imp_le in R2.
  pose proof (tlS_s_rels8 n Hn) as R3. apply qleT_imp_le in R3.
  pose proof (tlS_s_rele10 n Hn) as R4. apply qleT_imp_le in R4.
  destruct (tlS_d_parts_pos n Hn) as [[[[Hp1 Hp2] Hp3] Hp4] Hp5].
  apply qltT_imp_lt in Hp1.
  assert (Hchain : (tlS_d_gq n + tlS_d_gs6 n + tlS_d_gs8 n + tlS_s_e10 n
                     <= (1 # 8) * tlS_d_glo n)%Q) by lra.
  unfold tlS_s_lampieces.
  apply le_imp_qleT. lra.
Qed.

(* ==================== 5. the square-piece windows ==================== *)

(* The injective form of the successor. *)
Lemma tlS_s_inj_succ : forall n : nat,
  QeqT (inject_Z (Z.of_nat (S n))) (inject_Z (Z.of_nat n) + 1).
Proof.
  intro n. apply qeq_imp_qeqT.
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
  rewrite inject_Z_plus. reflexivity.
Qed.

(* Per-piece telescope bound. *)
Lemma tlS_s_glo_piece : forall n : nat, (1 <= n)%nat ->
  (tlS_d_glo n <= 1 / (12 * inject_Z (Z.of_nat n)
                        * (inject_Z (Z.of_nat n) + 1)))%Q.
Proof.
  intros n Hn.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hden : (0 < 12 * inject_Z (Z.of_nat n)
                    * (inject_Z (Z.of_nat n) + 1)
                    * (3 * tlS_d_d n * tlS_d_d n))%Q)
    by (repeat apply Qmult_lt_0_compat; try lra; try assumption;
        unfold tlS_d_d; lra).
  apply (tlS_arith.cancel_le (tlS_d_glo n)
           (1 / (12 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)))
           (12 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
              * (3 * tlS_d_d n * tlS_d_d n)) Hden).
  assert (I1 : (tlS_d_glo n
                 * (12 * inject_Z (Z.of_nat n)
                      * (inject_Z (Z.of_nat n) + 1)
                      * (3 * tlS_d_d n * tlS_d_d n))
                == 12 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1))%Q).
  { unfold tlS_d_glo. field; repeat split; intro Hbad;
      rewrite ?Hbad in Hden; rewrite ?Hbad in Hq1; lra. }
  assert (I2 : (1 / (12 * inject_Z (Z.of_nat n)
                      * (inject_Z (Z.of_nat n) + 1))
                 * (12 * inject_Z (Z.of_nat n)
                      * (inject_Z (Z.of_nat n) + 1)
                      * (3 * tlS_d_d n * tlS_d_d n))
                == 3 * tlS_d_d n * tlS_d_d n)%Q).
  { field; repeat split; intro Hbad; rewrite ?Hbad in Hden; rewrite ?Hbad in Hq1; lra. }
  rewrite I1, I2.
  unfold tlS_d_d. lra.
Qed.

(* The square-piece window stays below the telescoping window. *)
Lemma tlS_s_lam2_win_ub : forall m N : nat, (1 <= m)%nat -> (m <= N)%nat ->
  QleT' (tlS_s_lam2 N - tlS_s_lam2 (pred m))
        ((1 # 12) * (1 / inject_Z (Z.of_nat m)
                     - 1 / (inject_Z (Z.of_nat N) + 1))).
Proof.
  intros m N Hm HmN.
  assert (Hpiece := tlS_s_glo_piece).
  revert HmN.
  induction N as [|N IH].
  - intro HmN. exfalso. lia.
  - intro HmN.
    destruct (Nat.eq_dec m (S N)) as [Heq | Hlt].
    + subst m.
      assert (Hq1 : (1 <= inject_Z (Z.of_nat (S N)))%Q)
        by (apply tlS_e2_inj_le1; lia).
      assert (Hq0 : (0 <= inject_Z (Z.of_nat N))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      assert (Hda : (0 < inject_Z (Z.of_nat (S N))
                          * (inject_Z (Z.of_nat (S N)) + 1))%Q)
        by (apply Qmult_lt_0_compat; lra).
      apply le_imp_qleT.
      cbn [tlS_s_lam2 pred].
      assert (E : ((1 # 12) * (1 / inject_Z (Z.of_nat (S N))
                              - 1 / (inject_Z (Z.of_nat (S N)) + 1))
                   == 1 / (12 * inject_Z (Z.of_nat (S N))
                            * (inject_Z (Z.of_nat (S N)) + 1)))%Q).
      { field; repeat split; intro Hbad; rewrite ?Hbad in Hda; rewrite ?Hbad in Hq1; lra. }
      apply (Qle_trans (tlS_s_lam2 N + tlS_d_glo (S N) - tlS_s_lam2 N)
                       (1 / (12 * inject_Z (Z.of_nat (S N))
                              * (inject_Z (Z.of_nat (S N)) + 1)))
                       ((1 # 12) * (1 / inject_Z (Z.of_nat (S N))
                                 - 1 / (inject_Z (Z.of_nat (S N)) + 1)))).
      { assert (Hb1 : (1 <= S N)%nat) by lia; assert (Hb := Hpiece (S N) Hb1). lra. }
      { apply qeq_imp_le. symmetry. exact E. }
    + assert (HmN' : (m <= N)%nat) by lia.
      pose proof (IH HmN') as IHw.
      apply qleT_imp_le in IHw.
      assert (Hq1 : (1 <= inject_Z (Z.of_nat (S N)))%Q)
        by (apply tlS_e2_inj_le1; lia).
      assert (Hq0 : (0 <= inject_Z (Z.of_nat N))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      assert (Hpn : (0 < inject_Z (Z.of_nat N) + 1)%Q) by lra.
      assert (Hpn2 : (0 < inject_Z (Z.of_nat N) + 2)%Q) by lra.
      assert (Hd12 : (0 < 12 * (inject_Z (Z.of_nat N) + 1)
                           * (inject_Z (Z.of_nat N) + 2))%Q)
        by (repeat apply Qmult_lt_0_compat; lra).
      assert (Hmp : (0 < inject_Z (Z.of_nat m))%Q)
        by (apply tlS_e2_inj_lt0; lia).
      assert (Hb1 : (1 <= S N)%nat) by lia; assert (Hb := Hpiece (S N) Hb1).
      rewrite (qeqT_imp_qeq _ _ (tlS_s_inj_succ N)) in Hb.
      assert (E2p : ((inject_Z (Z.of_nat N) + 1) + 1
                      == inject_Z (Z.of_nat N) + 2)%Q) by lra.
      rewrite E2p in Hb.
      apply le_imp_qleT.
      cbn [tlS_s_lam2].
      rewrite (qeqT_imp_qeq _ _ (tlS_s_inj_succ N)).
      rewrite E2p.
      assert (Eadd : (1 / (12 * (inject_Z (Z.of_nat N) + 1)
                             * (inject_Z (Z.of_nat N) + 2))
                      == (1 # 12) * (1 / inject_Z (Z.of_nat m)
                                  - 1 / (inject_Z (Z.of_nat N) + 2))
                         - (1 # 12) * (1 / inject_Z (Z.of_nat m)
                                    - 1 / (inject_Z (Z.of_nat N) + 1)))%Q).
      { field; repeat split; intro Hbad;
          rewrite ?Hbad in Hpn; rewrite ?Hbad in Hpn2; rewrite ?Hbad in Hd12; rewrite ?Hbad in Hmp; lra. }
      rewrite Eadd in Hb.
      lra.
Qed.

(* The square-piece window stays above the shifted telescoping window. *)
Lemma tlS_s_lam2_win_lo : forall m N : nat, (1 <= m)%nat -> (m <= N)%nat ->
  QleT' ((1 # 12) * (1 / (inject_Z (Z.of_nat m) + 1)
                     - 1 / (inject_Z (Z.of_nat N) + 2)))
        (tlS_s_lam2 N - tlS_s_lam2 (pred m)).
Proof.
  intros m N Hm HmN.
  assert (Hmp : (0 < inject_Z (Z.of_nat m))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  assert (Hpiece : forall n : nat, (1 <= n)%nat ->
    (1 / (12 * (inject_Z (Z.of_nat n) + 1) * (inject_Z (Z.of_nat n) + 2))
      <= tlS_d_glo n)%Q).
  { intros n Hn.
    assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    assert (Hden : (0 < 12 * (inject_Z (Z.of_nat n) + 1)
                      * (inject_Z (Z.of_nat n) + 2)
                      * (3 * tlS_d_d n * tlS_d_d n))%Q)
      by (repeat apply Qmult_lt_0_compat; try lra; try assumption;
          unfold tlS_d_d; lra).
    apply (tlS_arith.cancel_le
             (1 / (12 * (inject_Z (Z.of_nat n) + 1)
                    * (inject_Z (Z.of_nat n) + 2)))
             (tlS_d_glo n)
             (12 * (inject_Z (Z.of_nat n) + 1)
                * (inject_Z (Z.of_nat n) + 2)
                * (3 * tlS_d_d n * tlS_d_d n)) Hden).
    assert (I1 : (1 / (12 * (inject_Z (Z.of_nat n) + 1)
                        * (inject_Z (Z.of_nat n) + 2))
                   * (12 * (inject_Z (Z.of_nat n) + 1)
                        * (inject_Z (Z.of_nat n) + 2)
                        * (3 * tlS_d_d n * tlS_d_d n))
                  == 3 * tlS_d_d n * tlS_d_d n)%Q).
    { field; repeat split; intro Hbad; rewrite ?Hbad in Hden; rewrite ?Hbad in Hq1; lra. }
    assert (I2 : (tlS_d_glo n
                   * (12 * (inject_Z (Z.of_nat n) + 1)
                        * (inject_Z (Z.of_nat n) + 2)
                        * (3 * tlS_d_d n * tlS_d_d n))
                  == 12 * (inject_Z (Z.of_nat n) + 1)
                       * (inject_Z (Z.of_nat n) + 2))%Q).
    { unfold tlS_d_glo. field; repeat split; intro Hbad;
        rewrite ?Hbad in Hden; rewrite ?Hbad in Hq1; lra. }
    rewrite I1, I2.
    unfold tlS_d_d. lra. }
  revert HmN.
  induction N as [|N IH].
  - intro HmN. exfalso. lia.
  - intro HmN.
    destruct (Nat.eq_dec m (S N)) as [Heq | Hlt].
    + subst m.
      assert (Hq1 : (1 <= inject_Z (Z.of_nat (S N)))%Q)
        by (apply tlS_e2_inj_le1; lia).
      assert (Hpn : (0 < inject_Z (Z.of_nat (S N)) + 1)%Q) by lra.
      assert (Hpn2 : (0 < inject_Z (Z.of_nat (S N)) + 2)%Q) by lra.
      assert (Hb1 : (1 <= S N)%nat) by lia; assert (Hb := Hpiece (S N) Hb1).
      apply le_imp_qleT.
      cbn [tlS_s_lam2 pred].
      assert (Ew : ((1 # 12) * (1 / (inject_Z (Z.of_nat (S N)) + 1)
                                  - 1 / (inject_Z (Z.of_nat (S N)) + 2))
                    == 1 / (12 * (inject_Z (Z.of_nat (S N)) + 1)
                             * (inject_Z (Z.of_nat (S N)) + 2)))%Q).
      { field; repeat split; intro Hbad; rewrite ?Hbad in Hpn; rewrite ?Hbad in Hpn2; lra. }
      apply (Qle_trans ((1 # 12) * (1 / (inject_Z (Z.of_nat (S N)) + 1)
                                     - 1 / (inject_Z (Z.of_nat (S N)) + 2)))
                       (1 / (12 * (inject_Z (Z.of_nat (S N)) + 1)
                              * (inject_Z (Z.of_nat (S N)) + 2)))
                       (tlS_s_lam2 N + tlS_d_glo (S N) - tlS_s_lam2 N)).
      { apply qeq_imp_le. exact Ew. }
      { lra. }
    + assert (HmN' : (m <= N)%nat) by lia.
      pose proof (IH HmN') as IHw.
      apply qleT_imp_le in IHw.
      assert (Hq1 : (1 <= inject_Z (Z.of_nat (S N)))%Q)
        by (apply tlS_e2_inj_le1; lia).
      assert (Hq0 : (0 <= inject_Z (Z.of_nat N))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      assert (Hpn : (0 < inject_Z (Z.of_nat N) + 2)%Q) by lra.
      assert (Hpn2 : (0 < inject_Z (Z.of_nat N) + 3)%Q) by lra.
      assert (Hd12 : (0 < 12 * (inject_Z (Z.of_nat N) + 2)
                           * (inject_Z (Z.of_nat N) + 3))%Q)
        by (repeat apply Qmult_lt_0_compat; lra).
      assert (Hb1 : (1 <= S N)%nat) by lia; assert (Hb := Hpiece (S N) Hb1).
      rewrite (qeqT_imp_qeq _ _ (tlS_s_inj_succ N)) in Hb.
      assert (Ew : ((1 # 12) * (1 / (inject_Z (Z.of_nat N) + 1 + 1)
                                  - 1 / (inject_Z (Z.of_nat N) + 1 + 2))
                    == 1 / (12 * (inject_Z (Z.of_nat N) + 1 + 1)
                             * (inject_Z (Z.of_nat N) + 1 + 2)))%Q).
      { field; repeat split; intro Hbad;
          rewrite ?Hbad in Hpn; rewrite ?Hbad in Hpn2; rewrite ?Hbad in Hq0; lra. }
      rewrite <- Ew in Hb.
      apply le_imp_qleT.
      cbn [tlS_s_lam2].
      rewrite (qeqT_imp_qeq _ _ (tlS_s_inj_succ N)).
      assert (Esplit : ((1 # 12) * (1 / (inject_Z (Z.of_nat m) + 1)
                                    - 1 / (inject_Z (Z.of_nat N) + 1 + 2))
                        == (1 # 12) * (1 / (inject_Z (Z.of_nat m) + 1)
                                    - 1 / (inject_Z (Z.of_nat N) + 2))
                           + (1 # 12) * (1 / (inject_Z (Z.of_nat N) + 1 + 1)
                                      - 1 / (inject_Z (Z.of_nat N) + 1 + 2)))%Q).
      { field; repeat split; intro Hbad;
          rewrite ?Hbad in Hmp; rewrite ?Hbad in Hq0;
          rewrite ?Hbad in Hpn; rewrite ?Hbad in Hpn2; lra. }
      rewrite Esplit.
      lra.
Qed.

(* The lam window tracks the N-dependent telescoping window. *)
Lemma tlS_s_lam_win_aux : forall m N : nat, (1 <= m)%nat -> (m <= N)%nat ->
  QleT' (tlS_s_lam N - tlS_s_lam (pred m))
        ((3 # 32) * (1 / inject_Z (Z.of_nat m)
                     - 1 / (inject_Z (Z.of_nat N) + 1))).
Proof.
  intros m N Hm HmN.
  assert (Hmp : (0 < inject_Z (Z.of_nat m))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  assert (Hpiece : forall n : nat, (1 <= n)%nat ->
    (tlS_s_lampieces n
      <= (3 # 32) * (1 / (inject_Z (Z.of_nat n)
                       * (inject_Z (Z.of_nat n) + 1))))%Q).
  { intros n Hn.
    assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    assert (Hden : (0 < 12 * inject_Z (Z.of_nat n)
                      * (inject_Z (Z.of_nat n) + 1))%Q)
      by (repeat apply Qmult_lt_0_compat; lra).
    pose proof (tlS_s_lamp_le n Hn) as Hlp.
    apply qleT_imp_le in Hlp.
    assert (Hb := tlS_s_glo_piece n Hn).
    assert (E : (1 / (12 * inject_Z (Z.of_nat n)
                       * (inject_Z (Z.of_nat n) + 1))
                 == (1 # 12) * (1 / (inject_Z (Z.of_nat n)
                                  * (inject_Z (Z.of_nat n) + 1))))%Q).
    { field; repeat split; intro Hbad; rewrite ?Hbad in Hden; rewrite ?Hbad in Hq1; lra. }
    rewrite E in Hb.
    lra. }
  revert HmN.
  induction N as [|N IH].
  - intro HmN. exfalso. lia.
  - intro HmN.
    destruct (Nat.eq_dec m (S N)) as [Heq | Hlt].
    + subst m.
      assert (Hq1 : (1 <= inject_Z (Z.of_nat (S N)))%Q)
        by (apply tlS_e2_inj_le1; lia).
      assert (Hq0 : (0 <= inject_Z (Z.of_nat N))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      assert (Hpn : (0 < inject_Z (Z.of_nat (S N))
                          * (inject_Z (Z.of_nat (S N)) + 1))%Q)
        by (apply Qmult_lt_0_compat; lra).
      assert (Hpa : (0 < inject_Z (Z.of_nat (S N)))%Q) by lra.
      apply le_imp_qleT.
      cbn [tlS_s_lam pred].
      assert (Hb1 : (1 <= S N)%nat) by lia; assert (Hp := Hpiece (S N) Hb1).
      assert (Ew : ((3 # 32) * (1 / inject_Z (Z.of_nat (S N))
                              - 1 / (inject_Z (Z.of_nat (S N)) + 1))
                    == (3 # 32) * (1 / (inject_Z (Z.of_nat (S N))
                                         * (inject_Z (Z.of_nat (S N)) + 1))))%Q).
      { field; repeat split; intro Hbad; rewrite ?Hbad in Hpn; rewrite ?Hbad in Hpa; lra. }
      rewrite Ew. lra.
    + assert (HmN' : (m <= N)%nat) by lia.
      pose proof (IH HmN') as IHw.
      apply qleT_imp_le in IHw.
      assert (Hq0 : (0 <= inject_Z (Z.of_nat N))%Q)
        by (apply tlS_e2_inj_ge0; lia).
      assert (Hb1 : (1 <= S N)%nat) by lia; assert (Hp := Hpiece (S N) Hb1).
      rewrite (qeqT_imp_qeq _ _ (tlS_s_inj_succ N)) in Hp.
      assert (E2p : ((inject_Z (Z.of_nat N) + 1) + 1
                      == inject_Z (Z.of_nat N) + 2)%Q) by lra.
      rewrite E2p in Hp.
      assert (Ew : ((3 # 32) * (1 / ((inject_Z (Z.of_nat N) + 1)
                                      * (inject_Z (Z.of_nat N) + 2)))
                    == (3 # 32) * (1 / (inject_Z (Z.of_nat N) + 1)
                                 - 1 / (inject_Z (Z.of_nat N) + 2)))%Q).
      { assert (Hpn : (0 < (inject_Z (Z.of_nat N) + 1)
                            * (inject_Z (Z.of_nat N) + 2))%Q)
          by (apply Qmult_lt_0_compat; lra).
        field; repeat split; intro Hbad; rewrite ?Hbad in Hpn; lra. }
      rewrite Ew in Hp.
      apply le_imp_qleT.
      cbn [tlS_s_lam].
      rewrite (qeqT_imp_qeq _ _ (tlS_s_inj_succ N)).
      rewrite E2p.
      lra.
Qed.

(* The lam window is bounded by nine eighths of one twelfth of 1/m. *)
Lemma tlS_s_lam_win_ub : forall m N : nat, (1 <= m)%nat -> (m <= N)%nat ->
  QleT' (tlS_s_lam N - tlS_s_lam (pred m))
        ((3 # 32) * (1 / inject_Z (Z.of_nat m))).
Proof.
  intros m N Hm HmN.
  pose proof (tlS_s_lam_win_aux m N Hm HmN) as Haux.
  apply qleT_imp_le in Haux.
  assert (Hrn : (0 <= 1 / (inject_Z (Z.of_nat N) + 1))%Q).
  { assert (Hrn0 : (0 <= rcp N)%Q) by (apply qleT_imp_le, cp89_zero_le_recip1).
    apply (Qle_trans 0 (rcp N) (1 / (inject_Z (Z.of_nat N) + 1)));
      [ exact Hrn0
      | apply qeq_imp_le; exact (qeqT_imp_qeq _ _ (tlS_s_rcp_form N)) ]. }
  apply le_imp_qleT. lra.
Qed.

(* ==================== 6. the geometric ladder ==================== *)

(* Every power of one minus a rational increment in [0,1] stays below
   one over one plus the matched increment. *)
Lemma tlS_s_pow_ladder : forall (x : Q) (N : nat),
  QleT' 0 x -> QltT x 1 ->
  QleT' (qpow_nat (1 - x) N) (1 / (1 + inject_Z (Z.of_nat N) * x)).
Proof.
  intros x N H0 H1.
  assert (H0p : (0 <= x)%Q) by (apply qleT_imp_le; exact H0).
  assert (H1p : (x < 1)%Q) by (apply qltT_imp_lt; exact H1).
  assert (H01 : (1 - x <= 1)%Q) by lra.
  assert (Hx2 : (0 <= x * x)%Q)
    by (apply Qmult_le_0_compat; lra).
  assert (Hsn : forall n : nat,
    (inject_Z (Z.of_nat (S n)) == inject_Z (Z.of_nat n) + 1)%Q).
  { intro n. exact (qeqT_imp_qeq _ _ (tlS_s_inj_succ n)). }
  induction N as [|N IH].
  - apply le_imp_qleT.
    assert (E0 : (inject_Z (Z.of_nat 0) == 0)%Q) by reflexivity.
    rewrite E0. rewrite Qmult_0_l.
    replace (1 + 0)%Q with 1%Q by reflexivity.
    replace (1 / 1)%Q with 1%Q by reflexivity.
    change (qpow_nat (1 - x) 0) with 1%Q. apply Qle_refl.
  - apply le_imp_qleT.
    rewrite (Hsn N).
    change (qpow_nat (1 - x) (S N)) with ((1 - x) * qpow_nat (1 - x) N)%Q.
    assert (Hna : (0 <= inject_Z (Z.of_nat N))%Q)
      by (apply tlS_e2_inj_ge0; lia).
    assert (Hstep : ((1 - x) * (1 + (inject_Z (Z.of_nat N) + 1) * x)
                      <= 1 + inject_Z (Z.of_nat N) * x)%Q).
    { assert (E : ((1 - x) * (1 + (inject_Z (Z.of_nat N) + 1) * x)
                    == 1 + inject_Z (Z.of_nat N) * x
                       - (inject_Z (Z.of_nat N) + 1) * x * x)%Q)
        by (field; repeat split; intro Hbad; rewrite ?Hbad in Hna; lra).
      rewrite E.
      assert (Hprod : (0 <= (inject_Z (Z.of_nat N) + 1) * x * x)%Q).
      { assert (Hpx : (0 <= (inject_Z (Z.of_nat N) + 1) * x)%Q)
          by (apply (Qmult_le_0_compat (inject_Z (Z.of_nat N) + 1) x); lra).
        apply (Qmult_le_0_compat ((inject_Z (Z.of_nat N) + 1) * x) x);
        try lra; try assumption. }
      lra. }
    assert (Hpos1 : (0 < 1 + inject_Z (Z.of_nat N) * x)%Q).
    { assert (Hzx : (0 <= inject_Z (Z.of_nat N) * x)%Q)
        by (apply (Qmult_le_0_compat (inject_Z (Z.of_nat N)) x); lra).
      lra. }
    assert (Hpos2 : (0 < 1 + (inject_Z (Z.of_nat N) + 1) * x)%Q).
    { assert (Hqx : (0 <= (inject_Z (Z.of_nat N) + 1) * x)%Q)
        by (apply (Qmult_le_0_compat (inject_Z (Z.of_nat N) + 1) x); lra).
      lra. }
    assert (Hcross : ((1 - x) / (1 + inject_Z (Z.of_nat N) * x)
                       <= 1 / (1 + (inject_Z (Z.of_nat N) + 1) * x))%Q).
    { assert (Hden : (0 < (1 + inject_Z (Z.of_nat N) * x)
                           * (1 + (inject_Z (Z.of_nat N) + 1) * x))%Q)
        by (repeat apply Qmult_lt_0_compat; try lra; try assumption).
      apply (tlS_arith.cancel_le
               ((1 - x) / (1 + inject_Z (Z.of_nat N) * x))
               (1 / (1 + (inject_Z (Z.of_nat N) + 1) * x))
               ((1 + inject_Z (Z.of_nat N) * x)
                  * (1 + (inject_Z (Z.of_nat N) + 1) * x)) Hden).
      assert (E1 : ((1 - x) / (1 + inject_Z (Z.of_nat N) * x)
                     * ((1 + inject_Z (Z.of_nat N) * x)
                         * (1 + (inject_Z (Z.of_nat N) + 1) * x))
                    == (1 - x) * (1 + (inject_Z (Z.of_nat N) + 1) * x))%Q).
      { field; repeat split; intro Hc; rewrite ?Hc in Hpos1, Hden; lra. }
      assert (E2 : (1 / (1 + (inject_Z (Z.of_nat N) + 1) * x)
                     * ((1 + inject_Z (Z.of_nat N) * x)
                         * (1 + (inject_Z (Z.of_nat N) + 1) * x))
                    == 1 + inject_Z (Z.of_nat N) * x)%Q).
      { field; repeat split; intro Hc; rewrite ?Hc in Hpos2, Hden; lra. }
      rewrite E1, E2. exact Hstep. }
    apply Qle_trans with ((1 - x) / (1 + inject_Z (Z.of_nat N) * x))%Q.
    + rewrite (Qmult_comm (1 - x) (qpow_nat (1 - x) N)).
      assert (Ediv : ((1 - x) / (1 + inject_Z (Z.of_nat N) * x)
                      == (1 / (1 + inject_Z (Z.of_nat N) * x)) * (1 - x))%Q).
      { field; repeat split; intro Hbad; rewrite ?Hbad in Hpos1; lra. }
      rewrite Ediv.
      apply (Qmult_le_compat_r (qpow_nat (1 - x) N)
               (1 / (1 + inject_Z (Z.of_nat N) * x)) (1 - x)).
      * apply qleT_imp_le. exact IH.
      * lra.
    + exact Hcross.
Qed.


(* ==================== 8. the certified width faces ==================== *)

(* Every power of a rational in [0,1] stays below one. *)
Lemma tlS_s_width_pow1 : forall (q : Q) (k : nat),
  (0 <= q)%Q -> (q <= 1)%Q -> (qpow_nat q k <= 1)%Q.
Proof.
  intros q k H0 H1. induction k as [|k IHk].
  - cbn [qpow_nat]. apply Qle_refl.
  - change (qpow_nat q (S k)) with (q * qpow_nat q k)%Q.
    apply (Qle_trans (q * qpow_nat q k) (1 * qpow_nat q k) 1).
    + apply Qmult_le_compat_r; [ exact H1 | ].
      apply cp89_qpow_nat_pos. exact H0.
    + rewrite Qmult_1_l. exact IHk.
Qed.

(* The block ladder: every block power of the bracket point reciprocal
   stays below the matching power of one fifth. *)
Lemma tlS_s_width_block : forall (m k : nat), (2 <= m)%nat ->
  (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) ((2 * m + 2) * k)
     <= qpow_nat (1 # 5) k)%Q.
Proof.
  intros m k Hm2.
  assert (Hz2 : (2 <= inject_Z (Z.of_nat m))%Q).
  { replace 2%Q with (inject_Z (Z.of_nat 2))%Q by reflexivity.
    apply tlS_e2_inj_le. exact Hm2. }
  assert (Hden : (0 < inject_Z (Z.of_nat m) + 1)%Q) by lra.
  assert (Exw : (2 / (inject_Z (Z.of_nat m) + 1)
                  * (inject_Z (Z.of_nat m) + 1) == 2)%Q).
  { field; repeat split; intro Hbad; rewrite ?Hbad in Hden; lra. }
  assert (Hx0 : (0 <= 2 / (inject_Z (Z.of_nat m) + 1))%Q).
  { apply (tlS_arith.cancel_le 0 (2 / (inject_Z (Z.of_nat m) + 1))
             (inject_Z (Z.of_nat m) + 1) Hden).
    rewrite Qmult_0_l, Exw. lra. }
  assert (Hx1 : (2 / (inject_Z (Z.of_nat m) + 1) < 1)%Q).
  { apply (tlS_arith.cancel_lt (2 / (inject_Z (Z.of_nat m) + 1)) 1
             (inject_Z (Z.of_nat m) + 1) Hden).
    rewrite Exw, Qmult_1_l. lra. }
  assert (Hpl := tlS_s_pow_ladder (2 / (inject_Z (Z.of_nat m) + 1))
              (2 * m + 2)
              (le_imp_qleT 0 (2 / (inject_Z (Z.of_nat m) + 1)) Hx0)
              (qlt_imp_qltT (2 / (inject_Z (Z.of_nat m) + 1)) 1 Hx1)).
  apply qleT_imp_le in Hpl.
  assert (Ez2m : (inject_Z (Z.of_nat (2 * m + 2))
                   == (inject_Z (Z.of_nat m) + 1) * 2)%Q).
  { replace (Z.of_nat (2 * m + 2)) with (Z.of_nat (m + 1) * 2)%Z by lia.
    rewrite inject_Z_mult.
    replace (Z.of_nat (m + 1)) with (Z.of_nat m + 1)%Z by lia.
    rewrite inject_Z_plus. cbn [inject_Z]. reflexivity. }
  assert (Ew5 : (1 + inject_Z (Z.of_nat (2 * m + 2))
                  * (2 / (inject_Z (Z.of_nat m) + 1)) == 5)%Q).
  { rewrite Ez2m. field; repeat split; intro Hbad; rewrite ?Hbad in Hden; lra. }
  assert (Hp5 : (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) (2 * m + 2)
                  <= (1 # 5))%Q).
  { apply (tlS_arith.cancel_le
             (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) (2 * m + 2))
             (1 # 5)
             (1 + inject_Z (Z.of_nat (2 * m + 2))
                * (2 / (inject_Z (Z.of_nat m) + 1)))).
    - rewrite Ew5. lra.
    - apply (Qle_trans
               (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) (2 * m + 2)
                  * (1 + inject_Z (Z.of_nat (2 * m + 2))
                       * (2 / (inject_Z (Z.of_nat m) + 1))))
               (1 / (1 + inject_Z (Z.of_nat (2 * m + 2))
                      * (2 / (inject_Z (Z.of_nat m) + 1)))
                  * (1 + inject_Z (Z.of_nat (2 * m + 2))
                       * (2 / (inject_Z (Z.of_nat m) + 1))))
               ((1 # 5) * (1 + inject_Z (Z.of_nat (2 * m + 2))
                            * (2 / (inject_Z (Z.of_nat m) + 1))))).
      + apply Qmult_le_compat_r; [ exact Hpl | rewrite Ew5; lra ].
      + rewrite Ew5. apply Qle_refl. }
  induction k as [|k IHk].
  - replace ((2 * m + 2) * 0)%nat with 0%nat by lia.
    cbn [qpow_nat]. apply Qle_refl.
  - replace ((2 * m + 2) * S k)%nat with ((2 * m + 2) * k + (2 * m + 2))%nat by lia.
    rewrite (qeqT_imp_qeq _ _
      (tlS_e2_qpow_add (1 - 2 / (inject_Z (Z.of_nat m) + 1))
         ((2 * m + 2) * k) (2 * m + 2))).
    apply (Qle_trans
             (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) ((2 * m + 2) * k)
                * qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) (2 * m + 2))
             (qpow_nat (1 # 5) k
                * qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) (2 * m + 2))
             (qpow_nat (1 # 5) (S k))).
    + apply Qmult_le_compat_r; [ exact IHk | ].
      apply cp89_qpow_nat_pos.
      assert (Hx0b : (0 <= 1 - 2 / (inject_Z (Z.of_nat m) + 1))%Q) by lra.
      exact Hx0b.
    + rewrite (Qmult_comm (qpow_nat (1 # 5) k)
                (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1)) (2 * m + 2))).
      apply Qmult_le_compat_r; [ exact Hp5 | ].
      apply cp89_qpow_nat_pos. change (0 <= 1 # 5)%Q. lra.
Qed.

(* One fifth powers are below one third powers. *)
Lemma tlS_s_width_mono3 : forall k : nat,
  (qpow_nat (1 # 5) k <= qpow_nat (1 # 3) k)%Q.
Proof.
  intro k. induction k as [|k IHk].
  - cbn [qpow_nat]. apply Qle_refl.
  - change (qpow_nat (1 # 5) (S k)) with ((1 # 5) * qpow_nat (1 # 5) k)%Q.
    change (qpow_nat (1 # 3) (S k)) with ((1 # 3) * qpow_nat (1 # 3) k)%Q.
    apply (Qle_trans ((1 # 5) * qpow_nat (1 # 5) k)
                     ((1 # 3) * qpow_nat (1 # 5) k)
                     ((1 # 3) * qpow_nat (1 # 3) k)).
    + apply Qmult_le_compat_r; [ change ((1 # 5) <= (1 # 3))%Q; lra | ].
      apply cp89_qpow_nat_pos. change (0 <= 1 # 5)%Q. lra.
    + rewrite (Qmult_comm (1 # 3) (qpow_nat (1 # 5) k)).
      rewrite (Qmult_comm (1 # 3) (qpow_nat (1 # 3) k)).
      apply Qmult_le_compat_r; [ exact IHk | lra ].
Qed.

(* The window key: three times the point polynomial is swallowed by the
   eighth power of three at every certified depth. *)
Lemma tlS_s_width_powwin : forall m : nat, (1 <= m)%nat ->
  (3 * qpow_nat (1 # 3) (8 * m) * (inject_Z (Z.of_nat m) + 1)
      * (inject_Z (Z.of_nat m) + 2) <= 1)%Q.
Proof.
  intros m Hm. induction m as [|m IHm].
  - exfalso. lia.
  - destruct (Nat.eq_dec (S m) 1) as [Heq1 | Hm2].
    + assert (Hm0 : (m = 0)%nat) by lia. rewrite Hm0. clear Hm0 Heq1.
      assert (Ecl : (3 * qpow_nat (1 # 3) (8 * 1)
                      * (inject_Z (Z.of_nat 1) + 1)
                      * (inject_Z (Z.of_nat 1) + 2) == (18 # 6561))%Q)
        by (vm_compute; reflexivity).
      rewrite Ecl.
      lra.
    + assert (Hzs : (inject_Z (Z.of_nat (S m))
                      == inject_Z (Z.of_nat m) + 1)%Q)
        by (exact (qeqT_imp_qeq _ _ (tlS_s_inj_succ m))).
      rewrite Hzs.
      assert (Eq8 : (8 * S m = 8 * m + 8)%nat) by lia.
      rewrite Eq8.
      rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add (1 # 3) (8 * m) 8)).
      assert (Ep8 : (qpow_nat (1 # 3) 8 == (1 # 6561))%Q)
        by (vm_compute; reflexivity).
      rewrite Ep8.
      assert (Hmn : (1 <= m)%nat) by lia.
      assert (Hz1p : (1 <= inject_Z (Z.of_nat m))%Q).
      { replace 1%Q with (inject_Z (Z.of_nat 1))%Q by reflexivity.
        apply tlS_e2_inj_le. exact Hmn. }
      assert (Eha : ((1 # 6561) * (inject_Z (Z.of_nat m) + 1 + 2)
                      <= (inject_Z (Z.of_nat m) + 1))%Q).
      { assert (Huz : (1 * inject_Z (Z.of_nat m)
                        <= 6561 * inject_Z (Z.of_nat m))%Q).
        { apply Qmult_le_compat_r.
          - change (1 <= 6561)%Q. lra.
          - lra. }
        rewrite Qmult_1_l in Huz.
        assert (Eexp : (6561 * (inject_Z (Z.of_nat m) + 1)
                         == 6561 * inject_Z (Z.of_nat m) + 6561)%Q)
          by (field; repeat split; intro Hbad; lra).
        rewrite (Qmult_comm (1 # 6561) (inject_Z (Z.of_nat m) + 1 + 2)).
        apply (Qle_trans ((inject_Z (Z.of_nat m) + 1 + 2) * (1 # 6561))
                         ((6561 * (inject_Z (Z.of_nat m) + 1)) * (1 # 6561))
                         (inject_Z (Z.of_nat m) + 1)).
        - apply (Qmult_le_compat_r (inject_Z (Z.of_nat m) + 1 + 2)
                   (6561 * (inject_Z (Z.of_nat m) + 1)) (1 # 6561)).
          + rewrite Eexp. lra.
          + change (0 <= 1 # 6561)%Q. lra.
        - assert (Eeq : ((6561 * (inject_Z (Z.of_nat m) + 1)) * (1 # 6561)
                          == inject_Z (Z.of_nat m) + 1)%Q)
            by (field; repeat split; intro Hbad; lra).
          apply qeq_imp_le. exact Eeq. }
      assert (Hq3c : (0 <= 1 # 3)%Q) by lra.
      assert (Hq0 := cp89_qpow_nat_pos (1 # 3) (8 * m) Hq3c).
      apply (Qle_trans
               (3 * (qpow_nat (1 # 3) (8 * m) * (1 # 6561))
                  * (inject_Z (Z.of_nat m) + 1 + 1)
                  * (inject_Z (Z.of_nat m) + 1 + 2))
               (qpow_nat (1 # 3) (8 * m)
                  * ((1 # 6561) * (inject_Z (Z.of_nat m) + 1 + 2)
                      * (3 * (inject_Z (Z.of_nat m) + 1 + 1))))
                1).
      * assert (Ebr : (3 * (qpow_nat (1 # 3) (8 * m) * (1 # 6561))
                         * (inject_Z (Z.of_nat m) + 1 + 1)
                         * (inject_Z (Z.of_nat m) + 1 + 2)
                         == qpow_nat (1 # 3) (8 * m)
                             * ((1 # 6561) * (inject_Z (Z.of_nat m) + 1 + 2)
                                 * (3 * (inject_Z (Z.of_nat m) + 1 + 1))))%Q)
          by (field; repeat split; intro Hbad; lra).
        apply qeq_imp_le. exact Ebr.
      * apply (Qle_trans
                 (qpow_nat (1 # 3) (8 * m)
                    * ((1 # 6561) * (inject_Z (Z.of_nat m) + 1 + 2)
                        * (3 * (inject_Z (Z.of_nat m) + 1 + 1))))
                 (qpow_nat (1 # 3) (8 * m)
                    * ((inject_Z (Z.of_nat m) + 1)
                         * (3 * (inject_Z (Z.of_nat m) + 1 + 1))))
                 1).
         -- rewrite (Qmult_comm (qpow_nat (1 # 3) (8 * m))
                       ((1 # 6561) * (inject_Z (Z.of_nat m) + 1 + 2)
                          * (3 * (inject_Z (Z.of_nat m) + 1 + 1)))).
          rewrite (Qmult_comm (qpow_nat (1 # 3) (8 * m))
                     ((inject_Z (Z.of_nat m) + 1)
                        * (3 * (inject_Z (Z.of_nat m) + 1 + 1)))).
          apply Qmult_le_compat_r.
          ++ apply Qmult_le_compat_r; [ exact Eha | ].
             apply Qmult_le_0_compat.
             ** change (0 <= 3)%Q. lra.
             ** change (0 <= inject_Z (Z.of_nat m) + 1 + 1)%Q. lra.
          ++ exact Hq0.
         -- assert (ERw : (qpow_nat (1 # 3) (8 * m)
                            * ((inject_Z (Z.of_nat m) + 1)
                                 * (3 * (inject_Z (Z.of_nat m) + 1 + 1)))
                            == 3 * qpow_nat (1 # 3) (8 * m)
                                 * (inject_Z (Z.of_nat m) + 1)
                                 * (inject_Z (Z.of_nat m) + 2))%Q)
            by (field; repeat split; intro Hbad; lra).
          rewrite ERw. exact (IHm Hmn).
Qed.

(* The bracket width face: the total width of the log bracket of the
   integer point m at the certified depth stays under one quarter of
   the eighth power of one third. *)
Lemma tlS_s_width_ub : forall m : nat, (1 <= m)%nat ->
  QleT' (tlS_ub (tlS_s_depth m) (inject_Z (Z.of_nat m)) - tlS_lb (tlS_s_depth m) (inject_Z (Z.of_nat m)))
        ((1 # 4) * qpow_nat (1 # 3) (8 * m)).
Proof.
  intros m Hm.
  destruct (Nat.eq_dec m 1) as [Heq1 | Hm2].
  - subst m. apply le_imp_qleT.
    assert (Ez : (tlS_ub (tlS_s_depth 1) (inject_Z (Z.of_nat 1))
                    - tlS_lb (tlS_s_depth 1) (inject_Z (Z.of_nat 1))
                    == 0)%Q)
      by (unfold tlS_ub, tlS_lb, tlS_at, tlS_s_depth;
          vm_compute; reflexivity).
    rewrite Ez. change (0 <= 1 # 26244)%Q. lra.
  - assert (Hz1 : (1 <= inject_Z (Z.of_nat m))%Q)
      by (apply tlS_e2_inj_le1; exact Hm).
    assert (Hz0 : (0 <= inject_Z (Z.of_nat m))%Q) by lra.
    assert (Hz0l : (0 < inject_Z (Z.of_nat m))%Q)
      by (apply tlS_e2_inj_lt0; lia).
    assert (Hz2 : (2 <= inject_Z (Z.of_nat m))%Q)
      by (replace 2%Q with (inject_Z (Z.of_nat 2))%Q by reflexivity;
          apply tlS_e2_inj_le; lia).
    assert (Hden : (0 < inject_Z (Z.of_nat m) + 1)%Q) by lra.
    assert (Hdenz : (0 < 4 * inject_Z (Z.of_nat m))%Q)
      by (apply Qmult_lt_0_compat; [ change (0 < 4)%Q; lra | exact Hz0l ]).
    assert (Hzz0 : (0 <= inject_Z (Z.of_nat m)
                     * inject_Z (Z.of_nat m))%Q)
      by (apply Qmult_le_0_compat; [ exact Hz0 | exact Hz0 ]).
    assert (Etp : (tlS_at (inject_Z (Z.of_nat m)) == (inject_Z (Z.of_nat m) - 1)
                             / (inject_Z (Z.of_nat m) + 1))%Q).
    { unfold tlS_at. reflexivity. }
    assert (Etw : (tlS_at (inject_Z (Z.of_nat m)) * (inject_Z (Z.of_nat m) + 1)
                    == inject_Z (Z.of_nat m) - 1)%Q).
    { rewrite Etp. field; repeat split; intro Hbad; lra. }
    assert (Ht0 : (0 <= tlS_at (inject_Z (Z.of_nat m)))%Q).
    { apply (tlS_arith.cancel_le 0 (tlS_at (inject_Z (Z.of_nat m)))
               (inject_Z (Z.of_nat m) + 1) Hden).
      rewrite Qmult_0_l, Etw. lra. }
    assert (Ht1 : (tlS_at (inject_Z (Z.of_nat m)) < 1)%Q).
    { apply (tlS_arith.cancel_lt (tlS_at (inject_Z (Z.of_nat m))) 1
               (inject_Z (Z.of_nat m) + 1) Hden).
      rewrite Etw, Qmult_1_l. lra. }
    assert (Ht2lt : (0 < 1 - qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 2)%Q).
    { change (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 2) with (tlS_at (inject_Z (Z.of_nat m)) * (tlS_at (inject_Z (Z.of_nat m)) * 1))%Q.
      rewrite Qmult_1_r.
      assert (Efact : (1 - tlS_at (inject_Z (Z.of_nat m)) * tlS_at (inject_Z (Z.of_nat m))
                        == (1 - tlS_at (inject_Z (Z.of_nat m))) * (1 + tlS_at (inject_Z (Z.of_nat m))))%Q)
        by (field; repeat split; intro Hbad; lra).
      rewrite Efact.
      apply Qmult_lt_0_compat; lra. }
    assert (Hz16 : (0 < 16 * inject_Z (Z.of_nat m))%Q)
      by (apply Qmult_lt_0_compat; [ change (0 < 16)%Q; lra | exact Hz0l ]).
    assert (Hm1 : (0 < 16 * inject_Z (Z.of_nat m)
                     * (inject_Z (Z.of_nat m) + 1))%Q)
      by (apply Qmult_lt_0_compat;
          [ exact Hz16
          | change (0 < inject_Z (Z.of_nat m) + 1)%Q; lra ]).
    assert (Hdhead : (0 < (16 * inject_Z (Z.of_nat m)
                             * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                            * (4 * inject_Z (Z.of_nat m)))%Q)
      by (apply Qmult_lt_0_compat; [ lra | exact Hdenz ]).
    assert (Epos : (0 < 4 * inject_Z (Z.of_nat m)
                     / ((inject_Z (Z.of_nat m) + 1)
                          * (inject_Z (Z.of_nat m) + 1)))%Q).
    { apply (tlS_arith.cancel_lt 0 (4 * inject_Z (Z.of_nat m)
                 / ((inject_Z (Z.of_nat m) + 1)
                      * (inject_Z (Z.of_nat m) + 1)))
               ((inject_Z (Z.of_nat m) + 1)
                  * (inject_Z (Z.of_nat m) + 1))).
      - apply Qmult_lt_0_compat; lra.
      - rewrite Qmult_0_l.
        assert (Erpos : (4 * inject_Z (Z.of_nat m)
                          / ((inject_Z (Z.of_nat m) + 1)
                               * (inject_Z (Z.of_nat m) + 1))
                          * ((inject_Z (Z.of_nat m) + 1)
                               * (inject_Z (Z.of_nat m) + 1))
                         == 4 * inject_Z (Z.of_nat m))%Q)
          by (field; repeat split; intro Hbad;
              rewrite ?Hbad in Hden, Hdenz; lra).
        rewrite Erpos. exact Hdenz. }
    assert (Ehead : (2 * (1 / (16 * inject_Z (Z.of_nat m)
                                 * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                      / (4 * inject_Z (Z.of_nat m)
                           / ((inject_Z (Z.of_nat m) + 1)
                                * (inject_Z (Z.of_nat m) + 1)))
                      <= (1 # 4))%Q).
    { apply (tlS_arith.cancel_le
               (2 * (1 / (16 * inject_Z (Z.of_nat m)
                        * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                  / (4 * inject_Z (Z.of_nat m)
                       / ((inject_Z (Z.of_nat m) + 1)
                            * (inject_Z (Z.of_nat m) + 1))))
               (1 # 4)
               ((16 * inject_Z (Z.of_nat m)
                   * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                  * (4 * inject_Z (Z.of_nat m))) Hdhead).
      assert (Ecl1 : (2 * (1 / (16 * inject_Z (Z.of_nat m)
                                 * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                       / (4 * inject_Z (Z.of_nat m)
                            / ((inject_Z (Z.of_nat m) + 1)
                                 * (inject_Z (Z.of_nat m) + 1)))
                       * ((16 * inject_Z (Z.of_nat m)
                             * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                            * (4 * inject_Z (Z.of_nat m)))
                      == 2 * (inject_Z (Z.of_nat m) + 1)
                           * (inject_Z (Z.of_nat m) + 1))%Q).
      { field; repeat split; intro Hbad;
          rewrite ?Hbad in Epos, Hdhead, Hdenz, Hm1, Hden; lra. }
      assert (Ecl2 : ((1 # 4)
                       * ((16 * inject_Z (Z.of_nat m)
                             * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                            * (4 * inject_Z (Z.of_nat m)))
                      == (16 * inject_Z (Z.of_nat m)
                            * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                         * inject_Z (Z.of_nat m))%Q).
      { field; repeat split; intro Hbad;
          rewrite ?Hbad in Epos, Hdhead, Hdenz, Hm1, Hden; lra. }
      rewrite Ecl1, Ecl2.
      assert (Hzz : (inject_Z (Z.of_nat m)
                      <= inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))%Q).
      { assert (Hzz1 : (1 * inject_Z (Z.of_nat m)
                         <= inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))%Q).
        { apply Qmult_le_compat_r; [ exact Hz1 | exact Hz0 ]. }
        rewrite Qmult_1_l in Hzz1. exact Hzz1. }
      assert (Hc2 : (inject_Z (Z.of_nat m) + 1
                      <= 2 * (inject_Z (Z.of_nat m)
                              * inject_Z (Z.of_nat m)))%Q).
      { assert (H1 : (inject_Z (Z.of_nat m) + 1
                       <= inject_Z (Z.of_nat m) + inject_Z (Z.of_nat m))%Q)
          by lra.
        assert (Ezz2 : (inject_Z (Z.of_nat m) + inject_Z (Z.of_nat m)
                         == 2 * inject_Z (Z.of_nat m))%Q)
          by (field; repeat split; intro Hbad; lra).
        rewrite Ezz2 in H1.
        assert (H2z0 : (inject_Z (Z.of_nat m) * 2
                         <= (inject_Z (Z.of_nat m)
                              * inject_Z (Z.of_nat m)) * 2)%Q).
        { apply Qmult_le_compat_r; [ exact Hzz | change (0 <= 2)%Q; lra ]. }
        assert (E2z : (inject_Z (Z.of_nat m) * 2
                        == 2 * inject_Z (Z.of_nat m))%Q)
          by (field; repeat split; intro Hbad; lra).
        assert (E2zz : ((inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m)) * 2
                         == 2 * (inject_Z (Z.of_nat m)
                                  * inject_Z (Z.of_nat m)))%Q)
          by (field; repeat split; intro Hbad; lra).
        rewrite E2z, E2zz in H2z0.
        apply (Qle_trans (inject_Z (Z.of_nat m) + 1)
                   (2 * inject_Z (Z.of_nat m))
                   (2 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m)))).
        - exact H1.
        - exact H2z0. }
      assert (H2 : (2 * (inject_Z (Z.of_nat m) + 1)
                     <= 16 * (inject_Z (Z.of_nat m)
                              * inject_Z (Z.of_nat m)))%Q).
      { assert (H2a : ((inject_Z (Z.of_nat m) + 1) * 2
                        <= (2 * (inject_Z (Z.of_nat m)
                                 * inject_Z (Z.of_nat m))) * 2)%Q).
        { apply Qmult_le_compat_r; [ exact Hc2 | change (0 <= 2)%Q; lra ]. }
        assert (E2a : ((inject_Z (Z.of_nat m) + 1) * 2
                        == 2 * (inject_Z (Z.of_nat m) + 1))%Q)
          by (field; repeat split; intro Hbad; lra).
        assert (E2b : ((2 * (inject_Z (Z.of_nat m)
                              * inject_Z (Z.of_nat m))) * 2
                        == 4 * (inject_Z (Z.of_nat m)
                                 * inject_Z (Z.of_nat m)))%Q)
          by (field; repeat split; intro Hbad; lra).
        rewrite E2a, E2b in H2a.
        assert (H2c : (4 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                        <= 16 * (inject_Z (Z.of_nat m)
                                 * inject_Z (Z.of_nat m)))%Q).
        { apply Qmult_le_compat_r; [ change (4 <= 16)%Q; lra | exact Hzz0 ]. }
        apply (Qle_trans (2 * (inject_Z (Z.of_nat m) + 1))
                   (4 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m)))
                   (16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m)))).
        - exact H2a.
        - exact H2c. }
      apply (Qle_trans (2 * (inject_Z (Z.of_nat m) + 1)
                          * (inject_Z (Z.of_nat m) + 1))
                   (16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                      * (inject_Z (Z.of_nat m) + 1))
                   ((16 * inject_Z (Z.of_nat m)
                       * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                      * inject_Z (Z.of_nat m))).
      + apply Qmult_le_compat_r; [ exact H2 | ].
        change (0 <= inject_Z (Z.of_nat m) + 1)%Q. lra.
      + assert (Ers : ((16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m)))
                         * (inject_Z (Z.of_nat m) + 1)
                         + 49 * inject_Z (Z.of_nat m)
                         == (16 * inject_Z (Z.of_nat m)
                               * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                            * inject_Z (Z.of_nat m))%Q)
          by field.
        rewrite <- Ers.
        assert (E0a : (16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                         * (inject_Z (Z.of_nat m) + 1)
                         + 0
                         == 16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                            * (inject_Z (Z.of_nat m) + 1))%Q)
          by field.
        apply (Qle_trans
                 (16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                    * (inject_Z (Z.of_nat m) + 1))
                 (16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                    * (inject_Z (Z.of_nat m) + 1) + 0)
                 (16 * (inject_Z (Z.of_nat m) * inject_Z (Z.of_nat m))
                    * (inject_Z (Z.of_nat m) + 1)
                    + 49 * inject_Z (Z.of_nat m))).
        * rewrite Qplus_0_r. apply Qle_refl.
        * apply Qplus_le_compat.
          -- apply Qle_refl.
          -- apply Qmult_le_0_compat;
               [ change (0 <= 49)%Q; lra | exact Hz0 ]. }
    apply le_imp_qleT.
    assert (Ewf : (tlS_ub (tlS_s_depth m) (inject_Z (Z.of_nat m)) - tlS_lb (tlS_s_depth m) (inject_Z (Z.of_nat m))
                    == 2 * atanhQ_tail (tlS_s_depth m) (tlS_at (inject_Z (Z.of_nat m))))%Q).
    { unfold tlS_ub, tlS_lb. field. }
    rewrite Ewf.
    unfold atanhQ_tail.
    assert (Ercp : (rcp (2 * tlS_s_depth m)
                     == 1 / (inject_Z (Z.of_nat (2 * tlS_s_depth m)) + 1))%Q)
      by (exact (qeqT_imp_qeq _ _ (tlS_s_rcp_form (2 * tlS_s_depth m)))).
    rewrite Ercp.
    assert (Ez2K : (inject_Z (Z.of_nat (2 * tlS_s_depth m))
                     == 16 * inject_Z (Z.of_nat m) * (inject_Z (Z.of_nat m) + 1)
                        + 48)%Q).
    { assert (EzD : (2 * tlS_s_depth m = 16 * m * (m + 1) + 48)%nat)
        by (unfold tlS_s_depth;
            rewrite Nat.mul_add_distr_l, Nat.mul_assoc,
                    (Nat.mul_assoc 2 8 m), (Nat.mul_comm 2 8);
            reflexivity).
      rewrite EzD.
      rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Nat2Z.inj_mul.
      replace (Z.of_nat (m + 1)) with (Z.of_nat m + 1)%Z by lia.
      rewrite inject_Z_plus.
      rewrite !inject_Z_mult.
      rewrite inject_Z_plus.
      replace (inject_Z 16) with 16%Q by reflexivity.
      replace (inject_Z 48) with 48%Q by reflexivity.
      replace (inject_Z 1) with 1%Q by reflexivity.
      ring. }
    rewrite Ez2K.
    assert (Et2 : (1 - qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 2
                    == 4 * inject_Z (Z.of_nat m)
                       / ((inject_Z (Z.of_nat m) + 1)
                            * (inject_Z (Z.of_nat m) + 1)))%Q).
    { change (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 2) with (tlS_at (inject_Z (Z.of_nat m)) * (tlS_at (inject_Z (Z.of_nat m)) * 1))%Q.
      rewrite Qmult_1_r, Etp.
      field; repeat split; intro Hbad; rewrite ?Hbad in Hdenz; lra. }
    rewrite Et2.
    assert (Esplit : (2 * tlS_s_depth m + 1
                       = (2 * m + 2) * (8 * m) + 49)%nat)
      by (unfold tlS_s_depth; lia).
    rewrite Esplit.
    rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add (tlS_at (inject_Z (Z.of_nat m)))
               ((2 * m + 2) * (8 * m)) 49)).
    assert (Hm2b : (2 <= m)%nat) by lia.
    assert (Hb8 := tlS_s_width_block m (8 * m) Hm2b).
    assert (Hm3 := tlS_s_width_mono3 (8 * m)).
    assert (Hp49 : (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49 <= 1)%Q)
      by (apply tlS_s_width_pow1;
          [ exact Ht0 | apply Qlt_le_weak; exact Ht1 ]).
    assert (Etb : (tlS_at (inject_Z (Z.of_nat m))
                    == 1 - 2 / (inject_Z (Z.of_nat m) + 1))%Q).
    { rewrite Etp. field; repeat split; intro Hbad; lra. }
    assert (Hb8t : (qpow_nat (tlS_at (inject_Z (Z.of_nat m)))
                     ((2 * m + 2) * (8 * m))
                     <= qpow_nat (1 # 3) (8 * m))%Q).
    { apply (Qle_trans (qpow_nat (tlS_at (inject_Z (Z.of_nat m)))
                          ((2 * m + 2) * (8 * m)))
                  (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1))
                     ((2 * m + 2) * (8 * m)))
                  (qpow_nat (1 # 3) (8 * m))).
      - apply qeq_imp_le.
        apply (tlS_d_qpow_congr ((2 * m + 2) * (8 * m))). exact Etb.
      - apply (Qle_trans (qpow_nat (1 - 2 / (inject_Z (Z.of_nat m) + 1))
                            ((2 * m + 2) * (8 * m)))
                   (qpow_nat (1 # 5) (8 * m))
                   (qpow_nat (1 # 3) (8 * m))).
        + exact Hb8.
        + exact Hm3. }
    assert (HT : (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m) + 49)
                   <= qpow_nat (1 # 3) (8 * m))%Q).
    { rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add (tlS_at (inject_Z (Z.of_nat m)))
                 ((2 * m + 2) * (8 * m)) 49)).
      apply (Qle_trans
               (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                  * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49)
               (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m)) * 1)
               (qpow_nat (1 # 3) (8 * m))).
      - rewrite (Qmult_comm (qpow_nat (tlS_at (inject_Z (Z.of_nat m)))
                  ((2 * m + 2) * (8 * m)))
                (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49)).
        rewrite (Qmult_comm (qpow_nat (tlS_at (inject_Z (Z.of_nat m)))
                  ((2 * m + 2) * (8 * m))) 1).
        apply Qmult_le_compat_r; [ exact Hp49 | ].
        apply (cp89_qpow_nat_pos (tlS_at (inject_Z (Z.of_nat m)))
                 ((2 * m + 2) * (8 * m)) Ht0).
      - rewrite Qmult_1_r. exact Hb8t. }
    assert (Ehead0 : (0 <= 2 * (1 / (16 * inject_Z (Z.of_nat m)
                                    * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                       / (4 * inject_Z (Z.of_nat m)
                            / ((inject_Z (Z.of_nat m) + 1)
                                 * (inject_Z (Z.of_nat m) + 1))))%Q).
    { apply (tlS_arith.cancel_le 0
               (2 * (1 / (16 * inject_Z (Z.of_nat m)
                        * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                  / (4 * inject_Z (Z.of_nat m)
                       / ((inject_Z (Z.of_nat m) + 1)
                            * (inject_Z (Z.of_nat m) + 1))))
               ((16 * inject_Z (Z.of_nat m)
                   * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                  * (4 * inject_Z (Z.of_nat m))) Hdhead).
      - rewrite Qmult_0_l.
        assert (Er0 : (2 * (1 / (16 * inject_Z (Z.of_nat m)
                                 * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                        / (4 * inject_Z (Z.of_nat m)
                             / ((inject_Z (Z.of_nat m) + 1)
                                  * (inject_Z (Z.of_nat m) + 1)))
                        * ((16 * inject_Z (Z.of_nat m)
                              * (inject_Z (Z.of_nat m) + 1) + 48 + 1)
                             * (4 * inject_Z (Z.of_nat m)))
                       == 2 * (inject_Z (Z.of_nat m) + 1)
                            * (inject_Z (Z.of_nat m) + 1))%Q)
          by (field; repeat split; intro Hbad;
              rewrite ?Hbad in Epos, Hdhead, Hdenz, Hden; lra).
        rewrite Er0.
        apply (Qle_trans 0 (2 * (inject_Z (Z.of_nat m) + 1))
                 (2 * (inject_Z (Z.of_nat m) + 1)
                    * (inject_Z (Z.of_nat m) + 1))).
        + change (0 <= 2 * (inject_Z (Z.of_nat m) + 1))%Q.
          apply Qmult_le_0_compat; lra.
        + apply (Qle_trans (2 * (inject_Z (Z.of_nat m) + 1))
                     ((inject_Z (Z.of_nat m) + 1) * (2 * (inject_Z (Z.of_nat m) + 1)))
                     ((2 * (inject_Z (Z.of_nat m) + 1)) * (inject_Z (Z.of_nat m) + 1))).
          -- assert (Hz1c : (1 <= inject_Z (Z.of_nat m) + 1)%Q) by lra.
             assert (Hpre : (1 * (2 * (inject_Z (Z.of_nat m) + 1))
                              <= (inject_Z (Z.of_nat m) + 1)
                                   * (2 * (inject_Z (Z.of_nat m) + 1)))%Q)
               by (apply Qmult_le_compat_r; [ exact Hz1c | lra ]).
             rewrite Qmult_1_l in Hpre. exact Hpre.
          -- rewrite (Qmult_comm (inject_Z (Z.of_nat m) + 1)
                        (2 * (inject_Z (Z.of_nat m) + 1))).
             apply Qle_refl. }
    apply (Qle_trans
             (2 * ((qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                     * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49
                     * (1 / (16 * inject_Z (Z.of_nat m)
                              * (inject_Z (Z.of_nat m) + 1) + 48 + 1)))
                    / (4 * inject_Z (Z.of_nat m)
                         / ((inject_Z (Z.of_nat m) + 1)
                              * (inject_Z (Z.of_nat m) + 1)))))
             (qpow_nat (1 # 3) (8 * m)
                * (2 * (1 / (16 * inject_Z (Z.of_nat m)
                             * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                    / (4 * inject_Z (Z.of_nat m)
                         / ((inject_Z (Z.of_nat m) + 1)
                              * (inject_Z (Z.of_nat m) + 1)))))
             ((1 # 4) * qpow_nat (1 # 3) (8 * m))).
    + apply (Qle_trans
               (2 * ((qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                       * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49
                       * (1 / (16 * inject_Z (Z.of_nat m)
                                * (inject_Z (Z.of_nat m) + 1) + 48 + 1)))
                      / (4 * inject_Z (Z.of_nat m)
                           / ((inject_Z (Z.of_nat m) + 1)
                                * (inject_Z (Z.of_nat m) + 1)))))
               (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                  * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49
                  * (2 * (1 / (16 * inject_Z (Z.of_nat m)
                            * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                      / (4 * inject_Z (Z.of_nat m)
                           / ((inject_Z (Z.of_nat m) + 1)
                                * (inject_Z (Z.of_nat m) + 1)))))
               (qpow_nat (1 # 3) (8 * m)
                  * (2 * (1 / (16 * inject_Z (Z.of_nat m)
                            * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                      / (4 * inject_Z (Z.of_nat m)
                           / ((inject_Z (Z.of_nat m) + 1)
                                * (inject_Z (Z.of_nat m) + 1)))))).
         ++ apply qeq_imp_le.
            assert (Eas : (2 * (((qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                                  * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49)
                                  * (1 / (16 * inject_Z (Z.of_nat m)
                                           * (inject_Z (Z.of_nat m) + 1) + 48 + 1)))
                                 / (4 * inject_Z (Z.of_nat m)
                                      / ((inject_Z (Z.of_nat m) + 1)
                                           * (inject_Z (Z.of_nat m) + 1))))
                            == qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                                 * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49
                                 * (2 * (1 / (16 * inject_Z (Z.of_nat m)
                                           * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                                      / (4 * inject_Z (Z.of_nat m)
                                           / ((inject_Z (Z.of_nat m) + 1)
                                                * (inject_Z (Z.of_nat m)
                                                     + 1)))))%Q).
            { field; repeat split; intro Hbad;
                rewrite ?Hbad in Epos, Hdhead, Hden, Hdenz; lra. }
            exact Eas.
         ++ apply (Qmult_le_compat_r
                     (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                        * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49)
                     (qpow_nat (1 # 3) (8 * m))
                     (2 * (1 / (16 * inject_Z (Z.of_nat m)
                              * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                        / (4 * inject_Z (Z.of_nat m)
                             / ((inject_Z (Z.of_nat m) + 1)
                                  * (inject_Z (Z.of_nat m) + 1))))).
            ** apply (Qle_trans
                        (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m))
                           * qpow_nat (tlS_at (inject_Z (Z.of_nat m))) 49)
                        (qpow_nat (tlS_at (inject_Z (Z.of_nat m))) ((2 * m + 2) * (8 * m) + 49))
                        (qpow_nat (1 # 3) (8 * m))).
               --- apply qeq_imp_le.
                   symmetry.
                   exact (qeqT_imp_qeq _ _ (tlS_e2_qpow_add (tlS_at (inject_Z (Z.of_nat m)))
                            ((2 * m + 2) * (8 * m)) 49)).
               --- exact HT.
            ** exact Ehead0.
    + apply (Qle_trans
               (qpow_nat (1 # 3) (8 * m)
                  * (2 * (1 / (16 * inject_Z (Z.of_nat m)
                               * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                      / (4 * inject_Z (Z.of_nat m)
                           / ((inject_Z (Z.of_nat m) + 1)
                                * (inject_Z (Z.of_nat m) + 1)))))
               (qpow_nat (1 # 3) (8 * m) * (1 # 4))
               ((1 # 4) * qpow_nat (1 # 3) (8 * m))).
      * rewrite (Qmult_comm (qpow_nat (1 # 3) (8 * m))
                  (2 * (1 / (16 * inject_Z (Z.of_nat m)
                           * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                      / (4 * inject_Z (Z.of_nat m)
                           / ((inject_Z (Z.of_nat m) + 1)
                                * (inject_Z (Z.of_nat m) + 1))))).
        apply (Qle_trans
                 ((2 * (1 / (16 * inject_Z (Z.of_nat m)
                          * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                    / (4 * inject_Z (Z.of_nat m)
                         / ((inject_Z (Z.of_nat m) + 1)
                              * (inject_Z (Z.of_nat m) + 1))))
                    * qpow_nat (1 # 3) (8 * m))
                 ((1 # 4) * qpow_nat (1 # 3) (8 * m))
                 (qpow_nat (1 # 3) (8 * m) * (1 # 4))).
        -- apply (Qmult_le_compat_r
                     (2 * (1 / (16 * inject_Z (Z.of_nat m)
                              * (inject_Z (Z.of_nat m) + 1) + 48 + 1))
                        / (4 * inject_Z (Z.of_nat m)
                             / ((inject_Z (Z.of_nat m) + 1)
                                  * (inject_Z (Z.of_nat m) + 1))))
                     (1 # 4) (qpow_nat (1 # 3) (8 * m))).
           ++ exact Ehead.
            ++ assert (Hq3c : (0 <= 1 # 3)%Q) by lra.
               assert (Hq3 := cp89_qpow_nat_pos (1 # 3) (8 * m) Hq3c).
               exact Hq3.
        -- apply qeq_imp_le.
           symmetry.
           apply Qmult_comm.
      * apply qeq_imp_le.
        symmetry.
        apply Qmult_comm.
Qed.

(* The piece face: one quarter of the eighth power of one third stays
   below the telescoping window of the square-piece sum. *)
Lemma tlS_s_pface : forall m : nat, (1 <= m)%nat ->
  QleT' ((1 # 4) * qpow_nat (1 # 3) (8 * m))
        (1 / (12 * (inject_Z (Z.of_nat m) + 1)
                  * (inject_Z (Z.of_nat m) + 2))).
Proof.
  intros m Hm.
  assert (Hz1 : (1 <= inject_Z (Z.of_nat m))%Q)
    by (apply tlS_e2_inj_le1; exact Hm).
  assert (Hq1 : (qpow_nat (1 # 3) (8 * m) <= 1)%Q)
    by (apply tlS_s_width_pow1;
        [ change (0 <= 1 # 3)%Q; lra | change ((1 # 3) <= 1)%Q; lra ]).
  apply le_imp_qleT.
  assert (Hden : (0 < 12 * (inject_Z (Z.of_nat m) + 1)
                     * (inject_Z (Z.of_nat m) + 2))%Q)
    by (repeat apply Qmult_lt_0_compat; lra).
  apply (tlS_arith.cancel_le ((1 # 4) * qpow_nat (1 # 3) (8 * m))
           (1 / (12 * (inject_Z (Z.of_nat m) + 1)
                  * (inject_Z (Z.of_nat m) + 2)))
           (12 * (inject_Z (Z.of_nat m) + 1) * (inject_Z (Z.of_nat m) + 2))
           Hden).
  assert (E1 : ((1 # 4) * qpow_nat (1 # 3) (8 * m)
                 * (12 * (inject_Z (Z.of_nat m) + 1)
                      * (inject_Z (Z.of_nat m) + 2))
                == 3 * qpow_nat (1 # 3) (8 * m)
                    * (inject_Z (Z.of_nat m) + 1)
                    * (inject_Z (Z.of_nat m) + 2))%Q).
  { field; repeat split; intro Hbad; rewrite ?Hbad in Hden; lra. }
  assert (E2 : (1 / (12 * (inject_Z (Z.of_nat m) + 1)
                     * (inject_Z (Z.of_nat m) + 2))
                 * (12 * (inject_Z (Z.of_nat m) + 1)
                      * (inject_Z (Z.of_nat m) + 2))
                == 1)%Q).
  { field; repeat split; intro Hbad; rewrite ?Hbad in Hden; lra. }
  rewrite E1, E2.
  assert (Hw := tlS_s_width_powwin m Hm).
  exact Hw.
Qed.
