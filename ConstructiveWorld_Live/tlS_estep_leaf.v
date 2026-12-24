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

Open Scope Q_scope.

(* ==================== 1. the step argument ==================== *)

(* The argument of the elementary step at the integer point n: (n+1)/n. *)
Definition tlS_e2_arg (n : nat) : Q :=
  inject_Z (Z.of_nat (S n)) / inject_Z (Z.of_nat n).

(* The order of the integer points reflects through the injection. *)
Lemma tlS_e2_inj_lt : forall m n : nat, (m < n)%nat ->
  (inject_Z (Z.of_nat m) < inject_Z (Z.of_nat n))%Q.
Proof.
  intros m n H. rewrite <- (Zlt_Qlt (Z.of_nat m) (Z.of_nat n)). lia.
Qed.

Lemma tlS_e2_inj_le : forall m n : nat, (m <= n)%nat ->
  (inject_Z (Z.of_nat m) <= inject_Z (Z.of_nat n))%Q.
Proof.
  intros m n H. rewrite <- (Zle_Qle (Z.of_nat m) (Z.of_nat n)). lia.
Qed.

(* The literal forms used downstream. *)
Lemma tlS_e2_inj_lt0 : forall n : nat, (0 < n)%nat ->
  (0 < inject_Z (Z.of_nat n))%Q.
Proof.
  intros n H. exact (tlS_e2_inj_lt 0 n H).
Qed.

Lemma tlS_e2_inj_ge0 : forall n : nat, (0 <= n)%nat ->
  (0 <= inject_Z (Z.of_nat n))%Q.
Proof.
  intros n H. exact (tlS_e2_inj_le 0 n H).
Qed.

Lemma tlS_e2_inj_le1 : forall n : nat, (1 <= n)%nat ->
  (1 <= inject_Z (Z.of_nat n))%Q.
Proof.
  intros n H. exact (tlS_e2_inj_le 1 n H).
Qed.

(* The reciprocal of a positive rational is positive (the divided form). *)
Lemma tlS_e2_inv_pos : forall c : Q, (0 < c)%Q -> (0 < 1 / c)%Q.
Proof.
  intros c H. unfold Qdiv. apply Qmult_lt_0_compat.
  - apply (tlS_e2_inj_lt 0 1). lia.
  - apply cp89_qinv_lt0. exact H.
Qed.

(* The reciprocal of a rational above 1 stays below 1. *)
Lemma tlS_e2_inv_lt1 : forall c : Q, (0 < c)%Q -> (1 < c)%Q -> (1 / c < 1)%Q.
Proof.
  intros c H0 H1.
  apply (tlS_arith.cancel_lt (1 / c) 1 c H0).
  rewrite Qmult_1_l.
  rewrite (tlS_arith.div_mul 1 c (ltac:(intro Hc; lra))).
  lra.
Qed.

Lemma tlS_e2_arg_pos : forall n : nat, (1 <= n)%nat -> (0 < tlS_e2_arg n)%Q.
Proof.
  intros n Hn. unfold tlS_e2_arg, Qdiv.
  assert (Hw : (0 < inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  assert (Hs : (0 < inject_Z (Z.of_nat (S n)))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  apply Qmult_lt_0_compat; [ exact Hs | apply cp89_qinv_lt0; exact Hw ].
Qed.

Lemma tlS_e2_arg_gt1 : forall n : nat, (1 <= n)%nat -> (1 < tlS_e2_arg n)%Q.
Proof.
  intros n Hn. unfold tlS_e2_arg.
  assert (Hw : (0 < inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  apply (tlS_arith.cancel_lt 1
           (inject_Z (Z.of_nat (S n)) / inject_Z (Z.of_nat n))
           (inject_Z (Z.of_nat n)) Hw).
  rewrite Qmult_1_l.
  rewrite (tlS_arith.div_mul (inject_Z (Z.of_nat (S n)))
             (inject_Z (Z.of_nat n)) (ltac:(intro Hc; lra))).
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
  rewrite <- (Zlt_Qlt (Z.of_nat n) (Z.of_nat n + 1)). lia.
Qed.

(* The substitution t = (x-1)/(x+1) at the step argument reads 1/(2n+1). *)
Lemma tlS_e2_at_form : forall n : nat, (1 <= n)%nat ->
  QeqT (tlS_at (tlS_e2_arg n)) (1 / (2 * inject_Z (Z.of_nat n) + 1)).
Proof.
  intros n Hn. apply qeq_imp_qeqT. unfold tlS_at, tlS_e2_arg, Qdiv.
  assert (Hin0 : (0 < inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q) by lra.
  assert (Hp1 : (0 < inject_Z (Z.of_nat n) + 1)%Q) by lra.
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
  rewrite inject_Z_plus.
  field; repeat split; intro Hbad;
    first [ rewrite ?Hbad in Hin0, Hp1, Hw; lra
          | assert (Hq1 := tlS_e2_inj_le1 n Hn); lra ].
Qed.

(* The raw difference form of the same substitution value. *)
Lemma tlS_e2_at_form_raw : forall n : nat, (1 <= n)%nat ->
  QeqT ((tlS_e2_arg n - 1) / (tlS_e2_arg n + 1))
       (1 / (2 * inject_Z (Z.of_nat n) + 1)).
Proof.
  intros n Hn. apply qeq_imp_qeqT. unfold tlS_e2_arg, Qdiv.
  assert (Hin0 : (0 < inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_lt0; lia).
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q) by lra.
  assert (Hp1 : (0 < inject_Z (Z.of_nat n) + 1)%Q) by lra.
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
  rewrite inject_Z_plus.
  field; repeat split; intro Hbad;
    rewrite ?Hbad in Hin0, Hq1, Hw, Hp1; lra.
Qed.

(* The substitution value sits in [0, 1) at every integer point. *)
Lemma tlS_e2_at_bounds : forall n : nat, (1 <= n)%nat ->
  QleT' 0 (tlS_at (tlS_e2_arg n)) * QltT (tlS_at (tlS_e2_arg n)) 1.
Proof.
  intros n Hn.
  pose proof (qeqT_imp_qeq _ _ (tlS_e2_at_form n Hn)) as Hf.
  assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    lra. }
  assert (Hw1 : (1 < 2 * inject_Z (Z.of_nat n) + 1)%Q).
  { assert (H1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    lra. }
  split.
  - apply le_imp_qleT. rewrite Hf.
    apply Qlt_le_weak, tlS_e2_inv_pos. exact Hw.
  - apply qlt_imp_qltT. rewrite Hf.
    apply tlS_e2_inv_lt1; assumption.
Qed.

(* ==================== 2. rational form helpers ==================== *)

(* Powers of a positive rational are positive. *)
Lemma tlS_e2_qpow_pos : forall (w : Q) (k : nat), (0 < w)%Q ->
  (0 < qpow_nat w k)%Q.
Proof.
  intros w k Hw. induction k as [|k IH].
  - change (qpow_nat w 0) with 1%Q.
    apply (tlS_e2_inj_lt 0 1). lia.
  - change (qpow_nat w (S k)) with (w * qpow_nat w k)%Q.
    apply Qmult_lt_0_compat; [ exact Hw | exact IH ].
Qed.

(* Powers of a positive rational commute with inversion. *)
Lemma tlS_e2_qpow_inv : forall (w : Q) (k : nat), (0 < w)%Q ->
  QeqT (qpow_nat (/ w) k) (/ (qpow_nat w k)).
Proof.
  intros w k Hw. induction k as [|k IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT.
    change (qpow_nat (/ w) (S k)) with ((/ w) * qpow_nat (/ w) k)%Q.
    change (qpow_nat w (S k)) with (w * qpow_nat w k)%Q.
    rewrite (qeqT_imp_qeq _ _ IH).
    field; repeat split; intro Hc;
      first [ lra
            | pose proof (tlS_e2_qpow_pos w k Hw) as Hp;
              rewrite ?Hc in Hp; lra ].
Qed.

(* The same inversion face for the divided form 1/w. *)
Lemma tlS_e2_qpow_inv_div : forall (w : Q) (k : nat), (0 < w)%Q ->
  QeqT (qpow_nat (1 / w) k) (/ (qpow_nat w k)).
Proof.
  intros w k Hw. induction k as [|k IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT.
    change (qpow_nat (1 / w) (S k)) with ((1 / w) * qpow_nat (1 / w) k)%Q.
    change (qpow_nat w (S k)) with (w * qpow_nat w k)%Q.
    rewrite (qeqT_imp_qeq _ _ IH).
    assert (Hinv : (0 < 1 / w)%Q) by (apply tlS_e2_inv_pos; exact Hw).
    assert (Hp : (0 < qpow_nat w k)%Q) by (apply tlS_e2_qpow_pos; exact Hw).
    assert (Hprod : (0 < w * qpow_nat w k)%Q)
      by (apply Qmult_lt_0_compat; assumption).
    field; repeat split; intro Hc;
      first [ rewrite ?Hc in Hinv; lra
            | rewrite ?Hc in Hp; lra
            | rewrite ?Hc in Hprod; lra
            | lra ].
Qed.

(* Powers split over a sum of indices. *)
Lemma tlS_e2_qpow_add : forall (w : Q) (a b : nat),
  QeqT (qpow_nat w (a + b)) (qpow_nat w a * qpow_nat w b).
Proof.
  intros w a b. induction b as [|b IH].
  - rewrite Nat.add_0_r. apply qeq_imp_qeqT.
    change (qpow_nat w a * qpow_nat w 0) with (qpow_nat w a * 1)%Q.
    rewrite Qmult_1_r. reflexivity.
  - replace (a + S b)%nat with (S (a + b))%nat by lia.
    change (qpow_nat w (S (a + b))) with (w * qpow_nat w (a + b))%Q.
    change (qpow_nat w (S b)) with (w * qpow_nat w b)%Q.
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ IH).
    ring.
Qed.

(* A nonnegative rational bounded below by 1 satisfies q^2 >= q. *)
Lemma tlS_e2_sq_ge_self : forall q : Q, (0 <= q)%Q -> (1 <= q)%Q ->
  (q * q >= q)%Q.
Proof.
  intros q H0 H1.
  assert (Hm : (1 * q <= q * q)%Q)
    by (apply Qmult_le_compat_r; [ exact H1 | exact H0 ]).
  rewrite Qmult_1_l in Hm. exact Hm.
Qed.

(* ==================== 3. the lower face ==================== *)

(* The weighted lower edge of the step stays >= 1 at every depth K >= 1:
   the depth-1 lower edge 2/(2n+1) hits 1 under the weight exactly, and
   the all-positive partial sums increase with the depth. *)
Lemma tlS_e2_step_lb_ge1 : forall (n K : nat), (1 <= n)%nat -> (1 <= K)%nat ->
  QleT' 1 ((inject_Z (Z.of_nat n) + (1 # 2)) * tlS_lb K (tlS_e2_arg n)).
Proof.
  intros n K Hn HK.
  destruct (tlS_e2_at_bounds n Hn) as [Ht0 Ht1].
  assert (Ht0' : (0 <= tlS_at (tlS_e2_arg n))%Q) by (apply qleT_imp_le; exact Ht0).
  (* the depth monotonicity of the bracket family *)
  assert (Hmono : QleT' (tlS_lb 1 (tlS_e2_arg n)) (tlS_lb K (tlS_e2_arg n))).
  { unfold tlS_lb. apply le_imp_qleT.
    replace K with (1 + (K - 1))%nat by lia.
    apply (Qmult_le_compat_nonneg 2 2
             (atanhQ_sum 1 (tlS_at (tlS_e2_arg n)))
             (atanhQ_sum (1 + (K - 1)) (tlS_at (tlS_e2_arg n)))).
    - split; [ apply Qlt_le_weak; exact (tlS_e2_inj_lt 0 2 (Nat.lt_0_succ 1))
             | apply Qle_refl ].
    - split; [ apply cp89_atanhQ_sum_pos; exact Ht0'
             | apply qleT_imp_le, cp89_atanhQ_mono; exact Ht0' ]. }
  (* the weighted depth-1 edge equals 1 exactly *)
  assert (E1 : (tlS_lb 1 (tlS_e2_arg n)
                == 2 / (2 * inject_Z (Z.of_nat n) + 1))%Q).
  { rewrite (qeqT_imp_qeq _ _ (tlS_lb_1 (tlS_e2_arg n))).
    unfold tlS_e2_arg, Qdiv.
    assert (Hin0 := tlS_e2_inj_lt0 n Hn).
    assert (Hq1 := tlS_e2_inj_le1 n Hn).
    assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q) by lra.
    assert (Hp1 : (0 < inject_Z (Z.of_nat n) + 1)%Q) by lra.
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
    rewrite inject_Z_plus.
    field; repeat split; intro Hbad;
      rewrite ?Hbad in Hin0, Hq1, Hw, Hp1; lra. }
  assert (E2 : QeqT 1 ((inject_Z (Z.of_nat n) + (1 # 2))
                       * tlS_lb 1 (tlS_e2_arg n))).
  { apply qeq_imp_qeqT. rewrite E1.
    assert (Hq1 := tlS_e2_inj_le1 n Hn).
    assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q) by lra.
    unfold Qdiv.
    field; repeat split; intro Hbad; rewrite ?Hbad in Hq1, Hw; lra. }
  assert (Hlb1 : (0 <= tlS_lb 1 (tlS_e2_arg n))%Q).
  { rewrite E1.
    assert (Hq1 := tlS_e2_inj_le1 n Hn).
    assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q) by lra.
    unfold Qdiv. apply Qmult_le_0_compat.
    - apply Qlt_le_weak. exact (tlS_e2_inj_lt 0 2 (Nat.lt_0_succ 1)).
    - apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hw. }
  apply le_imp_qleT.
  apply Qle_trans
    with ((inject_Z (Z.of_nat n) + (1 # 2)) * tlS_lb 1 (tlS_e2_arg n))%Q.
  - rewrite (qeqT_imp_qeq _ _ E2). apply Qle_refl.
  - apply (Qmult_le_compat_nonneg (inject_Z (Z.of_nat n) + (1 # 2))
             (inject_Z (Z.of_nat n) + (1 # 2))
             (tlS_lb 1 (tlS_e2_arg n)) (tlS_lb K (tlS_e2_arg n))).
    + assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
        by (apply tlS_e2_inj_le1; lia).
      assert (Hs1 : (0 <= atanhQ_sum 1 (tlS_at (tlS_e2_arg n)))%Q)
        by (apply cp89_atanhQ_sum_pos; exact Ht0').
      split; lra.
    + split; [ exact Hlb1 | apply qleT_imp_le; exact Hmono ].
Qed.

(* ==================== 4. the decay faces ==================== *)

(* The upper-edge sum carrier atanhQ_sum K t + atanhQ_tail K t is
   nonincreasing in the depth K: the remainder covers the next term with
   a slack of t^2 * term / (1 - t^2), which is again at least the next
   remainder. *)
Lemma tlS_e2_ubedge_decay : forall (t : Q), QleT' 0 t -> QltT t 1 ->
  forall K : nat,
  QleT' (atanhQ_sum (S K) t + atanhQ_tail (S K) t)
        (atanhQ_sum K t + atanhQ_tail K t).
Proof.
  intros t H0 H1 K.
  assert (Ht0 : (0 <= t)%Q) by (apply qleT_imp_le; exact H0).
  assert (Ht1 : (t < 1)%Q) by (apply qltT_imp_lt; exact H1).
  assert (H2 : (qpow_nat t 2 <= t)%Q)
    by (apply cp89_qpow2_le; [ exact Ht0 | apply Qlt_le_weak; exact Ht1 ]).
  assert (Hd : (0 < 1 - qpow_nat t 2)%Q).
  { apply (Qlt_le_trans 0 (1 - t) (1 - qpow_nat t 2)).
    - lra.
    - apply (Qplus_le_compat 1 1 (- t) (- qpow_nat t 2)).
      + apply Qle_refl.
      + apply Qopp_le_compat. exact H2. }
  assert (Hd0 : (0 <= 1 - qpow_nat t 2)%Q) by (apply Qlt_le_weak; exact Hd).
  assert (HA0 : (0 <= qpow_nat t (2 * K + 1))%Q)
    by (apply cp89_qpow_nat_pos; exact Ht0).
  assert (HP20 : (0 <= qpow_nat t 2)%Q) by (apply cp89_qpow_nat_pos; exact Ht0).
  assert (Hr0 : (0 <= rcp (2 * K))%Q)
    by (apply qleT_imp_le, cp89_zero_le_recip1).
  assert (Hr0' : (0 <= rcp (2 * S K))%Q)
    by (apply qleT_imp_le, cp89_zero_le_recip1).
  (* the reciprocal comparison 1/(2K+3) <= 1/(2K+1) *)
  assert (Hrp : (rcp (2 * S K) <= rcp (2 * K))%Q).
  { replace (2 * S K)%nat with (2 * K + 2)%nat by lia.
    apply qleT_imp_le.
    apply (cp89_recip_le (rpn (2 * K + 2)) (rpn (2 * K))).
    apply (cp89_rpn_mono (2 * K) 2). }
  (* the slack: tail K - term K = t^2 * term K / (1 - t^2) *)
  assert (Es : QeqT (atanhQ_tail K t - qpow_nat t (2 * K + 1) * rcp (2 * K))
                    (qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * K))
                     / (1 - qpow_nat t 2))).
  { apply qeq_imp_qeqT. unfold atanhQ_tail, Qdiv.
    field; repeat split; intro Hc; rewrite ?Hc in Hd; lra. }
  (* the next remainder shares the same positive factor with a smaller
     reciprocal index *)
  assert (Et : QeqT (atanhQ_tail (S K) t)
                    (qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * S K))
                     / (1 - qpow_nat t 2))).
  { apply qeq_imp_qeqT. unfold atanhQ_tail, Qdiv.
    replace (2 * S K + 1)%nat with (2 + (2 * K + 1))%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add t 2 (2 * K + 1))).
    change (qpow_nat t 2) with (t * (t * 1))%Q.
    change (qpow_nat t (2 * K + 1) * 1) with (qpow_nat t (2 * K + 1))%Q.
    pose proof Hd as Hd'. change (qpow_nat t 2) with (t * (t * 1))%Q in Hd'.
    field; repeat split; intro Hc; rewrite ?Hc in Hd'; lra. }
  assert (HF : (0 <= qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * K))
                * / (1 - qpow_nat t 2))%Q).
  { apply Qmult_le_0_compat;
      [ apply Qmult_le_0_compat; [ exact HP20
                                 | apply Qmult_le_0_compat;
                                     [ exact HA0 | exact Hr0 ] ]
      | apply Qinv_le_0_compat; exact Hd0 ]. }
  (* assemble: sum K + term + tail (S K) <= sum K + tail K *)
  change (atanhQ_sum (S K) t)
    with (atanhQ_sum K t + qpow_nat t (2 * K + 1) * rcp (2 * K))%Q.
  apply le_imp_qleT.
  rewrite (qeqT_imp_qeq _ _ Et).
  assert (Hxy : (qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * S K))
                 <= qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * K)))%Q).
  { apply (Qmult_le_compat_nonneg (qpow_nat t 2) (qpow_nat t 2)
             (qpow_nat t (2 * K + 1) * rcp (2 * S K))
             (qpow_nat t (2 * K + 1) * rcp (2 * K))).
    - split; [ exact HP20 | apply Qle_refl ].
    - split.
      + apply Qmult_le_0_compat; [ exact HA0 | exact Hr0' ].
      + apply (Qmult_le_compat_nonneg (qpow_nat t (2 * K + 1))
                 (qpow_nat t (2 * K + 1)) (rcp (2 * S K)) (rcp (2 * K))).
        * split; [ exact HA0 | apply Qle_refl ].
        * split; [ exact Hr0' | exact Hrp ]. }
  assert (Hmain : (qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * S K))
                   / (1 - qpow_nat t 2)
                   <= atanhQ_tail K t - qpow_nat t (2 * K + 1) * rcp (2 * K))%Q).
  { rewrite (qeqT_imp_qeq _ _ Es).
    apply (Qmult_le_compat_nonneg
             (qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * S K)))
             (qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * K)))
             (/ (1 - qpow_nat t 2)) (/ (1 - qpow_nat t 2))).
    - split; [ apply Qmult_le_0_compat;
                 [ exact HP20
                 | apply Qmult_le_0_compat; [ exact HA0 | exact Hr0' ] ]
             | exact Hxy ].
    - split; [ apply Qinv_le_0_compat; exact Hd0 | apply Qle_refl ]. }
  set (sK := atanhQ_sum K t) in *.
  set (tt := qpow_nat t (2 * K + 1) * rcp (2 * K)) in *.
  set (v := qpow_nat t 2 * (qpow_nat t (2 * K + 1) * rcp (2 * S K))
            / (1 - qpow_nat t 2)) in *.
  set (eK := atanhQ_tail K t) in *.
  lra.
Qed.

(* The remainder atanhQ_tail K t is nonincreasing in the depth K (the
   tail-decay monotonicity). *)
Lemma tlS_e2_tail_decay : forall (t : Q), QleT' 0 t -> QltT t 1 ->
  forall K : nat, QleT' (atanhQ_tail (S K) t) (atanhQ_tail K t).
Proof.
  intros t H0 H1 K.
  assert (Ht0 : (0 <= t)%Q) by (apply qleT_imp_le; exact H0).
  assert (Ht1 : (t < 1)%Q) by (apply qltT_imp_lt; exact H1).
  assert (H2 : (qpow_nat t 2 <= t)%Q)
    by (apply cp89_qpow2_le; [ exact Ht0 | apply Qlt_le_weak; exact Ht1 ]).
  assert (Hd : (0 < 1 - qpow_nat t 2)%Q).
  { apply (Qlt_le_trans 0 (1 - t) (1 - qpow_nat t 2)).
    - lra.
    - apply (Qplus_le_compat 1 1 (- t) (- qpow_nat t 2)).
      + apply Qle_refl.
      + apply Qopp_le_compat. exact H2. }
  assert (Hd0 : (0 <= 1 - qpow_nat t 2)%Q) by (apply Qlt_le_weak; exact Hd).
  assert (HA0 : (0 <= qpow_nat t (2 * K + 1))%Q)
    by (apply cp89_qpow_nat_pos; exact Ht0).
  assert (Hr0' : (0 <= rcp (2 * S K))%Q)
    by (apply qleT_imp_le, cp89_zero_le_recip1).
  assert (H21 : (qpow_nat t 2 <= 1)%Q) by lra.
  assert (HP20 : (0 <= qpow_nat t 2)%Q) by (apply cp89_qpow_nat_pos; exact Ht0).
  assert (Hrp : (rcp (2 * S K) <= rcp (2 * K))%Q).
  { replace (2 * S K)%nat with (2 * K + 2)%nat by lia.
    apply qleT_imp_le.
    apply (cp89_recip_le (rpn (2 * K + 2)) (rpn (2 * K))).
    apply (cp89_rpn_mono (2 * K) 2). }
  apply le_imp_qleT.
  unfold atanhQ_tail.
  replace (2 * S K + 1)%nat with (2 + (2 * K + 1))%nat by lia.
  rewrite (qeqT_imp_qeq _ _ (tlS_e2_qpow_add t 2 (2 * K + 1))).
  change (qpow_nat t 2) with (t * (t * 1))%Q.
  change (qpow_nat t (2 * K + 1) * 1) with (qpow_nat t (2 * K + 1))%Q.
  pose proof Hd0 as Hd0'. change (qpow_nat t 2) with (t * (t * 1))%Q in Hd0'.
  pose proof H21 as H21'. change (qpow_nat t 2) with (t * (t * 1))%Q in H21'.
  apply Qmult_le_compat_r.
  - rewrite <- (Qmult_assoc (qpow_nat t 2) (qpow_nat t (2 * K + 1))
                  (rcp (2 * S K))).
    rewrite <- (Qmult_1_l (qpow_nat t (2 * K + 1) * rcp (2 * K))).
    apply (Qmult_le_compat_nonneg (qpow_nat t 2) 1
             (qpow_nat t (2 * K + 1) * rcp (2 * S K))
             (qpow_nat t (2 * K + 1) * rcp (2 * K))).
    + split; [ apply cp89_qpow_nat_pos; exact Ht0 | exact H21 ].
    + split;
        [ apply Qmult_le_0_compat; [ exact HA0 | exact Hr0' ]
        | apply (Qmult_le_compat_nonneg (qpow_nat t (2 * K + 1))
                   (qpow_nat t (2 * K + 1)) (rcp (2 * S K)) (rcp (2 * K)));
          [ split; [ exact HA0 | apply Qle_refl ]
          | split; [ exact Hr0' | exact Hrp ] ] ].
  - apply Qinv_le_0_compat; exact Hd0'.
Qed.

(* ==================== 5. the upper face ==================== *)

(* The depth-2 partial sum at the step argument, in closed form. *)
Lemma tlS_e2_sum2_form : forall n : nat, (1 <= n)%nat ->
  QeqT (atanhQ_sum 2 (tlS_at (tlS_e2_arg n)))
       (1 / (2 * inject_Z (Z.of_nat n) + 1)
        + 1 / (3 * (2 * inject_Z (Z.of_nat n) + 1)
                * (2 * inject_Z (Z.of_nat n) + 1)
                * (2 * inject_Z (Z.of_nat n) + 1))).
Proof.
  intros n Hn. apply qeq_imp_qeqT.
  change (atanhQ_sum 2 (tlS_at (tlS_e2_arg n)))
    with (atanhQ_sum 1 (tlS_at (tlS_e2_arg n))
          + qpow_nat (tlS_at (tlS_e2_arg n)) (2 * 1 + 1) * rcp 2)%Q.
  change (atanhQ_sum 1 (tlS_at (tlS_e2_arg n)))
    with (atanhQ_sum 0 (tlS_at (tlS_e2_arg n))
          + qpow_nat (tlS_at (tlS_e2_arg n)) 1 * rcp 0)%Q.
  change (atanhQ_sum 0 (tlS_at (tlS_e2_arg n))) with 0%Q.
  change (rcp 0) with 1%Q.
  change (rcp 2) with (1 # 3)%Q.
  change (qpow_nat (tlS_at (tlS_e2_arg n)) (2 * 1 + 1))
    with (tlS_at (tlS_e2_arg n)
          * (tlS_at (tlS_e2_arg n) * (tlS_at (tlS_e2_arg n) * 1)))%Q.
  change (qpow_nat (tlS_at (tlS_e2_arg n)) 1)
    with (tlS_at (tlS_e2_arg n) * 1)%Q.
  rewrite (qeqT_imp_qeq _ _ (tlS_e2_at_form n Hn)).
  assert (Hw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q).
  { assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_le1; lia).
    lra. }
  assert (Hw3 : (0 < 3 * (2 * inject_Z (Z.of_nat n) + 1)
                     * (2 * inject_Z (Z.of_nat n) + 1)
                     * (2 * inject_Z (Z.of_nat n) + 1))%Q).
  { apply Qmult_lt_0_compat;
      [ apply Qmult_lt_0_compat;
          [ apply Qmult_lt_0_compat; [ lra | exact Hw ] | exact Hw ]
      | exact Hw ]. }
  field; repeat split; intro Hbad; rewrite ?Hbad in Hw, Hw3; lra.
Qed.

(* The depth-2 remainder at the step argument, in closed form. *)
Lemma tlS_e2_tail2_form : forall n : nat, (1 <= n)%nat ->
  QeqT (atanhQ_tail 2 (tlS_at (tlS_e2_arg n)))
       (1 / (20 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
             * (2 * inject_Z (Z.of_nat n) + 1)
             * (2 * inject_Z (Z.of_nat n) + 1)
             * (2 * inject_Z (Z.of_nat n) + 1))).
Proof.
  intros n Hn. apply qeq_imp_qeqT.
  change (atanhQ_tail 2 (tlS_at (tlS_e2_arg n)))
    with (qpow_nat (tlS_at (tlS_e2_arg n)) (2 * 2 + 1) * rcp 4
          / (1 - qpow_nat (tlS_at (tlS_e2_arg n)) 2))%Q.
  change (rcp 4) with (1 # 5)%Q.
  change (qpow_nat (tlS_at (tlS_e2_arg n)) (2 * 2 + 1))
    with (tlS_at (tlS_e2_arg n)
          * (tlS_at (tlS_e2_arg n)
              * (tlS_at (tlS_e2_arg n)
                  * (tlS_at (tlS_e2_arg n)
                      * (tlS_at (tlS_e2_arg n) * 1)))))%Q.
  change (qpow_nat (tlS_at (tlS_e2_arg n)) 2)
    with (tlS_at (tlS_e2_arg n) * (tlS_at (tlS_e2_arg n) * 1))%Q.
  rewrite (qeqT_imp_qeq _ _ (tlS_e2_at_form n Hn)).
  set (w := 2 * inject_Z (Z.of_nat n) + 1) in *.
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hw : (0 < w)%Q).
  { unfold w. apply (Qlt_le_trans 0 (inject_Z (Z.of_nat n))).
    - apply tlS_e2_inj_lt0; lia.
    - lra. }
  assert (Hww : (0 < w * w)%Q) by (apply Qmult_lt_0_compat; assumption).
  assert (Ha : (0 < inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1))%Q).
  { apply Qmult_lt_0_compat; [ apply tlS_e2_inj_lt0; lia | lra ]. }
  assert (Hw2m1 : (0 < w * w - 1)%Q).
  { assert (E : (w * w - 1
                 == 4 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1))%Q)
      by (unfold w; ring).
    rewrite E.
    apply (Qlt_le_trans 0 (inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1))).
    - exact Ha.
    - apply (Qmult_le_compat_nonneg (inject_Z (Z.of_nat n))
               (4 * inject_Z (Z.of_nat n)) (inject_Z (Z.of_nat n) + 1)
               (inject_Z (Z.of_nat n) + 1)).
      + split; lra.
      + split; [ lra | lra ]. }
  assert (Hdt : (0 < 1 - (1 / w) * ((1 / w) * 1))%Q).
  { assert (E2 : (1 - (1 / w) * ((1 / w) * 1) == (w * w - 1) / (w * w))%Q)
      by (unfold Qdiv; field; repeat split; intro Hc;
            first [ rewrite ?Hc in Hw2m1; lra
                  | rewrite ?Hc in Hww; lra
                  | lra ]).
    rewrite E2. unfold Qdiv.
    apply Qmult_lt_0_compat; [ exact Hw2m1 | apply cp89_qinv_lt0; exact Hww ]. }
  assert (Hstep : (1 / w * ((1 / w) * ((1 / w) * ((1 / w) * ((1 / w) * 1))))
                   * (1 # 5) / (1 - (1 / w) * ((1 / w) * 1))
                   == 1 / (5 * (w * w - 1) * w * w * w))%Q).
  { unfold Qdiv. field; repeat split; intro Hc;
      first [ rewrite ?Hc in Hdt; lra
            | rewrite ?Hc in Hw2m1; lra
            | rewrite ?Hc in Hww; lra
            | rewrite ?Hc in Hw; lra
            | lra ]. }
  assert (Ew : (w * w - 1 == 4 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1))%Q)
    by (unfold w; ring).
  rewrite Hstep, Ew.
  unfold w.
  field; repeat split; intro Hc;
    first [ rewrite ?Hc in Hw2m1, Hww, Hw; lra
          | pose proof (tlS_e2_inj_lt0 n Hn) as Hnp; rewrite ?Hc in Hnp; lra
          | lra ].
Qed.

(* The weighted upper face: at every integer point n >= 1 and every depth
   K >= 2 the weighted upper edge of the step stays below
   1 + 1/(4n(n+1)). *)
Lemma tlS_e2_step_ub_le1p : forall (n K : nat), (1 <= n)%nat -> (2 <= K)%nat ->
  QleT' ((inject_Z (Z.of_nat n) + (1 # 2)) * tlS_ub K (tlS_e2_arg n))
         (1 + 1 / (4 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1))).
Proof.
  intros n K Hn HK.
  destruct (tlS_e2_at_bounds n Hn) as [Ht0 Ht1].
  assert (Ht0' : (0 <= tlS_at (tlS_e2_arg n))%Q) by (apply qleT_imp_le; exact Ht0).
  assert (Hq0 : (0 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_ge0; lia).
  assert (Hq1 : (1 <= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_inj_le1; lia).
  assert (Hqq : (inject_Z (Z.of_nat n) * inject_Z (Z.of_nat n)
                 >= inject_Z (Z.of_nat n))%Q)
    by (apply tlS_e2_sq_ge_self; assumption).
  assert (HPw : (0 < 2 * inject_Z (Z.of_nat n) + 1)%Q) by lra.
  (* the decay chain from the depth actually used down to 2 *)
  assert (Hchain : forall d : nat,
    QleT' (atanhQ_sum (2 + d) (tlS_at (tlS_e2_arg n))
           + atanhQ_tail (2 + d) (tlS_at (tlS_e2_arg n)))
          (atanhQ_sum 2 (tlS_at (tlS_e2_arg n))
           + atanhQ_tail 2 (tlS_at (tlS_e2_arg n)))).
  { intro d. induction d as [|d IHd].
    - rewrite Nat.add_0_r. apply le_imp_qleT. apply Qle_refl.
    - replace (2 + S d)%nat with (S (2 + d)) by lia.
      apply qleT_imp_le in IHd.
      assert (Hstep : (atanhQ_sum (S (2 + d)) (tlS_at (tlS_e2_arg n))
                       + atanhQ_tail (S (2 + d)) (tlS_at (tlS_e2_arg n))
                       <= atanhQ_sum (2 + d) (tlS_at (tlS_e2_arg n))
                       + atanhQ_tail (2 + d) (tlS_at (tlS_e2_arg n)))%Q).
      { apply qleT_imp_le. apply tlS_e2_ubedge_decay; assumption. }
      apply le_imp_qleT. lra. }
  unfold tlS_ub.
  apply le_imp_qleT.
  assert (Hw1 : ((inject_Z (Z.of_nat n) + (1 # 2))
                 * (2 * (atanhQ_sum K (tlS_at (tlS_e2_arg n))
                         + atanhQ_tail K (tlS_at (tlS_e2_arg n))))
                 <= (inject_Z (Z.of_nat n) + (1 # 2))
                 * (2 * (atanhQ_sum 2 (tlS_at (tlS_e2_arg n))
                         + atanhQ_tail 2 (tlS_at (tlS_e2_arg n)))))%Q).
  { replace K with (2 + (K - 2))%nat by lia.
    apply (Qmult_le_compat_nonneg (inject_Z (Z.of_nat n) + (1 # 2))
             (inject_Z (Z.of_nat n) + (1 # 2))).
    - split; lra.
    - assert (Hs0 : (0 <= atanhQ_sum (2 + (K - 2)%nat) (tlS_at (tlS_e2_arg n)))%Q)
        by (apply cp89_atanhQ_sum_pos; exact Ht0').
      assert (Ht0b : (0 <= atanhQ_tail (2 + (K - 2)%nat) (tlS_at (tlS_e2_arg n)))%Q)
        by (apply qleT_imp_le, cp89_atanhQ_tail_pos; assumption).
      assert (Hz0 : (0 <= 2 * (atanhQ_sum (2 + (K - 2)%nat) (tlS_at (tlS_e2_arg n))
                                + atanhQ_tail (2 + (K - 2)%nat) (tlS_at (tlS_e2_arg n))))%Q)
        by lra.
      split.
      + exact Hz0.
      + apply (Qmult_le_compat_nonneg 2 2
                 (atanhQ_sum (2 + (K - 2)%nat) (tlS_at (tlS_e2_arg n))
                  + atanhQ_tail (2 + (K - 2)%nat) (tlS_at (tlS_e2_arg n)))
                 (atanhQ_sum 2 (tlS_at (tlS_e2_arg n))
                  + atanhQ_tail 2 (tlS_at (tlS_e2_arg n)))).
        * split; [ apply Qlt_le_weak; exact (tlS_e2_inj_lt 0 2 (Nat.lt_0_succ 1))
                 | apply Qle_refl ].
        * split; [ lra
                 | exact (qleT_imp_le _ _ (Hchain (K - 2)%nat)) ]. }
  apply Qle_trans
    with ((inject_Z (Z.of_nat n) + (1 # 2))
          * (2 * (atanhQ_sum 2 (tlS_at (tlS_e2_arg n))
                  + atanhQ_tail 2 (tlS_at (tlS_e2_arg n)))))%Q.
  - exact Hw1.
  - rewrite (qeqT_imp_qeq _ _ (tlS_e2_sum2_form n Hn)).
    rewrite (qeqT_imp_qeq _ _ (tlS_e2_tail2_form n Hn)).
  (* clear the positive weight 60*n*(n+1)*(2n+1)^2 *)
  assert (HP : (0 < 60 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                * (2 * inject_Z (Z.of_nat n) + 1)
                * (2 * inject_Z (Z.of_nat n) + 1))%Q).
  { assert (Hnp0 : (0 < inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_lt0; lia).
    apply Qmult_lt_0_compat;
      [ apply Qmult_lt_0_compat;
          [ apply Qmult_lt_0_compat;
              [ apply Qmult_lt_0_compat; [ lra | exact Hnp0 ]
              | lra ]
          | exact HPw ]
      | exact HPw ]. }
  apply (proj1 (Qmult_le_r
    ((inject_Z (Z.of_nat n) + (1 # 2))
     * (2 * (1 / (2 * inject_Z (Z.of_nat n) + 1)
              + 1 / (3 * (2 * inject_Z (Z.of_nat n) + 1)
                      * (2 * inject_Z (Z.of_nat n) + 1)
                      * (2 * inject_Z (Z.of_nat n) + 1))
              + 1 / (20 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                      * (2 * inject_Z (Z.of_nat n) + 1)
                      * (2 * inject_Z (Z.of_nat n) + 1)
                      * (2 * inject_Z (Z.of_nat n) + 1)))))
    (1 + 1 / (4 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)))
    (60 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
     * (2 * inject_Z (Z.of_nat n) + 1) * (2 * inject_Z (Z.of_nat n) + 1)) HP)).
  assert (HP2 : (0 < (2 * inject_Z (Z.of_nat n) + 1)
                      * (2 * inject_Z (Z.of_nat n) + 1))%Q)
    by (apply Qmult_lt_0_compat; assumption).
  assert (HP3 : (0 < 3 * (2 * inject_Z (Z.of_nat n) + 1)
                     * (2 * inject_Z (Z.of_nat n) + 1)
                     * (2 * inject_Z (Z.of_nat n) + 1))%Q).
  { apply Qmult_lt_0_compat;
      [ apply Qmult_lt_0_compat;
          [ apply Qmult_lt_0_compat; [ lra | exact HPw ]
          | exact HPw ]
      | exact HPw ]. }
  assert (HP20 : (0 < 20 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                  * (2 * inject_Z (Z.of_nat n) + 1)
                  * (2 * inject_Z (Z.of_nat n) + 1)
                  * (2 * inject_Z (Z.of_nat n) + 1))%Q).
  { assert (Hnp0 : (0 < inject_Z (Z.of_nat n))%Q)
      by (apply tlS_e2_inj_lt0; lia).
    apply Qmult_lt_0_compat;
      [ apply Qmult_lt_0_compat;
          [ apply Qmult_lt_0_compat;
              [ apply Qmult_lt_0_compat;
                  [ apply Qmult_lt_0_compat; [ lra | exact Hnp0 ]
                  | lra ]
              | exact HPw ]
          | exact HPw ]
      | exact HPw ]. }
  assert (E1 : ((inject_Z (Z.of_nat n) + (1 # 2))
                * (2 * (1 / (2 * inject_Z (Z.of_nat n) + 1)
                         + 1 / (3 * (2 * inject_Z (Z.of_nat n) + 1)
                                 * (2 * inject_Z (Z.of_nat n) + 1)
                                 * (2 * inject_Z (Z.of_nat n) + 1))
                         + 1 / (20 * inject_Z (Z.of_nat n)
                                * (inject_Z (Z.of_nat n) + 1)
                                * (2 * inject_Z (Z.of_nat n) + 1)
                                * (2 * inject_Z (Z.of_nat n) + 1)
                                * (2 * inject_Z (Z.of_nat n) + 1))))
                * (60 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1))
                == 60 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1)
                   + 20 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                   + 3)%Q)
    by (field; repeat split; intro Hbad;
        rewrite ?Hbad in HP, HPw, HP2, HP3, HP20; lra).
  assert (E2 : ((1 + 1 / (4 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)))
                * (60 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1))
                == 60 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1)
                   + 15 * (2 * inject_Z (Z.of_nat n) + 1)
                   * (2 * inject_Z (Z.of_nat n) + 1))%Q)
    by (field; repeat split; intro Hbad;
        rewrite ?Hbad in HP, HPw, HP2, Hq1; lra).
  rewrite E1, E2.
  assert (E3 : (15 * (2 * inject_Z (Z.of_nat n) + 1)
                * (2 * inject_Z (Z.of_nat n) + 1)
                == 60 * (inject_Z (Z.of_nat n) * inject_Z (Z.of_nat n))
                + 60 * inject_Z (Z.of_nat n) + 15)%Q) by ring.
  assert (E4 : (20 * inject_Z (Z.of_nat n) * (inject_Z (Z.of_nat n) + 1)
                == 20 * (inject_Z (Z.of_nat n) * inject_Z (Z.of_nat n))
                + 20 * inject_Z (Z.of_nat n))%Q) by ring.
  rewrite E3, E4. lra.
Qed.
