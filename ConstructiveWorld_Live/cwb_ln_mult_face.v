(* Mission. Unconditional-consistency closure deliver face (short-name world).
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

(* ==================== 1. the gate addition ==================== *)

(* The addition formula operation: the substitution value of a product
   of two arguments at least one. *)
Definition tlS_m_add (t s : Q) : Q := (t + s) / (1 + t * s).

(* The order of the integer points reflects through the injection. *)
Lemma tlS_m_inj_lt : forall m n : nat, (m < n)%nat ->
  (inject_Z (Z.of_nat m) < inject_Z (Z.of_nat n))%Q.
Proof.
  intros m n H. rewrite <- (Zlt_Qlt (Z.of_nat m) (Z.of_nat n)). lia.
Qed.

Lemma tlS_m_inj_le : forall m n : nat, (m <= n)%nat ->
  (inject_Z (Z.of_nat m) <= inject_Z (Z.of_nat n))%Q.
Proof.
  intros m n H. rewrite <- (Zle_Qle (Z.of_nat m) (Z.of_nat n)). lia.
Qed.

Lemma tlS_m_inj_lt0 : forall n : nat, (0 < n)%nat ->
  (0 < inject_Z (Z.of_nat n))%Q.
Proof. intros n H. exact (tlS_m_inj_lt 0 n H). Qed.

Lemma tlS_m_inj_ge0 : forall n : nat, (0 <= n)%nat ->
  (0 <= inject_Z (Z.of_nat n))%Q.
Proof. intros n H. exact (tlS_m_inj_le 0 n H). Qed.

Lemma tlS_m_inj_le1 : forall n : nat, (1 <= n)%nat ->
  (1 <= inject_Z (Z.of_nat n))%Q.
Proof. intros n H. exact (tlS_m_inj_le 1 n H). Qed.

(* Products of nonnegative rationals stay nonnegative. *)
Lemma tlS_m_mul_ge0 : forall t s : Q, (0 <= t)%Q -> (0 <= s)%Q ->
  (0 <= t * s)%Q.
Proof. intros t s Ht Hs. exact (Qmult_le_0_compat t s Ht Hs). Qed.

(* The gate denominator stays positive on the carrier range. *)
Lemma tlS_m_den_pos : forall t s : Q, (0 <= t)%Q -> (0 <= s)%Q ->
  (0 < 1 + t * s)%Q.
Proof.
  intros t s Ht Hs. pose proof (tlS_m_mul_ge0 t s Ht Hs) as H.
  assert (H1 : (1 + 0 <= 1 + t * s)%Q)
    by (apply Qplus_le_compat; [ apply Qle_refl | exact H ]).
  replace (1 + 0)%Q with 1%Q in H1 by reflexivity.
  exact (Qlt_le_trans 0 1 (1 + t * s)
          (tlS_m_inj_lt 0 1 (ltac:(lia))) H1).
Qed.

(* A quotient of a nonnegative by a positive stays nonnegative. *)
Lemma tlS_m_div_ge0 : forall x d : Q, (0 <= x)%Q -> (0 < d)%Q ->
  (0 <= x / d)%Q.
Proof.
  intros x d Hx Hd.
  assert (Hdi : (0 <= 1 / d)%Q).
  { apply Qlt_le_weak. unfold Qdiv. apply Qmult_lt_0_compat.
    - exact (tlS_m_inj_lt 0 1 (ltac:(lia))).
    - apply cp89_qinv_lt0. exact Hd. }
  assert (E : (x / d == x * (1 / d))%Q) by (unfold Qdiv; ring).
  rewrite E. exact (Qmult_le_0_compat x (1 / d) Hx Hdi).
Qed.

(* The gate output stays in the carrier range. *)
Lemma tlS_m_add_ge0 : forall t s : Q, QleT' 0 t -> QleT' 0 s ->
  QleT' 0 (tlS_m_add t s).
Proof.
  intros t s Ht Hs. apply le_imp_qleT.
  apply qleT_imp_le in Ht. apply qleT_imp_le in Hs.
  unfold tlS_m_add.
  assert (Hd : (0 < 1 + t * s)%Q) by (apply tlS_m_den_pos; assumption).
  assert (Hdi : (0 <= 1 / (1 + t * s))%Q).
  { apply Qlt_le_weak. unfold Qdiv. apply Qmult_lt_0_compat.
    - exact (tlS_m_inj_lt 0 1 (ltac:(lia))).
    - apply cp89_qinv_lt0. exact Hd. }
  assert (E : ((t + s) / (1 + t * s) == (t + s) * (1 / (1 + t * s)))%Q)
    by (unfold Qdiv; ring).
  rewrite E.
  apply Qmult_le_0_compat; [ lra | exact Hdi ].
Qed.

Lemma tlS_m_add_lt1 : forall t s : Q,
  QleT' 0 t -> QltT t 1 -> QleT' 0 s -> QltT s 1 ->
  QltT (tlS_m_add t s) 1.
Proof.
  intros t s H0t Ht H0s Hs.
  apply qleT_imp_le in H0t. apply qltT_imp_lt in Ht.
  apply qleT_imp_le in H0s. apply qltT_imp_lt in Hs.
  apply qlt_imp_qltT. unfold tlS_m_add.
  assert (Hd : (0 < 1 + t * s)%Q) by (apply tlS_m_den_pos; assumption).
  assert (Hnum : (t + s < 1 + t * s)%Q).
  { assert (Hp : (0 < (1 - t) * (1 - s))%Q)
      by (apply Qmult_lt_0_compat; lra).
    assert (E : ((1 - t) * (1 - s) == 1 + t * s - (t + s))%Q) by ring.
    rewrite E in Hp.
    pose proof (Qopp_lt_compat 0 (1 + t * s - (t + s)) Hp) as Hsh.
    assert (Er1 : ((- (1 + t * s - (t + s)))%Q
                   == ((t + s) - (1 + t * s))%Q)) by ring.
    rewrite Er1 in Hsh.
    assert (Er2 : ((- 0)%Q == 0%Q)) by ring.
    rewrite Er2 in Hsh.
    apply (proj1 (Qplus_lt_r (t + s) (1 + t * s) (- (1 + t * s)))).
    assert (Er3 : (((- (1 + t * s)) + (t + s))%Q
                   == ((t + s) - (1 + t * s))%Q)) by ring.
    rewrite Er3.
    assert (Er4 : (((- (1 + t * s)) + (1 + t * s))%Q == 0%Q)) by ring.
    rewrite Er4.
    exact Hsh. }
  apply (proj1 (Qmult_lt_r ((t + s) / (1 + t * s)) 1 (1 + t * s) Hd)).
  rewrite Qmult_1_l.
  assert (E2 : ((t + s) / (1 + t * s) * (1 + t * s) == t + s)%Q)
    by (unfold Qdiv; field; intro Hbad; rewrite Hbad in Hd; lra).
  rewrite E2. exact Hnum.
Qed.

Lemma tlS_m_add_comm : forall t s : Q, QleT' 0 t -> QleT' 0 s ->
  QeqT (tlS_m_add t s) (tlS_m_add s t).
Proof.
  intros t s Ht Hs. apply qeq_imp_qeqT. unfold tlS_m_add.
  assert (E1 : ((s + t)%Q == (t + s)%Q)) by ring.
  assert (E2 : ((1 + s * t)%Q == (1 + t * s)%Q)) by ring.
  rewrite E1, E2. reflexivity.
Qed.

Lemma tlS_m_add_unit : forall s : Q, QeqT (tlS_m_add 0 s) s.
Proof.
  intro s. apply qeq_imp_qeqT. unfold tlS_m_add.
  field.
Qed.

(* ==================== 2. the substitution faces ==================== *)

Lemma tlS_m_at1 : QeqT (tlS_at 1) 0.
Proof. apply qeq_imp_qeqT. unfold tlS_at. field. Qed.

Lemma tlS_m_at_ge0 : forall a : Q, QleT' 1 a -> QleT' 0 (tlS_at a).
Proof.
  intros a Ha. apply le_imp_qleT. apply qleT_imp_le in Ha.
  unfold tlS_at.
  assert (Hd : (0 < a + 1)%Q) by lra.
  assert (Hdi : (0 <= 1 / (a + 1))%Q).
  { apply Qlt_le_weak. unfold Qdiv. apply Qmult_lt_0_compat.
    - exact (tlS_m_inj_lt 0 1 (ltac:(lia))).
    - apply cp89_qinv_lt0. exact Hd. }
  assert (E : ((a - 1) / (a + 1) == (a - 1) * (1 / (a + 1)))%Q)
    by (unfold Qdiv; ring).
  rewrite E.
  apply Qmult_le_0_compat; [ lra | exact Hdi ].
Qed.

Lemma tlS_m_at_lt1 : forall a : Q, QleT' 1 a -> QltT (tlS_at a) 1.
Proof.
  intros a Ha. apply qlt_imp_qltT. apply qleT_imp_le in Ha.
  unfold tlS_at.
  assert (Hd : (0 < a + 1)%Q) by lra.
  assert (Hkey : ((a - 1) / (a + 1) * (a + 1) < 1 * (a + 1))%Q).
  { rewrite Qmult_1_l.
    assert (E : ((a - 1) / (a + 1) * (a + 1) == a - 1)%Q)
      by (unfold Qdiv; field; intro Hbad; lra).
    rewrite E. lra. }
  apply (proj1 (Qmult_lt_r ((a - 1) / (a + 1)) 1 (a + 1) Hd)). exact Hkey.
Qed.

(* The multiplicative face: the substitution value of a product equals
   the gate addition of the substitution values. *)
Lemma tlS_m_at_mul : forall a b : Q, QleT' 1 a -> QleT' 1 b ->
  QeqT (tlS_at (a * b)) (tlS_m_add (tlS_at a) (tlS_at b)).
Proof.
  intros a b Ha Hb. apply qleT_imp_le in Ha. apply qleT_imp_le in Hb.
  apply qeq_imp_qeqT. unfold tlS_at, tlS_m_add.
  assert (Hda : (0 < a + 1)%Q) by lra.
  assert (Hdb : (0 < b + 1)%Q) by lra.
  assert (E1 : (1 + (a - 1) / (a + 1) * ((b - 1) / (b + 1))
                == 2 * (a * b + 1) / ((a + 1) * (b + 1)))%Q).
  { field. repeat split; intro Hbad;
      first [ lra
            | pose proof (Qmult_lt_0_compat (a + 1) (b + 1) Hda Hdb) as Hp;
              rewrite Hbad in Hp; lra ].
  }
  assert (E2 : ((a - 1) / (a + 1) + (b - 1) / (b + 1)
                == 2 * (a * b - 1) / ((a + 1) * (b + 1)))%Q).
  { field. repeat split; intro Hbad;
      first [ lra
            | pose proof (Qmult_lt_0_compat (a + 1) (b + 1) Hda Hdb) as Hp;
              rewrite Hbad in Hp; lra ].
  }
  rewrite E1, E2.
  field.
  repeat split; intro Hbad;
    first [ lra
          | (assert (Hab : (1 * 1 <= a * b)%Q)
               by (apply (Qmult_le_compat_nonneg 1 a 1 b);
                     [ split; [ lra | exact Ha ]
                     | split; [ lra | exact Hb ] ]);
             rewrite Qmult_1_l in Hab;
             pose proof (Qplus_le_compat 1 (a * b) 1 1 Hab (Qle_refl 1))
               as Hge;
             rewrite Hbad in Hge; lra)
          | pose proof (Qmult_lt_0_compat (a + 1) (b + 1) Hda Hdb) as Hp;
            rewrite Hbad in Hp; lra ].
Qed.

(* ==================== 3. the step telescope ==================== *)

(* The argument of the elementary step at the integer point n: (n+1)/n. *)
Definition tlS_m_step (n : nat) : Q :=
  inject_Z (Z.of_nat (S n)) / inject_Z (Z.of_nat n).

(* The step argument stays at least one, so its substitution value is
   a valid carrier argument. *)
Lemma tlS_m_step_ge1 : forall n : nat, QleT' 1 (tlS_m_step (S n)).
Proof.
  intro n. apply le_imp_qleT. unfold tlS_m_step.
  set (w := inject_Z (Z.of_nat (S n))) in *.
  set (q := inject_Z (Z.of_nat (S (S n))) / w).
  assert (Hd : (0 < w)%Q) by (unfold w; apply tlS_m_inj_lt0; lia).
  assert (Hge1 : (1 <= w)%Q) by (unfold w; apply tlS_m_inj_le1; lia).
  assert (E : (q * w == w + 1)%Q).
  { unfold q, w.
    replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1)%Z by lia.
    rewrite inject_Z_plus. unfold Qdiv. field.
    intro Hbad. pose proof (tlS_m_inj_lt0 (S n) (ltac:(lia))). lra. }
  apply (proj1 (Qmult_le_r 1 q w Hd)).
  rewrite E, Qmult_1_l. lra.
Qed.

(* The telescoping product of the step arguments. *)
Fixpoint tlS_m_prodK (n : nat) : Q :=
  match n with
  | O => 1
  | S m => tlS_m_prodK m * tlS_m_step (S m)
  end.

(* The product telescopes to the endpoint n + 1. *)
Lemma tlS_m_prodK_form : forall n : nat,
  QeqT (tlS_m_prodK n) (inject_Z (Z.of_nat n) + 1).
Proof.
  induction n as [|n IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT.
    change (tlS_m_prodK (S n)) with (tlS_m_prodK n * tlS_m_step (S n))%Q.
    pose proof (qeqT_imp_qeq _ _ IH) as Hih.
    assert (Hstep : (tlS_m_step (S n) == (inject_Z (Z.of_nat n) + 1 + 1)
                                     / (inject_Z (Z.of_nat n) + 1))%Q).
    { unfold tlS_m_step.
      replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1)%Z by lia.
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
      rewrite ?inject_Z_plus. reflexivity. }
    rewrite Hstep, Hih.
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
    rewrite inject_Z_plus.
    replace (inject_Z 1)%Q with 1%Q by reflexivity.
    field.
    repeat split; intro Hbad; pose proof (tlS_m_inj_ge0 n (ltac:(lia))); lra.
Qed.

(* The gate accumulator over the step substitution values. *)
Fixpoint tlS_m_foldK (n : nat) : Q :=
  match n with
  | O => 0
  | S m => tlS_m_add (tlS_m_foldK m) (tlS_at (tlS_m_step (S m)))
  end.

Lemma tlS_m_foldK_step : forall n : nat,
  QeqT (tlS_m_foldK (S n))
       (tlS_m_add (tlS_m_foldK n) (tlS_at (tlS_m_step (S n)))).
Proof. intro n. apply qeq_imp_qeqT. reflexivity. Qed.

(* The telescope face: the accumulated gate addition equals the
   substitution value of the telescoping product. *)
Lemma tlS_m_telescope : forall n : nat,
  QeqT (tlS_m_foldK n) (tlS_at (tlS_m_prodK n)).
Proof.
  induction n as [|n IH].
  - apply qeq_imp_qeqT. cbn [tlS_m_foldK tlS_m_prodK]. unfold tlS_at. field.
  - apply qeq_imp_qeqT.
    change (tlS_m_foldK (S n))
      with (tlS_m_add (tlS_m_foldK n) (tlS_at (tlS_m_step (S n))))%Q.
    change (tlS_m_prodK (S n)) with (tlS_m_prodK n * tlS_m_step (S n))%Q.
    pose proof (qeqT_imp_qeq _ _ IH) as Hih.
    pose proof (qeqT_imp_qeq _ _ (tlS_m_prodK_form n)) as Hpf.
    assert (Hle1 : QleT' 1 (tlS_m_prodK n)).
    { apply le_imp_qleT. rewrite Hpf.
      pose proof (tlS_m_inj_ge0 n (ltac:(lia))). lra. }
    pose proof (qeqT_imp_qeq _ _
      (tlS_m_at_mul (tlS_m_prodK n) (tlS_m_step (S n))
        Hle1 (tlS_m_step_ge1 n))) as Hmul.
    unfold tlS_m_add, tlS_at, Qdiv.
    unfold tlS_m_add, tlS_at, Qdiv in Hmul, Hih.
    rewrite Hmul.
    rewrite Hih.
    reflexivity.
Qed.

(* The endpoint form of the telescope at the integer point n. *)
Lemma tlS_m_telescope_at : forall n : nat, (1 <= n)%nat ->
  QeqT (tlS_m_foldK n) (tlS_at (inject_Z (Z.of_nat n) + 1)).
Proof.
  intros n Hn.
  apply qeq_imp_qeqT. unfold tlS_at, Qdiv.
  pose proof (qeqT_imp_qeq _ _ (tlS_m_telescope n)) as Ht.
  pose proof (qeqT_imp_qeq _ _ (tlS_m_prodK_form n)) as Hp.
  unfold tlS_at, Qdiv in Ht.
  rewrite Hp in Ht.
  exact Ht.
Qed.

(* ==================== 4. the factorial carrier ==================== *)

(* The gate accumulator over the integer substitution values from two
   on: the factorial carrier of the logarithm sum. *)
Fixpoint tlS_m_fact_fold (n : nat) : Q :=
  match n with
  | O => 0
  | S m => tlS_m_add (tlS_at (inject_Z (Z.of_nat (S m)))) (tlS_m_fact_fold m)
  end.

Lemma tlS_m_fact_fold_step : forall n : nat,
  QeqT (tlS_m_fact_fold (S n))
       (tlS_m_add (tlS_at (inject_Z (Z.of_nat (S n))))
                  (tlS_m_fact_fold n)).
Proof. intro n. apply qeq_imp_qeqT. reflexivity. Qed.

Lemma tlS_m_factN_ge1 : forall n : nat, (1 <= tlS_factN n)%Q.
Proof.
  induction n as [|n IH].
  - change (tlS_factN 0) with 1%Q. lra.
  - change (tlS_factN (S n))
      with (inject_Z (Z.of_nat (S n)) * tlS_factN n)%Q.
    pose proof (tlS_m_inj_le1 (S n) (ltac:(lia))) as Hx.
    assert (H : (1 * 1
                 <= inject_Z (Z.of_nat (S n)) * tlS_factN n)%Q).
    { apply (Qmult_le_compat_nonneg 1 (inject_Z (Z.of_nat (S n))) 1
               (tlS_factN n)).
      - split; [ lra | exact Hx ].
      - split; [ lra | exact IH ]. }
    rewrite Qmult_1_l in H. exact H.
Qed.

(* The factorial face: the accumulated gate addition over the integer
   substitution values from two on equals the substitution value of n!,
   the carrier form of the logarithm sum over the factorial. *)
Lemma tlS_m_at_factN : forall n : nat,
  QeqT (tlS_at (tlS_factN n)) (tlS_m_fact_fold n).
Proof.
  induction n as [|n IH].
  - cbn [tlS_m_fact_fold tlS_factN]. exact tlS_m_at1.
  - apply qeq_imp_qeqT.
    change (tlS_factN (S n))
      with (inject_Z (Z.of_nat (S n)) * tlS_factN n)%Q.
    change (tlS_m_fact_fold (S n))
      with (tlS_m_add (tlS_at (inject_Z (Z.of_nat (S n))))
                      (tlS_m_fact_fold n))%Q.
    pose proof (qeqT_imp_qeq _ _ IH) as Hih.
    assert (Hns : (1 <= S n)%nat) by lia.
    pose proof (le_imp_qleT _ _ (tlS_m_inj_le1 (S n) Hns)) as Hle.
    pose proof (le_imp_qleT _ _ (tlS_m_factN_ge1 n)) as Hle2.
    pose proof (qeqT_imp_qeq _ _
      (tlS_m_at_mul (inject_Z (Z.of_nat (S n))) (tlS_factN n) Hle Hle2)) as Hmul.
    unfold tlS_m_add, tlS_at, Qdiv.
    unfold tlS_m_add, tlS_at, Qdiv in Hmul, Hih.
    rewrite Hmul.
    rewrite <- Hih.
    reflexivity.
Qed.
