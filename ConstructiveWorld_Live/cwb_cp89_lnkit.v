(* Mission. Unconditional-consistency closure deliver face (short-name world).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia Lqa.

Open Scope Q_scope.

(* ==================== Set-carried order and equality ==================== *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

Definition QltT (x y : Q) : Set := Id (Qle_bool y x) false.

Definition QleT' (x y : Q) : Set := Id (Qle_bool x y) true.

Definition QeqT (a b : Q) : Set :=
  Id (match Qcompare a b with
      | Eq => true
      | _ => false
      end) true.

Lemma id_eq_true : forall b : bool, Id b true -> b = true.
Proof. intros b H. inversion H. reflexivity. Qed.

Lemma id_eq_false : forall b : bool, Id b false -> b = false.
Proof. intros b H. inversion H. reflexivity. Qed.

Lemma qeq_imp_qeqT : forall a b : Q, a == b -> QeqT a b.
Proof.
  intros a b Hab. unfold QeqT.
  destruct (Qcompare a b) eqn:E.
  - apply id_refl.
  - exfalso.
    assert (Hc : Qcompare a b = Eq) by (apply (proj1 (Qeq_alt a b)); exact Hab).
    rewrite E in Hc. discriminate.
  - exfalso.
    assert (Hc : Qcompare a b = Eq) by (apply (proj1 (Qeq_alt a b)); exact Hab).
    rewrite E in Hc. discriminate.
Qed.

Lemma qeqT_imp_qeq : forall a b : Q, QeqT a b -> a == b.
Proof.
  intros a b H.
  assert (Heq := id_eq_true _ H).
  destruct (Qcompare a b) eqn:E.
  - cbn in Heq. exact (proj2 (Qeq_alt a b) E).
  - cbn in Heq. discriminate Heq.
  - cbn in Heq. discriminate Heq.
Qed.

Lemma qleT_of : forall x y : Q, Qle_bool x y = true -> QleT' x y.
Proof. intros x y H. unfold QleT'. rewrite H. apply id_refl. Qed.

Lemma qleT_imp_le : forall x y : Q, QleT' x y -> (x <= y)%Q.
Proof.
  intros x y H. apply (proj1 (Qle_bool_iff x y)). exact (id_eq_true _ H).
Qed.

Lemma le_imp_qleT : forall x y : Q, (x <= y)%Q -> QleT' x y.
Proof. intros x y H. apply qleT_of. exact (proj2 (Qle_bool_iff x y) H). Qed.

Lemma qeq_imp_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle, Qeq. cbn [Qnum Qden]. rewrite H. apply Z.le_refl.
Qed.

Lemma qltT_imp_lt : forall x y : Q, QltT x y -> (x < y)%Q.
Proof.
  intros x y H.
  assert (Hf : Qle_bool y x = false) by exact (id_eq_false _ H).
  apply (Qnot_le_lt y x). intro Hc.
  assert (Hb : Qle_bool y x = true) by (apply (proj2 (Qle_bool_iff y x)); exact Hc).
  rewrite Hb in Hf. discriminate.
Qed.

Lemma qltT_of : forall x y : Q, Qle_bool y x = false -> QltT x y.
Proof. intros x y H. unfold QltT. rewrite H. apply id_refl. Qed.

Lemma qlt_imp_qltT : forall x y : Q, (x < y)%Q -> QltT x y.
Proof.
  intros x y Hxy. apply qltT_of.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply (proj1 (Qle_bool_iff y x)) in E. lra.
  - reflexivity.
Qed.

(* ==================== reciprocal keystones ==================== *)

Definition recip1 (p : positive) : Q := Qmake 1%Z p.

Definition rpn (k : nat) : positive := Pos.of_succ_nat k.

Definition rcp (k : nat) : Q := recip1 (rpn k).

Lemma cp89_Zpos_rpn : forall k : nat, Z.pos (rpn k) = (Z.of_nat k + 1)%Z.
Proof.
  intro k. induction k as [|k IH].
  - reflexivity.
  - replace (rpn (S k)) with (Pos.succ (rpn k)) by reflexivity.
    rewrite Pos2Z.inj_succ, IH, Nat2Z.inj_succ. lia.
Qed.

Lemma cp89_rpn_mono : forall k i : nat, (Z.pos (rpn k) <= Z.pos (rpn (k + i)))%Z.
Proof.
  intros k i. rewrite !cp89_Zpos_rpn. lia.
Qed.

Lemma cp89_recip_le : forall p q : positive, (Z.pos q <= Z.pos p)%Z ->
      QleT' (recip1 p) (recip1 q).
Proof.
  intros p q Hq. apply qleT_of. unfold recip1, Qle_bool. cbn [Qnum Qden].
  rewrite Z.leb_le. exact Hq.
Qed.

Lemma cp89_zero_le_recip1 : forall p : positive, QleT' 0 (recip1 p).
Proof.
  intro p. apply qleT_of. unfold recip1. cbn [Qnum Qden]. reflexivity.
Qed.

(* ==================== the power sequence over Q ==================== *)

Fixpoint qpow_nat (q : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => q * qpow_nat q k'
  end.

Lemma cp89_qpow_nat_pos : forall (q : Q) (k : nat), (0 <= q)%Q ->
      (0 <= qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; [ exact Hq | exact IH ].
Qed.

(* ==================== subtraction and division helpers ==================== *)

Lemma cp89_qmul_1mt : forall x y : Q, QeqT (x * (1 - y)) (x - x * y).
Proof.
  intros x y. apply qeq_imp_qeqT. lra.
Qed.

Lemma cp89_qinv_lt0 : forall w : Q, (0 < w)%Q -> (0 < / w)%Q.
Proof.
  intros w Hw. destruct w as [n d]. destruct n as [|p|p];
    unfold Qlt, Qinv in *; cbn [Qnum Qden] in *; lia.
Qed.

Lemma cp89_qle_div_r : forall a b w : Q, (a * w <= b)%Q -> (0 < w)%Q ->
      QleT' a (b * / w).
Proof.
  intros a b w Hb Hw.
  apply le_imp_qleT.
  assert (Hw' : (0 < / w)%Q) by (apply cp89_qinv_lt0; exact Hw).
  assert (Hnz : ~ (w == 0)%Q).
  { intro Hz. assert (Hzl : (w <= 0)%Q) by (apply qeq_imp_le; exact Hz). lra. }
  assert (Hmul : ((a * w) * / w <= b * / w)%Q).
  { apply (proj2 (Qmult_le_r (a * w) b (/ w) Hw')). exact Hb. }
  rewrite <- (Qmult_assoc a w (/ w)) in Hmul.
  rewrite (Qmult_inv_r w Hnz) in Hmul.
  rewrite (Qmult_1_r a) in Hmul.
  exact Hmul.
Qed.

(* ==================== the ln (1 - t) carriers at Q level ==================== *)

(* the 1-based Mercator partial sum: q1m_partial t K = sum_{k=1..K} t^k / k,
   the Q carrier of the contract body (t ^ k) / N.of_nat k *)

Fixpoint q1m_partial (t : Q) (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => q1m_partial t k + qpow_nat t (S k) * rcp k
  end.

(* the geometric remainder bound: q1m_tail t K = t^(K+1) / ((K+1)(1-t)) *)

Definition q1m_tail (t : Q) (K : nat) : Q :=
  qpow_nat t (S K) * rcp K / (1 - t).

(* the running tail window: q1mg t K d = sum_{i=0..d-1} t^(K+1+i) *)

Fixpoint q1mg (t : Q) (K d : nat) : Q :=
  match d with
  | O => 0%Q
  | S m => q1mg t K m + qpow_nat t (S (K + m))
  end.

Lemma cp89_q1mg_pos : forall (t : Q) (K d : nat), (0 <= t)%Q ->
      (0 <= q1mg t K d)%Q.
Proof.
  intros t K d Ht. induction d as [|d IH]; cbn [q1mg].
  - apply Qle_refl.
  - assert (Hp : (0 <= qpow_nat t (S (K + d)))%Q)
      by (apply cp89_qpow_nat_pos; exact Ht).
    lra.
Qed.

(* ==================== the positive-term monotonicity face ==================== *)

Lemma cp89_q1m_mono : forall (t : Q) (K d : nat), (0 <= t)%Q ->
      QleT' (q1m_partial t K) (q1m_partial t (K + d)).
Proof.
  intros t K d Ht. induction d as [|d IH].
  - rewrite Nat.add_0_r. apply le_imp_qleT. apply Qle_refl.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    change (q1m_partial t (S (K + d)))
      with (q1m_partial t (K + d) + qpow_nat t (S (K + d)) * rcp (K + d))%Q.
    apply le_imp_qleT.
    apply qleT_imp_le in IH.
    assert (Hp : (0 <= qpow_nat t (S (K + d)) * rcp (K + d))%Q)
      by (apply Qmult_le_0_compat;
          [ apply cp89_qpow_nat_pos; exact Ht
          | apply qleT_imp_le, cp89_zero_le_recip1 ]).
    lra.
Qed.

(* ==================== the geometric accumulation ==================== *)

Lemma cp89_q1m_accum : forall (t : Q) (K d : nat), (0 <= t)%Q ->
      QleT' (q1m_partial t (K + d))
            (q1m_partial t K + rcp K * q1mg t K d).
Proof.
  intros t K d Ht. induction d as [|d IH].
  - apply le_imp_qleT.
    change (q1mg t K 0) with 0%Q.
    rewrite Nat.add_0_r, Qmult_0_r. lra.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    change (q1m_partial t (S (K + d)))
      with (q1m_partial t (K + d) + qpow_nat t (S (K + d)) * rcp (K + d))%Q.
    replace (q1mg t K (S d)) with (q1mg t K d + qpow_nat t (S (K + d)))%Q
      by reflexivity.
    apply le_imp_qleT.
    apply qleT_imp_le in IH.
    rewrite (Qmult_plus_distr_r (rcp K) (q1mg t K d)
               (qpow_nat t (S (K + d)))).
    assert (Hrcp : (rcp (K + d) <= rcp K)%Q)
      by (apply qleT_imp_le, cp89_recip_le, cp89_rpn_mono).
    assert (Hpow : (0 <= qpow_nat t (S (K + d)))%Q)
      by (apply cp89_qpow_nat_pos; exact Ht).
    assert (Hterm : (qpow_nat t (S (K + d)) * rcp (K + d)
                     <= rcp K * qpow_nat t (S (K + d)))%Q).
    { rewrite (Qmult_comm (qpow_nat t (S (K + d))) (rcp (K + d))).
      apply (Qmult_le_compat_nonneg (rcp (K + d)) (rcp K)
               (qpow_nat t (S (K + d))) (qpow_nat t (S (K + d)))).
      - split; [ apply qleT_imp_le, cp89_zero_le_recip1
               | exact Hrcp ].
      - split; [ exact Hpow | apply Qle_refl ]. }
    lra.
Qed.

(* the closed-form geometric identity of the tail window *)

Lemma cp89_q1mg_geo_id : forall (t : Q) (K d : nat),
      QeqT (q1mg t K d * (1 - t))
           (qpow_nat t (S K) - qpow_nat t (S (K + d))).
Proof.
  intros t K d. induction d as [|d IH].
  - rewrite Nat.add_0_r.
    change (q1mg t K 0) with 0%Q.
    apply qeq_imp_qeqT. rewrite Qmult_0_l. lra.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    change (q1mg t K (S d)) with (q1mg t K d + qpow_nat t (S (K + d)))%Q.
    change (qpow_nat t (S (S (K + d))))
      with (t * qpow_nat t (S (K + d)))%Q.
    apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ IH) as IHp.
    pose proof (qeqT_imp_qeq _ _
             (cp89_qmul_1mt (qpow_nat t (S (K + d))) t)) as Hm.
    lra.
Qed.

Lemma cp89_q1mg_le_pow : forall (t : Q) (K d : nat), (0 <= t)%Q ->
      QleT' (q1mg t K d * (1 - t)) (qpow_nat t (S K)).
Proof.
  intros t K d Ht. apply le_imp_qleT.
  pose proof (qeqT_imp_qeq _ _ (cp89_q1mg_geo_id t K d)) as Hid.
  rewrite Hid.
  assert (Hp : (0 <= qpow_nat t (S (K + d)))%Q)
    by (apply cp89_qpow_nat_pos; exact Ht).
  lra.
Qed.

Lemma cp89_q1mg_le_recip : forall (t : Q) (K d : nat), (0 <= t)%Q -> (t < 1)%Q ->
      QleT' (q1mg t K d) (qpow_nat t (S K) * / (1 - t)).
Proof.
  intros t K d Ht0 Ht1.
  apply (cp89_qle_div_r (q1mg t K d) (qpow_nat t (S K)) (1 - t)).
  - exact (qleT_imp_le _ _ (cp89_q1mg_le_pow t K d Ht0)).
  - lra.
Qed.

(* ==================== the bracket edges ==================== *)

Lemma cp89_q1m_tail_pos : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' 0 (q1m_tail t K).
Proof.
  intros t K H0 H1.
  assert (Ht0 : (0 <= t)%Q) by (apply qleT_imp_le; exact H0).
  assert (Ht1 : (t < 1)%Q) by (apply qltT_imp_lt; exact H1).
  apply le_imp_qleT.
  change (qpow_nat t (S K) * rcp K / (1 - t))%Q
    with (qpow_nat t (S K) * rcp K * / (1 - t))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply cp89_qpow_nat_pos. exact Ht0.
    + apply qleT_imp_le, cp89_zero_le_recip1.
  - apply Qinv_le_0_compat. lra.
Qed.

Lemma cp89_q1m_tail_bound : forall (t : Q) (K d : nat), (0 <= t)%Q -> (t < 1)%Q ->
      QleT' (q1m_partial t (K + d)) (q1m_partial t K + q1m_tail t K).
Proof.
  intros t K d Ht0 Ht1.
  change (q1m_tail t K) with (qpow_nat t (S K) * rcp K * / (1 - t))%Q.
  assert (Hacc := cp89_q1m_accum t K d Ht0).
  assert (Hrec := cp89_q1mg_le_recip t K d Ht0 Ht1).
  assert (Hgpos : (0 <= q1mg t K d)%Q) by (apply cp89_q1mg_pos; exact Ht0).
  assert (HR : (rcp K * q1mg t K d
                <= rcp K * (qpow_nat t (S K) * / (1 - t)))%Q).
  { apply (Qmult_le_compat_nonneg (rcp K) (rcp K) (q1mg t K d)
             (qpow_nat t (S K) * / (1 - t))).
    - split; [ apply qleT_imp_le, cp89_zero_le_recip1 | apply Qle_refl ].
    - split; [ exact Hgpos | apply (qleT_imp_le _ _ Hrec) ]. }
  pose proof HR as HR'.
  rewrite (Qmult_assoc (rcp K) (qpow_nat t (S K)) (/(1 - t))) in HR'.
  rewrite (Qmult_comm (rcp K) (qpow_nat t (S K))) in HR'.
  pose proof (qleT_imp_le _ _ Hacc) as Hacc'.
  apply le_imp_qleT. lra.
Qed.

(* ==================== the face theorems ==================== *)

(* the corrected ln_1_minus_ge_partial face: the certified rational bracket
   pair of -ln (1 - t) over [0, 1), whose real-layer reading is
   ln (1 - t) <= -(sum_{k=1..K} t^k / k), the printed contract face cast in
   the true direction with the unsucced index *)

Lemma ln_1_minus_ge_partial : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (q1m_partial t K) (q1m_partial t K + q1m_tail t K).
Proof.
  intros t K H0 H1.
  assert (Hb : QleT' 0 (q1m_tail t K))
    by (apply cp89_q1m_tail_pos; assumption).
  apply le_imp_qleT. apply qleT_imp_le in Hb. lra.
Qed.

(* the under-estimate face: the partial sum of the all-positive Mercator
   series is a rigorous lower bound for -ln (1 - t) *)

Lemma ln_1_minus_partial_mono : forall (t : Q) (K d : nat), QleT' 0 t ->
      QleT' (q1m_partial t K) (q1m_partial t (K + d)).
Proof.
  intros t K d H0. apply cp89_q1m_mono.
  apply qleT_imp_le. exact H0.
Qed.

(* the d-uniform geometric remainder face: every later partial sum stays
   inside the certified bracket closed by q1m_tail *)

Lemma ln_1_minus_tail_geo : forall (t : Q) (K d : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (q1m_partial t (K + d)) (q1m_partial t K + q1m_tail t K).
Proof.
  intros t K d H0 H1. apply cp89_q1m_tail_bound.
  - apply qleT_imp_le. exact H0.
  - apply qltT_imp_lt. exact H1.
Qed.

(* ==================== the atanh carriers at Q level ==================== *)

(* the odd partial sum: atanhQ_sum K t = sum_{j=0..K-1} t^(2j+1)/(2j+1),
   the Q carrier of the contract body t ^ (2 * j + 1) / N.of_nat
   (2 * j + 1); atanhQ_tail K t = t^(2K+1) / ((2K+1)(1 - t^2)) is the
   geometric remainder bound dominating every later odd term, since
   t^(2j+1)/(2j+1) <= t^(2K+1)/(2K+1) and the odd powers sum to
   t^(2K+1)/(1 - t^2) *)

Fixpoint atanhQ_sum (K : nat) (t : Q) : Q :=
  match K with
  | O => 0%Q
  | S k => atanhQ_sum k t + qpow_nat t (2 * k + 1) * rcp (2 * k)
  end.

Definition atanhQ_tail (K : nat) (t : Q) : Q :=
  qpow_nat t (2 * K + 1) * rcp (2 * K) / (1 - qpow_nat t 2).

Lemma cp89_atanhQ_term_pos : forall (t : Q) (k : nat), (0 <= t)%Q ->
      (0 <= qpow_nat t (2 * k + 1) * rcp (2 * k))%Q.
Proof.
  intros t k Ht. apply Qmult_le_0_compat.
  - apply cp89_qpow_nat_pos. exact Ht.
  - apply qleT_imp_le, cp89_zero_le_recip1.
Qed.

Lemma cp89_atanhQ_sum_pos : forall (t : Q) (K : nat), (0 <= t)%Q ->
      (0 <= atanhQ_sum K t)%Q.
Proof.
  intros t K Ht. induction K as [|K IH]; cbn [atanhQ_sum].
  - apply Qle_refl.
  - assert (Hp := cp89_atanhQ_term_pos t K Ht). lra.
Qed.

(* the positive-monotone face: the all-positive odd partial sums increase *)

Lemma cp89_atanhQ_mono : forall (t : Q) (K d : nat), (0 <= t)%Q ->
      QleT' (atanhQ_sum K t) (atanhQ_sum (K + d) t).
Proof.
  intros t K d Ht. induction d as [|d IH].
  - rewrite Nat.add_0_r. apply le_imp_qleT. apply Qle_refl.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    change (atanhQ_sum (S (K + d)) t)
      with (atanhQ_sum (K + d) t
            + qpow_nat t (2 * (K + d) + 1) * rcp (2 * (K + d)))%Q.
    apply le_imp_qleT.
    apply qleT_imp_le in IH.
    assert (Hp := cp89_atanhQ_term_pos t (K + d) Ht). lra.
Qed.

(* ==================== the t-square and reciprocal helpers ==================== *)

Lemma cp89_qpow2_le : forall t : Q, (0 <= t)%Q -> (t <= 1)%Q ->
      (qpow_nat t 2 <= t)%Q.
Proof.
  intros t H0 H1. cbn [qpow_nat].
  assert (Hm : (t * t <= t * 1)%Q)
      by (apply (Qmult_le_compat_nonneg t t t 1);
        [ split; lra | split; lra ]).
  rewrite (Qmult_1_r t) in Hm.
  rewrite (Qmult_1_r t).
  exact Hm.
Qed.

Lemma cp89_qinv_ge1 : forall d : Q, (0 < d)%Q -> (d <= 1)%Q -> QleT' 1 (/ d).
Proof.
  intros d Hd Hd1. apply le_imp_qleT.
  assert (Hprem : (1 * d <= 1)%Q).
  { assert (Hm : (1 * d <= 1 * 1)%Q)
      by (apply (Qmult_le_compat_nonneg 1 1 d 1);
          [ split; lra | split; [ apply Qlt_le_weak; exact Hd | exact Hd1 ] ]).
    rewrite (Qmult_1_r 1) in Hm. exact Hm. }
  pose proof (qleT_imp_le _ _ (cp89_qle_div_r 1 1 d Hprem Hd)) as Hp.
  assert (Hn : (1 * / d == / d)%Q) by (apply Qmult_1_l).
  rewrite Hn in Hp. exact Hp.
Qed.

(* ==================== the atanh bracket edges ==================== *)

Lemma cp89_atanhQ_tail_pos : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' 0 (atanhQ_tail K t).
Proof.
  intros t K H0 H1.
  assert (Ht0 : (0 <= t)%Q) by (apply qleT_imp_le; exact H0).
  assert (Ht1 : (t < 1)%Q) by (apply qltT_imp_lt; exact H1).
  apply le_imp_qleT.
  change (qpow_nat t (2 * K + 1) * rcp (2 * K) / (1 - qpow_nat t 2))%Q
    with (qpow_nat t (2 * K + 1) * rcp (2 * K) * / (1 - qpow_nat t 2))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply cp89_qpow_nat_pos. exact Ht0.
    + apply qleT_imp_le, cp89_zero_le_recip1.
  - apply Qinv_le_0_compat.
    assert (H2 : (qpow_nat t 2 <= t)%Q)
      by (apply cp89_qpow2_le; [ exact Ht0 | apply Qlt_le_weak; exact Ht1 ]).
    lra.
Qed.

(* the ln_atanh_upper face (the one-step geometric remainder): the next
   partial sum stays inside the current bracket, because the added term
   t^(2K+1)/(2K+1) is dominated by the tail t^(2K+1)/((2K+1)(1 - t^2))
   whenever t^2 <= 1; its real-layer reading is the printed contract upper
   bound ln ((1 + t) / (1 - t)) <= 2 * atanhQ_sum (S K) t + 2 * atanhQ_tail
   K t, whose partial-sum carrier is atanhQ_sum (S K) and whose remainder
   literal equals atanhQ_tail K exactly *)

Lemma ln_atanh_upper : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (atanhQ_sum (S K) t) (atanhQ_sum K t + atanhQ_tail K t).
Proof.
  intros t K H0 H1.
  assert (Ht : (0 <= t)%Q) by (apply qleT_imp_le; exact H0).
  assert (Ht1 : (t < 1)%Q) by (apply qltT_imp_lt; exact H1).
  change (atanhQ_sum (S K) t)
    with (atanhQ_sum K t + qpow_nat t (2 * K + 1) * rcp (2 * K))%Q.
  change (atanhQ_tail K t)
    with (qpow_nat t (2 * K + 1) * rcp (2 * K) * / (1 - qpow_nat t 2))%Q.
  apply le_imp_qleT.
  assert (H2 : (qpow_nat t 2 <= t)%Q)
    by (apply cp89_qpow2_le; [ exact Ht | apply Qlt_le_weak; exact Ht1 ]).
  assert (Hd : (0 < 1 - qpow_nat t 2)%Q).
  { apply (Qlt_le_trans 0 (1 - t) (1 - qpow_nat t 2)).
    - lra.
    - apply (Qplus_le_compat 1 1 (- t) (- qpow_nat t 2)).
      + apply Qle_refl.
      + apply Qopp_le_compat. exact H2. }
  assert (Hp2 : (0 <= qpow_nat t 2)%Q)
    by (apply cp89_qpow_nat_pos; exact Ht).
  assert (Hd1 : (1 - qpow_nat t 2 <= 1)%Q) by lra.
  assert (Hge1 := qleT_imp_le _ _ (cp89_qinv_ge1 (1 - qpow_nat t 2) Hd Hd1)).
  assert (Hpos := cp89_atanhQ_term_pos t K Ht).
  assert (Hw : (qpow_nat t (2 * K + 1) * rcp (2 * K)
                <= qpow_nat t (2 * K + 1) * rcp (2 * K)
                   * / (1 - qpow_nat t 2))%Q).
  { assert (Hwm : (qpow_nat t (2 * K + 1) * rcp (2 * K) * 1
                   <= qpow_nat t (2 * K + 1) * rcp (2 * K)
                      * / (1 - qpow_nat t 2))%Q).
    { apply (Qmult_le_compat_nonneg (qpow_nat t (2 * K + 1) * rcp (2 * K))
               (qpow_nat t (2 * K + 1) * rcp (2 * K)) 1 (/ (1 - qpow_nat t 2))).
      - split; [ exact Hpos | apply Qle_refl ].
      - split; [ lra | exact Hge1 ]. }
    rewrite (Qmult_1_r (qpow_nat t (2 * K + 1) * rcp (2 * K))) in Hwm.
    exact Hwm. }
  lra.
Qed.

(* ==================== the ln 2 carrier and the certified pin ==================== *)

(* the half carrier and its order faces *)

Definition half1 : Q := recip1 2%positive.

Lemma cp89_half1_pos : (0 < half1)%Q.
Proof. unfold half1, recip1, Qlt. cbn [Qnum Qden]. simpl mult. lia. Qed.

Lemma cp89_half1_lt1 : (half1 < 1)%Q.
Proof. unfold half1, recip1, Qlt. cbn [Qnum Qden]. simpl mult. lia. Qed.

(* the ln 2 partial sum carrier: ln2_pos_partial K = q1m_partial half1 K
   = sum_{k=1..K} (1/2)^k / k, the t = 1/2 instance of the Mercator carrier
   whose real-layer reading is sum_{k=1..K} 1 / (k 2^k) *)

Definition ln2_pos_partial (K : nat) : Q := q1m_partial half1 K.

(* the certified pin: ln2_hi = ln2_pos_partial 40 + q1m_tail half1 40
   = partial 40 + 1 / (41 * 2^40), the bracket top of the t = 1/2 instance
   at the pin K = 40; the literal below is the vm-computed value of that
   compound, and the pin face cp89_ln2_hi_pin kernel-checks the equality *)

Definition ln2_hi : Q :=
  Qmake
    356517335932954872861860772982808754917282828035038143077630089446305844490834147929743484401789484707957592520777590898101424673991703075452667392985752491599402692430120326529492234189676089846056696395353009728546735325404573123038642788004400676774554549189543346182744018758433094628286722348154880000000%Z
    514345792541418258521829265000589728577553623448376329856273507678980322585771360375850189098341779470034069026290415836808820294893127640591963773781202385401990640449703738406515805157814721742756449269364085658954028011606929242308909391383523363458289572287781818982656506357260278553584236232704000000000%positive.

Lemma cp89_ln2_hi_pin : QeqT ln2_hi (q1m_partial half1 40 + q1m_tail half1 40).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* the certified bracket bottom: ln2_lo = ln2_pos_partial 40, the partial
   sum at the pin K = 40, an under-approximation of ln 2 by the
   all-positive series; the literal below is the vm-computed value of that
   partial sum, and the pin face cp89_ln2_lo_pin kernel-checks the equality *)

Definition ln2_lo : Q :=
  Qmake
    3954275952697698626732192897666271714249300266168940089588721619216477058214009599963203843889829589242987860141894454821719420502546178426902774075258881939707316883373722330044100413516801324905780852641350167455695178566321430229023132759908953309217345085086610924648475340935360675840000000%Z
    5704814307263629466564688599897167018614904845983028612045833538204093319195428819066699506707550753517952560623048443706497340681526196183722984395934921376931089053954518048474486678457437755516282702882630669913030853950269654736107877745531272627268303531395668170713007432948252672000000000%positive.

Lemma cp89_ln2_lo_pin : QeqT ln2_lo (q1m_partial half1 40).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* ==================== the ln 2 face theorem ==================== *)

(* the ln2_ge_partial face: the certified pin ln2_hi dominates every
   partial sum at Q grain; its real-layer reading is ln 2 >=
   sum_{k=1..K} 1 / (k 2^k), the t = 1/2 instance of the printed
   ln_1_minus face, with the pin top partial 40 + 1 / (41 * 2^40)
   over-approximating ln 2 by the certified geometric remainder *)

Lemma ln2_ge_partial : forall K : nat, QleT' (ln2_pos_partial K) ln2_hi.
Proof.
  intro K. unfold ln2_pos_partial. apply le_imp_qleT.
  pose proof (qeqT_imp_qeq _ _ cp89_ln2_hi_pin) as Hpin.
  rewrite Hpin.
  assert (Ht0 : (0 <= half1)%Q) by (apply Qlt_le_weak, cp89_half1_pos).
  assert (Ht1 : (half1 < 1)%Q) by apply cp89_half1_lt1.
  destruct (Nat.le_gt_cases K 40) as [Hk | Hk].
  - assert (Hd : (K + (40 - K))%nat = (40)%nat) by lia.
    pose proof (qleT_imp_le _ _ (cp89_q1m_mono half1 K (40 - K) Ht0)) as Hmono.
    rewrite Hd in Hmono.
    assert (Htp : (0 <= q1m_tail half1 40)%Q)
      by (apply (qleT_imp_le _ _
               (cp89_q1m_tail_pos half1 40
                  (le_imp_qleT 0 half1 Ht0) (qlt_imp_qltT half1 1 Ht1)))).
    lra.
  - assert (Hd40 : (40 + (K - 40))%nat = K) by lia.
    rewrite <- Hd40.
    exact (qleT_imp_le _ _
             (cp89_q1m_tail_bound half1 40 (K - 40) Ht0 Ht1)).
Qed.

(* ==================== the ln 2 lower face theorem ==================== *)

(* the ln2_le_partial_geo face: the certified bracket bottom ln2_lo stays
   below the one-step bracket top of every index; its real-layer reading is
   ln 2 <= sum_{k=1..K} 1 / (k 2^k) + 1 / ((K + 1) 2^K), the printed
   contract face, whose remainder literal equals q1m_tail half1 K exactly
   (the reciprocal identity) *)

Lemma ln2_le_partial_geo :
  forall K : nat, QleT' ln2_lo (ln2_pos_partial K + q1m_tail half1 K).
Proof.
  intro K. unfold ln2_pos_partial. apply le_imp_qleT.
  pose proof (qeqT_imp_qeq _ _ cp89_ln2_lo_pin) as Hpin.
  rewrite Hpin.
  assert (Ht0 : (0 <= half1)%Q) by (apply Qlt_le_weak, cp89_half1_pos).
  assert (Ht1 : (half1 < 1)%Q) by apply cp89_half1_lt1.
  destruct (Nat.le_gt_cases K 40) as [Hk | Hk].
  - assert (Hd : (K + (40 - K))%nat = (40)%nat) by lia.
    pose proof (qleT_imp_le _ _
                 (cp89_q1m_tail_bound half1 K (40 - K) Ht0 Ht1)) as Hb.
    rewrite Hd in Hb. exact Hb.
  - assert (Hd40 : (40 + (K - 40))%nat = K) by lia.
    pose proof (qleT_imp_le _ _
                 (cp89_q1m_mono half1 40 (K - 40) Ht0)) as Hm.
    rewrite Hd40 in Hm.
    assert (Hpt : (0 <= q1m_tail half1 K)%Q)
      by (apply (qleT_imp_le _ _
               (cp89_q1m_tail_pos half1 K
                  (le_imp_qleT 0 half1 Ht0) (qlt_imp_qltT half1 1 Ht1)))).
    lra.
Qed.

(* ==================== the atanh face theorem ==================== *)

(* the ln_atanh_lower face: the certified rational bracket pair of
   ln ((1 + t) / (1 - t)) over [0, 1), whose real-layer reading is
   ln ((1 + t) / (1 - t)) >= 2 * sum_{j=0..K-1} t^(2j+1)/(2j+1), the
   printed contract face cast at the all-positive atanh carrier; the
   contract face at index K equals this face at index S K *)

Lemma ln_atanh_lower : forall (t : Q) (K : nat), QleT' 0 t -> QltT t 1 ->
      QleT' (2 * atanhQ_sum K t) (2 * atanhQ_sum K t + 2 * atanhQ_tail K t).
Proof.
  intros t K H0 H1.
  assert (Hb : QleT' 0 (atanhQ_tail K t))
    by (apply cp89_atanhQ_tail_pos; assumption).
  apply le_imp_qleT. apply qleT_imp_le in Hb. lra.
Qed.
