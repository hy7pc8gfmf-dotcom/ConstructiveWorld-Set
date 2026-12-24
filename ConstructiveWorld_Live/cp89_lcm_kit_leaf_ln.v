(* Mission. cp89 supply face.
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
From Stdlib Require Import List.
Require Import cp89_lcm_kit_leaf_lcm.

Open Scope Q_scope.

(* ==================== Set-carried Q order and equality ==================== *)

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

Lemma qeq_imp_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle, Qeq. cbn [Qnum Qden]. rewrite H. apply Z.le_refl.
Qed.

Lemma le_imp_qleT : forall x y : Q, (x <= y)%Q -> QleT' x y.
Proof. intros x y H. apply qleT_of. exact (proj2 (Qle_bool_iff x y) H). Qed.

Lemma qltT_of : forall x y : Q, Qle_bool y x = false -> QltT x y.
Proof. intros x y H. unfold QltT. rewrite H. apply id_refl. Qed.

Lemma qltT_imp_lt : forall x y : Q, QltT x y -> (x < y)%Q.
Proof.
  intros x y H.
  assert (Hf : Qle_bool y x = false) by exact (id_eq_false _ H).
  apply (Qnot_le_lt y x). intro Hc.
  assert (Hb : Qle_bool y x = true) by (apply (proj2 (Qle_bool_iff y x)); exact Hc).
  rewrite Hb in Hf. discriminate.
Qed.

Lemma qlt_imp_qltT : forall x y : Q, (x < y)%Q -> QltT x y.
Proof.
  intros x y Hxy. apply qltT_of.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply (proj1 (Qle_bool_iff y x)) in E. lra.
  - reflexivity.
Qed.

(* ==================== N-level Q transfer kit ==================== *)

Definition QofNN (a b : N) : Q :=
  Qmake (Z.of_N a) (match b with N0 => 1%positive | Npos p => p end).

Definition cp89_QrecipN (y : N) : Q :=
  Qmake (Zpos 1%positive) (match y with N0 => 1%positive | Npos p => p end).

Lemma cp89_QrecipN_pos : forall y : N, (0 < y)%N -> (0 <= cp89_QrecipN y)%Q.
Proof.
  intros y Hy. destruct y as [|p].
  - exfalso. lia.
  - unfold cp89_QrecipN, Qle. cbn [Qnum Qden]. simpl mult. lia.
Qed.

(* positive-reciprocal keystones over literal numerators *)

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

Lemma cp89_recip_le_prop : forall p q : positive, (Z.pos q <= Z.pos p)%Z ->
      (recip1 p <= recip1 q)%Q.
Proof.
  intros p q Hq. unfold recip1, Qle. cbn [Qnum Qden]. lia.
Qed.

Lemma cp89_recip_le : forall p q : positive, (Z.pos q <= Z.pos p)%Z ->
      QleT' (recip1 p) (recip1 q).
Proof.
  intros p q Hq. apply qleT_of. unfold recip1, Qle_bool. cbn [Qnum Qden].
  rewrite Z.leb_le. exact Hq.
Qed.

Lemma cp89_recip_lt_prop : forall p q : positive, (Z.pos q < Z.pos p)%Z ->
      (recip1 p < recip1 q)%Q.
Proof.
  intros p q Hlt. unfold recip1, Qlt. cbn [Qnum Qden]. lia.
Qed.

Lemma cp89_recip_lt : forall p q : positive, (Z.pos q < Z.pos p)%Z ->
      QltT (recip1 p) (recip1 q).
Proof.
  intros p q Hlt. apply qltT_of. unfold recip1, Qle_bool. cbn [Qnum Qden].
  destruct (Z.leb (Z.pos p) (Z.pos q)) eqn:E.
  - exfalso. apply Z.leb_le in E. lia.
  - rewrite !Z.mul_1_l. exact E.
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

Definition half1 : Q := recip1 2%positive.

Lemma cp89_half1_pos : (0 < half1)%Q.
Proof.
  unfold half1, recip1, Qlt. cbn [Qnum Qden]. simpl mult. lia.
Qed.

Lemma cp89_qpow_nat_pos : forall (q : Q) (k : nat), (0 <= q)%Q ->
      (0 <= qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

Lemma cp89_qpow_nat_gt0 : forall (q : Q) (k : nat), (0 < q)%Q ->
      (0 < qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [qpow_nat].
  - lra.
  - apply Qmult_lt_0_compat; assumption.
Qed.

Lemma cp89_qpow_nat_le1 : forall (q : Q) (k : nat), (0 <= q)%Q -> (q <= 1)%Q ->
      (qpow_nat q k <= 1)%Q.
Proof.
  intros q k H0 H1. induction k as [|k IH]; cbn [qpow_nat].
  - lra.
  - assert (Hp : (0 <= qpow_nat q k)%Q) by (apply cp89_qpow_nat_pos; exact H0).
    change (q * qpow_nat q k <= 1 * 1)%Q.
    apply Qmult_le_compat_nonneg; [ split; lra | split; lra ].
Qed.

Lemma cp89_half_step : forall k : nat,
      (qpow_nat half1 (S k) * 2 == qpow_nat half1 k)%Q.
Proof. intro k. cbn [qpow_nat]. unfold half1, recip1. lra. Qed.

(* ==================== sum encodings over Q ==================== *)

Fixpoint sumf (f : nat -> Q) (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => sumf f k + f (Nat.succ k)
  end.

Fixpoint sumf0 (f : nat -> Q) (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => f k + sumf0 f k
  end.

(* ==================== atanh partial sums and tails at Q level ==================== *)

Fixpoint atanhQ_sum (K : nat) (t : Q) : Q :=
  match K with
  | O => 0%Q
  | S k =>
      atanhQ_sum k t
      + qpow_nat t (2 * k + 1) * cp89_QrecipN (N.of_nat (2 * k + 1))
  end.

Definition atanhQ_tail (K : nat) (t : Q) : Q :=
  qpow_nat t (2 * K + 1) * cp89_QrecipN (N.of_nat (2 * K + 1))
  / (1 - qpow_nat t 2).

(* ==================== the ln 2 partial sum and the 1 - t series ==================== *)

Fixpoint ln2_pos_partial (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => ln2_pos_partial k + qpow_nat half1 (S k) * rcp k
  end.

Fixpoint q1m_partial (t : Q) (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => q1m_partial t k + qpow_nat t (S k) * rcp k
  end.

Definition q1m_tail (t : Q) (K : nat) : Q :=
  qpow_nat t (S K) * rcp K / (1 - t).

(* ==================== bracket step faces ==================== *)

Lemma cp89_div_self_le : forall w d : Q, (0 <= w)%Q -> (0 < d)%Q -> (d <= 1)%Q ->
      QleT' w (w / d).
Proof.
  intros w d Hw Hd Hd1. apply le_imp_qleT.
  assert (H1 : (w * d <= w * 1)%Q)
    by (apply (Qmult_le_compat_nonneg w w d 1%Q); split; lra).
  assert (H2 : (w * 1 == w)%Q) by apply Qmult_1_r.
  apply (Qle_shift_div_l w w d Hd).
  apply (Qle_trans (w * d) (w * 1)).
  - exact H1.
  - rewrite H2. apply Qle_refl.
Qed.

Lemma cp89_atanhQ_sum_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (0 <= atanhQ_sum K t)%Q.
Proof.
  intros K t Ht. induction K as [|K IH]; cbn [atanhQ_sum].
  - lra.
  - assert (HA : (0 <= atanhQ_sum K t)%Q) by exact IH.
    assert (HB : (0 <= qpow_nat t (2 * K + 1)
                       * cp89_QrecipN (N.of_nat (2 * K + 1)))%Q)
      by (apply Qmult_le_0_compat;
          [ apply cp89_qpow_nat_pos; exact Ht
          | apply cp89_QrecipN_pos; lia ]).
    lra.
Qed.

Lemma cp89_atanhQ_tail_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (t < 1)%Q -> (0 <= atanhQ_tail K t)%Q.
Proof.
  intros K t Ht Ht1. unfold atanhQ_tail.
  change (qpow_nat t (2 * K + 1) * cp89_QrecipN (N.of_nat (2 * K + 1))
          / (1 - qpow_nat t 2))%Q
    with (qpow_nat t (2 * K + 1) * cp89_QrecipN (N.of_nat (2 * K + 1))
          * / (1 - qpow_nat t 2))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply cp89_qpow_nat_pos. exact Ht.
    + apply cp89_QrecipN_pos. lia.
  - apply Qinv_le_0_compat.
    assert (H2 : (t * t <= t * 1)%Q)
      by (apply (Qmult_le_compat_nonneg t t t 1%Q); split; lra).
    rewrite (Qmult_1_r t) in H2.
    cbn [qpow_nat].
    lra.
Qed.

Lemma cp89_q1m_tail_pos : forall (t : Q) (K : nat), (0 <= t)%Q ->
      (t < 1)%Q -> (0 <= q1m_tail t K)%Q.
Proof.
  intros t K Ht Ht1. unfold q1m_tail.
  change (qpow_nat t (S K) * rcp K / (1 - t))%Q
    with (qpow_nat t (S K) * rcp K * / (1 - t))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply cp89_qpow_nat_pos. exact Ht.
    + apply qleT_imp_le, cp89_zero_le_recip1.
  - apply Qinv_le_0_compat. lra.
Qed.

(* ==================== the ln 2 geometric accumulation ==================== *)

Fixpoint gsum2 (K d : nat) : Q :=
  match d with
  | O => 0%Q
  | S m => gsum2 K m + qpow_nat half1 (S (K + m))
  end.

Lemma cp89_gsum2_bound : forall K d : nat,
      (gsum2 K d + qpow_nat half1 (K + d) <= qpow_nat half1 K)%Q.
Proof.
  intros K d. induction d as [|d IH].
  - cbn [gsum2]. rewrite Nat.add_0_r. lra.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    cbn [gsum2 Nat.add] in *.
    rewrite <- (cp89_half_step (K + d)) in IH.
    lra.
Qed.

Lemma cp89_l2p_term_pos : forall k : nat,
      (0 <= qpow_nat half1 (S k) * rcp k)%Q.
Proof.
  intro k. apply Qmult_le_0_compat.
  - apply cp89_qpow_nat_pos. apply Qlt_le_weak, cp89_half1_pos.
  - apply qleT_imp_le, cp89_zero_le_recip1.
Qed.

Lemma cp89_l2p_mono : forall (K d : nat),
      (ln2_pos_partial K <= ln2_pos_partial (K + d))%Q.
Proof.
  intros K d. induction d as [|d IH].
  - rewrite Nat.add_0_r. apply Qle_refl.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    assert (Hp : (0 <= qpow_nat half1 (S (K + d)) * rcp (K + d))%Q)
      by apply cp89_l2p_term_pos.
    cbn [ln2_pos_partial]. lra.
Qed.

Lemma cp89_term_le : forall k : nat, (41 <= S k)%nat ->
      QleT' (qpow_nat half1 (S k) * rcp k)
            (recip1 41%positive * qpow_nat half1 (S k)).
Proof.
  intros k Hk.
  assert (Hpos : (0 < qpow_nat half1 (S k))%Q)
    by (apply cp89_qpow_nat_gt0, cp89_half1_pos).
  apply le_imp_qleT.
  rewrite (Qmult_comm (qpow_nat half1 (S k)) (rcp k)).
  apply (proj2 (Qmult_le_r (rcp k) (recip1 41%positive)
                  (qpow_nat half1 (S k)) Hpos)).
  unfold rcp, recip1, Qle. cbn [Qnum Qden].
  rewrite !Z.mul_1_l, cp89_Zpos_rpn. lia.
Qed.

Lemma cp89_l2p_accum : forall n : nat,
      (ln2_pos_partial (40 + n)
       <= ln2_pos_partial 40 + recip1 41%positive * gsum2 40 n)%Q.
Proof.
  intro n. induction n as [|n IH].
  - rewrite Nat.add_0_r. cbn [gsum2]. rewrite Qmult_0_r. apply Qle_refl.
  - replace (40 + S n)%nat with (S (40 + n)) by lia.
    change (ln2_pos_partial (S (40 + n)))
      with (ln2_pos_partial (40 + n)
            + qpow_nat half1 (S (40 + n)) * rcp (40 + n))%Q.
    replace (gsum2 40 (S n))
      with (gsum2 40 n + qpow_nat half1 (S (40 + n)))%Q by reflexivity.
    rewrite (Qmult_plus_distr_r (recip1 41%positive) (gsum2 40 n)
               (qpow_nat half1 (S (40 + n)))).
    assert (Htm : (qpow_nat half1 (S (40 + n)) * rcp (40 + n)
                   <= recip1 41%positive * qpow_nat half1 (S (40 + n)))%Q).
    { assert (Hk : (41 <= S (40 + n))%nat) by lia.
      exact (qleT_imp_le _ _ (cp89_term_le (40 + n) Hk)). }
    lra.
Qed.

Lemma cp89_l2p_tail_le : forall K d : nat,
      (ln2_pos_partial (K + d)
       <= ln2_pos_partial K + rcp K * gsum2 K d)%Q.
Proof.
  intros K d. induction d as [|d IH].
  - cbn [gsum2]. rewrite Nat.add_0_r. lra.
  - replace (K + S d)%nat with (S (K + d)) by lia.
    cbn [ln2_pos_partial gsum2 Nat.add] in *.
    rewrite (Qmult_plus_distr_r (rcp K) (gsum2 K d)
               (qpow_nat half1 (S (K + d)))).
    assert (Hkeystone : QleT' (rcp (K + d)) (rcp K)).
    { apply qleT_of. unfold rcp, recip1, Qle_bool. cbn [Qnum Qden].
      rewrite Z.leb_le, !cp89_Zpos_rpn. lia. }
    assert (Hpos : (0 < qpow_nat half1 (S (K + d)))%Q)
      by (apply cp89_qpow_nat_gt0, cp89_half1_pos).
    assert (Htm : (qpow_nat half1 (S (K + d)) * rcp (K + d)
                   <= rcp K * qpow_nat half1 (S (K + d)))%Q).
    { rewrite (Qmult_comm (qpow_nat half1 (S (K + d))) (rcp (K + d))).
      exact (proj2 (Qmult_le_r (rcp (K + d)) (rcp K)
                      (qpow_nat half1 (S (K + d))) Hpos)
                   (qleT_imp_le _ _ Hkeystone)). }
    lra.
Qed.

Lemma cp89_gsum2_pos : forall K d : nat, (0 <= gsum2 K d)%Q.
Proof.
  intros K d. induction d as [|d IH]; cbn [gsum2].
  - lra.
  - assert (Hp : (0 <= qpow_nat half1 (S (K + d)))%Q)
      by (apply cp89_qpow_nat_pos, Qlt_le_weak, cp89_half1_pos).
    lra.
Qed.

(* ==================== leaf-1 primality transfer ==================== *)
Lemma cp89_primes_upto_pos : forall m : N,
      Forall (fun p : N => (0 < p)%N) (primes_upto m).
Proof.
  intro m. apply Forall_forall. intros x Hx.
  unfold primes_upto in Hx. destruct (N.leb 2%N m) eqn:Hle; cbn in Hx.
  - apply filter_In in Hx as [_ Hb].
    apply primeb_spec in Hb as [Hge _]. lia.
  - destruct Hx.
Qed.
