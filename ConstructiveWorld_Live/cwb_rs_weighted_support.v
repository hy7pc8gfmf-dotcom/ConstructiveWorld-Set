(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia Lqa.

Open Scope Q_scope.

(* ==================== base kit of the support module ==================== *)

(* Set-carried boolean identity, with the shape of the identity carrier
   of the leaf this module serves. *)
Inductive rsWId {A : Set} (x : A) : A -> Set :=
| rsWid_refl : rsWId x x.

Arguments rsWid_refl {A} {x}.

(* The predicate carried through the transport: the boolean is true. *)
Definition rsW_is_true (v : bool) : Type := (v = true)%bool.

(* Transport along the identity, from the pinned index to the tested
   boolean.  The statement is Type-carried, so the passages from the
   carriers to the order facts in the proofs below are proof-internal. *)
Definition rsW_transport (P : bool -> Type) (x y : bool) (H : rsWId x y) (h : P y) : P x :=
  match H in rsWId _ y0 return P y0 -> P x with rsWid_refl => fun h0 => h0 end h.

(* Set-carried rational order, by the boolean test Qle_bool.  The tactic
   rsWle below names the carrier without the trailing apostrophe, which
   the tactic parser does not read inside a match clause. *)
Definition rsWQleT (x y : Q) : Set := rsWId (Qle_bool x y) true.
Definition rsWQleT' (x y : Q) : Set := rsWQleT x y.
Definition rsWQltT (x y : Q) : Set := rsWId (Qle_bool y x) false.

(* The passages from the carriers to the order facts, as tactics.  rsWlt
   reads a strict order off a strict carrier; rsWle and rsWltT turn an
   order goal into the carrier goal that the following tactics solve. *)
Ltac rsWlt X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsWQltT ?a ?b =>
      let Hf := fresh "Hf" in
      assert (Hf : Qle_bool b a = false)
        by (inversion HX; first [ reflexivity | congruence ]);
      apply (Qnot_le_lt b a);
      let Hc := fresh "Hc" in intro Hc;
      let Hc' := fresh "Hc'" in pose proof (proj2 (Qle_bool_iff b a) Hc) as Hc';
      rewrite Hf in Hc'; discriminate Hc'
  end.

Ltac rsWle :=
  match goal with |- Qle ?a ?b =>
    let Hc := fresh "Hc" in
    enough (Hc : rsWQleT a b)
      by (exact (proj1 (Qle_bool_iff a b)
                  (rsW_transport rsW_is_true _ _ Hc eq_refl)))
  end.

Ltac rsWltT :=
  match goal with |- Qlt ?a ?b =>
    let Hc := fresh "Hc" in
    enough (Hc : rsWQltT a b) by rsWlt Hc
  end.

Lemma rsW_le_imp_qleT : forall x y : Q, (x <= y)%Q -> rsWQleT' x y.
Proof.
  intros x y H. unfold rsWQleT', rsWQleT. rewrite (proj2 (Qle_bool_iff x y) H).
  apply rsWid_refl.
(* GRADE: M *) Qed.

(* The natural value over Q, the running product 1..n and the power
   sequence, with the bodies they have in the served leaf. *)
Definition rsW_QofN (k : nat) : Q := Qmake (Z.of_nat k) 1%positive.

Fixpoint rsWexp (n : nat) : nat :=
  match n with
  | O => 1%nat
  | S m => rsWexp m * S m
  end.

Fixpoint rsW_qpow_nat (q : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => q * rsW_qpow_nat q k'
  end.

Lemma rsWqN_ge1T : forall k : nat, (1 <= k)%nat -> rsWQleT' 1 (rsW_QofN k).
Proof.
  intros k Hk. apply rsW_le_imp_qleT. unfold rsW_QofN, Qle. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z. rewrite !Z.mul_1_r.
  apply (proj1 (Nat2Z.inj_le 1 k)) in Hk. lia.
(* GRADE: M *) Qed.

Lemma rsWqN_monoT : forall a b : nat, (a <= b)%nat -> rsWQleT' (rsW_QofN a) (rsW_QofN b).
Proof.
  intros a b H. apply rsW_le_imp_qleT. unfold rsW_QofN, Qle. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z. rewrite !Z.mul_1_r.
  apply (proj1 (Nat2Z.inj_le a b)). exact H.
(* GRADE: M *) Qed.

Lemma rsWpw_nonneg : forall (q : Q) (k : nat), (0 <= q)%Q -> rsWQleT' 0 (rsW_qpow_nat q k).
Proof.
  intros q k H. apply rsW_le_imp_qleT. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; assumption.
(* GRADE: M *) Qed.

(* ==================== power kit: natural exponents over Q ==================== *)

(* Set-carried rational equality, by the boolean test Qeq_bool. *)
Definition rsWQeqT' (x y : Q) : Set := rsWId (Qeq_bool x y) true.

Lemma rsW_qeqT_of : forall x y : Q, x == y -> rsWQeqT' x y.
Proof.
  intros x y H. unfold rsWQeqT'. rewrite (proj2 (Qeq_bool_iff x y) H).
  apply rsWid_refl.
(* GRADE: M *) Qed.

Lemma rsW_lt_imp_qltT : forall x y : Q, (x < y)%Q -> rsWQltT x y.
Proof.
  intros x y H. unfold rsWQltT.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply (Qlt_not_le x y H). apply (proj1 (Qle_bool_iff y x)). exact E.
  - apply rsWid_refl.
(* GRADE: M *) Qed.

(* The natural value is nonnegative, and above zero from the index 1 on. *)
Lemma rsWqN_nonneg : forall k : nat, rsWQleT' 0 (rsW_QofN k).
Proof.
  intro k. apply rsW_le_imp_qleT. unfold rsW_QofN, Qle. cbn [Qnum Qden].
  lia.
(* GRADE: M *) Qed.

Lemma rsWqN_pos : forall k : nat, (1 <= k)%nat -> rsWQltT 0 (rsW_QofN k).
Proof.
  intros k Hk. apply rsW_lt_imp_qltT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_ge1T k Hk) eq_refl)) as H1. lra.
(* GRADE: M *) Qed.

Lemma rsWqN_add : forall a b : nat,
    rsWQeqT' (rsW_QofN (a + b)) (rsW_QofN a + rsW_QofN b).
Proof.
  intros a b. apply rsW_qeqT_of. unfold rsW_QofN, Qeq, Qplus. cbn [Qnum Qden].
  rewrite Nat2Z.inj_add. lia.
(* GRADE: M *) Qed.

Lemma rsWqN_mul : forall a b : nat,
    rsWQeqT' (rsW_QofN (a * b)) (rsW_QofN a * rsW_QofN b).
Proof.
  intros a b. apply rsW_qeqT_of. unfold rsW_QofN, Qeq, Qmult. cbn [Qnum Qden].
  rewrite Nat2Z.inj_mul. lia.
(* GRADE: M *) Qed.

(* ---- laws of the natural-exponent power rsW_qpow_nat ---- *)

Lemma rsWpw_add : forall (q : Q) (a b : nat),
    rsWQeqT' (rsW_qpow_nat q (a + b)) (rsW_qpow_nat q a * rsW_qpow_nat q b).
Proof.
  intros q a b. apply rsW_qeqT_of. induction a as [| a IH]; cbn [rsW_qpow_nat].
  - rewrite Nat.add_0_l. ring.
  - rewrite Nat.add_succ_l. cbn [rsW_qpow_nat]. rewrite IH. ring.
(* GRADE: M *) Qed.

(* The zeroth power is the unit. *)
Lemma rsWpw_zero : forall q : Q, rsWQeqT' (rsW_qpow_nat q 0) 1.
Proof. intro q. apply rsW_qeqT_of. reflexivity. (* GRADE: M *) Qed.

Lemma rsWpw_prod : forall (q r : Q) (k : nat),
    rsWQeqT' (rsW_qpow_nat (q * r) k) (rsW_qpow_nat q k * rsW_qpow_nat r k).
Proof.
  intros q r k. apply rsW_qeqT_of. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - ring.
  - rewrite IH. ring.
(* GRADE: M *) Qed.

(* The power of a quotient, in multiplied form. *)
Lemma rsWpw_div_mul : forall (a b : Q) (k : nat), ~ b == 0 ->
    rsWQeqT' (rsW_qpow_nat (a / b) k * rsW_qpow_nat b k) (rsW_qpow_nat a k).
Proof.
  intros a b k Hb. apply rsW_qeqT_of. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - ring.
  - rewrite <- IH. apply (proj1 (Qmult_inj_r _ _ b Hb)).
    set (c := a / b) in *.
    assert (Eab : (b * c == a)%Q) by (apply Qmult_div_r; exact Hb).
    rewrite <- Eab. ring.
(* GRADE: M *) Qed.

Lemma rsWpw_unit : forall k : nat, rsWQeqT' (rsW_qpow_nat 1 k) 1.
Proof.
  intro k. apply rsW_qeqT_of. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - reflexivity.
  - rewrite IH. ring.
(* GRADE: M *) Qed.

Lemma rsWpw_pos : forall (q : Q) (k : nat), (0 < q)%Q -> rsWQltT 0 (rsW_qpow_nat q k).
Proof.
  intros q k H. apply rsW_lt_imp_qltT. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - lra.
  - apply Qmult_lt_0_compat.
    + exact H.
    + exact IH.
(* GRADE: M *) Qed.

Lemma rsWpw_mono : forall (a b : Q) (k : nat),
    (0 <= a <= b)%Q -> rsWQleT' (rsW_qpow_nat a k) (rsW_qpow_nat b k).
Proof.
  intros a b k H. apply rsW_le_imp_qleT. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - apply Qle_refl.
  - apply Qmult_le_compat_nonneg.
    + exact H.
    + split.
      * rsWle. apply rsWpw_nonneg. lra.
      * exact IH.
(* GRADE: M *) Qed.

Lemma rsWpw_compat : forall (p q : Q) (k : nat),
    p == q -> rsWQeqT' (rsW_qpow_nat p k) (rsW_qpow_nat q k).
Proof.
  intros p q k H. apply rsW_qeqT_of. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - reflexivity.
  - rewrite IH, H. reflexivity.
(* GRADE: M *) Qed.

Lemma rsWpw_ge1 : forall (q : Q) (k : nat), (1 <= q)%Q -> rsWQleT' 1 (rsW_qpow_nat q k).
Proof.
  intros q k H. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono 1 q k ltac:(lra)) eq_refl)) as Hm.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_unit k) eq_refl)) as E.
  rewrite E in Hm. exact Hm.
(* GRADE: M *) Qed.

(* The power grows with the exponent for a base above one. *)
Lemma rsWpw_mono_exp : forall (q : Q) (j k : nat),
    (1 <= q)%Q -> (j <= k)%nat -> rsWQleT' (rsW_qpow_nat q j) (rsW_qpow_nat q k).
Proof.
  intros q j k H Hjk. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add q j (k - j)) eq_refl)) as E.
  replace (j + (k - j))%nat with k in E by lia.
  rewrite <- (Qmult_1_r (rsW_qpow_nat q j)).
  rewrite E.
  assert (Hpos : (0 < rsW_qpow_nat q j)%Q).
  { rsWltT. apply rsWpw_pos. lra. }
  apply (proj2 (Qmult_le_l 1 (rsW_qpow_nat q (k - j)) (rsW_qpow_nat q j) Hpos)).
  rsWle. apply rsWpw_ge1. exact H.
(* GRADE: M *) Qed.

(* ==================== Bernoulli bounds and the two generic steps ==================== *)

(* Bernoulli, lower side: 1 - k * u <= (1 - u) ^ k on [0, 1]. *)
Lemma rsW_bern_lo : forall (u : Q) (k : nat), (0 <= u <= 1)%Q ->
    rsWQleT' (1 - rsW_QofN k * u) (rsW_qpow_nat (1 - u) k).
Proof.
  intros u k H. apply rsW_le_imp_qleT. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - change (rsW_QofN 0) with 0. lra.
  - rewrite <- Nat.add_1_r.
    pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add k 1) eq_refl)) as Ek.
    rewrite Ek. change (rsW_QofN 1) with 1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_nonneg k) eq_refl)) as Hk.
    assert (Hnn : (0 <= rsW_qpow_nat (1 - u) k)%Q) by (rsWle; apply rsWpw_nonneg; lra).
    assert (Hsq : (0 <= rsW_QofN k * u * u)%Q)
      by (apply Qmult_le_0_compat; [ apply Qmult_le_0_compat; lra | lra ]).
    assert (Hprod : (0 <= (1 - u) * rsW_qpow_nat (1 - u) k)%Q)
      by (apply Qmult_le_0_compat; lra).
    destruct (Qlt_le_dec 0 (1 - rsW_QofN k * u)) as [Hc | Hc].
    + pose proof (Qmult_le_compat_r (1 - rsW_QofN k * u) (rsW_qpow_nat (1 - u) k) (1 - u)
                    IH ltac:(lra)) as Hm.
      lra.
    + lra.
(* GRADE: C *) Qed.

(* Bernoulli, upper side: 1 + k * u <= (1 + u) ^ k for u >= 0. *)
Lemma rsW_bern_hi : forall (u : Q) (k : nat), (0 <= u)%Q ->
    rsWQleT' (1 + rsW_QofN k * u) (rsW_qpow_nat (1 + u) k).
Proof.
  intros u k H. apply rsW_le_imp_qleT. induction k as [| k IH]; cbn [rsW_qpow_nat].
  - change (rsW_QofN 0) with 0. lra.
  - rewrite <- Nat.add_1_r.
    pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add k 1) eq_refl)) as Ek.
    rewrite Ek. change (rsW_QofN 1) with 1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_nonneg k) eq_refl)) as Hk.
    assert (Hnn : (0 <= rsW_qpow_nat (1 + u) k)%Q) by (rsWle; apply rsWpw_nonneg; lra).
    assert (Hsq : (0 <= rsW_QofN k * u * u)%Q)
      by (apply Qmult_le_0_compat; [ apply Qmult_le_0_compat; lra | lra ]).
    pose proof (Qmult_le_compat_r (1 + rsW_QofN k * u) (rsW_qpow_nat (1 + u) k) (1 + u)
                    IH ltac:(lra)) as Hm.
    lra.
(* GRADE: M *) Qed.

(* The mirrored product stays below one on [0, 1]. *)
Lemma rsW_pow_mirror : forall (u : Q) (k : nat), (0 <= u <= 1)%Q ->
    rsWQleT' (rsW_qpow_nat (1 + u) k * rsW_qpow_nat (1 - u) k) 1.
Proof.
  intros u k H. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod (1 + u) (1 - u) k) eq_refl)) as E.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_unit k) eq_refl)) as E1.
  rewrite <- E.
  apply (Qle_trans _ (rsW_qpow_nat 1 k)).
  - rsWle. apply rsWpw_mono.
    assert (Hsq : (0 <= u * u)%Q) by (apply Qmult_le_0_compat; lra).
    pose proof (Qmult_le_compat_r u 1 u (proj2 H) (proj1 H)) as Hle.
    lra.
  - rewrite E1. apply Qle_refl.
(* GRADE: M *) Qed.

(* If c * (1 - k * u) == 1 with 0 <= u <= 1, then (1 + u) ^ k <= c. *)
Lemma rsW_step_up : forall (u c : Q) (k : nat), (0 <= u <= 1)%Q -> (0 < c)%Q ->
    (c * (1 - rsW_QofN k * u) == 1)%Q -> rsWQleT' (rsW_qpow_nat (1 + u) k) c.
Proof.
  intros u c k H Hc Hcu. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_pow_mirror u k H) eq_refl)) as Hm.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_bern_lo u k H) eq_refl)) as Hb.
  assert (Hnn : (0 <= rsW_qpow_nat (1 + u) k)%Q) by (rsWle; apply rsWpw_nonneg; lra).
  pose proof (Qmult_le_compat_r _ _ _ Hb Hnn) as H1.
  assert (H2 : (rsW_qpow_nat (1 + u) k * (1 - rsW_QofN k * u) <= 1)%Q) by lra.
  pose proof (Qmult_le_compat_r _ _ c H2 ltac:(lra)) as H3.
  assert (Eid : (rsW_qpow_nat (1 + u) k * (1 - rsW_QofN k * u) * c
                 == rsW_qpow_nat (1 + u) k)%Q).
  { rewrite <- Qmult_assoc, (Qmult_comm (1 - rsW_QofN k * u) c), Hcu. ring. }
  rewrite Eid in H3. lra.
(* GRADE: M *) Qed.

(* If c == 1 + v with v <= m * u and 0 <= u, then c <= (1 + u) ^ m. *)
Lemma rsW_step_dn : forall (u v c : Q) (m : nat), (0 <= u)%Q -> c == 1 + v ->
    (v <= rsW_QofN m * u)%Q -> rsWQleT' c (rsW_qpow_nat (1 + u) m).
Proof.
  intros u v c m H Hc Hv. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_bern_hi u m H) eq_refl)) as Hb.
  lra.
(* GRADE: M *) Qed.


(* ==================== the interlacing family ==================== *)

(* The ratio of two natural values, as a rational. *)
Definition rsWiq (a b : nat) : Q := rsW_QofN a / rsW_QofN b.

(* Generic upward step: with p == (1 + u) * c and c * (1 - k * u) == 1,
   the power p ^ k stays under c ^ (k + 1). *)
Lemma rsW_step_b_gen : forall (p c u : Q) (k : nat), (0 <= u <= 1)%Q -> (0 < c)%Q ->
    (p == (1 + u) * c)%Q -> (c * (1 - rsW_QofN k * u) == 1)%Q ->
    rsWQleT' (rsW_qpow_nat p k) (rsW_qpow_nat c (k + 1)).
Proof.
  intros p c u k H Hc Hp Hcu. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_step_up u c k H Hc Hcu) eq_refl)) as Hup.
  assert (Hcn : (0 <= rsW_qpow_nat c k)%Q) by (rsWle; apply rsWpw_nonneg; lra).
  pose proof (Qmult_le_compat_r _ _ _ Hup Hcn) as Hm.
  assert (E : (rsW_qpow_nat p k == rsW_qpow_nat (1 + u) k * rsW_qpow_nat c k)%Q).
  { pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat p ((1 + u) * c) k Hp) eq_refl)) as E1.
    rewrite E1. apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod (1 + u) c k) eq_refl)). }
  assert (E2 : (rsW_qpow_nat c (k + 1) == c * rsW_qpow_nat c k)%Q).
  { rewrite Nat.add_1_r. reflexivity. }
  rewrite E, E2. lra.
(* GRADE: M *) Qed.

(* Generic downward step: with p == (1 + u) * c, c == 1 + v and v <= m * u,
   the power c ^ (m + 1) stays under p ^ m. *)
Lemma rsW_step_a_gen : forall (p c u v : Q) (m : nat), (0 <= u)%Q -> (0 < c)%Q ->
    (p == (1 + u) * c)%Q -> (c == 1 + v)%Q -> (v <= rsW_QofN m * u)%Q ->
    rsWQleT' (rsW_qpow_nat c (m + 1)) (rsW_qpow_nat p m).
Proof.
  intros p c u v m H Hcpos Hp Hc Hv. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_step_dn u v c m H Hc Hv) eq_refl)) as Hdn.
  assert (Hcn : (0 <= rsW_qpow_nat c m)%Q) by (rsWle; apply rsWpw_nonneg; lra).
  pose proof (Qmult_le_compat_r _ _ _ Hdn Hcn) as Hm.
  assert (E : (rsW_qpow_nat p m == rsW_qpow_nat (1 + u) m * rsW_qpow_nat c m)%Q).
  { pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat p ((1 + u) * c) m Hp) eq_refl)) as E1.
    rewrite E1. apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod (1 + u) c m) eq_refl)). }
  assert (E2 : (rsW_qpow_nat c (m + 1) == c * rsW_qpow_nat c m)%Q).
  { rewrite Nat.add_1_r. reflexivity. }
  rewrite E, E2. lra.
(* GRADE: M *) Qed.

(* The upward step at the integers k -> k + 1, for the family
   (1 + N / k) ^ k with N <= k. *)
Lemma rsW_step_b : forall (k N : nat), (1 <= N)%nat -> (N <= k)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq N k) k) (rsW_qpow_nat (1 + rsWiq N (k + 1)) (k + 1)).
Proof.
  intros k N HN Hk.
  pose proof ltac:(rsWlt (rsWqN_pos k ltac:(lia))) as Hk0.
  pose proof ltac:(rsWlt (rsWqN_pos N HN)) as HN0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_monoT N k Hk) eq_refl)) as HNk.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add k 1) eq_refl)) as Ek1.
  assert (Ec : (1 + rsWiq N (k + 1) == 1 + rsW_QofN N / (rsW_QofN k + 1))%Q).
  { unfold rsWiq. rewrite Ek1. reflexivity. }
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq N (k + 1))
           (1 + rsW_QofN N / (rsW_QofN k + 1)) (k + 1) Ec) eq_refl)) as Ep.
  apply rsW_le_imp_qleT. rewrite Ep. unfold rsWiq, Qdiv.
  assert (Hd : (0 < rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1))%Q)
    by (apply Qmult_lt_0_compat; lra).
  assert (Hne4 : ~ (rsW_QofN k + rsW_QofN N + 1 == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hne3 : ~ (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1) == 0)%Q)
    by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hne1 : ~ (rsW_QofN k == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hne2 : ~ (rsW_QofN k + 1 == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hinv2 : (0 < / (rsW_QofN k + 1))%Q) by (apply Qinv_lt_0_compat; lra).
  assert (Hinv3 : (0 < / (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))%Q)
    by (apply Qinv_lt_0_compat; exact Hd).
  rsWle.
  apply (rsW_step_b_gen (1 + rsW_QofN N * / rsW_QofN k)
           (1 + rsW_QofN N * / (rsW_QofN k + 1))
           (rsW_QofN N * / (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1))) k).
  - split.
    + pose proof (Qmult_le_0_compat (rsW_QofN N)
                    (/ (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
                    ltac:(lra) ltac:(lra)) as Hu. lra.
    + apply (proj1 (Qmult_le_r _ 1
              (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)) Hd)).
      assert (Eid : (rsW_QofN N * / (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1))
                     * (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1))
                     == rsW_QofN N)%Q) by (field; repeat split; assumption).
      rewrite Eid.
      assert (H1 : (rsW_QofN k
                    <= rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1))%Q).
      { pose proof (Qmult_le_compat_r 1 (rsW_QofN k + rsW_QofN N + 1) (rsW_QofN k)
                      ltac:(lra) ltac:(lra)) as Hq.
        rewrite Qmult_1_l in Hq. lra. }
      lra.
  - pose proof (Qmult_lt_0_compat (rsW_QofN N) (/ (rsW_QofN k + 1)) HN0 Hinv2) as Hc.
    lra.
  - field; repeat split; assumption.
  - field; repeat split; assumption.
(* GRADE: C *) Qed.

(* The downward step at the integers k -> k + 1, for the family
   (1 + N / k) ^ (k + N) with N <= k. *)
Lemma rsW_step_a : forall (k N : nat), (1 <= N)%nat -> (N <= k)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq N (k + 1)) (k + N + 1))
             (rsW_qpow_nat (1 + rsWiq N k) (k + N)).
Proof.
  intros k N HN Hk.
  pose proof ltac:(rsWlt (rsWqN_pos k ltac:(lia))) as Hk0.
  pose proof ltac:(rsWlt (rsWqN_pos N HN)) as HN0.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add k 1) eq_refl)) as Ek1.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add k N) eq_refl)) as EkN.
  assert (Ec : (1 + rsWiq N (k + 1) == 1 + rsW_QofN N / (rsW_QofN k + 1))%Q).
  { unfold rsWiq. rewrite Ek1. reflexivity. }
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq N (k + 1))
           (1 + rsW_QofN N / (rsW_QofN k + 1)) (k + N + 1) Ec) eq_refl)) as Ep.
  apply rsW_le_imp_qleT. rewrite Ep. unfold rsWiq, Qdiv.
  assert (Hd : (0 < rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1))%Q)
    by (apply Qmult_lt_0_compat; lra).
  assert (Hne4 : ~ (rsW_QofN k + rsW_QofN N + 1 == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hne3 : ~ (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1) == 0)%Q)
    by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hne1 : ~ (rsW_QofN k == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hne2 : ~ (rsW_QofN k + 1 == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hinv2 : (0 < / (rsW_QofN k + 1))%Q) by (apply Qinv_lt_0_compat; lra).
  assert (Hinv3 : (0 < / (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))%Q)
    by (apply Qinv_lt_0_compat; exact Hd).
  pose proof (Qmult_le_0_compat (rsW_QofN N)
                (/ (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
                ltac:(lra) ltac:(lra)) as Hu.
  rsWle.
  apply (rsW_step_a_gen (1 + rsW_QofN N * / rsW_QofN k)
           (1 + rsW_QofN N * / (rsW_QofN k + 1))
           (rsW_QofN N * / (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
           (rsW_QofN N * / (rsW_QofN k + 1)) (k + N)).
  - lra.
  - pose proof (Qmult_lt_0_compat (rsW_QofN N) (/ (rsW_QofN k + 1)) HN0 Hinv2) as Hc.
    lra.
  - field; repeat split; assumption.
  - field; repeat split; assumption.
  - apply (proj1 (Qmult_le_r _ _
             ((rsW_QofN k + 1) * (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
             ltac:(apply Qmult_lt_0_compat; lra))).
    assert (Eid : (rsW_QofN N * / (rsW_QofN k + 1)
                   * ((rsW_QofN k + 1) * (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
                   == rsW_QofN N * (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))%Q)
      by (field; repeat split; assumption).
    rewrite Eid.
    assert (Eid2 : (rsW_QofN (k + N)
                    * (rsW_QofN N * / (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
                    * ((rsW_QofN k + 1) * (rsW_QofN k * (rsW_QofN k + rsW_QofN N + 1)))
                    == rsW_QofN (k + N) * rsW_QofN N * (rsW_QofN k + 1))%Q)
      by (field; repeat split; assumption).
    rewrite Eid2. rewrite EkN.
    pose proof (Qmult_le_0_compat (rsW_QofN N) (rsW_QofN N)
                  ltac:(lra) ltac:(lra)) as Hsq.
    lra.
(* GRADE: C *) Qed.

(* The upward step iterates. *)
Lemma rsW_step_b_iter : forall (j k N : nat), (1 <= N)%nat -> (N <= k)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq N k) k)
             (rsW_qpow_nat (1 + rsWiq N (k + j)) (k + j)).
Proof.
  induction j as [| j IH]; intros k N HN Hk.
  - rewrite Nat.add_0_r. apply rsW_le_imp_qleT. apply Qle_refl.
  - replace (k + S j)%nat with (S k + j)%nat by lia.
    apply rsW_le_imp_qleT.
    apply (Qle_trans _ (rsW_qpow_nat (1 + rsWiq N (S k)) (S k))).
    + rsWle. rewrite <- Nat.add_1_r.
      apply rsW_step_b. exact HN. exact Hk.
    + rsWle. apply IH. exact HN. lia.
(* GRADE: C *) Qed.

(* The downward step iterates. *)
Lemma rsW_step_a_iter : forall (j k N : nat), (1 <= N)%nat -> (N <= k)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq N (k + j)) (k + j + N))
             (rsW_qpow_nat (1 + rsWiq N k) (k + N)).
Proof.
  induction j as [| j IH]; intros k N HN Hk.
  - rewrite Nat.add_0_r. apply rsW_le_imp_qleT. apply Qle_refl.
  - replace (k + S j)%nat with (S k + j)%nat by lia.
    apply rsW_le_imp_qleT.
    apply (Qle_trans _ (rsW_qpow_nat (1 + rsWiq N (S k)) (S k + N))).
    + rsWle. apply IH. exact HN. lia.
    + rsWle. rewrite <- Nat.add_1_r.
      replace (k + 1 + N)%nat with (k + N + 1)%nat by lia.
      apply rsW_step_a. exact HN. exact Hk.
(* GRADE: C *) Qed.

(* The base does not change when numerator and denominator are scaled. *)
Lemma rsWiq_mul : forall (a b c : nat), (1 <= a)%nat -> (1 <= b)%nat -> (1 <= c)%nat ->
    rsWQeqT' (1 + rsWiq b a) (1 + rsWiq (b * c) (a * c)).
Proof.
  intros a b c Ha Hb Hc. apply rsW_qeqT_of. unfold rsWiq.
  pose proof ltac:(rsWlt (rsWqN_pos a Ha)) as Ha0.
  pose proof ltac:(rsWlt (rsWqN_pos b Hb)) as Hb0.
  pose proof ltac:(rsWlt (rsWqN_pos c Hc)) as Hc0.
  assert (Hna : ~ (rsW_QofN a == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hnb : ~ (rsW_QofN b == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hnc : ~ (rsW_QofN c == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_mul b c) eq_refl)), (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_mul a c) eq_refl)).
  field. repeat split; assumption.
(* GRADE: M *) Qed.

(* Monotonicity on the rationals, lower family: for m = P / Q <= P' / Q' = m'
   the power (1 + 1 / m) ^ m ^ (Q Q') does not exceed (1 + 1 / m') ^ m' ^ (Q Q'). *)
Lemma rsW_mono_b : forall (P Q P' Q' : nat),
    (1 <= Q)%nat -> (Q <= P)%nat -> (1 <= Q')%nat -> (Q' <= P')%nat ->
    (P * Q' <= P' * Q)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq Q P) (P * Q'))
             (rsW_qpow_nat (1 + rsWiq Q' P') (P' * Q)).
Proof.
  intros P Q P' Q' HQ HP HQ' HP' Hle.
  assert (HP1 : (1 <= P)%nat) by lia.
  assert (HP'1 : (1 <= P')%nat) by lia.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_mul P Q Q' HP1 HQ HQ') eq_refl)) as E1.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_mul P' Q' Q HP'1 HQ' HQ) eq_refl)) as E2.
  rewrite (Nat.mul_comm Q' Q) in E2.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq Q P)
           (1 + rsWiq (Q * Q') (P * Q')) (P * Q') E1) eq_refl)) as Ep.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq Q' P')
           (1 + rsWiq (Q * Q') (P' * Q)) (P' * Q) E2) eq_refl)) as Ep'.
  apply rsW_le_imp_qleT. rewrite Ep, Ep'.
  rsWle.
  pose proof (rsW_step_b_iter (P' * Q - P * Q') (P * Q') (Q * Q')
                ltac:(nia) ltac:(nia)) as H.
  replace (P * Q' + (P' * Q - P * Q'))%nat with (P' * Q)%nat in H by lia.
  exact H.
(* GRADE: M *) Qed.

(* Monotonicity on the rationals, upper family: for m = P / Q <= P' / Q' = m'
   the power (1 + 1 / m') ^ (m' + 1) ^ (Q Q') does not exceed
   (1 + 1 / m) ^ (m + 1) ^ (Q Q'). *)
Lemma rsW_mono_a : forall (P Q P' Q' : nat),
    (1 <= Q)%nat -> (Q <= P)%nat -> (1 <= Q')%nat -> (Q' <= P')%nat ->
    (P * Q' <= P' * Q)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq Q' P') ((P' + Q') * Q))
             (rsW_qpow_nat (1 + rsWiq Q P) ((P + Q) * Q')).
Proof.
  intros P Q P' Q' HQ HP HQ' HP' Hle.
  assert (HP1 : (1 <= P)%nat) by lia.
  assert (HP'1 : (1 <= P')%nat) by lia.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_mul P Q Q' HP1 HQ HQ') eq_refl)) as E1.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_mul P' Q' Q HP'1 HQ' HQ) eq_refl)) as E2.
  rewrite (Nat.mul_comm Q' Q) in E2.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq Q P)
           (1 + rsWiq (Q * Q') (P * Q')) ((P + Q) * Q') E1) eq_refl)) as Ep.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq Q' P')
           (1 + rsWiq (Q * Q') (P' * Q)) ((P' + Q') * Q) E2) eq_refl)) as Ep'.
  apply rsW_le_imp_qleT. rewrite Ep, Ep'.
  rsWle.
  pose proof (rsW_step_a_iter (P' * Q - P * Q') (P * Q') (Q * Q')
                ltac:(nia) ltac:(nia)) as H.
  replace (P * Q' + (P' * Q - P * Q') + Q * Q')%nat with ((P' + Q') * Q)%nat in H by lia.
  replace (P * Q' + (P' * Q - P * Q'))%nat with (P' * Q)%nat in H by lia.
  replace (P * Q' + Q * Q')%nat with ((P + Q) * Q')%nat in H by lia.
  exact H.
(* GRADE: C *) Qed.

(* The bases of the interlacing family are above one. *)
Lemma rsW_base_M : forall (M : nat), (1 <= M)%nat -> rsWQleT' 1 (1 + rsWiq 1 M).
Proof.
  intros M HM. apply rsW_le_imp_qleT. unfold rsWiq, Qdiv. change (rsW_QofN 1) with 1.
  pose proof ltac:(rsWlt (rsWqN_pos M HM)) as HM0.
  pose proof (Qinv_le_0_compat (rsW_QofN M) ltac:(lra)) as Hinv.
  pose proof (Qmult_le_0_compat 1 (/ (rsW_QofN M)) ltac:(lra) Hinv) as Hp. lra.
(* GRADE: M *) Qed.

Lemma rsW_base_PQ : forall (P Q : nat), (1 <= Q)%nat -> (Q <= P)%nat -> rsWQleT' 1 (1 + rsWiq Q P).
Proof.
  intros P Q HQ HP. apply rsW_le_imp_qleT. unfold rsWiq, Qdiv.
  pose proof ltac:(rsWlt (rsWqN_pos Q HQ)) as HQ0.
  pose proof ltac:(rsWlt (rsWqN_pos P ltac:(lia))) as HP0.
  pose proof (Qinv_le_0_compat (rsW_QofN P) ltac:(lra)) as Hinv.
  pose proof (Qmult_le_0_compat (rsW_QofN Q) (/ (rsW_QofN P)) ltac:(lra) Hinv) as Hp.
  lra.
(* GRADE: M *) Qed.

(* Interlacing, lower side: for every M >= 1 and every rational m = P / Q >= 1,
   (1 + 1 / M) ^ M ^ Q <= (1 + 1 / m) ^ (m + 1) ^ Q. *)
Lemma rsW_inter_lo : forall (M P Q : nat), (1 <= M)%nat -> (1 <= Q)%nat -> (Q <= P)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq 1 M) (M * Q))
             (rsW_qpow_nat (1 + rsWiq Q P) (P + Q)).
Proof.
  intros M P Q HM HQ HP.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_M M HM) eq_refl)) as HbaseM.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_PQ P Q HQ HP) eq_refl)) as HbaseP.
  apply rsW_le_imp_qleT.
  destruct (le_gt_dec P (M * Q)) as [Hc | Hc].
  - pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono_exp (1 + rsWiq 1 M) (M * Q) ((M + 1) * Q)
                  HbaseM ltac:(nia)) eq_refl)) as H1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_mono_a P Q M 1 HQ HP ltac:(lia) HM
                  ltac:(lia)) eq_refl)) as H2.
    replace ((P + Q) * 1)%nat with (P + Q)%nat in H2 by lia.
    eapply Qle_trans. exact H1. exact H2.
  - pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_mono_b M 1 P Q ltac:(lia) HM HQ HP
                  ltac:(lia)) eq_refl)) as H1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono_exp (1 + rsWiq Q P) P (P + Q)
                  HbaseP ltac:(lia)) eq_refl)) as H2.
    replace (P * 1)%nat with P in H1 by lia.
    eapply Qle_trans. exact H1. exact H2.
(* GRADE: C *) Qed.

(* Interlacing, upper side: for every M >= 1 and every rational m = P / Q >= 1,
   (1 + 1 / m) ^ m ^ Q <= (1 + 1 / M) ^ (M + 1) ^ Q. *)
Lemma rsW_inter_hi : forall (M P Q : nat), (1 <= M)%nat -> (1 <= Q)%nat -> (Q <= P)%nat ->
    rsWQleT' (rsW_qpow_nat (1 + rsWiq Q P) P)
             (rsW_qpow_nat (1 + rsWiq 1 M) ((M + 1) * Q)).
Proof.
  intros M P Q HM HQ HP.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_M M HM) eq_refl)) as HbaseM.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_PQ P Q HQ HP) eq_refl)) as HbaseP.
  apply rsW_le_imp_qleT.
  destruct (le_gt_dec P (M * Q)) as [Hc | Hc].
  - pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_mono_b P Q M 1 HQ HP ltac:(lia) HM
                  ltac:(lia)) eq_refl)) as H1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono_exp (1 + rsWiq 1 M) (M * Q) ((M + 1) * Q)
                  HbaseM ltac:(nia)) eq_refl)) as H2.
    replace (P * 1)%nat with P in H1 by lia.
    eapply Qle_trans. exact H1. exact H2.
  - pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono_exp (1 + rsWiq Q P) P (P + Q)
                  HbaseP ltac:(lia)) eq_refl)) as H1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_mono_a M 1 P Q ltac:(lia) HM HQ HP
                  ltac:(lia)) eq_refl)) as H2.
    replace ((P + Q) * 1)%nat with (P + Q)%nat in H2 by lia.
    eapply Qle_trans. exact H1. exact H2.
(* GRADE: C *) Qed.

(* ==================== the carrier bounds of the factorial track ==================== *)

(* The interlacing base (M + 1) / M, and the factorial carrier n ! over Q. *)
Definition rsWrho (M : nat) : Q := 1 + rsWiq 1 M.
Definition rsWF (n : nat) : Q := rsW_QofN (rsWexp n).

Lemma rsWF_step : forall n : nat, rsWQeqT' (rsWF (S n)) (rsWF n * rsW_QofN (S n)).
Proof.
  intro n. unfold rsWF.
  change (rsWexp (S n)) with (rsWexp n * S n)%nat.
  apply rsW_qeqT_of. apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_mul (rsWexp n) (S n)) eq_refl)).
(* GRADE: M *) Qed.

Lemma rsWF_pos : forall n : nat, rsWQltT 0 (rsWF n).
Proof.
  intro n. apply rsW_lt_imp_qltT. unfold rsWF, rsW_QofN, Qlt.
  assert (Hle : (1 <= rsWexp n)%nat) by (induction n as [| n IH]; cbn [rsWexp]; nia).
  cbn [Qnum Qden]. lia.
(* GRADE: M *) Qed.

Lemma rsWrho_pos : forall M : nat, (1 <= M)%nat -> rsWQltT 1 (rsWrho M).
Proof.
  intros M HM. apply rsW_lt_imp_qltT. unfold rsWrho, rsWiq, Qdiv.
  change (rsW_QofN 1) with 1.
  pose proof ltac:(rsWlt (rsWqN_pos M HM)) as HM0.
  pose proof (Qinv_lt_0_compat (rsW_QofN M) ltac:(lra)) as Hinv.
  pose proof (Qmult_lt_0_compat 1 (/ (rsW_QofN M)) ltac:(lra) Hinv) as Hp. lra.
(* GRADE: M *) Qed.

(* The interlacing ratio moves one power: (1 + 1 / k) ^ j * k ^ j == (k + 1) ^ j. *)
Lemma rsW_shift_pow : forall (k j : nat), (1 <= k)%nat ->
    rsWQeqT' (rsW_qpow_nat (1 + rsWiq 1 k) j * rsW_qpow_nat (rsW_QofN k) j)
             (rsW_qpow_nat (rsW_QofN (S k)) j).
Proof.
  intros k j Hk. apply rsW_qeqT_of.
  pose proof ltac:(rsWlt (rsWqN_pos k Hk)) as Hk0.
  assert (Hne : ~ (rsW_QofN k == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Eb : (1 + rsWiq 1 k == rsW_QofN (S k) / rsW_QofN k)%Q).
  { unfold rsWiq. rewrite <- (Nat.add_1_r k).
    pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add k 1) eq_refl)) as Ek1.
    change (rsW_QofN 1) with 1%Q in Ek1. change (rsW_QofN 1) with 1%Q.
    rewrite Ek1. field. exact Hne. }
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (1 + rsWiq 1 k)
           (rsW_QofN (S k) / rsW_QofN k) j Eb) eq_refl)) as E.
  rewrite E.
  apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_div_mul (rsW_QofN (S k)) (rsW_QofN k) j Hne) eq_refl)).
(* GRADE: C *) Qed.

(* Chebyshev, upper side: for n >= 1, n ! * rho ^ (M (n - 1)) <= n ^ (n + 1). *)
Lemma rsW_cheb_up_S : forall (M n : nat), (1 <= M)%nat ->
    rsWQleT' (rsWF (S n) * rsW_qpow_nat (rsWrho M) (M * n))
             (rsW_qpow_nat (rsW_QofN (S n)) (S n + 1)).
Proof.
  intros M n HM. induction n as [| n IH].
  - apply rsW_le_imp_qleT. rewrite Nat.mul_0_r. apply Qle_refl.
  - apply rsW_le_imp_qleT.
    (* order facts *)
    pose proof ltac:(rsWlt (rsWrho_pos M HM)) as Hbase.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_PQ (S n) 1 ltac:(lia) ltac:(lia)) eq_refl)) as HbaseP.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ IH eq_refl)) as IHl.
    pose proof ltac:(rsWlt (rsWF_pos (S n))) as HA.
    pose proof ltac:(rsWlt (rsWqN_pos (S n) ltac:(lia))) as HS1.
    pose proof ltac:(rsWlt (rsWqN_pos (S (S n)) ltac:(lia))) as HS2.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsWrho M) (M * n) ltac:(lra)) eq_refl)) as HR.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsW_QofN (S n)) (S n + 1)
                  ltac:(lra)) eq_refl)) as HP1.
    pose proof ltac:(rsWlt (rsWpw_pos (rsWrho M) M ltac:(lra))) as Hr.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (1 + rsWiq 1 (S n)) (S n + 1)
                  ltac:(lra)) eq_refl)) as Hb.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsW_QofN (S (S n))) (S n + 1)
                  ltac:(lra)) eq_refl)) as HP2.
    (* shape facts *)
    assert (E1 : (rsWF (S (S n)) == rsWF (S n) * rsW_QofN (S (S n)))%Q)
      by (exact (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWF_step (S n)) eq_refl))).
    assert (E2 : (rsW_qpow_nat (rsWrho M) (M * S n)
                  == rsW_qpow_nat (rsWrho M) (M * n) * rsW_qpow_nat (rsWrho M) M)%Q).
    { rewrite (f_equal (rsW_qpow_nat (rsWrho M)) (Nat.mul_succ_r M n)).
      apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsWrho M) (M * n) M) eq_refl)). }
    assert (E5 : (rsW_qpow_nat (rsW_QofN (S (S n))) (S n + 1 + 1)
                  == rsW_qpow_nat (rsW_QofN (S (S n))) (S n + 1)
                     * rsW_QofN (S (S n)))%Q).
    { rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsW_QofN (S (S n))) (S n + 1) 1) eq_refl)).
      change (rsW_qpow_nat (rsW_QofN (S (S n))) 1) with (rsW_QofN (S (S n)) * 1).
      rewrite Qmult_1_r. reflexivity. }
    assert (E3 : (rsW_qpow_nat (rsWrho M) M
                  <= rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n + 1))%Q).
    { pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_inter_lo M (S n) 1 HM ltac:(lia)
                    ltac:(lia)) eq_refl)) as H.
      rewrite Nat.mul_1_r in H. exact H. }
    assert (E4 : (rsW_qpow_nat (rsW_QofN (S n)) (S n + 1)
                  * rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n + 1)
                  == rsW_qpow_nat (rsW_QofN (S (S n))) (S n + 1))%Q).
    { pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_shift_pow (S n) (S n + 1)
                    ltac:(lia)) eq_refl)) as H.
      rewrite (Qmult_comm (rsW_qpow_nat (rsW_QofN (S n)) (S n + 1))
               (rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n + 1))). exact H. }
    (* the chain *)
    pose proof (Qmult_le_compat_nonneg (rsWF (S n) * rsW_qpow_nat (rsWrho M) (M * n))
                  (rsW_qpow_nat (rsW_QofN (S n)) (S n + 1))
                  (rsW_qpow_nat (rsWrho M) M)
                  (rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n + 1))
                  ltac:(split; [ apply Qmult_le_0_compat; lra | lra ])
                  ltac:(split; lra)) as H1.
    rewrite E4 in H1.
    pose proof (Qmult_le_compat_r _ _ (rsW_QofN (S (S n))) H1 ltac:(lra)) as H2.
    rewrite <- E5 in H2.
    rewrite E1, E2.
    replace (S (S n) + 1)%nat with (S n + 1 + 1)%nat by lia.
    setoid_replace (rsWF (S n) * rsW_QofN (S (S n))
                    * (rsW_qpow_nat (rsWrho M) (M * n) * rsW_qpow_nat (rsWrho M) M))
      with (rsWF (S n) * rsW_qpow_nat (rsWrho M) (M * n) * rsW_qpow_nat (rsWrho M) M
            * rsW_QofN (S (S n))) by ring.
    exact H2.
(* GRADE: C *) Qed.

(* Chebyshev, lower side: for n >= 1, n ^ n <= n ! * rho ^ ((M + 1) (n - 1)). *)
Lemma rsW_cheb_lo_S : forall (M n : nat), (1 <= M)%nat ->
    rsWQleT' (rsW_qpow_nat (rsW_QofN (S n)) (S n))
             (rsWF (S n) * rsW_qpow_nat (rsWrho M) ((M + 1) * n)).
Proof.
  intros M n HM. induction n as [| n IH].
  - apply rsW_le_imp_qleT. rewrite Nat.mul_0_r. apply Qle_refl.
  - apply rsW_le_imp_qleT.
    (* order facts *)
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_PQ (S n) 1 ltac:(lia) ltac:(lia)) eq_refl)) as HbaseP.
    pose proof ltac:(rsWlt (rsWrho_pos M HM)) as Hbase.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ IH eq_refl)) as IHl.
    pose proof ltac:(rsWlt (rsWqN_pos (S n) ltac:(lia))) as HS1.
    pose proof ltac:(rsWlt (rsWqN_pos (S (S n)) ltac:(lia))) as HS2.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsWrho M) ((M + 1) * n)
                  ltac:(lra)) eq_refl)) as HR.
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsW_QofN (S n)) (S n)
                  ltac:(lra)) eq_refl)) as HP1.
    pose proof ltac:(rsWlt (rsWpw_pos (rsWrho M) (M + 1)
                  ltac:(lra))) as Hr.
    (* shape facts *)
    assert (E1 : (rsWF (S (S n)) == rsWF (S n) * rsW_QofN (S (S n)))%Q)
      by (exact (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWF_step (S n)) eq_refl))).
    assert (E2 : (rsW_qpow_nat (rsWrho M) ((M + 1) * S n)
                  == rsW_qpow_nat (rsWrho M) ((M + 1) * n)
                     * rsW_qpow_nat (rsWrho M) (M + 1))%Q).
    { rewrite (f_equal (rsW_qpow_nat (rsWrho M)) (Nat.mul_succ_r (M + 1) n)).
      apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsWrho M) ((M + 1) * n) (M + 1)) eq_refl)). }
    assert (E6 : (rsW_qpow_nat (rsW_QofN (S (S n))) (S (S n))
                  == rsW_qpow_nat (rsW_QofN (S (S n))) (S n)
                     * rsW_QofN (S (S n)))%Q).
    { rewrite <- (f_equal (rsW_qpow_nat (rsW_QofN (S (S n)))) (Nat.add_1_r (S n))).
      rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsW_QofN (S (S n))) (S n) 1) eq_refl)).
      change (rsW_qpow_nat (rsW_QofN (S (S n))) 1) with (rsW_QofN (S (S n)) * 1).
      rewrite Qmult_1_r. reflexivity. }
    assert (E3 : (rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n)
                  <= rsW_qpow_nat (rsWrho M) (M + 1))%Q).
    { pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_inter_hi M (S n) 1 HM ltac:(lia)
                    ltac:(lia)) eq_refl)) as H.
      rewrite Nat.mul_1_r in H. exact H. }
    assert (E4 : (rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n)
                  * rsW_qpow_nat (rsW_QofN (S n)) (S n)
                  == rsW_qpow_nat (rsW_QofN (S (S n))) (S n))%Q)
      by (exact (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_shift_pow (S n) (S n) ltac:(lia)) eq_refl))).
    (* the chain: the power of k + 1 read through the shift is under
       rho ^ (M + 1) times the power of k; then the induction premise,
       then one more factor k + 1 *)
    pose proof (Qmult_le_compat_r (rsW_qpow_nat (1 + rsWiq 1 (S n)) (S n))
                  (rsW_qpow_nat (rsWrho M) (M + 1))
                  (rsW_qpow_nat (rsW_QofN (S n)) (S n)) E3 HP1) as H1.
    rewrite E4 in H1.
    pose proof (Qmult_le_compat_r (rsW_qpow_nat (rsW_QofN (S n)) (S n))
                  (rsWF (S n) * rsW_qpow_nat (rsWrho M) ((M + 1) * n))
                  (rsW_qpow_nat (rsWrho M) (M + 1)) IHl ltac:(lra)) as H2.
    pose proof (Qmult_le_compat_r _ _ (rsW_QofN (S (S n))) H2 ltac:(lra)) as H3.
    pose proof (Qmult_le_compat_r _ _ (rsW_QofN (S (S n))) H1 ltac:(lra)) as H4.
    rewrite E6.
    apply (Qle_trans _ (rsW_qpow_nat (rsWrho M) (M + 1)
             * rsW_qpow_nat (rsW_QofN (S n)) (S n)
             * rsW_QofN (S (S n)))).
    + exact H4.
    + apply (Qle_trans _ (rsWF (S n) * rsW_qpow_nat (rsWrho M) ((M + 1) * n)
               * rsW_qpow_nat (rsWrho M) (M + 1)
               * rsW_QofN (S (S n)))).
      * setoid_replace (rsW_qpow_nat (rsWrho M) (M + 1)
                          * rsW_qpow_nat (rsW_QofN (S n)) (S n)
                          * rsW_QofN (S (S n)))
          with (rsW_qpow_nat (rsW_QofN (S n)) (S n)
                * rsW_qpow_nat (rsWrho M) (M + 1)
                * rsW_QofN (S (S n))) by ring.
        exact H3.
      * rewrite E1, E2.
        setoid_replace (rsWF (S n) * rsW_qpow_nat (rsWrho M) ((M + 1) * n)
                          * rsW_qpow_nat (rsWrho M) (M + 1)
                          * rsW_QofN (S (S n)))
          with (rsWF (S n) * rsW_QofN (S (S n))
                * (rsW_qpow_nat (rsWrho M) ((M + 1) * n)
                   * rsW_qpow_nat (rsWrho M) (M + 1))) by ring.
        apply Qle_refl.
(* GRADE: C *) Qed.


(* ==================== cores at a rational argument ==================== *)

(* The power of a power. *)
Lemma rsWpw_mul : forall (q : Q) (a b : nat),
    rsWQeqT' (rsW_qpow_nat (rsW_qpow_nat q a) b) (rsW_qpow_nat q (a * b)).
Proof.
  intros q a b. apply rsW_qeqT_of. induction b as [| b IH]; cbn [rsW_qpow_nat].
  - replace (a * 0)%nat with 0%nat by lia. reflexivity.
  - rewrite Nat.mul_succ_r.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add q (a * b) a) eq_refl)), IH. ring.
(* GRADE: M *) Qed.

(* The k-th power of a product inequality. *)
Lemma rsWpw_mono_prod : forall (a1 a2 b1 b2 : Q) (k : nat),
    (0 <= a1 * a2 <= b1 * b2)%Q ->
    rsWQleT' (rsW_qpow_nat a1 k * rsW_qpow_nat a2 k)
             (rsW_qpow_nat b1 k * rsW_qpow_nat b2 k).
Proof.
  intros a1 a2 b1 b2 k H. apply rsW_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono (a1 * a2) (b1 * b2) k H) eq_refl)) as Hm.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod a1 a2 k) eq_refl)) as E1.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod b1 b2 k) eq_refl)) as E2.
  rewrite <- E1, <- E2. exact Hm.
(* GRADE: M *) Qed.

(* An inequality survives multiplication by a nonnegative factor, on
   either side. *)
Lemma rsW_le_scale_l : forall (z a b : Q), (0 <= z)%Q -> (a <= b)%Q ->
    rsWQleT' (z * a) (z * b).
Proof.
  intros z a b Hz H. apply rsW_le_imp_qleT.
  pose proof (Qmult_le_compat_r a b z H Hz) as Hq.
  rewrite (Qmult_comm a z), (Qmult_comm b z) in Hq. exact Hq.
(* GRADE: M *) Qed.

Lemma rsW_le_scale_r : forall (z a b : Q), (0 <= z)%Q -> (a <= b)%Q ->
    rsWQleT' (a * z) (b * z).
Proof.
  intros z a b Hz H. apply rsW_le_imp_qleT. apply Qmult_le_compat_r.
  - exact H.
  - exact Hz.
(* GRADE: M *) Qed.

(* The carrier bounds with the index n >= 1 in plain form. *)
Lemma rsW_cheb_up : forall (M n : nat), (1 <= M)%nat -> (1 <= n)%nat ->
    rsWQleT' (rsWF n * rsW_qpow_nat (rsWrho M) (M * (n - 1)))
             (rsW_qpow_nat (rsW_QofN n) (n + 1)).
Proof.
  intros M n HM Hn. destruct n as [| n0].
  - exfalso. lia.
  - replace (S n0 - 1)%nat with n0%nat by lia. apply rsW_cheb_up_S. exact HM.
(* GRADE: M *) Qed.

Lemma rsW_cheb_lo : forall (M n : nat), (1 <= M)%nat -> (1 <= n)%nat ->
    rsWQleT' (rsW_qpow_nat (rsW_QofN n) n)
             (rsWF n * rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1))).
Proof.
  intros M n HM Hn. destruct n as [| n0].
  - exfalso. lia.
  - replace (S n0 - 1)%nat with n0%nat by lia. apply rsW_cheb_lo_S. exact HM.
(* GRADE: M *) Qed.

(* ---- identities of the ratio carrier ---- *)

Lemma rsWiq_pos : forall (a b : nat), (1 <= a)%nat -> (1 <= b)%nat -> rsWQltT 0 (rsWiq a b).
Proof.
  intros a b Ha Hb. apply rsW_lt_imp_qltT. unfold rsWiq, Qdiv.
  pose proof ltac:(rsWlt (rsWqN_pos a Ha)) as Ha0.
  pose proof ltac:(rsWlt (rsWqN_pos b Hb)) as Hb0.
  pose proof (Qinv_lt_0_compat (rsW_QofN b) ltac:(lra)) as Hinv.
  exact (Qmult_lt_0_compat _ _ Ha0 Hinv).
(* GRADE: M *) Qed.

Lemma rsWiq_cancel : forall (a k : nat), (1 <= k)%nat ->
    rsWQeqT' (rsWiq (a * k) k) (rsW_QofN a).
Proof.
  intros a k Hk. apply rsW_qeqT_of. unfold rsWiq.
  pose proof ltac:(rsWlt (rsWqN_pos k Hk)) as Hk0.
  assert (Hne : ~ (rsW_QofN k == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_mul a k) eq_refl)). field. exact Hne.
(* GRADE: M *) Qed.

Lemma rsWiq_self : forall (a : nat), (1 <= a)%nat -> rsWQeqT' (rsWiq a a) 1.
Proof.
  intros a Ha. apply rsW_qeqT_of. unfold rsWiq.
  pose proof ltac:(rsWlt (rsWqN_pos a Ha)) as Ha0.
  assert (Hne : ~ (rsW_QofN a == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  field. exact Hne.
(* GRADE: M *) Qed.

Lemma rsWiq_add : forall a b c : nat,
    rsWQeqT' (rsWiq (a + b) c) (rsWiq a c + rsWiq b c).
Proof.
  intros a b c. apply rsW_qeqT_of. unfold rsWiq.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_add a b) eq_refl)). unfold Qdiv. rewrite Qmult_plus_distr_l. reflexivity.
(* GRADE: M *) Qed.

Lemma rsWiq_den_mul : forall (a b c : nat), (1 <= b)%nat -> (1 <= c)%nat ->
    rsWQeqT' (rsWiq a (b * c)) (rsWiq a c / rsW_QofN b).
Proof.
  intros a b c Hb Hc. apply rsW_qeqT_of. unfold rsWiq.
  pose proof ltac:(rsWlt (rsWqN_pos b Hb)) as Hb0.
  pose proof ltac:(rsWlt (rsWqN_pos c Hc)) as Hc0.
  assert (Hnb : ~ (rsW_QofN b == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  assert (Hnc : ~ (rsW_QofN c == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_mul b c) eq_refl)).
  field. repeat split; assumption.
(* GRADE: M *) Qed.

(* 1 + a / (b c) == (a + b c) / c / b. *)
Lemma rsWiq_step : forall (a b c : nat), (1 <= b)%nat -> (1 <= c)%nat ->
    rsWQeqT' (1 + rsWiq a (b * c)) (rsWiq (a + b * c) c / rsW_QofN b).
Proof.
  intros a b c Hb Hc. apply rsW_qeqT_of.
  assert (E1 : (1 + rsWiq a (b * c) == rsWiq a (b * c) + rsWiq (b * c) (b * c))%Q).
  { rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_self (b * c) ltac:(nia)) eq_refl)). ring. }
  assert (E2 : (rsWiq a (b * c) + rsWiq (b * c) (b * c) == rsWiq (a + b * c) (b * c))%Q).
  { rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_add a (b * c) (b * c)) eq_refl)). reflexivity. }
  assert (E3 : (rsWiq (a + b * c) (b * c) == rsWiq (a + b * c) c / rsW_QofN b)%Q)
    by (exact (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_den_mul (a + b * c) b c Hb Hc) eq_refl))).
  rewrite E1, E2, E3.
  reflexivity.
(* GRADE: M *) Qed.

(* ---- the interlacing facts at a rational y = E / k with floor n ---- *)

Lemma rsW_inter_y_lo : forall (M n k E : nat), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k < E)%nat -> (E < (n + 1) * k)%nat ->
    rsWQleT' (rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
             (rsW_qpow_nat (rsWiq E k / rsW_QofN n) E).
Proof.
  intros M n k E HM Hn Hk Hlo Hhi.
  pose proof (rsW_inter_lo M (n * k) (E - n * k) HM ltac:(lia) ltac:(nia)) as H.
  replace (n * k + (E - n * k))%nat with E in H by lia.
  assert (Eb : (1 + rsWiq (E - n * k) (n * k) == rsWiq E k / rsW_QofN n)%Q).
  { pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_step (E - n * k) n k ltac:(lia) ltac:(lia)) eq_refl)) as Es.
    replace (E - n * k + n * k)%nat with E in Es by lia. exact Es. }
  pose proof (rsWpw_compat (1 + rsWiq (E - n * k) (n * k)) (rsWiq E k / rsW_QofN n) E Eb) as Hc.
  apply rsW_le_imp_qleT. rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ Hc eq_refl)).
  rsWle. exact H.
(* GRADE: M *) Qed.

Lemma rsW_inter_y_hi : forall (M n k E : nat), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k < E)%nat -> (E < (n + 1) * k)%nat ->
    rsWQleT' (rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k))
             (rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))).
Proof.
  intros M n k E HM Hn Hk Hlo Hhi.
  pose proof (rsW_inter_hi M (n * k) (E - n * k) HM ltac:(lia) ltac:(nia)) as H.
  assert (Eb : (1 + rsWiq (E - n * k) (n * k) == rsWiq E k / rsW_QofN n)%Q).
  { pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_step (E - n * k) n k ltac:(lia) ltac:(lia)) eq_refl)) as Es.
    replace (E - n * k + n * k)%nat with E in Es by lia. exact Es. }
  pose proof (rsWpw_compat (1 + rsWiq (E - n * k) (n * k)) (rsWiq E k / rsW_QofN n) (n * k) Eb) as Hc.
  apply rsW_le_imp_qleT. rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ Hc eq_refl)).
  rsWle. exact H.
(* GRADE: M *) Qed.

(* A ratio of natural values is above one when the denominator does not
   exceed the numerator. *)
Lemma rsW_base_div : forall (a b : nat), (1 <= b)%nat -> (b <= a)%nat ->
    rsWQleT' 1 (rsWiq a b).
Proof.
  intros a b Hb Hba. apply rsW_le_imp_qleT. unfold rsWiq.
  pose proof ltac:(rsWlt (rsWqN_pos b Hb)) as Hb0.
  apply Qle_shift_div_l.
  - exact Hb0.
  - rewrite Qmult_1_l. exact (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_monoT _ _ Hba) eq_refl)).
(* GRADE: M *) Qed.

(* ---- the two cores: y = E / k with floor n, n <= y < n + 1 ---- *)

(* Core, upper side: n ^ ((n + 1) k) * rho ^ (M (E - n k)) <= y ^ E * x ^ k. *)
Lemma rsW_core_up : forall (M n k E : nat) (x : Q), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k <= E)%nat -> (E < (n + 1) * k)%nat -> (rsW_QofN n <= x)%Q ->
    rsWQleT' (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
              * rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
             (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat x k).
Proof.
  intros M n k E x HM Hn Hk Hnk HEnk Hnx.
  apply rsW_le_imp_qleT.
  pose proof ltac:(rsWlt (rsWrho_pos M HM)) as Hbase.
  pose proof ltac:(rsWlt (rsWqN_pos n Hn)) as Hn0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_ge1T n Hn) eq_refl)) as Hn1.
  pose proof ltac:(rsWlt (rsWiq_pos E k ltac:(lia) ltac:(lia))) as Hy0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_div E k ltac:(lia) ltac:(nia)) eq_refl)) as Hy1.
  destruct (Nat.eq_dec E (n * k)) as [Hz | Hz].
  - subst E. rewrite Nat.sub_diag, Nat.mul_0_r. cbn [rsW_qpow_nat]. rewrite Qmult_1_r.
    assert (Ey : (rsWiq (n * k) k == rsW_QofN n)%Q)
      by (exact (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_cancel n k ltac:(lia)) eq_refl))).
    pose proof (rsWpw_compat (rsWiq (n * k) k) (rsW_QofN n) (n * k) Ey) as Hc.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ Hc eq_refl)).
    (* the tail power of n is under the power of x *)
    assert (Hkx : (rsW_qpow_nat (rsW_QofN n) k <= rsW_qpow_nat x k)%Q)
      by (rsWle; apply rsWpw_mono; lra).
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsW_QofN n) (n * k)
                  ltac:(lra)) eq_refl)) as HNk.
    (* n ^ ((n + 1) k) == n ^ (n k) * n ^ k *)
    assert (Heq0 : ((n + 1) * k = n * k + k)%nat) by lia.
    assert (E0 : (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
                  == rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat (rsW_QofN n) k)%Q).
    { rewrite (f_equal (rsW_qpow_nat (rsW_QofN n)) Heq0).
      apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsW_QofN n) (n * k) k) eq_refl)). }
    rewrite E0.
    apply (Qle_trans _ (rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x k)).
    + rsWle. apply (rsW_le_scale_l (rsW_qpow_nat (rsW_QofN n) (n * k)) _ _ ltac:(lra)).
      exact Hkx.
    + apply Qle_refl.
  - pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_inter_y_lo M n k E HM Hn Hk
                  ltac:(lia) ltac:(lia)) eq_refl)) as Hlo.
    assert (Hne : ~ (rsW_QofN n == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
    pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_div_mul (rsWiq E k) (rsW_QofN n) E Hne) eq_refl)) as Es.
    assert (HN : (0 <= rsW_qpow_nat (rsW_QofN n) ((n + 1) * k))%Q)
      by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact Hn0).
    assert (HNj : (0 < rsW_qpow_nat (rsW_QofN n) ((n + 1) * k - E))%Q)
      by (rsWltT; apply rsWpw_pos; exact Hn0).
    assert (HyE : (0 < rsW_qpow_nat (rsWiq E k) E)%Q)
      by (rsWltT; apply rsWpw_pos; exact Hy0).
    (* the interlacing bound, copied on the left of both sides *)
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_l
                  (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k))
                  (rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
                  (rsW_qpow_nat (rsWiq E k / rsW_QofN n) E) ltac:(lra) Hlo) eq_refl)) as H1.
    (* the regrouping of the product *)
    assert (Heq : ((n + 1) * k = E + ((n + 1) * k - E))%nat) by lia.
    assert (E2 : (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
                  * rsW_qpow_nat (rsWiq E k / rsW_QofN n) E
                  == rsW_qpow_nat (rsWiq E k) E
                     * rsW_qpow_nat (rsW_QofN n) ((n + 1) * k - E))%Q).
    { rewrite (f_equal (rsW_qpow_nat (rsW_QofN n)) Heq).
      rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsW_QofN n) E ((n + 1) * k - E)) eq_refl)).
      rewrite <- Es. ring. }
    (* the truncated tail stays under x ^ k *)
    assert (Hjk : (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k - E)
                   <= rsW_qpow_nat x k)%Q).
    { apply (Qle_trans _ (rsW_qpow_nat x ((n + 1) * k - E))).
      - rsWle. apply rsWpw_mono. lra.
      - rsWle. apply rsWpw_mono_exp.
        + lra.
        + lia. }
    pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_r (rsW_qpow_nat (rsWiq E k) E)
                  _ _ ltac:(lra) Hjk) eq_refl)) as H3.
    (* compose *)
    apply (Qle_trans _ (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
             * rsW_qpow_nat (rsWiq E k / rsW_QofN n) E)).
    + exact H1.
    + rewrite E2.
      setoid_replace (rsW_qpow_nat (rsWiq E k) E
                        * rsW_qpow_nat (rsW_QofN n) ((n + 1) * k - E))
        with (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k - E)
              * rsW_qpow_nat (rsWiq E k) E) by ring.
      setoid_replace (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat x k)
        with (rsW_qpow_nat x k * rsW_qpow_nat (rsWiq E k) E) by ring.
      exact H3.
(* GRADE: C *) Qed.

(* Core, lower side: y ^ E <= n ^ (n k) * x ^ k * rho ^ ((M + 1) (E - n k)). *)
Lemma rsW_core_dn : forall (M n k E : nat) (x : Q), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k <= E)%nat -> (E < (n + 1) * k)%nat -> (rsWiq E k <= x)%Q ->
    rsWQleT' (rsW_qpow_nat (rsWiq E k) E)
             (rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x k
              * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))).
Proof.
  intros M n k E x HM Hn Hk Hnk HEnk Hyx.
  apply rsW_le_imp_qleT.
  pose proof ltac:(rsWlt (rsWrho_pos M HM)) as Hbase.
  pose proof ltac:(rsWlt (rsWqN_pos n Hn)) as Hn0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_ge1T n Hn) eq_refl)) as Hn1.
  pose proof ltac:(rsWlt (rsWiq_pos E k ltac:(lia) ltac:(lia))) as Hy0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_div E k ltac:(lia) ltac:(nia)) eq_refl)) as Hy1.
  assert (HN : (0 <= rsW_qpow_nat (rsW_QofN n) (n * k))%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact Hn0).
  assert (Hxk : (0 <= rsW_qpow_nat x k)%Q) by (rsWle; apply rsWpw_nonneg; lra).
  destruct (Nat.eq_dec E (n * k)) as [Hz | Hz].
  - subst E. rewrite Nat.sub_diag, Nat.mul_0_r. cbn [rsW_qpow_nat].
    assert (Ey : (rsWiq (n * k) k == rsW_QofN n)%Q)
      by (exact (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_cancel n k ltac:(lia)) eq_refl))).
    pose proof (rsWpw_compat (rsWiq (n * k) k) (rsW_QofN n) (n * k) Ey) as Hc.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ Hc eq_refl)).
    (* n ^ (n k) <= n ^ (n k) * x ^ k, the latter written with a unit factor *)
    rewrite Qmult_1_r.
    apply (Qle_trans _ (rsW_qpow_nat (rsW_QofN n) (n * k) * 1)).
    + rewrite Qmult_1_r. apply Qle_refl.
    + rsWle. apply (rsW_le_scale_l (rsW_qpow_nat (rsW_QofN n) (n * k)) _ _ ltac:(lra)).
      rsWle. apply rsWpw_ge1. lra.
  - pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_inter_y_hi M n k E HM Hn Hk
                  ltac:(lia) ltac:(lia)) eq_refl)) as Hhi.
    assert (Hne : ~ (rsW_QofN n == 0)%Q) by (ltac:(let Hne := fresh "Hne" in intro Hne; lra)).
    pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_div_mul (rsWiq E k) (rsW_QofN n) (n * k) Hne) eq_refl)) as Es.
    assert (HP : (0 <= rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)))%Q)
      by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; lra).
    assert (Hxt : (0 <= rsW_qpow_nat x (E - n * k))%Q) by (rsWle; apply rsWpw_nonneg; lra).
    assert (Hyt : (0 <= rsW_qpow_nat (rsWiq E k) (E - n * k))%Q)
      by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact Hy0).
    (* the quotient power is above one: 1 + (E - n k) / (n k) == y / n *)
    assert (Hyn : (0 < rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k))%Q).
    { pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_div E (n * k) ltac:(nia) Hnk) eq_refl)) as Hb.
      pose proof (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWiq_den_mul E n k ltac:(lia) ltac:(lia)) eq_refl)) as Ed.
      rewrite Ed in Hb.
      pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_ge1 (rsWiq E k / rsW_QofN n) (n * k)
                    ltac:(lra)) eq_refl)) as Hg. lra. }
    (* the identity y ^ E == (y / n) ^ (n k) * n ^ (n k) * y ^ (E - n k) *)
    assert (Heq : (E = n * k + (E - n * k))%nat) by lia.
    assert (Eexp : (rsW_qpow_nat (rsWiq E k) E == rsW_qpow_nat (rsWiq E k) (n * k)
                    * rsW_qpow_nat (rsWiq E k) (E - n * k))%Q).
    { rewrite (f_equal (rsW_qpow_nat (rsWiq E k)) Heq).
      apply (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsWiq E k) (n * k) (E - n * k)) eq_refl)). }
    (* the three comparisons *)
    assert (Hm1 : (rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k)
                   * rsW_qpow_nat (rsW_QofN n) (n * k)
                   * rsW_qpow_nat (rsWiq E k) (E - n * k)
                   <= rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k)
                      * rsW_qpow_nat (rsW_QofN n) (n * k)
                      * rsW_qpow_nat x (E - n * k))%Q).
    { rsWle. apply (rsW_le_scale_l (rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k) * (rsW_qpow_nat (rsW_QofN n) (n * k))) _ _ ltac:(apply Qmult_le_0_compat; lra)).
      rsWle. apply rsWpw_mono. lra. }
    assert (Hm2 : (rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k)
                   * rsW_qpow_nat (rsW_QofN n) (n * k)
                   * rsW_qpow_nat x (E - n * k)
                   <= rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                      * rsW_qpow_nat (rsW_QofN n) (n * k)
                      * rsW_qpow_nat x (E - n * k))%Q).
    { rsWle. apply (rsW_le_scale_r (rsW_qpow_nat x (E - n * k)) _ _ ltac:(lra)).
      rsWle. apply (rsW_le_scale_r (rsW_qpow_nat (rsW_QofN n) (n * k)) _ _ ltac:(lra)).
      apply Hhi. }
    assert (Hm3 : (rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                   * rsW_qpow_nat (rsW_QofN n) (n * k)
                   * rsW_qpow_nat x (E - n * k)
                   <= rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                      * rsW_qpow_nat (rsW_QofN n) (n * k)
                      * rsW_qpow_nat x k)%Q).
    { rsWle. apply (rsW_le_scale_l (rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)) * (rsW_qpow_nat (rsW_QofN n) (n * k))) _ _ ltac:(apply Qmult_le_0_compat; lra)).
      rsWle. apply rsWpw_mono_exp.
      - lra.
      - lia. }
    (* compose *)
    rewrite Eexp.
    rewrite <- Es.
    apply (Qle_trans _ (rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k)
             * rsW_qpow_nat (rsW_QofN n) (n * k)
             * rsW_qpow_nat (rsWiq E k) (E - n * k))).
    + apply Qle_refl.
    + apply (Qle_trans _ (rsW_qpow_nat (rsWiq E k / rsW_QofN n) (n * k)
             * rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x (E - n * k))).
      * exact Hm1.
      * apply (Qle_trans _ (rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
               * rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x (E - n * k))).
        -- exact Hm2.
        -- setoid_replace (rsW_qpow_nat (rsW_QofN n) (n * k)
                            * rsW_qpow_nat x k
                            * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)))
             with (rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                   * rsW_qpow_nat (rsW_QofN n) (n * k)
                   * rsW_qpow_nat x k) by ring.
           exact Hm3.
(* GRADE: C *) Qed.

(* ---- the per-entry inequalities, for either sign of the weight ---- *)

(* Entry, positive weight: y = x / d with floor n, y = E / k:
   n ! ^ k * rho ^ (M (E - k)) * d ^ E <= x ^ (E + k). *)
Lemma rsW_entry_up : forall (M n k E d : nat) (x : Q), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k <= E)%nat -> (E < (n + 1) * k)%nat -> (1 <= d)%nat ->
    (rsW_QofN n <= x)%Q -> (rsWiq E k * rsW_QofN d == x)%Q ->
    rsWQleT' (rsW_qpow_nat (rsWF n) k * rsW_qpow_nat (rsWrho M) (M * (E - k))
              * rsW_qpow_nat (rsW_QofN d) E)
             (rsW_qpow_nat x (E + k)).
Proof.
  intros M n k E d x HM Hn Hk Hnk HEnk Hd Hnx Hxd.
  apply rsW_le_imp_qleT.
  pose proof ltac:(rsWlt (rsWrho_pos M HM)) as Hbase.
  pose proof ltac:(rsWlt (rsWF_pos n)) as HF.
  pose proof ltac:(rsWlt (rsWqN_pos d Hd)) as Hd0.
  assert (Hra : (0 <= rsW_qpow_nat (rsWrho M) (M * (n - 1)))%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; lra).
  assert (Hrb : (0 <= rsW_qpow_nat (rsWrho M) (M * (E - n * k)))%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; lra).
  assert (HdE : (0 <= rsW_qpow_nat (rsW_QofN d) E)%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact Hd0).
  assert (HFk : (0 <= rsW_qpow_nat (rsWF n) k)%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact HF).
  (* Chebyshev, raised to the power k *)
  assert (HC : (rsWF n * rsW_qpow_nat (rsWrho M) (M * (n - 1))
                <= rsW_qpow_nat (rsW_QofN n) (n + 1))%Q)
    by (rsWle; apply rsW_cheb_up; assumption).
  assert (Hc : (rsW_qpow_nat (rsWF n) k * rsW_qpow_nat (rsWrho M) (M * (n - 1) * k)
                <= rsW_qpow_nat (rsW_QofN n) ((n + 1) * k))%Q).
  { pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono_prod (rsWF n)
                  (rsW_qpow_nat (rsWrho M) (M * (n - 1)))
                  (rsW_qpow_nat (rsW_QofN n) (n + 1)) 1 k
                  ltac:(split; [ apply Qmult_le_0_compat; lra | lra ])) eq_refl)) as H.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_unit k) eq_refl)),
            (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mul (rsWrho M) (M * (n - 1)) k) eq_refl)),
            (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mul (rsW_QofN n) (n + 1) k) eq_refl)) in H.
    lra. }
  (* the core *)
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_core_up M n k E x HM Hn Hk Hnk HEnk Hnx) eq_refl)) as Hcu.
  (* the exponent arithmetic *)
  assert (Hsum : ((n - 1) * k + (E - n * k) = E - k)%nat) by nia.
  assert (Heq : (M * (n - 1) * k + M * (E - n * k) = M * (E - k))%nat).
  { rewrite <- (Nat.mul_assoc M (n - 1) k), <- Nat.mul_add_distr_l, Hsum. reflexivity. }
  assert (Eexp : (rsW_qpow_nat (rsWrho M) (M * (n - 1) * k)
                  * rsW_qpow_nat (rsWrho M) (M * (E - n * k))
                  == rsW_qpow_nat (rsWrho M) (M * (E - k)))%Q).
  { rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsWrho M) (M * (n - 1) * k) (M * (E - n * k))) eq_refl)).
    rewrite (f_equal (rsW_qpow_nat (rsWrho M)) Heq). reflexivity. }
  (* the chain: Chebyshev times the interlacing power, the core, then d ^ E *)
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_r
                (rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
                (rsW_qpow_nat (rsWF n) k * rsW_qpow_nat (rsWrho M) (M * (n - 1) * k))
                (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)) ltac:(lra) Hc) eq_refl)) as S1.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_r
                (rsW_qpow_nat (rsW_QofN d) E)
                (rsW_qpow_nat (rsWF n) k * rsW_qpow_nat (rsWrho M) (M * (n - 1) * k)
                 * rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
                (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
                 * rsW_qpow_nat (rsWrho M) (M * (E - n * k))) ltac:(lra) S1) eq_refl)) as S2.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_r
                (rsW_qpow_nat (rsW_QofN d) E)
                (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
                 * rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
                (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat x k) ltac:(lra) Hcu) eq_refl)) as S3.
  (* the end identity: y ^ E * d ^ E == x ^ E *)
  assert (Eend : (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat x k * rsW_qpow_nat (rsW_QofN d) E
                  == rsW_qpow_nat x (E + k))%Q).
  { setoid_replace (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat x k
                      * rsW_qpow_nat (rsW_QofN d) E)
      with (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat (rsW_QofN d) E
            * rsW_qpow_nat x k) by ring.
    rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod (rsWiq E k) (rsW_QofN d) E) eq_refl)).
    rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_compat (rsWiq E k * rsW_QofN d) x E Hxd) eq_refl)).
    rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add x E k) eq_refl)). reflexivity. }
  (* compose *)
  rewrite <- Eexp.
  apply (Qle_trans _ (rsW_qpow_nat (rsW_QofN n) ((n + 1) * k)
           * rsW_qpow_nat (rsWrho M) (M * (E - n * k))
           * rsW_qpow_nat (rsW_QofN d) E)).
  - apply (Qle_trans _ (rsW_qpow_nat (rsWF n) k
           * rsW_qpow_nat (rsWrho M) (M * (n - 1) * k)
           * rsW_qpow_nat (rsWrho M) (M * (E - n * k))
           * rsW_qpow_nat (rsW_QofN d) E)).
    + setoid_replace (rsW_qpow_nat (rsWF n) k
                        * (rsW_qpow_nat (rsWrho M) (M * (n - 1) * k)
                           * rsW_qpow_nat (rsWrho M) (M * (E - n * k)))
                        * rsW_qpow_nat (rsW_QofN d) E)
        with (rsW_qpow_nat (rsWF n) k
              * rsW_qpow_nat (rsWrho M) (M * (n - 1) * k)
              * rsW_qpow_nat (rsWrho M) (M * (E - n * k))
              * rsW_qpow_nat (rsW_QofN d) E) by ring.
      apply Qle_refl.
    + exact S2.
  - apply (Qle_trans _ (rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat x k
           * rsW_qpow_nat (rsW_QofN d) E)).
    + exact S3.
    + rewrite <- Eend. apply Qle_refl.
(* GRADE: C *) Qed.

(* Entry, negative weight: x ^ E <= n ! ^ k * rho ^ ((M + 1) (E - k)) * d ^ E * x ^ k. *)
Lemma rsW_entry_dn : forall (M n k E d : nat) (x : Q), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k <= E)%nat -> (E < (n + 1) * k)%nat -> (1 <= d)%nat ->
    (rsW_QofN n <= x)%Q -> (rsWiq E k * rsW_QofN d == x)%Q ->
    rsWQleT' (rsW_qpow_nat x E)
             (rsW_qpow_nat (rsWF n) k * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - k))
              * rsW_qpow_nat (rsW_QofN d) E * rsW_qpow_nat x k).
Proof.
  intros M n k E d x HM Hn Hk Hnk HEnk Hd Hnx Hxd.
  apply rsW_le_imp_qleT.
  pose proof ltac:(rsWlt (rsWrho_pos M HM)) as Hbase.
  pose proof ltac:(rsWlt (rsWF_pos n)) as HF.
  pose proof ltac:(rsWlt (rsWqN_pos d Hd)) as Hd0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWqN_ge1T d Hd) eq_refl)) as Hd1.
  assert (Hra : (0 <= rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1)))%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; lra).
  assert (Hrb : (0 <= rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)))%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; lra).
  assert (HFk : (0 <= rsW_qpow_nat (rsWF n) k)%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact HF).
  pose proof ltac:(rsWlt (rsWiq_pos E k ltac:(lia) ltac:(lia))) as Hy0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_base_div E k ltac:(lia) ltac:(nia)) eq_refl)) as Hy1.
  (* y <= x, since y * d == x with d >= 1 *)
  assert (Hyx : (rsWiq E k <= x)%Q).
  { pose proof (Qmult_le_compat_r 1 (rsW_QofN d) (rsWiq E k) ltac:(lra) ltac:(lra)) as Hq.
    lra. }
  (* Chebyshev, raised to the power k *)
  assert (HC : (rsW_qpow_nat (rsW_QofN n) n
                <= rsWF n * rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1)))%Q)
    by (rsWle; apply rsW_cheb_lo; assumption).
  pose proof ltac:(rsWlt (rsWqN_pos n Hn)) as Hn0.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_nonneg (rsW_QofN n) n ltac:(lra)) eq_refl)) as HNn.
  assert (Hc : (rsW_qpow_nat (rsW_QofN n) (n * k)
                <= rsW_qpow_nat (rsWF n) k
                   * rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1) * k))%Q).
  { pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mono_prod (rsW_qpow_nat (rsW_QofN n) n) 1
                  (rsWF n) (rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1))) k
                  ltac:(split; [ lra | lra ])) eq_refl)) as H.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_unit k) eq_refl)),
            (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mul (rsWrho M) ((M + 1) * (n - 1)) k) eq_refl)),
            (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_mul (rsW_QofN n) n k) eq_refl)) in H.
    lra. }
  (* the core *)
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_core_dn M n k E x HM Hn Hk Hnk HEnk Hyx) eq_refl)) as Hcd.
  (* the exponent arithmetic *)
  assert (Hsum : ((n - 1) * k + (E - n * k) = E - k)%nat) by nia.
  assert (Heq : ((M + 1) * (n - 1) * k + (M + 1) * (E - n * k) = (M + 1) * (E - k))%nat).
  { rewrite <- (Nat.mul_assoc (M + 1) (n - 1) k), <- Nat.mul_add_distr_l, Hsum. reflexivity. }
  assert (Eexp : (rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1) * k)
                  * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                  == rsW_qpow_nat (rsWrho M) ((M + 1) * (E - k)))%Q).
  { rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_add (rsWrho M) ((M + 1) * (n - 1) * k)
                  ((M + 1) * (E - n * k))) eq_refl)).
    rewrite (f_equal (rsW_qpow_nat (rsWrho M)) Heq). reflexivity. }
  (* the chain: the core, Chebyshev, then d ^ E *)
  assert (HdE : (0 <= rsW_qpow_nat (rsW_QofN d) E)%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; exact Hd0).
  assert (Hxk : (0 <= rsW_qpow_nat x k)%Q) by (rsWle; apply rsWpw_nonneg; lra).
  assert (HR : (0 <= rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)))%Q)
    by (apply Qlt_le_weak; rsWltT; apply rsWpw_pos; lra).
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_r
                (rsW_qpow_nat (rsW_QofN d) E)
                (rsW_qpow_nat (rsWiq E k) E)
                (rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x k
                 * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)))
                HdE Hcd) eq_refl)) as S1.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsW_le_scale_r
                (rsW_qpow_nat x k * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                 * rsW_qpow_nat (rsW_QofN d) E)
                (rsW_qpow_nat (rsW_QofN n) (n * k))
                (rsW_qpow_nat (rsWF n) k * rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1) * k))
                ltac:(apply Qmult_le_0_compat; [ apply Qmult_le_0_compat; lra | lra ]) Hc) eq_refl)) as S2.
  (* the start identity: x ^ E == y ^ E * d ^ E *)
  assert (Estart : (rsW_qpow_nat x E
                   == rsW_qpow_nat (rsWiq E k) E * rsW_qpow_nat (rsW_QofN d) E)%Q).
  { rewrite <- (proj1 (Qeq_bool_iff _ _) (rsW_transport rsW_is_true _ _ (rsWpw_prod (rsWiq E k) (rsW_QofN d) E) eq_refl)).
    symmetry. apply (proj1 (Qeq_bool_iff _ _)).
    exact (rsW_transport rsW_is_true _ _ (rsWpw_compat (rsWiq E k * rsW_QofN d) x E Hxd) eq_refl). }
  (* compose *)
  rewrite Estart.
  rewrite <- Eexp.
  apply (Qle_trans _ (rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x k
           * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
           * rsW_qpow_nat (rsW_QofN d) E)).
  - exact S1.
  - setoid_replace (rsW_qpow_nat (rsW_QofN n) (n * k) * rsW_qpow_nat x k
                      * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                      * rsW_qpow_nat (rsW_QofN d) E)
      with (rsW_qpow_nat (rsW_QofN n) (n * k)
            * (rsW_qpow_nat x k
               * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
               * rsW_qpow_nat (rsW_QofN d) E)) by ring.
    apply (Qle_trans _ (rsW_qpow_nat (rsWF n) k
             * rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1) * k)
             * (rsW_qpow_nat x k
                * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                * rsW_qpow_nat (rsW_QofN d) E))).
    + exact S2.
    + setoid_replace (rsW_qpow_nat (rsWF n) k
                        * (rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1) * k)
                           * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k)))
                        * rsW_qpow_nat (rsW_QofN d) E
                        * rsW_qpow_nat x k)
        with (rsW_qpow_nat (rsWF n) k
              * rsW_qpow_nat (rsWrho M) ((M + 1) * (n - 1) * k)
              * (rsW_qpow_nat x k
                 * rsW_qpow_nat (rsWrho M) ((M + 1) * (E - n * k))
                 * rsW_qpow_nat (rsW_QofN d) E)) by ring.
      apply Qle_refl.
(* GRADE: C *) Qed.
