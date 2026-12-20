(* Mission.  The von Mangoldt weight and the factorial certificate face of
   the weighted track: the running exponential carrier of the Chebyshev
   sum, the certified artanh bracket pair of its logarithmic reading, the
   divisibility kit with boolean primality, the von Mangoldt weight Lambda
   and its floor-product identity T.eq_sum_Lambda, the factorial
   certificate table with its kernel-pinned numerator values, the scaled
   weight sum, the weighted difference bound of the psi track, and the
   balanced factorial majorant with its signed weight sums.
   Dependencies.  The standard library; the support module
     cwb_rs_weighted_support.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement closes in a Set-carried comparison
     carrier (Leibniz identity, boolean order tests, product, sum and
     sigma pairs); premises may carry standard-library propositions, and
     the module is free of axiom carriers, proof abandonment and
     classical imports; every proof carries its grade marker before the
     closing tactic.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order after cwb_rs_weighted_support. *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia Lqa.
From Stdlib Require Import Permutation.

(* The support module of the weighted face: self-contained, Stdlib only. *)
Require Import cwb_rs_weighted_support.

Open Scope Q_scope.

(* ==================== Set-carried Leibniz identity ==================== *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* ==================== Set-carried nat comparison carriers ==================== *)

(* Set-carried boolean equality on the naturals: an inhabitant of
   rsTnatEqT n m exists exactly when the boolean test Nat.eqb n m
   reduces to true, and the witness is pinned by the Set-carried
   Leibniz identity Id, whose extraction carries a real face. *)
Definition rsTnatEqT (n m : nat) : Set :=
  Id (Nat.eqb n m) true.

(* The <= twin, written in the same identity-pinned pattern. *)
Definition rsTnatLeT (n m : nat) : Set :=
  Id (Nat.leb n m) true.

(* Set-carried divisibility, and strict order on the naturals, in the
   same identity-pinned pattern. *)
Definition rsTnatDvdT (a b : nat) : Set :=
  Id (Nat.eqb (b mod a) 0) true.
Definition rsTnatLtT (n m : nat) : Set :=
  Id (Nat.ltb n m) true.

Lemma rsTnatDvdT_of_dvd : forall a b : nat, Nat.divide a b -> rsTnatDvdT a b.
Proof.
  intros a b H.
  assert (He : Nat.eqb (b mod a) 0 = true).
  { destruct H as [q Hq]. rewrite Hq at 1.
    rewrite Nat.Div0.mod_mul. reflexivity. }
  unfold rsTnatDvdT. rewrite He. apply id_refl.
(* GRADE: T *)
Qed.

Lemma rsTnatLtT_of_lt : forall n m : nat, (n < m)%nat -> rsTnatLtT n m.
Proof.
  intros n m H. unfold rsTnatLtT. rewrite (proj2 (Nat.ltb_lt n m) H).
  apply id_refl.
(* GRADE: C *)
Qed.

(* Bridges between the Set-carried faces and their boolean tests. *)
Lemma rsTnatEqT_of_eq : forall n m : nat, n = m -> rsTnatEqT n m.
Proof.
  intros n m H. unfold rsTnatEqT.
  rewrite H, Nat.eqb_refl.
  apply id_refl.
(* GRADE: C *)
Qed.

Lemma rsTnatLeT_of_le : forall n m : nat, (n <= m)%nat -> rsTnatLeT n m.
Proof.
  intros n m H. unfold rsTnatLeT.
  rewrite (proj2 (Nat.leb_le n m) H).
  apply id_refl.
(* GRADE: C *)
Qed.


(* ==================== the registered face T ==================== *)

(* The donor face name T (Chebyshev.lean, line 29) is registered as the
   nat-grain carrier of this leaf: T n is the exponential carrier of
   the donor running sum, the running product of 1..n.  Real-layer
   reading (annotation): exp(T n) = n!, and the certified Q bracket
   pair rsT_lb / rsT_ub of this leaf encloses the additive layer, the
   sum of log k over k = 1..n, at every series depth K.  The carrier
   constant and its pins are registered at the file end in the module
   family T, so that the carrier name T and the dotted roster names
   of this module (T.eq_sum_Lambda) are both resolvable. *)

(* Boolean truth and falsehood as type-level predicates, and transport
   along the Set-carried Leibniz identity: the definitional doors that
   read a boolean test off its Id carrier inside proofs. *)
Definition rsT_is_true (v : bool) : Type := (v = true)%bool.
Definition rsT_is_false (v : bool) : Type := (v = false)%bool.

Definition rsT_id_transport (P : bool -> Type) (x y : bool) (H : Id x y)
    (h : P y) : P x :=
  match H in Id _ y0 return P y0 -> P x with id_refl => fun h0 => h0 end h.

(* The same transport at any Set carrier, in the convention of the
   support module: an inhabitant of the predicate at y transports along
   the Set-carried identity to an inhabitant at x. *)
Definition rsT_id_transportA {A : Set} (P : A -> Type) (x y : A) (H : Id x y)
    (h : P y) : P x :=
  match H in Id _ y0 return P y0 -> P x with id_refl => fun h0 => h0 end h.

(* A proposition equality lifts to the Set-carried identity through the
   standard Type-motive eliminator of the equality. *)
Definition rsTid_of_eq {A : Set} (x y : A) (H : x = y) : Id x y :=
  eq_rect x (fun z => Id x z) id_refl y H.

(* Symmetry of the Set-carried identity. *)
Definition rsTidsym {A : Set} (x y : A) (H : Id x y) : Id y x :=
  rsT_id_transportA (fun z => Id y z) x y H id_refl.

(* The boolean conjunction carrier lifts pointwise. *)
Definition rsTandb_true {x y : bool} (Hx : Id x true) (Hy : Id y true)
    : Id (andb x y) true :=
  rsT_id_transportA (fun v : bool => Id (andb x v) true) y true Hy
    (rsT_id_transportA (fun v : bool => Id (andb v true) true) x true Hx
       id_refl).

Definition rsTopen_true {v : bool} (H : Id v true) : rsT_is_true v :=
  rsT_id_transport rsT_is_true _ _ H eq_refl.

Definition rsTopen_false {v : bool} (H : Id v false) : rsT_is_false v :=
  rsT_id_transport rsT_is_false _ _ H eq_refl.

Lemma rsTidT_of_eq : forall b : bool, b = true -> Id b true.
Proof. intros b H. rewrite H. apply id_refl. (* GRADE: C *) Qed.

Lemma rsTidF_of_eq : forall b : bool, b = false -> Id b false.
Proof. intros b H. rewrite H. apply id_refl. (* GRADE: C *) Qed.

(* Set-carried equality on the integers, by the boolean test Z.eqb. *)
Definition rsTZeqT (x y : Z) : Set := Id (Z.eqb x y) true.

Lemma rsT_zidT_of : forall x y : Z, x = y -> rsTZeqT x y.
Proof.
  intros x y H. unfold rsTZeqT. rewrite H, Z.eqb_refl. apply id_refl.
(* GRADE: C *)
Qed.

(* Definitional bridges from the boolean match carriers to the Id face
   of their boolean test; each conclusion is the Set-carried identity,
   and the boolean equation rides the definitional doors above. *)
Definition rsTnatEqT_eqb {n m : nat} (H : rsTnatEqT n m)
    : Id (Nat.eqb n m) true.
Proof.
  exact H.
(* GRADE: C *)
Qed.

Definition rsTnatLeT_leb {n m : nat} (H : rsTnatLeT n m)
    : Id (Nat.leb n m) true.
Proof.
  exact H.
(* GRADE: C *)
Qed.

Definition rsTnatDvdT_mod {a b : nat} (H : rsTnatDvdT a b)
    : Id (Nat.eqb (b mod a) 0) true.
Proof.
  exact H.
(* GRADE: C *)
Qed.

Definition rsTnatLtT_ltb {n m : nat} (H : rsTnatLtT n m)
    : Id (Nat.ltb n m) true.
Proof.
  exact H.
(* GRADE: C *)
Qed.

(* Extraction doors, in the convention of the support module: each one
   takes a carrier term and adds the matching order or equality fact to
   the context.  Named statements never carry these conclusions. *)
Ltac rsTeq X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTnatEqT ?a ?b =>
      exact (proj1 (Nat.eqb_eq a b) (rsTopen_true (rsTnatEqT_eqb HX)))
  end.

Ltac rsTnatle X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTnatLeT ?a ?b =>
      exact (proj1 (Nat.leb_le a b) (rsTopen_true (rsTnatLeT_leb HX)))
  end.

Ltac rsTdvd X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTnatDvdT ?a ?b =>
      apply (ex_intro (fun k : nat => (b = (k * a))%nat) (b / a)%nat);
      pose proof (rsTopen_true (rsTnatDvdT_mod HX)) as Hm0b;
      pose proof (proj1 (Nat.eqb_eq _ _) Hm0b) as Hm0;
      pose proof (Nat.div_mod_eq b a) as Hdm;
      rewrite Hm0, Nat.add_0_r in Hdm;
      rewrite (Nat.mul_comm a (b / a)) in Hdm; exact Hdm
  end.

Ltac rsTnatlt X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTnatLtT ?a ?b =>
      exact (proj1 (Nat.ltb_lt a b) (rsTopen_true (rsTnatLtT_ltb HX)))
  end.

Lemma rsTnatEqT_sym : forall a b : nat, rsTnatEqT a b -> rsTnatEqT b a.
Proof.
  intros a b H. pose proof ltac:(rsTeq H) as H2.
  apply rsTnatEqT_of_eq. symmetry. exact H2.
(* GRADE: C *)
Qed.

Lemma rsTnatEqT_trans : forall a b c : nat,
  rsTnatEqT a b -> rsTnatEqT b c -> rsTnatEqT a c.
Proof.
  intros a b c H1 H2. pose proof ltac:(rsTeq H1) as H1p.
  pose proof ltac:(rsTeq H2) as H2p.
  apply rsTnatEqT_of_eq. lia.
(* GRADE: M *)
Qed.

Lemma rsTnatEqT_mul_r : forall a b k : nat,
  rsTnatEqT a b -> rsTnatEqT (a * k) (b * k).
Proof.
  intros a b k H. pose proof ltac:(rsTeq H) as H2.
  apply rsTnatEqT_of_eq. rewrite H2. reflexivity.
(* GRADE: C *)
Qed.

(* Rewrite doors in the forward and backward direction: a Set-carried
   equality premise or lemma is opened through the boolean bridges and
   installed as an ordinary rewrite equation. *)
Ltac rsTeqrw X :=
  rewrite (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb X))).
Ltac rsTeqrwb X :=
  rewrite <- (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb X))).

(* Rewrite door for the Leibniz-identity carrier: an inhabited Id is
   opened into an ordinary rewrite equation through the transport pair. *)
Ltac rsTidrw X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | Id ?x ?y =>
      rewrite (rsT_id_transportA (fun t => x = t) y x
                 (rsTidsym x y HX) (eq_refl x))
  end.



(* Set-carried Q order, in the S02_CauchyComplete tree convention:
   comparisons are decidable boolean tests pinned to their truth values
   by Id. *)
Definition rsTQltT (x y : Q) : Set := Id (Qle_bool y x) false.

Definition rsTQleT' (x y : Q) : Set := Id (Qle_bool x y) true.

(* Set-carried rational equality, by the boolean test Qeq_bool. *)
Definition rsTQeqT' (x y : Q) : Set := Id (Qeq_bool x y) true.

Ltac rsTqle X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTQleT' ?a ?b =>
      exact (proj1 (Qle_bool_iff a b) (rsTopen_true HX))
  end.



Ltac rsTqlt X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTQltT ?a ?b =>
      exact (Qnot_le_lt b a
               (fun Hc : (b <= a)%Q =>
                  Bool.diff_true_false
                    (eq_trans (eq_sym (proj2 (Qle_bool_iff b a) Hc))
                       (rsTopen_false HX))))
  end.

(* The bridge lemmas of the consumer faces: each invented-name call shape
   of the downstream leaves resolves to the file's own doors. *)
Lemma rsT_id_eq_true (b : bool) (H : Id b true) : b = true.
Proof. exact (rsTopen_true H).
(* GRADE: C *)
Qed.

Lemma rsTnatEqT_imp_eq : forall n m : nat, rsTnatEqT n m -> n = m.
Proof.
  intros n m H. exact (proj1 (Nat.eqb_eq n m) (rsTopen_true (rsTnatEqT_eqb H))).
(* GRADE: C *)
Qed.

Lemma rsTnatLeT_imp_le : forall n m : nat, rsTnatLeT n m -> (n <= m)%nat.
Proof.
  intros n m H. exact (proj1 (Nat.leb_le n m) (rsTopen_true (rsTnatLeT_leb H))).
(* GRADE: C *)
Qed.

Lemma rsT_qleT_imp_le : forall x y : Q, rsTQleT' x y -> (x <= y)%Q.
Proof.
  intros x y H. exact (proj1 (Qle_bool_iff x y) (rsTopen_true H)).
(* GRADE: C *)
Qed.

Lemma rsT_qltT_imp_lt : forall x y : Q, rsTQltT x y -> (x < y)%Q.
Proof.
  intros x y H.
  exact (Qnot_le_lt y x
           (fun Hc : (y <= x)%Q =>
              Bool.diff_true_false
                (eq_trans (eq_sym (proj2 (Qle_bool_iff y x) Hc))
                   (rsTopen_false H)))).
(* GRADE: C *)
Qed.

Ltac rsTqeq X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTQeqT' ?a ?b =>
      exact (Qeq_bool_eq a b (rsTopen_true HX))
  end.

Ltac rsTzid X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTZeqT ?a ?b =>
      exact (proj1 (Z.eqb_eq a b) (rsTopen_true HX))
  end.

Ltac rsTnatleT :=
  match goal with |- ( ?a <= ?b )%nat =>
    let Hc := fresh "Hc" in
    enough (Hc : rsTnatLeT a b)
      by (exact (proj1 (Nat.leb_le a b) (rsTopen_true (rsTnatLeT_leb Hc))))
  end.

Ltac rsTdvdT X :=
  match goal with |- Nat.divide ?a ?b =>
    let Hc := fresh "Hc" in
    enough (Hc : rsTnatDvdT a b) by ltac:(rsTdvd Hc)
  end.

Ltac rsTeqdvdT X :=
  match goal with |- rsTnatDvdT ?a ?b =>
    let Hc := fresh "Hc" in
    enough (Hc : rsTnatDvdT a b) by (exact X)
  end.

(* ==================== the nat track: exponential carrier of T ==================== *)

(* The exponential carrier of T at the integer point n: the running
   product of 1..n, that is, n factorial.  Real-layer reading
   (annotation): exp(T n) = exp(sum of log k over k = 1..n) = n!. *)
Fixpoint rsTexp (n : nat) : nat :=
  match n with
  | O => 1%nat
  | S m => rsTexp m * S m
  end.

(* The unit start: T 0 is the empty sum, whose exponential carrier is
   the multiplicative unit. *)
Theorem rsTexp_0 : rsTnatEqT (rsTexp 0) 1.
Proof. exact id_refl. (* GRADE: C *) Qed.

(* The step identity: one more summand multiplies the carrier by the
   new index. *)
Theorem rsTexp_step : forall n : nat,
    rsTnatEqT (rsTexp (S n)) (rsTexp n * S n).
Proof.
  intro n. apply rsTnatEqT_of_eq. reflexivity.
(* GRADE: C *)
Qed.

(* The carrier is above the multiplicative unit at every point. *)
Theorem rsTexp_pos : forall n : nat, rsTnatLeT 1 (rsTexp n).
Proof.
  induction n as [|n IH].
  - apply rsTnatLeT_of_le. cbn [rsTexp]. lia.
  - apply rsTnatLeT_of_le.
    pose proof ltac:(rsTnatle IH) as Hle.
    cbn [rsTexp].
    destruct (rsTexp n) as [|k].
    + lia.
    + change (S k * S n)%nat with (S n + k * S n)%nat.
      lia.
(* GRADE: T *)
Qed.

(* The running step of the explicit product encoding: folding the
   multiplication over 1..(S n) extends the fold over 1..n by the last
   factor. *)
Lemma rsT_fold_step : forall n : nat,
    Id (fold_left Nat.mul (seq 1%nat (S n)) 1%nat)
       (fold_left Nat.mul (seq 1%nat n) 1%nat * S n)%nat.
Proof.
  intro n.
  rewrite seq_S, fold_left_app.
  cbn [fold_left].
  change (1 + n)%nat with (S n).
  apply id_refl.
(* GRADE: C *)
Qed.

(* The running-product display: the carrier equals the explicit fold of
   the multiplication over the summand indices 1..n, so the nat track
   displays the same running structure as the donor sum. *)
Theorem rsTexp_sumL : forall n : nat,
    rsTnatEqT (rsTexp n) (fold_left Nat.mul (seq 1%nat n) 1%nat).
Proof.
  induction n as [|n IH].
  - cbn [rsTexp seq fold_left].
    apply rsTnatEqT_of_eq. reflexivity.
  - apply rsTnatEqT_of_eq.
    cbn [rsTexp].
    rewrite rsT_fold_step.
    destruct (Nat.eqb (rsTexp n)
                  (fold_left Nat.mul (seq 1%nat n) 1%nat)) eqn:E.
    + apply Nat.eqb_eq in E. rewrite E. reflexivity.
    + unfold rsTnatEqT in IH. rewrite E in IH.
      pose proof (rsTopen_true IH) as Hc. unfold rsT_is_true in Hc.
      discriminate Hc.
(* GRADE: T *)
Qed.

(* ==================== Set-carried Q order faces ==================== *)

Lemma rsT_qeqT_of : forall x y : Q, x == y -> rsTQeqT' x y.
Proof.
  intros x y H. unfold rsTQeqT'. rewrite (proj2 (Qeq_bool_iff x y) H).
  apply id_refl.
(* GRADE: C *)
Qed.

Lemma rsT_lt_imp_qltT : forall x y : Q, (x < y)%Q -> rsTQltT x y.
Proof.
  intros x y H. unfold rsTQltT.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply (Qlt_not_le x y H). apply (proj1 (Qle_bool_iff y x)). exact E.
  - apply id_refl.
(* GRADE: C *)
Qed.

Lemma rsT_qleT_of : forall x y : Q, Qle_bool x y = true -> rsTQleT' x y.
Proof. intros x y H. unfold rsTQleT'. rewrite H. apply id_refl. (* GRADE: C *) Qed.

Lemma rsT_le_imp_qleT : forall x y : Q, (x <= y)%Q -> rsTQleT' x y.
Proof. intros x y H. apply rsT_qleT_of. exact (proj2 (Qle_bool_iff x y) H). (* GRADE: C *) Qed.

(* The rational equality to order bridge, read on the carrier: equality
   of two rationals puts the boolean weak test at true. *)
Definition rsTqeq_le {x y : Q} (H : x == y) : rsTQleT' x y.
Proof.
  apply rsT_le_imp_qleT. unfold Qle, Qeq in *.
  cbn [Qnum Qden]. rewrite H. apply Z.le_refl.
(* GRADE: C *)
Qed.

Lemma rsT_qltT_of : forall x y : Q, Qle_bool y x = false -> rsTQltT x y.
Proof. intros x y H. unfold rsTQltT. rewrite H. apply id_refl. (* GRADE: C *) Qed.

(* ==================== Q kit: natural value and reciprocal ==================== *)

(* The rational carrying a natural value. *)
Definition rsT_QofN (k : nat) : Q := Qmake (Z.of_nat k) 1%positive.

Lemma rsT_QofN_pos : forall k : nat, rsTQltT 0 (rsT_QofN (S k)).
Proof.
  intro k. apply rsT_lt_imp_qltT. unfold rsT_QofN, Qlt. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z.
  rewrite !Z.mul_1_r.
  assert (H1 : (1 <= S k)%nat) by lia.
  apply (proj1 (Nat2Z.inj_le 1 (S k))) in H1.
  lia.
(* GRADE: M *)
Qed.

Lemma rsT_QofN_ge1 : forall k : nat, (1 <= k)%nat -> rsTQleT' 1 (rsT_QofN k).
Proof.
  intros k Hk. apply rsT_le_imp_qleT. unfold rsT_QofN, Qle. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z.
  rewrite !Z.mul_1_r.
  apply (proj1 (Nat2Z.inj_le 1 k)) in Hk.
  lia.
(* GRADE: M *)
Qed.

(* The positive reciprocal of the natural value S k: rsT_recipQ k
   is 1 / (k + 1), so the atanh term of odd index 2 * j + 1 takes
   its denominator 2 * j + 1 through rsT_recipQ (2 * j). *)
Definition rsT_recipQ (k : nat) : Q := / rsT_QofN (S k).

Lemma rsT_recipQ_pos : forall k : nat, rsTQleT' 0 (rsT_recipQ k).
Proof.
  intro k. apply rsT_le_imp_qleT. unfold rsT_recipQ.
  apply Qinv_le_0_compat.
  apply Qlt_le_weak.
  pose proof ltac:(rsTqlt (rsT_QofN_pos (S k))) as Hp.
  exact Hp.
(* GRADE: C *)
Qed.

(* The power sequence over Q. *)
Fixpoint rsT_qpow_nat (q : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => q * rsT_qpow_nat q k'
  end.

Lemma rsT_qpow_nat_pos : forall (q : Q) (k : nat), (0 <= q)%Q ->
      rsTQleT' 0 (rsT_qpow_nat q k).
Proof.
  intros q k Hq. apply rsT_le_imp_qleT.
  induction k as [|k IH]; cbn [rsT_qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; assumption.
(* GRADE: T *)
Qed.

(* ==================== the atanh bracket kit ==================== *)

(* Partial sums of the all-positive artanh series:
   sum_{j<K} t^(2j+1)/(2j+1).  Real-layer reading (annotation): the
   lower bracket of artanh t = ln((1+t)/(1-t)) at 0 <= t < 1. *)
Fixpoint rsT_atanhQ_sum (K : nat) (t : Q) : Q :=
  match K with
  | O => 0%Q
  | S k =>
      rsT_atanhQ_sum k t
      + rsT_qpow_nat t (2 * k + 1) * rsT_recipQ (2 * k)
  end.

(* The certified geometric tail bound after depth K:
   t^(2K+1)/(2K+1)/(1-t^2). *)
Definition rsT_atanhQ_tail (K : nat) (t : Q) : Q :=
  rsT_qpow_nat t (2 * K + 1) * rsT_recipQ (2 * K)
  / (1 - rsT_qpow_nat t 2).

(* The certified tail bound is nonnegative on the whole substitution
   range. *)
Lemma rsT_atanhQ_tail_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (t < 1)%Q -> rsTQleT' 0 (rsT_atanhQ_tail K t).
Proof.
  intros K t Ht Ht1. apply rsT_le_imp_qleT. unfold rsT_atanhQ_tail.
  change (rsT_qpow_nat t (2 * K + 1) * rsT_recipQ (2 * K)
          / (1 - rsT_qpow_nat t 2))%Q
    with (rsT_qpow_nat t (2 * K + 1) * rsT_recipQ (2 * K)
          * / (1 - rsT_qpow_nat t 2))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + pose proof ltac:(rsTqle (rsT_qpow_nat_pos t (2 * K + 1) Ht)) as Hq0.
      exact Hq0.
    + pose proof ltac:(rsTqle (rsT_recipQ_pos (2 * K))) as Hr0.
      exact Hr0.
  - apply Qinv_le_0_compat.
    assert (H2 : (t * t <= t * 1)%Q)
      by (apply (Qmult_le_compat_nonneg t t t 1%Q); split; lra).
    rewrite (Qmult_1_r t) in H2.
    cbn [rsT_qpow_nat].
    lra.
(* GRADE: M *)
Qed.

(* The certified one-step refinement: marching the series depth from K
   to S K costs at most the certified tail at K. *)
Lemma rsT_atanhQ_refine : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (t < 1)%Q ->
      rsTQleT' (rsT_atanhQ_sum (S K) t)
                  (rsT_atanhQ_sum K t + rsT_atanhQ_tail K t).
Proof.
  intros K t Ht Ht1.
  cbn [rsT_atanhQ_sum]. unfold rsT_atanhQ_tail.
  apply rsT_le_imp_qleT.
  set (w := rsT_qpow_nat t (2 * K + 1) * rsT_recipQ (2 * K)) in *.
  assert (Hq2 : (0 <= rsT_qpow_nat t 2 <= t)%Q).
  { split.
    - cbn [rsT_qpow_nat]. apply Qmult_le_0_compat; lra.
    - cbn [rsT_qpow_nat].
      assert (H3 : (t * t <= t * 1)%Q)
        by (apply (Qmult_le_compat_nonneg t t t 1%Q); split; lra).
      rewrite Qmult_1_r in H3.
      lra. }
  assert (Hd : (0 < 1 - rsT_qpow_nat t 2)%Q) by lra.
  assert (Hw0 : (0 <= w)%Q).
  { pose proof ltac:(rsTqle (rsT_qpow_nat_pos t (2 * K + 1) Ht)) as Hp1.
    pose proof ltac:(rsTqle (rsT_recipQ_pos (2 * K))) as Hp2.
    exact (Qmult_le_0_compat _ _ Hp1 Hp2). }
  assert (Hshift1 : (w * (1 - rsT_qpow_nat t 2) <= w * 1)%Q)
    by (apply (Qmult_le_compat_nonneg w w (1 - rsT_qpow_nat t 2) 1%Q);
        [ split; lra | split; lra ]).
  rewrite Qmult_1_r in Hshift1.
  pose proof (Qle_shift_div_l w w (1 - rsT_qpow_nat t 2) Hd Hshift1) as Hshift2.
  unfold w in *.
  lra.
(* GRADE: T *)
Qed.

(* ==================== the unit fraction and its faces ==================== *)

(* The artanh substitution value of a rational q >= 1: (q-1)/(q+1).
   Real-layer reading (annotation): artanh of this value equals ln q. *)
Definition rsT_unit_frac (q : Q) : Q := (q - 1) / (q + 1).

Lemma rsT_unit_frac_nonneg : forall q : Q, (1 <= q)%Q ->
      rsTQleT' 0 (rsT_unit_frac q).
Proof.
  intros q Hq. apply rsT_le_imp_qleT.
  unfold rsT_unit_frac, Qdiv.
  apply Qmult_le_0_compat.
  - lra.
  - apply Qinv_le_0_compat. lra.
(* GRADE: M *)
Qed.

Lemma rsT_unit_frac_lt_one : forall q : Q, (1 <= q)%Q ->
      rsTQltT (rsT_unit_frac q) 1.
Proof.
  intros q Hq. apply rsT_qltT_of.
  destruct (Qle_bool 1 (rsT_unit_frac q)) eqn:E.
  - exfalso.
    apply (proj1 (Qle_bool_iff 1 (rsT_unit_frac q))) in E.
    assert (Hc0 : (0 < q + 1)%Q) by lra.
    assert (Hmul := proj2 (Qmult_le_r 1 (rsT_unit_frac q) (q + 1) Hc0) E).
    rewrite Qmult_1_l in Hmul.
    unfold rsT_unit_frac in Hmul.
    rewrite (Qmult_comm ((q - 1) / (q + 1)) (q + 1)) in Hmul.
    rewrite (Qmult_div_r (q - 1) (q + 1)) in Hmul
      by (intro Hc; pose proof ltac:(rsTqle (rsTqeq_le Hc)) as Hcle; lra).
    lra.
  - reflexivity.
(* GRADE: T *)
Qed.

(* ==================== the per-term substitution values ==================== *)

(* The artanh substitution value of the summand index S k: (S k - 1) /
   (S k + 1) = k / (k + 2).  Real-layer reading (annotation): the term
   2 * artanh of this value is exactly log (S k). *)
Definition rsT_tq (k : nat) : Q := rsT_unit_frac (rsT_QofN (S k)).

Lemma rsT_tq_nonneg : forall k : nat, rsTQleT' 0 (rsT_tq k).
Proof.
  intro k. apply rsT_unit_frac_nonneg.
  pose proof ltac:(rsTqle (rsT_QofN_ge1 (S k) ltac:(lia))) as Hq.
  exact Hq.
(* GRADE: M *)
Qed.

Lemma rsT_tq_lt_one : forall k : nat, rsTQltT (rsT_tq k) 1.
Proof.
  intro k. apply rsT_unit_frac_lt_one.
  pose proof ltac:(rsTqle (rsT_QofN_ge1 (S k) ltac:(lia))) as Hq.
  exact Hq.
(* GRADE: M *)
Qed.

(* ==================== the sum encoding and the bracket carriers ==================== *)

(* The running sum encoding over the first N summand indices. *)
Fixpoint rsT_sumf0 (f : nat -> Q) (N : nat) : Q :=
  match N with
  | O => 0%Q
  | S k => f k + rsT_sumf0 f k
  end.

(* Pointwise monotonicity of the sum encoding. *)
Lemma rsT_sumf0_mono : forall (f g : nat -> Q) (M : nat),
      (forall k : nat, (f k <= g k)%Q) -> (rsT_sumf0 f M <= rsT_sumf0 g M)%Q.
Proof.
  intros f g M Hpt. induction M as [|M IHM]; cbn [rsT_sumf0].
  - apply Qle_refl.
  - assert (Hk := Hpt M).
    lra.
(* GRADE: T *)
Qed.

(* The certified lower bracket carrier of T: the running sum over
   k = 1..n of the depth-K partial sums of the per-term atanh series. *)
Definition rsT_lb (K : nat) (n : nat) : Q :=
  rsT_sumf0 (fun k : nat => 2 * rsT_atanhQ_sum K (rsT_tq k)) n.

(* The certified upper bracket carrier of T: the matching running sum
   of the tail-topped per-term brackets. *)
Definition rsT_ub (K : nat) (n : nat) : Q :=
  rsT_sumf0 (fun k : nat =>
                2 * (rsT_atanhQ_sum K (rsT_tq k)
                     + rsT_atanhQ_tail K (rsT_tq k))) n.

(* Running step pins in the argument direction: one more summand
   appends its per-term bracket at the head of the fold, in the same
   running order as the donor sum and as the nat carrier.  The pins are
   carried by the Set-carried Leibniz identity Id on Q. *)
Theorem rsT_lb_stepn : forall K n : nat,
    Id (rsT_lb K (S n))
       (2 * rsT_atanhQ_sum K (rsT_tq n) + rsT_lb K n).
Proof.
  intros K n. apply id_refl.
(* GRADE: C *)
Qed.

Theorem rsT_ub_stepn : forall K n : nat,
    Id (rsT_ub K (S n))
       (2 * (rsT_atanhQ_sum K (rsT_tq n)
             + rsT_atanhQ_tail K (rsT_tq n)) + rsT_ub K n).
Proof.
  intros K n. apply id_refl.
(* GRADE: C *)
Qed.

(* The bracket pair is valid: the lower carrier stays under the upper
   carrier at every depth and every argument. *)
Theorem rsT_pair_valid : forall n K : nat,
      rsTQleT' (rsT_lb K n) (rsT_ub K n).
Proof.
  intros n K. unfold rsT_lb, rsT_ub.
  apply rsT_le_imp_qleT.
  apply (rsT_sumf0_mono
           (fun k : nat => 2 * rsT_atanhQ_sum K (rsT_tq k))
           (fun k : nat =>
              2 * (rsT_atanhQ_sum K (rsT_tq k)
                   + rsT_atanhQ_tail K (rsT_tq k)))).
  intro k.
  pose proof ltac:(rsTqle (rsT_tq_nonneg k)) as Htq0.
  pose proof ltac:(rsTqlt (rsT_tq_lt_one k)) as Htq1.
  pose proof (rsT_atanhQ_tail_pos K (rsT_tq k) Htq0 Htq1) as Htail.
  pose proof ltac:(rsTqle Htail) as Htail2.
  lra.
(* GRADE: T *)
Qed.

(* Deepening the series keeps the lower carrier under the deepened
   lower carrier: every added series term is nonnegative. *)
Theorem rsT_lb_deepen : forall n K : nat,
      rsTQleT' (rsT_lb K n) (rsT_lb (S K) n).
Proof.
  intros n K. unfold rsT_lb.
  apply rsT_le_imp_qleT.
  apply (rsT_sumf0_mono
           (fun k : nat => 2 * rsT_atanhQ_sum K (rsT_tq k))
           (fun k : nat => 2 * rsT_atanhQ_sum (S K) (rsT_tq k))).
  intro k.
  assert (Htq0 : (0 <= rsT_tq k)%Q) by ltac:(rsTqle (rsT_tq_nonneg k)).
  cbn [rsT_atanhQ_sum].
  assert (Hterm : (0 <= rsT_qpow_nat (rsT_tq k) (2 * K + 1)
                       * rsT_recipQ (2 * K))%Q).
  { pose proof ltac:(rsTqle (rsT_qpow_nat_pos (rsT_tq k) (2 * K + 1) Htq0))
      as Hq1.
    pose proof ltac:(rsTqle (rsT_recipQ_pos (2 * K))) as Hq2.
    exact (Qmult_le_0_compat _ _ Hq1 Hq2). }
  lra.
(* GRADE: T *)
Qed.

(* The certified refinement march: the one-step-deepened lower carrier
   stays under the certified upper carrier at depth K, so the bracket
   pair can be tightened to any requested series depth. *)
Theorem rsT_refine : forall n K : nat,
      rsTQleT' (rsT_lb (S K) n) (rsT_ub K n).
Proof.
  intros n K. unfold rsT_lb, rsT_ub.
  apply rsT_le_imp_qleT.
  apply (rsT_sumf0_mono
           (fun k : nat => 2 * rsT_atanhQ_sum (S K) (rsT_tq k))
           (fun k : nat =>
              2 * (rsT_atanhQ_sum K (rsT_tq k)
                   + rsT_atanhQ_tail K (rsT_tq k)))).
  intro k.
  pose proof ltac:(rsTqle (rsT_tq_nonneg k)) as Htq0.
  pose proof ltac:(rsTqlt (rsT_tq_lt_one k)) as Htq1.
  pose proof ltac:(rsTqle (rsT_atanhQ_refine K (rsT_tq k) Htq0 Htq1)) as Href.
  lra.
(* GRADE: M *)
Qed.

(* ==================== the face theorem ==================== *)

(* Face T: the exponential carrier pins of the nat track packaged with
   the certified bracket pins of the Q track, all carried by Set and
   closed at birth. *)
Theorem rsT_face : forall (n K : nat),
  prod (rsTnatLeT 1 (rsTexp n))
       (prod (rsTQleT' (rsT_lb K n) (rsT_ub K n))
             (prod (rsTQleT' (rsT_lb K n) (rsT_lb (S K) n))
                   (rsTQleT' (rsT_lb (S K) n) (rsT_ub K n)))).
Proof.
  intros n K.
  split.
  - apply rsTexp_pos.
  - split.
    + apply rsT_pair_valid.
    + split.
      * apply rsT_lb_deepen.
      * apply rsT_refine.
(* GRADE: C *)
Qed.

(* ==================== numeric agreement check of the Q track ==================== *)

(* The bracket faces above order the carriers rsT_lb and rsT_ub against
   each other; they say nothing about the value that the pair encloses.
   The check of this section compares that value with a second,
   different series for the same real number.  The second series is the
   Mercator series of -ln (1 - x) at the half: the partial sum
   M K = sum_{k=1..K} (1/2)^k / k.  Real-layer reading (annotation):
   T 2 = log 1 + log 2 = log 2, and ln 2 is M 60 minus a positive tail
   at most 2 * (1/2)^61 / 61, the geometric bound of the terms from the
   index 61 on.  The carrier of the second series is the fold below. *)
Fixpoint rsT_merc_half (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => rsT_merc_half k + rsT_qpow_nat (1 # 2) (S k) * / rsT_QofN (S k)
  end.

(* The Mercator bracket of ln 2 at depth 60: the partial sum, and the
   partial sum topped by its certified geometric tail. *)
Definition rsT_ln2_merc_lo : Q := rsT_merc_half 60.
Definition rsT_ln2_merc_hi : Q :=
  rsT_merc_half 60 + 2 * rsT_qpow_nat (1 # 2) 61 / 61.

(* The two check faces: the Q-track bracket of T at the argument 2 and
   the depth 40 lies inside the Mercator bracket of ln 2.  Both are
   kernel-checked by computation on exact rationals.  A series carrier
   with a shifted denominator index, or a shifted substitution value,
   gives a bracket around a different number and cannot satisfy them.
   The reading that the two brackets enclose one and the same real
   number is annotation; the order faces themselves are Q facts. *)
Theorem rsT_T2_check_lo : rsTQleT' rsT_ln2_merc_lo (rsT_lb 40 2).
Proof. apply rsT_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

Theorem rsT_T2_check_hi : rsTQleT' (rsT_ub 40 2) rsT_ln2_merc_hi.
Proof. apply rsT_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.


(* ======================================================================= *)
(* Section: the von Mangoldt track and the face T.eq_sum_Lambda            *)
(* ======================================================================= *)

(* Donor face (Chebyshev.lean, line 114): T x = sum over n <= x of
   Lambda n * floor(x/n).  On the constructive surface the identity is
   carried at the exponential grain: the exponential carrier of the
   donor sum is the product over d = 2..n of the prime base of d to
   the power floor(n/d), and the face theorem T_eq_sum_Lambda pins T n
   against that product.  Its kernel is the divisor identity: the
   product of the prime bases of the prime-power divisors of m equals
   m (the exponential carrier of the sum of Lambda(d) over d dividing
   m equals log m). *)

(* The von Mangoldt track is carried on nat alone, so the rational
   scope opened for the bracket kit above is closed for the whole of
   this section; every later section that needs the rational scope
   reopens it explicitly. *)
Close Scope Q_scope.

(* ==================== the von Mangoldt weight and its search forms ==================== *)

(* The weight closure is copied from the main-tree convention of
   cwb_psi_def.v: boolean primality by bounded divisor scan, prime
   power detection by bounded exponent scan, and the canonical prime
   base of a prime power.  The real-layer reading (annotation): Lambda
   carries log p on the prime power p^k and the multiplicative unit 1
   elsewhere. *)
Definition is_prime_b (p : nat) : bool :=
  andb (Nat.leb 2 p)
       (forallb (fun d : nat => negb (Nat.eqb (Nat.modulo p d) 0))
                (seq 2 (Nat.sub p 2))).

Definition pown_dec (p m : nat) : bool :=
  existsb (fun k : nat => Nat.eqb (Nat.pow p k) m) (seq 1 m).

Definition prime_pow_base (m : nat) : option nat :=
  find (fun p : nat => andb (is_prime_b p) (pown_dec p m)) (seq 2 m).

Definition Lambda (m : nat) : nat :=
  match prime_pow_base m with
  | Some p => p
  | None => 1
  end.

(* ==================== divisibility and division kit ==================== *)

Lemma rsTL_divmod_uniq : forall g D M Q M', (0 < g)%nat -> (M < g)%nat ->
  (M' < g)%nat -> (g * D + M = g * Q + M')%nat ->
  prod (rsTnatEqT D Q) (rsTnatEqT M M').
Proof.
  intros g D M Q M' Hg HM HM' Heq.
  assert (HD : D = Q%nat).
  { destruct (Nat.le_gt_cases D Q) as [Hle | Hgt].
    - destruct (Nat.eq_dec D Q) as [Hdeq | Hneq].
      + exact Hdeq.
      + assert (HS : (S D <= Q)%nat) by lia.
        assert (Hm : (g * S D <= g * Q)%nat)
          by (apply Nat.mul_le_mono_l; exact HS).
        rewrite Nat.mul_succ_r in Hm. lia.
    - assert (HS : (S Q <= D)%nat) by lia.
      assert (Hm : (g * S Q <= g * D)%nat)
        by (apply Nat.mul_le_mono_l; exact HS).
      rewrite Nat.mul_succ_r in Hm. lia. }
  assert (HM2 : M = M'%nat).
  { subst D. lia. }
  split; apply rsTnatEqT_of_eq; assumption.
(* GRADE: T *)
Qed.

Lemma rsTL_mod0_dvd : forall d m, Nat.modulo m d = 0%nat -> rsTnatDvdT d m.
Proof.
  intros d m H. apply rsTnatDvdT_of_dvd. exists (m / d).
  pose proof (Nat.div_mod_eq m d) as Hdm. rewrite H, Nat.add_0_r in Hdm.
  rewrite Nat.mul_comm. exact Hdm.
(* GRADE: C *)
Qed.

Lemma rsTL_dvd_mod0 : forall d m, Nat.divide d m ->
    Id (Nat.eqb (Nat.modulo m d) 0) true.
Proof.
  intros d m Hd.
  assert (HE : Nat.modulo m d = 0%nat).
  { destruct Hd as [z Hz].
    destruct d as [| d'].
    - rewrite Nat.mul_0_r in Hz. rewrite Hz. reflexivity.
    - pose proof (Nat.div_mod_eq m (S d')) as Hdm.
      assert (Hb : (m mod S d' < S d')%nat)
        by (apply Nat.mod_upper_bound; lia).
      rewrite (Nat.mul_comm z (S d')) in Hz.
      assert (Heq : S d' * z + 0 = S d' * (m / S d') + m mod S d').
      { rewrite <- Hz, Nat.add_0_r. exact Hdm. }
      destruct (rsTL_divmod_uniq (S d') z 0 (m / S d') (m mod S d')
                  ltac:(lia) ltac:(lia) Hb Heq) as [_ HM].
      pose proof ltac:(rsTeq HM) as HM2.
      symmetry. exact HM2. }
  apply rsTidT_of_eq. apply (proj2 (Nat.eqb_eq _ _)). exact HE.
(* GRADE: T *)
Qed.

Lemma rsTL_div_self : forall n, (1 <= n)%nat -> rsTnatEqT (n / n) 1%nat.
Proof.
  intros n Hn. apply rsTnatEqT_of_eq.
  pose proof (Nat.div_mod_eq n n) as Hdm.
  assert (Hb : (n mod n < n)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Heq : (n * 1 + 0 = n * (n / n) + n mod n)%nat).
  { rewrite Nat.mul_1_r, Nat.add_0_r. exact Hdm. }
  destruct (rsTL_divmod_uniq n 1 0 (n / n) (n mod n)
              ltac:(lia) ltac:(lia) Hb Heq) as [HD _].
  pose proof ltac:(rsTeq HD) as HD2. symmetry. exact HD2.
(* GRADE: T *)
Qed.

Lemma rsTL_dvd_refl : forall n, rsTnatDvdT n n.
Proof.
  intro n. apply rsTnatDvdT_of_dvd. exists 1.
  rewrite Nat.mul_1_l. reflexivity.
(* GRADE: C *)
Qed.

Lemma rsTL_dvd_0 : forall n, rsTnatDvdT n 0%nat.
Proof.
  intro n. apply rsTnatDvdT_of_dvd. exists 0. reflexivity.
(* GRADE: C *)
Qed.

Lemma rsTL_dvd_1_inv : forall x, Nat.divide x 1%nat -> rsTnatEqT x 1%nat.
Proof.
  intros x Hd.
  assert (HE : x = 1%nat).
  { destruct Hd as [z Hz]. destruct z as [| z'].
    - rewrite Nat.mul_0_l in Hz. lia.
    - assert (Hle : (x <= 1)%nat).
      { rewrite Nat.mul_succ_l in Hz. lia. }
      destruct x as [| x']; lia. }
  apply rsTnatEqT_of_eq. exact HE.
(* GRADE: T *)
Qed.

Lemma rsTL_dvd_le : forall d m, (0 < m)%nat -> Nat.divide d m -> rsTnatLeT d m.
Proof.
  intros d m Hm Hd.
  assert (Hle : (d <= m)%nat).
  { destruct Hd as [z Hz]. destruct z as [| z'].
    - rewrite Nat.mul_0_l in Hz. lia.
    - rewrite Hz in *. lia. }
  apply rsTnatLeT_of_le. exact Hle.
(* GRADE: M *)
Qed.

Lemma rsTL_dvd_add : forall d x y,
  Nat.divide d x -> Nat.divide d y -> rsTnatDvdT d (x + y).
Proof.
  intros d x y Hx Hy.
  assert (Hdv : Nat.divide d (x + y)).
  { destruct Hx as [a Ha]. destruct Hy as [b Hb]. exists (a + b).
    rewrite Nat.mul_add_distr_r, Ha, Hb. reflexivity. }
  apply rsTnatDvdT_of_dvd. exact Hdv.
(* GRADE: T *)
Qed.

Lemma rsTL_dvd_sub : forall d x y,
  Nat.divide d (x + y) -> Nat.divide d x -> rsTnatDvdT d y.
Proof.
  intros d x y Hxy Hx.
  assert (Hdv : Nat.divide d y).
  { destruct Hxy as [c Hxy]. destruct Hx as [a Hx].
    destruct d as [| d'].
  - assert (Hx0 : (x = 0)%nat) by (rewrite Hx, Nat.mul_0_r; reflexivity).
    exists 0. rewrite Nat.mul_0_r. lia.
  - assert (Hac : (a <= c)%nat).
    { assert (Ha' : ((0 < S d'))%nat) by lia.
      apply (proj2 (Nat.mul_le_mono_pos_l a c (S d') Ha')).
      rewrite (Nat.mul_comm (S d') a), (Nat.mul_comm (S d') c),
        <- Hx, <- Hxy. lia. }
      exists (c - a). rewrite Nat.mul_sub_distr_r. nia. }
  apply rsTnatDvdT_of_dvd. exact Hdv.
(* GRADE: T *)
Qed.

Lemma rsTL_dvd_mul_r : forall d x y,
  Nat.divide d x -> rsTnatDvdT d (y * x).
Proof.
  intros d x y Hx.
  assert (Hdv : Nat.divide d (y * x)).
  { destruct Hx as [c Hcx]. exists (y * c). rewrite Hcx.
    rewrite Nat.mul_assoc. reflexivity. }
  apply rsTnatDvdT_of_dvd. exact Hdv.
(* GRADE: C *)
Qed.

Lemma rsTL_dvd_mul_cancel : forall p x y, (0 < p)%nat ->
  Nat.divide (p * x) (p * y) -> rsTnatDvdT x y.
Proof.
  intros p x y Hp Hc.
  assert (Hdv : Nat.divide x y).
  { destruct Hc as [c Hc].
    rewrite Nat.mul_assoc, (Nat.mul_comm c p), <- Nat.mul_assoc in Hc.
    apply (proj1 (Nat.mul_cancel_l y (c * x) p ltac:(lia))) in Hc.
    exists c. exact Hc. }
  apply rsTnatDvdT_of_dvd. exact Hdv.
(* GRADE: M *)
Qed.

(* ==================== Euclid's lemma and its descendants ==================== *)

Lemma rsTL_find_none_spec : forall (f : nat -> bool) (l : list nat),
  find f l = None -> forall x, In x l -> Id (f x) false.
Proof.
  intros f l. induction l as [| a l IH]; intros Hf x Hin.
  - contradiction.
  - cbn [find] in Hf. destruct (f a) eqn:Ef.
    + discriminate.
    + assert (HF : f x = false).
      { destruct Hin as [Hx | Hin].
        - subst x. exact Ef.
        - pose proof (IH Hf x Hin) as Hx3.
          exact (rsTopen_false Hx3). }
      apply rsTidF_of_eq. exact HF.
(* GRADE: T *)
Qed.

Lemma rsTL_find_least : forall (f : nat -> bool) start len x,
  find f (seq start len) = Some x ->
  forall y, (start <= y < x)%nat -> Id (f y) false.
Proof.
  intros f start len. revert start.
  induction len as [| len IH]; intros start x Hfind y Hy.
  - discriminate.
  - cbn [seq find] in Hfind.
    destruct (f start) eqn:Ef.
    + inversion Hfind; subst. lia.
    + destruct (Nat.eq_dec y start) as [Hyeq | Hyne].
      * subst y. apply rsTidF_of_eq. exact Ef.
      * exact (IH (S start) x Hfind y ltac:(lia)).
(* GRADE: T *)
Qed.

Lemma rsTL_find_seq : forall (f : nat -> bool) start len x,
  In x (seq start len) -> Id (f x) true ->
  (forall y, (start <= y < x)%nat -> Id (f y) false) ->
  find f (seq start len) = Some x.
Proof.
  intros f start len. revert start.
  induction len as [| len IH]; intros start x Hin Hfx Hleast.
  - contradiction.
  - cbn [seq find].
    pose proof (rsTopen_true Hfx) as Hfx2.
    destruct (Nat.eq_dec x start) as [Hxeq | Hxne].
    + subst x. rewrite Hfx2. reflexivity.
    + assert (Hsx : (start < x)%nat).
      { apply in_seq in Hin. destruct Hin as [Hlo _]. lia. }
      assert (Hfs : f start = false).
      { pose proof (Hleast start ltac:(lia)) as Hf0.
        exact (rsTopen_false Hf0). }
      rewrite Hfs.
      apply (IH (S start) x).
      * apply in_seq in Hin. destruct Hin as [_ Hhi]. apply in_seq. lia.
      * exact Hfx.
      * intros y Hy. apply Hleast. lia.
(* GRADE: T *)
Qed.

Lemma rsTL_is_primeb_spec : forall p, is_prime_b p = true ->
  prod (rsTnatLeT 2 p)
       (forall d : nat, Nat.divide d p ->
                       sum (rsTnatEqT d 1%nat) (rsTnatEqT d p)).
Proof.
  intros p H. unfold is_prime_b in H.
  apply andb_true_iff in H. destruct H as [H2 Hf].
  assert (Hf' : forall x, In x (seq 2 (p - 2)) ->
                 negb (Nat.eqb (Nat.modulo p x) 0) = true).
  { intros x Hin.
    exact (proj1 (forallb_forall
                    (fun d : nat => negb (Nat.eqb (Nat.modulo p d) 0))
                    (seq 2 (p - 2))) Hf x Hin). }
  clear Hf.
  assert (Hp2 : (2 <= p)%nat) by (apply Nat.leb_le; exact H2).
  split.
  - apply rsTnatLeT_of_le. exact Hp2.
  - intros d Hd. destruct d as [| [| d']].
    + assert (Hc : sum (rsTnatEqT 0 1%nat) (rsTnatEqT 0 p)).
      { assert (HF : False).
        { destruct Hd as [z Hz]. rewrite Nat.mul_0_r in Hz. lia. }
        exact (False_rect _ HF). }
      exact Hc.
    + left. apply rsTnatEqT_of_eq. reflexivity.
    + assert (Hc : sum (rsTnatEqT (S (S d')) 1%nat)
                       (rsTnatEqT (S (S d')) p)).
      { destruct (Nat.eq_dec (S (S d')) p) as [Hpe | Hpne].
        - right. apply rsTnatEqT_of_eq. exact Hpe.
        - assert (HF : False).
          { destruct Hd as [z Hz]. destruct z as [| [| z'']].
            * rewrite Nat.mul_0_l in Hz. lia.
            * rewrite Nat.mul_1_l in Hz. lia.
            * assert (Hlt : (S (S d') < p)%nat).
              { rewrite Hz. nia. }
              assert (Hin : In (S (S d')) (seq 2 (p - 2)))
                by (apply in_seq; lia).
              specialize (Hf' (S (S d')) Hin).
              apply negb_true_iff in Hf'. apply Nat.eqb_neq in Hf'.
              assert (Hdv : Nat.divide (S (S d')) p).
              { exists (S (S z'')). nia. }
              pose proof (rsTopen_true (rsTL_dvd_mod0 (S (S d')) p Hdv))
                as Hm0.
              pose proof (proj1 (Nat.eqb_eq _ _) Hm0) as Hm1.
              lia. }
          exact (False_rect _ HF). }
      exact Hc.
(* GRADE: T *)
Qed.

Lemma rsTL_is_primeb_true : forall p, (2 <= p)%nat ->
  (forall d, Nat.divide d p -> sum (rsTnatEqT d 1%nat) (rsTnatEqT d p)) ->
  Id (is_prime_b p) true.
Proof.
  intros p Hp Hspec. unfold is_prime_b. apply rsTidT_of_eq.
  apply andb_true_iff. split.
  - apply Nat.leb_le. exact Hp.
  - apply forallb_forall. intros x Hin. apply in_seq in Hin.
    destruct Hin as [Hlo Hhi].
    apply negb_true_iff. apply Nat.eqb_neq. intro Hmod.
    pose proof (rsTL_mod0_dvd x p Hmod) as Hmd.
    pose proof ltac:(rsTdvd Hmd) as Hdx.
    destruct (Hspec x Hdx) as [E | E];
      pose proof ltac:(rsTeq E) as E2; lia.
(* GRADE: T *)
Qed.

Lemma rsTL_euclid : forall p a b, is_prime_b p = true -> (2 <= p)%nat ->
  Nat.divide p (a * b) -> sum (rsTnatDvdT p a) (rsTnatDvdT p b).
Proof.
  intros p a b Hpr Hp Hd.
  destruct b as [| b'].
  - right. apply rsTL_dvd_0.
  - destruct (find (fun r => Nat.eqb (Nat.modulo (a * r) p) 0)
                (seq 1 (S b'))) as [r0 |] eqn:Efind.
    + assert (Hleast : forall s, (1 <= s < r0)%nat ->
                        Nat.modulo (a * s) p <> 0).
      { intros s Hs Hs0.
        assert (Hf := rsTL_find_least (fun r => Nat.eqb (Nat.modulo (a * r) p) 0)
                        1 (S b') r0 Efind s Hs).
        cbn in Hf.
        exact (proj1 (Nat.eqb_neq _ _) (rsTopen_false Hf) Hs0). }
      apply find_some in Efind. destruct Efind as [Hin Ht].
      apply in_seq in Hin. destruct Hin as [Hr1 _].
      apply Nat.eqb_eq in Ht.
      assert (Hdvd : Nat.divide p (a * r0)).
      { pose proof ltac:(rsTdvd (rsTL_mod0_dvd p (a * r0) Ht)) as Hd2.
        exact Hd2. }
      assert (Hr0b : rsTnatDvdT r0 (S b')).
      { apply rsTnatDvdT_of_dvd.
        pose proof (Nat.div_mod_eq (S b') r0) as Hb.
        assert (Hbb : (S b' mod r0 < r0)%nat)
          by (apply Nat.mod_upper_bound; lia).
        assert (Hs0 : S b' mod r0 = 0%nat).
        { destruct (S b' mod r0) eqn:Es.
          - reflexivity.
          - exfalso.
            assert (Hsum : a * S b' = a * r0 * (S b' / r0) + a * S n).
            { rewrite Hb at 1. rewrite Nat.mul_add_distr_l, Nat.mul_assoc.
              reflexivity. }
            assert (Hpas : rsTnatDvdT p (a * S n)).
            { apply (rsTL_dvd_sub p (a * r0 * (S b' / r0)) (a * S n)).
              - rewrite <- Hsum. exact Hd.
              - destruct Hdvd as [w Hwp].
                exists (w * (S b' / r0)).
                rewrite Hwp. nia. }
            pose proof ltac:(rsTdvd Hpas) as Hpasp.
            pose proof (rsTopen_true (rsTL_dvd_mod0 p (a * S n) Hpasp))
              as Hpas0.
            pose proof (proj1 (Nat.eqb_eq _ _) Hpas0) as Hpas1.
            apply (Hleast (S n)); [ lia | exact Hpas1 ]. }
        pose proof ltac:(rsTdvd (rsTL_mod0_dvd r0 (S b') Hs0)) as Hx2.
        exact Hx2. }
      assert (Hr0p : rsTnatDvdT r0 p).
      { apply rsTnatDvdT_of_dvd.
        pose proof (Nat.div_mod_eq p r0) as Hp'.
        assert (Hpb : (p mod r0 < r0)%nat)
          by (apply Nat.mod_upper_bound; lia).
        assert (Hs0 : p mod r0 = 0%nat).
        { destruct (p mod r0) eqn:Es.
          - reflexivity.
          - exfalso.
            assert (Hsum : a * p = p / r0 * (a * r0) + a * S n).
            { rewrite Hp' at 1. rewrite Nat.mul_add_distr_l, Nat.mul_assoc.
              rewrite (Nat.mul_comm (a * r0) (p / r0)). reflexivity. }
            assert (Hpas : rsTnatDvdT p (a * S n)).
            { apply (rsTL_dvd_sub p (p / r0 * (a * r0)) (a * S n)).
              - rewrite <- Hsum. exists a. reflexivity.
              - destruct Hdvd as [w Hwp].
                exists (w * (p / r0)).
                rewrite Hwp. nia. }
            pose proof ltac:(rsTdvd Hpas) as Hpasp.
            pose proof (rsTopen_true (rsTL_dvd_mod0 p (a * S n) Hpasp))
              as Hpas0.
            pose proof (proj1 (Nat.eqb_eq _ _) Hpas0) as Hpas1.
            apply (Hleast (S n)); [ lia | exact Hpas1 ]. }
        pose proof ltac:(rsTdvd (rsTL_mod0_dvd r0 p Hs0)) as Hx2.
        exact Hx2. }
      destruct (rsTL_is_primeb_spec p Hpr) as [_ Hspec].
      pose proof ltac:(rsTdvd Hr0p) as Hr0pP.
      destruct (Hspec r0 Hr0pP) as [E | E].
      * pose proof ltac:(rsTeq E) as E2. subst r0.
        left. rewrite Nat.mul_1_r in Hdvd.
        apply rsTnatDvdT_of_dvd. exact Hdvd.
      * pose proof ltac:(rsTeq E) as E2. subst r0.
        right. exact Hr0b.
    + exfalso.
      assert (Hin : In (S b') (seq 1 (S b'))) by (apply in_seq; lia).
      assert (Ht : Nat.eqb (Nat.modulo (a * S b') p) 0 = true).
      { pose proof (rsTL_dvd_mod0 p (a * S b') Hd) as Hmod0.
        exact (rsTopen_true Hmod0). }
      assert (Hf := rsTL_find_none_spec
                      (fun r : nat => Nat.eqb (Nat.modulo (a * r) p) 0)
                      (seq 1 (S b')) Efind (S b') Hin).
      cbn in Hf. pose proof (rsTopen_false Hf) as Hf2.
      rewrite Ht in Hf2. discriminate.
(* GRADE: T *)
Qed.

Lemma rsTL_prime_dvd_pow : forall y j p, is_prime_b y = true ->
  Nat.divide y (Nat.pow p j) -> (1 <= j)%nat -> rsTnatDvdT y p.
Proof.
  intros y j. induction j as [| j IH]; intros p Hpr Hd Hj.
  - assert (HF : False) by lia. exact (False_rect _ HF).
  - cbn [Nat.pow] in Hd.
    destruct (rsTL_is_primeb_spec y Hpr) as [Hy2 _].
    pose proof ltac:(rsTnatle Hy2) as Hy22.
    destruct (rsTL_euclid y p (Nat.pow p j) Hpr Hy22 Hd) as [H | H].
    + exact H.
    + destruct j as [| j'].
      * cbn [Nat.pow] in H.
        pose proof ltac:(rsTdvd H) as H2.
        pose proof ltac:(rsTeq (rsTL_dvd_1_inv _ H2)) as H3.
        apply rsTnatDvdT_of_dvd. rewrite H3.
        exists p. rewrite Nat.mul_1_r. reflexivity.
      * pose proof ltac:(rsTdvd H) as H2. apply (IH p Hpr H2). lia.
(* GRADE: T *)
Qed.

Lemma rsTL_pow_lt : forall p i j, (2 <= p)%nat -> (i < j)%nat ->
  Nat.pow p i < Nat.pow p j.
Proof.
  intros p i j Hp Hij.
  assert (Hdiff : Nat.pow p j = Nat.pow p i * Nat.pow p (j - i)).
  { rewrite <- Nat.pow_add_r. f_equal. lia. }
  assert (H1 : (1 <= Nat.pow p i)%nat).
  { assert ((Nat.pow p i <> 0)%nat) by (apply Nat.pow_nonzero; lia). lia. }
  assert (H2 : (2 <= Nat.pow p (j - i))%nat).
  { destruct (j - i) as [| d] eqn:Ed.
    - lia.
    - assert ((1 < p ^ S d)%nat) by (apply Nat.pow_gt_1; lia). lia. }
  rewrite Hdiff. nia.
(* GRADE: T *)
Qed.

Lemma rsTL_pow_inj : forall p i j, (2 <= p)%nat ->
  Nat.pow p i = Nat.pow p j -> rsTnatEqT i j.
Proof.
  intros p i j Hp Heq.
  assert (HE : i = j%nat).
  { destruct (le_lt_dec i j) as [Hle | Hgt].
    - destruct (Nat.eq_dec i j) as [He | Hne]. exact He.
      assert ((p ^ i < p ^ j)%nat) by (apply rsTL_pow_lt; lia). lia.
    - assert ((p ^ j < p ^ i)%nat) by (apply rsTL_pow_lt; lia). lia. }
  apply rsTnatEqT_of_eq. exact HE.
(* GRADE: T *)
Qed.

(* Coprime divisor descent, through the constructive Bezout identity of
   the standard gcd. *)
Lemma rsTL_coprime_dvd : forall x y z, (1 <= x)%nat ->
  Nat.gcd x y = 1%nat -> Nat.divide x (y * z) -> rsTnatDvdT x z.
Proof.
  intros x y z Hx Hg Hd.
  assert (Hdv : Nat.divide x z).
  { destruct Hd as [c Hc].
  destruct (Nat.gcd_bezout x y) as [Hbz | Hbz];
    unfold Nat.Bezout in Hbz; rewrite Hg in Hbz;
    destruct Hbz as [a [b Hab]].
  - assert (Hmul : (a * x * z = z + b * (y * z))%nat).
    { rewrite (Nat.mul_comm (a * x) z), Hab, Nat.mul_add_distr_l,
        Nat.mul_1_r, (Nat.mul_comm z (b * y)), <- Nat.mul_assoc.
      reflexivity. }
    assert (Hkey : (a * x * z = z + b * (c * x))%nat).
    { rewrite Hc in Hmul. exact Hmul. }
    exists ((a * z - b * c)%nat).
    destruct (le_lt_dec (b * c) (a * z)) as [Hge | Hgt].
    + rewrite Nat.mul_sub_distr_r. nia.
    + assert (HF : False) by nia.
      exact (False_rect _ HF).
  - assert (Hmul : (a * (y * z) = z + b * x * z)%nat).
    { rewrite Nat.mul_assoc, Hab, Nat.mul_add_distr_r, Nat.mul_1_l.
      reflexivity. }
    assert (Hkey : (a * c * x = z + b * x * z)%nat).
    { rewrite Hc in Hmul. rewrite Nat.mul_assoc in Hmul. exact Hmul. }
      exists ((a * c - b * z)%nat).
      destruct (le_lt_dec (b * z) (a * c)) as [Hge | Hgt].
      + rewrite Nat.mul_sub_distr_r. nia.
      + assert (HF : False) by nia.
        exact (False_rect _ HF). }
  apply rsTnatDvdT_of_dvd. exact Hdv.
(* GRADE: T *)
Qed.

(* The standard gcd drops to one as soon as the prime stays away. *)
Lemma rsTL_gcd_one_of_notdvd : forall p x, is_prime_b p = true ->
  (2 <= p)%nat -> ~ Nat.divide p x -> rsTnatEqT (Nat.gcd x p) 1%nat.
Proof.
  intros p x Hpr Hp Hnd.
  assert (Hg : Nat.divide (Nat.gcd x p) p) by (apply Nat.gcd_divide_r).
  destruct (rsTL_is_primeb_spec p Hpr) as [_ Hspec].
  destruct (Hspec (Nat.gcd x p) Hg) as [E | E].
  - exact E.
  - assert (HF : False).
    { exfalso. apply Hnd.
      pose proof ltac:(rsTeq E) as E2. rewrite <- E2.
      apply Nat.gcd_divide_l. }
    exact (False_rect _ HF).
(* GRADE: T *)
Qed.

(* Every divisor of a prime power is itself a power of the prime. *)
Lemma rsTL_prime_pow_dvd : forall p k x, is_prime_b p = true ->
  (2 <= p)%nat -> Nat.divide x (Nat.pow p k) ->
  sigT (fun i => prod (rsTnatLeT i k) (rsTnatEqT x (Nat.pow p i))).
Proof.
  intros p k. induction k as [| k IH]; intros x Hpr Hp Hd.
  - exists 0%nat. split.
    + apply rsTnatLeT_of_le. lia.
    + apply rsTnatEqT_of_eq. cbn [Nat.pow] in Hd.
      pose proof ltac:(rsTeq (rsTL_dvd_1_inv _ Hd)) as HE. exact HE.
  - cbn [Nat.pow] in Hd.
    destruct (Nat.eqb (Nat.modulo x p) 0) eqn:Epx.
    + apply Nat.eqb_eq in Epx.
      pose proof (Nat.div_mod_eq x p) as Hz0.
      rewrite Epx, Nat.add_0_r, (Nat.mul_comm p (x / p)) in Hz0.
      set (z := x / p) in Hz0.
      pose proof Hz0 as Hz.
      assert (HEd : Id (Nat.eqb (Nat.pow p (S k) mod x) 0) true)
        by exact (rsTL_dvd_mod0 x (Nat.pow p (S k)) Hd).
      pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true HEd)) as Hczmod.
      pose proof (Nat.div_mod_eq (Nat.pow p (S k)) x) as Hcz0.
      rewrite Hczmod, Nat.add_0_r,
              (Nat.mul_comm x (Nat.pow p (S k) / x)) in Hcz0.
      set (cz := Nat.pow p (S k) / x) in Hcz0.
      pose proof Hcz0 as Hcz.
      assert (Hd2 : Nat.divide z (Nat.pow p k)).
      { exists cz.
        rewrite Hz in Hcz.
        rewrite Nat.mul_assoc in Hcz.
        rewrite (Nat.mul_comm (cz * z) p) in Hcz.
        apply Nat.mul_cancel_l in Hcz.
        - exact Hcz.
        - lia. }
      destruct (IH z Hpr Hp Hd2) as [i [Hik Hix]].
      exists (S i). split.
      * apply rsTnatLeT_of_le.
        pose proof ltac:(rsTnatle Hik) as Hik2. lia.
      * apply rsTnatEqT_of_eq.
        rewrite Hz. pose proof ltac:(rsTeq Hix) as Hix2.
        rewrite Hix2, Nat.mul_comm. reflexivity.
    + assert (Hnd : ~ Nat.divide p x).
      { intro Hc.
        pose proof (rsTopen_true (rsTL_dvd_mod0 p x Hc)) as Hc2.
        pose proof (proj1 (Nat.eqb_eq _ _) Hc2) as Hc3.
        rewrite Hc3 in Epx. cbn in Epx. discriminate. }
      assert (Hg1T : rsTnatEqT (Nat.gcd x p) 1%nat)
        by (apply rsTL_gcd_one_of_notdvd; assumption).
      pose proof ltac:(rsTeq Hg1T) as Hg1.
      assert (Hx1 : (1 <= x)%nat).
      { destruct x as [| x'].
        - exfalso. destruct Hd as [cz Hcz].
          rewrite Nat.mul_0_r in Hcz.
          assert (Hpn : (Nat.pow p (S k) <> 0)%nat)
            by (apply Nat.pow_nonzero; lia).
          apply (proj1 (Nat.mul_eq_0 p (Nat.pow p k))) in Hcz.
          destruct Hcz as [Hc | Hc].
          + lia.
          + assert (Hz0 : (Nat.pow p (S k) = 0)%nat).
            { cbn [Nat.pow]. rewrite Hc, Nat.mul_0_r. reflexivity. }
            exact (Hpn Hz0).
        - lia. }
      pose proof ltac:(rsTdvd
              (rsTL_coprime_dvd x p (Nat.pow p k) Hx1 Hg1 Hd)) as Hd2.
      destruct (IH x Hpr Hp Hd2) as [i [Hik Hix]].
      exists i. split.
      * apply rsTnatLeT_of_le. pose proof ltac:(rsTnatle Hik) as Hik2. lia.
      * exact Hix.
(* GRADE: T *)
Qed.

(* ==================== the weight characterization ==================== *)

Lemma rsTL_lambda_one : Lambda 1 = 1%nat.
Proof. unfold Lambda, prime_pow_base, pown_dec. reflexivity. (* GRADE: C *) Qed.

Lemma rsTL_two_pow_ge : forall i, (S i <= 2 ^ i)%nat.
Proof.
  induction i as [| i IH].
  - cbn [Nat.pow]. lia.
  - cbn [Nat.pow].
    assert (H : (2 * S i <= 2 * 2 ^ i)%nat)
      by (apply Nat.mul_le_mono_l; lia).
    lia.
(* GRADE: T *)
Qed.

Lemma rsTL_le_pow : forall p i, (2 <= p)%nat -> (1 <= i)%nat ->
  rsTnatLeT i (Nat.pow p i).
Proof.
  intros p i Hp Hi. apply rsTnatLeT_of_le.
  assert (H2 : (S i <= 2 ^ i)%nat) by (apply rsTL_two_pow_ge).
  assert (H3 : (2 ^ i <= p ^ i)%nat) by (apply Nat.pow_le_mono_l; lia).
  lia.
(* GRADE: M *)
Qed.

Lemma rsTL_dvd_pow_self : forall p i, (1 <= i)%nat ->
  rsTnatDvdT p (Nat.pow p i).
Proof.
  intros p i Hi. apply rsTnatDvdT_of_dvd. exists (Nat.pow p (i - 1)).
  replace i with (S (i - 1)) at 1 by lia.
  cbn [Nat.pow]. rewrite Nat.mul_comm. reflexivity.
(* GRADE: M *)
Qed.

Lemma rsTL_lt_pow_inv : forall p i j, (2 <= p)%nat ->
  Nat.divide (Nat.pow p i) (Nat.pow p j) -> rsTnatLeT i j.
Proof.
  intros p i j Hp Hd.
  destruct (le_lt_dec i j) as [H | H].
  - apply rsTnatLeT_of_le. exact H.
  - assert (HF : False).
    { assert (Hlt : (Nat.pow p j < Nat.pow p i)%nat)
        by (apply rsTL_pow_lt; lia).
      destruct Hd as [w Hw].
      assert (Hw0 : ((0 < w)%nat)).
      { assert ((Nat.pow p j <> 0)%nat) by (apply Nat.pow_nonzero; lia). lia. }
      rewrite Hw in *. nia. }
    exact (False_rect _ HF).
(* GRADE: T *)
Qed.
Lemma rsTL_pown_dec_pow : forall p i, (2 <= p)%nat -> (1 <= i)%nat ->
  Id (pown_dec p (Nat.pow p i)) true.
Proof.
  intros p i Hp Hi. unfold pown_dec. apply rsTidT_of_eq. apply existsb_exists.
  exists i. split.
  - pose proof (rsTL_le_pow p i Hp Hi) as Hle.
    pose proof ltac:(rsTnatle Hle) as Hle2. apply in_seq. lia.
  - apply Nat.eqb_eq. reflexivity.
(* GRADE: M *)
Qed.

Lemma rsTL_pow_base_unique : forall p q i j, is_prime_b p = true ->
  is_prime_b q = true -> (1 <= i)%nat -> (1 <= j)%nat ->
  Nat.pow p i = Nat.pow q j -> p = q.
Proof.
  intros p q i j Hpi Hqj Hi Hj Heq.
  assert (Hqp : (2 <= q)%nat).
  { destruct (rsTL_is_primeb_spec q Hqj) as [Hq2 _].
    pose proof ltac:(rsTnatle Hq2) as Hq3. lia. }
  assert (Hdp : rsTnatDvdT p (Nat.pow q j)).
  { rewrite <- Heq. apply rsTL_dvd_pow_self. exact Hi. }
  destruct (rsTL_is_primeb_spec q Hqj) as [_ Hsq].
  assert (H1c : rsTnatDvdT p q)
    by (pose proof ltac:(rsTdvd Hdp) as HdpP;
        apply (rsTL_prime_dvd_pow p j q Hpi HdpP Hj)).
  pose proof ltac:(rsTdvd H1c) as H1.
  assert (Hdq : rsTnatDvdT q (Nat.pow p i)).
  { rewrite Heq. apply rsTL_dvd_pow_self. exact Hj. }
  destruct (rsTL_is_primeb_spec p Hpi) as [Hp2 _].
  assert (H2c : rsTnatDvdT q p)
    by (pose proof ltac:(rsTdvd Hdq) as HdqP;
        apply (rsTL_prime_dvd_pow q i p Hqj HdqP Hi)).
  pose proof ltac:(rsTdvd H2c) as H2.
  assert (Hb1 : (p <= q)%nat).
  { assert (H1c2 : rsTnatLeT p q) by (apply rsTL_dvd_le; [ lia | exact H1 ]).
    pose proof ltac:(rsTnatle H1c2) as H1p. exact H1p. }
  assert (Hb2 : (q <= p)%nat).
  { pose proof ltac:(rsTnatle Hp2) as Hp22.
    assert (H2c2 : rsTnatLeT q p) by (apply rsTL_dvd_le; [ lia | exact H2 ]).
    pose proof ltac:(rsTnatle H2c2) as H2p. exact H2p. }
  lia.
(* GRADE: T *)
Qed.

Lemma rsTL_prime_pow_base_some : forall m q, prime_pow_base m = Some q ->
  prod (Id (is_prime_b q) true)
       (sigT (fun k => prod (rsTnatLeT 1 k) (rsTnatEqT (Nat.pow q k) m))).
Proof.
  intros m q H. unfold prime_pow_base in H.
  apply find_some in H. destruct H as [Hin Ht].
  apply andb_true_iff in Ht. destruct Ht as [Hpr Hpw].
  split.
  - apply rsTidT_of_eq. exact Hpr.
  - unfold pown_dec in Hpw.
    assert (Hfin : find (fun k : nat => Nat.eqb (Nat.pow q k) m)
                       (seq 1 m) <> None).
    { intro Hnone.
      assert (Hex : exists k : nat, In k (seq 1 m) /\
                      Nat.eqb (Nat.pow q k) m = true).
      { apply existsb_exists in Hpw.
        destruct Hpw as [k0 [Hek0 Hk0]].
        exists k0. split. exact Hek0. exact Hk0. }
      destruct Hex as [k0 [Hk0 Hek0]].
      pose proof (rsTL_find_none_spec (fun k : nat => Nat.eqb (Nat.pow q k) m)
                    (seq 1 m) Hnone k0 Hk0) as Hfid.
      pose proof (rsTopen_false Hfid) as Hfb.
      rewrite Hfb in Hek0. discriminate. }
    destruct (find (fun k : nat => Nat.eqb (Nat.pow q k) m) (seq 1 m))
      as [k |] eqn:Efind.
    + apply find_some in Efind. destruct Efind as [Hk Hek].
      apply in_seq in Hk. destruct Hk as [Hk1 _].
      apply Nat.eqb_eq in Hek.
      exists k. split.
      * apply rsTnatLeT_of_le. lia.
      * apply rsTnatEqT_of_eq. exact Hek.
    + exfalso. exact (Hfin eq_refl).
(* GRADE: T *)
Qed.

Lemma rsTL_prime_pow_base_pow : forall p i, is_prime_b p = true ->
  (2 <= p)%nat -> (1 <= i)%nat -> Id (prime_pow_base (Nat.pow p i)) (Some p).
Proof.
  intros p i Hpr Hp Hi. unfold prime_pow_base. apply rsTid_of_eq.
  apply (rsTL_find_seq _ 2 (Nat.pow p i) p).
  - apply in_seq.
    assert (Hle : (Nat.pow p 1 <= Nat.pow p i)%nat)
      by (apply Nat.pow_le_mono_r; [ lia | lia ]).
    rewrite Nat.pow_1_r in Hle.
    pose proof (rsTL_le_pow p i Hp Hi) as Hlp.
    pose proof ltac:(rsTnatle Hlp) as Hlp2. lia.
  - apply rsTandb_true.
    + apply rsTidT_of_eq. exact Hpr.
    + apply rsTL_pown_dec_pow. exact Hp. exact Hi.
  - intros y Hy. simpl.
    destruct (is_prime_b y) eqn:Ey.
    + destruct (pown_dec y (Nat.pow p i)) eqn:Ep.
      -- exfalso.
         assert (Hex : (exists k : nat, (1 <= k)%nat /\ Nat.pow y k = Nat.pow p i)).
         { unfold pown_dec in Ep. apply existsb_exists in Ep.
           destruct Ep as [k [Hk Hek]]. apply in_seq in Hk.
           exists k. split. lia. apply Nat.eqb_eq in Hek. exact Hek. }
         destruct Hex as [k [Hk Hek]].
         assert (Hyp : (2 <= y)%nat) by (apply rsTL_is_primeb_spec in Ey; lia).
         assert (Heq : y = p).
         { apply (rsTL_pow_base_unique y p k i Ey Hpr Hk Hi Hek). }
         lia.
      -- reflexivity.
    + reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTL_lambda_pow : forall p i, is_prime_b p = true -> (2 <= p)%nat ->
  (1 <= i)%nat -> rsTnatEqT (Lambda (Nat.pow p i)) p.
Proof.
  intros p i Hpr Hp Hi. unfold Lambda. apply rsTnatEqT_of_eq.
  rsTidrw (rsTL_prime_pow_base_pow p i Hpr Hp Hi).
  reflexivity.
(* GRADE: C *)
Qed.

Lemma rsTL_lambda_base : forall m, (2 <= Lambda m)%nat ->
  (exists k, (1 <= k)%nat /\ Nat.pow (Lambda m) k = m
             /\ is_prime_b (Lambda m) = true).
Proof.
  intros m H2. unfold Lambda in H2 |- *.
  destruct (prime_pow_base m) as [q |] eqn:E.
  - destruct (rsTL_prime_pow_base_some m q E) as [Hpr [k [Hk Hpk]]].
    pose proof ltac:(rsTnatle Hk) as Hk2.
    exists k. split. exact Hk2.
    split. pose proof ltac:(rsTeq Hpk) as Hpk2. exact Hpk2.
    exact (rsTopen_true Hpr).
  - lia.
(* GRADE: M *)
Qed.

Lemma rsTL_lambda_notpp : forall p i e, is_prime_b p = true -> (2 <= p)%nat ->
  (1 <= i)%nat -> (2 <= e)%nat -> ~ Nat.divide p e ->
  rsTnatEqT (Lambda (Nat.pow p i * e)) 1%nat.
Proof.
  intros p i e Hpr Hp Hi He2 Hnd. unfold Lambda.
  assert (Hne0 : (Nat.pow p i <> 0)%nat) by (apply Nat.pow_nonzero; lia).
  destruct (prime_pow_base (Nat.pow p i * e)) as [q |] eqn:E.
  - assert (HF : False).
    { destruct (rsTL_prime_pow_base_some _ q E) as [Hqpr [j [Hj HqjC]]].
      pose proof ltac:(rsTeq HqjC) as Hqj.
      assert (Hqp : (q = p)%nat).
      { destruct (rsTL_is_primeb_spec p Hpr) as [Hp2 _].
        pose proof ltac:(rsTnatle Hp2) as Hp22.
        assert (Hdp : Nat.divide p (Nat.pow q j)).
        { apply Nat.divide_trans with (Nat.pow p i).
          - pose proof ltac:(rsTdvd (rsTL_dvd_pow_self p i Hi)) as Hd1.
            exact Hd1.
          - rewrite Hqj, (Nat.mul_comm (Nat.pow p i) e).
            exists e. reflexivity. }
        assert (Hdpq : Nat.divide p q).
        { pose proof ltac:(rsTnatle Hj) as Hj2.
          pose proof ltac:(rsTdvd (rsTL_prime_dvd_pow p j q Hpr Hdp Hj2))
            as Hx. exact Hx. }
        pose proof (rsTopen_true Hqpr) as Hqpr2.
        destruct (rsTL_is_primeb_spec q Hqpr2) as [_ Hsq].
        destruct (Hsq p Hdpq) as [Eq1 | Eq1].
        - pose proof ltac:(rsTeq Eq1) as Eq2. lia.
        - pose proof ltac:(rsTeq Eq1) as Eq2. symmetry. exact Eq2. }
      subst q.
      assert (Hijc : rsTnatLeT i j).
      { apply (rsTL_lt_pow_inv p i j Hp).
        exists e. rewrite Hqj, Nat.mul_comm. reflexivity. }
      pose proof ltac:(rsTnatle Hijc) as Hij.
      destruct (Nat.eq_dec i j) as [Heij | Hne].
      + subst j. nia.
      + exfalso.
        assert (Heq2 : e = Nat.pow p (j - i)).
        { replace (Nat.pow p j) with
            (Nat.pow p i * Nat.pow p (j - i)) in Hqj
            by (rewrite <- Nat.pow_add_r; f_equal; lia).
          apply (proj1 (Nat.mul_cancel_l e (Nat.pow p (j - i)) (Nat.pow p i)
                          Hne0)).
          symmetry. exact Hqj. }
        apply Hnd. rewrite Heq2.
        apply Nat.divide_trans with (Nat.pow p (j - i)).
        -- pose proof ltac:(rsTdvd (rsTL_dvd_pow_self p (j - i) ltac:(lia)))
             as Hd3.
           exact Hd3.
        -- exists 1%nat. rewrite Nat.mul_1_l. reflexivity. }
    exact (False_rect _ HF).
  - apply id_refl.
(* GRADE: T *)
Qed.

(* The least prime divisor, by bounded scan. *)
Lemma rsTL_lsp_exists : forall m, (2 <= m)%nat ->
  sigT (fun p => prod (prod (rsTnatLeT 2 p) (rsTnatLeT p m))
           (prod (rsTnatDvdT p m)
              (prod (Id (is_prime_b p) true)
                 (forall e : nat, (2 <= e)%nat -> Nat.divide e m ->
                    rsTnatLeT p e)))).
Proof.
  intros m Hm.
  destruct (find (fun d => Nat.eqb (Nat.modulo m d) 0) (seq 2 m))
    as [p |] eqn:Efind.
  - assert (Hleast : forall e, (2 <= e)%nat -> Nat.divide e m -> rsTnatLeT p e).
    { intros e He2 Hed.
      destruct (le_lt_dec p e) as [H | H].
      - apply rsTnatLeT_of_le. exact H.
      - exfalso.
        assert (Hf := rsTL_find_least (fun d => Nat.eqb (Nat.modulo m d) 0)
                        2 m p Efind e ltac:(lia)).
        cbn in Hf.
        pose proof (rsTopen_true (rsTL_dvd_mod0 e m Hed)) as Hed2.
        pose proof (proj1 (Nat.eqb_eq _ _) Hed2) as Hed3.
        pose proof (rsTopen_false Hf) as Hfb.
        rewrite Hed3 in Hfb. discriminate Hfb. }
    apply find_some in Efind. destruct Efind as [Hin Ht].
    apply in_seq in Hin. destruct Hin as [Hlo _].
    apply Nat.eqb_eq in Ht.
    pose proof ltac:(rsTdvd (rsTL_mod0_dvd p m Ht)) as Ht2.
    assert (Hpm : (p <= m)%nat).
    { assert (HpmT : rsTnatLeT p m) by (apply rsTL_dvd_le; [ lia | exact Ht2 ]).
      pose proof ltac:(rsTnatle HpmT) as Hpm2. exact Hpm2. }
    assert (Hspec : forall d, Nat.divide d p -> d = 1%nat \/ d = p).
    { intros d Hd. destruct d as [| [| d']].
      - destruct Hd as [z Hz]. rewrite Nat.mul_0_r in Hz. lia.
      - left. reflexivity.
      - assert (Hdm : Nat.divide (S (S d')) m).
        { apply Nat.divide_trans with p. exact Hd. exact Ht2. }
        assert (Hge := Hleast (S (S d')) ltac:(lia) Hdm).
        pose proof ltac:(rsTnatle Hge) as Hge2.
        assert (Hle : rsTnatLeT (S (S d')) p)
          by (apply rsTL_dvd_le; [ lia | exact Hd ]).
        pose proof ltac:(rsTnatle Hle) as Hle2.
        right. lia. }
    exists p. split.
    + split.
      * apply rsTnatLeT_of_le. lia.
      * apply rsTnatLeT_of_le. exact Hpm.
    + split.
      * apply rsTnatDvdT_of_dvd. exact Ht2.
      * split.
        -- apply rsTL_is_primeb_true; [ lia | ].
           intros d Hd. destruct (Nat.eqb d 1) eqn:Ed1.
           ++ left. apply rsTnatEqT_of_eq. apply Nat.eqb_eq. exact Ed1.
           ++ right. apply rsTnatEqT_of_eq.
              assert (HE : d = p).
              { destruct (Hspec d Hd) as [E | E].
                - exfalso. apply (proj1 (Nat.eqb_neq d 1) Ed1). exact E.
                - exact E. }
              exact HE.
        -- exact Hleast.
  - exfalso.
    assert (Hin : In m (seq 2 m)) by (apply in_seq; lia).
    assert (Ht : Nat.eqb (Nat.modulo m m) 0 = true).
    { pose proof ltac:(rsTdvd (rsTL_dvd_refl m)) as Hrefl.
      exact (rsTopen_true (rsTL_dvd_mod0 m m Hrefl)). }
    assert (Hf := rsTL_find_none_spec (fun d => Nat.eqb (Nat.modulo m d) 0)
               (seq 2 m) Efind m Hin).
    cbn in Hf. pose proof (rsTopen_false Hf) as Hfb.
    rewrite Ht in Hfb. discriminate Hfb.
(* GRADE: T *)
Qed.

(* ==================== list products and divisor lists ==================== *)

Fixpoint rsTL_prod (l : list nat) : nat :=
  match l with
  | nil => 1%nat
  | x :: l' => x * rsTL_prod l'
  end.

Lemma rsTL_prod_app : forall l1 l2,
  rsTnatEqT (rsTL_prod (l1 ++ l2)) (rsTL_prod l1 * rsTL_prod l2).
Proof.
  intros l1 l2. induction l1 as [| a l1 IH].
  - apply rsTnatEqT_of_eq. cbn [app rsTL_prod]. lia.
  - cbn [app rsTL_prod]. apply rsTnatEqT_of_eq.
    pose proof ltac:(rsTeq IH) as IHp.
    rewrite IHp. apply Nat.mul_assoc.
(* GRADE: T *)
Qed.

Lemma rsTL_prod_perm : forall l1 l2, Permutation l1 l2 ->
  rsTnatEqT (rsTL_prod l1) (rsTL_prod l2).
Proof.
  intros l1 l2 H.
  assert (Hkey : rsTL_prod l1 = rsTL_prod l2).
  { induction H as [| x l1 l2 H IH | x y l | l1 lm l2 H1 IHH1 H2 IHH2].
    - reflexivity.
    - cbn [rsTL_prod] in *. rewrite IH. reflexivity.
    - cbn [rsTL_prod] in *. cbn [rsTL_prod]. nia.
    - rewrite IHH1, IHH2. reflexivity. }
  apply rsTnatEqT_of_eq. exact Hkey.
(* GRADE: T *)
Qed.

Lemma rsTL_prod_map_mul : forall (u v : nat -> nat) (l : list nat),
  rsTnatEqT (rsTL_prod (map (fun x => u x * v x) l))
    (rsTL_prod (map u l) * rsTL_prod (map v l)).
Proof.
  intros u v l. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [map rsTL_prod] in *. apply rsTnatEqT_of_eq.
    pose proof ltac:(rsTeq IH) as IHp. rewrite IHp. nia.
(* GRADE: T *)
Qed.

Lemma rsTL_prod_flat_map : forall (f : nat -> list nat) (l : list nat),
  rsTnatEqT (rsTL_prod (flat_map f l))
    (rsTL_prod (map (fun x => rsTL_prod (f x)) l)).
Proof.
  intros f l. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [flat_map map] in *. apply rsTnatEqT_of_eq.
    rsTeqrw (rsTL_prod_app (f a) (flat_map f l)).
    pose proof ltac:(rsTeq IH) as IHp. rewrite IHp. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTL_prod_map_ones : forall (f : nat -> nat) (l : list nat),
  (forall x, In x l -> f x = 1%nat) ->
  rsTnatEqT (rsTL_prod (map f l)) 1%nat.
Proof.
  intros f l H. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [map rsTL_prod]. apply rsTnatEqT_of_eq.
    pose proof ltac:(rsTeq (IH (fun x Hx => H x (or_intror Hx)))) as IHp.
    rewrite (H a (or_introl eq_refl)). lia.
(* GRADE: T *)
Qed.

Lemma rsTL_fold_left_gen : forall (l : list nat) acc,
  rsTnatEqT (fold_left Nat.mul l acc) (acc * rsTL_prod l).
Proof.
  intros l. induction l as [| a l IH].
  - intro acc. apply rsTnatEqT_of_eq. cbn [fold_left rsTL_prod]. lia.
  - intro acc. apply rsTnatEqT_of_eq. cbn [fold_left rsTL_prod].
    pose proof ltac:(rsTeq (IH (acc * a)%nat)) as IHp.
    rewrite IHp. nia.
(* GRADE: T *)
Qed.

Lemma rsTL_fold_bridge : forall l : list nat,
  rsTnatEqT (fold_left Nat.mul l 1%nat) (rsTL_prod l).
Proof.
  intro l. apply rsTnatEqT_trans with (1 * rsTL_prod l)%nat.
  - exact (rsTL_fold_left_gen l 1%nat).
  - apply rsTnatEqT_of_eq. apply Nat.mul_1_l.
(* GRADE: C *)
Qed.

Lemma rsTL_prod_map_if : forall m (l : list nat),
  rsTnatEqT (rsTL_prod (map (fun d => if Nat.eqb (Nat.modulo m d) 0
                               then Lambda d else 1%nat) l))
    (rsTL_prod (map Lambda (filter (fun d => Nat.eqb (Nat.modulo m d) 0) l))).
Proof.
  intros m l. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [map filter rsTL_prod]. apply rsTnatEqT_of_eq.
    destruct (Nat.eqb (Nat.modulo m a) 0).
    + cbn [map filter rsTL_prod].
      pose proof ltac:(rsTeq IH) as IHp. rewrite IHp. reflexivity.
    + cbn [map filter rsTL_prod].
      pose proof ltac:(rsTeq IH) as IHp. rewrite IHp. lia.
(* GRADE: T *)
Qed.

Definition rsTL_divs (m : nat) : list nat :=
  filter (fun d => Nat.eqb (Nat.modulo m d) 0) (seq 1 m).

Definition rsTL_DivProd (m : nat) : nat := rsTL_prod (map Lambda (rsTL_divs m)).

Definition rsTinT (x : nat) (l : list nat) : Set :=
  Id (existsb (Nat.eqb x) l) true.

Lemma rsTinT_of : forall x l, In x l -> rsTinT x l.
Proof.
  intros x l Hin. unfold rsTinT.
  destruct (existsb (Nat.eqb x) l) eqn:Hb.
  - apply id_refl.
  - exfalso.
    assert (Hb2 : existsb (Nat.eqb x) l = true).
    { apply (proj2 (existsb_exists (Nat.eqb x) l)).
      exists x. split. exact Hin. apply Nat.eqb_refl. }
    rewrite Hb in Hb2. discriminate.
(* GRADE: C *)
Qed.
(* Membership gate: a Set-carried membership premise is opened into the
   standard-library membership proposition on the premise side. *)
Ltac rsTin X :=
  let HX := fresh "HX" in pose proof X as HX;
  match type of HX with
  | rsTinT ?x ?l =>
      let Hin := fresh "Hin" in
      assert (Hin : In x l)
        by (unfold rsTinT in HX;
            destruct (existsb (Nat.eqb x) l) eqn:Hbx;
            [ destruct (proj1 (existsb_exists (Nat.eqb x) l) Hbx)
                as [x0 [Hin0 Heq0]];
              apply Nat.eqb_eq in Heq0; subst x0; exact Hin0
            | pose proof (rsTopen_true HX) as Hc;
              unfold rsT_is_true in Hc; discriminate Hc ]);
      exact Hin
  end.

Lemma rsTL_in_divs_f : forall m d, rsTinT d (rsTL_divs m) ->
  prod (rsTnatLeT 1 d)
       (prod (rsTnatLeT d m) (Id (Nat.eqb (Nat.modulo m d) 0) true)).
Proof.
  intros m d HinC.
  pose proof ltac:(rsTin HinC) as Hin.
  apply filter_In in Hin. destruct Hin as [HinF Hd].
  apply in_seq in HinF. destruct HinF as [Hlo Hhi].
  split.
  + apply rsTnatLeT_of_le. lia.
  + split.
    * apply rsTnatLeT_of_le. lia.
    * apply rsTidT_of_eq. exact Hd.
(* GRADE: T *)
Qed.

Lemma rsTL_in_divs_r : forall m d,
  Id (Nat.eqb (Nat.modulo m d) 0) true ->
  rsTnatLeT 1 d -> rsTnatLeT d m -> rsTinT d (rsTL_divs m).
Proof.
  intros m d Hd H1 H2. apply rsTinT_of.
  apply filter_In. split.
  + apply in_seq.
    pose proof ltac:(rsTnatle H1) as H1p.
    pose proof ltac:(rsTnatle H2) as H2p. lia.
  + exact (rsTopen_true Hd).
(* GRADE: M *)
Qed.


Lemma rsTL_divs_nodup : forall m, NoDup (rsTL_divs m).
Proof.
  intros m. unfold rsTL_divs. apply NoDup_filter. apply seq_NoDup.
(* GRADE: C *)
Qed.

Lemma rsTL_divs_split1 : forall m,
  Id (rsTL_divs (S m))
     (1%nat :: filter (fun d => Nat.eqb (Nat.modulo (S m) d) 0) (seq 2 m)).
Proof.
  intros m. unfold rsTL_divs. cbn [seq filter].
  apply rsTid_of_eq. rewrite Nat.mod_1_r. reflexivity.
(* GRADE: C *)
Qed.
(* ==================== the pairs enumeration and its permutation ==================== *)

Lemma rsTL_prod_map_ext : forall (u v : nat -> nat) (l : list nat),
  (forall x, In x l -> u x = v x) ->
  rsTnatEqT (rsTL_prod (map u l)) (rsTL_prod (map v l)).
Proof.
  intros u v l H. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [map rsTL_prod]. apply rsTnatEqT_of_eq.
    pose proof (proj1 (Nat.eqb_eq _ _)
                  (rsTopen_true (rsTnatEqT_eqb
                     (IH (fun x Hx => H x (or_intror Hx)))))) as IHp.
    rewrite (H a (or_introl eq_refl)). rewrite IHp. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTL_nodup_map_inj : forall (f : nat -> nat) (l : list nat),
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup l ->
  NoDup (map f l).
Proof.
  intros f l Hinj Hnd. induction l as [| a l IH].
  - cbn [map]. constructor.
  - cbn [map]. constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as [b [Hfb Hb]].
      destruct (proj1 (NoDup_cons_iff a l) Hnd) as [Hna _].
      assert (Hab : a = b)
        by (apply Hinj; [ left; reflexivity | right; exact Hb
                       | symmetry; exact Hfb ]).
      apply Hna. rewrite <- Hab in Hb. exact Hb.
    + apply IH.
      intros x y Hx Hy Heq.
      apply Hinj; [ right; exact Hx | right; exact Hy | exact Heq ].
      apply (proj2 (proj1 (NoDup_cons_iff a l) Hnd)).
(* GRADE: T *)
Qed.

Lemma rsTL_nodup_app : forall (A : Type) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  intros A l1 l2 H1 H2 Hd. induction l1 as [| a l1 IH].
  - exact H2.
  - cbn [app]. constructor.
    + intro Hin0. apply in_app_or in Hin0. destruct Hin0 as [Hx | Hx].
      * destruct (proj1 (NoDup_cons_iff a l1) H1) as [Hna _].
        exact (Hna Hx).
      * exact (Hd a (or_introl eq_refl) Hx).
    + apply IH.
      * exact (proj2 (proj1 (NoDup_cons_iff a l1) H1)).
      * intros x Hx. apply (Hd x (or_intror Hx)).
(* GRADE: T *)
Qed.

Lemma rsTL_nodup_flat_map : forall (f : nat -> list nat) (l : list nat),
  NoDup l -> (forall x, In x l -> NoDup (f x)) ->
  (forall x y, In x l -> In y l -> x <> y -> forall u, In u (f x) -> ~ In u (f y)) ->
  NoDup (flat_map f l).
Proof.
  intros f l Hl Hnd Hdisj. induction l as [| a l IH].
  - cbn [flat_map]. constructor.
  - cbn [flat_map]. apply rsTL_nodup_app.
    + apply Hnd. left. reflexivity.
    + apply IH.
      * apply (proj1 (NoDup_cons_iff a l) Hl).
      * intros x Hx. apply Hnd. right. exact Hx.
      * intros x y Hx Hy Hne u Hu Hin.
        exact (Hdisj x y (or_intror Hx) (or_intror Hy) Hne u Hu Hin).
    + intros x Hx Hflat.
      destruct (proj1 (NoDup_cons_iff a l) Hl) as [Hna _].
      apply in_flat_map in Hflat. destruct Hflat as [y' [Hy' Huy']].
      assert (Hne' : a <> y').
      { intro Hc. rewrite <- Hc in Hy'. exact (Hna Hy'). }
      exact (Hdisj a y' (or_introl eq_refl) (or_intror Hy') Hne' x Hx Huy').
(* GRADE: T *)
Qed.

Lemma rsTL_div_in_pairs : forall p k q, is_prime_b p = true -> (2 <= p)%nat ->
  ~ Nat.divide p q -> forall d, (1 <= d)%nat -> rsTnatDvdT d (Nat.pow p k * q) ->
  sigT (fun i => sigT (fun e => prod (rsTnatLeT i k)
           (prod (rsTinT e (rsTL_divs q)) (rsTnatEqT d (Nat.pow p i * e))))).
Proof.
  intros p k q Hpr Hp Hnd.
  assert (Hq1 : (1 <= q)%nat).
  { destruct q as [| q'].
    - exfalso. apply Hnd. exists 0%nat. reflexivity.
    - lia. }
  induction k as [| k' IH]; intros d Hd1 Hdvd.
  - rewrite Nat.pow_0_r, Nat.mul_1_l in Hdvd.
    exists 0%nat. exists d. split.
    + apply rsTnatLeT_of_le. lia.
    + split.
      * apply rsTL_in_divs_r.
        -- exact (rsTL_dvd_mod0 d q ltac:(rsTdvd Hdvd)).
        -- apply rsTnatLeT_of_le. lia.
        -- exact (rsTL_dvd_le d q ltac:(lia) ltac:(rsTdvd Hdvd)).
      * apply rsTnatEqT_of_eq. rewrite Nat.pow_0_r, Nat.mul_1_l. reflexivity.
  - destruct (Nat.eqb (Nat.modulo d p) 0) eqn:Edp.
    + pose proof (Nat.div_mod_eq d p) as Hdmw.
      pose proof (proj1 (Nat.eqb_eq _ _) Edp) as Edp2.
      set (w := d / p) in *.
      rewrite Edp2, Nat.add_0_r in Hdmw.
      rewrite (Nat.mul_comm p w) in Hdmw.
      assert (Hdw : Nat.divide w (Nat.pow p k' * q)).
      { pose proof ltac:(rsTdvd Hdvd) as Hdvdp.
        destruct Hdvdp as [cz Hcz].
        cbn [Nat.pow] in Hcz.
        rewrite Hdmw in Hcz.
        rewrite (Nat.mul_comm w p) in Hcz.
        rewrite (Nat.mul_assoc cz p w) in Hcz.
        rewrite (Nat.mul_comm cz p) in Hcz.
        rewrite <- (Nat.mul_assoc p cz w) in Hcz.
        rewrite (Nat.mul_comm cz w) in Hcz.
        rewrite <- (Nat.mul_assoc p (Nat.pow p k') q) in Hcz.
        assert (Hp0 : (p <> 0)%nat) by lia.
        apply (proj1 (Nat.mul_cancel_l (Nat.pow p k' * q) (w * cz) p Hp0))
          in Hcz.
        rewrite (Nat.mul_comm w cz) in Hcz.
        exists cz. exact Hcz. }
      assert (Hw1 : (1 <= w)%nat) by nia.
      destruct (IH w Hw1 (rsTnatDvdT_of_dvd _ _ Hdw))
        as [i [e [Hik [Hin_e Hde]]]].
      exists (S i). exists e. split.
      * apply rsTnatLeT_of_le. pose proof ltac:(rsTnatle Hik) as Hik2. lia.
      * split. exact Hin_e.
        cbn [Nat.pow].
        apply rsTnatEqT_trans with (w * p)%nat.
        -- apply rsTnatEqT_of_eq. exact Hdmw.
        -- apply rsTnatEqT_trans with ((Nat.pow p i * e) * p)%nat.
           ++ exact (rsTnatEqT_mul_r w (Nat.pow p i * e) p Hde).
           ++ apply rsTnatEqT_of_eq. nia.
    + apply Nat.eqb_neq in Edp.
      assert (Hnpd : ~ Nat.divide p d).
      { intro Hc.
        pose proof (proj1 (Nat.eqb_eq _ _)
                      (rsTopen_true (rsTL_dvd_mod0 p d Hc))) as Hcz.
        rewrite Hcz in Edp. lia. }
      assert (Hg1T : rsTnatEqT (Nat.gcd d p) 1%nat)
        by (apply rsTL_gcd_one_of_notdvd; [ exact Hpr | lia | exact Hnpd ]).
      pose proof ltac:(rsTeq Hg1T) as Hg1.
      pose proof ltac:(rsTdvd Hdvd) as HdvdP.
      cbn [Nat.pow] in HdvdP.
      rewrite <- Nat.mul_assoc in HdvdP.
      destruct (IH d Hd1
                  (rsTL_coprime_dvd d p (Nat.pow p k' * q) Hd1 Hg1 HdvdP))
        as [i [e [Hik [Hin_e Hde]]]].
      exists i. exists e. split.
      * apply rsTnatLeT_of_le. pose proof ltac:(rsTnatle Hik) as Hik2. lia.
      * split. exact Hin_e. exact Hde.
(* GRADE: T *)
Qed.

Lemma rsTL_pair_inj_le : forall p q i1 i2 e1 e2, is_prime_b p = true ->
  (2 <= p)%nat -> ~ Nat.divide p q -> (i1 <= i2)%nat ->
  In e1 (rsTL_divs q) -> In e2 (rsTL_divs q) ->
  Nat.pow p i1 * e1 = Nat.pow p i2 * e2 -> rsTnatEqT e1 e2.
Proof.
  intros p q i1 i2 e1 e2 Hpr Hp Hnd Hij Hin1 Hin2 Heq.
  pose proof (rsTinT_of _ _ Hin1) as Cin1.
  pose proof (rsTinT_of _ _ Hin2) as Cin2.
  destruct (rsTL_in_divs_f q e1 Cin1) as [Hb1a [Hb1b Hd1c]].
  destruct (rsTL_in_divs_f q e2 Cin2) as [Hb2a [Hb2b Hd2c]].
  pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true Hd1c)) as Hd1.
  pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true Hd2c)) as Hd2.
  replace i2 with (i1 + (i2 - i1)) in Heq by lia.
  rewrite Nat.pow_add_r, <- Nat.mul_assoc in Heq.
  assert (Hne0 : (Nat.pow p i1 <> 0)%nat) by (apply Nat.pow_nonzero; lia).
  apply (proj1 (Nat.mul_cancel_l e1 (Nat.pow p (i2 - i1) * e2) (Nat.pow p i1)
                  Hne0)) in Heq.
  destruct (Nat.eq_dec i1 i2) as [Hei | Hne].
  - rewrite Hei in Heq. rewrite Nat.sub_diag, Nat.pow_0_r, Nat.mul_1_l in Heq.
    apply rsTnatEqT_of_eq. exact Heq.
  - exfalso.
    assert (Hpe1c : rsTnatDvdT p e1).
    { rewrite Heq, (Nat.mul_comm (Nat.pow p (i2 - i1)) e2).
      assert (Hprem : rsTnatDvdT p (Nat.pow p (i2 - i1))).
      { apply rsTL_dvd_pow_self. lia. }
      pose proof ltac:(rsTdvd Hprem) as Hprem2.
      apply rsTL_dvd_mul_r. exact Hprem2. }
    pose proof ltac:(rsTdvd Hpe1c) as Hpe1.
    assert (Hpe1q : Nat.divide p q).
    { apply Nat.divide_trans with e1. exact Hpe1.
      pose proof ltac:(rsTdvd (rsTL_mod0_dvd e1 q Hd1)) as Hd1d.
      exact Hd1d. }
    apply Hnd. exact Hpe1q.
(* GRADE: T *)
Qed.

Lemma rsTL_pair_inj : forall p q i1 i2 e1 e2, is_prime_b p = true ->
  (2 <= p)%nat -> ~ Nat.divide p q -> In e1 (rsTL_divs q) -> In e2 (rsTL_divs q) ->
  Nat.pow p i1 * e1 = Nat.pow p i2 * e2 ->
  prod (rsTnatEqT i1 i2) (rsTnatEqT e1 e2).
Proof.
  intros p q i1 i2 e1 e2 Hpr Hp Hnd Hin1 Hin2 Heq.
  pose proof (rsTinT_of _ _ Hin1) as Cin1.
  pose proof (rsTinT_of _ _ Hin2) as Cin2.
  destruct (rsTL_in_divs_f q e1 Cin1) as [Hb1a [Hb1b Hd1c]].
  destruct (rsTL_in_divs_f q e2 Cin2) as [Hb2a [Hb2b Hd2c]].
  pose proof ltac:(rsTnatle Hb1a) as Hb1.
  pose proof ltac:(rsTnatle Hb2a) as Hb2.
  pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true Hd1c)) as Hd1.
  pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true Hd2c)) as Hd2.
  destruct (le_lt_dec i1 i2) as [Hle | Hgt].
  - assert (He1e2 := rsTL_pair_inj_le p q i1 i2 e1 e2 Hpr Hp Hnd Hle Hin1 Hin2 Heq).
    assert (Hii : rsTnatEqT i1 i2).
    { assert (Hne0 : (e1 <> 0)%nat) by lia.
      pose proof ltac:(rsTeq He1e2) as HE12.
      rewrite <- HE12 in Heq.
      apply (proj1 (Nat.mul_cancel_r (Nat.pow p i1) (Nat.pow p i2) e1 Hne0)) in Heq.
      exact (rsTL_pow_inj p i1 i2 Hp Heq). }
    split. exact Hii. exact He1e2.
  - assert (He2e1 := rsTL_pair_inj_le p q i2 i1 e2 e1 Hpr Hp Hnd
                       ltac:(lia) Hin2 Hin1 (eq_sym Heq)).
    assert (Hii : rsTnatEqT i1 i2).
    { assert (Hne0 : (e1 <> 0)%nat) by lia.
      pose proof ltac:(rsTeq He2e1) as HE21.
      rewrite HE21 in Heq.
      apply (proj1 (Nat.mul_cancel_r (Nat.pow p i1) (Nat.pow p i2) e1 Hne0)) in Heq.
      exact (rsTL_pow_inj p i1 i2 Hp Heq). }
    split. exact Hii. apply rsTnatEqT_sym. exact He2e1.
(* GRADE: T *)
Qed.

(* ==================== C3: DivProd m = m and the face ==================== *)

Lemma rsTL_dvd_mul_intro : forall a b c d,
  Nat.divide a b -> Nat.divide c d -> rsTnatDvdT (a * c) (b * d).
Proof.
  intros a b c d Hd1 Hd2. apply rsTnatDvdT_of_dvd.
  destruct Hd1 as [z Hz]. destruct Hd2 as [w Hw].
  exists (z * w).
  rewrite Hw, Hz. nia.
(* GRADE: M *)
Qed.

Lemma rsTL_dvd_pow_mono : forall p i k, (i <= k)%nat ->
  rsTnatDvdT (Nat.pow p i) (Nat.pow p k).
Proof.
  intros p i k Hik. apply rsTnatDvdT_of_dvd.
  exists (Nat.pow p (k - i)).
  rewrite <- Nat.pow_add_r. f_equal. lia.
(* GRADE: M *)
Qed.

Definition rsTL_pairlist (p q k : nat) : list nat :=
  flat_map (fun i => map (fun e => Nat.pow p i * e) (rsTL_divs q)) (seq 0 (S k)).


Lemma rsTL_pairlist_in_f : forall p q k x, is_prime_b p = true -> (2 <= p)%nat ->
  ~ Nat.divide p q ->
  rsTinT x (rsTL_pairlist p q k) ->
  prod (rsTnatLeT 1 x) (rsTnatDvdT x (Nat.pow p k * q)).
Proof.
  intros p q k x Hpr Hp Hnd HinC.
  pose proof ltac:(rsTin HinC) as Hin.
  unfold rsTL_pairlist in Hin.
  assert (Hkey : (1 <= x)%nat /\ Nat.divide x (Nat.pow p k * q)).
  { apply in_flat_map in Hin. destruct Hin as [i [Hik Hin]].
    apply in_seq in Hik. destruct Hik as [_ Hik].
    apply in_map_iff in Hin. destruct Hin as [e [Heq Hin]].
    destruct (rsTL_in_divs_f q e (rsTinT_of _ _ Hin)) as [Hbe [HbeT Hd1c]].
    pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true Hd1c)) as Hmd.
    split.
    + rewrite <- Heq.
      assert (Hpi0 : (Nat.pow p i <> 0)%nat)
        by (apply Nat.pow_nonzero; lia).
      pose proof ltac:(rsTnatle Hbe) as Hbe2p.
      nia.
    + rewrite <- Heq.
      assert (H1 : Nat.divide (Nat.pow p i) (Nat.pow p k)).
      { pose proof (rsTL_dvd_pow_mono p i k ltac:(lia)) as C1.
        pose proof ltac:(rsTdvd C1) as C1p. exact C1p. }
      assert (H2 : Nat.divide e q).
      { pose proof (rsTL_mod0_dvd e q Hmd) as C2.
        pose proof ltac:(rsTdvd C2) as C2p. exact C2p. }
      destruct H1 as [z Hz]. destruct H2 as [w Hw].
      exists (z * w).
      rewrite Hw, Hz. nia. }
  destruct Hkey as [Hx1 Hdvd].
  split.
  + apply rsTnatLeT_of_le. exact Hx1.
  + apply rsTnatDvdT_of_dvd. exact Hdvd.
(* GRADE: T *)
Qed.

Lemma rsTL_pairlist_in_r : forall p q k x, is_prime_b p = true -> (2 <= p)%nat ->
  ~ Nat.divide p q -> (1 <= x)%nat -> Nat.divide x (Nat.pow p k * q) ->
  rsTinT x (rsTL_pairlist p q k).
Proof.
  intros p q k x Hpr Hp Hnd Hx1 Hdvd.
  destruct (rsTL_div_in_pairs p k q Hpr Hp Hnd x Hx1
                (rsTnatDvdT_of_dvd _ _ Hdvd))
    as [i [e [Hik [Hin_e Hde]]]].
  apply rsTinT_of. unfold rsTL_pairlist. apply in_flat_map.
  exists i. split.
  + apply in_seq. pose proof ltac:(rsTnatle Hik) as Hik2. lia.
  + apply in_map_iff. exists e. split.
    * pose proof ltac:(rsTeq Hde) as Hde2. rewrite Hde2. reflexivity.
    * pose proof ltac:(rsTin Hin_e) as Hine2. exact Hine2.
(* GRADE: T *)
Qed.

Lemma rsTL_pairlist_nodup : forall p q k, is_prime_b p = true -> (2 <= p)%nat ->
  ~ Nat.divide p q -> NoDup (rsTL_pairlist p q k).
Proof.
  intros p q k Hpr Hp Hnd. unfold rsTL_pairlist.
  apply rsTL_nodup_flat_map.
  - apply seq_NoDup.
  - intros i _. apply rsTL_nodup_map_inj.
    + intros e1 e2 He1 He2 Heq.
      destruct (rsTL_pair_inj p q i i e1 e2 Hpr Hp Hnd He1 He2 Heq)
        as [_ He].
      pose proof ltac:(rsTeq He) as Heq2. exact Heq2.
    + apply rsTL_divs_nodup.
  - intros i j _ _ Hne u Hu1 Hu2.
    apply in_map_iff in Hu1. apply in_map_iff in Hu2.
    destruct Hu1 as [e1 [Heq1 Hin1]]. destruct Hu2 as [e2 [Heq2 Hin2]].
    assert (Hcon : i = j /\ e1 = e2).
    { pose proof (rsTL_pair_inj p q i j e1 e2 Hpr Hp Hnd Hin1 Hin2
                    ltac:(rewrite Heq1, Heq2; reflexivity)) as [Hij Hee].
      pose proof ltac:(rsTeq Hij) as Hij2.
      pose proof ltac:(rsTeq Hee) as Hee2.
      split. exact Hij2. exact Hee2. }
    apply Hne. exact (proj1 Hcon).
(* GRADE: T *)
Qed.

Lemma rsTL_divs_pairs_perm : forall p q k, is_prime_b p = true -> (2 <= p)%nat ->
  ~ Nat.divide p q ->
  Permutation (rsTL_divs (Nat.pow p k * q)) (rsTL_pairlist p q k).
Proof.
  intros p q k Hpr Hp Hnd.
  assert (Hq1 : (1 <= q)%nat).
  { destruct q as [| q'].
    - exfalso. apply Hnd. exists 0%nat. reflexivity.
    - lia. }
  assert (Hpk0 : (Nat.pow p k <> 0)%nat) by (apply Nat.pow_nonzero; lia).
  apply (NoDup_Permutation (rsTL_divs_nodup (Nat.pow p k * q))
           (rsTL_pairlist_nodup p q k Hpr Hp Hnd)).
  intros x. split.
  - intros Hin.
    assert (Hx2 : (1 <= x)%nat /\ Nat.divide x (Nat.pow p k * q)).
    { destruct (rsTL_in_divs_f (Nat.pow p k * q) x (rsTinT_of _ _ Hin))
        as [Hb1 [Hb2 Hd1c]].
      pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true Hd1c)) as Hmd.
      split.
      + pose proof ltac:(rsTnatle Hb1) as Hb1p. exact Hb1p.
      + pose proof ltac:(rsTdvd (rsTL_mod0_dvd x (Nat.pow p k * q) Hmd))
          as Hdv. exact Hdv. }
    destruct Hx2 as [Hx1 Hdvd].
    pose proof (rsTL_pairlist_in_r p q k x Hpr Hp Hnd Hx1 Hdvd) as HinT.
    pose proof ltac:(rsTin HinT) as HinP. exact HinP.
  - intros Hin.
    destruct (rsTL_pairlist_in_f p q k x Hpr Hp Hnd (rsTinT_of _ _ Hin))
      as [Hx1 HdvdT].
    pose proof ltac:(rsTdvd HdvdT) as Hdvd.
    assert (Hpos : (0 < Nat.pow p k * q)%nat).
    { assert (Hpk1 : (1 <= Nat.pow p k)%nat) by lia.
      nia. }
    assert (HxmT : rsTnatLeT x (Nat.pow p k * q))
      by (apply rsTL_dvd_le; [ exact Hpos | exact Hdvd ]).
    pose proof (rsTL_in_divs_r (Nat.pow p k * q) x
             (rsTnatDvdT_mod HdvdT) Hx1 HxmT) as Cdiv.
    pose proof ltac:(rsTin Cdiv) as Hin2. exact Hin2.
(* GRADE: T *)
Qed.

Lemma rsTL_prod_pair_group : forall p D l,
  rsTnatEqT (rsTL_prod (map Lambda (flat_map (fun i => map (fun e => Nat.pow p i * e) D) l)))
    (rsTL_prod (map (fun i => rsTL_prod (map (fun e => Lambda (Nat.pow p i * e)) D)) l)).
Proof.
  intros p D l. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [flat_map map rsTL_prod]. apply rsTnatEqT_of_eq.
    rewrite map_app.
    rsTeqrw (rsTL_prod_app (map Lambda (map (fun e => p ^ a * e) D))
              (map Lambda (flat_map (fun i => map (fun e => p ^ i * e) D) l))).
    pose proof ltac:(rsTeq IH) as IHp. rewrite IHp, map_map. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTL_DivProd_pair_split : forall p q k, is_prime_b p = true ->
  (2 <= p)%nat -> ~ Nat.divide p q ->
  rsTnatEqT (rsTL_DivProd (Nat.pow p k * q))
    (rsTL_prod (map (fun i => rsTL_prod (map (fun e => Lambda (Nat.pow p i * e))
                                            (rsTL_divs q)))
                   (seq 0 (S k)))).
Proof.
  intros p q k Hpr Hp Hnd. unfold rsTL_DivProd.
  rsTeqrw (rsTL_prod_perm _ _
    (Permutation_map Lambda (rsTL_divs_pairs_perm p q k Hpr Hp Hnd))).
  unfold rsTL_pairlist.
  rsTeqrw (rsTL_prod_pair_group p (rsTL_divs q) (seq 0 (S k))).
  apply rsTnatEqT_of_eq. reflexivity.
(* GRADE: C *)
Qed.

Lemma rsTL_col_zero : forall p q,
  rsTnatEqT (rsTL_prod (map (fun e => Lambda (Nat.pow p 0 * e)) (rsTL_divs q)))
    (rsTL_DivProd q).
Proof.
  intros p q.
  exact (rsTL_prod_map_ext (fun e => Lambda (Nat.pow p 0 * e)) Lambda
           (rsTL_divs q) (fun e _ => f_equal Lambda (Nat.mul_1_l e))).
(* GRADE: C *)
Qed.

Lemma rsTL_col_pos : forall p q i, is_prime_b p = true -> (2 <= p)%nat ->
  ~ Nat.divide p q -> (1 <= i)%nat ->
  rsTnatEqT (rsTL_prod (map (fun e => Lambda (Nat.pow p i * e)) (rsTL_divs q)))
    p%nat.
Proof.
  intros p q i Hpr Hp Hnd Hi1.
  assert (Hq1 : (1 <= q)%nat).
  { destruct q as [| q'].
    - exfalso. apply Hnd. exists 0%nat. reflexivity.
    - lia. }
  replace q with (S (q - 1)) in Hnd |- * by lia.
  rsTidrw (rsTL_divs_split1 (q - 1)).
  cbn [map rsTL_prod].
  assert (Hones : rsTnatEqT (rsTL_prod (map (fun e => Lambda (Nat.pow p i * e))
    (filter (fun d => Nat.eqb (Nat.modulo (S (q - 1)) d) 0) (seq 2 (q - 1)))))
    1%nat).
  { apply rsTL_prod_map_ones. intros e He.
    apply filter_In in He. destruct He as [Hin Heq].
    apply in_seq in Hin. destruct Hin as [Hge _].
    apply Nat.eqb_eq in Heq.
    pose proof ltac:(rsTdvd (rsTL_mod0_dvd e (S (q - 1)) Heq)) as Hed.
    assert (Hnde : ~ Nat.divide p e).
    { intro Hc. apply Hnd. apply Nat.divide_trans with (m := e); assumption. }
    pose proof (rsTL_lambda_notpp p i e Hpr Hp Hi1 ltac:(lia) Hnde) as HL.
    exact (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb HL))). }
  pose proof ltac:(rsTeq Hones) as Hones2.
  rewrite Hones2, Nat.mul_1_r, Nat.mul_1_r.
  rsTeqrw (rsTL_lambda_pow p i Hpr Hp Hi1).
  apply rsTnatEqT_of_eq. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTL_prod_map_const : forall c l,
  rsTnatEqT (rsTL_prod (map (fun _ : nat => c) l)) (Nat.pow c (length l)).
Proof.
  intros c l. induction l as [| a l IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - cbn [map rsTL_prod length]. apply rsTnatEqT_of_eq.
    pose proof ltac:(rsTeq IH) as IHp.
    rewrite IHp. symmetry. apply Nat.pow_succ_r'.
(* GRADE: T *)
Qed.

Lemma rsTL_DivProd_pair_split2 : forall p q k, is_prime_b p = true ->
  (2 <= p)%nat -> ~ Nat.divide p q ->
  rsTnatEqT (rsTL_DivProd (Nat.pow p k * q))
    (Nat.pow p k * rsTL_DivProd q).
Proof.
  intros p q k Hpr Hp Hnd.
  rsTeqrw (rsTL_DivProd_pair_split p q k Hpr Hp Hnd).
  replace (seq 0 (S k)) with (0%nat :: seq 1 k) by reflexivity.
  cbn [map rsTL_prod].
  rsTeqrw (rsTL_col_zero p q).
  assert (Hpt : forall i, In i (seq 1 k) ->
    rsTL_prod (map (fun e => Lambda (Nat.pow p i * e)) (rsTL_divs q)) = p%nat).
  { intros i Hii. apply in_seq in Hii. destruct Hii as [Hlo _].
    pose proof (rsTL_col_pos p q i Hpr Hp Hnd Hlo) as HC.
    exact (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb HC))). }
  rsTeqrw (rsTL_prod_map_ext
             (fun i => rsTL_prod (map (fun e => Lambda (Nat.pow p i * e))
                                      (rsTL_divs q)))
             (fun _ => p) (seq 1 k) Hpt).
  rsTeqrw (rsTL_prod_map_const p (seq 1 k)).
  rewrite length_seq.
  apply rsTnatEqT_of_eq. apply Nat.mul_comm.
(* GRADE: T *)
Qed.

Lemma rsTL_pow_extract_aux : forall bound m p, (m <= bound)%nat ->
  (2 <= m)%nat -> is_prime_b p = true -> (2 <= p)%nat -> Nat.divide p m ->
  sigT (fun k => sigT (fun q => prod (rsTnatLeT 1 k)
           (prod (rsTnatEqT (Nat.pow p k * q) m)
             (prod (Id (Nat.eqb (Nat.modulo q p) 0) false)
                   (rsTnatLtT q m))))).
Proof.
  induction bound as [| bound IH]; intros m p Hm H2 Hpr Hp Hdvd.
  - lia.
  - destruct (Nat.eq_dec m p) as [Hme | Hme].
    + exists 1%nat. exists 1%nat. split.
      * apply rsTnatLeT_of_le. lia.
      * split.
        -- apply rsTnatEqT_of_eq.
           rewrite Hme. cbn [Nat.pow]. rewrite Nat.mul_1_r, Nat.mul_1_r.
           reflexivity.
        -- split.
           ++ apply rsTidF_of_eq. apply (proj2 (Nat.eqb_neq _ _)).
              intro Hc.
              pose proof ltac:(rsTdvd (rsTL_mod0_dvd p 1 Hc)) as Hd1p.
              pose proof ltac:(rsTeq (rsTL_dvd_1_inv p Hd1p)) as Hp1.
              lia.
           ++ apply rsTnatLtT_of_lt. lia.
    + assert (HEd : Id (Nat.eqb (Nat.modulo m p) 0) true)
        by exact (rsTL_dvd_mod0 p m Hdvd).
      pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true HEd)) as Hzmod.
      assert (Hpm : (p <= m)%nat).
      { destruct Hdvd as [w Hw].
        assert (Hw1 : (1 <= w)%nat).
        { destruct w as [| w']; [ rewrite Nat.mul_0_l in Hw; lia | lia ]. }
        pose proof (Nat.mul_le_mono_r 1 w p Hw1) as HL.
        rewrite Nat.mul_1_l in HL. rewrite Hw. exact HL. }
      pose proof (Nat.div_mod_eq m p) as Hz0.
      rewrite Hzmod, Nat.add_0_r, (Nat.mul_comm p (m / p)) in Hz0.
      set (z := m / p) in Hz0.
      pose proof Hz0 as Hz.
      assert (Hz2 : (2 <= z)%nat).
      { destruct z as [| z'].
        - rewrite Hz in Hm. lia.
        - destruct z' as [| z''].
          + rewrite Hz, Nat.mul_1_l in Hme. congruence.
          + lia. }
      assert (Hzlt : (z < m)%nat).
      { rewrite Hz.
        assert (H1 : (z * 1 < z * p)%nat)
          by (apply (proj1 (Nat.mul_lt_mono_pos_l z 1 p ltac:(lia))); lia).
        rewrite Nat.mul_1_r in H1. exact H1. }
      destruct (Nat.eqb (Nat.modulo z p) 0) eqn:Ez.
      * assert (Hdz : Nat.divide p z).
        { pose proof ltac:(rsTdvd (rsTL_mod0_dvd p z
              (proj1 (Nat.eqb_eq _ _) Ez))) as Hdz2. exact Hdz2. }
        destruct (IH z p ltac:(lia) Hz2 Hpr Hp Hdz)
          as [k [q [Hk1 [Hkq [Hknd Hkqlt]]]]].
        exists (S k). exists q. split.
        -- apply rsTnatLeT_of_le. lia.
        -- split.
           ++ apply rsTnatEqT_of_eq.
              rewrite Hz, Nat.pow_succ_r', <- Nat.mul_assoc.
              pose proof ltac:(rsTeq Hkq) as Hkq2. rewrite Hkq2.
              apply Nat.mul_comm.
           ++ split.
              ** exact Hknd.
              ** apply rsTnatLtT_of_lt.
                 assert (Hzp1 : (z * 1 <= z * p)%nat)
                   by (apply (Nat.mul_le_mono_l 1 p z); lia).
                 rewrite Nat.mul_1_r in Hzp1.
                 pose proof ltac:(rsTnatlt Hkqlt) as Hkqlt2.
                 rewrite Hz. lia.
      * exists 1%nat. exists z. split.
        -- apply rsTnatLeT_of_le. lia.
        -- split.
           ++ apply rsTnatEqT_of_eq.
              rewrite Hz. cbn [Nat.pow]. rewrite Nat.mul_1_r.
              apply Nat.mul_comm.
           ++ split.
              ** apply rsTidF_of_eq. exact Ez.
              ** apply rsTnatLtT_of_lt. exact Hzlt.
(* GRADE: T *)
Qed.

Lemma rsTL_DivProd_one : rsTnatEqT (rsTL_DivProd 1) 1%nat.
Proof.
  unfold rsTL_DivProd, rsTL_divs. cbn [seq filter].
  rewrite Nat.mod_1_r. cbn [Nat.eqb map rsTL_prod].
  apply rsTnatEqT_of_eq. cbn [Lambda]. reflexivity.
(* GRADE: C *)
Qed.

Lemma rsTL_DivProd_eq_aux : forall bound m, (m <= bound)%nat ->
  (1 <= m)%nat -> rsTnatEqT (rsTL_DivProd m) m.
Proof.
  induction bound as [| bound IH]; intros m Hm H1.
  - assert (Heq : (m = 1)%nat) by lia. subst m. exact rsTL_DivProd_one.
  - destruct (Nat.eq_dec m 1) as [He | He].
    + subst m. exact rsTL_DivProd_one.
    + assert (H2 : (2 <= m)%nat) by lia.
      destruct (rsTL_lsp_exists m H2) as [p [[Hp2a Hp2b] [Hpd [Hppr _]]]].
      pose proof (rsTopen_true Hppr) as Hppr2.
      pose proof ltac:(rsTnatle Hp2a) as Hp2a2.
      destruct (rsTL_pow_extract_aux m m p ltac:(lia) H2 Hppr2 Hp2a2
                  (ltac:(rsTdvd Hpd))) as [k [q [Hk1 [Hkm [Hknd _]]]]].
      assert (Hq1 : (1 <= q)%nat).
      { destruct q as [| q'].
        - exfalso.
          pose proof (rsTopen_false Hknd) as Hnz.
          rewrite Nat.Div0.mod_0_l in Hnz. cbn in Hnz. discriminate Hnz.
        - lia. }
      pose proof ltac:(rsTnatle Hk1) as Hk1b.
      assert (Hpk0 : (Nat.pow p k <> 0)%nat) by (apply Nat.pow_nonzero; lia).
      assert (Hqm : (q < m)%nat).
      { pose proof ltac:(rsTnatle Hp2a) as Hp2.
        rsTeqrwb Hkm.
        rewrite (Nat.mul_comm (Nat.pow p k) q).
        assert (Hpk1 : (1 < Nat.pow p k)%nat).
        { apply Nat.lt_le_trans with p.
          - exact Hp2.
          - rewrite <- (Nat.pow_1_r p) at 1.
            apply Nat.pow_le_mono_r; [ lia | lia ]. }
        replace q with (q * 1) at 1 by lia.
        apply (proj1 (Nat.mul_lt_mono_pos_l q 1 (Nat.pow p k) Hq1)).
        exact Hpk1. }
      pose proof (rsTopen_true Hppr) as Hpr2.
      pose proof ltac:(rsTnatle Hp2a) as Hp2.
      assert (Hnd2 : ~ Nat.divide p q).
      { intro Hc.
        pose proof (rsTopen_true (rsTL_dvd_mod0 p q Hc)) as Hc2.
        pose proof (rsTopen_false Hknd) as Hk2.
        exact (Bool.diff_true_false (eq_trans (eq_sym Hc2) Hk2)). }
      rsTeqrwb Hkm.
      rsTeqrw (rsTL_DivProd_pair_split2 p q k Hpr2 Hp2 Hnd2).
      rsTeqrw (IH q ltac:(lia) Hq1).
      apply rsTnatEqT_of_eq. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTL_DivProd_eq : forall m, (1 <= m)%nat -> rsTnatEqT (rsTL_DivProd m) m.
Proof.
  intros m H1. exact (rsTL_DivProd_eq_aux m m ltac:(lia) H1).
(* GRADE: M *)
Qed.

Lemma rsTL_div_succ_case : forall n d, (1 <= d)%nat ->
  sum (prod (rsTnatDvdT d (S n))
            (rsTnatEqT (Nat.div (S n) d) (S (Nat.div n d))))
      (rsTnatEqT (Nat.div (S n) d) (Nat.div n d)).
Proof.
  intros n d Hd1.
  pose proof (Nat.mod_upper_bound n d ltac:(lia)) as Hb.
  destruct (Nat.eq_dec (Nat.modulo n d) (d - 1)) as [Hr | Hr].
  - left. split.
    + apply rsTnatDvdT_of_dvd. exists (S (Nat.div n d)).
      pose proof (Nat.div_mod n d ltac:(lia)) as Hdm. rewrite Hr in Hdm.
      lia.
    + apply rsTnatEqT_of_eq. symmetry.
      apply (Nat.div_unique (S n) d (S (Nat.div n d)) 0%nat); [ lia | ].
      pose proof (Nat.div_mod n d ltac:(lia)) as Hdm. rewrite Hr in Hdm.
      lia.
  - right.
    apply rsTnatEqT_of_eq. symmetry.
    apply (Nat.div_unique (S n) d (Nat.div n d) (S (Nat.modulo n d))); [ | ].
    + lia.
    + pose proof (Nat.div_mod n d ltac:(lia)) as Hdm. lia.
(* GRADE: T *)
Qed.

Lemma rsTL_seq_tail_split : forall n, (1 <= n)%nat ->
  Id (seq 2 n) (seq 2 (n - 1) ++ (S n) :: nil).
Proof.
  intros n Hn.
  assert (Hsp : seq 2 ((n - 1) + 1) = seq 2 (n - 1) ++ seq (2 + (n - 1)) 1)
    by (apply seq_app).
  replace ((n - 1) + 1) with n in Hsp by lia.
  replace (2 + (n - 1)) with (S n) in Hsp by lia.
  apply rsTid_of_eq. rewrite Hsp. cbn [seq]. reflexivity.
(* GRADE: M *)
Qed.

Definition rsTLamFloor (n : nat) : nat :=
  rsTL_prod (map (fun d => Nat.pow (Lambda d) (Nat.div n d))
                 (seq 2 (Nat.pred n))).

Lemma rsTLamFloor_0 : rsTLamFloor 0 = 1%nat.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma rsTLamFloor_step_pos : forall n, (1 <= n)%nat ->
  rsTLamFloor (S n) = rsTLamFloor n * rsTL_DivProd (S n).
Proof.
  intros n Hn. unfold rsTLamFloor. cbn [pred].
  replace (Nat.pred n) with (n - 1) by (destruct n as [| m]; lia).
  assert (Hstep := rsT_id_transportA
             (fun l : list nat =>
                (rsTL_prod (map (fun d => Lambda d ^ (Nat.div (S n) d)) l)
                 = rsTL_prod (map (fun d => Lambda d ^ (Nat.div (S n) d)) (seq 2 n)))%type)
             (seq 2 (n - 1) ++ (S n) :: nil) (seq 2 n)
             (rsTidsym _ _ (rsTL_seq_tail_split n Hn)) eq_refl).
  rewrite <- Hstep.
  rewrite map_app.
  pose proof ltac:(rsTeq (rsTL_prod_app
        (map (fun d => Lambda d ^ (Nat.div (S n) d)) (seq 2 (n - 1)))
        (map (fun d => Lambda d ^ (Nat.div (S n) d)) (S n :: nil)))) as Hpa.
  rewrite Hpa. cbn [map rsTL_prod].
  pose proof ltac:(rsTeq (rsTL_div_self (S n) ltac:(lia))) as Hds.
  rewrite Hds.
  rewrite Nat.pow_1_r, Nat.mul_1_r.
  assert (Hpt : forall d, In d (seq 2 (n - 1)) ->
    Nat.pow (Lambda d) (Nat.div (S n) d) =
    Nat.pow (Lambda d) (Nat.div n d) *
    (if Nat.eqb (Nat.modulo (S n) d) 0 then Lambda d else 1%nat)).
  { intros d Hdin. apply in_seq in Hdin. destruct Hdin as [Hge _].
    destruct (Nat.eqb (Nat.modulo (S n) d) 0) eqn:Em.
    - assert (Hdv : Nat.divide d (S n)).
      { pose proof ltac:(rsTdvd (rsTL_mod0_dvd d (S n)
            (proj1 (Nat.eqb_eq _ _) Em))) as Hd2. exact Hd2. }
      destruct (rsTL_div_succ_case n d ltac:(lia)) as [[_ Hq] | Hq].
      + pose proof ltac:(rsTeq Hq) as Hq2.
        rewrite Hq2, Nat.pow_succ_r'. apply Nat.mul_comm.
      + exfalso.
        pose proof (Nat.div_mod (S n) d ltac:(lia)) as Hdm1.
        assert (Hm0 : Nat.modulo (S n) d = 0%nat)
          by (apply Nat.eqb_eq; exact Em).
        rewrite Hm0 in Hdm1.
        destruct Hdv as [c Hc].
        assert (Hcd : c = Nat.div (S n) d).
        { apply (proj1 (Nat.mul_cancel_r c (Nat.div (S n) d) d ltac:(lia))).
          lia. }
        assert (Hnd1 : Nat.div n d = c - 1).
        { symmetry. apply (Nat.div_unique n d (c - 1) (d - 1)); [ lia | ].
          destruct c as [| c'].
          - lia.
          - cbn [Nat.mul] in Hc. lia. }
        pose proof ltac:(rsTeq Hq) as Hq2.
        rewrite Hnd1, Hcd in Hq2. lia.
    - destruct (rsTL_div_succ_case n d ltac:(lia)) as [[Hdv _] | Hq].
      + exfalso. apply Nat.eqb_neq in Em.
        pose proof ltac:(rsTdvd Hdv) as HdvP.
        pose proof (rsTopen_true (rsTL_dvd_mod0 d (S n) HdvP)) as Hdv2.
        pose proof (proj1 (Nat.eqb_eq _ _) Hdv2) as Hdv3. lia.
      + pose proof ltac:(rsTeq Hq) as Hq2.
        rewrite Hq2. symmetry. apply Nat.mul_1_r. }
  pose proof ltac:(rsTeq (rsTL_prod_map_ext
             (fun d => Lambda d ^ (Nat.div (S n) d))
             (fun d => Lambda d ^ (Nat.div n d) *
                       (if Nat.eqb (Nat.modulo (S n) d) 0
                        then Lambda d else 1%nat))
             (seq 2 (n - 1)) Hpt)) as Hpt2.
  rewrite Hpt2.
  pose proof ltac:(rsTeq (rsTL_prod_map_mul
        (fun d => Lambda d ^ (Nat.div n d))
        (fun d => if Nat.eqb (Nat.modulo (S n) d) 0 then Lambda d else 1%nat)
             (seq 2 (n - 1)))) as Hpm2.
  rewrite Hpm2.
  pose proof ltac:(rsTeq (rsTL_prod_map_if (S n) (seq 2 (n - 1)))) as Hpi2.
  rewrite Hpi2.
  assert (Hdiv : rsTL_prod (map Lambda
    (filter (fun d => Nat.eqb (Nat.modulo (S n) d) 0) (seq 2 (n - 1))))
    * Lambda (S n) = rsTL_DivProd (S n)).
  { unfold rsTL_DivProd.
    rsTidrw (rsTL_divs_split1 n).
    cbn [map rsTL_prod]. rewrite rsTL_lambda_one. rewrite Nat.mul_1_l.
    assert (Hms : Nat.modulo (S n) (S n) = 0%nat).
    { pose proof (Nat.div_mod (S n) (S n) ltac:(lia)) as Hdm.
      pose proof ltac:(rsTeq (rsTL_div_self (S n) ltac:(lia))) as Hds2.
      rewrite Hds2 in Hdm. lia. }
    assert (Hstep2 := rsT_id_transportA
             (fun l : list nat =>
                (rsTL_prod (map Lambda (filter (fun d => Nat.eqb (Nat.modulo (S n) d) 0) l))
                 = rsTL_prod (map Lambda (filter (fun d => Nat.eqb (Nat.modulo (S n) d) 0) (seq 2 n))))%type)
             (seq 2 (n - 1) ++ (S n) :: nil) (seq 2 n)
             (rsTidsym _ _ (rsTL_seq_tail_split n Hn)) eq_refl).
    rewrite <- Hstep2.
    rewrite filter_app, map_app.
    pose proof ltac:(rsTeq (rsTL_prod_app
          (map Lambda (filter (fun d => Nat.eqb (Nat.modulo (S n) d) 0) (seq 2 (n - 1))))
          (map Lambda (filter (fun d => Nat.eqb (Nat.modulo (S n) d) 0) (S n :: nil))))) as Hpa2.
    rewrite Hpa2.
    cbn [filter]. rewrite Hms. cbn [Nat.eqb].
    cbn [map rsTL_prod].
    rewrite Nat.mul_1_r. reflexivity. }
  rewrite <- Nat.mul_assoc, Hdiv. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTLamFloor_step : forall n,
  rsTLamFloor (S n) = rsTLamFloor n * rsTL_DivProd (S n).
Proof.
  intro n. destruct n as [| m].
  - unfold rsTLamFloor. cbn [pred seq map rsTL_prod].
    pose proof ltac:(rsTeq rsTL_DivProd_one) as Hone.
    rewrite Hone. reflexivity.
  - apply rsTLamFloor_step_pos. lia.
(* GRADE: M *)
Qed.

(* ==================== the face b2-02 ==================== *)

(* The donor face (Chebyshev.lean, line 114) T x = sum over n <= x of
   Lambda n times floor(x/n), cast on this surface in its exp-carrier
   form: the carrier constant T and the face eq_sum_Lambda live in the
   module family T registered at the file end, under the dotted roster
   name T.eq_sum_Lambda. *)

(* ==================== the E carrier (weighted floor sums) ==================== *)

(* Donor face (Chebyshev.lean, line 124): E(x) = sum over m of nu(m)
   times floor(x/m), for a finitely supported weight nu.  On this
   surface the weight is a nat function and its finite support is
   carried as the bound b: E nu b x sums the terms over m = 1..b.  The
   index m = 0 drops out: floor(x/0) has no nat value, and the donor
   term contributes nothing there.  The support bound travels beside
   the weight, in the convention of the sum face rsT_sumf0 of this
   leaf (a function with an index bound). *)
Fixpoint E (nu : nat -> nat) (b x : nat) : nat :=
  match b with
  | O => 0%nat
  | S k => E nu k x + nu (S k) * (x / S k)
  end.

(* The empty support carries the zero weight sum. *)
Lemma E_0 : forall nu x, E nu 0 x = 0%nat.
Proof. intros nu x. reflexivity. (* GRADE: C *) Qed.

(* The support step: one further weight index adds one weighted floor
   term. *)
Lemma E_step : forall nu k x,
  E nu (S k) x = E nu k x + nu (S k) * (x / S k).
Proof. intros nu k x. reflexivity. (* GRADE: C *) Qed.

(* The weight enters only through its values on the support: weights
   that agree on 1..b give the same weighted floor sum. *)
Lemma E_ext : forall nu mu b x,
  (forall m, (1 <= m <= b)%nat -> nu m = mu m) -> E nu b x = E mu b x.
Proof.
  intros nu mu b x H. induction b as [| k IH].
  - reflexivity.
  - rewrite E_step, E_step. rewrite IH by (intros m Hm; apply H; lia).
    rewrite (H (S k)) by lia. reflexivity.
(* GRADE: T *)
Qed.

(* The all-zero weight carries the zero sum. *)
Lemma E_zero : forall b x, E (fun _ => 0%nat) b x = 0%nat.
Proof.
  intros b x. induction b as [| k IH].
  - reflexivity.
  - rewrite E_step, IH, Nat.mul_0_l. reflexivity.
(* GRADE: T *)
Qed.

(* Monotonicity in the point: floors grow with the point, so the
   weighted floor sum grows with x. *)
Lemma E_mono_x : forall nu b x y, (x <= y)%nat -> E nu b x <= E nu b y.
Proof.
  intros nu b x y Hle. induction b as [| k IH].
  - rewrite E_0, E_0. lia.
  - rewrite E_step, E_step.
    assert (Hd : (x / S k <= y / S k)%nat)
      by (apply Nat.Div0.div_le_mono; exact Hle).
    assert (Hm : (nu (S k) * (x / S k) <= nu (S k) * (y / S k))%nat)
      by (apply Nat.mul_le_mono_l; exact Hd).
    lia.
(* GRADE: T *)
Qed.

(* Scaling the weight pointwise scales the weighted floor sum. *)
Lemma E_scale : forall c nu b x, E (fun m => c * nu m) b x = c * E nu b x.
Proof.
  intros c nu b x. induction b as [| k IH].
  - rewrite E_0, E_0. symmetry. apply Nat.mul_0_r.
  - rewrite E_step, E_step, IH, Nat.mul_add_distr_l, Nat.mul_assoc.
    reflexivity.
(* GRADE: T *)
Qed.

(* The finite-support pin: weights that vanish past b1 give the same
   weighted floor sum at every bound past b1. *)
Lemma E_ext_sup : forall nu b1 b2 x, (b1 <= b2)%nat ->
  (forall m, (b1 < m)%nat -> (m <= b2)%nat -> nu m = 0%nat) ->
  E nu b1 x = E nu b2 x.
Proof.
  intros nu b1 b2 x Hle Hzero. induction b2 as [| k IH].
  - assert (Hb : (b1 = 0)%nat) by lia. subst b1. reflexivity.
  - destruct (Nat.eq_dec b1 (S k)) as [He | Hne].
    + rewrite He. reflexivity.
    + assert (Hb1 : (b1 <= k)%nat) by lia.
      rewrite E_step, (IH Hb1) by (intros m Hm1 Hm2; apply Hzero; lia).
      rewrite (Hzero (S k)) by lia. symmetry. apply Nat.add_0_r.
(* GRADE: T *)
Qed.

(* ==================== the weighted rearrangement kit ==================== *)

(* Unit power: the base-one power is one. *)
Lemma rsTL_one_pow : forall c, Nat.pow 1%nat c = 1%nat.
Proof.
  intros c. induction c as [| k IH]. reflexivity.
  cbn [Nat.pow]. rewrite IH. reflexivity.
(* GRADE: T *)
Qed.

(* Raising a Lambda-power product to a power distributes the power
   over the factors. *)
Lemma rsTL_prod_pow_map : forall (u : nat -> nat) (c : nat) (l : list nat),
  rsTL_prod (map (fun n => Nat.pow (Nat.pow (Lambda n) (u n)) c) l)
  = Nat.pow (rsTL_prod (map (fun n => Nat.pow (Lambda n) (u n)) l)) c.
Proof.
  intros u c l. induction l as [| a l IH].
  - cbn [map rsTL_prod]. symmetry. apply rsTL_one_pow.
  - cbn [map rsTL_prod]. rewrite Nat.pow_mul_l, IH. reflexivity.
(* GRADE: T *)
Qed.

(* Products past a vanishing point drop out: when the weight function
   is one up to y and the product range runs past y, the extra factors
   are ones. *)
Lemma rsTL_prod_ext_past : forall f x y, (y <= x)%nat ->
  (forall n, (y < n)%nat -> (n <= x)%nat -> f n = 1%nat) ->
  rsTL_prod (map f (seq 1 x)) = rsTL_prod (map f (seq 1 y)).
Proof.
  intros f x y Hle H1.
  replace x with (y + (x - y)) by lia.
  rewrite seq_app, map_app.
  pose proof ltac:(rsTeq (rsTL_prod_app
        (map f (seq 1 y))
        (map f (seq (1 + y) (x - y))))) as Hpa.
  rewrite Hpa.
  assert (Hones : (forall n, In n (seq (1 + y) (x - y)) -> f n = 1%nat)).
  { intros n Hn. apply in_seq in Hn. destruct Hn as [Hge Hlt].
    apply H1; lia. }
  pose proof ltac:(rsTeq (rsTL_prod_map_ones f (seq (1 + y) (x - y)) Hones)) as Hones2.
  rewrite Hones2.
  apply Nat.mul_1_r.
(* GRADE: T *)
Qed.

(* The weighted floor-product carrier at a divided point: the product
   of Lambda to the nested floor counts equals the floor product at
   the quotient point.  This is the one-step content of the donor's
   rearrangement: the divisor d of x/b carries the exponent
   floor(x/(b d)), and d beyond x/b carries none. *)
Lemma rsTLamFloor_weight : forall b x, (1 <= b)%nat ->
  rsTL_prod (map (fun n => Nat.pow (Lambda n) (Nat.div (Nat.div x n) b))
                 (seq 1 x))
  = rsTLamFloor (Nat.div x b).
Proof.
  intros b x Hb.
  assert (Hyx : (Nat.div x b <= x)%nat).
  { apply Nat.Div0.div_le_upper_bound.
    assert (Hx1 : (x * 1 <= x * b)%nat) by (apply Nat.mul_le_mono_l; lia).
    rewrite Nat.mul_1_r, (Nat.mul_comm x b) in Hx1. exact Hx1. }
  assert (Hpt : forall n, In n (seq 1 x) ->
    Nat.pow (Lambda n) (Nat.div (Nat.div x n) b)
    = Nat.pow (Lambda n) (Nat.div (Nat.div x b) n)).
  { intros n Hn. apply in_seq in Hn. destruct Hn as [Hn1 _].
    rewrite Nat.Div0.div_div, Nat.Div0.div_div, (Nat.mul_comm n b).
    reflexivity. }
  pose proof ltac:(rsTeq (rsTL_prod_map_ext
             (fun n => Nat.pow (Lambda n) (Nat.div (Nat.div x n) b))
             (fun n => Nat.pow (Lambda n) (Nat.div (Nat.div x b) n))
             (seq 1 x) Hpt)) as Hpt2.
  rewrite Hpt2.
  assert (Hzero : forall n, (Nat.div x b < n)%nat -> (n <= x)%nat ->
    Nat.pow (Lambda n) (Nat.div (Nat.div x b) n) = 1%nat).
  { intros n Hn1 Hn2.
    rewrite Nat.div_small
      by (apply Nat.Div0.div_lt_upper_bound;
          pose proof (Nat.div_mod x b ltac:(lia)) as Hdm;
          pose proof (Nat.mod_upper_bound x b ltac:(lia)) as Hmb;
          nia).
    apply Nat.pow_0_r. }
  rewrite (rsTL_prod_ext_past
             (fun n => Nat.pow (Lambda n) (Nat.div (Nat.div x b) n))
             x (Nat.div x b) Hyx Hzero).
  destruct (Nat.div x b) as [| y'] eqn:Ey.
  - rewrite rsTLamFloor_0. cbn [seq map rsTL_prod]. reflexivity.
  - replace (seq 1 (S y')) with (1%nat :: seq 2 y') by reflexivity.
    cbn [map rsTL_prod].
    rewrite rsTL_lambda_one, rsTL_one_pow, Nat.mul_1_l.
    unfold rsTLamFloor. cbn [pred]. reflexivity.
(* GRADE: T *)
Qed.

(* ==================== the roster name family T ==================== *)

(* The two roster names of this leaf resolve through one module family:
   the carrier constant T of the b2-01 face and the face member
   eq_sum_Lambda of the b2-02 face (the donor name T.eq_sum_Lambda).
   Export T keeps the unqualified carrier name resolvable after the
   Require Import of this module, and the qualified member name serves
   the dotted roster name. *)
Module T.
  Definition T (n : nat) : nat := rsTexp n.

  Theorem eq_sum_Lambda : forall n : nat, T n = rsTLamFloor n.
  Proof.
    intro n. induction n as [| n IH].
    - unfold T. rewrite rsTLamFloor_0.
      exact (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb rsTexp_0))).
    - rewrite rsTLamFloor_step.
      pose proof ltac:(rsTeq (rsTL_DivProd_eq (S n) ltac:(lia))) as Hdpe.
      rewrite Hdpe.
      rewrite <- IH. unfold T.
      apply (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb (rsTexp_step n)))).
  (* GRADE: T *)
  Qed.

  (* Donor face (Chebyshev.lean, line 133): sum over m of nu(m) times
     T(x/m) equals sum over n <= x of Lambda(n) times E nu (x/n).  On
     this exp-carrier surface the sum with weights becomes a product
     with exponents: the weighted sum of carriers at the divided
     points x/m equals the Lambda-weighted floor sum at x, with each
     divisor n carrying the weight of its share of x through E.  The
     proof mirrors the donor's structure: substitute the face
     eq_sum_Lambda at the point x/m, then rearrange the double count
     by induction on the support bound, each support step adding the
     floor-product factor at the point x/k. *)
  Theorem weighted_eq_sum : forall nu b x,
    rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nu m)) (seq 1 b)) =
    rsTL_prod (map (fun n => Nat.pow (Lambda n) (E nu b (x / n))) (seq 1 x)).
  Proof.
    intros nu b x. induction b as [| k IH].
    - cbn [seq map rsTL_prod]. symmetry.
      assert (Hones : forall n : nat, In n (seq 1 x) ->
        Nat.pow (Lambda n) (E nu 0 (x / n)) = 1%nat).
      { intros n Hn. rewrite E_0, Nat.pow_0_r. reflexivity. }
      pose proof ltac:(rsTeq (rsTL_prod_map_ones
        (fun n : nat => Nat.pow (Lambda n) (E nu 0 (x / n))) (seq 1 x) Hones))
        as Hones2.
      exact Hones2.
    - replace (seq 1 (S k)) with (seq 1 k ++ (S k) :: nil)
        by (rewrite seq_S; reflexivity).
      rewrite map_app.
      pose proof ltac:(rsTeq (rsTL_prod_app
        (map (fun m : nat => Nat.pow (T (x / m)) (nu m)) (seq 1 k))
        (map (fun m : nat => Nat.pow (T (x / m)) (nu m))
             ((S k) :: nil)))) as Hpa.
      rewrite Hpa. cbn [map rsTL_prod].
      rewrite Nat.mul_1_r.
      assert (Hpt : forall n, In n (seq 1 x) ->
        Nat.pow (Lambda n) (E nu (S k) (x / n))
        = Nat.pow (Lambda n) (E nu k (x / n))
          * Nat.pow (Lambda n) (nu (S k) * (x / n / S k))).
      { intros n _. rewrite E_step, Nat.pow_add_r. reflexivity. }
      pose proof ltac:(rsTeq (rsTL_prod_map_ext
                 (fun n : nat => Nat.pow (Lambda n) (E nu (S k) (x / n)))
                 (fun n : nat => Nat.pow (Lambda n) (E nu k (x / n))
                           * Nat.pow (Lambda n) (nu (S k) * (x / n / S k)))
                 (seq 1 x) Hpt)) as Hme1.
      rewrite Hme1.
      pose proof ltac:(rsTeq (rsTL_prod_map_mul
        (fun n : nat => Nat.pow (Lambda n) (E nu k (x / n)))
        (fun n : nat => Nat.pow (Lambda n) (nu (S k) * (x / n / S k)))
        (seq 1 x))) as Hpm.
      rewrite Hpm. rewrite IH.
      assert (Hpt2 : forall n, In n (seq 1 x) ->
        Nat.pow (Lambda n) (nu (S k) * (x / n / S k))
        = Nat.pow (Nat.pow (Lambda n) ((x / n) / S k)) (nu (S k))).
      { intros n _. rewrite Nat.mul_comm, Nat.pow_mul_r. reflexivity. }
      pose proof ltac:(rsTeq (rsTL_prod_map_ext
                 (fun n : nat => Nat.pow (Lambda n) (nu (S k) * (x / n / S k)))
                 (fun n : nat => Nat.pow (Nat.pow (Lambda n) ((x / n) / S k))
                                   (nu (S k)))
                 (seq 1 x) Hpt2)) as Hme2.
      rewrite Hme2.
      rewrite (rsTL_prod_pow_map (fun n => (x / n) / S k) (nu (S k)) (seq 1 x)).
      rewrite (rsTLamFloor_weight (S k) x ltac:(lia)).
      rewrite (eq_sum_Lambda (x / S k)). reflexivity.
  (* GRADE: T *)
  Qed.
End T.
Export T.

(* The pin of the registered carrier against the explicit running
   product display. *)
Theorem T_eq_runprod : forall n : nat,
    rsTnatEqT (T n) (fold_left Nat.mul (seq 1%nat n) 1%nat).
Proof.
  intro n. exact (rsTexp_sumL n).
(* GRADE: C *)
Qed.

(* The flat-name twin of the dotted face, for consumers that name the
   face without the module prefix. *)
Theorem T_eq_sum_Lambda : forall n : nat, T n = rsTLamFloor n.
Proof. exact T.eq_sum_Lambda. (* GRADE: C *) Qed.

(* The flat-name twin of the weighted face, for consumers that name the
   face without the module prefix. *)
Theorem T_weighted_eq_sum : forall nu b x,
  rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nu m)) (seq 1 b)) =
  rsTL_prod (map (fun n => Nat.pow (Lambda n) (E nu b (x / n))) (seq 1 x)).
Proof. exact T.weighted_eq_sum. (* GRADE: C *) Qed.

(* ==================== the factorial certificate weights (RS12) ==================== *)

(* Donor face (RosserSchoenfeld/RS12/Weights.lean, line 8, namespace
   RS12Factorial): the weights of the period-360360 factorial
   certificate, at scale one million.  Each entry pairs an index m of
   the period with the weight w(m); the index list runs over the
   divisors of 360360 up to the period itself.  On this surface the
   weights travel as rationals, the signed arithmetic of the Q layer
   of this leaf. *)
Definition factorialWeights : list (nat * Q) :=
    (1%nat, Qmake (1000000)%Z 1%positive) ::
    (2%nat, Qmake (-1000000)%Z 1%positive) ::
    (3%nat, Qmake (-1000000)%Z 1%positive) ::
    (5%nat, Qmake (-1000000)%Z 1%positive) ::
    (6%nat, Qmake (1000000)%Z 1%positive) ::
    (7%nat, Qmake (-1000000)%Z 1%positive) ::
    (10%nat, Qmake (1000000)%Z 1%positive) ::
    (11%nat, Qmake (-1000000)%Z 1%positive) ::
    (13%nat, Qmake (-1000000)%Z 1%positive) ::
    (14%nat, Qmake (1000000)%Z 1%positive) ::
    (15%nat, Qmake (1000000)%Z 1%positive) ::
    (18%nat, Qmake (-1000000)%Z 1%positive) ::
    (20%nat, Qmake (-1000000)%Z 1%positive) ::
    (21%nat, Qmake (1000000)%Z 1%positive) ::
    (22%nat, Qmake (1000000)%Z 1%positive) ::
    (24%nat, Qmake (-1000000)%Z 1%positive) ::
    (26%nat, Qmake (1000000)%Z 1%positive) ::
    (30%nat, Qmake (-2000000)%Z 1%positive) ::
    (35%nat, Qmake (1000000)%Z 1%positive) ::
    (36%nat, Qmake (1000000)%Z 1%positive) ::
    (39%nat, Qmake (205578)%Z 1%positive) ::
    (40%nat, Qmake (794422)%Z 1%positive) ::
    (42%nat, Qmake (-2000000)%Z 1%positive) ::
    (44%nat, Qmake (-1000000)%Z 1%positive) ::
    (55%nat, Qmake (1000000)%Z 1%positive) ::
    (63%nat, Qmake (-1000000)%Z 1%positive) ::
    (65%nat, Qmake (1000000)%Z 1%positive) ::
    (70%nat, Qmake (-2000000)%Z 1%positive) ::
    (78%nat, Qmake (-205578)%Z 1%positive) ::
    (84%nat, Qmake (-277734)%Z 1%positive) ::
    (88%nat, Qmake (483312)%Z 1%positive) ::
    (90%nat, Qmake (1000000)%Z 1%positive) ::
    (91%nat, Qmake (2000000)%Z 1%positive) ::
    (99%nat, Qmake (1000000)%Z 1%positive) ::
    (104%nat, Qmake (-794422)%Z 1%positive) ::
    (105%nat, Qmake (-2205578)%Z 1%positive) ::
    (110%nat, Qmake (-2402378)%Z 1%positive) ::
    (117%nat, Qmake (311110)%Z 1%positive) ::
    (120%nat, Qmake (1091269)%Z 1%positive) ::
    (126%nat, Qmake (3000000)%Z 1%positive) ::
    (130%nat, Qmake (-2000000)%Z 1%positive) ::
    (140%nat, Qmake (386522)%Z 1%positive) ::
    (143%nat, Qmake (1613478)%Z 1%positive) ::
    (154%nat, Qmake (-219841)%Z 1%positive) ::
    (156%nat, Qmake (-574581)%Z 1%positive) ::
    (165%nat, Qmake (-1000000)%Z 1%positive) ::
    (168%nat, Qmake (1277734)%Z 1%positive) ::
    (180%nat, Qmake (-483312)%Z 1%positive) ::
    (182%nat, Qmake (-2000000)%Z 1%positive) ::
    (195%nat, Qmake (-394321)%Z 1%positive) ::
    (198%nat, Qmake (-1811257)%Z 1%positive) ::
    (210%nat, Qmake (5205578)%Z 1%positive) ::
    (220%nat, Qmake (3402378)%Z 1%positive) ::
    (231%nat, Qmake (-2000000)%Z 1%positive) ::
    (234%nat, Qmake (-196800)%Z 1%positive) ::
    (252%nat, Qmake (-2722266)%Z 1%positive) ::
    (260%nat, Qmake (1000000)%Z 1%positive) ::
    (264%nat, Qmake (516688)%Z 1%positive) ::
    (273%nat, Qmake (-2205578)%Z 1%positive) ::
    (280%nat, Qmake (193009)%Z 1%positive) ::
    (286%nat, Qmake (-987431)%Z 1%positive) ::
    (308%nat, Qmake (219841)%Z 1%positive) ::
    (312%nat, Qmake (1369003)%Z 1%positive) ::
    (315%nat, Qmake (1205578)%Z 1%positive) ::
    (330%nat, Qmake (2607957)%Z 1%positive) ::
    (360%nat, Qmake (-1402378)%Z 1%positive) ::
    (385%nat, Qmake (-718645)%Z 1%positive) ::
    (390%nat, Qmake (732601)%Z 1%positive) ::
    (396%nat, Qmake (191622)%Z 1%positive) ::
    (420%nat, Qmake (-108788)%Z 1%positive) ::
    (429%nat, Qmake (-819056)%Z 1%positive) ::
    (440%nat, Qmake (-3277734)%Z 1%positive) ::
    (455%nat, Qmake (-2000000)%Z 1%positive) ::
    (462%nat, Qmake (2588360)%Z 1%positive) ::
    (468%nat, Qmake (1000000)%Z 1%positive) ::
    (495%nat, Qmake (-75412)%Z 1%positive) ::
    (504%nat, Qmake (487053)%Z 1%positive) ::
    (520%nat, Qmake (1000000)%Z 1%positive) ::
    (546%nat, Qmake (4234004)%Z 1%positive) ::
    (572%nat, Qmake (373953)%Z 1%positive) ::
    (585%nat, Qmake (155368)%Z 1%positive) ::
    (616%nat, Qmake (-1466477)%Z 1%positive) ::
    (630%nat, Qmake (-4296847)%Z 1%positive) ::
    (660%nat, Qmake (-2519652)%Z 1%positive) ::
    (693%nat, Qmake (1000000)%Z 1%positive) ::
    (728%nat, Qmake (1794422)%Z 1%positive) ::
    (770%nat, Qmake (1066094)%Z 1%positive) ::
    (780%nat, Qmake (1236301)%Z 1%positive) ::
    (792%nat, Qmake (619635)%Z 1%positive) ::
    (819%nat, Qmake (894468)%Z 1%positive) ::
    (840%nat, Qmake (-2562012)%Z 1%positive) ::
    (910%nat, Qmake (1101056)%Z 1%positive) ::
    (924%nat, Qmake (264640)%Z 1%positive) ::
    (1001%nat, Qmake (-3172687)%Z 1%positive) ::
    (1092%nat, Qmake (-1939152)%Z 1%positive) ::
    (1155%nat, Qmake (633527)%Z 1%positive) ::
    (1260%nat, Qmake (1502425)%Z 1%positive) ::
    (1287%nat, Qmake (1063371)%Z 1%positive) ::
    (1320%nat, Qmake (929259)%Z 1%positive) ::
    (1365%nat, Qmake (1805477)%Z 1%positive) ::
    (1386%nat, Qmake (45745)%Z 1%positive) ::
    (1430%nat, Qmake (848487)%Z 1%positive) ::
    (1540%nat, Qmake (-2707420)%Z 1%positive) ::
    (1560%nat, Qmake (-1955096)%Z 1%positive) ::
    (1638%nat, Qmake (-523470)%Z 1%positive) ::
    (1980%nat, Qmake (73427)%Z 1%positive) ::
    (2002%nat, Qmake (3207271)%Z 1%positive) ::
    (2145%nat, Qmake (-701158)%Z 1%positive) ::
    (2310%nat, Qmake (-597013)%Z 1%positive) ::
    (2520%nat, Qmake (218627)%Z 1%positive) ::
    (2574%nat, Qmake (91909)%Z 1%positive) ::
    (2730%nat, Qmake (-3063059)%Z 1%positive) ::
    (2772%nat, Qmake (-43821)%Z 1%positive) ::
    (3080%nat, Qmake (1167780)%Z 1%positive) ::
    (3465%nat, Qmake (427269)%Z 1%positive) ::
    (3640%nat, Qmake (-2616536)%Z 1%positive) ::
    (3960%nat, Qmake (-1589734)%Z 1%positive) ::
    (4095%nat, Qmake (-298593)%Z 1%positive) ::
    (4290%nat, Qmake (-1006349)%Z 1%positive) ::
    (6006%nat, Qmake (-1836980)%Z 1%positive) ::
    (6435%nat, Qmake (-234346)%Z 1%positive) ::
    (6552%nat, Qmake (-434282)%Z 1%positive) ::
    (8008%nat, Qmake (177542)%Z 1%positive) ::
    (10920%nat, Qmake (2466174)%Z 1%positive) ::
    (12870%nat, Qmake (-428428)%Z 1%positive) ::
    (18018%nat, Qmake (-870478)%Z 1%positive) ::
    (20020%nat, Qmake (-587950)%Z 1%positive) ::
    (27720%nat, Qmake (-1220010)%Z 1%positive) ::
    (40040%nat, Qmake (-1327486)%Z 1%positive) ::
    (45045%nat, Qmake (-1373945)%Z 1%positive) ::
    (72072%nat, Qmake (-1595971)%Z 1%positive) ::
    (120120%nat, Qmake (-1522774)%Z 1%positive) ::
    (180180%nat, Qmake (-1088091)%Z 1%positive) ::
    (360360%nat, Qmake (-3387801)%Z 1%positive) :: nil.

(* The support count of the certificate table. *)
Lemma factorialWeights_length : length factorialWeights = 134%nat.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Every index lies inside one period. *)
Lemma factorialWeights_period :
  forallb (fun p : nat * Q => andb (Nat.leb 1 (fst p)) (Nat.leb (fst p) 360360))
          factorialWeights = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Every index divides the period. *)
Lemma factorialWeights_divides :
  forallb (fun p : nat * Q => Nat.eqb (Nat.modulo 360360 (fst p)) 0)
          factorialWeights = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== the weighted floor numerator (RS12) ==================== *)

(* Donor face (RosserSchoenfeld/RS12/Weights.lean, line 144, namespace
   RS12Factorial): floorNumerator cs n = sum over the table entries
   (m, w) of w times floor(n/m).  On this surface the table travels as
   the rationals of this leaf (the carrier of factorialWeights), the
   nat division n/m enters through the nat-to-Q face rsT_QofN of this
   leaf, and the entry sum is the right fold over the table. *)
Definition floorNumerator (cs : list (nat * Q)) (n : nat) : Q :=
  fold_right (fun (dw : nat * Q) (acc : Q) =>
                (snd dw * rsT_QofN (n / fst dw) + acc)%Q) 0%Q cs.

(* The empty table carries the zero numerator. *)
Lemma floorNumerator_nil : forall n, floorNumerator nil n = 0%Q.
Proof. intros n. reflexivity. (* GRADE: C *) Qed.

(* The table step: one entry adds its weighted floor term. *)
Lemma floorNumerator_cons : forall m w cs n,
  floorNumerator ((m, w) :: cs) n
  = (w * rsT_QofN (n / m) + floorNumerator cs n)%Q.
Proof. intros m w cs n. reflexivity. (* GRADE: C *) Qed.

(* The certificate table on this surface, at three kernel-verified
   points: the numerator vanishes at the period end (the boundary
   condition of the certificate), and the inside points carry the
   in-period weighted floor counts. *)
Lemma factorialWeights_floorNumerator_zero :
  floorNumerator factorialWeights 0 = 0%Q.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma factorialWeights_floorNumerator_one :
  floorNumerator factorialWeights 1 = Qmake 1000000%Z 1%positive.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma factorialWeights_floorNumerator_period :
  floorNumerator factorialWeights 360360 = 0%Q.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma factorialWeights_floorNumerator_half :
  floorNumerator factorialWeights 180180 = Qmake 5783392%Z 1%positive.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma factorialWeights_floorNumerator_quarter :
  floorNumerator factorialWeights 72072 = Qmake 9558164%Z 1%positive.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== the RS12 weight scale and the real weights ==================== *)

(* The scale of the certificate table (donor Weights.lean, line 8: the
   weights are at scale one million). *)
Definition weightScale : Q := Qmake 1000000%Z 1%positive.

(* Division by a common scale distributes over the sum. *)
Lemma Qdiv_plus_distr : forall a b c : Q, ((a + b) / c == a / c + b / c)%Q.
Proof.
  intros a b c. unfold Qdiv.
  rewrite Qmult_plus_distr_l. reflexivity.
(* GRADE: C *)
Qed.

(* Multiplication commutes with the division by a common scale. *)
Lemma Qdiv_mult_swap : forall w f s : Q, ((w / s) * f == (w * f) / s)%Q.
Proof.
  intros w f s. unfold Qdiv.
  rewrite <- Qmult_assoc, (Qmult_comm (Qinv s) f), Qmult_assoc. reflexivity.
(* GRADE: C *)
Qed.

(* Zero divided stays zero. *)
Lemma Qdiv_zero_l : forall s : Q, (0 / s == 0)%Q.
Proof. intros s. unfold Qdiv. apply Qmult_0_l. (* GRADE: C *) Qed.

(* Donor face (RosserSchoenfeld/RS12/Period.lean, line 9, namespace
   RS12Factorial): the integer certificate interpreted as the finitely
   supported weight of scale one million.  On this surface the scaled
   weight table travels as the list carrier: each entry weight is
   divided by the scale, the indices unchanged. *)
Definition realWeights (cs : list (nat * Q)) : list (nat * Q) :=
  map (fun dw => (fst dw, (snd dw / weightScale)%Q)) cs.

(* Donor face (Period.lean, line 11): the weighted sum over the scaled
   table equals the scaled weighted sum over the table.  At the list
   carrier the two folds carry the same per-entry terms, and the
   setoid equality is the scale distribution over the entry sum. *)
Theorem realWeights_sum : forall (cs : list (nat * Q)) (f : nat -> Q),
  (fold_right (fun dw acc => snd dw * f (fst dw) + acc) 0 (realWeights cs)
   == fold_right (fun dw acc => snd dw * f (fst dw) + acc) 0 cs / weightScale)%Q.
Proof.
  intros cs f. unfold realWeights. induction cs as [| dw cs IH].
  - cbn [map fold_right]. symmetry. apply Qdiv_zero_l.
  - cbn [map fold_right fst snd].
    rewrite Qdiv_plus_distr, IH,
            (Qdiv_mult_swap (snd dw) (f (fst dw)) weightScale).
    reflexivity.
(* GRADE: T *)
Qed.

(* The scaled table folds to the scaled table sum: the carrier of
   realWeights is term-wise the per-entry scaled weight. *)
Lemma realWeights_fold : forall (cs : list (nat * Q)) (f : nat -> Q),
  fold_right (fun dw acc => (snd dw * f (fst dw) + acc)%Q) 0%Q (realWeights cs)
  = fold_right (fun dw acc => ((snd dw / weightScale) * f (fst dw) + acc)%Q) 0%Q cs.
Proof.
  intros cs f. induction cs as [| dw cs IH].
  - reflexivity.
  - cbn [realWeights map fold_right fst snd] in *. unfold realWeights in IH.
    rewrite IH. reflexivity.
(* GRADE: T *)
Qed.

(* The scaled table keeps the shape of the table. *)
Lemma realWeights_nil : realWeights nil = nil.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma realWeights_length : forall cs, length (realWeights cs) = length cs.
Proof. intros cs. apply map_length. (* GRADE: C *) Qed.

(* The scaled weight at an index of the certificate table: the index
   lookup of the scaled table, summing the entries at that index. *)
Definition weightAt (cs : list (nat * Q)) (m : nat) : Q :=
  fold_right (fun (dw : nat * Q) (acc : Q) =>
                ((if Nat.eqb (fst dw) m then snd dw else 0%Q) + acc)%Q) 0%Q cs.

(* Kernel-verified scaled weights of the certificate table: the index
   1 entry carries weight one, the index 2 entry carries minus one,
   and the index 39 entry carries the certificate fraction. *)
Lemma realWeights_factorialWeights_one :
  Qeq_bool (weightAt (realWeights factorialWeights) 1)
           (Qmake 1%Z 1%positive) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma realWeights_factorialWeights_two :
  Qeq_bool (weightAt (realWeights factorialWeights) 2)
           (Qmake (-1)%Z 1%positive) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma realWeights_factorialWeights_index39 :
  Qeq_bool (weightAt (realWeights factorialWeights) 39)
           (Qmake 205578%Z 1000000%positive) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== the E of the real weights (RS12) ==================== *)

(* Donor face (RosserSchoenfeld/RS12/Period.lean, line 20, namespace
   RS12Factorial): Chebyshev.E (realWeights cs) y = floorNumerator cs
   floor(y) / 1000000.  On this surface the weighted floor sum of the
   scaled weight table equals the floor numerator of the certificate
   table at the same point, divided by the scale: the face is the
   donor realWeights_sum at the floor reading f m = QofN (y / m). *)
Theorem E_realWeights : forall (cs : list (nat * Q)) (y : nat),
  ((fold_right (fun dw acc => snd dw * rsT_QofN (y / fst dw) + acc)
               0 (realWeights cs))
   == floorNumerator cs y / weightScale)%Q.
Proof.
  intros cs y. apply (realWeights_sum cs (fun m => rsT_QofN (y / m))).
(* GRADE: C *)
Qed.

(* Kernel-verified values of the scaled weighted floor sum over the
   certificate table: it vanishes at the period end (the certificate
   boundary condition) and carries the in-period floor counts at the
   wall threshold point 3001. *)
Lemma E_realWeights_factorialWeights_period :
  Qeq_bool (fold_right (fun dw acc => snd dw * rsT_QofN (360360 / fst dw) + acc)%Q
                        0%Q (realWeights factorialWeights))
           (Qmake 0%Z 1%positive) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma E_realWeights_factorialWeights_wall :
  Qeq_bool (fold_right (fun dw acc => snd dw * rsT_QofN (3001 / fst dw) + acc)%Q
                        0%Q (realWeights factorialWeights))
           (Qmake 15152355%Z 1000000%positive) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== the psi difference bound (RS12) ==================== *)

(* The base of a recognized prime power is at least one. *)
Lemma prime_pow_base_some_ge1 : forall m q,
  prime_pow_base m = Some q -> (1 <= q)%nat.
Proof.
  intros m q Hq. assert (Hq2 := rsTL_prime_pow_base_some m q Hq).
  destruct Hq2 as [Hpr _].
  destruct (rsTL_is_primeb_spec q (rsTopen_true Hpr)) as [Hq3 _].
  pose proof ltac:(rsTnatle Hq3) as Hq5. lia.
(* GRADE: M *)
Qed.

(* The von Mangoldt weight is at least one at every index. *)
Lemma rsTL_lambda_ge1 : forall m, (1 <= Lambda m)%nat.
Proof.
  intros m. unfold Lambda.
  remember (prime_pow_base m) as o eqn:Eo.
  destruct o as [q |].
  - assert (Hge := prime_pow_base_some_ge1 m).
    apply Hge. symmetry. exact Eo.
  - lia.
(* GRADE: M *)
Qed.

(* Powers of a base of weight at least one are monotone in the
   exponent. *)
Lemma rsTL_pow_le_mono : forall g e1 e2, (1 <= g)%nat -> (e1 <= e2)%nat ->
  (Nat.pow g e1 <= Nat.pow g e2)%nat.
Proof.
  intros g e1 e2 Hg He. apply Nat.pow_le_mono_r; lia.
(* GRADE: M *)
Qed.

(* Products grow under pointwise growth. *)
Lemma rsTL_prod_le : forall (f g : nat -> nat) (l : list nat),
  (forall n, In n l -> f n <= g n) ->
  rsTL_prod (map f l) <= rsTL_prod (map g l).
Proof.
  intros f g l H. induction l as [| a l IH].
  - cbn [map rsTL_prod]. lia.
  - cbn [map rsTL_prod].
    assert (Hle : f a <= g a) by (apply H; left; reflexivity).
    apply Nat.mul_le_mono.
    + exact Hle.
    + apply IH. intros n Hn. apply H. right. exact Hn.
(* GRADE: T *)
Qed.

(* A power of a product is the product of the powers. *)
Lemma rsTL_prod_pow_distr : forall (u : nat -> nat) (l : list nat) (c : nat),
  rsTL_prod (map (fun n => Nat.pow (u n) c) l) = Nat.pow (rsTL_prod (map u l)) c.
Proof.
  intros u l c. induction l as [| a l IH].
  - cbn [map rsTL_prod]. symmetry. apply rsTL_one_pow.
  - cbn [map rsTL_prod]. rewrite Nat.pow_mul_l, IH. reflexivity.
(* GRADE: T *)
Qed.

(* The floor bounds at a divisor of the remainder range: for n with
   x / a < n <= x, the quotient x / n lies in the half-open interval
   [1, a).  This is the content of the donor step that turns the
   membership n > x / a into the membership x / n < a. *)
Lemma rsTL_div_range : forall a x n, (1 <= a)%nat -> (S (x / a) <= n)%nat ->
  (n <= x)%nat -> (1 <= x / n)%nat /\ (x / n < a)%nat.
Proof.
  intros a x n Ha Hge Hle.
  pose proof (Nat.div_mod x n ltac:(lia)) as Hdmn.
  pose proof (Nat.mod_upper_bound x n ltac:(lia)) as Hmbn.
  pose proof (Nat.div_mod x a ltac:(lia)) as Hdma.
  pose proof (Nat.mod_upper_bound x a ltac:(lia)) as Hmba.
  split.
  - destruct (x / n) as [| k].
    + rewrite Nat.mul_0_r, Nat.add_0_l in Hdmn. lia.
    + lia.
  - destruct (Nat.le_gt_cases a (x / n)) as [Hc | Hlt]; [ | exact Hlt ].
    exfalso.
    assert (H1 : (S (x / a) * (x / n) <= n * (x / n))%nat)
      by (apply Nat.mul_le_mono_r; exact Hge).
    assert (H2 : (S (x / a) * a <= S (x / a) * (x / n))%nat)
      by (apply Nat.mul_le_mono_l; exact Hc).
    rewrite Nat.mul_succ_l in H1, H2.
    lia.
(* GRADE: T *)
Qed.

(* The order form of the face over a split range: with the kept-range
   factors ordered and the remainder factors carrying the scale power
   of the range product, the whole range is ordered. *)
Lemma rsTL_prod_split_le : forall (fp fn : nat -> nat) (lk lr : list nat)
    (R c : nat),
  rsTL_prod (map fn lk) <= rsTL_prod (map fp lk) ->
  Nat.pow R c * rsTL_prod (map fn lr) <= rsTL_prod (map fp lr) ->
  Nat.pow R c * (rsTL_prod (map fn lk) * rsTL_prod (map fn lr))
  <= rsTL_prod (map fp lk) * rsTL_prod (map fp lr).
Proof.
  intros fp fn lk lr R c Hk Hr.
  apply (Nat.le_trans _ (rsTL_prod (map fp lr) * rsTL_prod (map fp lk))).
  - replace (Nat.pow R c * (rsTL_prod (map fn lk) * rsTL_prod (map fn lr)))
      with ((Nat.pow R c * rsTL_prod (map fn lr)) * rsTL_prod (map fn lk))
      by nia.
    apply Nat.mul_le_mono; assumption.
  - nia.
(* GRADE: M *)
Qed.

(* Donor face (RosserSchoenfeld/RS12/Factorial.lean, line 13, theorem
   at line 18, namespace RS12Factorial): a positive weighted-floor
   certificate controls a short multiplicative interval of psi.  The
   donor states, for finitely supported real weights w, a real a >= 1
   and x > 0 with E_w(y) >= 0 for all y >= 0 and E_w(y) >= 1 for
   1 <= y < a, the bound psi(x) - psi(x/a) <= sum over m of
   w(m) T(x/m).

   The weights travel here as the signed rational (nup - nun) / sc,
   with nat parts nup and nun on the support 1..b and the nat scale
   sc >= 1; every rational weight has this form.  On this
   exponential-carrier surface psi(x) is the Lambda product over
   1..x, so psi(x) - psi(x/a) is the Lambda product R over the
   half-open range (x/a, x]; the sum over m of w(m) T(x/m) is
   exp-carried by the quotient of the carrier product with exponents
   nup by the carrier product with exponents nun, to the power sc;
   and the inequality reads R ^ sc times the negative part at most
   the positive part.  The donor premises read: E nun at most E nup
   everywhere, and sc + E nun at most E nup on [1, a).  The proof
   mirrors the donor: substitute the weighted identity (the face
   T.weighted_eq_sum) for both parts, split the divisor range at x/a,
   order the kept-range factors through the everywhere premise,
   and carry every remainder factor to its Lambda weight through the
   in-period premise. *)
Lemma rsTL_psi_diff_le_weighted : forall (nup nun : nat -> nat)
    (sc a b x : nat),
  (1 <= sc)%nat -> (1 <= a)%nat -> (1 <= x)%nat ->
  (forall y, (E nun b y <= E nup b y)%nat) ->
  (forall y, (1 <= y)%nat -> (y < a)%nat -> (sc + E nun b y <= E nup b y)%nat) ->
  Nat.pow (rsTL_prod (map Lambda (seq (S (x / a)) (x - x / a)))) sc
    * rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nun m)) (seq 1 b))
  <= rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nup m)) (seq 1 b)).
Proof.
  intros nup nun sc a b x Hsc Ha Hx Hpos Hfirst.
  assert (Hxa : (x / a <= x)%nat).
  { apply Nat.Div0.div_le_upper_bound.
    assert (Hx1 : (x * 1 <= x * a)%nat) by (apply Nat.mul_le_mono_l; lia).
    rewrite Nat.mul_1_r, (Nat.mul_comm x a) in Hx1. exact Hx1. }
  rewrite (T.weighted_eq_sum nup b x), (T.weighted_eq_sum nun b x).
  replace (seq 1 x)
    with (seq 1 (x / a) ++ seq (1 + x / a) (x - x / a))
    by (rewrite <- (seq_app (x / a) (x - x / a) 1);
        replace (x / a + (x - x / a)) with x by lia; reflexivity).
  rewrite (map_app (fun n : nat => Nat.pow (Lambda n) (E nun b (x / n)))
                   (seq 1 (x / a)) (seq (1 + x / a) (x - x / a))).
  pose proof ltac:(rsTeq (rsTL_prod_app
    (map (fun n : nat => Nat.pow (Lambda n) (E nun b (x / n)))
         (seq 1 (x / a)))
    (map (fun n : nat => Nat.pow (Lambda n) (E nun b (x / n)))
         (seq (1 + x / a) (x - x / a))))) as Hra1.
  rewrite Hra1.
  rewrite (map_app (fun n : nat => Nat.pow (Lambda n) (E nup b (x / n)))
                   (seq 1 (x / a)) (seq (1 + x / a) (x - x / a))).
  pose proof ltac:(rsTeq (rsTL_prod_app
    (map (fun n : nat => Nat.pow (Lambda n) (E nup b (x / n)))
         (seq 1 (x / a)))
    (map (fun n : nat => Nat.pow (Lambda n) (E nup b (x / n)))
         (seq (1 + x / a) (x - x / a))))) as Hra2.
  rewrite Hra2.
  replace (1 + x / a) with (S (x / a)) by reflexivity.
  apply rsTL_prod_split_le.
  - apply rsTL_prod_le. intros n Hn.
    apply rsTL_pow_le_mono.
    + apply rsTL_lambda_ge1.
    + apply Hpos.
  - apply (Nat.le_trans _ (rsTL_prod (map (fun n : nat =>
        Nat.pow (Lambda n) sc * Nat.pow (Lambda n) (E nun b (x / n)))
        (seq (S (x / a)) (x - x / a))))).
    + rewrite <- (rsTL_prod_pow_distr Lambda (seq (S (x / a)) (x - x / a)) sc).
      rsTeqrwb (rsTL_prod_map_mul (fun n : nat => Nat.pow (Lambda n) sc)
                   (fun n : nat => Nat.pow (Lambda n) (E nun b (x / n)))
                   (seq (S (x / a)) (x - x / a))).
      reflexivity.
    + apply rsTL_prod_le. intros n Hn.
      apply in_seq in Hn. destruct Hn as [Hge Hlt].
      rewrite <- Nat.pow_add_r.
      apply Nat.pow_le_mono_r.
      * pose proof (rsTL_lambda_ge1 n). lia.
      * destruct (rsTL_div_range a x n Ha Hge ltac:(lia)) as [Hy1 Hy2].
        specialize (Hfirst (x / n) Hy1 Hy2). lia.
(* GRADE: T *)
Qed.

(* The single nat weight case, in the weight convention of the E
   carrier: the weight nu itself with scale one and no negative part.
   The everywhere premise of the donor holds for free, since a
   nat-weighted floor sum is a nat. *)
Lemma rsTL_psi_diff_le_weighted_pos : forall (nu : nat -> nat) (a b x : nat),
  (1 <= a)%nat -> (1 <= x)%nat ->
  (forall y, (1 <= y)%nat -> (y < a)%nat -> (1 <= E nu b y)%nat) ->
  rsTL_prod (map Lambda (seq (S (x / a)) (x - x / a)))
  <= rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nu m)) (seq 1 b)).
Proof.
  intros nu a b x Ha Hx Hfirst.
  assert (H : Nat.pow (rsTL_prod (map Lambda (seq (S (x / a)) (x - x / a)))) 1
              * rsTL_prod (map (fun m : nat => Nat.pow (T (x / m)) 0%nat) (seq 1 b))
              <= rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nu m)) (seq 1 b))).
  { apply (rsTL_psi_diff_le_weighted nu (fun _ : nat => 0%nat) 1 a b x);
      try lia.
    - intros y. rewrite E_zero. lia.
    - intros y Hy1 Hy2. rewrite E_zero.
      pose proof (Hfirst y Hy1 Hy2). lia. }
  assert (H1 : rsTnatEqT (rsTL_prod (map (fun m : nat => Nat.pow (T (x / m)) 0%nat)
                                          (seq 1 b))) 1%nat).
  { apply rsTL_prod_map_ones. intros m Hm. apply Nat.pow_0_r. }
  pose proof ltac:(rsTeq H1) as H1p.
  rewrite Nat.pow_1_r, H1p, Nat.mul_1_r in H. exact H.
(* GRADE: T *)
Qed.

(* The roster face b2-09: the donor inequality with every premise
   and the conclusion carried by the Set comparison carrier rsTnatLeT
   of this leaf.  The weights (nup - nun) / sc, the scale sc >= 1, the
   period bound a >= 1, the support bound b and the point x >= 1 are
   the arguments; the premises are the donor E_w(y) >= 0 everywhere
   and E_w(y) >= 1 on [1, a). *)
Theorem psi_diff_le_weighted : forall (nup nun : nat -> nat) (sc a b x : nat),
  rsTnatLeT 1 sc -> rsTnatLeT 1 a -> rsTnatLeT 1 x ->
  (forall y, rsTnatLeT (E nun b y) (E nup b y)) ->
  (forall y, rsTnatLeT 1 y -> rsTnatLeT (S y) a ->
             rsTnatLeT (sc + E nun b y) (E nup b y)) ->
  rsTnatLeT
    (Nat.pow (rsTL_prod (map Lambda (seq (S (x / a)) (x - x / a)))) sc
     * rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nun m)) (seq 1 b)))
    (rsTL_prod (map (fun m => Nat.pow (T (x / m)) (nup m)) (seq 1 b))).
Proof.
  intros nup nun sc a b x Hsc Ha Hx Hpos Hfirst.
  apply rsTnatLeT_of_le.
  apply rsTL_psi_diff_le_weighted.
  - exact (proj1 (Nat.leb_le 1 sc) (rsTopen_true (rsTnatLeT_leb Hsc))).
  - exact (proj1 (Nat.leb_le 1 a) (rsTopen_true (rsTnatLeT_leb Ha))).
  - exact (proj1 (Nat.leb_le 1 x) (rsTopen_true (rsTnatLeT_leb Hx))).
  - intros y.
    exact (proj1 (Nat.leb_le (E nun b y) (E nup b y))
                  (rsTopen_true (rsTnatLeT_leb (Hpos y)))).
  - intros y Hy1 Hy2.
    apply (proj1 (Nat.leb_le (sc + E nun b y) (E nup b y))
                  (rsTopen_true (rsTnatLeT_leb
                    (Hfirst y (rsTnatLeT_of_le 1 y Hy1)
                              (rsTnatLeT_of_le (S y) a Hy2))))).
(* GRADE: C *)
Qed.

(* ==================== mixed-depth bracket validity ==================== *)

(* The leaf faces rsT_pair_valid and rsT_refine order the bracket pair
   at one depth and across one deepening step.  The faces of this
   section order the pair across all depths: every lower bracket at any
   depth stays under every upper bracket at any depth.  The content is
   that the tail-topped upper bracket tightens at every deepening step,
   so a deeper upper bracket is never larger than a shallower one. *)

(* A strictly positive rational is nonzero. *)
Lemma rsTQ_neq_0_of_lt : forall x : Q, (0 < x)%Q -> ~ (x == 0)%Q.
Proof. intros x Hx Hc. apply Qeq_sym in Hc. exact (Qlt_not_eq 0 x Hx Hc). (* GRADE: C *) Qed.

(* A strictly positive rational has a strictly positive reciprocal.
   The field inverse relation plus the case split on the order give
   the positivity; the linear contradiction closes the nonpositive
   branch. *)
Lemma rsTQ_inv_pos : forall b : Q, (0 < b)%Q -> (0 < / b)%Q.
Proof.
  intros b Hb.
  assert (Hnz : ~ (b == 0)%Q).
  { intros Hc. apply (Qlt_not_eq 0 b Hb). apply Qeq_sym. exact Hc. }
  assert (Hm : (b * / b == 1)%Q) by (apply Qmult_inv_r; exact Hnz).
  rewrite (Qmult_comm b (/ b)) in Hm.
  assert (Hmge : (1 <= / b * b)%Q).
  { unfold Qeq, Qle in *. cbn [Qnum Qden] in *. lia. }
  destruct (Qlt_le_dec 0 (/ b)) as [Hpos | Hnon].
  - exact Hpos.
  - exfalso.
    assert (Hle0 : (/ b * b <= 0 * b)%Q).
    { apply Qmult_le_compat_r. exact Hnon. lra. }
    rewrite Qmult_0_l in Hle0.
    pose proof (Qle_trans 1 (/ b * b) 0%Q Hmge Hle0) as Hbad.
    lra.
(* GRADE: T *)
Qed.

(* The reciprocal is antitone on the positive rationals. *)
Lemma rsTQ_inv_le : forall a b : Q, (0 < a <= b)%Q -> (/ b <= / a)%Q.
Proof.
  intros a b H.
  assert (Hab : (0 < a * b)%Q) by (apply Qmult_lt_0_compat; lra).
  assert (E1 : (/ b * (a * b) == a)%Q).
  { rewrite Qmult_assoc, (Qmult_comm (/ b) a), <- Qmult_assoc,
            (Qmult_comm (/ b) b),
            Qmult_inv_r, Qmult_1_r by (apply rsTQ_neq_0_of_lt; lra).
    reflexivity. }
  assert (E2 : (/ a * (a * b) == b)%Q).
  { rewrite Qmult_assoc, (Qmult_comm (/ a) a),
            Qmult_inv_r, Qmult_1_l by (apply rsTQ_neq_0_of_lt; lra).
    reflexivity. }
  apply (proj1 (Qmult_le_r (/ b) (/ a) (a * b) Hab)).
  rewrite E1, E2. lra.
(* GRADE: T *)
Qed.

(* The natural value is monotone. *)
Lemma rsT_QofN_mono : forall a b : nat, (a <= b)%nat ->
    (rsT_QofN a <= rsT_QofN b)%Q.
Proof.
  intros a b H. unfold rsT_QofN, Qle. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z. rewrite !Z.mul_1_r.
  apply (proj1 (Nat2Z.inj_le a b)). exact H.
(* GRADE: C *)
Qed.

(* The positive reciprocal of a natural value is antitone. *)
Lemma rsT_recipQ_anti : forall k m : nat, (m <= k)%nat ->
    (rsT_recipQ k <= rsT_recipQ m)%Q.
Proof.
  intros k m H. unfold rsT_recipQ. apply rsTQ_inv_le.
  assert (Hm : (0 < rsT_QofN (S m))%Q) by (rsTqlt (rsT_QofN_pos (S m))).
  split. exact Hm. apply rsT_QofN_mono. lia.
(* GRADE: M *)
Qed.

(* Two further power factors come out of the power sequence. *)
Lemma rsT_qpow_nat_shift : forall (t : Q) (n : nat),
  (rsT_qpow_nat t (n + 2) == rsT_qpow_nat t n * rsT_qpow_nat t 2)%Q.
Proof.
  intros t n. induction n as [| n IH].
  - cbn [Nat.add rsT_qpow_nat]. ring.
  - cbn [Nat.add rsT_qpow_nat]. rewrite IH. cbn [rsT_qpow_nat]. ring.
(* GRADE: T *)
Qed.

(* The one-step tightening: the tail-topped upper bracket at depth S K
   is at most the tail-topped upper bracket at depth K.  The added
   series term is absorbed by the shrinkage of the certified tail. *)
Lemma rsT_atanhQ_tighten : forall (K : nat) (t : Q), (0 <= t)%Q -> (t < 1)%Q ->
  (rsT_atanhQ_sum (S K) t + rsT_atanhQ_tail (S K) t
   <= rsT_atanhQ_sum K t + rsT_atanhQ_tail K t)%Q.
Proof.
  intros K t Ht Ht1.
  assert (Htq0 : (0 <= rsT_qpow_nat t 2)%Q)
    by (cbn [rsT_qpow_nat]; apply Qmult_le_0_compat; lra).
  assert (H3 : (t * t <= 1 * t)%Q) by (apply Qmult_le_compat_r; lra).
  rewrite Qmult_1_l in H3. cbn [rsT_qpow_nat] in H3.
  assert (Htq1 : (rsT_qpow_nat t 2 < 1)%Q) by (cbn [rsT_qpow_nat]; lra).
  cbn [rsT_atanhQ_sum]. unfold rsT_atanhQ_tail. unfold Qdiv.
  replace (2 * S K + 1)%nat with (2 * K + 1 + 2)%nat by lia.
  replace (2 * S K)%nat with (2 * K + 2)%nat by lia.
  rewrite rsT_qpow_nat_shift.
  set (D := (1 - rsT_qpow_nat t 2)%Q).
  assert (Hd : (0 < D)%Q) by (unfold D; lra).
  assert (Hne : ~ (D == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact Hd).
  assert (Hr : (rsT_recipQ (2 * K + 2) <= rsT_recipQ (2 * K))%Q)
    by (apply rsT_recipQ_anti; lia).
  pose proof ltac:(rsTqle (rsT_qpow_nat_pos t (2 * K + 1) Ht)) as HP0.
  pose proof ltac:(rsTqle (rsT_recipQ_pos (2 * K))) as Hr0.
  pose proof ltac:(rsTqle (rsT_recipQ_pos (2 * K + 2))) as Hr'0.
  set (N := (rsT_qpow_nat t (2 * K + 1) * rsT_recipQ (2 * K))%Q).
  set (M := ((rsT_qpow_nat t (2 * K + 1) * rsT_qpow_nat t 2)
             * rsT_recipQ (2 * K + 2))%Q).
  assert (Hstep : ((N + M * / D) * D <= (N * / D) * D)%Q).
  { rewrite Qmult_plus_distr_l.
    rewrite <- Qmult_assoc, <- (Qmult_comm D (/ D)%Q), Qmult_inv_r, Qmult_1_r by exact Hne.
    rewrite <- Qmult_assoc, <- (Qmult_comm D (/ D)%Q), Qmult_inv_r, Qmult_1_r by exact Hne.
    assert (HPq : (0 <= rsT_qpow_nat t (2 * K + 1) * rsT_qpow_nat t 2)%Q)
      by (apply Qmult_le_0_compat; assumption).
    assert (H1 : (rsT_recipQ (2 * K + 2)
                  * (rsT_qpow_nat t (2 * K + 1) * rsT_qpow_nat t 2)
                  <= rsT_recipQ (2 * K)
                     * (rsT_qpow_nat t (2 * K + 1) * rsT_qpow_nat t 2))%Q)
      by (apply Qmult_le_compat_r; [ exact Hr | exact HPq ]).
    unfold N, M, D. lra. }
  pose proof (proj1 (Qmult_le_r (N + M * / D)%Q (N * / D)%Q D Hd) Hstep) as Hmain.
  lra.
(* GRADE: T *)
Qed.

(* The tail-topped upper bracket tightens across any number of
   deepening steps. *)
Lemma rsT_atanhQ_tight_depth : forall (K K' : nat) (t : Q),
    (K' <= K)%nat -> (0 <= t)%Q -> (t < 1)%Q ->
  (rsT_atanhQ_sum K t + rsT_atanhQ_tail K t
   <= rsT_atanhQ_sum K' t + rsT_atanhQ_tail K' t)%Q.
Proof.
  intros K K' t Hle Ht Ht1. induction Hle as [| K Hle IH].
  - apply Qle_refl.
  - eapply Qle_trans.
    + apply rsT_atanhQ_tighten; assumption.
    + exact IH.
(* GRADE: T *)
Qed.

(* The partial sums grow with the depth. *)
Lemma rsT_atanhQ_sum_depth : forall (K K' : nat) (t : Q), (0 <= t)%Q ->
    (K' <= K)%nat -> (rsT_atanhQ_sum K' t <= rsT_atanhQ_sum K t)%Q.
Proof.
  intros K K' t Ht Hle. induction Hle as [| K Hle IH].
  - apply Qle_refl.
  - cbn [rsT_atanhQ_sum].
    assert (Hterm : (0 <= rsT_qpow_nat t (2 * K + 1)
                         * rsT_recipQ (2 * K))%Q)
      by (apply Qmult_le_0_compat;
          [ rsTqle (rsT_qpow_nat_pos t (2 * K + 1) Ht)
          | rsTqle (rsT_recipQ_pos (2 * K)) ]).
    lra.
(* GRADE: T *)
Qed.

(* The per-term mixed-depth validity: a partial sum at any depth stays
   under the tail-topped upper bracket at any depth. *)
Lemma rsT_atanhQ_mixed : forall (K K' : nat) (t : Q), (0 <= t)%Q -> (t < 1)%Q ->
  (rsT_atanhQ_sum K t <= rsT_atanhQ_sum K' t + rsT_atanhQ_tail K' t)%Q.
Proof.
  intros K K' t Ht Ht1. destruct (Nat.le_gt_cases K' K) as [Hle | Hgt].
  - pose proof ltac:(rsTqle (rsT_atanhQ_tail_pos K t Ht Ht1)) as Htail.
    pose proof (rsT_atanhQ_tight_depth K K' t Hle Ht Ht1) as Htight.
    lra.
  - pose proof ltac:(rsTqle (rsT_atanhQ_tail_pos K' t Ht Ht1)) as Htail.
    pose proof (rsT_atanhQ_sum_depth K' K t Ht ltac:(lia)) as Hsum.
    lra.
(* GRADE: T *)
Qed.

(* The mixed-depth validity of the bracket pair: the lower carrier at
   any depth stays under the upper carrier at any depth.  The leaf faces
   rsT_pair_valid (same depth) and rsT_refine (one deepening step) are
   the two instances at equal depth and at adjacent depths. *)
Theorem rsT_mixed_valid : forall (n K K' : nat),
    rsTQleT' (rsT_lb K' n) (rsT_ub K n).
Proof.
  intros n K K'. apply rsT_le_imp_qleT. unfold rsT_lb, rsT_ub.
  apply rsT_sumf0_mono. intro k.
  assert (Htq0 : (0 <= rsT_tq k)%Q) by (rsTqle (rsT_tq_nonneg k)).
  assert (Htq1 : (rsT_tq k < 1)%Q) by (rsTqlt (rsT_tq_lt_one k)).
  pose proof (rsT_atanhQ_mixed K' K (rsT_tq k) Htq0 Htq1) as Hm. lra.
(* GRADE: M *)
Qed.

(* ==================== kit of the balanced factorial majorant ==================== *)

(* The face layer of the weighted bound reopens the rational scope
   explicitly, in the convention stated at the von Mangoldt section, and
   closes it again at the end of the face. *)
Open Scope Q_scope.

(* ---- the kit on the carriers of this leaf ---- *)

Lemma rsTqN_nonneg : forall k : nat, rsTQleT' 0 (rsT_QofN k).
Proof.
  intro k. apply rsT_le_imp_qleT. unfold rsT_QofN, Qle. cbn [Qnum Qden].
  lia.
(* GRADE: M *)
Qed.

Lemma rsTqN_pos : forall k : nat, (1 <= k)%nat -> rsTQltT 0 (rsT_QofN k).
Proof.
  intros k Hk. apply rsT_lt_imp_qltT.
  pose proof ltac:(rsTqle (rsT_QofN_ge1 k Hk)) as H1. lra.
(* GRADE: M *)
Qed.

Lemma rsTqN_add : forall a b : nat,
    rsTQeqT' (rsT_QofN (a + b)) (rsT_QofN a + rsT_QofN b).
Proof.
  intros a b. apply rsT_qeqT_of. unfold rsT_QofN, Qeq, Qplus. cbn [Qnum Qden].
  rewrite Nat2Z.inj_add. lia.
(* GRADE: M *)
Qed.

Lemma rsTqN_mul : forall a b : nat,
    rsTQeqT' (rsT_QofN (a * b)) (rsT_QofN a * rsT_QofN b).
Proof.
  intros a b. apply rsT_qeqT_of. unfold rsT_QofN, Qeq, Qmult. cbn [Qnum Qden].
  rewrite Nat2Z.inj_mul. lia.
(* GRADE: M *)
Qed.

Lemma rsTpw_add : forall (q : Q) (a b : nat),
    rsTQeqT' (rsT_qpow_nat q (a + b)) (rsT_qpow_nat q a * rsT_qpow_nat q b).
Proof.
  intros q a b. apply rsT_qeqT_of. induction a as [| a IH]; cbn [rsT_qpow_nat].
  - rewrite Nat.add_0_l. ring.
  - rewrite Nat.add_succ_l. cbn [rsT_qpow_nat]. rewrite IH. ring.
(* GRADE: T *)
Qed.

Lemma rsTpw_zero : forall q : Q, rsTQeqT' (rsT_qpow_nat q 0) 1.
Proof. intro q. apply rsT_qeqT_of. reflexivity. (* GRADE: C *) Qed.

Lemma rsTpw_prod : forall (q r : Q) (k : nat),
    rsTQeqT' (rsT_qpow_nat (q * r) k) (rsT_qpow_nat q k * rsT_qpow_nat r k).
Proof.
  intros q r k. apply rsT_qeqT_of. induction k as [| k IH]; cbn [rsT_qpow_nat].
  - ring.
  - rewrite IH. ring.
(* GRADE: T *)
Qed.

Lemma rsTpw_compat : forall (p q : Q) (k : nat),
    p == q -> rsTQeqT' (rsT_qpow_nat p k) (rsT_qpow_nat q k).
Proof.
  intros p q k H. apply rsT_qeqT_of. induction k as [| k IH]; cbn [rsT_qpow_nat].
  - reflexivity.
  - rewrite IH, H. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsTpw_nonneg : forall (q : Q) (k : nat), (0 <= q)%Q -> rsTQleT' 0 (rsT_qpow_nat q k).
Proof.
  intros q k H. apply rsT_le_imp_qleT. rsTqle (rsT_qpow_nat_pos q k H).
(* GRADE: C *)
Qed.

Lemma rsTpw_pos : forall (q : Q) (k : nat), (0 < q)%Q -> rsTQltT 0 (rsT_qpow_nat q k).
Proof.
  intros q k H. apply rsT_lt_imp_qltT. induction k as [| k IH]; cbn [rsT_qpow_nat].
  - lra.
  - apply Qmult_lt_0_compat.
    + exact H.
    + exact IH.
(* GRADE: T *)
Qed.

(* ---- the ratio, the interlacing base and the factorial carrier ---- *)

(* The ratio of two natural values over Q. *)
Definition rsTiq (a b : nat) : Q := rsT_QofN a / rsT_QofN b.

Lemma rsT_base_M : forall (M : nat), (1 <= M)%nat -> rsTQleT' 1 (1 + rsTiq 1 M).
Proof.
  intros M HM. apply rsT_le_imp_qleT. unfold rsTiq, Qdiv. change (rsT_QofN 1) with 1.
  pose proof ltac:(rsTqlt (rsTqN_pos M HM)) as HM0.
  pose proof (Qinv_le_0_compat (rsT_QofN M) ltac:(lra)) as Hinv.
  pose proof (Qmult_le_0_compat 1 (/ (rsT_QofN M)) ltac:(lra) Hinv) as Hp. lra.
(* GRADE: M *)
Qed.

Definition rsTrho (M : nat) : Q := 1 + rsTiq 1 M.

Definition rsTF (n : nat) : Q := rsT_QofN (rsTexp n).

Lemma rsTF_pos : forall n : nat, rsTQltT 0 (rsTF n).
Proof.
  intro n. apply rsT_lt_imp_qltT. unfold rsTF, rsT_QofN, Qlt.
  pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb (rsTexp_pos n)))) as Hle.
  cbn [Qnum Qden]. lia.
(* GRADE: M *)
Qed.

Lemma rsTiq_pos : forall (a b : nat), (1 <= a)%nat -> (1 <= b)%nat -> rsTQltT 0 (rsTiq a b).
Proof.
  intros a b Ha Hb. apply rsT_lt_imp_qltT. unfold rsTiq, Qdiv.
  pose proof ltac:(rsTqlt (rsTqN_pos a Ha)) as Ha0.
  pose proof ltac:(rsTqlt (rsTqN_pos b Hb)) as Hb0.
  pose proof (Qinv_lt_0_compat (rsT_QofN b) ltac:(lra)) as Hinv.
  exact (Qmult_lt_0_compat _ _ Ha0 Hinv).
(* GRADE: M *)
Qed.

Lemma rsTiq_den_mul : forall (a b c : nat), (1 <= b)%nat -> (1 <= c)%nat ->
    rsTQeqT' (rsTiq a (b * c)) (rsTiq a c / rsT_QofN b).
Proof.
  intros a b c Hb Hc. apply rsT_qeqT_of. unfold rsTiq.
  pose proof ltac:(rsTqlt (rsTqN_pos b Hb)) as Hb0.
  pose proof ltac:(rsTqlt (rsTqN_pos c Hc)) as Hc0.
  assert (Hnb : ~ (rsT_QofN b == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact Hb0).
  assert (Hnc : ~ (rsT_QofN c == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact Hc0).
  assert (Hmul : (rsT_QofN (b * c) == rsT_QofN b * rsT_QofN c)%Q).
  { pose proof (rsTqN_mul b c) as HX.
    exact (Qeq_bool_eq (rsT_QofN (b * c)) (rsT_QofN b * rsT_QofN c)
                  (rsTopen_true HX)). }
  rewrite Hmul.
  field. repeat split; assumption.
(* GRADE: T *)
Qed.

Lemma rsT_base_div : forall (a b : nat), (1 <= b)%nat -> (b <= a)%nat ->
    rsTQleT' 1 (rsTiq a b).
Proof.
  intros a b Hb Hba. apply rsT_le_imp_qleT. unfold rsTiq.
  pose proof ltac:(rsTqlt (rsTqN_pos b Hb)) as Hb0.
  apply Qle_shift_div_l.
  - exact Hb0.
  - rewrite Qmult_1_l. apply rsT_QofN_mono. exact Hba.
(* GRADE: C *)
Qed.

(* ---- the bridges to the support module ---- *)

(* The support module cwb_rs_weighted_support carries its own copies of
   the base carriers, in the rsW family of names.  The three carrier
   families are tied by transport, and the base functions of the support
   module equal the ones of this leaf. *)
Lemma rsW_qleT_T : forall x y : Q, rsWQleT' x y -> rsTQleT' x y.
Proof.
  intros x y H. unfold rsWQleT', rsWQleT, rsTQleT' in *. destruct H.
  apply id_refl.
(* GRADE: C *)
Qed.

Lemma rsW_qeqT_T : forall x y : Q, rsWQeqT' x y -> rsTQeqT' x y.
Proof.
  intros x y H. unfold rsWQeqT', rsTQeqT' in *. destruct H. apply id_refl.
(* GRADE: C *)
Qed.

Lemma rsW_qltT_T : forall x y : Q, rsWQltT x y -> rsTQltT x y.
Proof.
  intros x y H. unfold rsWQltT, rsTQltT in *. destruct H. apply id_refl.
(* GRADE: C *)
Qed.

Lemma rsWqN_T : forall k : nat, rsTQeqT' (rsW_QofN k) (rsT_QofN k).
Proof. intro k. apply rsT_qeqT_of. unfold rsW_QofN, rsT_QofN. reflexivity. (* GRADE: C *) Qed.

Lemma rsWpw_T : forall (q : Q) (k : nat),
    rsTQeqT' (rsW_qpow_nat q k) (rsT_qpow_nat q k).
Proof.
  intros q k. apply rsT_qeqT_of. induction k as [| k IH]; cbn [rsW_qpow_nat rsT_qpow_nat].
  - reflexivity.
  - rewrite IH. reflexivity.
(* GRADE: T *)
Qed.

Lemma rsWexp_T : forall n : nat, rsTnatEqT (rsWexp n) (rsTexp n).
Proof.
  induction n as [| n IH].
  - apply rsTnatEqT_of_eq. reflexivity.
  - apply rsTnatEqT_of_eq. cbn [rsWexp].
    rewrite (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb IH))). reflexivity.
(* GRADE: T *)
Qed.

Lemma rsWiq_T : forall a b : nat, rsTQeqT' (rsWiq a b) (rsTiq a b).
Proof.
  intros a b. apply rsT_qeqT_of. unfold rsWiq, rsTiq.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T a))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T b))).
  reflexivity.
(* GRADE: C *)
Qed.

Lemma rsWrho_T : forall M : nat, rsTQeqT' (rsWrho M) (rsTrho M).
Proof.
  intro M. apply rsT_qeqT_of. unfold rsWrho, rsTrho.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWiq_T 1 M))). reflexivity.
(* GRADE: C *)
Qed.

Lemma rsWF_T : forall n : nat, rsTQeqT' (rsWF n) (rsTF n).
Proof.
  intro n. apply rsT_qeqT_of. unfold rsWF, rsTF.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T (rsWexp n)))).
  rewrite (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb (rsWexp_T n)))). reflexivity.
(* GRADE: C *)
Qed.

(* A power of the support module, read as a power of this leaf: the base
   is converted first, the power then follows by compatibility. *)
Lemma rsWpw_conv : forall (q r : Q) (k : nat), rsTQeqT' q r ->
    rsTQeqT' (rsW_qpow_nat q k) (rsT_qpow_nat r k).
Proof.
  intros q r k H. apply rsT_qeqT_of.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_T q k))).
  apply (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_compat q r k (proj1 (Qeq_bool_iff _ _) (rsTopen_true H))))).
(* GRADE: C *)
Qed.

(* ---- the entry inequalities on the carriers of this leaf ---- *)

(* The two entry inequalities of the support module, read on the
   carriers of this leaf through the bridges. *)
Lemma rsT_entry_up : forall (M n k E d : nat) (x : Q), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k <= E)%nat -> (E < (n + 1) * k)%nat -> (1 <= d)%nat ->
    (rsT_QofN n <= x)%Q -> (rsTiq E k * rsT_QofN d == x)%Q ->
    rsTQleT' (rsT_qpow_nat (rsTF n) k * rsT_qpow_nat (rsTrho M) (M * (E - k))
              * rsT_qpow_nat (rsT_QofN d) E)
             (rsT_qpow_nat x (E + k)).
Proof.
  intros M n k E d x HM Hn Hk Hnk HEk Hd Hnx Hx. apply rsT_le_imp_qleT.
  rewrite <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T n))) in Hnx.
  rewrite <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T d))),
          <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWiq_T E k))) in Hx.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _
             (rsW_entry_up M n k E d x HM Hn Hk Hnk HEk Hd Hnx Hx) eq_refl)) as H.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_conv _ _ _ (rsWF_T n)))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_conv _ _ _ (rsWrho_T M)))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_conv _ _ _ (rsWqN_T d)))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_T x (E + k)))) in H.
  exact H.
(* GRADE: T *)
Qed.

Lemma rsT_entry_dn : forall (M n k E d : nat) (x : Q), (1 <= M)%nat -> (1 <= n)%nat ->
    (1 <= k)%nat -> (n * k <= E)%nat -> (E < (n + 1) * k)%nat -> (1 <= d)%nat ->
    (rsT_QofN n <= x)%Q -> (rsTiq E k * rsT_QofN d == x)%Q ->
    rsTQleT' (rsT_qpow_nat x E)
             (rsT_qpow_nat (rsTF n) k * rsT_qpow_nat (rsTrho M) ((M + 1) * (E - k))
              * rsT_qpow_nat (rsT_QofN d) E * rsT_qpow_nat x k).
Proof.
  intros M n k E d x HM Hn Hk Hnk HEk Hd Hnx Hx. apply rsT_le_imp_qleT.
  rewrite <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T n))) in Hnx.
  rewrite <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWqN_T d))),
          <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWiq_T E k))) in Hx.
  pose proof (proj1 (Qle_bool_iff _ _) (rsW_transport rsW_is_true _ _
             (rsW_entry_dn M n k E d x HM Hn Hk Hnk HEk Hd Hnx Hx) eq_refl)) as H.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_T x E))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_conv _ _ _ (rsWF_T n)))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_conv _ _ _ (rsWrho_T M)))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_conv _ _ _ (rsWqN_T d)))),
          (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsWpw_T x k))) in H.
  exact H.
(* GRADE: T *)
Qed.


(* ==================== the balanced factorial majorant ==================== *)

(* ---- the per-entry carriers ---- *)

(* The positive and the negative part of an integer weight, the floor of
   x / d at x = X / N, and the numerator E of x / d = E / K. *)
Definition wtuPos (b : Z) : nat := Z.to_nat (Z.max b 0).
Definition wtuNeg (b : Z) : nat := Z.to_nat (Z.max (- b) 0).
Definition wtuN (c : nat * Z) (X N : nat) : nat := X / (N * fst c).
Definition wtuE (c : nat * Z) (X N K : nat) : nat := X * K / (N * fst c).

(* The donor weight sums. *)
Definition weightSum (cs : list (nat * Z)) : Z :=
  fold_right (fun c acc => (snd c + acc)%Z) 0%Z cs.
Definition weightAbsSum (cs : list (nat * Z)) : Z :=
  fold_right (fun c acc => (Z.abs (snd c) + acc)%Z) 0%Z cs.

(* The sums of positive parts, of negative parts, and the weighted sums
   E, the tail E - K, and the totals. *)
Definition wtuEp (cs : list (nat * Z)) (X N K : nat) : nat :=
  fold_right (fun c acc => (wtuPos (snd c) * wtuE c X N K + acc)%nat) 0%nat cs.
Definition wtuEm (cs : list (nat * Z)) (X N K : nat) : nat :=
  fold_right (fun c acc => (wtuNeg (snd c) * wtuE c X N K + acc)%nat) 0%nat cs.
Definition wtuPm (cs : list (nat * Z)) : nat :=
  fold_right (fun c acc => (wtuPos (snd c) + acc)%nat) 0%nat cs.
Definition wtuMn (cs : list (nat * Z)) : nat :=
  fold_right (fun c acc => (wtuNeg (snd c) + acc)%nat) 0%nat cs.
Definition wtuG (cs : list (nat * Z)) (X N K : nat) : nat :=
  fold_right (fun c acc => (wtuNeg (snd c) * (wtuE c X N K - K) + acc)%nat) 0%nat cs.

(* The factorial carrier of an entry, and the two list products. *)
Definition rsTFq (c : nat * Z) (X N : nat) : Q := rsTF (wtuN c X N).

Definition wtuLP (cs : list (nat * Z)) (X N K : nat) : Q :=
  fold_right (fun c acc =>
    rsT_qpow_nat (rsTFq c X N) (wtuPos (snd c) * K)
    * rsT_qpow_nat (rsT_QofN (fst c)) (wtuPos (snd c) * wtuE c X N K)
    * acc) 1 cs.

Definition wtuRP (cs : list (nat * Z)) (X N K : nat) : Q :=
  fold_right (fun c acc =>
    rsT_qpow_nat (rsTFq c X N) (wtuNeg (snd c) * K)
    * rsT_qpow_nat (rsT_QofN (fst c)) (wtuNeg (snd c) * wtuE c X N K)
    * acc) 1 cs.

(* The left and the right factor of one entry. *)
Definition wtuLc (M : nat) (c : nat * Z) (X N K : nat) : Q :=
  rsT_qpow_nat (rsTFq c X N) (wtuPos (snd c) * K)
  * rsT_qpow_nat (rsT_QofN (fst c)) (wtuPos (snd c) * wtuE c X N K)
  * rsT_qpow_nat (rsTrho M) (M * (wtuPos (snd c) * (wtuE c X N K - K)))
  * rsT_qpow_nat (rsTiq X N) (wtuNeg (snd c) * wtuE c X N K).

Definition wtuRc (M : nat) (c : nat * Z) (X N K : nat) : Q :=
  rsT_qpow_nat (rsTFq c X N) (wtuNeg (snd c) * K)
  * rsT_qpow_nat (rsT_QofN (fst c)) (wtuNeg (snd c) * wtuE c X N K)
  * rsT_qpow_nat (rsTrho M) ((M + 1) * (wtuNeg (snd c) * (wtuE c X N K - K)))
  * rsT_qpow_nat (rsTiq X N) (wtuNeg (snd c) * K)
  * rsT_qpow_nat (rsTiq X N) (wtuPos (snd c) * (wtuE c X N K + K)).

(* The two sides of the list inequality before the balance is used. *)
Definition wtuL (M : nat) (cs : list (nat * Z)) (X N K : nat) : Q :=
  wtuLP cs X N K
  * rsT_qpow_nat (rsTrho M) (M * (wtuEp cs X N K - K * wtuPm cs))
  * rsT_qpow_nat (rsTiq X N) (wtuEm cs X N K).

Definition wtuR (M : nat) (cs : list (nat * Z)) (X N K : nat) : Q :=
  wtuRP cs X N K
  * rsT_qpow_nat (rsTrho M) ((M + 1) * wtuG cs X N K)
  * rsT_qpow_nat (rsTiq X N) (wtuEp cs X N K + K * wtuPm cs)
  * rsT_qpow_nat (rsTiq X N) (K * wtuMn cs).

(* ---- nonnegativity of products of nonnegative factors ---- *)

Lemma rsT_prod4_nonneg : forall a b c d : Q,
    (0 <= a)%Q -> (0 <= b)%Q -> (0 <= c)%Q -> (0 <= d)%Q ->
    rsTQleT' 0 (a * b * c * d).
Proof.
  intros a b c d Ha Hb Hc Hd. apply rsT_le_imp_qleT.
  repeat apply Qmult_le_0_compat; assumption.
(* GRADE: C *)
Qed.

Lemma rsT_prod5_nonneg : forall a b c d e : Q,
    (0 <= a)%Q -> (0 <= b)%Q -> (0 <= c)%Q -> (0 <= d)%Q -> (0 <= e)%Q ->
    rsTQleT' 0 (a * b * c * d * e).
Proof.
  intros a b c d e Ha Hb Hc Hd He. apply rsT_le_imp_qleT.
  repeat apply Qmult_le_0_compat; assumption.
(* GRADE: C *)
Qed.

(* ---- the entry facts ---- *)

(* The ratio of a scaled pair does not change. *)
Lemma rsTiq_cancel_mul : forall (a b c : nat), (1 <= a)%nat -> (1 <= b)%nat -> (1 <= c)%nat ->
    rsTQeqT' (rsTiq (c * a) (c * b)) (rsTiq a b).
Proof.
  intros a b c Ha Hb Hc. apply rsT_qeqT_of. unfold rsTiq.
  pose proof ltac:(rsTqlt ((rsTqN_pos a Ha))) as Ha0.
  pose proof ltac:(rsTqlt ((rsTqN_pos b Hb))) as Hb0.
  assert (Hna : ~ (rsT_QofN a == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact Ha0).
  assert (Hnb : ~ (rsT_QofN b == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact Hb0).
  pose proof ltac:(rsTqlt ((rsTqN_pos c Hc))) as Hc0.
  assert (Hnc : ~ (rsT_QofN c == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact Hc0).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTqN_mul c a))), (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTqN_mul c b))).
  field. repeat split; assumption.
(* GRADE: T *)
Qed.

Lemma wtu_pos_nat_pos : forall q : positive, rsTnatLeT 1 (Pos.to_nat q).
Proof.
  induction q as [q IH | q IH | ]; apply rsTnatLeT_of_le; cbn [Pos.to_nat];
    try (pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb IH)))); lia.
(* GRADE: T *)
Qed.

(* The numerator E of x / d is at least K, since x / d >= 1. *)
Lemma wtu_E_ge : forall (c : nat * Z) (X N K : nat), (1 <= N)%nat -> (1 <= K)%nat ->
    (1 <= fst c)%nat -> ((N * fst c <= X)%nat) ->
    rsTnatLeT K (wtuE c X N K).
Proof.
  intros c X N K HN HK Hd HXd. apply rsTnatLeT_of_le. unfold wtuE.
  apply Nat.div_le_lower_bound.
  - nia.
  - apply Nat.mul_le_mono_r. exact HXd.
(* GRADE: M *)
Qed.

(* x / d = E / K lies between n and n + 1: n K <= E < (n + 1) K. *)
Lemma wtu_E_bounds : forall (c : nat * Z) (X N K : nat), (1 <= N)%nat ->
    (1 <= K)%nat -> (1 <= fst c)%nat -> (Nat.divide (N * fst c) (X * K)) ->
    prod (rsTnatLeT (wtuN c X N * K) (wtuE c X N K))
         (rsTnatLtT (wtuE c X N K) ((wtuN c X N + 1) * K)).
Proof.
  intros c X N K HN HK Hd Hdiv.
  pose proof (Nat.div_mod_eq X (N * fst c)) as HX.
  pose proof (Nat.mod_upper_bound X (N * fst c) ltac:(nia)) as Hr.
  assert (Heq : (X * K = (X / (N * fst c) * K) * (N * fst c)
                 + X mod (N * fst c) * K)%nat) by nia.
  unfold wtuE, wtuN.
  assert (Hlt : (X mod (N * fst c) * K / (N * fst c) < K)%nat).
  { apply Nat.Div0.div_lt_upper_bound.
    apply (proj1 (Nat.mul_lt_mono_pos_r K (X mod (N * fst c)) (N * fst c) ltac:(lia))).
    exact Hr. }
  rewrite Heq. rewrite Nat.div_add_l by lia.
  split.
  - apply rsTnatLeT_of_le. lia.
  - apply rsTnatLtT_of_lt. lia.
(* GRADE: T *)
Qed.

(* x / d = E / K as rationals. *)
Lemma wtu_E_ratio : forall (c : nat * Z) (X N K : nat), (1 <= N)%nat ->
    (1 <= K)%nat -> (1 <= fst c)%nat -> (Nat.divide (N * fst c) (X * K)) ->
    rsTQeqT' (rsTiq (wtuE c X N K) K) (rsTiq X (N * fst c)).
Proof.
  intros c X N K HN HK Hd Hdiv.
  pose proof ltac:(rsTqlt ((rsTqN_pos K HK))) as HK0.
  pose proof ltac:(rsTqlt ((rsTqN_pos (N * fst c) ltac:(nia)))) as Hb0.
  assert (HneK : ~ (rsT_QofN K == 0)%Q) by (apply rsTQ_neq_0_of_lt; exact HK0).
  assert (Hneb : ~ (rsT_QofN (N * fst c) == 0)%Q)
    by (apply rsTQ_neq_0_of_lt; exact Hb0).
  assert (Hmod : (X * K mod (N * fst c) = 0)%nat).
  { destruct Hdiv as [q Hq]. rewrite Hq at 1.
    rewrite Nat.Div0.mod_mul. reflexivity. }
  pose proof (Nat.div_mod (X * K) (N * fst c) ltac:(lia)) as Hdm.
  rewrite Hmod in Hdm.
  assert (Heq : (wtuE c X N K * (N * fst c) = X * K)%nat).
  { unfold wtuE. lia. }
  assert (Hh : (rsT_QofN (wtuE c X N K) * rsT_QofN (N * fst c)
              == rsT_QofN X * rsT_QofN K)%Q).
  { rewrite <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTqN_mul (wtuE c X N K) (N * fst c)))),
            <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTqN_mul X K))).
    rewrite (f_equal rsT_QofN Heq). reflexivity. }
  apply rsT_qeqT_of.
  apply (proj1 (Qmult_inj_r _ _ (rsT_QofN K * rsT_QofN (N * fst c))
                ltac:(apply rsTQ_neq_0_of_lt; apply Qmult_lt_0_compat; assumption))).
  assert (HL : (rsTiq (wtuE c X N K) K * (rsT_QofN K * rsT_QofN (N * fst c))
              == rsT_QofN (wtuE c X N K) * rsT_QofN (N * fst c))%Q).
  { unfold rsTiq, Qdiv. field.
    repeat split; assumption. }
  assert (HR : (rsTiq X (N * fst c) * (rsT_QofN K * rsT_QofN (N * fst c))
              == rsT_QofN X * rsT_QofN K)%Q).
  { unfold rsTiq, Qdiv. field.
    repeat split; assumption. }
  rewrite HL, HR. exact Hh.
(* GRADE: T *)
Qed.

(* x / (N d) * d = x at x = X / N. *)
Lemma wtu_XNd : forall (X N d : nat), (1 <= N)%nat -> (1 <= d)%nat ->
    rsTQeqT' (rsTiq X (N * d) * rsT_QofN d) (rsTiq X N).
Proof.
  intros X N d HN Hd. apply rsT_qeqT_of.
  pose proof ltac:(rsTqlt ((rsTqN_pos d Hd))) as Hd0.
  rewrite (Nat.mul_comm N d) at 1.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTiq_den_mul X d N ltac:(lia) ltac:(lia)))).
  rewrite (Qmult_comm (rsTiq X N / rsT_QofN d) (rsT_QofN d)).
  apply Qmult_div_r. apply rsTQ_neq_0_of_lt. exact Hd0.
(* GRADE: M *)
Qed.

(* The floor n of x / d is at most x. *)
Lemma wtu_N_le : forall (c : nat * Z) (X N : nat), (1 <= N)%nat ->
    (1 <= fst c)%nat -> ((N * fst c <= X)%nat) ->
    rsTQleT' (rsT_QofN (wtuN c X N)) (rsTiq X N).
Proof.
  intros c X N HN Hd HXd. apply rsT_le_imp_qleT.
  pose proof ltac:(rsTqle (rsT_QofN_ge1 (fst c) Hd)) as Hd1.
  pose proof ltac:(rsTqlt ((rsTqN_pos (N * fst c) ltac:(nia)))) as Hb0.
  pose proof ltac:(rsTqlt ((rsTqN_pos (fst c) Hd))) as Hd0.
  pose proof ltac:(rsTqlt ((rsTqN_pos X ltac:(lia)))) as HX0.
  (* the floor is at most the quotient *)
  assert (Hdiv : (rsT_QofN (wtuN c X N) <= rsTiq X (N * fst c))%Q).
  { unfold rsTiq.
    apply (Qle_shift_div_l (rsT_QofN (wtuN c X N)) (rsT_QofN X)
                   (rsT_QofN (N * fst c))).
    - exact Hb0.
    - rewrite <- (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTqN_mul (wtuN c X N) (N * fst c)))).
      apply rsT_QofN_mono.
      unfold wtuN. pose proof (Nat.Div0.mul_div_le X (N * fst c)) as Hle. nia. }
  apply (Qle_trans _ (rsTiq X (N * fst c))).
  - exact Hdiv.
  - assert (E1 : (rsTiq X (N * fst c) * rsT_QofN (fst c) == rsTiq X N)%Q)
      by (apply (proj1 (Qeq_bool_iff _ _)); apply rsTopen_true; apply wtu_XNd; assumption).
    assert (Hnn : (0 <= rsTiq X (N * fst c))%Q).
    { unfold rsTiq, Qdiv. apply Qmult_le_0_compat.
      - apply Qlt_le_weak. exact HX0.
      - apply Qinv_le_0_compat. lra. }
    pose proof (Qmult_le_compat_r 1 (rsT_QofN (fst c)) (rsTiq X (N * fst c)) Hd1 Hnn) as Hq.
    rewrite <- E1. lra.
(* GRADE: T *)
Qed.

(* (x / d) * d = x. *)
Lemma wtu_E_times : forall (c : nat * Z) (X N K : nat), (1 <= N)%nat ->
    (1 <= K)%nat -> (1 <= fst c)%nat -> (Nat.divide (N * fst c) (X * K)) ->
    rsTQeqT' (rsTiq (wtuE c X N K) K * rsT_QofN (fst c)) (rsTiq X N).
Proof.
  intros c X N K HN HK Hd Hdiv. apply rsT_qeqT_of.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtu_E_ratio c X N K HN HK Hd Hdiv))).
  exact (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtu_XNd X N (fst c) ltac:(lia) Hd))).
(* GRADE: M *)
Qed.

(* ---- the list invariant and the step identities ---- *)

Lemma wtu_inv : forall (cs : list (nat * Z)) (X N K : nat), (1 <= N)%nat ->
    (1 <= K)%nat ->
    (forall c, In c cs -> (1 <= fst c)%nat /\ ((N * fst c <= X)%nat)) ->
    rsTnatLeT (K * wtuPm cs) (wtuEp cs X N K).
Proof.
  induction cs as [| c cs IH]; intros X N K HN HK H.
  - apply rsTnatLeT_of_le. change (wtuPm nil) with 0%nat.
    change (wtuEp nil X N K) with 0%nat. lia.
  - apply rsTnatLeT_of_le.
    change (wtuPm (c :: cs)) with (wtuPos (snd c) + wtuPm cs)%nat.
    change (wtuEp (c :: cs) X N K)
      with (wtuPos (snd c) * wtuE c X N K + wtuEp cs X N K)%nat.
    pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb (IH X N K HN HK
                  ltac:(intros c' Hc'; destruct (H c' (or_intror Hc')) as [A B];
                        split; [ exact A | exact B ]))))) as HI.
    pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb (wtu_E_ge c X N K HN HK
                  (proj1 (H c (or_introl eq_refl))) (proj2 (H c (or_introl eq_refl))))))) as He.
    pose proof (Nat.mul_le_mono_l K (wtuE c X N K) (wtuPos (snd c)) He) as H1.
    rewrite (Nat.mul_comm (wtuPos (snd c)) K) in H1.
    rewrite Nat.mul_add_distr_l. lia.
(* GRADE: T *)
Qed.

Lemma wtuL_cons : forall (M : nat) (c : nat * Z) (cs : list (nat * Z)) (X N K : nat),
    (K <= wtuE c X N K)%nat -> (K * wtuPm cs <= wtuEp cs X N K)%nat ->
    rsTQeqT' (wtuL M (c :: cs) X N K) (wtuLc M c X N K * wtuL M cs X N K).
Proof.
  intros M c cs X N K He Hinv. apply rsT_qeqT_of.
  unfold wtuL, wtuLc.
  change (wtuLP (c :: cs) X N K)
    with (rsT_qpow_nat (rsTFq c X N) (wtuPos (snd c) * K)
          * rsT_qpow_nat (rsT_QofN (fst c)) (wtuPos (snd c) * wtuE c X N K)
          * wtuLP cs X N K)%Q.
  change (wtuEp (c :: cs) X N K)
    with (wtuPos (snd c) * wtuE c X N K + wtuEp cs X N K)%nat.
  change (wtuPm (c :: cs)) with (wtuPos (snd c) + wtuPm cs)%nat.
  change (wtuEm (c :: cs) X N K)
    with (wtuNeg (snd c) * wtuE c X N K + wtuEm cs X N K)%nat.
  (* the exponent identity, first on the inner sums *)
  pose proof (Nat.mul_le_mono_l K (wtuE c X N K) (wtuPos (snd c)) He) as H1.
  pose proof (Nat.mul_add_distr_l K (wtuPos (snd c)) (wtuPm cs)) as Hd.
  pose proof (Nat.mul_sub_distr_l (wtuE c X N K) K (wtuPos (snd c))) as Hs1.
  assert (Hexp : (M * ((wtuPos (snd c) * wtuE c X N K + wtuEp cs X N K)
                       - K * (wtuPos (snd c) + wtuPm cs)))%nat
                  = (M * (wtuPos (snd c) * (wtuE c X N K - K))
                     + M * (wtuEp cs X N K - K * wtuPm cs))%nat).
  { rewrite <- (Nat.mul_add_distr_l M (wtuPos (snd c) * (wtuE c X N K - K))
                  (wtuEp cs X N K - K * wtuPm cs)).
    f_equal. rewrite Hd, Hs1, (Nat.mul_comm K (wtuPos (snd c))). lia. }
  rewrite (f_equal (rsT_qpow_nat (rsTrho M)) Hexp).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTrho M)
           (M * (wtuPos (snd c) * (wtuE c X N K - K)))
           (M * (wtuEp cs X N K - K * wtuPm cs))))).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTiq X N)
           (wtuNeg (snd c) * wtuE c X N K) (wtuEm cs X N K)))).
  ring.
(* GRADE: T *)
Qed.

Lemma wtuR_cons : forall (M : nat) (c : nat * Z) (cs : list (nat * Z)) (X N K : nat),
    rsTQeqT' (wtuR M (c :: cs) X N K) (wtuRc M c X N K * wtuR M cs X N K).
Proof.
  intros M c cs X N K. apply rsT_qeqT_of.
  unfold wtuR, wtuRc.
  change (wtuRP (c :: cs) X N K)
    with (rsT_qpow_nat (rsTFq c X N) (wtuNeg (snd c) * K)
          * rsT_qpow_nat (rsT_QofN (fst c)) (wtuNeg (snd c) * wtuE c X N K)
          * wtuRP cs X N K)%Q.
  change (wtuEp (c :: cs) X N K)
    with (wtuPos (snd c) * wtuE c X N K + wtuEp cs X N K)%nat.
  change (wtuPm (c :: cs)) with (wtuPos (snd c) + wtuPm cs)%nat.
  change (wtuMn (c :: cs)) with (wtuNeg (snd c) + wtuMn cs)%nat.
  change (wtuG (c :: cs) X N K)
    with (wtuNeg (snd c) * (wtuE c X N K - K) + wtuG cs X N K)%nat.
  assert (Hexp : ((M + 1) * (wtuNeg (snd c) * (wtuE c X N K - K) + wtuG cs X N K))%nat
                 = ((M + 1) * (wtuNeg (snd c) * (wtuE c X N K - K))
                    + (M + 1) * wtuG cs X N K)%nat)
    by (apply Nat.mul_add_distr_l).
  assert (Hx1 : ((wtuPos (snd c) * wtuE c X N K + wtuEp cs X N K)
                 + K * (wtuPos (snd c) + wtuPm cs))%nat
                = (wtuPos (snd c) * (wtuE c X N K + K)
                   + (wtuEp cs X N K + K * wtuPm cs))%nat).
  { rewrite (Nat.mul_add_distr_l (wtuPos (snd c)) (wtuE c X N K) K).
    rewrite (Nat.mul_add_distr_l K (wtuPos (snd c)) (wtuPm cs)).
    rewrite (Nat.mul_comm K (wtuPos (snd c))). lia. }
  assert (Hx2 : (K * (wtuNeg (snd c) + wtuMn cs))%nat
                = (wtuNeg (snd c) * K + K * wtuMn cs)%nat).
  { rewrite (Nat.mul_add_distr_l K (wtuNeg (snd c)) (wtuMn cs)).
    rewrite (Nat.mul_comm K (wtuNeg (snd c))). reflexivity. }
  rewrite (f_equal (rsT_qpow_nat (rsTrho M)) Hexp).
  rewrite (f_equal (rsT_qpow_nat (rsTiq X N)) Hx1).
  rewrite (f_equal (rsT_qpow_nat (rsTiq X N)) Hx2).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTrho M)
           ((M + 1) * (wtuNeg (snd c) * (wtuE c X N K - K))) ((M + 1) * wtuG cs X N K)))).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTiq X N)
           (wtuPos (snd c) * (wtuE c X N K + K)) (wtuEp cs X N K + K * wtuPm cs)))).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTiq X N)
           (wtuEp cs X N K) (K * wtuPm cs)))).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTiq X N)
           (wtuNeg (snd c) * K) (K * wtuMn cs)))).
  ring.
(* GRADE: T *)
Qed.

(* ==================== the balanced factorial majorant: the face ==================== *)

(* ---- nonnegativity of the carriers ---- *)

Lemma wtuLP_nonneg : forall (cs : list (nat * Z)) (X N K : nat),
    rsTQleT' 0 (wtuLP cs X N K).
Proof.
  intros cs X N K. induction cs as [| c cs IH].
  - apply rsT_le_imp_qleT. unfold wtuLP. cbn [fold_right]. lra.
  - change (wtuLP (c :: cs) X N K)
      with (rsT_qpow_nat (rsTFq c X N) (wtuPos (snd c) * K)
            * rsT_qpow_nat (rsT_QofN (fst c)) (wtuPos (snd c) * wtuE c X N K)
            * wtuLP cs X N K)%Q.
    apply rsT_le_imp_qleT.
    pose proof ltac:(rsTqlt ((rsTF_pos (wtuN c X N)))) as HF.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTqN_nonneg (fst c)))) as Hd.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTFq c X N) (wtuPos (snd c) * K)
                  ltac:(unfold rsTFq; lra)))) as H1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsT_QofN (fst c))
                  (wtuPos (snd c) * wtuE c X N K) ltac:(lra)))) as H2.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true IH)) as H3.
    repeat apply Qmult_le_0_compat; assumption.
(* GRADE: T *)
Qed.

Lemma wtuRP_nonneg : forall (cs : list (nat * Z)) (X N K : nat),
    rsTQleT' 0 (wtuRP cs X N K).
Proof.
  intros cs X N K. induction cs as [| c cs IH].
  - apply rsT_le_imp_qleT. unfold wtuRP. cbn [fold_right]. lra.
  - change (wtuRP (c :: cs) X N K)
      with (rsT_qpow_nat (rsTFq c X N) (wtuNeg (snd c) * K)
            * rsT_qpow_nat (rsT_QofN (fst c)) (wtuNeg (snd c) * wtuE c X N K)
            * wtuRP cs X N K)%Q.
    apply rsT_le_imp_qleT.
    pose proof ltac:(rsTqlt ((rsTF_pos (wtuN c X N)))) as HF.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTqN_nonneg (fst c)))) as Hd.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTFq c X N) (wtuNeg (snd c) * K)
                  ltac:(unfold rsTFq; lra)))) as H1.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsT_QofN (fst c))
                  (wtuNeg (snd c) * wtuE c X N K) ltac:(lra)))) as H2.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true IH)) as H3.
    repeat apply Qmult_le_0_compat; assumption.
(* GRADE: T *)
Qed.

Lemma wtuLc_nonneg : forall (M : nat) (c : nat * Z) (X N K : nat),
    (1 <= M)%nat -> (1 <= N)%nat -> rsTnatLeT N X ->
    rsTQleT' 0 (wtuLc M c X N K).
Proof.
  intros M c X N K HM HN HX. unfold wtuLc.
  pose proof ltac:(rsTqlt ((rsTF_pos (wtuN c X N)))) as HF.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTqN_nonneg (fst c)))) as Hd.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_base_M M HM))) as Hr.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_base_div X N HN (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HX)))))) as Hx.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTFq c X N) (wtuPos (snd c) * K)
                ltac:(unfold rsTFq; lra)))) as H1.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsT_QofN (fst c))
                (wtuPos (snd c) * wtuE c X N K) ltac:(lra)))) as H2.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTrho M)
                (M * (wtuPos (snd c) * (wtuE c X N K - K)))
                ltac:(unfold rsTrho; lra)))) as H3.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTiq X N)
                (wtuNeg (snd c) * wtuE c X N K) ltac:(lra)))) as H4.
  apply (rsT_prod4_nonneg _ _ _ _); assumption.
(* GRADE: T *)
Qed.

Lemma wtuRc_nonneg : forall (M : nat) (c : nat * Z) (X N K : nat),
    (1 <= M)%nat -> (1 <= N)%nat -> rsTnatLeT N X ->
    rsTQleT' 0 (wtuRc M c X N K).
Proof.
  intros M c X N K HM HN HX. unfold wtuRc.
  pose proof ltac:(rsTqlt ((rsTF_pos (wtuN c X N)))) as HF.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTqN_nonneg (fst c)))) as Hd.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_base_M M HM))) as Hr.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_base_div X N HN (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HX)))))) as Hx.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTFq c X N) (wtuNeg (snd c) * K)
                ltac:(unfold rsTFq; lra)))) as H1.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsT_QofN (fst c))
                (wtuNeg (snd c) * wtuE c X N K) ltac:(lra)))) as H2.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTrho M)
                ((M + 1) * (wtuNeg (snd c) * (wtuE c X N K - K)))
                ltac:(unfold rsTrho; lra)))) as H3.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTiq X N) (wtuNeg (snd c) * K)
                ltac:(lra)))) as H4.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTiq X N)
                (wtuPos (snd c) * (wtuE c X N K + K)) ltac:(lra)))) as H5.
  apply (rsT_prod5_nonneg _ _ _ _ _); assumption.
(* GRADE: T *)
Qed.

Lemma wtuL_nonneg : forall (M : nat) (cs : list (nat * Z)) (X N K : nat),
    (1 <= M)%nat -> (1 <= N)%nat -> rsTnatLeT N X -> rsTQleT' 0 (wtuL M cs X N K).
Proof.
  intros M cs X N K HM HN HX. unfold wtuL. apply rsT_le_imp_qleT.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_base_M M HM))) as Hr.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (wtuLP_nonneg cs X N K))) as H1.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTrho M)
                  (M * (wtuEp cs X N K - K * wtuPm cs)) ltac:(unfold rsTrho; lra)))) as H2.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_base_div X N HN (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HX)))))) as Hx.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsTpw_nonneg (rsTiq X N) (wtuEm cs X N K)
                ltac:(lra)))) as H3.
  apply Qmult_le_0_compat; [ apply Qmult_le_0_compat; assumption | assumption ].
(* GRADE: T *)
Qed.

(* ---- the per-entry inequality ---- *)

(* One list entry: its left carrier is bounded by its right carrier.  The
   numerator of x / d is read as the weight times the resolution K, and the
   entry inequality of the rational core is applied at that multiple. *)
Lemma wtu_entry : forall (M : nat) (c : nat * Z) (X N K : nat),
    (1 <= M)%nat -> (1 <= N)%nat -> (1 <= K)%nat -> (1 <= fst c)%nat ->
    ((N * fst c <= X)%nat) -> rsTnatDvdT (N * fst c) (X * K) ->
    rsTQleT' (wtuLc M c X N K) (wtuRc M c X N K).
Proof.
  intros M c X N K HM HN HK Hd HXd Hdiv.
  destruct c as [d b]. cbn [fst snd] in *.
  (* the two Set carriers, read inside the proof *)
  assert (Hgen : forall u v : nat, (Nat.eqb (v mod u) 0 = true)%nat -> Nat.divide u v).
  { intros u v E. apply Nat.eqb_eq in E. exists (v / u)%nat. destruct u as [| u'].
    - rewrite Nat.mod_0_r in E. rewrite Nat.mul_0_l. exact E.
    - pose proof (Nat.div_mod v (S u') ltac:(lia)) as Hdm.
      rewrite E in Hdm. rewrite Nat.mul_comm. lia. }
  assert (Hlt : forall n m : nat, rsTnatLtT n m -> (n < m)%nat).
  { intros n m H. unfold rsTnatLtT in H. destruct (Nat.ltb n m) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - pose proof (rsTopen_true H) as Hc.
      unfold rsT_is_true in Hc. discriminate Hc. }
  assert (Hdv : Nat.divide (N * d) (X * K)).
  { unfold rsTnatDvdT in Hdiv. apply Hgen.
    destruct (Nat.eqb ((X * K) mod (N * d)) 0) eqn:E.
    - reflexivity.
    - pose proof (rsTopen_true Hdiv) as Hc.
      unfold rsT_is_true in Hc. discriminate Hc. }
  destruct (wtu_E_bounds (d, b) X N K HN HK Hd Hdv) as [Hb1 Hb2].
  pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb Hb1))) as Hk1.
  pose proof (Hlt _ _ Hb2) as Hk2.
  pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb (wtu_E_ge (d, b) X N K HN HK Hd HXd)))) as He1.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (wtu_N_le (d, b) X N HN Hd HXd))) as Hnx.
  pose proof (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtu_E_times (d, b) X N K HN HK Hd Hdv))) as Htimes.
  assert (Hn1 : (1 <= wtuN (d, b) X N)%nat).
  { unfold wtuN. cbn [fst]. apply Nat.div_le_lower_bound.
    - intro H0. apply Nat.mul_eq_0 in H0. lia.
    - rewrite Nat.mul_1_r. exact HXd. }
  unfold wtuLc, wtuRc, rsTFq. cbn [fst snd].
  destruct b as [ | q | q].
  - (* zero weight *)
    change (wtuPos Z0) with 0%nat. change (wtuNeg Z0) with 0%nat.
    apply rsT_le_imp_qleT.
    rewrite !Nat.mul_0_l, !Nat.mul_0_r.
    rewrite !(proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_zero _))).
    lra.
  - (* positive weight: the upper entry inequality *)
    change (wtuPos (Z.pos q)) with (Pos.to_nat q)%nat.
    change (wtuNeg (Z.pos q)) with 0%nat.
    pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb (wtu_pos_nat_pos q)))) as Hp.
    apply rsT_le_imp_qleT.
    rewrite !Nat.mul_0_l, !Nat.mul_0_r.
    rewrite !(proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_zero _))).
    assert (Hk : (1 <= Pos.to_nat q * K)%nat) by nia.
    pose proof (Nat.mul_le_mono_r (wtuN (d, Z.pos q) X N * K)
                  (wtuE (d, Z.pos q) X N K) (Pos.to_nat q) Hk1) as T1.
    assert (Hnk : (wtuN (d, Z.pos q) X N * (Pos.to_nat q * K)
                   <= Pos.to_nat q * wtuE (d, Z.pos q) X N K)%nat) by nia.
    pose proof (proj1 (Nat.mul_lt_mono_pos_r (Pos.to_nat q) (wtuE (d, Z.pos q) X N K)
                  ((wtuN (d, Z.pos q) X N + 1) * K) ltac:(lia)) Hk2) as T2.
    assert (HEk : (Pos.to_nat q * wtuE (d, Z.pos q) X N K
                   < (wtuN (d, Z.pos q) X N + 1) * (Pos.to_nat q * K))%nat) by nia.
    assert (Hx : (rsTiq (Pos.to_nat q * wtuE (d, Z.pos q) X N K)
                  (Pos.to_nat q * K) * rsT_QofN d == rsTiq X N)%Q).
    { rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTiq_cancel_mul (wtuE (d, Z.pos q) X N K) K (Pos.to_nat q) ltac:(lia) HK Hp))).
      exact Htimes. }
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_entry_up M (wtuN (d, Z.pos q) X N)
               (Pos.to_nat q * K) (Pos.to_nat q * wtuE (d, Z.pos q) X N K) d
               (rsTiq X N)
               HM Hn1 Hk Hnk HEk Hd Hnx Hx))) as Hup.
    assert (Hexp : (Pos.to_nat q * wtuE (d, Z.pos q) X N K - Pos.to_nat q * K)%nat
                   = (Pos.to_nat q * (wtuE (d, Z.pos q) X N K - K))%nat)
      by (rewrite Nat.mul_sub_distr_l; reflexivity).
    rewrite Hexp in Hup.
    assert (Hadd : (Pos.to_nat q * wtuE (d, Z.pos q) X N K + Pos.to_nat q * K)%nat
                   = (Pos.to_nat q * (wtuE (d, Z.pos q) X N K + K))%nat)
      by (rewrite Nat.mul_add_distr_l; reflexivity).
    rewrite Hadd in Hup.
    set (pp := Pos.to_nat q) in *. set (ee := wtuE (d, Z.pos q) X N K) in *.
    set (FF := rsTF (wtuN (d, Z.pos q) X N)) in *. set (xx := rsTiq X N) in *.
    setoid_replace (rsT_qpow_nat FF (pp * K) * rsT_qpow_nat (rsT_QofN d) (pp * ee)
                    * rsT_qpow_nat (rsTrho M) (M * (pp * (ee - K))) * 1)
      with (rsT_qpow_nat FF (pp * K) * rsT_qpow_nat (rsTrho M) (M * (pp * (ee - K)))
            * rsT_qpow_nat (rsT_QofN d) (pp * ee)) by ring.
    setoid_replace (1 * 1 * 1 * 1 * rsT_qpow_nat xx (pp * (ee + K)))
      with (rsT_qpow_nat xx (pp * (ee + K))) by ring.
    exact Hup.
  - (* negative weight: the lower entry inequality *)
    change (wtuPos (Z.neg q)) with 0%nat.
    change (wtuNeg (Z.neg q)) with (Pos.to_nat q)%nat.
    pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb (wtu_pos_nat_pos q)))) as Hp.
    apply rsT_le_imp_qleT.
    rewrite !Nat.mul_0_l, !Nat.mul_0_r.
    rewrite !(proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_zero _))).
    assert (Hk : (1 <= Pos.to_nat q * K)%nat) by nia.
    pose proof (Nat.mul_le_mono_r (wtuN (d, Z.neg q) X N * K)
                  (wtuE (d, Z.neg q) X N K) (Pos.to_nat q) Hk1) as T1.
    assert (Hnk : (wtuN (d, Z.neg q) X N * (Pos.to_nat q * K)
                   <= Pos.to_nat q * wtuE (d, Z.neg q) X N K)%nat) by nia.
    pose proof (proj1 (Nat.mul_lt_mono_pos_r (Pos.to_nat q) (wtuE (d, Z.neg q) X N K)
                  ((wtuN (d, Z.neg q) X N + 1) * K) ltac:(lia)) Hk2) as T2.
    assert (HEk : (Pos.to_nat q * wtuE (d, Z.neg q) X N K
                   < (wtuN (d, Z.neg q) X N + 1) * (Pos.to_nat q * K))%nat) by nia.
    assert (Hx : (rsTiq (Pos.to_nat q * wtuE (d, Z.neg q) X N K)
                  (Pos.to_nat q * K) * rsT_QofN d == rsTiq X N)%Q).
    { rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTiq_cancel_mul (wtuE (d, Z.neg q) X N K) K (Pos.to_nat q) ltac:(lia) HK Hp))).
      exact Htimes. }
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (rsT_entry_dn M (wtuN (d, Z.neg q) X N)
               (Pos.to_nat q * K) (Pos.to_nat q * wtuE (d, Z.neg q) X N K) d
               (rsTiq X N)
               HM Hn1 Hk Hnk HEk Hd Hnx Hx))) as Hdn.
    assert (Hexp : (Pos.to_nat q * wtuE (d, Z.neg q) X N K - Pos.to_nat q * K)%nat
                   = (Pos.to_nat q * (wtuE (d, Z.neg q) X N K - K))%nat)
      by (rewrite Nat.mul_sub_distr_l; reflexivity).
    rewrite Hexp in Hdn.
    set (pp := Pos.to_nat q) in *. set (ee := wtuE (d, Z.neg q) X N K) in *.
    set (FF := rsTF (wtuN (d, Z.neg q) X N)) in *. set (xx := rsTiq X N) in *.
    setoid_replace (1 * 1 * 1 * rsT_qpow_nat xx (pp * ee))
      with (rsT_qpow_nat xx (pp * ee)) by ring.
    setoid_replace (rsT_qpow_nat FF (pp * K) * rsT_qpow_nat (rsT_QofN d) (pp * ee)
                    * rsT_qpow_nat (rsTrho M) ((M + 1) * (pp * (ee - K)))
                    * rsT_qpow_nat xx (pp * K) * 1)
      with (rsT_qpow_nat FF (pp * K) * rsT_qpow_nat (rsTrho M) ((M + 1) * (pp * (ee - K)))
            * rsT_qpow_nat (rsT_QofN d) (pp * ee) * rsT_qpow_nat xx (pp * K)) by ring.
    exact Hdn.
(* GRADE: T *)
Qed.

(* ---- the empty list ---- *)

Lemma wtuL_nil : forall (M : nat) (X N K : nat), rsTQeqT' (wtuL M nil X N K) 1.
Proof.
  intros M X N K. apply rsT_qeqT_of.
  unfold wtuL, wtuLP, wtuEp, wtuPm, wtuEm. cbn [fold_right].
  rewrite !Nat.mul_0_r.
  rewrite !(proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_zero _))).
  ring.
(* GRADE: M *)
Qed.

Lemma wtuR_nil : forall (M : nat) (X N K : nat), rsTQeqT' (wtuR M nil X N K) 1.
Proof.
  intros M X N K. apply rsT_qeqT_of.
  unfold wtuR, wtuRP, wtuEp, wtuPm, wtuMn, wtuG. cbn [fold_right].
  rewrite !Nat.mul_0_r. rewrite !Nat.add_0_l.
  rewrite !(proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_zero _))).
  ring.
(* GRADE: M *)
Qed.

(* ---- the raw inequality over the list ---- *)

(* Every entry is bounded; the bounds multiply over the list. *)
Lemma wtu_raw : forall (M : nat) (cs : list (nat * Z)) (X N K : nat),
    (1 <= M)%nat -> (1 <= N)%nat -> rsTnatLeT N X -> (1 <= K)%nat ->
    (forall c, In c cs ->
       prod (rsTnatLeT 1 (fst c))
         (prod (rsTnatLeT (N * fst c) X) (rsTnatDvdT (N * fst c) (X * K)))) ->
    rsTQleT' (wtuL M cs X N K) (wtuR M cs X N K).
Proof.
  intros M cs X N K HM HN HX HK H.
  induction cs as [| c cs IH].
  - apply rsT_le_imp_qleT.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtuL_nil M X N K))).
    rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtuR_nil M X N K))).
    lra.
  - destruct (H c (or_introl eq_refl)) as [Hc1 [Hc2 Hc3]].
    pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb Hc1))) as Hd.
    pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb Hc2))) as HXd.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (wtu_entry M c X N K HM HN HK Hd HXd Hc3))) as He.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (IH
                  ltac:(intros c' Hc'; exact (H c' (or_intror Hc')))))) as HI.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (wtuL_nonneg M cs X N K HM HN HX))) as HLn.
    pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (wtuRc_nonneg M c X N K HM HN HX))) as HRcn.
    pose proof (wtu_E_ge c X N K HN HK Hd HXd) as HKe.
    pose proof (wtu_inv cs X N K HN HK
                  ltac:(intros c' Hc'; destruct (H c' (or_intror Hc')) as [A [B C]];
                        split; [ exact (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb A)))
                                | exact (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb B))) ])) as Hinv.
    apply rsT_le_imp_qleT.
    rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtuR_cons M c cs X N K))).
    rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (wtuL_cons M c cs X N K
              (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HKe))) (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb Hinv)))))).
    apply (Qle_trans _ (wtuRc M c X N K * wtuL M cs X N K)).
    + exact (Qmult_le_compat_r _ _ (wtuL M cs X N K) He HLn).
    + setoid_replace (wtuRc M c X N K * wtuL M cs X N K)
        with (wtuL M cs X N K * wtuRc M c X N K) by ring.
      setoid_replace (wtuRc M c X N K * wtuR M cs X N K)
        with (wtuR M cs X N K * wtuRc M c X N K) by ring.
      exact (Qmult_le_compat_r _ _ (wtuRc M c X N K) HI HRcn).
(* GRADE: T *)
Qed.

(* ---- the roster face ---- *)

(* The balanced factorial majorant.  Read in logarithms, the left side is
   the sum over the list of the weighted Chebyshev bounds of T (x / d), the
   right side is the linear majorant with slope x, the signed weight and
   the absolute weight times log x.  Balance cancels x raised to the common
   part of the two sides. *)
Theorem weighted_T_upper : forall (M : nat) (cs : list (nat * Z)) (X N K : nat),
    rsTnatLeT 1 M -> rsTnatLeT 1 N -> rsTnatLeT N X -> rsTnatLeT 1 K ->
    (forall c, In c cs ->
       prod (rsTnatLeT 1 (fst c))
         (prod (rsTnatLeT (N * fst c) X) (rsTnatDvdT (N * fst c) (X * K)))) ->
    rsTnatEqT (wtuEp cs X N K) (wtuEm cs X N K) ->
    rsTQleT' (wtuLP cs X N K
              * rsT_qpow_nat (rsTrho M) (M * (wtuEp cs X N K - K * wtuPm cs)))
             (wtuRP cs X N K
              * rsT_qpow_nat (rsTiq X N) (K * (wtuPm cs + wtuMn cs))
              * rsT_qpow_nat (rsTrho M) ((M + 1) * wtuG cs X N K)).
Proof.
  intros M cs X N K HM HN HX HK Hc Hbal.
  apply rsT_le_imp_qleT.
  pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HN))) as HNl.
  pose proof (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HX))) as HXl.
  pose proof (proj1 (Nat.eqb_eq _ _) (rsTopen_true (rsTnatEqT_eqb Hbal))) as Hbal'.
  pose proof (proj1 (Qle_bool_iff _ _) (rsTopen_true (wtu_raw M cs X N K (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HM)))
                (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HN))) HX (proj1 (Nat.leb_le _ _) (rsTopen_true (rsTnatLeT_leb HK))) Hc))) as Hraw.
  unfold wtuL, wtuR in Hraw.
  pose proof ltac:(rsTqlt ((rsTiq_pos X N ltac:(lia) HNl))) as Hx0.
  pose proof ltac:(rsTqlt ((rsTpw_pos (rsTiq X N) (wtuEp cs X N K) Hx0))) as Hxp.
  rewrite <- Hbal' in Hraw.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTiq X N) (wtuEp cs X N K) (K * wtuPm cs)))) in Hraw.
  rewrite (f_equal (rsT_qpow_nat (rsTiq X N)) (Nat.mul_add_distr_l K (wtuPm cs) (wtuMn cs))).
  rewrite (proj1 (Qeq_bool_iff _ _) (rsTopen_true (rsTpw_add (rsTiq X N) (K * wtuPm cs) (K * wtuMn cs)))).
  set (Pm := wtuPm cs) in *. set (Mn := wtuMn cs) in *.
  set (xx := rsTiq X N) in *. set (Ep := wtuEp cs X N K) in *.
  apply (proj1 (Qmult_le_r _ _ (rsT_qpow_nat xx Ep) ltac:(lra))).
  setoid_replace (wtuRP cs X N K * (rsT_qpow_nat xx (K * Pm) * rsT_qpow_nat xx (K * Mn))
                  * rsT_qpow_nat (rsTrho M) ((M + 1) * wtuG cs X N K) * rsT_qpow_nat xx Ep)
    with (wtuRP cs X N K * rsT_qpow_nat (rsTrho M) ((M + 1) * wtuG cs X N K)
          * (rsT_qpow_nat xx Ep * rsT_qpow_nat xx (K * Pm)) * rsT_qpow_nat xx (K * Mn)) by ring.
  exact Hraw.
(* GRADE: T *)
Qed.

(* ---- the weight sums ---- *)

(* The sum of the positive and the negative parts of the weights is the
   sum of the absolute values. *)
Lemma wtu_abs_split : forall cs : list (nat * Z),
    rsTZeqT (Z.of_nat (wtuPm cs) + Z.of_nat (wtuMn cs)) (weightAbsSum cs).
Proof.
  intros cs. induction cs as [| c cs IH].
  - apply rsT_zidT_of. reflexivity.
  - change (wtuPm (c :: cs)) with (wtuPos (snd c) + wtuPm cs)%nat.
    change (wtuMn (c :: cs)) with (wtuNeg (snd c) + wtuMn cs)%nat.
    change (weightAbsSum (c :: cs)) with (Z.abs (snd c) + weightAbsSum cs)%Z.
    pose proof (proj1 (Z.eqb_eq _ _) (rsTopen_true IH)) as IH'.
    apply rsT_zidT_of.
    assert (Hent : forall b : Z, (Z.of_nat (wtuPos b) + Z.of_nat (wtuNeg b) = Z.abs b)%Z).
    { intro b. unfold wtuPos, wtuNeg. lia. }
    specialize (Hent (snd c)). lia.
(* GRADE: T *)
Qed.

(* The difference of the positive and the negative parts of the weights is
   the signed sum. *)
Lemma wtu_sign_split : forall cs : list (nat * Z),
    rsTZeqT (Z.of_nat (wtuPm cs) - Z.of_nat (wtuMn cs)) (weightSum cs).
Proof.
  intros cs. induction cs as [| c cs IH].
  - apply rsT_zidT_of. reflexivity.
  - change (wtuPm (c :: cs)) with (wtuPos (snd c) + wtuPm cs)%nat.
    change (wtuMn (c :: cs)) with (wtuNeg (snd c) + wtuMn cs)%nat.
    change (weightSum (c :: cs)) with (snd c + weightSum cs)%Z.
    pose proof (proj1 (Z.eqb_eq _ _) (rsTopen_true IH)) as IH'.
    apply rsT_zidT_of.
    assert (Hent : forall b : Z, (Z.of_nat (wtuPos b) - Z.of_nat (wtuNeg b) = b)%Z).
    { intro b. unfold wtuPos, wtuNeg. lia. }
    specialize (Hent (snd c)). lia.
(* GRADE: T *)
Qed.

Close Scope Q_scope.
