(* ============================================================
   Module. LW0PiIrrational
   Mission. A constructive proof that pi is irrational (the Niven route):
      for every rational q, an explicit witness that pi and q are apart.
      The route algebraizes the Niven integral argument: polynomial
      differential algebra over Q[t], trigonometric endpoint values at
      pi, positivity of sine on (0, pi), the endpoint functional and
      antiderivative construction, integrality of the endpoint functional
      value, the lower-bound witness, and the irrationality assembly.
   Dependencies. S01_BaseRing (NatLe, the Set-level product And/Or),
      S02_CauchyComplete (Real, the real_eq/real_lt ordered-ring core,
      QltT/QleT', real_const), S03_QExp (q_pow, q_fact),
      S07_RealSetoidExpLog (real_lt_plus_translate, real_opp_lt_compat),
      S08_RealMainlineDPO (real_opp_opp), S09_EntropyReal
      (real_mult_opp_one_l), S10_KVQuantTrig (cauchy_real_sin,
      cauchy_real_cos, real_pi_geom, real_pi_geom_between, real_metric,
      real_mult_proj, cos_pi_half_proj), S12_B5RecycleSF
      (b5p_sin_pi_geom_zero, b5p_cos_pi_geom_neg_one), UpReqPadeTailPos
      (qtr_mult_eq_compat_l), UpReqAltSumPos (the altsum alternating-sum
      engine), UpReqBanachAdd (the bpa_binom binomial-coefficient face),
      UpReqIrrationalCriterion (the lic_metric_proj metric projection);
      Stdlib QArith, Setoid, Morphisms, Arith (fact of Arith.Factorial),
      ZArith, Lia, Lqa.
   References. I. Niven, A simple proof that pi is irrational, Bull. Amer.
      Math. Soc. 53 (1947), 509. No counterpart in the Coq standard library.
   Constructivity. Every statement is carried at the Set level; zero
      axioms, zero admissions, zero classical logic; the main statement
      supports Separate Extraction.
   Build. coqc -q -Q ConstructiveWorld_vo "" LW0PiIrrational.v
   ============================================================ *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S12_B5RecycleSF.
Require Import UpReqPadeTailPos.
Require Import UpReqAltSumPos.
Require Import UpReqIrrationalCriterion.
Require Import UpReqBanachAdd.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround.
From Stdlib Require Import Arith.Arith Arith.Factorial ZArith.ZArith Lia Lqa.
From Stdlib Require Import Setoid Morphisms.
Import Datatypes.

(* ================= Section 1: polynomial differential algebra over Q ================= *)

(* A polynomial is its coefficient list, constant term first. *)
Definition QPoly := list Q.

(* Coefficientwise addition, padding the shorter list with zeros. *)
Fixpoint qpoly_add (p q : QPoly) : QPoly :=
  match p with
  | nil => q
  | cons a p' =>
      match q with
      | nil => p
      | cons b q' => cons (a + b) (qpoly_add p' q')
      end
  end.

(* Scalar multiplication by a rational number. *)
Fixpoint qpoly_scalar (a : Q) (p : QPoly) : QPoly :=
  match p with
  | nil => nil
  | cons b p' => cons (a * b) (qpoly_scalar a p')
  end.

(* Multiplication, using (a + t * P) * Q = a * Q + t * (P * Q). *)
Fixpoint qpoly_mul (p q : QPoly) : QPoly :=
  match p with
  | nil => nil
  | cons a p' =>
      qpoly_add (qpoly_scalar a q) (cons 0 (qpoly_mul p' q))
  end.

(* Evaluation at x, by Horner recursion on the coefficient list. *)
Fixpoint qpoly_eval (p : QPoly) (x : Q) : Q :=
  match p with
  | nil => 0
  | cons a p' => a + x * qpoly_eval p' x
  end.

(* Nontriviality test: does any coefficient differ from zero? *)
Fixpoint qpoly_is_nonzero (p : QPoly) : bool :=
  match p with
  | nil => false
  | cons a p' => negb (Qeq_bool a 0) || qpoly_is_nonzero p'
  end.

(* Degree: the index of the highest nonzero coefficient.  The zero          *)
(* polynomial has degree 0 by convention.                                   *)
Fixpoint qpoly_degree (p : QPoly) : nat :=
  match p with
  | nil => 0
  | cons a p' => if qpoly_is_nonzero p' then S (qpoly_degree p') else 0
  end.

(* Formal derivative: the coefficient of t^i becomes i * a_i, so            *)
(* d/dt (a + t * P) = P + t * P'  (the derivative of a constant is the      *)
(* one-element zero list).                                                  *)
Fixpoint qpoly_deriv (p : QPoly) : QPoly :=
  match p with
  | nil => nil
  | cons a p' => qpoly_add p' (cons 0 (qpoly_deriv p'))
  end.

(* Helper for the substitution t |-> c * t: cc is the running power c^i,    *)
(* so the coefficient of t^i becomes a_i * cc. *)
Fixpoint qpoly_comp_aux (c cc : Q) (p : QPoly) : QPoly :=
  match p with
  | nil => nil
  | cons a p' => cons (a * cc) (qpoly_comp_aux c (cc * c) p')
  end.

(* The substitution t |-> c * t, coefficientwise: a_i becomes a_i * c^i. *)
Definition qpoly_comp_scale (c : Q) (p : QPoly) : QPoly :=
  qpoly_comp_aux c 1 p.

(* The n-th formal derivative. *)
Fixpoint qpoly_deriv_iter (n : nat) (p : QPoly) : QPoly :=
  match n with
  | 0 % nat => p
  | S m => qpoly_deriv (qpoly_deriv_iter m p)
  end.

(* ------------------------------------------------------------------ *)
(* Evaluation identities.                                             *)
(* ------------------------------------------------------------------ *)

Lemma qpoly_add_r_nil : forall p : QPoly, qpoly_add p nil = p.
Proof.
  induction p as [|a p IH]; simpl.
  - reflexivity.
  - reflexivity.
Qed.

Lemma qpoly_eval_add : forall p q x,
  qpoly_eval (qpoly_add p q) x == qpoly_eval p x + qpoly_eval q x.
Proof.
  induction p as [|a p IH]; intros q x; simpl.
  - ring.
  - destruct q as [|b q]; simpl.
    + ring.
    + rewrite (IH q x); ring.
Qed.

Lemma qpoly_eval_scalar : forall a p x,
  qpoly_eval (qpoly_scalar a p) x == a * qpoly_eval p x.
Proof.
  intros a p x; induction p as [|b p IH]; simpl.
  - ring.
  - rewrite IH; ring.
Qed.

(* The derivative of a nonempty list, evaluated pointwise: this is the    *)
(* identity P' = P + t * P' written for P = a + t * rest.                 *)
Lemma qpoly_eval_deriv_cons : forall a p x,
  qpoly_eval (qpoly_deriv (cons a p)) x ==
  qpoly_eval p x + x * qpoly_eval (qpoly_deriv p) x.
Proof.
  intros a p x.
  change (qpoly_deriv (cons a p))
    with (qpoly_add p (cons 0 (qpoly_deriv p))).
  rewrite (qpoly_eval_add p (cons 0 (qpoly_deriv p)) x).
  change (qpoly_eval (cons 0 (qpoly_deriv p)) x)
    with (0 + x * qpoly_eval (qpoly_deriv p) x).
  ring.
Qed.

(* Differentiation is additive, pointwise. *)
Lemma qpoly_eval_deriv_add : forall p q x,
  qpoly_eval (qpoly_deriv (qpoly_add p q)) x ==
  qpoly_eval (qpoly_add (qpoly_deriv p) (qpoly_deriv q)) x.
Proof.
  induction p as [|a p IH]; intros q x.
  - simpl; ring.
  - destruct q as [|b q].
    + change (qpoly_deriv nil) with (@nil Q).
      rewrite (qpoly_add_r_nil (qpoly_deriv (cons a p))).
      rewrite (qpoly_add_r_nil (cons a p)).
      ring.
    + replace (qpoly_add (cons a p) (cons b q))
        with (cons (a + b) (qpoly_add p q)) by reflexivity.
      change (qpoly_deriv (cons (a + b) (qpoly_add p q)))
        with (qpoly_add (qpoly_add p q)
                (cons 0 (qpoly_deriv (qpoly_add p q)))).
      rewrite (qpoly_eval_add (qpoly_add p q)
                 (cons 0 (qpoly_deriv (qpoly_add p q))) x).
      change (qpoly_eval (cons 0 (qpoly_deriv (qpoly_add p q))) x)
        with (0 + x * qpoly_eval (qpoly_deriv (qpoly_add p q)) x).
      rewrite (IH q x).
      rewrite (qpoly_eval_add p q x).
      rewrite (qpoly_eval_add (qpoly_deriv p) (qpoly_deriv q) x).
      rewrite (qpoly_eval_add (qpoly_deriv (cons a p))
                 (qpoly_deriv (cons b q)) x).
      rewrite (qpoly_eval_deriv_cons a p x).
      rewrite (qpoly_eval_deriv_cons b q x).
      ring.
Qed.

(* Differentiation commutes with scalar multiplication, pointwise. *)
Lemma qpoly_eval_deriv_scalar : forall a p x,
  qpoly_eval (qpoly_deriv (qpoly_scalar a p)) x ==
  qpoly_eval (qpoly_scalar a (qpoly_deriv p)) x.
Proof.
  intros a p x; induction p as [|b p IH].
  - simpl; ring.
  - change (qpoly_scalar a (cons b p)) with (cons (a * b) (qpoly_scalar a p)).
    change (qpoly_deriv (cons (a * b) (qpoly_scalar a p)))
      with (qpoly_add (qpoly_scalar a p)
              (cons 0 (qpoly_deriv (qpoly_scalar a p)))).
    rewrite (qpoly_eval_add (qpoly_scalar a p)
               (cons 0 (qpoly_deriv (qpoly_scalar a p))) x).
    change (qpoly_eval (cons 0 (qpoly_deriv (qpoly_scalar a p))) x)
      with (0 + x * qpoly_eval (qpoly_deriv (qpoly_scalar a p)) x).
    rewrite IH.
    rewrite (qpoly_eval_scalar a p x).
    rewrite (qpoly_eval_scalar a (qpoly_deriv p) x).
    rewrite (qpoly_eval_scalar a (qpoly_deriv (cons b p)) x).
    rewrite (qpoly_eval_deriv_cons b p x).
    change (qpoly_eval (cons b p) x) with (b + x * qpoly_eval p x).
    ring.
Qed.

(* Evaluation is multiplicative. *)
Lemma qpoly_eval_mul : forall p q x,
  qpoly_eval (qpoly_mul p q) x == qpoly_eval p x * qpoly_eval q x.
Proof.
  induction p as [|a p IH]; intros q x.
  - simpl; ring.
  - replace (qpoly_mul (cons a p) q)
      with (qpoly_add (qpoly_scalar a q) (cons 0 (qpoly_mul p q)))
        by reflexivity.
    rewrite (qpoly_eval_add (qpoly_scalar a q) (cons 0 (qpoly_mul p q)) x).
    rewrite (qpoly_eval_scalar a q x).
    change (qpoly_eval (cons 0 (qpoly_mul p q)) x)
      with (0 + x * qpoly_eval (qpoly_mul p q) x).
    rewrite (IH q x).
    change (qpoly_eval (cons a p) x) with (a + x * qpoly_eval p x).
    ring.
Qed.

(* The product rule, stated pointwise:                                     *)
(* (p * q)' evaluated at x equals (p' * q + p * q') evaluated at x.        *)
Lemma qpoly_deriv_mul : forall p q x,
  qpoly_eval (qpoly_deriv (qpoly_mul p q)) x ==
  qpoly_eval
    (qpoly_add (qpoly_mul (qpoly_deriv p) q) (qpoly_mul p (qpoly_deriv q))) x.
Proof.
  induction p as [|a p IH]; intros q x.
  - simpl; ring.
  - replace (qpoly_mul (cons a p) q)
      with (qpoly_add (qpoly_scalar a q) (cons 0 (qpoly_mul p q)))
        by reflexivity.
    rewrite (qpoly_eval_deriv_add (qpoly_scalar a q)
               (cons 0 (qpoly_mul p q)) x).
    rewrite (qpoly_eval_add (qpoly_deriv (qpoly_scalar a q))
               (qpoly_deriv (cons 0 (qpoly_mul p q))) x).
    rewrite (qpoly_eval_deriv_scalar a q x).
    rewrite (qpoly_eval_scalar a (qpoly_deriv q) x).
    rewrite (qpoly_eval_deriv_cons 0 (qpoly_mul p q) x).
    rewrite (IH q x).
    rewrite (qpoly_eval_mul p q x).
    rewrite (qpoly_eval_add (qpoly_mul (qpoly_deriv p) q)
               (qpoly_mul p (qpoly_deriv q)) x).
    rewrite (qpoly_eval_mul (qpoly_deriv p) q x).
    rewrite (qpoly_eval_mul p (qpoly_deriv q) x).
    rewrite (qpoly_eval_add (qpoly_mul (qpoly_deriv (cons a p)) q)
               (qpoly_mul (cons a p) (qpoly_deriv q)) x).
    rewrite (qpoly_eval_mul (qpoly_deriv (cons a p)) q x).
    rewrite (qpoly_eval_mul (cons a p) (qpoly_deriv q) x).
    rewrite (qpoly_eval_deriv_cons a p x).
    change (qpoly_eval (cons a p) x) with (a + x * qpoly_eval p x).
    ring.
Qed.

(* ------------------------------------------------------------------ *)
(* The substitution t |-> c * t and its chain rule.                   *)
(* ------------------------------------------------------------------ *)

Lemma qpoly_comp_aux_eval : forall p c cc x,
  qpoly_eval (qpoly_comp_aux c cc p) x == cc * qpoly_eval p (c * x).
Proof.
  intros p c; induction p as [|a p IH]; intros cc x.
  - simpl; ring.
  - change (qpoly_comp_aux c cc (cons a p))
      with (cons (a * cc) (qpoly_comp_aux c (cc * c) p)).
    change (qpoly_eval (cons (a * cc) (qpoly_comp_aux c (cc * c) p)) x)
      with (a * cc + x * qpoly_eval (qpoly_comp_aux c (cc * c) p) x).
    change (qpoly_eval (cons a p) (c * x))
      with (a + (c * x) * qpoly_eval p (c * x)).
    rewrite (IH (cc * c) x).
    ring.
Qed.

Lemma qpoly_comp_aux_deriv_eval : forall p c cc x,
  qpoly_eval (qpoly_deriv (qpoly_comp_aux c cc p)) x ==
  cc * c * qpoly_eval (qpoly_deriv p) (c * x).
Proof.
  intros p c; induction p as [|a p IH]; intros cc x.
  - simpl; ring.
  - change (qpoly_comp_aux c cc (cons a p))
      with (cons (a * cc) (qpoly_comp_aux c (cc * c) p)).
    change (qpoly_deriv (cons (a * cc) (qpoly_comp_aux c (cc * c) p)))
      with (qpoly_add (qpoly_comp_aux c (cc * c) p)
              (cons 0 (qpoly_deriv (qpoly_comp_aux c (cc * c) p)))).
    rewrite (qpoly_eval_add (qpoly_comp_aux c (cc * c) p)
               (cons 0 (qpoly_deriv (qpoly_comp_aux c (cc * c) p))) x).
    change (qpoly_eval (cons 0 (qpoly_deriv (qpoly_comp_aux c (cc * c) p))) x)
      with (0 + x * qpoly_eval (qpoly_deriv (qpoly_comp_aux c (cc * c) p)) x).
    rewrite (qpoly_comp_aux_eval p c (cc * c) x).
    rewrite (IH (cc * c) x).
    rewrite (qpoly_eval_deriv_cons a p (c * x)).
    change (qpoly_eval (cons a p) (c * x))
      with (a + (c * x) * qpoly_eval p (c * x)).
    ring.
Qed.

(* The chain rule for the substitution t |-> c * t, stated pointwise:      *)
(* d/dt P(c*t) evaluated at x equals c * P' evaluated at c*x.              *)
Lemma qpoly_deriv_comp_scale : forall p c x,
  qpoly_eval (qpoly_deriv (qpoly_comp_scale c p)) x ==
  c * qpoly_eval (qpoly_deriv p) (c * x).
Proof.
  intros p c x; destruct p as [|a [|b p]].
  - unfold qpoly_comp_scale; simpl; ring.
  - unfold qpoly_comp_scale; simpl; ring.
  - unfold qpoly_comp_scale.
    change (qpoly_comp_aux c 1 (cons a (cons b p)))
      with (cons (a * 1)
                (cons (b * (1 * c)) (qpoly_comp_aux c (1 * c * c) p))).
    change (qpoly_deriv
              (cons (a * 1)
                 (cons (b * (1 * c)) (qpoly_comp_aux c (1 * c * c) p))))
      with (qpoly_add
              (cons (b * (1 * c)) (qpoly_comp_aux c (1 * c * c) p))
              (cons 0 (qpoly_deriv
                         (cons (b * (1 * c))
                            (qpoly_comp_aux c (1 * c * c) p))))).
    rewrite (qpoly_eval_add
               (cons (b * (1 * c)) (qpoly_comp_aux c (1 * c * c) p))
               (cons 0 (qpoly_deriv
                          (cons (b * (1 * c))
                             (qpoly_comp_aux c (1 * c * c) p)))) x).
    change (qpoly_eval
              (cons (b * (1 * c)) (qpoly_comp_aux c (1 * c * c) p)) x)
      with (b * (1 * c)
              + x * qpoly_eval (qpoly_comp_aux c (1 * c * c) p) x).
    change (qpoly_eval
              (cons 0
                 (qpoly_deriv
                    (cons (b * (1 * c)) (qpoly_comp_aux c (1 * c * c) p)))) x)
      with (0 + x * qpoly_eval
                       (qpoly_deriv
                          (cons (b * (1 * c))
                             (qpoly_comp_aux c (1 * c * c) p))) x).
    rewrite (qpoly_eval_deriv_cons (b * (1 * c))
               (qpoly_comp_aux c (1 * c * c) p) x).
    rewrite (qpoly_comp_aux_eval p c (1 * c * c) x).
    rewrite (qpoly_comp_aux_deriv_eval p c (1 * c * c) x).
    rewrite (qpoly_eval_deriv_cons a (cons b p) (c * x)).
    rewrite (qpoly_eval_deriv_cons b p (c * x)).
    change (qpoly_eval (cons b p) (c * x))
      with (b + (c * x) * qpoly_eval p (c * x)).
    ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Iterated derivatives: recursion identities.                        *)
(* ------------------------------------------------------------------ *)

(* One step of the recursion defining iterated derivatives. *)
Lemma qpoly_deriv_iter_succ : forall n p,
  qpoly_deriv_iter (S n) p = qpoly_deriv (qpoly_deriv_iter n p).
Proof.
  reflexivity.
Qed.

(* Iterated derivatives may be taken in any order:                         *)
(* the (n+1)-st derivative equals the n-th derivative of the derivative.   *)
Lemma qpoly_deriv_iter_commute : forall n p,
  qpoly_deriv_iter (S n) p = qpoly_deriv_iter n (qpoly_deriv p).
Proof.
  induction n as [|n IH]; intros p.
  - reflexivity.
  - change (qpoly_deriv_iter (S (S n)) p)
      with (qpoly_deriv (qpoly_deriv_iter (S n) p)).
    rewrite (IH p).
    reflexivity.
Qed.

(* ---------- Factorial growth and the domination engine ---------- *)

(* ---------- Order-preserving support pieces at the Q level ---------- *)

(* The rational image of a natural number (same shape as the q_fact step coefficient, so definitional reduction applies). *)
Definition lw0_q_of_nat (n : nat) : Q := (Z.of_nat n # 1)%Q.

(* The rational image of a natural number is nonnegative. *)
Lemma lw0_q_of_nat_nonneg : forall n : nat, QleT' 0 (lw0_q_of_nat n).
Proof.
  intro n. apply Qle_to_QleT'.
  unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
Qed.

(* The rational image of a successor is at least 1. *)
Lemma lw0_q_of_nat_ge_one : forall n : nat, QleT' 1 (lw0_q_of_nat (Datatypes.S n)).
Proof.
  intro n. apply Qle_to_QleT'.
  unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
Qed.

(* Monotonicity of the rational image under successor. *)
Lemma lw0_q_of_nat_le_succ : forall n : nat,
  QleT' (lw0_q_of_nat n) (lw0_q_of_nat (Datatypes.S n)).
Proof.
  intro n. apply Qle_to_QleT'.
  unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
Qed.

(* Monotonicity of the rational image under addition: the image of a does not exceed that of a + b. *)
Lemma lw0_q_of_nat_le_add : forall a b : nat,
  QleT' (lw0_q_of_nat a) (lw0_q_of_nat (a + b)%nat).
Proof.
  intros a b. apply Qle_to_QleT'.
  unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
Qed.

(* Monotonicity of powers in the base: 0 <= x <= y implies x^n <= y^n. *)
Lemma lw0_q_pow_mono_base : forall (x y : Q) (n : nat),
  QleT' 0 x -> QleT' x y -> QleT' (q_pow x n) (q_pow y n).
Proof.
  intros x y n H0 Hxy. apply Qle_to_QleT'.
  induction n as [| n IH].
  - apply Qle_refl.
  - cbn [q_pow].
    apply (Qle_trans _ (x * q_pow y n)%Q).
    + rewrite (Qmult_comm x (q_pow x n)), (Qmult_comm x (q_pow y n)).
      apply Qmult_le_compat_r.
      * exact IH.
      * exact (QleT'_to_Qle _ _ H0).
    + apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ Hxy).
      * exact (QleT'_to_Qle _ _ (q_pow_nonneg y n (qleT'_trans 0 x y H0 Hxy))).
Qed.

(* Successor enlargement of powers: x >= 1 implies x^n <= x^(n+1). *)
Lemma lw0_q_pow_le_succ_pow : forall (x : Q) (n : nat),
  QleT' 1 x -> QleT' (q_pow x n) (q_pow x (Datatypes.S n)).
Proof.
  intros x n Hx. apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (q_pow_succ x n)).
  apply (Qle_trans _ (1 * q_pow x n)%Q).
  - rewrite (Qmult_comm 1 (q_pow x n)), Qmult_1_r. apply Qle_refl.
  - apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Hx).
    + exact (QleT'_to_Qle _ _ (q_pow_nonneg x n (qleT'_trans 0%Q 1%Q x Qle_0_1 Hx))).
Qed.

(* ---------- Factor-table splits of factorials and the half-base power lower bound ---------- *)

(* Step equation of the factorial: q_fact (n+1) == (n+1)·q_fact n (the coefficient is definitionally equal to lw0_q_of_nat). *)
Lemma lw0_q_fact_step : forall k : nat,
  q_fact (Datatypes.S k) == lw0_q_of_nat (Datatypes.S k) * q_fact k.
Proof. intro k. reflexivity. Qed.

(* The factorial is at least 1. *)
Lemma lw0_q_fact_ge_one : forall k : nat, QleT' 1 (q_fact k).
Proof.
  intro k. apply Qle_to_QleT'.
  induction k as [| k IH].
  - apply Qle_refl.
  - rewrite lw0_q_fact_step.
    apply Qmult_le_1_compat.
    + exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one k)).
    + exact IH.
Qed.

(* Two-step equation of the factorial: q_fact (n+2) == (n+2)·(n+1)·q_fact n. *)
Lemma lw0_q_fact_step2 : forall k : nat,
  q_fact (Datatypes.S (Datatypes.S k)) ==
  lw0_q_of_nat (Datatypes.S (Datatypes.S k)) * lw0_q_of_nat (Datatypes.S k) * q_fact k.
Proof.
  intro k.
  transitivity (lw0_q_of_nat (Datatypes.S (Datatypes.S k)) *
                (lw0_q_of_nat (Datatypes.S k) * q_fact k))%Q.
  - reflexivity.
  - ring.
Qed.

(* Factor-table tail segment: (a+1)·(a+2)···(a+k), the induction structure of the genuine construction. *)
Fixpoint lw0_fact_range (a k : nat) : Q :=
  match k with
  | 0%nat => 1%Q
  | Datatypes.S j => lw0_q_of_nat (a + Datatypes.S j) * lw0_fact_range a j
  end.

(* Factor-table split: q_fact (a+k) == q_fact a·(a+1)···(a+k). *)
Lemma lw0_q_fact_split : forall a k : nat,
  q_fact (a + k)%nat == q_fact a * lw0_fact_range a k.
Proof.
  intros a k. induction k as [| k IH].
  - rewrite Nat.add_0_r, Qmult_1_r. reflexivity.
  - cbn [lw0_fact_range].
    replace (a + Datatypes.S k)%nat with (Datatypes.S (a + k))%nat by lia.
    rewrite lw0_q_fact_step, IH. ring.
Qed.

(* Power lower bound for the tail factors: (a+1)^k <= (a+1)·(a+2)···(a+k), by factor-by-factor comparison. *)
Lemma lw0_fact_range_ge_pow : forall a k : nat,
  QleT' (q_pow (lw0_q_of_nat (Datatypes.S a)) k) (lw0_fact_range a k).
Proof.
  intros a k. induction k as [| k IH].
  - apply qleT'_refl.
  - apply Qle_to_QleT'.
    cbn [lw0_fact_range q_pow].
    apply (Qle_trans _ (lw0_q_of_nat (Datatypes.S a) * lw0_fact_range a k)%Q).
    + rewrite (Qmult_comm (lw0_q_of_nat (Datatypes.S a))
                          (q_pow (lw0_q_of_nat (Datatypes.S a)) k)),
              (Qmult_comm (lw0_q_of_nat (Datatypes.S a)) (lw0_fact_range a k)).
      apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ IH).
      * apply QleT'_to_Qle. apply lw0_q_of_nat_nonneg.
    + apply Qmult_le_compat_r.
      * unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
      * apply (Qle_trans 0%Q (q_pow (lw0_q_of_nat (Datatypes.S a)) k)
                           (lw0_fact_range a k)).
        -- exact (QleT'_to_Qle _ _ (q_pow_nonneg (lw0_q_of_nat (Datatypes.S a)) k
             (lw0_q_of_nat_nonneg (Datatypes.S a)))).
        -- exact (QleT'_to_Qle _ _ IH).
Qed.

(** Doubled lower bound of the half-base power: for every natural m, m^m <= (2m)!. Mathematical
    content: the tail segment (m+1)···(2m) of the factor table 1·2···(2m) has m factors, each at least
    m+1 >= m. Proof strategy: split the factorial down to the tail segment, compare the tail
    factor-by-factor against (m+1)^m, then multiply back the head segment. *)
Lemma lw0_pow_half_le_fact_double : forall m : nat,
  QleT' (q_pow (lw0_q_of_nat m) m) (q_fact (2 * m)%nat).
Proof.
  intro m.
  apply (qleT'_trans (q_pow (lw0_q_of_nat m) m) (q_pow (lw0_q_of_nat (Datatypes.S m)) m)).
  - exact (lw0_q_pow_mono_base (lw0_q_of_nat m) (lw0_q_of_nat (Datatypes.S m)) m
      (lw0_q_of_nat_nonneg m) (lw0_q_of_nat_le_succ m)).
  - apply (qleT'_trans (q_pow (lw0_q_of_nat (Datatypes.S m)) m) (lw0_fact_range m m)).
    + exact (lw0_fact_range_ge_pow m m).
    + replace (2 * m)%nat with (m + m)%nat by lia.
      apply Qle_to_QleT'.
      rewrite lw0_q_fact_split.
      apply (Qle_trans _ (1 * lw0_fact_range m m)%Q).
      * rewrite (Qmult_comm 1 (lw0_fact_range m m)), Qmult_1_r. apply Qle_refl.
      * apply Qmult_le_compat_r.
        -- exact (QleT'_to_Qle _ _ (lw0_q_fact_ge_one m)).
        -- apply (Qle_trans 0%Q (q_pow (lw0_q_of_nat (Datatypes.S m)) m)
                             (lw0_fact_range m m)).
           ++ exact (QleT'_to_Qle _ _ (q_pow_nonneg (lw0_q_of_nat (Datatypes.S m)) m
                (lw0_q_of_nat_nonneg (Datatypes.S m)))).
           ++ exact (QleT'_to_Qle _ _ (lw0_fact_range_ge_pow m m)).
Qed.

(** Half-base power lower bound for the factorial: for every natural n, (n/2)^(n/2) <= n!, where
    the halving is Nat.div2. Mathematical content: the factors of the factor table of n from n/2 on are
    each at least n/2. Proof strategy: case on the boolean value of Nat.odd via the parity equations of
    Nat.div2_odd; the even case reduces to the doubled lower bound, the odd case multiplies in the last
    factor. *)
Theorem lw0_fact_lower_growth : forall n : nat,
  QleT' (q_pow (lw0_q_of_nat (Nat.div2 n)) (Nat.div2 n)) (q_fact n).
Proof.
  intro n.
  pose proof (Nat.div2_odd n) as Hd.
  destruct (Nat.odd n) eqn:Hodd.
  - (* Case n odd: n = 2·(n/2)+1. *)
    cbn [Nat.b2n] in Hd |- *.
    set (m := Nat.div2 n) in *.
    rewrite Hd.
    apply (qleT'_trans (q_pow (lw0_q_of_nat m) m) (q_fact (2 * m))).
    + exact (lw0_pow_half_le_fact_double m).
    + replace (2 * m + 1)%nat with (Datatypes.S (2 * m))%nat by lia.
      apply Qle_to_QleT'.
      rewrite lw0_q_fact_step.
      apply (Qle_trans _ (1 * q_fact (2 * m))%Q).
      * rewrite (Qmult_comm 1 (q_fact (2 * m))), Qmult_1_r. apply Qle_refl.
      * apply Qmult_le_compat_r.
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one (2 * m))).
        -- apply (Qlt_le_weak 0). exact (QltT_to_Qlt _ _ (q_fact_pos (2 * m)%nat)).
  - (* Case n even: n = 2·(n/2). *)
    cbn [Nat.b2n] in Hd |- *. rewrite Nat.add_0_r in Hd.
    set (m := Nat.div2 n) in *.
    rewrite Hd.
    exact (lw0_pow_half_le_fact_double m).
Qed.

(* ---------- Factorial domination of the powers of rational upper bounds for pi ---------- *)

(* Two-step advance lemma: if 1 <= c <= the rational image of n+1 and c^n <= n!, then
   c^(n+2) <= (n+2)!. Follows from c^(n+2) = c·(c·c^n) and (n+2)! = (n+2)·(n+1)·n! by factor-wise
   comparison. *)
Lemma lw0_q_pow_fact_step2 : forall (c : Q) (n : nat),
  QleT' 1 c ->
  QleT' c (lw0_q_of_nat (Datatypes.S n)) ->
  QleT' (q_pow c n) (q_fact n) ->
  QleT' (q_pow c (Datatypes.S (Datatypes.S n)))
        (q_fact (Datatypes.S (Datatypes.S n))).
Proof.
  intros c n H1c Hcn IH. apply Qle_to_QleT'.
  rewrite lw0_q_fact_step2,
          (qeqT_imp_qeq _ _ (q_pow_succ c (Datatypes.S n))),
          (qeqT_imp_qeq _ _ (q_pow_succ c n)).
  rewrite <- (Qmult_assoc (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                          (lw0_q_of_nat (Datatypes.S n)) (q_fact n))%Q.
  assert (H0c : Qle 0 c).
  { apply (Qle_trans 0%Q 1%Q c).
    - unfold Qle. cbn [Qnum Qden]. lia.
    - exact (QleT'_to_Qle _ _ H1c). }
  assert (H0P : Qle 0 (q_pow c n)) by (exact (QleT'_to_Qle _ _ (q_pow_nonneg c n (Qle_to_QleT' 0 c H0c)))).
  assert (HcP : Qle (c * q_pow c n)
                    (lw0_q_of_nat (Datatypes.S n) * q_fact n)).
  { apply (Qle_trans _ (lw0_q_of_nat (Datatypes.S n) * q_pow c n)).
    - apply Qmult_le_compat_r.
      + exact (QleT'_to_Qle _ _ Hcn).
      + exact H0P.
    - rewrite (Qmult_comm (lw0_q_of_nat (Datatypes.S n)) (q_pow c n)),
              (Qmult_comm (lw0_q_of_nat (Datatypes.S n)) (q_fact n)).
      apply Qmult_le_compat_r.
      + exact (QleT'_to_Qle _ _ IH).
      + exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg (Datatypes.S n))). }
  assert (H0cP : Qle 0 (c * q_pow c n))
    by (apply Qmult_le_0_compat; assumption).
  assert (H0BF : Qle 0 (lw0_q_of_nat (Datatypes.S n) * q_fact n)).
  { apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg (Datatypes.S n))).
    - apply (Qlt_le_weak 0). exact (QltT_to_Qlt _ _ (q_fact_pos n)). }
  assert (HBA : Qle (lw0_q_of_nat (Datatypes.S n))
                    (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))).
  { replace (Datatypes.S (Datatypes.S n))%nat with (Datatypes.S n + 1)%nat by lia.
    exact (QleT'_to_Qle _ _ (lw0_q_of_nat_le_add (Datatypes.S n) 1)). }
  apply (Qle_trans _ (lw0_q_of_nat (Datatypes.S n) * (c * q_pow c n))%Q).
  - apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Hcn).
    + exact H0cP.
  - apply (Qle_trans _ (lw0_q_of_nat (Datatypes.S n) *
                        (lw0_q_of_nat (Datatypes.S n) * q_fact n))%Q).
    + rewrite (Qmult_comm (lw0_q_of_nat (Datatypes.S n)) (c * q_pow c n)),
              (Qmult_comm (lw0_q_of_nat (Datatypes.S n))
                          (lw0_q_of_nat (Datatypes.S n) * q_fact n)).
      apply Qmult_le_compat_r.
      * exact HcP.
      * exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg (Datatypes.S n))).
    + apply Qmult_le_compat_r.
      * exact HBA.
      * exact H0BF.
Qed.

(** Factorial domination of the powers of rational upper bounds for pi (even family): for every
    natural k, (10/3)^(22+2k) <= (22+2k)!. Mathematical content: combining the in-library estimate
    pi < 10/3 (real_pi_leibniz_lt_ten_thirds of S10_KVQuantTrig), for every even n >= 22 the n-th power
    of the upper bound 10/3 of pi is at most n!. Proof strategy: the base case is closed by a numerical
    decision, the inductive step by the two-step advance lemma. *)
Theorem lw0_pi_bound_dominated_even : forall k : nat,
  QleT' (q_pow (10 # 3) (22 + 2 * k)%nat) (q_fact (22 + 2 * k)%nat).
Proof.
  intro k.
  induction k as [| k IH].
  - (* Base case k = 0, i.e. n = 22: numerical decision. *)
    vm_compute. reflexivity.
  - (* Inductive step: from k to S k, i.e. from n to n+2. *)
    replace (22 + 2 * Datatypes.S k)%nat
      with (Datatypes.S (Datatypes.S (22 + 2 * k)))%nat by lia.
    apply (lw0_q_pow_fact_step2 (10 # 3)%Q (22 + 2 * k)%nat).
    + vm_compute. reflexivity.
    + replace (Datatypes.S (22 + 2 * k)) with (23 + 2 * k)%nat by lia.
      apply (qleT'_trans (10 # 3)%Q (lw0_q_of_nat 23)).
      * vm_compute. reflexivity.
      * apply lw0_q_of_nat_le_add.
    + exact IH.
Qed.

(** Factorial domination of the powers of rational upper bounds for pi (odd family): for every
    natural k, (10/3)^(23+2k) <= (23+2k)!. Conjoined with the even family this covers all n >= 22.
    Proof strategy as in the even family: a numerical base case, the two-step advance in the induction. *)
Theorem lw0_pi_bound_dominated_odd : forall k : nat,
  QleT' (q_pow (10 # 3) (23 + 2 * k)%nat) (q_fact (23 + 2 * k)%nat).
Proof.
  intro k.
  induction k as [| k IH].
  - (* Base case k = 0, i.e. n = 23: numerical decision. *)
    vm_compute. reflexivity.
  - (* Inductive step: from k to S k, i.e. from n to n+2. *)
    replace (23 + 2 * Datatypes.S k)%nat
      with (Datatypes.S (Datatypes.S (23 + 2 * k)))%nat by lia.
    apply (lw0_q_pow_fact_step2 (10 # 3)%Q (23 + 2 * k)%nat).
    + vm_compute. reflexivity.
    + replace (Datatypes.S (23 + 2 * k)) with (24 + 2 * k)%nat by lia.
      apply (qleT'_trans (10 # 3)%Q (lw0_q_of_nat 24)).
      * vm_compute. reflexivity.
      * apply lw0_q_of_nat_le_add.
    + exact IH.
Qed.

(* Interface adapter shell: the contract name qpoly for the actual product QPoly; statement faces written uniformly across the file. *)
Notation qpoly := QPoly.

(* ================= Section 2: trigonometric endpoint values at pi ================= *)

(* ---- Representation bridge: real_opp real_one == real_const (-1) (a pointwise identity at the Q level) ---- *)
Lemma lw0_real_opp_one_const : real_eq (real_opp real_one) (real_const (-1)%Q).
Proof.
  apply real_eq_of_zero_diff.
  intro n. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_one n)).
  assert (Ho : projT1 real_one n == 1) by (cbn [projT1]; reflexivity).
  rewrite Ho.
  cbn [projT1 real_const].
  ring.
Qed.

(* ---- Main statement one: cos(pi) == -1 ----
   b5p_cos_pi_geom_neg_one gives cos(pi) == real_opp real_one;
   converted to the real_const (-1) representation via lw0_real_opp_one_const. *)
Lemma pi_geom_cos_pi_neg_one :
  real_eq (cauchy_real_cos real_pi_geom) (real_const (-1)%Q).
Proof.
  apply (real_eq_trans
    (cauchy_real_cos real_pi_geom)
    (real_opp real_one)
    (real_const (-1)%Q)).
  - exact b5p_cos_pi_geom_neg_one.
  - exact lw0_real_opp_one_const.
Qed.

(* ---- Main statement two: sin(pi) == 0 ----
   Literally identical to the statement face of b5p_sin_pi_geom_zero; cited directly. *)
Lemma pi_geom_sin_pi_zero :
  real_eq (cauchy_real_sin real_pi_geom) real_zero.
Proof.
  exact b5p_sin_pi_geom_zero.
Qed.

(* ---- Set-level product packaging: the And certificate of the two endpoint values ---- *)
Lemma pi_geom_trig_values :
  And (real_eq (cauchy_real_sin real_pi_geom) real_zero)
      (real_eq (cauchy_real_cos real_pi_geom) (real_const (-1)%Q)).
Proof.
  exact (pi_geom_sin_pi_zero, pi_geom_cos_pi_neg_one).
Qed.

(* ================= Section 3: positivity of sine on the interval (0, pi) ================= *)

(* ---- Two-sided congruence of real_eq under real_plus ----
   Pointwise triangle inequality: |(A+B)-(A'+B')| <= |A-A'| + |B-B'|, relaxed by the half amount
   eps/2. *)

Lemma lw0_sin_plus_eq_compat : forall a a' b b' : Real,
  real_eq a a' -> real_eq b b' ->
  real_eq (real_plus a b) (real_plus a' b').
Proof.
  intros a a' b b' Ha Hb eps Heps.
  assert (Hh : QltT 0 (eps * (1 # 2))%Q).
  { apply Qlt_to_QltT.
    assert (Hlt : (0 < eps)%Q) by (apply QltT_to_Qlt; exact Heps).
    assert (Hc : (0 < (1 # 2))%Q) by (unfold Qlt; reflexivity).
    assert (Hm : (0 * (1 # 2) < eps * (1 # 2))%Q)
      by (apply (proj2 (Qmult_lt_r 0 eps (1 # 2) Hc)); exact Hlt).
    assert (Hcz : ((0 * (1 # 2)) == 0)%Q) by ring.
    setoid_rewrite Hcz in Hm.
    exact Hm. }
  destruct (Ha (eps * (1 # 2))%Q Hh) as [N1 HN1].
  destruct (Hb (eps * (1 # 2))%Q Hh) as [N2 HN2].
  destruct a as [u Hu]. destruct a' as [u' Hu'].
  destruct b as [v Hv]. destruct b' as [v' Hv'].
  exists (Nat.max N1 N2). intros n Hn.
  assert (Hn1 : NatLe N1 n).
  { apply NatLe_lift. apply Nat.le_trans with (Nat.max N1 N2).
    - apply Nat.le_max_l.
    - apply NatLe_drop. exact Hn. }
  assert (Hn2 : NatLe N2 n).
  { apply NatLe_lift. apply Nat.le_trans with (Nat.max N1 N2).
    - apply Nat.le_max_r.
    - apply NatLe_drop. exact Hn. }
  specialize (HN1 n Hn1). specialize (HN2 n Hn2).
  change (QltT (Qabs ((u n + v n) - (u' n + v' n))) eps).
  apply Qlt_to_QltT.
  assert (H1 : Qlt (Qabs (u n - u' n)) (eps * (1 # 2)))
    by (apply QltT_to_Qlt; exact HN1).
  assert (H2 : Qlt (Qabs (v n - v' n)) (eps * (1 # 2)))
    by (apply QltT_to_Qlt; exact HN2).
  assert (Hrw : (((u n + v n) - (u' n + v' n))
               == ((u n - u' n) + (v n - v' n)))%Q) by ring.
  setoid_rewrite Hrw.
  apply (Qle_lt_trans _ (Qabs (u n - u' n) + Qabs (v n - v' n))%Q _).
  - apply Qabs_triangle.
  - assert (Hs : Qlt (Qabs (u n - u' n) + Qabs (v n - v' n))
                     ((eps * (1 # 2)) + (eps * (1 # 2))))
      by (apply Qplus_lt_compat; [exact H1 | exact H2]).
    assert (Hrw2 : (((eps * (1 # 2)) + (eps * (1 # 2))) == eps)%Q) by ring.
    setoid_rewrite Hrw2 in Hs.
    exact Hs.
Qed.

(* ---- Definitional arithmetic of constant differences: a + (-b) equals a - b pointwise ---- *)

Lemma lw0_sin_const_plus_opp_const : forall a b : Q,
  real_eq (real_plus (real_const a) (real_opp (real_const b)))
          (real_const (a - b)).
Proof.
  intros a b. apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_const a) (real_opp (real_const b)) n)),
          (qeqT_imp_qeq _ _ (real_opp_proj (real_const b) n)),
          (qeqT_imp_qeq _ _ (real_const_proj a n)),
          (qeqT_imp_qeq _ _ (real_const_proj b n)),
          (qeqT_imp_qeq _ _ (real_const_proj (a - b) n)).
  ring.
Qed.

(* ---- 10/3 - 4/3 == 2: constant bridge (used by the right side of the gap dichotomy) ---- *)

Lemma lw0_sin_ten_thirds_bridge :
  real_eq (real_plus (real_const (10 / 3)) (real_opp (real_const (4 / 3))))
          (real_const 2).
Proof.
  apply real_eq_of_zero_diff. intro n.
  vm_compute. reflexivity.
Qed.

(* ---- From t < pi_geom construct 0 < pi_geom - t ----
   Route: real_lt_plus_translate gives (-t) + t < (-t) + pi_geom; the left side equals zero via
   real_plus_opp, the right side is reordered via real_plus_comm. *)

Lemma lw0_sin_zero_lt_pi_minus : forall X : Real,
  real_lt X real_pi_geom ->
  real_lt real_zero (real_plus real_pi_geom (real_opp X)).
Proof.
  intros X Hp.
  apply (real_eq_lt_lt real_zero
    (real_plus (real_opp X) X)
    (real_plus real_pi_geom (real_opp X))).
  - apply (real_eq_trans real_zero
      (real_plus X (real_opp X)) (real_plus (real_opp X) X)).
    + apply (real_eq_sym _ _ (real_plus_opp X)).
    + apply real_plus_comm.
  - apply (real_lt_eq_lt
      (real_plus (real_opp X) X)
      (real_plus (real_opp X) real_pi_geom)
      (real_plus real_pi_geom (real_opp X))).
    + apply (real_lt_plus_translate (real_opp X) X real_pi_geom Hp).
    + apply real_plus_comm.
Qed.

(* ---- From 4/3 < t and pi_geom < 10/3 construct pi_geom - t < 2 ---- *)

Lemma lw0_sin_pi_minus_lt_two : forall X : Real,
  real_lt (real_const (4 / 3)) X ->
  real_lt (real_plus real_pi_geom (real_opp X)) (real_const 2).
Proof.
  intros X H43.
  apply (real_lt_eq_lt
    (real_plus real_pi_geom (real_opp X))
    (real_plus (real_const (10 / 3)) (real_opp (real_const (4 / 3))))
    (real_const 2)).
  - apply (real_lt_plus_compat real_pi_geom (real_const (10 / 3))
             (real_opp X) (real_opp (real_const (4 / 3)))).
    + apply real_pi_geom_lt_ten_thirds.
    + apply (real_opp_lt_compat (real_const (4 / 3)) X H43).
  - apply lw0_sin_ten_thirds_bridge.
Qed.

(* ---- Gap dichotomy: every real number falls under X < 2 or under 4/3 < X ----
   The Cauchy tail is sealed at precision 1/12; t_N is trisected against 5/3 by Qcompare;
   5/3 is the midpoint of 4/3 and 2, leaving a real gap of 1/4 on both sides. *)

Lemma lw0_gap_dichotomy : forall X : Real,
  Or (real_lt X (real_const 2)) (real_lt (real_const (4 / 3)) X).
Proof.
  intros X. destruct X as [u Hu].
  assert (Hpos12 : QltT 0 (1 # 12)%Q) by (apply Qlt_to_QltT; unfold Qlt; reflexivity).
  assert (Hpos6 : QltT 0 (1 # 6)%Q) by (apply Qlt_to_QltT; unfold Qlt; reflexivity).
  assert (Hc43 : ((4 / 3) == (4 # 3))%Q) by (vm_compute; reflexivity).
  destruct (Hu (1 # 12)%Q Hpos12) as [N HN].
  assert (HNN : NatLe N N) by (apply NatLe_lift, Nat.le_refl).
  destruct ((u N ?= (5 # 3))%Q) eqn:Hcmp.
  - (* Case u N = 5/3: u m lies in (5/3 - 1/12, 5/3 + 1/12); both sides are reachable; take the right side *)
    right. exists (1 # 6)%Q. split.
    + exact Hpos6.
    + exists N. intros m Hm.
      specialize (HN m N Hm HNN).
      change (projT1 (real_const (4 / 3)) m) with ((4 / 3)%Q).
      change (projT1 (existT (fun u0 : Qseq => cauchy u0) u Hu) m) with (u m).
      apply Qlt_to_QltT.
      assert (Habs : Qlt (Qabs (u m - u N)) (1 # 12))
        by (apply QltT_to_Qlt; exact HN).
      assert (Hq12 : Qlt 0 (1 # 12)) by (apply QltT_to_Qlt; exact Hpos12).
      assert (Hlow : Qlt (- (1 # 12)) (u m - u N))
        by (apply QltT_to_Qlt; exact (q_abs_gt_neg (u m - u N) (1 # 12)%Q Hpos12 HN)).
      assert (Hum : Qlt (u N + (- (1 # 12))) (u m)).
      { assert (H1 : Qlt ((- (1 # 12)) + u N) ((u m - u N) + u N))
          by (apply (proj2 (Qplus_lt_l _ _ _)); exact Hlow).
        assert (Hr1 : (((- (1 # 12)) + u N) == (u N + (- (1 # 12))))%Q) by ring.
        setoid_rewrite Hr1 in H1.
        assert (Hr2 : (((u m - u N) + u N) == u m)%Q) by ring.
        setoid_rewrite Hr2 in H1.
        exact H1. }
      assert (Hge : Qle ((5 # 3)) (u N)).
      { destruct (Qlt_le_dec (u N) (5 # 3)) as [Hc' | Hc'].
        - exfalso.
          assert (Hcc : (u N ?= 5 # 3)%Q = Lt)
            by (exact (proj1 (Qlt_alt (u N) (5 # 3)) Hc')).
          rewrite Hcmp in Hcc. discriminate Hcc.
        - exact Hc'. }
      assert (Hlelt : forall a0 b0 c0 d0 : Q,
        Qle a0 b0 -> Qlt (b0 + c0) d0 -> Qlt (a0 + c0) d0).
      { intros a0 b0 c0 d0 Hab Hbc.
        destruct (Qlt_le_dec a0 b0) as [Hl | Hl'].
        - apply (Qlt_trans _ (b0 + c0)).
          + apply (proj2 (Qplus_lt_l _ _ _)). exact Hl.
          + exact Hbc.
        - assert (Heqab : a0 == b0) by (apply Qle_antisym; [exact Hab | exact Hl']).
          assert (Hrc : ((a0 + c0) == (b0 + c0))%Q)
            by (rewrite Heqab; ring).
          setoid_rewrite Hrc.
          exact Hbc. }
      assert (Hge2 : Qlt ((5 # 3) + (- (1 # 12))) (u m))
        by (apply (Hlelt (5 # 3) (u N) (- (1 # 12)) (u m) Hge Hum)).
      assert (Hlit : Qlt ((4 # 3) + (1 # 6)) ((5 # 3) + (- (1 # 12))))
        by (unfold Qlt; reflexivity).
      assert (Hfin : Qlt ((4 # 3) + (1 # 6) + (- (4 # 3)))
                          (u m + (- (4 # 3))))
        by (apply (proj2 (Qplus_lt_l _ _ _));
            apply (Qlt_trans _ ((5 # 3) + (- (1 # 12))));
            [exact Hlit | exact Hge2]).
      assert (Hr3 : (((4 # 3) + (1 # 6) + (- (4 # 3))) == (1 # 6))%Q) by ring.
      setoid_rewrite Hr3 in Hfin.
      assert (Hr4 : ((u m + (- (4 # 3))) == (u m - (4 # 3)))%Q) by ring.
      setoid_rewrite Hr4 in Hfin.
      setoid_rewrite Hc43.
      exact Hfin.
  - (* Case u N < 5/3: take the left side X < 2 *)
    left. exists (1 # 6)%Q. split.
    + exact Hpos6.
    + exists N. intros m Hm.
      specialize (HN m N Hm HNN).
      change (projT1 (real_const 2) m) with 2%Q.
      change (projT1 (existT (fun u0 : Qseq => cauchy u0) u Hu) m) with (u m).
      apply Qlt_to_QltT.
      assert (Habs : Qlt (Qabs (u m - u N)) (1 # 12))
        by (apply QltT_to_Qlt; exact HN).
      (* Upper side: for d < 0 the bound d < 1/12 is direct; for d >= 0 substitute |d| == d literally *)
      assert (Hub : Qlt (u m - u N) (1 # 12)).
      { destruct (Qlt_le_dec (u m - u N) 0) as [Hnegd | Hnond].
        - apply (Qlt_le_trans _ 0 _).
          + exact Hnegd.
          + apply Qlt_le_weak. apply QltT_to_Qlt. exact Hpos12.
        - assert (Habsd : Qabs (u m - u N) == (u m - u N))
            by (apply Qabs_pos; exact Hnond).
          rewrite Habsd in Habs. exact Habs. }
      assert (Hum : Qlt (u m) (u N + (1 # 12))).
      { assert (H1 : Qlt ((u m - u N) + u N) ((1 # 12) + u N))
          by (apply (proj2 (Qplus_lt_l _ _ _)); exact Hub).
        assert (Hr1 : (((u m - u N) + u N) == u m)%Q) by ring.
        setoid_rewrite Hr1 in H1.
        assert (Hr2 : (((1 # 12) + u N) == (u N + (1 # 12)))%Q) by ring.
        setoid_rewrite Hr2 in H1.
        exact H1. }
      assert (HltN : Qlt (u N) ((5 # 3))) by (unfold Qlt; exact Hcmp).
      assert (Hlit : Qlt ((5 # 3) + (1 # 12)) (2 - (1 # 6)))
        by (unfold Qlt; reflexivity).
      assert (Hum2 : Qlt (u m) ((5 # 3) + (1 # 12))).
      { assert (H1' : Qlt (u N + (1 # 12)) ((5 # 3) + (1 # 12)))
          by (apply (proj2 (Qplus_lt_l _ _ _)); exact HltN).
        apply (Qlt_trans _ (u N + (1 # 12))).
        - exact Hum.
        - exact H1'. }
      assert (Hfin : Qlt (u m + (1 # 6)) (2 - (1 # 6) + (1 # 6)))
        by (apply (proj2 (Qplus_lt_l _ _ _));
            apply (Qlt_trans _ ((5 # 3) + (1 # 12)));
            [exact Hum2 | exact Hlit]).
      assert (Hr3 : ((2 - (1 # 6) + (1 # 6)) == 2)%Q) by ring.
      setoid_rewrite Hr3 in Hfin.
      assert (Hfin2 : Qlt ((1 # 6) + u m) ((2 - u m) + u m)).
      { assert (Hr4 : (((2 - u m) + u m) == 2)%Q) by ring.
        setoid_rewrite Hr4.
        assert (Hr5 : (((1 # 6) + u m) == (u m + (1 # 6)))%Q) by ring.
        setoid_rewrite Hr5.
        exact Hfin. }
      exact (proj1 (Qplus_lt_l _ _ _) Hfin2).
  - (* Case u N > 5/3: take the right side 4/3 < X *)
    right. exists (1 # 6)%Q. split.
    + exact Hpos6.
    + exists N. intros m Hm.
      specialize (HN m N Hm HNN).
      change (projT1 (real_const (4 / 3)) m) with ((4 / 3)%Q).
      change (projT1 (existT (fun u0 : Qseq => cauchy u0) u Hu) m) with (u m).
      apply Qlt_to_QltT.
      assert (Habs : Qlt (Qabs (u m - u N)) (1 # 12))
        by (apply QltT_to_Qlt; exact HN).
      assert (Hq12 : Qlt 0 (1 # 12)) by (apply QltT_to_Qlt; exact Hpos12).
      assert (Hlow : Qlt (- (1 # 12)) (u m - u N))
        by (apply QltT_to_Qlt; exact (q_abs_gt_neg (u m - u N) (1 # 12)%Q Hpos12 HN)).
      assert (Hum : Qlt (u N + (- (1 # 12))) (u m)).
      { assert (H1 : Qlt ((- (1 # 12)) + u N) ((u m - u N) + u N))
          by (apply (proj2 (Qplus_lt_l _ _ _)); exact Hlow).
        assert (Hr1 : (((- (1 # 12)) + u N) == (u N + (- (1 # 12))))%Q) by ring.
        setoid_rewrite Hr1 in H1.
        assert (Hr2 : (((u m - u N) + u N) == u m)%Q) by ring.
        setoid_rewrite Hr2 in H1.
        exact H1. }
      assert (Hge : Qle ((5 # 3)) (u N)).
      { destruct (Qlt_le_dec (u N) (5 # 3)) as [Hc' | Hc'].
        - exfalso.
          assert (Hcc : (u N ?= 5 # 3)%Q = Lt)
            by (exact (proj1 (Qlt_alt _ _) Hc')).
          congruence.
        - exact Hc'. }
      assert (Hlelt : forall a0 b0 c0 d0 : Q,
        Qle a0 b0 -> Qlt (b0 + c0) d0 -> Qlt (a0 + c0) d0).
      { intros a0 b0 c0 d0 Hab Hbc.
        destruct (Qlt_le_dec a0 b0) as [Hl | Hl'].
        - apply (Qlt_trans _ (b0 + c0)).
          + apply (proj2 (Qplus_lt_l _ _ _)). exact Hl.
          + exact Hbc.
        - assert (Heqab : a0 == b0) by (apply Qle_antisym; [exact Hab | exact Hl']).
          assert (Hrc : ((a0 + c0) == (b0 + c0))%Q)
            by (rewrite Heqab; ring).
          setoid_rewrite Hrc.
          exact Hbc. }
      assert (Hge2 : Qlt ((5 # 3) + (- (1 # 12))) (u m))
        by (apply (Hlelt (5 # 3) (u N) (- (1 # 12)) (u m) Hge Hum)).
      assert (Hlit : Qlt ((4 # 3) + (1 # 6)) ((5 # 3) + (- (1 # 12))))
        by (unfold Qlt; reflexivity).
      assert (Hfin : Qlt ((4 # 3) + (1 # 6) + (- (4 # 3)))
                          (u m + (- (4 # 3))))
        by (apply (proj2 (Qplus_lt_l _ _ _));
            apply (Qlt_trans _ ((5 # 3) + (- (1 # 12))));
            [exact Hlit | exact Hge2]).
      assert (Hr3 : (((4 # 3) + (1 # 6) + (- (4 # 3))) == (1 # 6))%Q) by ring.
      setoid_rewrite Hr3 in Hfin.
      assert (Hr4 : ((u m + (- (4 # 3))) == (u m - (4 # 3)))%Q) by ring.
      setoid_rewrite Hr4 in Hfin.
      setoid_rewrite Hc43.
      exact Hfin.
Qed.

(* ---- reflection: sin X == sin(pi_geom - X) ----
   One instantiation of the angle-addition formula: sin(pi + (-X)) = sin(pi)cos(-X) + cos(pi)sin(-X).
   Substituting the endpoint values sin(pi) = 0 and cos(pi) = -1 leaves
   0·cos(-X) + (-1)·sin(-X) == 0 + (-1)·(-sin X) == sin X. *)

Lemma lw0_sin_reflection : forall X : Real,
  real_eq (cauchy_real_sin X)
          (cauchy_real_sin (real_plus real_pi_geom (real_opp X))).
Proof.
  intros X. apply real_eq_sym.
  apply (real_eq_trans
    (cauchy_real_sin (real_plus real_pi_geom (real_opp X)))
    (real_plus (real_mult (cauchy_real_sin real_pi_geom)
                           (cauchy_real_cos (real_opp X)))
               (real_mult (cauchy_real_cos real_pi_geom)
                          (cauchy_real_sin (real_opp X))))
    (cauchy_real_sin X)).
  - apply rs_add_sin.
  - apply (real_eq_trans
      (real_plus (real_mult (cauchy_real_sin real_pi_geom)
                             (cauchy_real_cos (real_opp X)))
                 (real_mult (cauchy_real_cos real_pi_geom)
                            (cauchy_real_sin (real_opp X))))
      (real_plus real_zero (cauchy_real_sin X))
      (cauchy_real_sin X)).
    + apply lw0_sin_plus_eq_compat.
      * (* sin(pi)·cos(-X) == 0·cos(-X) == 0 *)
        apply (real_eq_trans
          (real_mult (cauchy_real_sin real_pi_geom)
                     (cauchy_real_cos (real_opp X)))
          (real_mult real_zero (cauchy_real_cos (real_opp X)))
          real_zero).
        -- apply (qtr_mult_eq_compat_l (cauchy_real_sin real_pi_geom)
                    real_zero (cauchy_real_cos (real_opp X))
                    b5p_sin_pi_geom_zero).
        -- apply (real_eq_trans
             (real_mult real_zero (cauchy_real_cos (real_opp X)))
             (real_mult (cauchy_real_cos (real_opp X)) real_zero)
             real_zero).
           ++ apply real_mult_comm.
           ++ apply real_mult_zero.
      * (* cos(pi)·sin(-X) == (-sin X)·(-1) == sin X *)
        apply (real_eq_trans
          (real_mult (cauchy_real_cos real_pi_geom)
                     (cauchy_real_sin (real_opp X)))
          (real_mult (real_opp (cauchy_real_sin X)) (real_opp real_one))
          (cauchy_real_sin X)).
        -- apply (real_eq_trans
             (real_mult (cauchy_real_cos real_pi_geom)
                        (cauchy_real_sin (real_opp X)))
             (real_mult (real_opp real_one) (cauchy_real_sin (real_opp X)))
             (real_mult (real_opp (cauchy_real_sin X)) (real_opp real_one))).
           ++ apply (qtr_mult_eq_compat_l (cauchy_real_cos real_pi_geom)
                       (real_opp real_one) (cauchy_real_sin (real_opp X))
                       b5p_cos_pi_geom_neg_one).
           ++ apply (real_eq_trans
                (real_mult (real_opp real_one) (cauchy_real_sin (real_opp X)))
                (real_mult (cauchy_real_sin (real_opp X)) (real_opp real_one))
                (real_mult (real_opp (cauchy_real_sin X)) (real_opp real_one))).
              ** apply real_mult_comm.
              ** apply (qtr_mult_eq_compat_l (cauchy_real_sin (real_opp X))
                          (real_opp (cauchy_real_sin X)) (real_opp real_one)
                          (real_sin_opp X)).
        -- (* (-sin X)·(-1) == sin X: the double negation cancels; assembled in two steps from the in-library
   multiplication-by-negation lemmas *)
           apply (real_eq_trans
             (real_mult (real_opp (cauchy_real_sin X)) (real_opp real_one))
             (real_opp (real_opp (cauchy_real_sin X)))
             (cauchy_real_sin X)).
           ++ apply real_mult_opp_one_l.
           ++ apply real_opp_opp.
    + apply (real_eq_trans
        (real_plus real_zero (cauchy_real_sin X))
        (real_plus (cauchy_real_sin X) real_zero)
        (cauchy_real_sin X)).
      * apply real_plus_comm.
      * apply real_plus_zero.
Qed.

(* ---- Main statement: sin is pointwise positive inside (0, pi_geom) ----
   Gap dichotomy: the branch X < 2 is supplied directly by the in-library positivity on (0,2);
   the branch 4/3 < X: pi_geom - X < 10/3 - 4/3 = 2 and pi_geom - X > 0, and reflection
   transports positivity from sin(pi_geom - X) back to sin X. *)

Lemma lw0_sin_pos_pi : forall X : Real,
  real_lt real_zero X -> real_lt X real_pi_geom ->
  real_lt real_zero (cauchy_real_sin X).
Proof.
  intros X H0 Hp.
  destruct (lw0_gap_dichotomy X) as [H2 | H43].
  - exact (real_sin_pos_lt_two X H0 H2).
  - assert (HY : real_lt real_zero
                   (cauchy_real_sin (real_plus real_pi_geom (real_opp X)))).
    { apply (real_sin_pos_lt_two (real_plus real_pi_geom (real_opp X))).
      - apply lw0_sin_zero_lt_pi_minus. exact Hp.
      - apply lw0_sin_pi_minus_lt_two. exact H43. }
    exact (real_lt_eq_lt real_zero
            (cauchy_real_sin (real_plus real_pi_geom (real_opp X)))
            (cauchy_real_sin X)
            HY (real_eq_sym _ _ (lw0_sin_reflection X))).
Qed.

(* ---------- Positivity, upper bound and factorial domination of the W sequence (stock for the [1, 2] lower bound) ---------- *)


(* ---------- Small pieces about rationals and naturals ---------- *)
(* Deduplication of identical objects under different names (option 1): the four names
   lw0_q_of_nat / lw0_q_of_nat_nonneg / lw0_q_fact_step / lw0_q_pow_mono directly reuse the in-library
   pieces of LW0FactGrowth and are not rebuilt here; the three genuinely new statements kept here,
   lw0_q_of_nat_succ / lw0_q_of_nat_add / lw0_q_of_nat_le_mono, are recorded in the statement
   correspondence table. *)

Lemma lw0_q_of_nat_le_mono : forall a b : nat, (a <= b)%nat -> QleT' (lw0_q_of_nat a) (lw0_q_of_nat b).
Proof. intros a b H. apply Qle_to_QleT'. unfold lw0_q_of_nat, Qle. simpl. lia. Qed.

Lemma lw0_q_of_nat_succ : forall k : nat, lw0_q_of_nat (Datatypes.S k) == lw0_q_of_nat k + 1.
Proof.
  intro k. unfold lw0_q_of_nat, Qeq. cbn [Qnum Qden Qplus]. lia.
Qed.

Lemma lw0_q_of_nat_add : forall a b : nat,
  lw0_q_of_nat (a + b)%nat == lw0_q_of_nat a + lw0_q_of_nat b.
Proof.
  intros a b. unfold lw0_q_of_nat, Qeq. cbn [Qnum Qden Qplus]. lia.
Qed.

Lemma lw0_q_pow_S : forall (x : Q) (k : nat),
  q_pow x (Datatypes.S k) == x * q_pow x k.
Proof. intros x k. reflexivity. Qed.

Lemma lw0_q_pow_mult : forall (x y : Q) (k : nat),
  q_pow x k * q_pow y k == q_pow (x * y) k.
Proof.
  intros x y k. induction k as [| k IH].
  - reflexivity.
  - rewrite !lw0_q_pow_S.
    transitivity ((x * y) * (q_pow x k * q_pow y k))%Q.
    + ring.
    + rewrite IH. ring.
Qed.

Lemma lw0_q_pow_pos : forall (x : Q) (k : nat), QltT 0 x -> QltT 0 (q_pow x k).
Proof.
  intros x k Hx. induction k as [| k IH].
  - reflexivity.
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. exact Hx.
    + apply QltT_to_Qlt. exact IH.
Qed.

Lemma lw0_q_fact_ne0 : forall k : nat, ~ (q_fact k == 0).
Proof.
  intro k. intro Hne.
  apply qeq_imp_qeqT in Hne.
  assert (Hpos : QltT 0 (q_fact k)) by (apply q_fact_pos).
  apply (qltT_not_eq_zero (q_fact k) Hpos) in Hne.
  destruct Hne.
Qed.

Lemma lw0_ltT_leT_trans : forall x y z : Q,
  QltT x y -> QleT' y z -> QltT x z.
Proof.
  intros x y z H1 H2. apply Qlt_to_QltT.
  apply QltT_to_Qlt in H1. apply QleT'_to_Qle in H2. lra.
Qed.

Lemma lw0_leT'_ltT_trans : forall x y z : Q,
  QleT' x y -> QltT y z -> QltT x z.
Proof.
  intros x y z H1 H2. apply Qlt_to_QltT.
  apply QleT'_to_Qle in H1. apply QltT_to_Qlt in H2. lra.
Qed.

Lemma lw0_Qabs_pos_eq : forall x : Q, QleT' 0 x -> Qabs x == x.
Proof. intros x H. apply Qabs_pos. apply QleT'_to_Qle. exact H. Qed.

Lemma lw0_QltT_le : forall x : Q, QltT 0 x -> QleT' 0 x.
Proof. intros x H. apply Qle_to_QleT'. apply (Qlt_le_weak 0). apply QltT_to_Qlt. exact H. Qed.

Lemma lw0_Qlt_le : forall x : Q, Qlt 0 x -> QleT' 0 x.
Proof. intros x H. apply Qle_to_QleT'. apply (Qlt_le_weak 0). exact H. Qed.

Lemma lw0_qmul_le0T : forall a b : Q, QleT' 0 a -> QleT' 0 b -> QleT' 0 (a * b).
Proof. intros a b Ha Hb. apply Qle_to_QleT'.
  apply Qmult_le_0_compat; apply QleT'_to_Qle; assumption. Qed.

Lemma lw0_qcompat4 : forall w x y z : Q,
  QleT' 0 w -> QleT' w x -> QleT' 0 y -> QleT' y z -> QleT' (w * y) (x * z).
Proof. intros w x y z H1 H2 H3 H4. apply Qle_to_QleT'.
  apply Qmult_le_compat_nonneg; split; apply QleT'_to_Qle; assumption. Qed.

Lemma lw0_qcompat_r : forall x y z : Q,
  QleT' x y -> QleT' 0 z -> QleT' (x * z) (y * z).
Proof. intros x y z H1 H2. apply Qle_to_QleT'.
  apply Qmult_le_compat_r; apply QleT'_to_Qle; assumption. Qed.

Lemma lw0_qcompat_l : forall x y z : Q,
  QleT' x y -> QleT' 0 z -> QleT' 0 x -> QleT' (z * x) (z * y).
Proof. intros x y z H1 H2 H3. apply Qle_to_QleT'.
  apply (Qmult_le_compat_nonneg z z x y).
  - split; apply QleT'_to_Qle; [ exact H2 | apply qleT'_refl ].
  - split; apply QleT'_to_Qle; [ exact H3 | exact H1 ].
Qed.

Lemma lw0_opp_le_swap : forall x y : Q, QleT' x y -> QleT' (Qopp y) (Qopp x).
Proof.
  intros x y H. apply Qle_to_QleT'. apply QleT'_to_Qle in H. lra.
Qed.

Lemma lw0_q_pow_nonnegT : forall (x : Q) (k : nat), QleT' 0 x -> QleT' 0 (q_pow x k).
Proof.
  intros x k Hx. induction k as [| k IH].
  - apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - apply lw0_qmul_le0T.
    + exact Hx.
    + exact IH.
Qed.

Lemma lw0_sub_lt0 : forall x y : Q, QltT y x -> QltT 0 (x - y).
Proof. intros x y H. apply Qlt_to_QltT. apply QltT_to_Qlt in H. lra. Qed.

Lemma lw0_sub_le0T : forall x y : Q, QleT' y x -> QleT' 0 (x - y).
Proof.
  intros x y H. apply Qle_to_QleT'. apply QleT'_to_Qle in H. lra.
Qed.

Lemma lw0_half_pos : forall x : Q, QltT 0 x -> QltT 0 (x / 2).
Proof.
  intros x Hx. apply (qltT_shift_div_lT 0 x (2#1)).
  - exact qltT_0_2.
  - replace (0 * (2#1))%Q with 0%Q by reflexivity. apply Hx.
Qed.

(* Supplementary small pieces: q_of_nat positivity/nonzero, strictness under positive factors, q_pow 1, nonzero Q multiplication *)
Lemma lw0_q_of_nat_lt0T_S : forall m : nat, QltT 0 (lw0_q_of_nat (Datatypes.S m)).
Proof.
  intro m. apply (qltT_leT'_ltT 0 1 (lw0_q_of_nat (Datatypes.S m)) (qltT_0_1)).
  apply lw0_q_of_nat_ge_one.
Qed.

Lemma lw0_q_of_nat_lt0T : forall m : nat, (1 <= m)%nat -> QltT 0 (lw0_q_of_nat m).
Proof.
  intros m Hm. destruct m as [| m']; [ lia | apply lw0_q_of_nat_lt0T_S ].
Qed.


Lemma lw0_mul_lt_one : forall z x : Q, Qlt 0 z -> Qlt x 1 -> Qlt (z * x) z.
Proof.
  intros z x Hz Hx1.
  pose proof (Qmult_lt_compat_r x 1 z Hz Hx1) as Hraw.
  rewrite (Qmult_comm x z) in Hraw. rewrite (Qmult_1_l z) in Hraw.
  exact Hraw.
Qed.

Lemma lw0_q_pow_one : forall j : nat, q_pow 1%Q j == 1%Q.
Proof.
  intro j. induction j as [| j IH].
  - reflexivity.
  - rewrite lw0_q_pow_S, IH. reflexivity.
Qed.

Lemma lw0_div_lt : forall x y z : Q,
  QltT 0 z -> QltT x (y * z) -> QltT (x / z) y.
Proof.
  intros x y z Hz Hlt.
  assert (Hz0 : z == 0 -> False)
    by (intro Hzq; exact (match qltT_not_eq_zero z Hz (qeq_imp_qeqT _ _ Hzq) with end)).
  assert (Hpos : Qlt 0 (/ z)) by (apply Qinv_lt_0_compat; apply QltT_to_Qlt; exact Hz).
  apply Qlt_to_QltT. apply QltT_to_Qlt in Hlt.
  unfold Qdiv.
  pose proof (Qmult_lt_compat_r x (y * z) (/ z) Hpos Hlt) as Hfin.
  rewrite <- (Qmult_assoc y z (/ z)), (Qmult_inv_r z Hz0), Qmult_1_r in Hfin.
  exact Hfin.
Qed.

Lemma lw0_inv_le : forall x y : Q,
  QltT 0 x -> QltT 0 y -> QleT' x y -> QleT' (/ y) (/ x).
Proof.
  intros x y Hx Hy Hle.
  assert (Hx0 : x == 0 -> False)
    by (intro Hxq; exact (match qltT_not_eq_zero x Hx (qeq_imp_qeqT _ _ Hxq) with end)).
  assert (Hy0 : y == 0 -> False)
    by (intro Hyq; exact (match qltT_not_eq_zero y Hy (qeq_imp_qeqT _ _ Hyq) with end)).
  assert (Hpos : QleT' 0 ((/ x) * (/ y))).
  { apply lw0_qmul_le0T; apply lw0_Qlt_le; apply Qinv_lt_0_compat, QltT_to_Qlt;
      [ exact Hx | exact Hy ]. }
  apply (qleT'_trans (/ y) (x * ((/ x) * (/ y))) (/ x)).
  - apply (qeq_leT' (/ y) (x * ((/ x) * (/ y)))).
    apply (qeq_imp_qeqT (/ y) (x * ((/ x) * (/ y)))).
    rewrite (Qmult_assoc x (/ x) (/ y)), (Qmult_inv_r x Hx0), (Qmult_1_l (/ y)).
    ring.
  - apply (qleT'_trans (x * ((/ x) * (/ y))) (y * ((/ x) * (/ y))) (/ x)).
    + apply (lw0_qcompat_r x y ((/ x) * (/ y)) Hle Hpos).
    + apply (qeq_leT' (y * ((/ x) * (/ y))) (/ x)).
      apply (qeq_imp_qeqT (y * ((/ x) * (/ y))) (/ x)).
      rewrite (Qmult_comm y ((/ x) * (/ y))), <- (Qmult_assoc (/ x) (/ y) y).
      rewrite (Qmult_comm (/ y) y), (Qmult_inv_r y Hy0). ring.
Qed.

Lemma lw0_div_le_mono : forall x a b : Q,
  QltT 0 x -> QltT 0 a -> QleT' a b -> QleT' (x / b) (x / a).
Proof.
  intros x a b Hx Ha Hab.
  assert (Hbpos : QltT 0 b) by (apply (qltT_leT'_ltT 0 a b); [ exact Ha | exact Hab ]).
  apply (qleT'_trans (x / b) ((/ b) * x) (x / a)).
  - apply (qeq_leT' (x / b) ((/ b) * x)).
    apply (qeq_imp_qeqT (x / b) ((/ b) * x)).
    unfold Qdiv. ring.
  - apply (qleT'_trans ((/ b) * x) ((/ a) * x) (x / a)).
    + apply lw0_qcompat_r.
      * apply lw0_inv_le; [ exact Ha | exact Hbpos | exact Hab ].
      * apply lw0_QltT_le. exact Hx.
    + apply (qeq_leT' ((/ a) * x) (x / a)).
      apply (qeq_imp_qeqT ((/ a) * x) (x / a)).
      unfold Qdiv. ring.
Qed.

(* ---------- Beta closed form and positivity of the W sequence ---------- *)

Definition lw0_Wb (b q : Q) (n j : nat) : Q :=
  q_pow b n * q_pow q (2*n + 2*j + 2) * q_fact (n + 2*j + 1) /
  (q_fact n * q_fact (2*j + 1) * q_fact (2*n + 2*j + 2)).

Lemma lw0_Wb_pos : forall (b q : Q) (n j : nat),
  QltT 0 b -> QltT 0 q -> QltT 0 (lw0_Wb b q n j).
Proof.
  intros b q n j Hb Hq.
  assert (Hnum : Qlt 0 (q_pow b n * q_pow q (2*n + 2*j + 2) * q_fact (n + 2*j + 1))).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat; apply QltT_to_Qlt;
        [ apply lw0_q_pow_pos; exact Hb | apply lw0_q_pow_pos; exact Hq ].
    - exact (QltT_to_Qlt _ _ (q_fact_pos (n + 2*j + 1))). }
  assert (Hden : Qlt 0 (q_fact n * q_fact (2*j + 1) * q_fact (2*n + 2*j + 2))).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat.
      + exact (QltT_to_Qlt _ _ (q_fact_pos n)).
      + exact (QltT_to_Qlt _ _ (q_fact_pos (2*j + 1))).
    - exact (QltT_to_Qlt _ _ (q_fact_pos (2*n + 2*j + 2))). }
  unfold lw0_Wb, Qdiv. apply Qlt_to_QltT. apply Qmult_lt_0_compat.
  - exact Hnum.
  - apply Qinv_lt_0_compat. exact Hden.
Qed.

Lemma lw0_Wb_nonneg : forall (b q : Q) (n j : nat),
  QleT' 0 b -> QleT' 0 q -> QleT' 0 (lw0_Wb b q n j).
Proof.
  intros b q n j Hb Hq. unfold lw0_Wb, Qdiv.
  apply lw0_qmul_le0T.
  - apply lw0_qmul_le0T.
    + apply lw0_qmul_le0T.
      * exact (lw0_q_pow_nonnegT b n Hb).
      * exact (lw0_q_pow_nonnegT q (2*n + 2*j + 2)%nat Hq).
    + exact (lw0_Qlt_le (q_fact (n + 2*j + 1))
               (QltT_to_Qlt _ _ (q_fact_pos (n + 2*j + 1)))).
  - apply lw0_QltT_le. apply Qlt_to_QltT. apply Qinv_lt_0_compat.
    apply Qmult_lt_0_compat.
    + apply Qmult_lt_0_compat.
      * exact (QltT_to_Qlt _ _ (q_fact_pos n)).
      * exact (QltT_to_Qlt _ _ (q_fact_pos (2*j + 1))).
    + exact (QltT_to_Qlt _ _ (q_fact_pos (2*n + 2*j + 2))).
Qed.

(* Closed form of the decreasing ratio: W_{j+1} == W_j · q²(n+2j+2)(n+2j+3)/((2j+2)(2j+3)(2n+2j+3)(2n+2j+4)) *)
Lemma lw0_Wb_ratio_eq : forall (b q : Q) (n j : nat),
  lw0_Wb b q n (Datatypes.S j) ==
  lw0_Wb b q n j *
  (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
   (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
    lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
Proof.
  intros b q n j.
  assert (E1 : q_fact (n + 2 * Datatypes.S j + 1)%nat ==
               lw0_q_of_nat (n + 2*j + 3) * lw0_q_of_nat (n + 2*j + 2) * q_fact (n + 2*j + 1)).
  { replace (n + 2 * Datatypes.S j + 1)%nat with (Datatypes.S (n + 2*j + 2))%nat by lia.
    rewrite lw0_q_fact_step.
    replace (Datatypes.S (n + 2*j + 2))%nat with (n + 2*j + 3)%nat by lia.
    replace (n + 2 * j + 2)%nat with (Datatypes.S (n + 2*j + 1))%nat by lia.
    rewrite lw0_q_fact_step.
    replace (Datatypes.S (Datatypes.S (n + 2*j + 1)))%nat with (n + 2*j + 3)%nat by lia.
    replace (Datatypes.S (n + 2*j + 1))%nat with (n + 2*j + 2)%nat by lia.
    ring. }
  assert (E2 : q_fact (2 * Datatypes.S j + 1)%nat ==
               lw0_q_of_nat (2*j + 3) * lw0_q_of_nat (2*j + 2) * q_fact (2*j + 1)).
  { replace (2 * Datatypes.S j + 1)%nat with (Datatypes.S (2 * j + 2))%nat by lia.
    rewrite lw0_q_fact_step.
    replace (Datatypes.S (2 * j + 2))%nat with (2 * j + 3)%nat by lia.
    replace (2 * j + 2)%nat with (Datatypes.S (2 * j + 1))%nat by lia.
    rewrite lw0_q_fact_step.
    replace (Datatypes.S (Datatypes.S (2 * j + 1)))%nat with (2 * j + 3)%nat by lia.
    replace (Datatypes.S (2 * j + 1))%nat with (2 * j + 2)%nat by lia.
    ring. }
  assert (E3 : q_fact (2 * n + 2 * Datatypes.S j + 2)%nat ==
               lw0_q_of_nat (2*n + 2*j + 4) * lw0_q_of_nat (2*n + 2*j + 3) * q_fact (2*n + 2*j + 2)).
  { replace (2 * n + 2 * Datatypes.S j + 2)%nat with (Datatypes.S (2 * n + 2*j + 3))%nat by lia.
    rewrite lw0_q_fact_step.
    replace (Datatypes.S (2 * n + 2*j + 3))%nat with (2 * n + 2*j + 4)%nat by lia.
    replace (2 * n + 2*j + 3)%nat with (Datatypes.S (2 * n + 2*j + 2))%nat by lia.
    rewrite lw0_q_fact_step.
    replace (Datatypes.S (Datatypes.S (2 * n + 2*j + 2)))%nat with (2 * n + 2*j + 4)%nat by lia.
    replace (Datatypes.S (2 * n + 2*j + 2))%nat with (2 * n + 2*j + 3)%nat by lia.
    ring. }
  assert (E4 : q_pow q (2 * n + 2 * Datatypes.S j + 2)%nat ==
               q * q * q_pow q (2*n + 2*j + 2)%nat).
  { replace (2 * n + 2 * Datatypes.S j + 2)%nat
      with (Datatypes.S (Datatypes.S (2 * n + 2 * j + 2)))%nat by lia.
    rewrite !lw0_q_pow_S. ring. }
  unfold lw0_Wb, Qdiv.
  rewrite E4, E1, E2, E3.
  assert (HD : (q_fact n * (lw0_q_of_nat (2*j + 3) * lw0_q_of_nat (2*j + 2) * q_fact (2*j + 1)) *
                (lw0_q_of_nat (2*n + 2*j + 4) * lw0_q_of_nat (2*n + 2*j + 3) * q_fact (2*n + 2*j + 2)))%Q ==
               ((q_fact n * q_fact (2*j + 1) * q_fact (2*n + 2*j + 2)) *
                (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                 lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))%Q) by ring.
  rewrite HD.
  rewrite (Qinv_mult_distr (q_fact n * q_fact (2*j + 1) * q_fact (2*n + 2*j + 2))
             (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
              lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
  ring.
Qed.

(* Cross-multiplication transfer: for 0<Y, 0<D and X·D <= Y·P, one gets X/Y <= P/D *)
Lemma lw0_frac_le : forall X Y P D : Q,
  QltT 0 Y -> QltT 0 D -> QleT' (X * D) (Y * P) -> QleT' (X / Y) (P / D).
Proof.
  intros X Y P D HY HD Hkey.
  assert (HY0 : Y == 0 -> False)
    by (intro HYq; exact (match qltT_not_eq_zero Y HY (qeq_imp_qeqT _ _ HYq) with end)).
  assert (HD0 : D == 0 -> False)
    by (intro HDq; exact (match qltT_not_eq_zero D HD (qeq_imp_qeqT _ _ HDq) with end)).
  assert (Hpos : QleT' 0 ((/ Y) * (/ D))).
  { apply lw0_qmul_le0T; apply lw0_Qlt_le; apply Qinv_lt_0_compat, QltT_to_Qlt;
      [ exact HY | exact HD ]. }
  apply (qleT'_trans (X / Y) ((X * D) * ((/ Y) * (/ D))) (P / D)).
  - apply (qeq_leT' (X / Y) ((X * D) * ((/ Y) * (/ D)))).
    apply (qeq_imp_qeqT (X / Y) ((X * D) * ((/ Y) * (/ D)))).
    unfold Qdiv.
    rewrite <- (Qmult_assoc X D ((/ Y) * (/ D))), (Qmult_comm D ((/ Y) * (/ D))).
    rewrite <- (Qmult_assoc (/ Y) (/ D) D), (Qmult_comm (/ D) D), (Qmult_inv_r D HD0).
    ring.
  - apply (qleT'_trans ((X * D) * ((/ Y) * (/ D))) ((Y * P) * ((/ Y) * (/ D))) (P / D)).
    + apply (lw0_qcompat_r (X * D) (Y * P) ((/ Y) * (/ D)) Hkey Hpos).
    + apply (qeq_leT' ((Y * P) * ((/ Y) * (/ D))) (P / D)).
      apply (qeq_imp_qeqT ((Y * P) * ((/ Y) * (/ D))) (P / D)).
      unfold Qdiv. rewrite (Qmult_comm Y P),
        <- (Qmult_assoc P Y ((/ Y) * (/ D))), (Qmult_assoc Y (/ Y) (/ D)),
        (Qmult_inv_r Y HY0).
      ring.
Qed.

(* Quadratic factor pairing compression: 2(n+2j+2) <= (n+2)(2j+2), 3(n+2j+3) <= (n+3)(2j+3) *)
Lemma lw0_lin_beat2 : forall (n j : nat),
  QleT' ((2#1) * lw0_q_of_nat (n + 2*j + 2)) (lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2)).
Proof.
  intros n j.
  assert (HA : lw0_q_of_nat (n + 2*j + 2) == lw0_q_of_nat (n + 2) + lw0_q_of_nat (2*j)) by
    (replace (n + 2*j + 2)%nat with ((n + 2) + (2*j))%nat by lia;
     apply lw0_q_of_nat_add).
  assert (HC : lw0_q_of_nat (2*j + 2) == lw0_q_of_nat 2 + lw0_q_of_nat (2*j)) by
    (replace (2*j + 2)%nat with (2 + (2*j))%nat by lia; apply lw0_q_of_nat_add).
  assert (H2 : lw0_q_of_nat 2 == (2#1)) by reflexivity.
  apply (qleT'_trans ((2#1) * lw0_q_of_nat (n + 2*j + 2))
                     ((2#1) * lw0_q_of_nat (n + 2) + (2#1) * lw0_q_of_nat (2*j))
                     (lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2))).
  - apply (qeq_leT' ((2#1) * lw0_q_of_nat (n + 2*j + 2))
                    ((2#1) * lw0_q_of_nat (n + 2) + (2#1) * lw0_q_of_nat (2*j))).
    apply (qeq_imp_qeqT ((2#1) * lw0_q_of_nat (n + 2*j + 2))
            ((2#1) * lw0_q_of_nat (n + 2) + (2#1) * lw0_q_of_nat (2*j))).
    rewrite HA. ring.
  - apply (qleT'_trans
           ((2#1) * lw0_q_of_nat (n + 2) + (2#1) * lw0_q_of_nat (2*j))
           (lw0_q_of_nat (n + 2) * (2#1) + lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j))
           (lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2))).
    + apply qleT'_plus_compat.
      * apply (qeq_leT' ((2#1) * lw0_q_of_nat (n + 2))
                        (lw0_q_of_nat (n + 2) * (2#1))).
        apply (qeq_imp_qeqT ((2#1) * lw0_q_of_nat (n + 2))
                (lw0_q_of_nat (n + 2) * (2#1))).
        ring.
      * apply lw0_qcompat_r.
        -- apply Qle_to_QleT'. unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
        -- apply lw0_q_of_nat_nonneg.
    + apply (qeq_leT' (lw0_q_of_nat (n + 2) * (2#1) + lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j))
                      (lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2))).
      apply (qeq_imp_qeqT (lw0_q_of_nat (n + 2) * (2#1) + lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j))
              (lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2))).
      rewrite HC. rewrite H2. ring.
Qed.

Lemma lw0_lin_beat3 : forall (n j : nat),
  QleT' ((3#1) * lw0_q_of_nat (n + 2*j + 3)) (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3)).
Proof.
  intros n j.
  assert (HA : lw0_q_of_nat (n + 2*j + 3) == lw0_q_of_nat (n + 3) + lw0_q_of_nat (2*j)) by
    (replace (n + 2*j + 3)%nat with ((n + 3) + (2*j))%nat by lia;
     apply lw0_q_of_nat_add).
  assert (HC : lw0_q_of_nat (2*j + 3) == lw0_q_of_nat 3 + lw0_q_of_nat (2*j)) by
    (replace (2*j + 3)%nat with (3 + (2*j))%nat by lia; apply lw0_q_of_nat_add).
  assert (H3 : lw0_q_of_nat 3 == (3#1)) by reflexivity.
  apply (qleT'_trans ((3#1) * lw0_q_of_nat (n + 2*j + 3))
                     ((3#1) * lw0_q_of_nat (n + 3) + (3#1) * lw0_q_of_nat (2*j))
                     (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))).
  - apply (qeq_leT' ((3#1) * lw0_q_of_nat (n + 2*j + 3))
                    ((3#1) * lw0_q_of_nat (n + 3) + (3#1) * lw0_q_of_nat (2*j))).
    apply (qeq_imp_qeqT ((3#1) * lw0_q_of_nat (n + 2*j + 3))
            ((3#1) * lw0_q_of_nat (n + 3) + (3#1) * lw0_q_of_nat (2*j))).
    rewrite HA. ring.
  - apply (qleT'_trans
           ((3#1) * lw0_q_of_nat (n + 3) + (3#1) * lw0_q_of_nat (2*j))
           (lw0_q_of_nat (n + 3) * (3#1) + lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j))
           (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))).
    + apply qleT'_plus_compat.
      * apply (qeq_leT' ((3#1) * lw0_q_of_nat (n + 3))
                        (lw0_q_of_nat (n + 3) * (3#1))).
        apply (qeq_imp_qeqT ((3#1) * lw0_q_of_nat (n + 3))
                (lw0_q_of_nat (n + 3) * (3#1))).
        ring.
      * apply lw0_qcompat_r.
        -- apply Qle_to_QleT'. unfold Qle, lw0_q_of_nat. cbn [Qnum Qden]. lia.
        -- apply lw0_q_of_nat_nonneg.
    + apply (qeq_leT' (lw0_q_of_nat (n + 3) * (3#1) + lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j))
                      (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))).
      apply (qeq_imp_qeqT (lw0_q_of_nat (n + 3) * (3#1) + lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j))
              (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))).
      rewrite HC. rewrite H3. ring.
Qed.

(* Core inequality: 12(n+2j+2)(n+2j+3) <= (2j+2)(2j+3)(2n+2j+3)(2n+2j+4) *)
Lemma lw0_twelve_AB_le : forall (n j : nat), (2 <= n)%nat ->
  QleT' ((12#1) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3))
        (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)).
Proof.
  intros n j Hn.
  assert (S1 := lw0_lin_beat2 n j).
  assert (S2 := lw0_lin_beat3 n j).
  assert (S3 : QleT' (lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4))
                     (lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
  { apply lw0_qcompat4.
    - apply lw0_q_of_nat_nonneg.
    - apply lw0_q_of_nat_le_mono. lia.
    - apply lw0_q_of_nat_nonneg.
    - apply lw0_q_of_nat_le_mono. lia. }
  assert (S4 : QleT' ((2#1) * lw0_q_of_nat (n + 2) * lw0_q_of_nat (n + 3))
                     (lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4))).
  { assert (HD : lw0_q_of_nat (2*n + 4) == (2#1) * lw0_q_of_nat (n + 2)).
    { replace (2 * n + 4)%nat with ((n + 2) + (n + 2))%nat by lia.
      rewrite lw0_q_of_nat_add. ring. }
    apply (qleT'_trans ((2#1) * lw0_q_of_nat (n + 2) * lw0_q_of_nat (n + 3))
                       (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2 * n + 4))
                       (lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4))).
    - apply (qeq_leT' ((2#1) * lw0_q_of_nat (n + 2) * lw0_q_of_nat (n + 3))
                      (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2 * n + 4))).
      apply (qeq_imp_qeqT ((2#1) * lw0_q_of_nat (n + 2) * lw0_q_of_nat (n + 3))
              (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2 * n + 4))).
      rewrite HD. ring.
    - apply lw0_qcompat_r.
      + apply lw0_q_of_nat_le_mono. lia.
      + apply lw0_q_of_nat_nonneg. }
  apply (qleT'_trans
      ((12#1) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3))
      (((lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2)) *
        (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))) * (2#1))
      (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
       lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
  - apply (qleT'_trans
        ((12#1) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3))
        (((2#1) * lw0_q_of_nat (n + 2*j + 2)) * ((3#1) * lw0_q_of_nat (n + 2*j + 3)) * (2#1))
        (((lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2)) *
          (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))) * (2#1))).
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
    + apply lw0_qcompat_r.
      * apply lw0_qcompat4.
        -- apply lw0_qmul_le0T;
             [ apply Qle_to_QleT'; unfold Qle; simpl; lia
             | apply lw0_q_of_nat_nonneg ].
        -- exact S1.
        -- apply lw0_qmul_le0T;
             [ apply Qle_to_QleT'; unfold Qle; simpl; lia
             | apply lw0_q_of_nat_nonneg ].
        -- exact S2.
      * apply Qle_to_QleT'. unfold Qle. simpl. lia.
  - apply (qleT'_trans
        (((lw0_q_of_nat (n + 2) * lw0_q_of_nat (2*j + 2)) *
          (lw0_q_of_nat (n + 3) * lw0_q_of_nat (2*j + 3))) * (2#1))
        ((lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)) *
         ((2#1) * lw0_q_of_nat (n + 2) * lw0_q_of_nat (n + 3)))
        (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
    + apply (qleT'_trans
          ((lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)) *
           ((2#1) * lw0_q_of_nat (n + 2) * lw0_q_of_nat (n + 3)))
          ((lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)) *
           (lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4)))
          (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
           lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
      * apply lw0_qcompat4.
        -- apply lw0_qmul_le0T; apply lw0_q_of_nat_nonneg.
        -- apply qleT'_refl.
        -- apply lw0_qmul_le0T;
             [ apply Qle_to_QleT'; unfold Qle, lw0_q_of_nat; cbn [Qnum Qden Qmult]; lia
             | apply lw0_q_of_nat_nonneg ].
        -- exact S4.
      * apply (qleT'_trans
              ((lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)) *
               (lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4)))
              ((lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4)) *
               (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)))
              (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
               lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply (qleT'_trans
                ((lw0_q_of_nat (2*n + 3) * lw0_q_of_nat (2*n + 4)) *
                 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)))
                ((lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)) *
                 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3)))
                (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                 lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
           ++ apply lw0_qcompat_r.
              ** exact S3.
              ** apply lw0_qmul_le0T; apply lw0_q_of_nat_nonneg.
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* Geometric ratio: for n>=2 and 0<q<=10/3, W_{j+1} <= W_j·25/27 < W_j (the Leibniz convergence core) *)
Lemma lw0_Wb_ratio_bound : forall (b q : Q) (n j : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n (Datatypes.S j)) (lw0_Wb b q n j * (25#27)).
Proof.
  intros b q n j Hb0 Hq Hq103 Hn.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Hden : QltT 0 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. apply qmult_ltT_0_compat.
      + apply qmult_ltT_0_compat; apply lw0_q_of_nat_lt0T; lia.
      + apply lw0_q_of_nat_lt0T. lia.
    - apply QltT_to_Qlt. apply lw0_q_of_nat_lt0T. lia. }
  assert (Hqq : QleT' (q * q) ((100#9))).
  { apply (qleT'_trans (q * q) ((10#3) * (10#3)) ((100#9))).
    - apply lw0_qcompat4; assumption.
    - apply qeq_leT'. apply qeq_imp_qeqT. reflexivity. }
  assert (Hratio : QleT' (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
                          (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                           lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))
                         ((25#1) / (27#1))).
  { apply lw0_frac_le.
    + exact Hden.
    + apply Qlt_to_QltT. unfold Qlt. simpl. lia.
    + apply (qleT'_trans
          ((q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)) * (27#1))
          (((100#9) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)) * (27#1))
          (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
           lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) * (25#1))).
      * apply lw0_qcompat_r.
        -- apply lw0_qcompat_r.
           ++ apply lw0_qcompat_r.
              ** exact Hqq.
              ** apply lw0_q_of_nat_nonneg.
           ++ apply lw0_q_of_nat_nonneg.
        -- apply Qle_to_QleT'. unfold Qle. simpl. lia.
      * apply (qleT'_trans
            (((100#9) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)) * (27#1))
            ((25#1) * ((12#1) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)))
            (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
             lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) * (25#1))).
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply (qleT'_trans
              ((25#1) * ((12#1) * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)))
              ((25#1) * (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))
              (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
               lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) * (25#1))).
           ++ apply lw0_qcompat_l.
              ** exact (lw0_twelve_AB_le n j Hn).
              ** apply Qle_to_QleT'. unfold Qle. simpl. lia.
              ** apply lw0_qmul_le0T.
                 --- apply lw0_qmul_le0T;
                       [ apply Qle_to_QleT'; unfold Qle; simpl; lia
                       | apply lw0_q_of_nat_nonneg ].
                 --- apply lw0_q_of_nat_nonneg.
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hratio0 : QleT' 0 (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
                           (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                            lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))).
  { unfold Qdiv. apply lw0_qmul_le0T.
    - apply lw0_QltT_le. apply qmult_ltT_0_compat.
      + apply qmult_ltT_0_compat.
        * exact (qmult_ltT_0_compat q q Hq Hq).
        * apply lw0_q_of_nat_lt0T. lia.
      + apply lw0_q_of_nat_lt0T. lia.
    - apply lw0_Qlt_le. apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hden. }
  apply (qleT'_trans (lw0_Wb b q n (Datatypes.S j))
                     (lw0_Wb b q n j * (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
                       (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                        lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))
                     (lw0_Wb b q n j * (25#27))).
  - apply (qeq_leT' (lw0_Wb b q n (Datatypes.S j))
                    (lw0_Wb b q n j * (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
                     (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                      lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))).
    apply qeq_imp_qeqT. exact (lw0_Wb_ratio_eq b q n j).
  - apply (qleT'_trans (lw0_Wb b q n j * (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
                        (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))
                       (lw0_Wb b q n j * ((25#1) / (27#1)))
                       (lw0_Wb b q n j * (25#27))).
    + apply lw0_qcompat_l.
      * exact Hratio.
      * exact (lw0_Wb_nonneg b q n j Hb0 Hq0).
      * exact Hratio0.
    + apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
Qed.

(* Strict first pair: W_1 < W_0 (b must be strictly positive: at b = 0 the W sequence is all zero, and the statement is false without strictness) *)
Lemma lw0_Wb_lt01 : forall (b q : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  QltT (lw0_Wb b q n 1) (lw0_Wb b q n 0).
Proof.
  intros b q n Hb0 Hq Hq103 Hn.
  apply Qlt_to_QltT.
  assert (Hb : QleT' (lw0_Wb b q n 1) (lw0_Wb b q n 0 * (25#27)))
    by (apply lw0_Wb_ratio_bound;
        [ apply lw0_QltT_le; exact Hb0 | exact Hq | exact Hq103 | exact Hn ]).
  assert (HW0pos : Qlt 0 (lw0_Wb b q n 0))
    by (apply QltT_to_Qlt; apply lw0_Wb_pos; assumption).
  assert (Hlt : Qlt (lw0_Wb b q n 0 * (25#27)) (lw0_Wb b q n 0))
    by (apply lw0_mul_lt_one; [ exact HW0pos | unfold Qlt; simpl; lia ]).
  apply (Qle_lt_trans (lw0_Wb b q n 1) (lw0_Wb b q n 0 * (25#27)) (lw0_Wb b q n 0)).
  - apply QleT'_to_Qle. exact Hb.
  - exact Hlt.
Qed.

(* Term-by-term strict decrease (for every j; b must be strictly positive, same reason as lw0_Wb_lt01) *)
Lemma lw0_Wb_seq_dec_strict : forall (b q : Q) (n j : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  QltT (lw0_Wb b q n (Datatypes.S j)) (lw0_Wb b q n j).
Proof.
  intros b q n j Hb0 Hq Hq103 Hn.
  apply Qlt_to_QltT.
  assert (Hqpos : Qlt 0 (lw0_Wb b q n j))
    by (apply QltT_to_Qlt; apply lw0_Wb_pos; assumption).
  assert (Hb : QleT' (lw0_Wb b q n (Datatypes.S j)) (lw0_Wb b q n j * (25#27)))
    by (apply lw0_Wb_ratio_bound;
        [ apply lw0_QltT_le; exact Hb0 | exact Hq | exact Hq103 | exact Hn ]).
  assert (Hlt : Qlt (lw0_Wb b q n j * (25#27)) (lw0_Wb b q n j))
    by (apply lw0_mul_lt_one; [ exact Hqpos | unfold Qlt; simpl; lia ]).
  apply (Qle_lt_trans (lw0_Wb b q n (Datatypes.S j))
                      (lw0_Wb b q n j * (25#27)) (lw0_Wb b q n j)).
  - apply QleT'_to_Qle. exact Hb.
  - exact Hlt.
Qed.

(* Bernoulli linear lower bound: the c-form of (1+x)^j >= 1 + j·x: for 1 <= c, c^j >= 1 + j(c-1) *)
Lemma lw0_geom_lin_lb : forall (c : Q) (j : nat),
  QleT' 1 c -> QleT' (1 + lw0_q_of_nat j * (c - 1)) (q_pow c j).
Proof.
  intros c j Hc. induction j as [| j IH].
  - change (q_pow c 0) with 1%Q.
    replace (lw0_q_of_nat 0) with 0%Q by reflexivity.
    apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - apply (qleT'_trans (1 + lw0_q_of_nat (Datatypes.S j) * (c - 1))
                       (1 + (lw0_q_of_nat j + 1) * (c - 1))
                       (q_pow c (Datatypes.S j))).
    + apply (qeq_leT' (1 + lw0_q_of_nat (Datatypes.S j) * (c - 1))
                      (1 + (lw0_q_of_nat j + 1) * (c - 1))).
    apply qeq_imp_qeqT.
      rewrite lw0_q_of_nat_succ. reflexivity.
    + apply (qleT'_trans (1 + (lw0_q_of_nat j + 1) * (c - 1))
                         (c * (1 + lw0_q_of_nat j * (c - 1)))
                         (q_pow c (Datatypes.S j))).
      * apply (qleT'_trans
            (1 + (lw0_q_of_nat j + 1) * (c - 1))
            (1 + (lw0_q_of_nat j + 1) * (c - 1) + lw0_q_of_nat j * (c - 1) * (c - 1))
            (c * (1 + lw0_q_of_nat j * (c - 1)))).
        -- apply (qleT'_trans (1 + (lw0_q_of_nat j + 1) * (c - 1))
                              ((1 + (lw0_q_of_nat j + 1) * (c - 1)) + 0)
                              (1 + (lw0_q_of_nat j + 1) * (c - 1)
                               + lw0_q_of_nat j * (c - 1) * (c - 1))).
           ++ apply (qeq_leT' (1 + (lw0_q_of_nat j + 1) * (c - 1))
                              ((1 + (lw0_q_of_nat j + 1) * (c - 1)) + 0)).
           apply qeq_imp_qeqT.
              ring.
           ++ apply (qleT'_plus_compat (1 + (lw0_q_of_nat j + 1) * (c - 1))
                          (1 + (lw0_q_of_nat j + 1) * (c - 1)) 0
                          (lw0_q_of_nat j * (c - 1) * (c - 1))).
              ** apply qleT'_refl.
              ** apply lw0_qmul_le0T.
                 *** apply lw0_qmul_le0T.
                     **** apply lw0_q_of_nat_nonneg.
                     **** apply (lw0_sub_le0T c 1); exact Hc.
                 *** apply (lw0_sub_le0T c 1); exact Hc.
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply (qleT'_trans (c * (1 + lw0_q_of_nat j * (c - 1)))
                           (c * q_pow c j)
                           (q_pow c (Datatypes.S j))).
        -- apply (qleT'_trans (c * (1 + lw0_q_of_nat j * (c - 1)))
                              ((1 + lw0_q_of_nat j * (c - 1)) * c)
                              (c * q_pow c j)).
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
           ++ apply (qleT'_trans ((1 + lw0_q_of_nat j * (c - 1)) * c)
                                 (q_pow c j * c)
                                 (c * q_pow c j)).
              ** apply lw0_qcompat_r.
                 *** exact IH.
                 *** apply (qleT'_trans 0 1 c);
                     [ apply Qle_to_QleT'; unfold Qle; simpl; lia | exact Hc ].
              ** apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply (qeq_leT' (c * q_pow c j) (q_pow c (Datatypes.S j))).
        apply qeq_imp_qeqT.
           rewrite <- lw0_q_pow_S. reflexivity.
Qed.

(* Geometric envelope: W_j <= W_0·(25/27)^j *)
Lemma lw0_Wb_geo_le : forall (b q : Q) (n j : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n j) (lw0_Wb b q n 0 * q_pow (25#27) j).
Proof.
  intros b q n j Hb0 Hq Hq103 Hn.
  induction j as [| j IH].
  - change (q_pow (25#27) 0) with 1%Q. apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - apply (qleT'_trans
        (lw0_Wb b q n (Datatypes.S j))
        (lw0_Wb b q n j * (25#27))
        (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j))).
    + apply lw0_Wb_ratio_bound; assumption.
    + assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
      assert (Hc0 : QleT' 0 (25#27)) by (apply Qle_to_QleT'; unfold Qle; simpl; lia).
      apply (qleT'_trans
          (lw0_Wb b q n j * (25#27))
          ((lw0_Wb b q n 0 * q_pow (25#27) j) * (25#27))
          (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j))).
      * apply lw0_qcompat_r.
        -- exact IH.
        -- apply Qle_to_QleT'. unfold Qle. simpl. lia.
      * apply (qleT'_trans
              ((lw0_Wb b q n 0 * q_pow (25#27) j) * (25#27))
              (lw0_Wb b q n 0 * (q_pow (25#27) j * (25#27)))
              (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j))).
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply (qeq_leT' (lw0_Wb b q n 0 * (q_pow (25#27) j * (25#27)))
                           (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j))).
        apply qeq_imp_qeqT.
           rewrite lw0_q_pow_S. ring.
Qed.


(* ---------- Machinery for alternating-sum tail bounds (arbitrary start) ---------- *)

(* Additive decomposition: acc sg k (a+b) == acc sg k a + acc (sign fixed by the parity of a) W (k+a) b *)
Lemma lw0_acc_add_gen : forall (a : nat) (sg : bool) (W : nat -> Q) (k b : nat),
  altsum_acc sg W k (a + b)%nat ==
  altsum_acc sg W k a +
  altsum_acc (if Nat.even a then sg else negb sg) W (k + a) b.
Proof.
  intros a. induction a as [| a IH]; intros sg W k b.
  - replace (0 + b)%nat with b%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (altsum_acc_0_eq sg W k)).
    replace (k + 0)%nat with k%nat by lia.
    replace (if Nat.even 0 then sg else negb sg) with sg by reflexivity.
    ring.
  - destruct sg.
    + replace (Datatypes.S a + b)%nat with (Datatypes.S (a + b))%nat by lia.
      rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_T f k m)).
      rewrite (IH false W (Datatypes.S k) b).
      rewrite (qeqT_imp_qeq _ _ (altsum_acc_T W k a)).
      replace (k + Datatypes.S a)%nat with (Datatypes.S k + a)%nat by lia.
      rewrite Nat.even_succ, <- Nat.negb_even.
      destruct (Nat.even a); cbn; ring.
    + replace (Datatypes.S a + b)%nat with (Datatypes.S (a + b))%nat by lia.
      rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_F f k m)).
      rewrite (IH true W (Datatypes.S k) b).
      rewrite (qeqT_imp_qeq _ _ (altsum_acc_F W k a)).
      replace (k + Datatypes.S a)%nat with (Datatypes.S k + a)%nat by lia.
      rewrite Nat.even_succ, <- Nat.negb_even.
      destruct (Nat.even a); cbn; ring.
Qed.

Lemma lw0_altsum_add : forall (W : nat -> Q) (a b : nat),
  altsum W (a + b)%nat == altsum W a + altsum_acc (altsum_sgp a) W a b.
Proof.
  intros W a b. unfold altsum, altsum_sgp.
  pose proof (lw0_acc_add_gen a true W 0 b) as H.
  rewrite H.
  destruct (Nat.even a); cbn; ring.
Qed.

(* Four-component splint: for arbitrary starts the true tail lies in [0, W k] and the false tail in [-W k, 0] *)
Lemma lw0_acc_quad : forall (W : nat -> Q),
  (forall k, QleT' 0 (W k)) -> (forall k, QleT' (W (Datatypes.S k)) (W k)) ->
  forall m k : nat,
  And (QleT' 0 (altsum_acc true W k m))
  (And (QleT' (altsum_acc true W k m) (W k))
  (And (QleT' (altsum_acc false W k m) 0)
       (QleT' (Qopp (W k)) (altsum_acc false W k m)))).
Proof.
  intros W H0 Hd m. induction m as [| m IH].
  - intro k. split; [ apply qleT'_refl | split; [ apply H0
      | split; [ apply qleT'_refl | apply altsum_qleT'_neg_le0; apply H0 ] ] ].
  - intro k.
    destruct (IH k) as [I1 [I2 [I3 I4]]].
    destruct (IH (Datatypes.S k)) as [J1 [J2 [J3 J4]]].
    (* Number of terms S m *)
      assert (EA : altsum_acc true W k (Datatypes.S m)
                   == W k + altsum_acc false W (Datatypes.S k) m) by exact (qeqT_imp_qeq _ _ (altsum_acc_T W k m)).
      assert (EB : altsum_acc false W k (Datatypes.S m)
                   == Qopp (W k) + altsum_acc true W (Datatypes.S k) m) by exact (qeqT_imp_qeq _ _ (altsum_acc_F W k m)).
      split.
      * apply (qleT'_trans 0 (W k + Qopp (W (Datatypes.S k)))
                           (altsum_acc true W k (Datatypes.S m))).
        -- apply altsum_qleT'_ge_sub. apply Hd.
        -- apply (qleT'_trans (W k + Qopp (W (Datatypes.S k)))
                              (W k + altsum_acc false W (Datatypes.S k) m)
                              (altsum_acc true W k (Datatypes.S m))).
           ++ apply qleT'_plus_compat; [ apply qleT'_refl | exact J4 ].
           ++ apply qeq_leT'. apply qeq_imp_qeqT. rewrite EA. reflexivity.
      * split.
        -- apply (qleT'_trans (altsum_acc true W k (Datatypes.S m)) (W k + 0) (W k)).
           ++ apply (qleT'_trans (altsum_acc true W k (Datatypes.S m))
                                 (W k + altsum_acc false W (Datatypes.S k) m)
                                 (W k + 0)).
              ** apply qeq_leT'. apply qeq_imp_qeqT. rewrite EA. reflexivity.
              ** apply qleT'_plus_compat; [ apply qleT'_refl | exact J3 ].
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- split.
              ** apply (qleT'_trans (altsum_acc false W k (Datatypes.S m))
                                    (Qopp (W k) + altsum_acc true W (Datatypes.S k) m) 0).
                 --- apply qeq_leT'. apply qeq_imp_qeqT. rewrite EB. reflexivity.
                 --- apply (qleT'_trans (Qopp (W k) + altsum_acc true W (Datatypes.S k) m)
                                        (Qopp (W k) + W k) 0).
                     +++ apply qleT'_plus_compat;
                         [ apply qleT'_refl
                         | apply (qleT'_trans (altsum_acc true W (Datatypes.S k) m)
                                              (W (Datatypes.S k)) (W k));
                           [ exact J2 | apply Hd ] ].
                     +++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
              ** apply (qleT'_trans (Qopp (W k)) (Qopp (W k) + 0)
                                       (altsum_acc false W k (Datatypes.S m))).
                 --- apply qeq_leT'. apply qeq_imp_qeqT. ring.
                 --- apply (qleT'_trans (Qopp (W k) + 0)
                           (Qopp (W k) + altsum_acc true W (Datatypes.S k) m)
                           (altsum_acc false W k (Datatypes.S m))).
                     +++ apply qleT'_plus_compat; [ apply qleT'_refl | exact J1 ].
                     +++ apply qeq_leT'. apply qeq_imp_qeqT. rewrite EB. reflexivity.
Qed.

(* Absolute-value tail bound (arbitrary start): |acc(sgp m) W m r| <= W m *)
Lemma lw0_altseq_rem_le : forall (W : nat -> Q),
  (forall k, QleT' 0 (W k)) -> (forall k, QleT' (W (Datatypes.S k)) (W k)) ->
  forall m r : nat,
  QleT' (Qabs (altsum_acc (altsum_sgp m) W m r)) (W m).
Proof.
  intros W H0 Hd m r.
  destruct (lw0_acc_quad W H0 Hd r m) as [I1 [I2 [I3 I4]]].
  unfold altsum_sgp. destruct (Nat.even m).
  - apply (qleT'_trans (Qabs (altsum_acc true W m r))
                       (altsum_acc true W m r) (W m)).
    ++ apply qeq_leT'. apply qeq_imp_qeqT. exact (lw0_Qabs_pos_eq (altsum_acc true W m r) I1).
    ++ exact I2.
  - apply (qleT'_trans (Qabs (altsum_acc false W m r))
                       (Qopp (altsum_acc false W m r)) (W m)).
    ++ apply qeq_leT'. apply qeq_imp_qeqT.
       exact (Qabs_neg (altsum_acc false W m r) (QleT'_to_Qle (altsum_acc false W m r) 0 I3)).
    ++ apply (qleT'_trans (Qopp (altsum_acc false W m r))
                         (Qopp (Qopp (W m))) (W m)).
       ** apply lw0_opp_le_swap. exact I4.
       ** apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* Cauchy witness for the sequence of alternating partial sums (the vanishing bound is an explicit premise; the interface follows the S05 delivery) *)
Lemma lw0_altseq_cauchy : forall (W : nat -> Q),
  (forall k, QleT' 0 (W k)) -> (forall k, QleT' (W (Datatypes.S k)) (W k)) ->
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall j : nat, (N <= j)%nat -> QltT (W j) eps)) ->
  cauchy (fun m : nat => altsum W m).
Proof.
  intros W H0 Hd Hvan eps Heps.
  destruct (Hvan (eps / 2)%Q) as [N HN].
  { apply lw0_half_pos. exact Heps. }
  exists N. intros m n Hm Hn.
  destruct (le_dec m n) as [Hle | Hgt].
  - replace (altsum W n) with (altsum W (m + (n - m))%nat) by (f_equal; lia).
    assert (Ed : (altsum W m - altsum W (m + (n - m)))%Q ==
                 Qopp (altsum_acc (altsum_sgp m) W m (n - m))).
    { rewrite lw0_altsum_add. ring. }
    apply (lw0_leT'_ltT_trans (Qabs (altsum W m - altsum W (m + (n - m))%nat))
                              (W m) eps).
    + apply (qleT'_trans (Qabs (altsum W m - altsum W (m + (n - m))%nat))
                         (Qabs (Qopp (altsum_acc (altsum_sgp m) W m (n - m)))) (W m)).
      * apply (qeq_leT' (Qabs (altsum W m - altsum W (m + (n - m))%nat))
                        (Qabs (Qopp (altsum_acc (altsum_sgp m) W m (n - m))))).
        apply qeq_imp_qeqT. apply Qabs_wd. exact Ed.
      * apply (qleT'_trans (Qabs (Qopp (altsum_acc (altsum_sgp m) W m (n - m))))
                           (Qabs (altsum_acc (altsum_sgp m) W m (n - m))) (W m)).
        -- apply (qeq_leT' (Qabs (Qopp (altsum_acc (altsum_sgp m) W m (n - m))))
                           (Qabs (altsum_acc (altsum_sgp m) W m (n - m)))).
           apply qeq_imp_qeqT. apply Qabs_opp.
        -- apply lw0_altseq_rem_le; assumption.
    + apply (lw0_ltT_leT_trans (W m) (eps / 2)%Q eps).
      * apply HN. exact (NatLe_drop N m Hm).
      * apply Qle_to_QleT'. apply (Qlt_le_weak (eps / 2)).
        apply (lw0_mul_lt_one eps (1#2));
          [ apply QltT_to_Qlt; exact Heps | unfold Qlt; simpl; lia ].
  - assert (Hge : (n <= m)%nat) by lia.
    replace (altsum W m) with (altsum W (n + (m - n))%nat) by (f_equal; lia).
    assert (Ed : (altsum W (n + (m - n)) - altsum W n)%Q ==
                 altsum_acc (altsum_sgp n) W n (m - n)).
    { rewrite lw0_altsum_add. ring. }
    apply (lw0_leT'_ltT_trans (Qabs (altsum W (n + (m - n)) - altsum W n))
                              (W n) eps).
    + apply (qleT'_trans (Qabs (altsum W (n + (m - n)) - altsum W n))
                         (Qabs (altsum_acc (altsum_sgp n) W n (m - n))) (W n)).
      * apply (qeq_leT' (Qabs (altsum W (n + (m - n)) - altsum W n))
                        (Qabs (altsum_acc (altsum_sgp n) W n (m - n)))).
        apply qeq_imp_qeqT. apply Qabs_wd. exact Ed.
      * apply lw0_altseq_rem_le; assumption.
    + apply (lw0_ltT_leT_trans (W n) (eps / 2)%Q eps).
      * apply HN. exact (NatLe_drop N n Hn).
      * apply Qle_to_QleT'. apply (Qlt_le_weak (eps / 2)).
        apply (lw0_mul_lt_one eps (1#2));
          [ apply QltT_to_Qlt; exact Heps | unfold Qlt; simpl; lia ].
Qed.

(* ---------- Endpoint functional and the transport of positivity/upper bound ---------- *)
(* lw0_L_of_seq is a placeholder form for module S05; the interface follows the S05 delivery. *)

Definition lw0_L_of_seq (W : nat -> Q) (Hc : cauchy (fun m : nat => altsum W m)) : Real :=
  existT _ (fun m : nat => altsum W m) Hc.

Lemma lw0_proj_L : forall (W : nat -> Q)
                          (Hc : cauchy (fun m : nat => altsum W m)) (n : nat),
  projT1 (lw0_L_of_seq W Hc) n == altsum W n.
Proof. intros W Hc n. unfold lw0_L_of_seq. reflexivity. Qed.

Lemma lw0_proj_zero : forall n : nat, projT1 real_zero n == 0.
Proof. intros n. unfold real_zero. reflexivity. Qed.

Lemma lw0_proj_const : forall (c : Q) (n : nat), projT1 (real_const c) n == c.
Proof. intros c n. unfold real_const. reflexivity. Qed.

(* Positivity transport: nonnegative + decreasing + strict first pair implies 0 < L *)
Lemma lw0_L_pos : forall (W : nat -> Q) (Hc : cauchy (fun m : nat => altsum W m)),
  (forall k, QleT' 0 (W k)) -> (forall k, QleT' (W (Datatypes.S k)) (W k)) ->
  QltT (W 1%nat) (W 0%nat) ->
  real_lt real_zero (lw0_L_of_seq W Hc).
Proof.
  intros W Hc H0 Hd Hlt.
  assert (Hpos : QltT 0 (W 0%nat - W 1%nat)) by (apply lw0_sub_lt0; exact Hlt).
  unfold real_lt. exists ((W 0%nat - W 1%nat) / 2)%Q. split.
  - apply lw0_half_pos. exact Hpos.
  - exists 1%nat. intros n Hn.
    change (projT1 (lw0_L_of_seq W Hc) n - projT1 real_zero n)%Q
      with (altsum W n - 0)%Q.
    apply (lw0_ltT_leT_trans ((W 0%nat - W 1%nat) / 2)%Q (W 0%nat - W 1%nat) (altsum W n - 0)%Q).
    + apply Qlt_to_QltT.
      apply (lw0_mul_lt_one (W 0%nat - W 1%nat) (1#2));
        [ apply QltT_to_Qlt; exact Hpos | unfold Qlt; simpl; lia ].
    + apply (qleT'_trans (W 0%nat + Qopp (W 1%nat)) (altsum W n) (altsum W n - 0)%Q).
      * apply altsum_ge_pair0;
          [ assumption | assumption | apply NatLe_drop; exact Hn ].
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* Upper-bound transport: nonnegative + decreasing + termwise strict decrease implies L < W 0 *)
Lemma lw0_L_upper : forall (W : nat -> Q) (Hc : cauchy (fun m : nat => altsum W m)),
  (forall k, QleT' 0 (W k)) -> (forall k, QleT' (W (Datatypes.S k)) (W k)) ->
  (forall j, QltT (W (Datatypes.S j)) (W j)) ->
  real_lt (lw0_L_of_seq W Hc) (real_const (W 0%nat)).
Proof.
  intros W Hc H0 Hd Hst.
  assert (Hpos : QltT 0 (W 1%nat - W 2%nat)) by (apply lw0_sub_lt0; apply Hst).
  unfold real_lt. exists ((W 1%nat - W 2%nat) / 2)%Q. split.
  - apply lw0_half_pos. exact Hpos.
  - exists 2%nat. intros n Hn.
    destruct n as [|[|m]];
      [ cbn in Hn; inversion Hn
      | cbn in Hn; inversion Hn | ].
    change (projT1 (lw0_L_of_seq W Hc) (Datatypes.S (Datatypes.S m))
            - projT1 (real_const (W 0%nat)) (Datatypes.S (Datatypes.S m)))%Q
      with (altsum W (Datatypes.S (Datatypes.S m)) - W 0%nat)%Q.
    apply (lw0_ltT_leT_trans ((W 1%nat - W 2%nat) / 2)%Q (W 1%nat - W 2%nat)
                             (W 0%nat - altsum W (Datatypes.S (Datatypes.S m)))%Q).
    + apply Qlt_to_QltT.
      apply (lw0_mul_lt_one (W 1%nat - W 2%nat) (1#2));
        [ apply QltT_to_Qlt; exact Hpos | unfold Qlt; simpl; lia ].
    + assert (E : altsum W (Datatypes.S (Datatypes.S m))
                  == (W 0%nat + Qopp (W 1%nat)) + altsum_acc true W 2 m).
      { unfold altsum. rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_T f k m)),
             (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_F f k m)). ring. }
      destruct (lw0_acc_quad W H0 Hd m 2) as [Q1 [Q2 [Q3 Q4]]].
      apply (qleT'_trans (W 1%nat - W 2%nat)
                         (W 1%nat + Qopp (altsum_acc true W 2 m))
                         (W 0%nat - altsum W (Datatypes.S (Datatypes.S m)))).
      * apply qleT'_plus_compat.
        -- apply qleT'_refl.
        -- apply lw0_opp_le_swap. exact Q2.
      * apply qeq_leT'. apply qeq_imp_qeqT. rewrite E. ring.
Qed.

(* ---------- Instance assembly: 0 < L < W 0 for the Niven-type W sequence ---------- *)

Lemma lw0_Wb_seq_nonneg : forall (b q : Q) (n j : nat),
  QleT' 0 b -> QltT 0 q -> QleT' 0 (lw0_Wb b q n j).
Proof.
  intros b q n j Hb Hq.
  apply lw0_Wb_nonneg.
  - exact Hb.
  - apply lw0_QltT_le. exact Hq.
Qed.

Lemma lw0_Wb_seq_decr : forall (b q : Q) (n j : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n (Datatypes.S j)) (lw0_Wb b q n j).
Proof.
  intros b q n j Hb Hq Hq103 Hn.
  apply (qleT'_trans (lw0_Wb b q n (Datatypes.S j))
                     (lw0_Wb b q n j * (25#27)) (lw0_Wb b q n j)).
  - apply lw0_Wb_ratio_bound; assumption.
  - apply (qleT'_trans (lw0_Wb b q n j * (25#27))
                       (lw0_Wb b q n j * 1) (lw0_Wb b q n j)).
    + apply (lw0_qcompat_l (25#27) 1 (lw0_Wb b q n j)).
      * apply Qle_to_QleT'. unfold Qle. simpl. lia.
      * apply lw0_Wb_seq_nonneg; [ exact Hb | exact Hq ].
      * apply Qle_to_QleT'. unfold Qle. simpl. lia.
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* 0 < L(f_n): main piece of positivity transport (b strictly positive: needed by the premise branch of lt01, see the note at lw0_Wb_lt01) *)
Lemma lw0_L_f_n_pos : forall (b q : Q) (n : nat)
                             (Hc : cauchy (fun m : nat => altsum (lw0_Wb b q n) m)),
  QltT 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  real_lt real_zero (lw0_L_of_seq (lw0_Wb b q n) Hc).
Proof.
  intros b q n Hc Hb Hq Hq103 Hn.
  apply (lw0_L_pos (lw0_Wb b q n) Hc).
  - intros j. apply lw0_Wb_seq_nonneg.
    + apply lw0_QltT_le. exact Hb.
    + exact Hq.
  - intros j. apply lw0_Wb_seq_decr.
    + apply lw0_QltT_le. exact Hb.
    + exact Hq.
    + exact Hq103.
    + exact Hn.
  - apply lw0_Wb_lt01; assumption.
Qed.

(* L(f_n) < W 0: main piece of upper-bound transport (b strictly positive: needed by the premise branch of seq_dec_strict) *)
Lemma lw0_L_f_n_upper : forall (b q : Q) (n : nat)
                               (Hc : cauchy (fun m : nat => altsum (lw0_Wb b q n) m)),
  QltT 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  real_lt (lw0_L_of_seq (lw0_Wb b q n) Hc) (real_const (lw0_Wb b q n 0)).
Proof.
  intros b q n Hc Hb Hq Hq103 Hn.
  apply (lw0_L_upper (lw0_Wb b q n) Hc).
  - intros j. apply lw0_Wb_seq_nonneg.
    + apply lw0_QltT_le. exact Hb.
    + exact Hq.
  - intros j. apply lw0_Wb_seq_decr.
    + apply lw0_QltT_le. exact Hb.
    + exact Hq.
    + exact Hq103.
    + exact Hn.
  - intros j. apply lw0_Wb_seq_dec_strict; assumption.
Qed.

(* ---------- The factorial domination chain (an explicit Q upper bound for W 0) ---------- *)

Lemma lw0_Wb0_closed : forall (b q : Q) (n : nat),
  lw0_Wb b q n 0 ==
  q_pow b n * q_pow q (2*n + 2) * lw0_q_of_nat (n + 1) / q_fact (2*n + 2).
Proof.
  intros b q n. unfold lw0_Wb.
  replace (n + 2 * 0 + 1)%nat with (Datatypes.S n)%nat by lia.
  replace (2 * 0 + 1)%nat with 1%nat by lia.
  replace (2 * n + 2 * 0 + 2)%nat with (2*n + 2)%nat by lia.
  rewrite !lw0_q_fact_step.
  replace (Datatypes.S n)%nat with (n + 1)%nat by lia.
  change (q_fact 0) with 1%Q.
  replace (lw0_q_of_nat 1 * 1)%Q with 1%Q by reflexivity.
  assert (E1 : (q_fact n * 1 * q_fact (2*n + 2))%Q ==
               (q_fact n * q_fact (2*n + 2))%Q) by ring.
  rewrite E1.
  unfold Qdiv.
  assert (HC : q_fact n * / (q_fact n * q_fact (2*n + 2)) == / q_fact (2*n + 2)).
  { rewrite (Qinv_mult_distr (q_fact n) (q_fact (2*n + 2))).
    rewrite (Qmult_assoc (q_fact n) (/ (q_fact n)) (/ (q_fact (2*n + 2)))).
    rewrite (Qmult_inv_r (q_fact n) (lw0_q_fact_ne0 n)).
    ring. }
  rewrite <- HC. ring.
Qed.

Lemma lw0_Wb0_upper : forall (b q : Q) (n : nat),
  QleT' 0 b -> QltT 0 b -> QleT' 0 q -> QleT' q (10/3) ->
  QleT' (lw0_Wb b q n 0)
        (q_pow b n * q_pow (10/3) (2*n + 2) * lw0_q_of_nat (n + 1)
                / q_fact (2*n + 2)).
Proof.
  intros b q n Hb0 Hbp Hq0 Hq103.
  apply (qleT'_trans (lw0_Wb b q n 0)
                     (q_pow b n * q_pow q (2*n + 2) * lw0_q_of_nat (n + 1) / q_fact (2*n + 2))
                     (q_pow b n * q_pow (10/3) (2*n + 2) * lw0_q_of_nat (n + 1)
                            / q_fact (2*n + 2))).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply lw0_Wb0_closed.
  - unfold Qdiv.
    apply (lw0_qcompat4 (q_pow b n * q_pow q (2*n + 2) * lw0_q_of_nat (n + 1))
                        (q_pow b n * q_pow (10/3) (2*n + 2) * lw0_q_of_nat (n + 1))
                        (/ q_fact (2*n + 2)) (/ q_fact (2*n + 2))).
    + apply lw0_qmul_le0T.
      * apply lw0_qmul_le0T;
          [ apply lw0_q_pow_nonnegT; exact Hb0
          | apply lw0_q_pow_nonnegT; exact Hq0 ].
      * apply lw0_q_of_nat_nonneg.
    + apply (lw0_qcompat4 (q_pow b n * q_pow q (2*n + 2))
                          (q_pow b n * q_pow (10/3) (2*n + 2))
                          (lw0_q_of_nat (n + 1)) (lw0_q_of_nat (n + 1))).
      * apply lw0_qmul_le0T;
          [ apply lw0_q_pow_nonnegT; exact Hb0
          | apply lw0_q_pow_nonnegT; exact Hq0 ].
      * apply (lw0_qcompat4 (q_pow b n) (q_pow b n)
                            (q_pow q (2*n + 2)) (q_pow (10/3) (2*n + 2))).
        -- apply lw0_q_pow_nonnegT; exact Hb0.
        -- apply qleT'_refl.
        -- apply lw0_q_pow_nonnegT; exact Hq0.
        -- apply lw0_q_pow_mono_base; assumption.
      * apply lw0_q_of_nat_nonneg.
      * apply qleT'_refl.
    + apply lw0_QltT_le. apply Qlt_to_QltT. apply Qinv_lt_0_compat.
      exact (QltT_to_Qlt _ _ (q_fact_pos (2*n + 2))).
    + apply qleT'_refl.
Qed.

Lemma lw0_Wb0_dominated : forall (b q : Q) (n : nat),
  QleT' 0 b -> QltT 0 b -> QleT' 0 q -> QleT' q (10/3) ->
  QleT' (lw0_Wb b q n 0)
        (q_pow b n * q_pow (10/3) (2*n + 2) * lw0_q_of_nat (n + 1)
                / q_pow (lw0_q_of_nat (n + 1)) (n + 1)).
Proof.
  intros b q n Hb0 Hbp Hq0 Hq103.
  apply (qleT'_trans (lw0_Wb b q n 0)
          (q_pow b n * q_pow (10/3) (2*n + 2) * lw0_q_of_nat (n + 1)
           / q_fact (2*n + 2))
          (q_pow b n * q_pow (10/3) (2*n + 2) * lw0_q_of_nat (n + 1)
           / q_pow (lw0_q_of_nat (n + 1)) (n + 1))).
  - apply lw0_Wb0_upper; assumption.
  - apply lw0_div_le_mono.
    + apply Qlt_to_QltT. apply Qmult_lt_0_compat.
      * apply QltT_to_Qlt. apply qmult_ltT_0_compat.
        -- apply lw0_q_pow_pos; exact Hbp.
        -- assert (Hc103 : QltT 0 (10#3)) by (apply Qlt_to_QltT; unfold Qlt; simpl; lia).
           exact (lw0_q_pow_pos (10#3) (2*n + 2) Hc103).
      * apply QltT_to_Qlt. apply lw0_q_of_nat_lt0T. lia.
    + apply lw0_q_pow_pos. apply lw0_q_of_nat_lt0T. lia.
    + assert (Hgrow := lw0_fact_lower_growth (2*n + 2)%nat).
      replace (2 * n + 2)%nat with (2 * (n + 1))%nat in Hgrow by lia.
      rewrite Nat.div2_double in Hgrow.
      replace (2 * (n + 1))%nat with (2 * n + 2)%nat in Hgrow by lia.
      exact Hgrow.
Qed.

(* ---------- Two-range split lower bound of the factorial ---------- *)

(* Additivity of exponents for powers: x^(m+n) == x^m·x^n, for the exponent split of the domination chain. *)
Lemma lw0_q_pow_add : forall (x : Q) (m n : nat),
  q_pow x (m + n)%nat == q_pow x m * q_pow x n.
Proof.
  intros x m n. induction n as [| n IH].
  - rewrite Nat.add_0_r, Qmult_1_r. reflexivity.
  - replace (m + Datatypes.S n)%nat with (Datatypes.S (m + n))%nat by lia.
    rewrite !(fun x n0 => qeqT_imp_qeq _ _ (q_pow_succ x n0)), IH. ring.
Qed.

(** Two-range split lower bound of the factorial: for every natural m,
    (m+1)^m · (m/2)^(m/2) <= (2m)!. Mathematical content: the factor table of (2m)! splits at m into
    a head and a tail segment; the tail segment (m+1)···(2m) has m factors, each at least m+1, and the
    head segment m! is dominated by the half-base power. Proof strategy: the tail segment goes through
    the factor-table split and a factor-wise power comparison, the head segment uses the factorial half
    lower bound directly, and the two lower bounds are combined by multiplicativity and monotonicity. *)
Lemma lw0_qfact_split_lower : forall m : nat,
  QleT' (q_pow (lw0_q_of_nat (Datatypes.S m)) m
         * q_pow (lw0_q_of_nat (Nat.div2 m)) (Nat.div2 m))%Q
        (q_fact (2 * m)%nat).
Proof.
  intro m.
  pose proof (lw0_fact_range_ge_pow m m) as Htail.
  pose proof (lw0_fact_lower_growth m) as Hhead.
  assert (Hrpos : Qle 0 (lw0_fact_range m m)).
  { apply (Qle_trans 0%Q (q_pow (lw0_q_of_nat (Datatypes.S m)) m)
                     (lw0_fact_range m m)).
    - exact (QleT'_to_Qle _ _ (q_pow_nonneg (lw0_q_of_nat (Datatypes.S m)) m
               (lw0_q_of_nat_nonneg (Datatypes.S m)))).
    - exact (QleT'_to_Qle _ _ Htail). }
  apply (qleT'_trans _
          (lw0_fact_range m m * q_pow (lw0_q_of_nat (Nat.div2 m)) (Nat.div2 m))%Q).
  - apply Qle_to_QleT'. apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Htail).
    + exact (QleT'_to_Qle _ _ (q_pow_nonneg (lw0_q_of_nat (Nat.div2 m)) (Nat.div2 m)
               (lw0_q_of_nat_nonneg (Nat.div2 m)))).
  - apply Qle_to_QleT'.
    replace (2 * m)%nat with (m + m)%nat by lia.
    rewrite lw0_q_fact_split.
    rewrite (Qmult_comm (lw0_fact_range m m)
                        (q_pow (lw0_q_of_nat (Nat.div2 m)) (Nat.div2 m))).
    apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Hhead).
    + exact Hrpos.
Qed.

(* Monotonicity of constant functions: QleT' x y implies real_le (const x) (const y) *)
Lemma lw0_real_const_le : forall x y : Q, QleT' x y -> real_le (real_const x) (real_const y).
Proof.
  intros x y H.
  destruct (Qlt_le_dec x y) as [Hlt | Hge].
  - apply inl. unfold real_lt. exists ((y - x) / 2)%Q. split.
    + apply lw0_half_pos.
      apply Qlt_to_QltT. lra.
    + exists 1%nat. intros n Hn.
      change (projT1 (real_const y) n - projT1 (real_const x) n)%Q with (y - x)%Q.
      apply (lw0_ltT_leT_trans ((y - x) / 2) (y - x) (y - x)).
      * apply Qlt_to_QltT.
        apply (lw0_mul_lt_one (y - x) (1#2));
          [ lra | unfold Qlt; simpl; lia ].
      * apply qleT'_refl.
  - apply inr. unfold real_eq.
    assert (Hxy : x == y) by (apply Qle_antisym; [ apply QleT'_to_Qle; exact H | exact Hge ]).
    intros eps Heps. exists 0%nat. intros m Hm.
    change (projT1 (real_const x) m - projT1 (real_const y) m)%Q with (x - y)%Q.
    apply (altsum_qltT_shift_l 0 eps (Qabs (x - y))).
    + rewrite Hxy. assert (Ez : (y - y)%Q == 0) by ring.
      rewrite Ez. reflexivity.
    + exact Heps.
Qed.

(* ---------- Vanishing witness (W_j to 0, explicit Z-threshold form) ---------- *)
(* Threshold N := Z.to_nat (Z.succ (Qceiling (25·W_0/(2·eps)))), the recipe following the
   PiEnvelope:576 precedent (Qle_ceiling / Qle_lt_trans / Z.succ / lia-zify). Bernoulli c:=27/25
   multiply-through: lw0_geom_lin_lb (on file) gives (27/25)^j >= 1+2j/25 >= 2j/25, and lw0_inv_le
   converts to reciprocals giving (25/27)^j <= 25/(2j); the reciprocal-power bridge uses
   lw0_q_pow_mult + lw0_q_pow_one (on file), the tail segment is collected by lw0_div_lt in division
   form; carried by QleT'/QltT throughout, and Qeq rewriting is used only in regions where the goal is
   a Qeq. *)
Lemma lw0_Wb_vanish : forall (b q : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall j : nat, (N <= j)%nat -> QltT (lw0_Wb b q n j) eps).
Proof.
  intros b q n Hb Hq Hq103 Hn eps Heps.
  assert (HW0pos : QltT 0 (lw0_Wb b q n 0)) by (apply lw0_Wb_pos; assumption).
  assert (Hpowinv : forall k : nat, q_pow (25#27) k * q_pow (27#25) k == 1%Q).
  { intro k.
    assert (E1 : (25#27) * (27#25) == 1%Q) by reflexivity.
    rewrite (lw0_q_pow_mult (25#27) (27#25) k), E1. apply lw0_q_pow_one. }
  assert (HTpos : QltT 0 ((25 * lw0_Wb b q n 0) / (2 * eps))).
  { apply Qlt_to_QltT. unfold Qdiv. apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat;
        [ unfold Qlt; simpl; lia | apply QltT_to_Qlt; exact HW0pos ].
    - apply Qinv_lt_0_compat. apply Qmult_lt_0_compat;
        [ unfold Qlt; simpl; lia | apply QltT_to_Qlt; exact Heps ]. }
  assert (Hcq : Qle 0 (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)) # 1)).
  { apply (Qle_trans 0 ((25 * lw0_Wb b q n 0) / (2 * eps))
                      (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)) # 1)).
    - apply (Qlt_le_weak 0). apply QltT_to_Qlt. exact HTpos.
    - apply Qle_ceiling. }
  assert (Hcpos : (0 <= Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)))%Z).
  { unfold Qle in Hcq. simpl in Hcq. lia. }
  exists (Z.to_nat (Z.succ (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps))))).
  intros j HjN. destruct j as [| j']. lia.
  assert (Hgeo : QleT' (lw0_Wb b q n (Datatypes.S j'))
                       (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j')))
    by (apply lw0_Wb_geo_le;
        [ apply lw0_QltT_le; exact Hb | exact Hq | exact Hq103 | exact Hn ]).
  assert (HCpos : QltT 0 (q_pow (27#25) (Datatypes.S j')))
    by (apply lw0_q_pow_pos; apply Qlt_to_QltT; unfold Qlt; simpl; lia).
  assert (Hc2725 : QleT' 1 (27#25)) by (apply Qle_to_QleT'; unfold Qle; simpl; lia).
  (* Bernoulli: 2j/25 <= (27/25)^j (j = S j' >= 1) *)
  assert (Hbern : QleT' (lw0_q_of_nat (Datatypes.S j') * (2#25))
                        (q_pow (27#25) (Datatypes.S j'))).
  { apply (qleT'_trans (lw0_q_of_nat (Datatypes.S j') * (2#25))
                       (1 + lw0_q_of_nat (Datatypes.S j') * (2#25))
                       (q_pow (27#25) (Datatypes.S j'))).
    - apply Qle_to_QleT'. lra.
    - exact (lw0_geom_lin_lb (27#25) (Datatypes.S j') Hc2725). }
  assert (Hxpos : QltT 0 (lw0_q_of_nat (Datatypes.S j') * (2#25)))
    by (apply qmult_ltT_0_compat;
        [ apply lw0_q_of_nat_lt0T; lia
        | apply Qlt_to_QltT; unfold Qlt; simpl; lia ]).
  (* Reciprocal comparison: (25/27)^j == /(27/25)^j <= /(2j/25) *)
  assert (HC0 : q_pow (27#25) (Datatypes.S j') == 0 -> False)
    by (intro HC0q; exact (match qltT_not_eq_zero (q_pow (27#25) (Datatypes.S j')) HCpos (qeq_imp_qeqT _ _ HC0q) with end)).
  assert (EP : q_pow (25#27) (Datatypes.S j') == / (q_pow (27#25) (Datatypes.S j'))).
  { apply (Qeq_trans _ (q_pow (25#27) (Datatypes.S j') *
                        (q_pow (27#25) (Datatypes.S j') * / (q_pow (27#25) (Datatypes.S j'))))).
    - rewrite (Qmult_inv_r (q_pow (27#25) (Datatypes.S j')) HC0). ring.
    - rewrite (Qmult_assoc (q_pow (25#27) (Datatypes.S j'))
                           (q_pow (27#25) (Datatypes.S j'))
                           (/ (q_pow (27#25) (Datatypes.S j')))),
              (Hpowinv (Datatypes.S j')). ring. }
  assert (Hinv2 : QleT' (/ (q_pow (27#25) (Datatypes.S j')))
                        (/ (lw0_q_of_nat (Datatypes.S j') * (2#25))))
    by (apply lw0_inv_le; [ exact Hxpos | exact HCpos | exact Hbern ]).
  assert (Hgeow : QleT' (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j'))
                        (lw0_Wb b q n 0 * / (lw0_q_of_nat (Datatypes.S j') * (2#25)))).
  { apply (lw0_qcompat_l (q_pow (25#27) (Datatypes.S j'))
                         (/ (lw0_q_of_nat (Datatypes.S j') * (2#25)))
                         (lw0_Wb b q n 0)).
    - apply (qleT'_trans (q_pow (25#27) (Datatypes.S j'))
                         (/ (q_pow (27#25) (Datatypes.S j')))
                         (/ (lw0_q_of_nat (Datatypes.S j') * (2#25)))).
      + apply qeq_leT'. apply qeq_imp_qeqT. exact EP.
      + exact Hinv2.
    - apply lw0_QltT_le. exact HW0pos.
    - apply lw0_QltT_le. apply lw0_q_pow_pos. apply Qlt_to_QltT. unfold Qlt. simpl. lia. }
  (* Threshold multiply-through: T := 25·W_0/(2·eps); j >= N implies T < j implies 25·W_0 < 2j·eps *)
  assert (Hstep : Qlt ((25 * lw0_Wb b q n 0) / (2 * eps))
                      ((Z.succ (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)))) # 1)).
  { apply (Qle_lt_trans ((25 * lw0_Wb b q n 0) / (2 * eps))
                        (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)) # 1)
                        ((Z.succ (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)))) # 1)).
    - apply Qle_ceiling.
    - unfold Qlt, Qle. simpl. lia. }
  assert (Hzlt : (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps))
                  < Z.of_nat (Datatypes.S j'))%Z) by lia.
  assert (Hle2 : Qle ((Z.succ (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)))) # 1)
                     ((Z.of_nat (Datatypes.S j')) # 1))
    by (unfold Qle; simpl; lia).
  assert (Hlt0 : Qlt ((25 * lw0_Wb b q n 0) / (2 * eps))
                     ((Z.of_nat (Datatypes.S j')) # 1)).
  { apply (Qlt_le_trans ((25 * lw0_Wb b q n 0) / (2 * eps))
                        ((Z.succ (Qceiling ((25 * lw0_Wb b q n 0) / (2 * eps)))) # 1)
                        ((Z.of_nat (Datatypes.S j')) # 1));
      [ exact Hstep | exact Hle2 ]. }
  assert (Heps2 : Qlt 0 (2 * eps)).
  { apply Qmult_lt_0_compat.
    - unfold Qlt; simpl; lia.
    - apply QltT_to_Qlt; exact Heps. }
  assert (HE0 : (2 * eps) == 0 -> False)
    by (intro HE0q; exact (match qltT_not_eq_zero (2 * eps) (Qlt_to_QltT _ _ Heps2) (qeq_imp_qeqT _ _ HE0q) with end)).
  assert (Eprod : ((25 * lw0_Wb b q n 0) * / (2 * eps)) * (2 * eps)
                  == 25 * lw0_Wb b q n 0).
  { rewrite <- (Qmult_assoc (25 * lw0_Wb b q n 0) (/ (2 * eps)) (2 * eps)).
    rewrite (Qmult_comm (/ (2 * eps)) (2 * eps)), (Qmult_inv_r (2 * eps) HE0). ring. }
  assert (Hmul : Qlt (25 * lw0_Wb b q n 0)
                     (((Z.of_nat (Datatypes.S j')) # 1) * (2 * eps))).
  { setoid_replace (25 * lw0_Wb b q n 0)
      with (((25 * lw0_Wb b q n 0) * / (2 * eps)) * (2 * eps))
      by (apply Qeq_sym; exact Eprod).
    apply (Qmult_lt_compat_r ((25 * lw0_Wb b q n 0) * / (2 * eps))
                             ((Z.of_nat (Datatypes.S j')) # 1) (2 * eps) Heps2 Hlt0). }
  assert (Ec : (/ (2#25))%Q == 25 * / 2) by reflexivity.
  assert (EA1 : lw0_q_of_nat (Datatypes.S j') == (Z.of_nat (Datatypes.S j')) # 1)
    by reflexivity.
  assert (Efin : lw0_Wb b q n 0 * / (lw0_q_of_nat (Datatypes.S j') * (2#25))
                 == (25 * lw0_Wb b q n 0) * / (2 * lw0_q_of_nat (Datatypes.S j'))).
  { rewrite (Qinv_mult_distr (lw0_q_of_nat (Datatypes.S j')) (2#25)), Ec,
            (Qinv_mult_distr 2 (lw0_q_of_nat (Datatypes.S j'))). ring. }
  assert (Hbridge : QleT' (((Z.of_nat (Datatypes.S j')) # 1) * (2 * eps))
                          (eps * (2 * lw0_q_of_nat (Datatypes.S j')))).
  { apply qeq_leT'. apply qeq_imp_qeqT. rewrite <- EA1. ring. }
  assert (Hdiv : QltT ((25 * lw0_Wb b q n 0) / (2 * lw0_q_of_nat (Datatypes.S j'))) eps).
  { apply lw0_div_lt.
    - apply qmult_ltT_0_compat.
      + apply Qlt_to_QltT. unfold Qlt. simpl. lia.
      + apply lw0_q_of_nat_lt0T. lia.
    - apply (lw0_ltT_leT_trans (25 * lw0_Wb b q n 0)
                               (((Z.of_nat (Datatypes.S j')) # 1) * (2 * eps))
                               (eps * (2 * lw0_q_of_nat (Datatypes.S j')))).
      + apply Qlt_to_QltT. exact Hmul.
      + exact Hbridge. }
  apply (lw0_leT'_ltT_trans (lw0_Wb b q n (Datatypes.S j'))
                            ((25 * lw0_Wb b q n 0) / (2 * lw0_q_of_nat (Datatypes.S j')))
                            eps).
  - apply (qleT'_trans (lw0_Wb b q n (Datatypes.S j'))
                       (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j'))
                       ((25 * lw0_Wb b q n 0) / (2 * lw0_q_of_nat (Datatypes.S j')))).
    + exact Hgeo.
    + apply (qleT'_trans (lw0_Wb b q n 0 * q_pow (25#27) (Datatypes.S j'))
                         (lw0_Wb b q n 0 * / (lw0_q_of_nat (Datatypes.S j') * (2#25)))
                         ((25 * lw0_Wb b q n 0) / (2 * lw0_q_of_nat (Datatypes.S j')))).
      * exact Hgeow.
      * apply qeq_leT'. apply qeq_imp_qeqT. exact Efin.
  - exact Hdiv.
Qed.

(* Closed-loop Cauchy witness: instantiate lw0_altseq_cauchy (W := lw0_Wb b q n);
   the conclusion form of the vanishing witness (a sigT + Nat.le bound) feeds its third premise
   directly, so the alternating partial sums form a Cauchy sequence. *)
Corollary lw0_Wb_altseq_cauchy : forall (b q : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10/3) -> (2 <= n)%nat ->
  cauchy (fun m : nat => altsum (lw0_Wb b q n) m).
Proof.
  intros b q n Hb Hq Hq103 Hn.
  apply (lw0_altseq_cauchy (lw0_Wb b q n)).
  - intros k. apply lw0_Wb_seq_nonneg; [ apply lw0_QltT_le; exact Hb | exact Hq ].
  - intros k. apply lw0_Wb_seq_decr;
      [ apply lw0_QltT_le; exact Hb | exact Hq | exact Hq103 | exact Hn ].
  - intros eps Heps. apply lw0_Wb_vanish; assumption.
Qed.


(* ================= Section 4: the endpoint functional and the antiderivative construction ================= *)
(* Section body source: LW0Endpoint.v, current state 2080 lines, md5
   cb265ac19710f678dcd3b60912686d73 (the S05 fully closed version), captured on 2026 09 29. Embedded
   adaptation face: QPoly is supplied by Section 1 of this file (the qpoly notation at the end of
   Section 1); the Require face, the extraction face and the axiom self-audit face are merged into the
   file-level tail section. Re-verify against the S05 finalized version by the triple. *)

(* Interface adapter shell: the contract name qpoly for the actual product QPoly. *)

(* ------------------------------------------------------------------ *)
(* Interface gap self-supplied pieces (reserved at _tlw06_ :119: S04 did not deliver qpoly_zero/qpoly_opp,  *)
(* supplied within this file). *)
(* ------------------------------------------------------------------ *)

Definition qpoly_zero : qpoly := nil.

Fixpoint qpoly_opp (p : qpoly) : qpoly :=
  match p with
  | nil => nil
  | cons a p' => cons (- a)%Q (qpoly_opp p')
  end.

(* ------------------------------------------------------------------ *)
(* Division factor-cancelling helper: the divisor is always of the form (z # 1), so no nonzero premise is needed. *)
(* ------------------------------------------------------------------ *)

(* The inverse of (z # 1) returns to 1 for positive integer denominators; the premise (0 < z)%Z is discharged *)
(* at every use site because the divisor is Z.of_nat (S k) (k : nat is always positive). *)
Lemma lw0_q_int_inv : forall z : Z, (0 < z)%Z -> (z # 1) * (/ (z # 1)) == 1.
Proof.
  intros z Hz.
  unfold Qeq, Qmult, Qinv.
  destruct z; simpl; try ring; lia.
Qed.

Lemma lw0_q_div_int_mul : forall (z : Z) (a : Q),
  (0 < z)%Z -> (z # 1) * (a / (z # 1)) == a.
Proof.
  intros z a Hz.
  change (a / (z # 1)) with (a * / (z # 1)).
  rewrite (Qmult_assoc (z # 1) a (/ (z # 1))).
  rewrite (Qmult_comm (z # 1) a).
  rewrite <- (Qmult_assoc a (z # 1) (/ (z # 1))).
  rewrite (lw0_q_int_inv z Hz).
  ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Term-by-term antiderivative: the recursion carries the degree index k (the layer-j coefficient is divided by j+k+1). *)
(* Mathematical form: lw0_qp_ai p k = sum_j p_j t^j/(j+k+1); lw0_qp_antideriv p *)
(* = cons 0 (lw0_qp_ai p 0) = sum_j p_j t^{j+1}/(j+1). *)
(* ------------------------------------------------------------------ *)

Fixpoint lw0_qp_ai (p : qpoly) (k : nat) : qpoly :=
  match p with
  | nil => nil
  | cons a p' => cons (a / (Z.of_nat (S k) # 1)) (lw0_qp_ai p' (S k))
  end.

Definition lw0_qp_antideriv (p : qpoly) : qpoly := cons 0 (lw0_qp_ai p 0).

(* Evaluation basis: Horner expansion layer by layer. *)
Lemma lw0_qp_ai_cons_eval : forall a p k x,
  qpoly_eval (lw0_qp_ai (cons a p) k) x ==
  a / (Z.of_nat (S k) # 1) + x * qpoly_eval (lw0_qp_ai p (S k)) x.
Proof.
  intros a p k x.
  change (lw0_qp_ai (cons a p) k)
    with (cons (a / (Z.of_nat (S k) # 1)) (lw0_qp_ai p (S k))).
  change (qpoly_eval (cons (a / (Z.of_nat (S k) # 1)) (lw0_qp_ai p (S k))) x)
    with (a / (Z.of_nat (S k) # 1)
            + x * qpoly_eval (lw0_qp_ai p (S k)) x).
  reflexivity.
Qed.

(* Evaluation of the all-zero list: 0/(k+1) cancels against 0. *)
Lemma lw0_qp_ai_zero_head_eval : forall p k x,
  qpoly_eval (lw0_qp_ai (cons 0 p) k) x == x * qpoly_eval (lw0_qp_ai p (S k)) x.
Proof.
  intros p k x.
  rewrite (lw0_qp_ai_cons_eval 0 p k x).
  assert (Hz : 0 / (Z.of_nat (S k) # 1) == 0) by (unfold Qdiv; ring).
  rewrite Hz.
  ring.
Qed.

(* Additivity of evaluation: induction on the first argument, the integrated list, with the degree index increasing layer by layer. *)
Lemma lw0_qp_ai_add : forall p q k x,
  qpoly_eval (lw0_qp_ai (qpoly_add p q) k) x ==
  qpoly_eval (lw0_qp_ai p k) x + qpoly_eval (lw0_qp_ai q k) x.
Proof.
  induction p as [|a p IH]; intros q k x.
  - simpl. ring.
  - destruct q as [|b q].
    + change (qpoly_add (cons a p) nil) with (cons a p).
      change (qpoly_eval (lw0_qp_ai nil k) x) with (0%Q).
      ring.
    + change (qpoly_add (cons a p) (cons b q))
        with (cons (a + b) (qpoly_add p q)).
      rewrite (lw0_qp_ai_cons_eval (a + b) (qpoly_add p q) k x).
      rewrite (lw0_qp_ai_cons_eval a p k x).
      rewrite (lw0_qp_ai_cons_eval b q k x).
      rewrite (IH q (S k) x).
      change ((a + b) / (Z.of_nat (S k) # 1))
        with ((a + b) * / (Z.of_nat (S k) # 1)).
      change (a / (Z.of_nat (S k) # 1))
        with (a * / (Z.of_nat (S k) # 1)).
      change (b / (Z.of_nat (S k) # 1))
        with (b * / (Z.of_nat (S k) # 1)).
      ring.
Qed.

(* Homogeneity of evaluation under scalar multiplication. *)
Lemma lw0_qp_ai_scalar : forall c p k x,
  qpoly_eval (lw0_qp_ai (qpoly_scalar c p) k) x ==
  c * qpoly_eval (lw0_qp_ai p k) x.
Proof.
  intros c p.
  induction p as [|a p IH]; intros k x.
  - simpl. ring.
  - change (qpoly_scalar c (cons a p)) with (cons (c * a) (qpoly_scalar c p)).
    rewrite (lw0_qp_ai_cons_eval (c * a) (qpoly_scalar c p) k x).
    rewrite (lw0_qp_ai_cons_eval a p k x).
    rewrite IH.
    change ((c * a) / (Z.of_nat (S k) # 1))
      with ((c * a) * / (Z.of_nat (S k) # 1)).
    change (a / (Z.of_nat (S k) # 1))
      with (a * / (Z.of_nat (S k) # 1)).
    ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Induction core of the right-inverse law: the weighted identity between an integral slice and its derivative (the degree-index family). *)
(* Mathematical content: (k+1)·t^k·A_k(t) + t^{k+1}·A_k'(t) = t^k·p(t), where *)
(* A_k := lw0_qp_ai p k. The cons layer meets the inductive step at the index k+1 exactly. *)
(* ------------------------------------------------------------------ *)

Lemma lw0_qp_ai_deriv_pair : forall p k x,
  (Z.of_nat (S k) # 1) * q_pow x k * qpoly_eval (lw0_qp_ai p k) x
  + q_pow x (S k) * qpoly_eval (qpoly_deriv (lw0_qp_ai p k)) x
  == q_pow x k * qpoly_eval p x.
Proof.
  induction p as [|a p IH]; intros k x.
  - simpl. ring.
  - assert (Hpos : (0 < Z.of_nat (S k))%Z) by lia.
    assert (Hz : (Z.of_nat (S k) # 1) * (a / (Z.of_nat (S k) # 1)) == a)
      by exact (lw0_q_div_int_mul (Z.of_nat (S k)) a Hpos).
    assert (Hn : Z.of_nat (S (S k)) = (Z.of_nat (S k) + 1)%Z) by lia.
    assert (Hz2 : ((Z.of_nat (S k) # 1)%Q + 1)%Q
                  == (Z.of_nat (S (S k)) # 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn; lia).
    assert (Hf := IH (S k) x).
    rewrite <- Hz2 in Hf.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (S k))) in Hf.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x k)) in Hf.
    rewrite (lw0_qp_ai_cons_eval a p k x).
    change (qpoly_deriv (cons (a / (Z.of_nat (S k) # 1)) (lw0_qp_ai p (S k))))
      with (qpoly_add (lw0_qp_ai p (S k))
              (cons 0 (qpoly_deriv (lw0_qp_ai p (S k))))).
    rewrite (qpoly_eval_add (lw0_qp_ai p (S k))
               (cons 0 (qpoly_deriv (lw0_qp_ai p (S k)))) x).
    change (qpoly_eval (cons 0 (qpoly_deriv (lw0_qp_ai p (S k)))) x)
      with (0 + x * qpoly_eval (qpoly_deriv (lw0_qp_ai p (S k))) x).
    change (q_pow x (S k)) with (x * q_pow x k).
    change (qpoly_eval (cons a p) x) with (a + x * qpoly_eval p x).
    assert (Hd : (Z.of_nat (S k) # 1) * q_pow x k
                   * (a / (Z.of_nat (S k) # 1)
                      + x * qpoly_eval (lw0_qp_ai p (S k)) x)
                 == q_pow x k * a
                    + (Z.of_nat (S k) # 1) * q_pow x k * x
                      * qpoly_eval (lw0_qp_ai p (S k)) x).
    { transitivity ((Z.of_nat (S k) # 1) * q_pow x k
                      * (a / (Z.of_nat (S k) # 1))
                    + (Z.of_nat (S k) # 1) * q_pow x k * x
                      * qpoly_eval (lw0_qp_ai p (S k)) x)%Q.
      - ring.
      - rewrite <- (Qmult_assoc (Z.of_nat (S k) # 1) (q_pow x k)
                      (a / (Z.of_nat (S k) # 1))).
        rewrite (Qmult_comm (q_pow x k) (a / (Z.of_nat (S k) # 1))).
        rewrite (Qmult_assoc (Z.of_nat (S k) # 1) (a / (Z.of_nat (S k) # 1))
                   (q_pow x k)).
        rewrite Hz.
        ring. }
    rewrite Hd.
    assert (Hg : q_pow x k * a
                 + x * q_pow x k * (((Z.of_nat (S k) # 1)%Q + 1)
                                      * qpoly_eval (lw0_qp_ai p (S k)) x
                                      + x * qpoly_eval (qpoly_deriv (lw0_qp_ai p (S k))) x)
                 == q_pow x k * a + x * q_pow x k * qpoly_eval p x).
    { rewrite <- Hf. ring. }
    transitivity (q_pow x k * a
                    + x * q_pow x k * (((Z.of_nat (S k) # 1)%Q + 1)
                                         * qpoly_eval (lw0_qp_ai p (S k)) x
                                         + x * qpoly_eval (qpoly_deriv (lw0_qp_ai p (S k))) x))%Q.
    { ring. }
    { rewrite Hg. ring. }
Qed.

(* Right-inverse law: integrate first, differentiate after; restored pointwise. *)
Lemma lw0_qp_antideriv_deriv : forall p x,
  qpoly_eval (qpoly_deriv (lw0_qp_antideriv p)) x == qpoly_eval p x.
Proof.
  intros p x.
  unfold lw0_qp_antideriv.
  change (qpoly_deriv (cons 0 (lw0_qp_ai p 0)))
    with (qpoly_add (lw0_qp_ai p 0) (cons 0 (qpoly_deriv (lw0_qp_ai p 0)))).
  rewrite (qpoly_eval_add (lw0_qp_ai p 0)
             (cons 0 (qpoly_deriv (lw0_qp_ai p 0))) x).
  change (qpoly_eval (cons 0 (qpoly_deriv (lw0_qp_ai p 0))) x)
    with (0 + x * qpoly_eval (qpoly_deriv (lw0_qp_ai p 0)) x).
  assert (Hk := lw0_qp_ai_deriv_pair p 0 x).
  assert (Hz1 : (Z.of_nat (S 0) # 1)%Q == 1) by reflexivity.
  assert (H1 : q_pow x 0 == 1) by reflexivity.
  assert (Hs : q_pow x (S 0) == x).
  { change (q_pow x (S 0)) with (x * q_pow x 0).
    change (q_pow x 0) with 1.
    ring. }
  rewrite Hz1 in Hk.
  rewrite H1 in Hk.
  rewrite Hs in Hk.
  transitivity (1 * 1 * qpoly_eval (lw0_qp_ai p 0) x
                + x * qpoly_eval (qpoly_deriv (lw0_qp_ai p 0)) x)%Q.
  { ring. }
  { rewrite Hk. ring. }
Qed.

(* ------------------------------------------------------------------ *)
(* Induction core of the Newton-Leibniz law: the integral identity of the derivative slice (the degree-index family). *)
(* Mathematical content: t^{k+2}·B_{k+1}(t) + (k+1)·t^{k+1}·A_k(t) = t^{k+1}·p(t), *)
(* where A_k := ai p k and B_{k+1} := ai (deriv p) (S k). *)
(* ------------------------------------------------------------------ *)

Lemma lw0_qp_ai_deriv_ft : forall p k x,
  q_pow x (S (S k)) * qpoly_eval (lw0_qp_ai (qpoly_deriv p) (S k)) x
  + (Z.of_nat (S k) # 1) * q_pow x (S k) * qpoly_eval (lw0_qp_ai p k) x
  == q_pow x (S k) * qpoly_eval p x.
Proof.
  induction p as [|a p IH]; intros k x.
  - simpl. ring.
  - assert (Hpos : (0 < Z.of_nat (S k))%Z) by lia.
    assert (Hz : (Z.of_nat (S k) # 1) * (a / (Z.of_nat (S k) # 1)) == a)
      by exact (lw0_q_div_int_mul (Z.of_nat (S k)) a Hpos).
    assert (Hn : Z.of_nat (S (S k)) = (Z.of_nat (S k) + 1)%Z) by lia.
    assert (Hz2 : ((Z.of_nat (S k) # 1)%Q + 1)%Q
                  == (Z.of_nat (S (S k)) # 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn; lia).
    assert (Hf := IH (S k) x).
    rewrite <- Hz2 in Hf.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (S (S k)))) in Hf.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (S k))) in Hf.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x k)) in Hf.
    change (qpoly_deriv (cons a p))
      with (qpoly_add p (cons 0 (qpoly_deriv p))).
    rewrite (lw0_qp_ai_add p (cons 0 (qpoly_deriv p)) (S k) x).
    change (lw0_qp_ai (cons 0 (qpoly_deriv p)) (S k))
      with (cons (0 / (Z.of_nat (S (S k)) # 1))
              (lw0_qp_ai (qpoly_deriv p) (S (S k)))).
    change (qpoly_eval
              (cons (0 / (Z.of_nat (S (S k)) # 1))
                 (lw0_qp_ai (qpoly_deriv p) (S (S k)))) x)
      with (0 / (Z.of_nat (S (S k)) # 1)
              + x * qpoly_eval (lw0_qp_ai (qpoly_deriv p) (S (S k))) x).
    rewrite (lw0_qp_ai_cons_eval a p k x).
    change (q_pow x (S (S k))) with (x * q_pow x (S k)).
    change (q_pow x (S k)) with (x * q_pow x k).
    change (qpoly_eval (cons a p) x) with (a + x * qpoly_eval p x).
    assert (Hz0 : 0 / (Z.of_nat (S (S k)) # 1) == 0)
      by (unfold Qdiv; ring).
    rewrite Hz0.
    assert (Hd : (Z.of_nat (S k) # 1) * (x * q_pow x k)
                   * (a / (Z.of_nat (S k) # 1)
                      + x * qpoly_eval (lw0_qp_ai p (S k)) x)
                 == (x * q_pow x k) * a
                    + (Z.of_nat (S k) # 1) * (x * q_pow x k) * x
                      * qpoly_eval (lw0_qp_ai p (S k)) x).
    { transitivity ((Z.of_nat (S k) # 1) * (x * q_pow x k)
                      * (a / (Z.of_nat (S k) # 1))
                    + (Z.of_nat (S k) # 1) * (x * q_pow x k) * x
                      * qpoly_eval (lw0_qp_ai p (S k)) x)%Q.
      - ring.
      - rewrite <- (Qmult_assoc (Z.of_nat (S k) # 1) (x * q_pow x k)
                      (a / (Z.of_nat (S k) # 1))).
        rewrite (Qmult_comm (x * q_pow x k) (a / (Z.of_nat (S k) # 1))).
        rewrite (Qmult_assoc (Z.of_nat (S k) # 1) (a / (Z.of_nat (S k) # 1))
                   (x * q_pow x k)).
        rewrite Hz.
        ring. }
    rewrite Hd.
    assert (Hg : q_pow x k * x * x
                   * (((Z.of_nat (S k) # 1)%Q + 1) * qpoly_eval (lw0_qp_ai p (S k)) x
                      + x * qpoly_eval (lw0_qp_ai (qpoly_deriv p) (S (S k))) x)
                 == x * (x * q_pow x k) * qpoly_eval p x).
    { rewrite <- Hf. ring. }
    transitivity ((x * q_pow x k) * a
                    + q_pow x k * x * x
                        * (((Z.of_nat (S k) # 1)%Q + 1) * qpoly_eval (lw0_qp_ai p (S k)) x
                           + x * qpoly_eval (lw0_qp_ai (qpoly_deriv p) (S (S k))) x))%Q.
    { ring. }
    { rewrite Hg. ring. }
Qed.

(* Newton-Leibniz law: differentiate first, integrate after; the two differ by a constant value (the fundamental theorem at the eval layer). *)
Lemma lw0_qp_antideriv_deriv_at : forall p x,
  qpoly_eval (lw0_qp_antideriv (qpoly_deriv p)) x
  == qpoly_eval p x - qpoly_eval p 0.
Proof.
  induction p as [|a p IH]; intros x.
  - simpl. ring.
  - assert (Hf := lw0_qp_ai_deriv_ft p 0 x).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (S 0))) in Hf.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x 0)) in Hf.
    change (q_pow x 0) with 1 in Hf.
    assert (Hz1 : (Z.of_nat (S 0) # 1)%Q == 1) by reflexivity.
    rewrite Hz1 in Hf.
    rewrite (Qmult_1_r x) in Hf.
    change (qpoly_deriv (cons a p))
      with (qpoly_add p (cons 0 (qpoly_deriv p))).
    unfold lw0_qp_antideriv.
    change (qpoly_eval
              (cons 0
                 (lw0_qp_ai (qpoly_add p (cons 0 (qpoly_deriv p))) 0)) x)
      with (0 + x * qpoly_eval
              (lw0_qp_ai (qpoly_add p (cons 0 (qpoly_deriv p))) 0) x).
    rewrite (lw0_qp_ai_add p (cons 0 (qpoly_deriv p)) 0 x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_deriv p) 0 x).
    change (qpoly_eval (cons a p) x) with (a + x * qpoly_eval p x).
    change (qpoly_eval (cons a p) 0%Q) with (a + 0 * qpoly_eval p 0%Q).
    assert (Hg : x * (qpoly_eval (lw0_qp_ai p 0) x
                        + x * qpoly_eval (lw0_qp_ai (qpoly_deriv p) (S 0)) x)
                 == x * qpoly_eval p x).
    { rewrite <- Hf. ring. }
    rewrite Hg.
    ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Degree-exhaustion annihilation: once the differentiation count reaches the list length the result is pointwise zero (list length >= degree + 1). *)
(* The criterion is taken as (length p <= n)%nat: the nat/Z order premise follows the shape of a registered statement precedent *)
(* (the bno_qfact_scale_d-type precedent). *)
(* ------------------------------------------------------------------ *)

(* The length of a summed list is at most the larger of the two lengths (internal bridge). *)
Lemma lw0_qp_length_add : forall p q,
  (length (qpoly_add p q) <= Nat.max (length p) (length q))%nat.
Proof.
  induction p as [|a p IH]; intros q.
  - simpl. lia.
  - destruct q as [|b q].
    + simpl. lia.
    + change (qpoly_add (cons a p) (cons b q))
        with (cons (a + b) (qpoly_add p q)).
      simpl.
      specialize (IH q).
      lia.
Qed.

(* Differentiation does not increase the list length (internal bridge). *)
Lemma lw0_qp_length_deriv : forall p,
  (length (qpoly_deriv p) <= length p)%nat.
Proof.
  induction p as [|a p IH].
  - simpl. lia.
  - change (qpoly_deriv (cons a p))
      with (qpoly_add p (cons 0 (qpoly_deriv p))).
    assert (H := lw0_qp_length_add p (cons 0 (qpoly_deriv p))).
    simpl in H.
    simpl.
    lia.
Qed.

(* Degree-addition split of iterated differentiation (a list-level equation). *)
Lemma lw0_qp_deriv_iter_plus : forall n m p,
  qpoly_deriv_iter (n + m) p = qpoly_deriv_iter n (qpoly_deriv_iter m p).
Proof.
  induction n as [|n IH]; intros m p.
  - reflexivity.
  - change (qpoly_deriv_iter (S n + m) p)
      with (qpoly_deriv (qpoly_deriv_iter (n + m) p)).
    rewrite (IH m p).
    reflexivity.
Qed.

(* Additivity of iterated differentiation at the evaluation layer: the S n step of that equation needs deriv pushed through the add decomposition at the list level *)
(* which collides head-on with the same representation wall as qpoly_deriv_mul *)
(* (deriv(add p q) and add(deriv p)(deriv q) are equal only at eval, not as lists), *)
(* and the file has no use site, so it is not included (the diagnosis is kept in the same-wave delivery record). *)

(* Degree-exhaustion annihilation (lw0_qp_deriv_iter_zero): the statement (length p <= n) -> *)
(* eval (deriv_iter n p) x == 0 has a coarse list-length obstruction: the length does not shrink past *)
(* trailing zeros (the list length of deriv (a::p) = add p (cons 0 (deriv p)) can reach S (length p), *)
(* so neither the n-induction nor the p-induction can discharge the induction premise; the correct fix is to build the additivity of eval (deriv_iter m (add)) *)
(* first plus a mutual induction with the cons-0 core (40-60 lines), or to switch to qpoly_degree normalization). *)
(* The file has no use site (lw0_F_plus_deriv2 was not landed), so it is not included for now (the diagnosis is kept in the delivery record); *)
(* the two length pieces are kept as infrastructure for later construction. *)

(* ------------------------------------------------------------------ *)
(* Monomials and paired products. *)
(* ------------------------------------------------------------------ *)

Fixpoint lw0_mono (m : nat) : qpoly :=
  match m with
  | 0%nat => cons 1 nil
  | Datatypes.S m' => cons 0 (lw0_mono m')
  end.

Lemma lw0_mono_eval : forall m x, qpoly_eval (lw0_mono m) x == q_pow x m.
Proof.
  induction m as [|m IH]; intros x.
  - change (qpoly_eval (lw0_mono 0) x) with (1 + x * qpoly_eval nil x)%Q.
    change (qpoly_eval nil x) with 0%Q.
    change (q_pow x 0) with 1.
    ring.
  - change (lw0_mono (Datatypes.S m)) with (cons 0 (lw0_mono m)).
    change (qpoly_eval (cons 0 (lw0_mono m)) x)
      with (0 + x * qpoly_eval (lw0_mono m) x).
    rewrite IH.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x m)).
    ring.
Qed.

(* The paired product: the integral-type bilinear functional <f,g>_q := the integral slice of mul f g evaluated at q. *)
Definition lw0_qp_pair (f g : qpoly) (q : Q) : Q :=
  qpoly_eval (lw0_qp_antideriv (qpoly_mul f g)) q.

(* Bilinearity generator one: the integral slice of mul is additive in the first argument under addition (the degree-index family). *)
Lemma lw0_qp_ai_mul_add_l : forall f1 f2 g k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_add f1 f2) g) k) x ==
  qpoly_eval (lw0_qp_ai (qpoly_mul f1 g) k) x
  + qpoly_eval (lw0_qp_ai (qpoly_mul f2 g) k) x.
Proof.
  induction f1 as [|a f1 IH]; intros f2 g k x.
  - change (qpoly_add nil f2) with f2.
    change (qpoly_mul nil g) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai nil k) x) with (0%Q).
    ring.
  - destruct f2 as [|b f2].
    + change (qpoly_add (cons a f1) nil) with (cons a f1).
      change (qpoly_mul nil g) with (@nil Q).
      change (qpoly_eval (lw0_qp_ai nil k) x) with (0%Q).
      ring.
    + change (qpoly_add (cons a f1) (cons b f2))
        with (cons (a + b) (qpoly_add f1 f2)).
      change (qpoly_mul (cons (a + b) (qpoly_add f1 f2)) g)
        with (qpoly_add (qpoly_scalar (a + b) g)
                (cons 0 (qpoly_mul (qpoly_add f1 f2) g))).
      rewrite (lw0_qp_ai_add (qpoly_scalar (a + b) g)
                 (cons 0 (qpoly_mul (qpoly_add f1 f2) g)) k x).
      rewrite (lw0_qp_ai_scalar (a + b) g k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (qpoly_add f1 f2) g) k x).
      rewrite (IH f2 g (S k) x).
      change (qpoly_mul (cons a f1) g)
        with (qpoly_add (qpoly_scalar a g) (cons 0 (qpoly_mul f1 g))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a g) (cons 0 (qpoly_mul f1 g)) k x).
      rewrite (lw0_qp_ai_scalar a g k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f1 g) k x).
      change (qpoly_mul (cons b f2) g)
        with (qpoly_add (qpoly_scalar b g) (cons 0 (qpoly_mul f2 g))).
      rewrite (lw0_qp_ai_add (qpoly_scalar b g) (cons 0 (qpoly_mul f2 g)) k x).
      rewrite (lw0_qp_ai_scalar b g k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f2 g) k x).
      ring.
Qed.

(* Bilinearity generator two: the integral slice of mul is homogeneous in the first argument under scalar multiplication. *)
Lemma lw0_qp_ai_mul_scalar_l : forall c f g k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_scalar c f) g) k) x ==
  c * qpoly_eval (lw0_qp_ai (qpoly_mul f g) k) x.
Proof.
  intros c f.
  induction f as [|a f IH]; intros g k x.
  - change (qpoly_scalar c nil) with (@nil Q).
    change (qpoly_mul nil g) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai nil k) x) with (0%Q).
    ring.
  - change (qpoly_scalar c (cons a f)) with (cons (c * a) (qpoly_scalar c f)).
    change (qpoly_mul (cons (c * a) (qpoly_scalar c f)) g)
      with (qpoly_add (qpoly_scalar (c * a) g)
              (cons 0 (qpoly_mul (qpoly_scalar c f) g))).
    rewrite (lw0_qp_ai_add (qpoly_scalar (c * a) g)
               (cons 0 (qpoly_mul (qpoly_scalar c f) g)) k x).
    rewrite (lw0_qp_ai_scalar (c * a) g k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (qpoly_scalar c f) g) k x).
    rewrite IH.
    change (qpoly_mul (cons a f) g)
      with (qpoly_add (qpoly_scalar a g) (cons 0 (qpoly_mul f g))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a g) (cons 0 (qpoly_mul f g)) k x).
    rewrite (lw0_qp_ai_scalar a g k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f g) k x).
    ring.
Qed.

(* Bilinearity generator three: the integral slice of mul is additive in the second argument (induction on f). *)
Lemma lw0_qp_ai_mul_add_r : forall f g1 g2 k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul f (qpoly_add g1 g2)) k) x ==
  qpoly_eval (lw0_qp_ai (qpoly_mul f g1) k) x
  + qpoly_eval (lw0_qp_ai (qpoly_mul f g2) k) x.
Proof.
  induction f as [|a f IH]; intros g1 g2 k x.
  - change (qpoly_mul nil (qpoly_add g1 g2)) with (@nil Q).
    change (qpoly_mul nil g1) with (@nil Q).
    change (qpoly_mul nil g2) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai nil k) x) with (0%Q).
    ring.
  - change (qpoly_mul (cons a f) (qpoly_add g1 g2))
      with (qpoly_add (qpoly_scalar a (qpoly_add g1 g2))
              (cons 0 (qpoly_mul f (qpoly_add g1 g2)))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (qpoly_add g1 g2))
               (cons 0 (qpoly_mul f (qpoly_add g1 g2))) k x).
    rewrite (lw0_qp_ai_scalar a (qpoly_add g1 g2) k x).
    rewrite (lw0_qp_ai_add g1 g2 k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f (qpoly_add g1 g2)) k x).
    rewrite (IH g1 g2 (S k) x).
    change (qpoly_mul (cons a f) g1)
      with (qpoly_add (qpoly_scalar a g1) (cons 0 (qpoly_mul f g1))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a g1) (cons 0 (qpoly_mul f g1)) k x).
    rewrite (lw0_qp_ai_scalar a g1 k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f g1) k x).
    change (qpoly_mul (cons a f) g2)
      with (qpoly_add (qpoly_scalar a g2) (cons 0 (qpoly_mul f g2))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a g2) (cons 0 (qpoly_mul f g2)) k x).
    rewrite (lw0_qp_ai_scalar a g2 k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f g2) k x).
    ring.
Qed.

(* Bilinearity generator four: the integral slice of mul is homogeneous in the second argument under scalar multiplication. *)
Lemma lw0_qp_ai_mul_scalar_r : forall c f g k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul f (qpoly_scalar c g)) k) x ==
  c * qpoly_eval (lw0_qp_ai (qpoly_mul f g) k) x.
Proof.
  intros c f.
  induction f as [|a f IH]; intros g k x.
  - change (qpoly_mul nil (qpoly_scalar c g)) with (@nil Q).
    change (qpoly_mul nil g) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai nil k) x) with (0%Q).
    ring.
  - change (qpoly_mul (cons a f) (qpoly_scalar c g))
      with (qpoly_add (qpoly_scalar a (qpoly_scalar c g))
              (cons 0 (qpoly_mul f (qpoly_scalar c g)))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (qpoly_scalar c g))
               (cons 0 (qpoly_mul f (qpoly_scalar c g))) k x).
    rewrite (lw0_qp_ai_scalar a (qpoly_scalar c g) k x).
    rewrite (lw0_qp_ai_scalar c g k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f (qpoly_scalar c g)) k x).
    rewrite IH.
    change (qpoly_mul (cons a f) g)
      with (qpoly_add (qpoly_scalar a g) (cons 0 (qpoly_mul f g))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a g) (cons 0 (qpoly_mul f g)) k x).
    rewrite (lw0_qp_ai_scalar a g k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f g) k x).
    ring.
Qed.

(* The four bilinearity pieces of the paired product: read off the generators at k = 0. *)

Lemma lw0_qp_pair_add_l : forall f1 f2 g q,
  lw0_qp_pair (qpoly_add f1 f2) g q
  == lw0_qp_pair f1 g q + lw0_qp_pair f2 g q.
Proof.
  intros f1 f2 g q.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul (qpoly_add f1 f2) g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_add f1 f2) g) 0) q).
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f1 g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f1 g) 0) q).
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f2 g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f2 g) 0) q).
  rewrite (lw0_qp_ai_mul_add_l f1 f2 g 0 q).
  ring.
Qed.

Lemma lw0_qp_pair_add_r : forall f g1 g2 q,
  lw0_qp_pair f (qpoly_add g1 g2) q
  == lw0_qp_pair f g1 q + lw0_qp_pair f g2 q.
Proof.
  intros f g1 g2 q.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f (qpoly_add g1 g2)) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f (qpoly_add g1 g2)) 0) q).
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f g1) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f g1) 0) q).
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f g2) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f g2) 0) q).
  rewrite (lw0_qp_ai_mul_add_r f g1 g2 0 q).
  ring.
Qed.

Lemma lw0_qp_pair_scalar_l : forall c f g q,
  lw0_qp_pair (qpoly_scalar c f) g q == c * lw0_qp_pair f g q.
Proof.
  intros c f g q.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul (qpoly_scalar c f) g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_scalar c f) g) 0) q).
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f g) 0) q).
  rewrite (lw0_qp_ai_mul_scalar_l c f g 0 q).
  ring.
Qed.

Lemma lw0_qp_pair_scalar_r : forall c f g q,
  lw0_qp_pair f (qpoly_scalar c g) q == c * lw0_qp_pair f g q.
Proof.
  intros c f g q.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f (qpoly_scalar c g)) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f (qpoly_scalar c g)) 0) q).
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f g) 0) q).
  rewrite (lw0_qp_ai_mul_scalar_r c f g 0 q).
  ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Extraction and the assumption audit. *)
(* ------------------------------------------------------------------ *)



(* ------------------------------------------------------------------ *)
(* The integration-by-parts layer. Mathematical content: the paired product satisfies <R',S>_q + <R,S'>_q = (RS)(q)-(RS)(0) *)
(* (the pure polynomial-algebra form of the integration-by-parts identity). The proof has two stages: first build the weighted fundamental-theorem family *)
(* (the pointwise Newton-Leibniz law with monomial weight t^k, by induction on the differentiated list), then induct on the first argument *)
(* to obtain the main identity; the head-constant contribution of the cons layer is exactly an instance of the weighted family, discharged layer by layer. *)
(* ------------------------------------------------------------------ *)

(* Powers of zero: 0^(S n) = 0 (zero absorption of Q multiplication). *)
Lemma lw0_q_pow_zero_succ : forall n : nat, q_pow 0 (Datatypes.S n) == 0.
Proof.
  intros n.
  change (q_pow 0 (Datatypes.S n)) with (0 * q_pow 0 n)%Q.
  ring.
Qed.

(* Weighted fundamental-theorem family: the pointwise Newton-Leibniz law under the weight t^k (the k=0 case is the expanded form of the existing lemma *)
(* lw0_qp_antideriv_deriv_at). Induction along the coefficient list; the cons layer splits into the k=0 and *)
(* k=S j branches; in the k=S j branch the head term joins the inductive step (index S(S j)) via the factor-cancelling lemma. *)
Lemma lw0_qp_ai_deriv_ft_pow : forall p k x,
  q_pow x (Datatypes.S k) * qpoly_eval (lw0_qp_ai (qpoly_deriv p) k) x
  + (Z.of_nat k # 1) * q_pow x k * qpoly_eval (lw0_qp_ai p (Nat.sub k 1)) x
  == q_pow x k * qpoly_eval p x - q_pow 0 k * qpoly_eval p 0.
Proof.
  induction p as [|a p IH]; intros k x.
  - change (qpoly_deriv (@nil Q)) with (@nil Q).
    change (lw0_qp_ai (@nil Q) k) with (@nil Q).
    change (lw0_qp_ai (@nil Q) (Nat.sub k 1)) with (@nil Q).
    change (qpoly_eval (@nil Q) x) with 0%Q.
    change (qpoly_eval (@nil Q) 0%Q) with 0%Q.
    ring.
  - destruct k as [|j].
    + assert (Hf := lw0_qp_antideriv_deriv_at (cons a p) x).
      unfold lw0_qp_antideriv in Hf.
      change (qpoly_eval
                (cons 0 (lw0_qp_ai (qpoly_deriv (cons a p)) 0)) x)
        with (0 + x * qpoly_eval (lw0_qp_ai (qpoly_deriv (cons a p)) 0) x)
        in Hf.
      assert (H1 : (Z.of_nat 0 # 1)%Q == 0) by reflexivity.
      rewrite H1.
      assert (H2 : q_pow x (Datatypes.S 0) == x).
      { change (q_pow x (Datatypes.S 0)) with (x * q_pow x 0).
        change (q_pow x 0) with 1.
        ring. }
      rewrite H2.
      change (q_pow x 0) with 1.
      change (q_pow 0 0) with 1.
      rewrite (Qmult_1_l (qpoly_eval (cons a p) x)).
      rewrite (Qmult_1_l (qpoly_eval (cons a p) 0%Q)).
      transitivity (x * qpoly_eval (lw0_qp_ai (qpoly_deriv (cons a p)) 0) x
                    + 0 * qpoly_eval (lw0_qp_ai (cons a p) (Nat.sub 0 1)) x)%Q.
      { ring. }
      { rewrite <- Hf. ring. }
    + assert (Hpos : (0 < Z.of_nat (Datatypes.S j))%Z) by lia.
      assert (Hc : (Z.of_nat (Datatypes.S j) # 1)
                     * (a / (Z.of_nat (Datatypes.S j) # 1)) == a)
        by exact (lw0_q_div_int_mul (Z.of_nat (Datatypes.S j)) a Hpos).
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S j))).
      assert (Hsub : Nat.sub (Datatypes.S j) 1 = j) by lia.
      rewrite Hsub.
      change (qpoly_deriv (cons a p))
        with (qpoly_add p (cons 0 (qpoly_deriv p))).
      rewrite (lw0_qp_ai_add p (cons 0 (qpoly_deriv p)) (Datatypes.S j) x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_deriv p) (Datatypes.S j) x).
      rewrite (lw0_qp_ai_cons_eval a p j x).
      change (qpoly_eval (cons a p) x) with (a + x * qpoly_eval p x).
      change (qpoly_eval (cons a p) 0%Q)
        with (a + 0 * qpoly_eval p 0%Q).
      rewrite (lw0_q_pow_zero_succ j).
      assert (Hih := IH (Datatypes.S (Datatypes.S j)) x).
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S (Datatypes.S j)))) in Hih.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S j))) in Hih.
      assert (Hn2 : Z.of_nat (Datatypes.S (Datatypes.S j))
                    = (Z.of_nat (Datatypes.S j) + 1)%Z) by lia.
      assert (Hz3 : (Z.of_nat (Datatypes.S (Datatypes.S j)) # 1)%Q
                    == ((Z.of_nat (Datatypes.S j) # 1)%Q + 1)%Q)
        by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn2; lia).
      rewrite Hz3 in Hih.
      change (Nat.sub (Datatypes.S (Datatypes.S j)) 1)
        with (Datatypes.S j) in Hih.
      rewrite (lw0_q_pow_zero_succ (Datatypes.S j)) in Hih.
      assert (Hd : (Z.of_nat (Datatypes.S j) # 1) * q_pow x (Datatypes.S j)
                     * (a / (Z.of_nat (Datatypes.S j) # 1)
                        + x * qpoly_eval (lw0_qp_ai p (Datatypes.S j)) x)
                   == q_pow x (Datatypes.S j) * a
                      + (Z.of_nat (Datatypes.S j) # 1)
                          * q_pow x (Datatypes.S j) * x
                          * qpoly_eval (lw0_qp_ai p (Datatypes.S j)) x).
      { transitivity ((Z.of_nat (Datatypes.S j) # 1)
                        * q_pow x (Datatypes.S j)
                        * (a / (Z.of_nat (Datatypes.S j) # 1))
                      + (Z.of_nat (Datatypes.S j) # 1)
                          * q_pow x (Datatypes.S j) * x
                          * qpoly_eval (lw0_qp_ai p (Datatypes.S j)) x)%Q.
        - ring.
        - rewrite <- (Qmult_assoc (Z.of_nat (Datatypes.S j) # 1)
                        (q_pow x (Datatypes.S j))
                        (a / (Z.of_nat (Datatypes.S j) # 1))).
          rewrite (Qmult_comm (q_pow x (Datatypes.S j))
                     (a / (Z.of_nat (Datatypes.S j) # 1))).
          rewrite (Qmult_assoc (Z.of_nat (Datatypes.S j) # 1)
                     (a / (Z.of_nat (Datatypes.S j) # 1))
                     (q_pow x (Datatypes.S j))).
          rewrite Hc.
          ring. }
      rewrite Hd.
      assert (Hg : q_pow x (Datatypes.S j) * a
                   + (x * (x * q_pow x (Datatypes.S j))
                        * qpoly_eval (lw0_qp_ai (qpoly_deriv p)
                                             (Datatypes.S (Datatypes.S j))) x
                      + ((Z.of_nat (Datatypes.S j) # 1)%Q + 1)
                          * (x * q_pow x (Datatypes.S j))
                          * qpoly_eval (lw0_qp_ai p (Datatypes.S j)) x)
                   == q_pow x (Datatypes.S j) * a
                      + x * q_pow x (Datatypes.S j) * qpoly_eval p x
                      - 0 * qpoly_eval p 0%Q).
      { rewrite Hih. ring. }
      transitivity (q_pow x (Datatypes.S j) * a
                    + (x * (x * q_pow x (Datatypes.S j))
                         * qpoly_eval (lw0_qp_ai (qpoly_deriv p)
                                              (Datatypes.S (Datatypes.S j))) x
                       + ((Z.of_nat (Datatypes.S j) # 1)%Q + 1)
                           * (x * q_pow x (Datatypes.S j))
                           * qpoly_eval (lw0_qp_ai p (Datatypes.S j)) x))%Q.
      { ring. }
      { rewrite Hg. ring. }
Qed.

(* The main identity of integration by parts (weighted family): induction on the first argument; the head-constant contribution of the cons layer *)
(* a·(an instance of the t^k-weight fundamental-theorem family) is discharged layer by layer along the induction, and the tail contribution is exactly the inductive step *)
(* instantiated at the index S(S j). *)
Lemma lw0_qp_pair_ibp_family : forall R S k x,
  q_pow x (Datatypes.S k)
    * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S) k) x
  + q_pow x (Datatypes.S k)
    * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S)) k) x
  + (Z.of_nat k # 1) * q_pow x k
    * qpoly_eval (lw0_qp_ai (qpoly_mul R S) (Nat.sub k 1)) x
  == q_pow x k * qpoly_eval (qpoly_mul R S) x
     - q_pow 0 k * qpoly_eval (qpoly_mul R S) 0.
Proof.
  induction R as [|a R IH]; intros S k x.
  - change (qpoly_deriv (@nil Q)) with (@nil Q).
    change (qpoly_mul (@nil Q) S) with (@nil Q).
    change (qpoly_mul (@nil Q) (qpoly_deriv S)) with (@nil Q).
    change (lw0_qp_ai (@nil Q) k) with (@nil Q).
    change (lw0_qp_ai (@nil Q) (Nat.sub k 1)) with (@nil Q).
    change (qpoly_eval (@nil Q) x) with 0%Q.
    change (qpoly_eval (@nil Q) 0%Q) with 0%Q.
    ring.
  - destruct k as [|j].
    + assert (H1 : (Z.of_nat 0 # 1)%Q == 0) by reflexivity.
      rewrite H1.
      assert (H2 : q_pow x (Datatypes.S 0) == x).
      { change (q_pow x (Datatypes.S 0)) with (x * q_pow x 0).
        change (q_pow x 0) with 1.
        ring. }
      rewrite H2.
      change (q_pow x 0) with 1.
      change (q_pow 0 0) with 1.
      change (qpoly_deriv (cons a R))
        with (qpoly_add R (cons 0 (qpoly_deriv R))).
      rewrite (lw0_qp_ai_mul_add_l R (cons 0 (qpoly_deriv R)) S 0 x).
      change (qpoly_mul (cons 0 (qpoly_deriv R)) S)
        with (qpoly_add (qpoly_scalar 0 S)
               (cons 0 (qpoly_mul (qpoly_deriv R) S))).
      rewrite (lw0_qp_ai_add (qpoly_scalar 0 S)
                 (cons 0 (qpoly_mul (qpoly_deriv R) S)) 0 x).
      rewrite (lw0_qp_ai_scalar 0 S 0 x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (qpoly_deriv R) S) 0 x).
      change (qpoly_mul (cons a R) (qpoly_deriv S))
        with (qpoly_add (qpoly_scalar a (qpoly_deriv S))
               (cons 0 (qpoly_mul R (qpoly_deriv S)))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a (qpoly_deriv S))
                 (cons 0 (qpoly_mul R (qpoly_deriv S))) 0 x).
      rewrite (lw0_qp_ai_scalar a (qpoly_deriv S) 0 x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul R (qpoly_deriv S)) 0 x).
      change (qpoly_mul (cons a R) S)
        with (qpoly_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S))
                 (Nat.sub 0 1) x).
      rewrite (lw0_qp_ai_scalar a S (Nat.sub 0 1) x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul R S) (Nat.sub 0 1) x).
      rewrite (qpoly_eval_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S)) x).
      rewrite (qpoly_eval_scalar a S x).
      assert (Hc0 : qpoly_eval (cons 0 (qpoly_mul R S)) x
                    == 0 + x * qpoly_eval (qpoly_mul R S) x)
        by reflexivity.
      rewrite ?Hc0.
      rewrite (qpoly_eval_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S)) 0%Q).
      rewrite (qpoly_eval_scalar a S 0%Q).
      change (qpoly_eval (cons 0 (qpoly_mul R S)) 0%Q)
        with (0 + 0 * qpoly_eval (qpoly_mul R S) 0%Q).
      assert (Hih := IH S (Datatypes.S 0) x).
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S 0))) in Hih.
      rewrite H2 in Hih.
      assert (Hz1 : (Z.of_nat (Datatypes.S 0) # 1)%Q == 1) by reflexivity.
      rewrite Hz1 in Hih.
      assert (Hs01 : Nat.sub (Datatypes.S 0) 1 = 0%nat) by reflexivity.
      rewrite Hs01 in Hih.
      rewrite (lw0_q_pow_zero_succ 0) in Hih.
      assert (Hn0 := lw0_qp_ai_deriv_ft_pow S 0 x).
      rewrite H1 in Hn0.
      rewrite H2 in Hn0.
      change (q_pow x 0) with 1 in Hn0.
      change (q_pow 0 0) with 1 in Hn0.
      assert (Hg : x * x
                     * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S)
                                        (Datatypes.S 0)) x
                   + x * x
                     * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S))
                                        (Datatypes.S 0)) x
                   + 1 * x * qpoly_eval (lw0_qp_ai (qpoly_mul R S) 0) x
                   + a * (x * qpoly_eval (lw0_qp_ai (qpoly_deriv S) 0) x
                            + 0 * 1
                                * qpoly_eval (lw0_qp_ai S (Nat.sub 0 1)) x)
                   == a * qpoly_eval S x
                      + (x * qpoly_eval (qpoly_mul R S) x
                         - 0 * qpoly_eval (qpoly_mul R S) 0%Q)
                      - a * qpoly_eval S 0%Q).
      { rewrite Hih. rewrite Hn0. ring. }
      transitivity (x * x
                      * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S)
                                           (Datatypes.S 0)) x
                    + x * x
                      * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S))
                                           (Datatypes.S 0)) x
                    + 1 * x * qpoly_eval (lw0_qp_ai (qpoly_mul R S) 0) x
                    + a * (x * qpoly_eval (lw0_qp_ai (qpoly_deriv S) 0) x
                             + 0 * 1
                                 * qpoly_eval (lw0_qp_ai S (Nat.sub 0 1)) x))%Q.
      { ring. }
      { rewrite Hg. ring. }
    + rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S j))).
      assert (Hsub : Nat.sub (Datatypes.S j) 1 = j) by lia.
      rewrite Hsub.
      change (qpoly_deriv (cons a R))
        with (qpoly_add R (cons 0 (qpoly_deriv R))).
      rewrite (lw0_qp_ai_mul_add_l R (cons 0 (qpoly_deriv R)) S
                 (Datatypes.S j) x).
      change (qpoly_mul (cons 0 (qpoly_deriv R)) S)
        with (qpoly_add (qpoly_scalar 0 S)
               (cons 0 (qpoly_mul (qpoly_deriv R) S))).
      rewrite (lw0_qp_ai_add (qpoly_scalar 0 S)
                 (cons 0 (qpoly_mul (qpoly_deriv R) S)) (Datatypes.S j) x).
      rewrite (lw0_qp_ai_scalar 0 S (Datatypes.S j) x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (qpoly_deriv R) S)
                 (Datatypes.S j) x).
      change (qpoly_mul (cons a R) (qpoly_deriv S))
        with (qpoly_add (qpoly_scalar a (qpoly_deriv S))
               (cons 0 (qpoly_mul R (qpoly_deriv S)))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a (qpoly_deriv S))
                 (cons 0 (qpoly_mul R (qpoly_deriv S))) (Datatypes.S j) x).
      rewrite (lw0_qp_ai_scalar a (qpoly_deriv S) (Datatypes.S j) x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul R (qpoly_deriv S))
                 (Datatypes.S j) x).
      change (qpoly_mul (cons a R) S)
        with (qpoly_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S)) j x).
      rewrite (lw0_qp_ai_scalar a S j x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul R S) j x).
      rewrite (lw0_q_pow_zero_succ j).
      rewrite (qpoly_eval_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S)) x).
      rewrite (qpoly_eval_scalar a S x).
      assert (Hc0j : qpoly_eval (cons 0 (qpoly_mul R S)) x
                     == 0 + x * qpoly_eval (qpoly_mul R S) x)
        by reflexivity.
      rewrite ?Hc0j.
      rewrite (qpoly_eval_add (qpoly_scalar a S) (cons 0 (qpoly_mul R S)) 0%Q).
      rewrite (qpoly_eval_scalar a S 0%Q).
      change (qpoly_eval (cons 0 (qpoly_mul R S)) 0%Q)
        with (0 + 0 * qpoly_eval (qpoly_mul R S) 0%Q).
      assert (Hih := IH S (Datatypes.S (Datatypes.S j)) x).
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S (Datatypes.S j)))) in Hih.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S j))) in Hih.
      assert (Hn2 : Z.of_nat (Datatypes.S (Datatypes.S j))
                    = (Z.of_nat (Datatypes.S j) + 1)%Z) by lia.
      assert (Hz3 : (Z.of_nat (Datatypes.S (Datatypes.S j)) # 1)%Q
                    == ((Z.of_nat (Datatypes.S j) # 1)%Q + 1)%Q)
        by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn2; lia).
      rewrite Hz3 in Hih.
      change (Nat.sub (Datatypes.S (Datatypes.S j)) 1)
        with (Datatypes.S j) in Hih.
      rewrite (lw0_q_pow_zero_succ (Datatypes.S j)) in Hih.
      assert (Hn := lw0_qp_ai_deriv_ft_pow S (Datatypes.S j) x).
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S j))) in Hn.
      assert (Hsubn : Nat.sub (Datatypes.S j) 1 = j) by lia.
      rewrite Hsubn in Hn.
      rewrite (lw0_q_pow_zero_succ j) in Hn.
      assert (Hg : a * (x * q_pow x (Datatypes.S j)
                          * qpoly_eval (lw0_qp_ai (qpoly_deriv S)
                                             (Datatypes.S j)) x
                        + (Z.of_nat (Datatypes.S j) # 1)
                            * q_pow x (Datatypes.S j)
                            * qpoly_eval (lw0_qp_ai S j) x)
                   + (x * (x * q_pow x (Datatypes.S j))
                        * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S)
                                             (Datatypes.S (Datatypes.S j))) x
                      + x * (x * q_pow x (Datatypes.S j))
                          * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S))
                                                   (Datatypes.S (Datatypes.S j))) x
                      + ((Z.of_nat (Datatypes.S j) # 1)%Q + 1)
                          * (x * q_pow x (Datatypes.S j))
                          * qpoly_eval (lw0_qp_ai (qpoly_mul R S)
                                                   (Datatypes.S j)) x)
                   == q_pow x (Datatypes.S j) * a * qpoly_eval S x
                      + (x * q_pow x (Datatypes.S j)
                           * qpoly_eval (qpoly_mul R S) x
                         - 0 * qpoly_eval (qpoly_mul R S) 0%Q)).
      { rewrite Hn. rewrite <- Hih. ring. }
      transitivity (a * (x * q_pow x (Datatypes.S j)
                           * qpoly_eval (lw0_qp_ai (qpoly_deriv S)
                                                (Datatypes.S j)) x
                         + (Z.of_nat (Datatypes.S j) # 1)
                             * q_pow x (Datatypes.S j)
                             * qpoly_eval (lw0_qp_ai S j) x)
                    + (x * (x * q_pow x (Datatypes.S j))
                         * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S)
                                              (Datatypes.S (Datatypes.S j))) x
                       + x * (x * q_pow x (Datatypes.S j))
                           * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S))
                                                (Datatypes.S (Datatypes.S j))) x
                       + ((Z.of_nat (Datatypes.S j) # 1)%Q + 1)
                           * (x * q_pow x (Datatypes.S j))
                           * qpoly_eval (lw0_qp_ai (qpoly_mul R S)
                                                (Datatypes.S j)) x))%Q.
      { ring. }
      { rewrite Hg. ring. }
Qed.

(* Integration-by-parts identity (paired-product form): read off the weighted family at k = 0. *)
Lemma lw0_qp_pair_ibp : forall R S q,
  lw0_qp_pair (qpoly_deriv R) S q + lw0_qp_pair R (qpoly_deriv S) q
  == qpoly_eval (qpoly_mul R S) q - qpoly_eval (qpoly_mul R S) 0.
Proof.
  intros R S q.
  unfold lw0_qp_pair.
  unfold lw0_qp_antideriv.
  change (qpoly_eval
            (cons 0 (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S) 0) q).
  change (qpoly_eval
            (cons 0 (lw0_qp_ai (qpoly_mul R (qpoly_deriv S)) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S)) 0) q).
  assert (Hf := lw0_qp_pair_ibp_family R S 0 q).
  assert (H1 : (Z.of_nat 0 # 1)%Q == 0) by reflexivity.
  rewrite H1 in Hf.
  assert (H2 : q_pow q (Datatypes.S 0) == q).
  { change (q_pow q (Datatypes.S 0)) with (q * q_pow q 0).
    change (q_pow q 0) with 1.
    ring. }
  rewrite H2 in Hf.
  change (q_pow q 0) with 1 in Hf.
  change (q_pow 0 0) with 1 in Hf.
  transitivity (q * qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_deriv R) S) 0) q
                + q * qpoly_eval (lw0_qp_ai (qpoly_mul R (qpoly_deriv S)) 0) q
                + 0 * 1
                    * qpoly_eval (lw0_qp_ai (qpoly_mul R S)
                                     (Nat.sub 0 1)) q)%Q.
  { ring. }
  { rewrite Hf. ring. }
Qed.


(* ------------------------------------------------------------------ *)
(* The polynomial stand-in layer of the partial sums (sigma / gamma). Mathematical content: sin_partial N and *)
(* cos_partial N are polynomials in t (truncated Taylor lists); their coefficient lists (lowest degree first) follow *)
(* the accumulator recursion that wraps in from the high-degree segment toward the low-degree segment. Four generalized engines give exact conversions for *)
(* evaluation and pointwise derivatives; the delivered face follows the library convention of pointwise equations at the eval layer (the list-level *)
(* derivative equations of the original _tlw06_ §3.3 proposal are not a reliable invariant under the lowest-degree-first-with-trailing-zeros representation, *)
(* so per the deleted-piece precedent the correct route is the eval layer, registered loudly). *)
(* ------------------------------------------------------------------ *)


(* ------------------------------------------------------------------ *)
(* The polynomial stand-in layer of the partial sums (sigma / gamma). The five sin-side pieces were accepted green and delivered; the four cos-side *)
(* pieces (engine two, the zero piece and two delivered faces) were re-greened and de-shelled: the recorded triple rejection was found on review to be *)
(* scoping and index defects of the construction script, not a tactic wall; the deciphered sample is kept in _t58_probe1.v. *)
(* ------------------------------------------------------------------ *)

Fixpoint lw0_sin_aux (j : nat) (acc : qpoly) : qpoly :=
  match j with
  | Datatypes.O => cons 0 (cons (q_pow (-1) 0 / q_fact 1)%Q acc)
  | Datatypes.S M =>
      lw0_sin_aux M
        (cons 0
           (cons (q_pow (-1) (Datatypes.S M)
                   / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Q
              acc))
  end.

Fixpoint lw0_cos_aux (j : nat) (acc : qpoly) : qpoly :=
  match j with
  | Datatypes.O => cons (q_pow (-1) 0 / q_fact 0)%Q acc
  | Datatypes.S M =>
      lw0_cos_aux M
        (cons 0
           (cons (q_pow (-1) (Datatypes.S M)
                   / q_fact (Datatypes.S (Datatypes.S (2 * M))))%Q
              acc))
  end.

Definition lw0_sin_qp (N : nat) : qpoly := lw0_sin_aux N nil.
Definition lw0_cos_qp (N : nat) : qpoly := lw0_cos_aux N nil.

(* Engine one (sin-side generalized evaluation): list = the list of sigma_j ++ acc; after Horner expansion *)
(* the tail segment is multiplied in with the power t^(2j+2). The segment contribution of the induction step falls into place via power conversion and division ring expansion. *)
Lemma lw0_sin_aux_eval : forall j acc x,
  qpoly_eval (lw0_sin_aux j acc) x
  == sin_partial j x
     + q_pow x (Datatypes.S (Datatypes.S (2 * j))) * qpoly_eval acc x.
Proof.
  induction j as [|M IH]; intros acc x.
  - unfold sin_partial.
    change (lw0_sin_aux 0 acc)
      with (cons 0 (cons (q_pow (-1) 0 / q_fact 1) acc)).
    change (qpoly_eval (cons 0 (cons (q_pow (-1) 0 / q_fact 1) acc)) x)
      with (0 + x * (q_pow (-1) 0 / q_fact 1 + x * qpoly_eval acc x)).
    change (sin_term 0 x)
      with (q_pow (-1) 0
              * (q_pow x (Datatypes.S (2 * 0))
                 / q_fact (Datatypes.S (2 * 0)))).
    change (q_pow (-1) 0) with 1%Q.
    change (q_pow x (Datatypes.S (2 * 0))) with (x * q_pow x 0)%Q.
    change (q_pow x 0) with 1%Q.
    change (q_fact 1) with ((Z.of_nat 1 # 1) * q_fact 0)%Q.
    change (q_fact (Datatypes.S (2 * 0)))
      with ((Z.of_nat 1 # 1) * q_fact 0)%Q.
    change (q_fact 0) with 1%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (2 * 0))))
      with (x * (x * q_pow x 0))%Q.
    change (q_pow x 0) with 1%Q.
    unfold Qdiv. ring.
  - change (sin_partial (Datatypes.S M) x)
      with (sin_partial M x + sin_term (Datatypes.S M) x).
    set (c := (q_pow (-1) (Datatypes.S M)
               / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Q).
    change (lw0_sin_aux (Datatypes.S M) acc)
      with (lw0_sin_aux M (cons 0 (cons c acc))).
    rewrite (IH (cons 0 (cons c acc)) x).
    change (qpoly_eval (cons 0 (cons c acc)) x)
      with (0 + x * (c + x * qpoly_eval acc x)).
    change (sin_term (Datatypes.S M) x)
      with (q_pow (-1) (Datatypes.S M)
              * (q_pow x (Datatypes.S (2 * Datatypes.S M))
                 / q_fact (Datatypes.S (2 * Datatypes.S M)))).
    assert (H2 : Datatypes.S (2 * Datatypes.S M)
                 = Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) by lia.
    rewrite H2.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))).
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (2 * M)))).
    unfold c. unfold Qdiv. ring.
Qed.

Lemma lw0_sin_partial_zero : forall N, sin_partial N 0 == 0.
Proof.
  induction N as [|M IH].
  - unfold sin_partial. unfold sin_term.
    change (q_pow (-1) 0) with 1%Q.
    rewrite (lw0_q_pow_zero_succ (2 * 0)).
    unfold Qdiv. ring.
  - unfold sin_partial. rewrite IH. unfold sin_term.
    rewrite (lw0_q_pow_zero_succ (Datatypes.S (2 * Datatypes.S M))).
    unfold Qdiv. ring.
Qed.

Lemma lw0_sin_qp_eval : forall N x,
  qpoly_eval (lw0_sin_qp N) x == sin_partial N x.
Proof.
  intros N x. unfold lw0_sin_qp.
  rewrite (lw0_sin_aux_eval N nil x).
  change (qpoly_eval nil x) with 0%Q.
  assert (H0 : q_pow x (Datatypes.S (Datatypes.S (2 * N))) * 0 == 0) by ring.
  rewrite H0. ring.
Qed.

Lemma lw0_sin_qp_zero_eval : forall N, qpoly_eval (lw0_sin_qp N) 0 == 0.
Proof. intros N. rewrite (lw0_sin_qp_eval N 0). exact (lw0_sin_partial_zero N). Qed.

(* Engine two (cos-side generalized evaluation): list = the list of gamma_j ++ acc; after Horner expansion *)
(* the tail segment is multiplied in with the power t^(2j+1). The proof is the sin-side green shape used as a literal template with an index mapping: *)
(* cos_term uses its own 2j index (distinct from the sin 2j+1); the index conversion carries the %nat *)
(* scope annotation (defense against Q_scope hijacking); after the global rewrite the two-level power descent falls into place. *)
Lemma lw0_cos_aux_eval : forall j acc x,
  qpoly_eval (lw0_cos_aux j acc) x
  == cos_partial j x
     + q_pow x (Datatypes.S (2 * j)) * qpoly_eval acc x.
Proof.
  induction j as [|M IH]; intros acc x.
  - unfold cos_partial.
    change (lw0_cos_aux 0 acc) with (cons (q_pow (-1) 0 / q_fact 0) acc).
    change (qpoly_eval (cons (q_pow (-1) 0 / q_fact 0) acc) x)
      with (q_pow (-1) 0 / q_fact 0 + x * qpoly_eval acc x).
    change (cos_term 0 x)
      with (q_pow (-1) 0 * (q_pow x (2 * 0) / q_fact (2 * 0))).
    change (q_pow (-1) 0) with 1%Q.
    change (q_pow x (2 * 0)) with 1%Q.
    change (q_fact (2 * 0)) with 1%Q.
    change (q_fact 0) with 1%Q.
    change (q_pow x (Datatypes.S (2 * 0))) with (x * q_pow x 0)%Q.
    change (q_pow x 0) with 1%Q.
    unfold Qdiv. ring.
  - change (cos_partial (Datatypes.S M) x)
      with (cos_partial M x + cos_term (Datatypes.S M) x).
    set (c := (q_pow (-1) (Datatypes.S M)
               / q_fact (Datatypes.S (Datatypes.S (2 * M))))%Q).
    change (lw0_cos_aux (Datatypes.S M) acc)
      with (lw0_cos_aux M (cons 0 (cons c acc))).
    rewrite (IH (cons 0 (cons c acc)) x).
    change (qpoly_eval (cons 0 (cons c acc)) x)
      with (0 + x * (c + x * qpoly_eval acc x)).
    change (cos_term (Datatypes.S M) x)
      with (q_pow (-1) (Datatypes.S M)
              * (q_pow x (2 * Datatypes.S M)
                 / q_fact (2 * Datatypes.S M))).
    assert (H2 : (2 * Datatypes.S M)%nat
                 = Datatypes.S (Datatypes.S (2 * M))) by lia.
    rewrite H2.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (2 * M)))).
    change (q_pow x (Datatypes.S (Datatypes.S (2 * M))))
      with (x * q_pow x (Datatypes.S (2 * M))).
    unfold c. unfold Qdiv. ring.
Qed.

(* The gamma partial sum at zero: cos(0)=1 (the j=0 term 0^0/0!=1, terms j>=1 zero-absorbed). *)
Lemma lw0_cos_partial_zero : forall N, cos_partial N 0 == 1.
Proof.
  induction N as [|M IH].
  - unfold cos_partial. unfold cos_term.
    change (q_pow (-1) 0) with 1%Q.
    change (q_pow 0 (2 * 0) / q_fact (2 * 0)) with 1%Q.
    unfold Qdiv. ring.
  - unfold cos_partial. rewrite IH. unfold cos_term.
    assert (H2 : (2 * Datatypes.S M)%nat
                 = Datatypes.S (Datatypes.S (2 * M))) by lia.
    rewrite H2.
    rewrite (lw0_q_pow_zero_succ (Datatypes.S (2 * M))).
    unfold Qdiv. ring.
Qed.

(* Delivered face one (eval layer): the evaluation of the gamma list == the cos partial sum. *)
Lemma lw0_cos_qp_eval : forall N x,
  qpoly_eval (lw0_cos_qp N) x == cos_partial N x.
Proof.
  intros N x. unfold lw0_cos_qp.
  rewrite (lw0_cos_aux_eval N nil x).
  change (qpoly_eval nil x) with 0%Q.
  assert (H0 : q_pow x (Datatypes.S (2 * N)) * 0 == 0) by ring.
  rewrite H0. ring.
Qed.

(* Delivered face two (eval layer): the gamma list evaluates to 1 at zero (cos(0)=1). *)
Lemma lw0_cos_qp_zero_eval : forall N, qpoly_eval (lw0_cos_qp N) 0 == 1.
Proof. intros N. rewrite (lw0_cos_qp_eval N 0). exact (lw0_cos_partial_zero N). Qed.

(* ------------------------------------------------------------------ *)
(* Two deriv pieces: the three-term generalized evaluation engine at the eval layer (the recipe read off the _tlw58_ construction record *)
(* §6.1). Mathematical content: the deriv of the sin_aux j acc list evaluates to γ_j + *)
(* (2j+2)·t^{2j+1}·acc + t^{2j+2}·acc'; the deriv of the cos_aux (S i) acc list *)
(* evaluates to -σ_i + (2i+3)·t^{2i+2}·acc + t^{2i+3}·acc' (γ_{S i}' = -σ_i *)
(* shifted by one). In the induction step the segment-head coefficient factor cancellation goes through q_fact_succ + Qinv_mult_distr + *)
(* the manual lw0_q_int_inv chain (the same as lw0_q_div_int_mul); the segment-head quotient is normalized in *)
(* one change at the base case (the atomic one-sided Qinv must not be taken apart); nat index equations always carry the %nat annotation. *)
(* ------------------------------------------------------------------ *)

(* Factor-cancelling generalization helper: for z positive, (z#1)·(a/((z#1)·b)) = a/b. The proof is *)
(* the pure syntactic rewrite chain of lw0_q_div_int_mul via Qmult_assoc/Qmult_comm (ring cannot *)
(* conjure the z·/z cancellation shape out of nothing; the atom's net exponents are unchanged). *)
Lemma lw0_q_div_int_mul_gen : forall (z : Z) (a b : Q),
  (0 < z)%Z -> (z # 1) * (a / ((z # 1) * b)) == a / b.
Proof.
  intros z a b Hz.
  change (a / ((z # 1) * b)) with (a * / ((z # 1) * b)).
  change (a / b) with (a * / b).
  rewrite Qinv_mult_distr.
  rewrite (Qmult_assoc (z # 1) a (/ (z # 1) * / b)).
  rewrite (Qmult_comm (z # 1) a).
  rewrite <- (Qmult_assoc a (z # 1) (/ (z # 1) * / b)).
  rewrite (Qmult_assoc (z # 1) (/ (z # 1)) (/ b)).
  rewrite (lw0_q_int_inv z Hz).
  ring.
Qed.

Lemma lw0_sin_aux_deriv_eval : forall j acc x,
  qpoly_eval (qpoly_deriv (lw0_sin_aux j acc)) x
  == cos_partial j x
     + q_pow x (Datatypes.S (2 * j))
         * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)
              * qpoly_eval acc x)
     + q_pow x (Datatypes.S (Datatypes.S (2 * j)))
         * qpoly_eval (qpoly_deriv acc) x.
Proof.
  induction j as [|M IH]; intros acc x.
  - unfold cos_partial.
    change (lw0_sin_aux 0 acc)
      with (cons 0 (cons (q_pow (-1) 0 / q_fact 1) acc)).
    change (qpoly_deriv (cons 0 (cons (q_pow (-1) 0 / q_fact 1) acc)))
      with (qpoly_add (cons (q_pow (-1) 0 / q_fact 1) acc)
              (cons 0 (qpoly_deriv (cons (q_pow (-1) 0 / q_fact 1) acc)))).
    rewrite (qpoly_eval_add (cons (q_pow (-1) 0 / q_fact 1) acc)
               (cons 0 (qpoly_deriv (cons (q_pow (-1) 0 / q_fact 1) acc))) x).
    change (qpoly_eval
              (cons 0 (qpoly_deriv (cons (q_pow (-1) 0 / q_fact 1) acc))) x)
      with (0 + x * qpoly_eval
              (qpoly_deriv (cons (q_pow (-1) 0 / q_fact 1) acc)) x).
    rewrite (qpoly_eval_deriv_cons (q_pow (-1) 0 / q_fact 1) acc x).
    change (qpoly_eval (cons (q_pow (-1) 0 / q_fact 1) acc) x)
      with (q_pow (-1) 0 / q_fact 1 + x * qpoly_eval acc x).
    change (cos_term 0 x) with 1%Q.
    change (q_pow (-1) 0 / q_fact 1) with 1%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (2 * 0))))
      with (x * (x * q_pow x 0))%Q.
    change (q_pow x (Datatypes.S (2 * 0))) with (x * q_pow x 0)%Q.
    change (q_pow x 0) with 1%Q.
    change (Z.of_nat (Datatypes.S (Datatypes.S (2 * 0))) # 1)
      with (1 + 1)%Q.
    unfold Qdiv. ring.
  - change (cos_partial (Datatypes.S M) x)
      with (cos_partial M x + cos_term (Datatypes.S M) x).
    set (c := (q_pow (-1) (Datatypes.S M)
               / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Q).
    change (lw0_sin_aux (Datatypes.S M) acc)
      with (lw0_sin_aux M (cons 0 (cons c acc))).
    rewrite (IH (cons 0 (cons c acc)) x).
    change (qpoly_eval (cons 0 (cons c acc)) x)
      with (0 + x * (c + x * qpoly_eval acc x)).
    change (qpoly_deriv (cons 0 (cons c acc)))
      with (qpoly_add (cons c acc) (cons 0 (qpoly_deriv (cons c acc)))).
    rewrite (qpoly_eval_add (cons c acc)
               (cons 0 (qpoly_deriv (cons c acc))) x).
    change (qpoly_eval (cons 0 (qpoly_deriv (cons c acc))) x)
      with (0 + x * qpoly_eval (qpoly_deriv (cons c acc)) x).
    rewrite (qpoly_eval_deriv_cons c acc x).
    change (qpoly_eval (cons c acc) x)
      with (c + x * qpoly_eval acc x).
    change (cos_term (Datatypes.S M) x)
      with (q_pow (-1) (Datatypes.S M)
              * (q_pow x (2 * Datatypes.S M)
                 / q_fact (2 * Datatypes.S M))).
    assert (H2 : Datatypes.S (2 * Datatypes.S M)
                 = Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) by lia.
    rewrite H2.
    assert (H2b : (2 * Datatypes.S M)%nat
                  = Datatypes.S (Datatypes.S (2 * M))) by lia.
    rewrite H2b.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (2 * M))))%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (2 * M))))
      with (x * q_pow x (Datatypes.S (2 * M)))%Q.
    change (q_pow x (Datatypes.S (2 * M)))
      with (x * q_pow x (2 * M))%Q.
    assert (Hpos : (0 < Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Z) by lia.
    assert (Hn3 : Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))
                  = (Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) + 1)%Z) by lia.
    assert (Hz3 : ((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)%Q + 1)%Q
                  == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn3; lia).
    assert (Hn4 : Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
                  = (Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) + 2)%Z) by lia.
    assert (Hz4 : ((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)%Q + 1 + 1)%Q
                  == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))) # 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn4; lia).
    assert (Hkey : (Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)
                     * (q_pow (-1) (Datatypes.S M)
                        / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
                     + (q_pow (-1) (Datatypes.S M)
                        / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
                   == q_pow (-1) (Datatypes.S M)
                      / q_fact (Datatypes.S (Datatypes.S (2 * M)))).
    { unfold c.
      transitivity (((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)%Q + 1)
                      * (q_pow (-1) (Datatypes.S M)
                         / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
      { ring. }
      rewrite Hz3.
      rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (Datatypes.S (2 * M))))).
      rewrite (lw0_q_div_int_mul_gen
                 (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
                 (q_pow (-1) (Datatypes.S M))
                 (q_fact (Datatypes.S (Datatypes.S (2 * M)))) Hpos).
      reflexivity. }
    assert (Hza : ((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)
                     * qpoly_eval acc x
                     + qpoly_eval acc x + qpoly_eval acc x)%Q
                  == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))) # 1)
                       * qpoly_eval acc x).
    { transitivity (((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)%Q + 1 + 1)
                      * qpoly_eval acc x).
      { ring. }
      rewrite Hz4. ring. }
    transitivity (cos_partial M x
                  + (x * (x * q_pow x (2 * M)))
                      * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1) * c + c)
                  + (x * (x * (x * q_pow x (2 * M))))
                      * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * M))) # 1)
                           * qpoly_eval acc x
                         + qpoly_eval acc x + qpoly_eval acc x)
                  + (x * (x * (x * (x * q_pow x (2 * M)))))
                      * qpoly_eval (qpoly_deriv acc) x)%Q.
    { ring. }
    unfold c.
    rewrite Hkey. rewrite Hza.
    unfold Qdiv. ring.
Qed.

Lemma lw0_cos_aux_deriv_eval_S : forall i acc x,
  qpoly_eval (qpoly_deriv (lw0_cos_aux (Datatypes.S i) acc)) x
  == - sin_partial i x
     + q_pow x (2 * Datatypes.S i)
         * ((Z.of_nat (Datatypes.S (2 * Datatypes.S i)) # 1)
              * qpoly_eval acc x)
     + q_pow x (Datatypes.S (2 * Datatypes.S i))
         * qpoly_eval (qpoly_deriv acc) x.
Proof.
  induction i as [|M IH]; intros acc x.
  - unfold sin_partial.
    set (c0 := (q_pow (-1) (Datatypes.S 0)
                / q_fact (Datatypes.S (Datatypes.S (2 * 0))))%Q).
    change (lw0_cos_aux (Datatypes.S 0) acc)
      with (lw0_cos_aux 0 (cons 0 (cons c0 acc))).
    change (lw0_cos_aux 0 (cons 0 (cons c0 acc)))
      with (cons (q_pow (-1) 0 / q_fact 0) (cons 0 (cons c0 acc))).
    change (qpoly_deriv
              (cons (q_pow (-1) 0 / q_fact 0) (cons 0 (cons c0 acc))))
      with (qpoly_add (cons 0 (cons c0 acc))
              (cons 0 (qpoly_deriv (cons 0 (cons c0 acc))))).
    rewrite (qpoly_eval_add (cons 0 (cons c0 acc))
               (cons 0 (qpoly_deriv (cons 0 (cons c0 acc)))) x).
    change (qpoly_eval
              (cons 0 (qpoly_deriv (cons 0 (cons c0 acc)))) x)
      with (0 + x * qpoly_eval (qpoly_deriv (cons 0 (cons c0 acc))) x).
    rewrite (qpoly_eval_deriv_cons 0 (cons c0 acc) x).
    change (qpoly_eval (cons 0 (cons c0 acc)) x)
      with (0 + x * (c0 + x * qpoly_eval acc x)).
    rewrite (qpoly_eval_deriv_cons c0 acc x).
    change (qpoly_eval (cons c0 acc) x)
      with (c0 + x * qpoly_eval acc x).
    change (sin_term 0 x)
      with (q_pow (-1) 0
              * (q_pow x (Datatypes.S (2 * 0))
                 / q_fact (Datatypes.S (2 * 0)))).
    change (q_pow (-1) 0) with 1%Q.
    change (q_pow x (Datatypes.S (2 * Datatypes.S 0)))
      with (x * q_pow x (2 * Datatypes.S 0))%Q.
    change (q_pow x (2 * Datatypes.S 0)) with (x * (x * q_pow x 0))%Q.
    change (q_pow x (Datatypes.S (2 * 0))) with (x * q_pow x 0)%Q.
    change (q_pow x 0) with 1%Q.
    change (Z.of_nat (Datatypes.S (2 * Datatypes.S 0)) # 1)
      with (1 + 1 + 1)%Q.
    assert (Hkey0 : (2 * x) * (q_pow (-1) (Datatypes.S 0)
                               / q_fact (Datatypes.S (Datatypes.S (2 * 0))))
                    == - (1 * ((x * 1)
                               / q_fact (Datatypes.S (2 * 0))))).
    { change (q_fact (Datatypes.S (Datatypes.S (2 * 0))))
        with (((2 # 1) * q_fact (Datatypes.S (2 * 0)))%Q).
      change (q_pow (-1) (Datatypes.S 0)) with (-1)%Q.
      assert (Hpos2 : (0 < 2)%Z) by lia.
      rewrite <- (Qmult_assoc (2 # 1) x
                    ((-1) / ((2 # 1) * q_fact (Datatypes.S (2 * 0))))).
      rewrite (Qmult_comm x
                 ((-1) / ((2 # 1) * q_fact (Datatypes.S (2 * 0))))).
      rewrite (Qmult_assoc (2 # 1)
                 ((-1) / ((2 # 1) * q_fact (Datatypes.S (2 * 0)))) x).
      rewrite (lw0_q_div_int_mul_gen 2 (-1)
                 (q_fact (Datatypes.S (2 * 0))) Hpos2).
      unfold Qdiv. ring. }
    transitivity ((2 * x) * c0
                  + (x * (x * 1)) * ((1 + 1 + 1) * qpoly_eval acc x)
                  + (x * (x * (x * 1)))
                      * qpoly_eval (qpoly_deriv acc) x)%Q.
    { ring. }
    unfold c0.
    rewrite Hkey0.
    unfold Qdiv. ring.
  - change (- sin_partial (Datatypes.S M) x)
      with (- (sin_partial M x + sin_term (Datatypes.S M) x))%Q.
    set (c := (q_pow (-1) (Datatypes.S (Datatypes.S M))
               / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S M))))%Q).
    change (lw0_cos_aux (Datatypes.S (Datatypes.S M)) acc)
      with (lw0_cos_aux (Datatypes.S M) (cons 0 (cons c acc))).
    rewrite (IH (cons 0 (cons c acc)) x).
    change (qpoly_eval (cons 0 (cons c acc)) x)
      with (0 + x * (c + x * qpoly_eval acc x)).
    change (qpoly_deriv (cons 0 (cons c acc)))
      with (qpoly_add (cons c acc) (cons 0 (qpoly_deriv (cons c acc)))).
    rewrite (qpoly_eval_add (cons c acc)
               (cons 0 (qpoly_deriv (cons c acc))) x).
    change (qpoly_eval (cons 0 (qpoly_deriv (cons c acc))) x)
      with (0 + x * qpoly_eval (qpoly_deriv (cons c acc)) x).
    rewrite (qpoly_eval_deriv_cons c acc x).
    change (qpoly_eval (cons c acc) x)
      with (c + x * qpoly_eval acc x).
    change (sin_term (Datatypes.S M) x)
      with (q_pow (-1) (Datatypes.S M)
              * (q_pow x (Datatypes.S (2 * Datatypes.S M))
                 / q_fact (Datatypes.S (2 * Datatypes.S M)))).
    assert (H2 : Datatypes.S (2 * Datatypes.S M)
                 = Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) by lia.
    rewrite H2.
    assert (H2b : (2 * Datatypes.S M)%nat
                  = Datatypes.S (Datatypes.S (2 * M))) by lia.
    rewrite H2b.
    assert (H4 : Datatypes.S (2 * Datatypes.S (Datatypes.S M))
                 = Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))) by lia.
    rewrite H4.
    assert (H3 : (2 * Datatypes.S (Datatypes.S M))%nat
                 = Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))) by lia.
    rewrite H3.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
      with (x * q_pow x (Datatypes.S (Datatypes.S (2 * M))))%Q.
    change (q_pow x (Datatypes.S (Datatypes.S (2 * M))))
      with (x * q_pow x (Datatypes.S (2 * M)))%Q.
    change (q_pow x (Datatypes.S (2 * M)))
      with (x * q_pow x (2 * M))%Q.
    assert (Hpos4 : (0 < Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))%Z) by lia.
    assert (Hn4c : Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))
                   = (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) + 1)%Z) by lia.
    assert (Hz3c : ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)%Q + 1)%Q
                   == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))) # 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn4c; lia).
    assert (Hn5c : Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
                   = (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) + 2)%Z) by lia.
    assert (Hz5c : ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)%Q + 1 + 1)%Q
                   == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))) # 1)%Q)
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn5c; lia).
    assert (HkeyM : (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)
                      * (q_pow (-1) (Datatypes.S (Datatypes.S M))
                         / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
                      + (q_pow (-1) (Datatypes.S (Datatypes.S M))
                         / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
                    == - (q_pow (-1) (Datatypes.S M)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
    { unfold c.
      transitivity (((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)%Q + 1)
                      * (q_pow (-1) (Datatypes.S (Datatypes.S M))
                         / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))).
      { ring. }
      rewrite Hz3c.
      rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
      rewrite (lw0_q_div_int_mul_gen
                 (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
                 (q_pow (-1) (Datatypes.S (Datatypes.S M)))
                 (q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))) Hpos4).
      change (q_pow (-1) (Datatypes.S (Datatypes.S M)))
        with ((-1) * q_pow (-1) (Datatypes.S M))%Q.
      unfold Qdiv. ring. }
    assert (HzaC : ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)
                      * qpoly_eval acc x
                      + qpoly_eval acc x + qpoly_eval acc x)%Q
                   == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))) # 1)
                        * qpoly_eval acc x).
    { transitivity (((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)%Q + 1 + 1)
                      * qpoly_eval acc x).
      { ring. }
      rewrite Hz5c. ring. }
    transitivity (- sin_partial M x
                  + (x * (x * (x * q_pow x (2 * M))))
                      * ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1) * c + c)
                  + (x * (x * (x * (x * q_pow x (2 * M)))))
                      * ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))) # 1)
                           * qpoly_eval acc x
                         + qpoly_eval acc x + qpoly_eval acc x)
                  + (x * (x * (x * (x * (x * q_pow x (2 * M))))))
                      * qpoly_eval (qpoly_deriv acc) x)%Q.
    { ring. }
    unfold c.
    rewrite H2.
    rewrite HkeyM. rewrite HzaC.
    unfold Qdiv. ring.
Qed.

(* Delivered face one: σ_N' = γ_N (no shift). *)
Lemma lw0_sin_qp_deriv_eval : forall N x,
  qpoly_eval (qpoly_deriv (lw0_sin_qp N)) x == cos_partial N x.
Proof.
  intros N x. unfold lw0_sin_qp.
  rewrite (lw0_sin_aux_deriv_eval N nil x).
  change (qpoly_eval (qpoly_deriv nil) x) with 0%Q.
  change (qpoly_eval nil x) with 0%Q.
  assert (H0 : q_pow x (Datatypes.S (2 * N))
                 * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * N))) # 1) * 0) == 0) by ring.
  assert (H1 : q_pow x (Datatypes.S (Datatypes.S (2 * N))) * 0 == 0) by ring.
  rewrite H0. rewrite H1. ring.
Qed.

(* Delivered face two: γ_{S N}' = -σ_N (shift by one). *)
Lemma lw0_cos_qp_deriv_eval : forall N x,
  qpoly_eval (qpoly_deriv (lw0_cos_qp (Datatypes.S N))) x == - sin_partial N x.
Proof.
  intros N x. unfold lw0_cos_qp.
  rewrite (lw0_cos_aux_deriv_eval_S N nil x).
  change (qpoly_eval (qpoly_deriv nil) x) with 0%Q.
  change (qpoly_eval nil x) with 0%Q.
  assert (H0 : q_pow x (2 * Datatypes.S N)
                 * ((Z.of_nat (Datatypes.S (2 * Datatypes.S N)) # 1) * 0) == 0) by ring.
  assert (H1 : q_pow x (Datatypes.S (2 * Datatypes.S N)) * 0 == 0) by ring.
  rewrite H0. rewrite H1. ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Absolute-value envelope of the paired product (S05-wave construction; the proof face is term-by-term suppression by Qabs_triangle). *)
(* Mathematical content: |<f,g>_q| = |q·Σ_j c_j q^j/(j+1)| <= |q|·Σ_j |c_j|·|q|^j/(j+1) *)
(* (c_j the coefficients of mul f g; the right side is the value at |q| of the integral slice of the abs map over mul f g). *)
(* Both sides of the engine statement take the same ai form: |A_k(p)(x)| <= A_k(map Qabs p)(|x|); in the induction step *)
(* the segment head |a/(z#1)| is suppressed by pure == via Qabs_Qmult + Qabs_Qinv + Qabs_pos (for z positive, *)
(* |z#1| == z#1); the whole piece has no division-order stretching (Qmult_le_compat_r exists only in the right-multiplication form; the left stretch *)
(* has no library piece, so this shape avoids it; the upgrade shape (mul(map abs f)(map abs g)) is still missing the coefficient-advantage *)
(* suppression and the removal of the 1/(j+1) factor, two stages; registered as unfinished (the upgrade segment is not forced). *)
(* ------------------------------------------------------------------ *)

(* List mapping: apply h coefficientwise. The abs map is qpoly_map Qabs. *)
Fixpoint qpoly_map (h : Q -> Q) (p : qpoly) : qpoly :=
  match p with
  | nil => nil
  | cons a p' => cons (h a) (qpoly_map h p')
  end.

(* The absolute value == for positive denominators: |a/(z#1)| == |a|/(z#1). *)
Lemma lw0_q_abs_div : forall (z : Z) (a : Q),
  (0 < z)%Z -> Qabs (a / (z # 1)) == Qabs a / (z # 1).
Proof.
  intros z a Hz.
  assert (H0 : (0 <= (z # 1))%Q) by (unfold Qle; cbn [Qnum Qden]; lia).
  change (a / (z # 1)) with (a * / (z # 1)).
  change (Qabs a / (z # 1)) with (Qabs a * / (z # 1)).
  rewrite Qabs_Qmult.
  rewrite Qabs_Qinv.
  rewrite (Qabs_pos (z # 1) H0).
  reflexivity.
Qed.

(* The bridge from == to <= (read off directly at the Z level). *)
Lemma lw0_q_eq_le : forall x y : Q, x == y -> x <= y.
Proof.
  intros x y Hxy.
  unfold Qeq in Hxy. unfold Qle.
  rewrite Hxy. apply Z.le_refl.
Qed.

(* Left-multiplication monotonicity (the stdlib only has the right-multiplication Qmult_le_compat_r; the left form is built here). *)
Lemma lw0_q_mult_le_l : forall c x y : Q, (0 <= c)%Q -> x <= y -> c * x <= c * y.
Proof.
  intros c x y Hc Hxy.
  apply (Qle_trans (c * x) (x * c)).
  - apply lw0_q_eq_le. apply Qmult_comm.
  - apply (Qle_trans (x * c) (y * c)).
    + apply Qmult_le_compat_r; [exact Hxy | exact Hc].
    + apply (Qle_trans (y * c) (c * y)).
      * apply lw0_q_eq_le. apply Qmult_comm.
      * apply Qle_refl.
Qed.

(* Integral-slice triangle engine: |A_k(p)(x)| <= A_k(map Qabs p)(|x|). *)
Lemma lw0_qp_ai_abs_bound : forall p k x,
  Qabs (qpoly_eval (lw0_qp_ai p k) x)
  <= qpoly_eval (lw0_qp_ai (qpoly_map Qabs p) k) (Qabs x).
Proof.
  induction p as [|a p IH]; intros k x.
  - change (qpoly_eval (lw0_qp_ai nil k) x) with 0%Q.
    change (lw0_qp_ai (qpoly_map Qabs nil) k) with (@nil Q).
    change (qpoly_eval (@nil Q) (Qabs x)) with 0%Q.
    change (Qabs 0) with 0%Q.
    apply Qle_refl.
  - assert (Hpos : (0 < Z.of_nat (S k))%Z) by lia.
    change (qpoly_map Qabs (cons a p)) with (cons (Qabs a) (qpoly_map Qabs p)).
    change (lw0_qp_ai (cons (Qabs a) (qpoly_map Qabs p)) k)
      with (cons (Qabs a / (Z.of_nat (S k) # 1))
                    (lw0_qp_ai (qpoly_map Qabs p) (S k))).
    change (qpoly_eval
              (cons (Qabs a / (Z.of_nat (S k) # 1))
                    (lw0_qp_ai (qpoly_map Qabs p) (S k))) (Qabs x))
      with (Qabs a / (Z.of_nat (S k) # 1)
              + Qabs x * qpoly_eval (lw0_qp_ai (qpoly_map Qabs p) (S k)) (Qabs x)).
    rewrite (lw0_qp_ai_cons_eval a p k x).
    apply (Qle_trans
            (Qabs (a / (Z.of_nat (S k) # 1)
                    + x * qpoly_eval (lw0_qp_ai p (S k)) x))
            (Qabs (a / (Z.of_nat (S k) # 1))
              + Qabs (x * qpoly_eval (lw0_qp_ai p (S k)) x))).
    + apply Qabs_triangle.
    + rewrite (lw0_q_abs_div (Z.of_nat (S k)) a Hpos).
      rewrite (Qabs_Qmult x (qpoly_eval (lw0_qp_ai p (S k)) x)).
      apply Qplus_le_compat.
      * apply Qle_refl.
      * apply (lw0_q_mult_le_l (Qabs x)).
        -- apply Qabs_nonneg.
        -- apply IH.
Qed.

(* Delivered face: the absolute-value envelope of the paired product (integral-slice form; the coefficient-advantage upgrade segment of the suggested form is unfinished). *)
Lemma lw0_pair_abs_bound : forall f g q,
  Qabs (lw0_qp_pair f g q)
  <= Qabs q * qpoly_eval (lw0_qp_ai (qpoly_map Qabs (qpoly_mul f g)) 0) (Qabs q).
Proof.
  intros f g q.
  unfold lw0_qp_pair. unfold lw0_qp_antideriv.
  change (qpoly_eval (cons 0 (lw0_qp_ai (qpoly_mul f g) 0)) q)
    with (0 + q * qpoly_eval (lw0_qp_ai (qpoly_mul f g) 0) q).
  rewrite Qplus_0_l.
  rewrite (Qabs_Qmult q (qpoly_eval (lw0_qp_ai (qpoly_mul f g) 0) q)).
  apply (lw0_q_mult_le_l (Qabs q)).
  - apply Qabs_nonneg.
  - apply (lw0_qp_ai_abs_bound (qpoly_mul f g) 0 q).
Qed.




(* ------------------------------------------------------------------ *)
(* First cut of the lw0_F infrastructure (the ENDPOINT6 §D correct route, tail-segment construction). *)
(* The eval-layer additivity of deriv through add (the m=1 layer): deriv(add p q) and *)
(* add(deriv p)(deriv q) are equal only at eval, not as lists (the diagnosis notes of lines 406-409 *)
(* are on file), so it is established only at the eval layer. Proof route: structural induction on p (the cons-0 core), with v and x *)
(* generalized throughout; the cons-cons step uses qpoly_eval_add + IH + ring twice. Zero length *)
(* induction and zero revived deleted pieces (lw0_qp_eval_deriv_iter_add/lw0_qp_deriv_iter_zero *)
(* both untouched; the iterated layer m-induction version needs an I+CD mutual induction of the same level plus a nat degree factor; registered as unfinished). *)
(* ------------------------------------------------------------------ *)

(* Iterated differentiation of nil is nil (internal bridge). *)
Lemma lw0_deriv_iter_nil : forall n : nat, qpoly_deriv_iter n nil = nil.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (qpoly_deriv_iter (Datatypes.S n) nil)
      with (qpoly_deriv (qpoly_deriv_iter n nil)).
    rewrite IH.
    reflexivity.
Qed.

(* The eval-layer additivity of deriv through add (the m=1 layer). *)
Lemma lw0_deriv_add_eval : forall p v x,
  qpoly_eval (qpoly_deriv (qpoly_add p v)) x ==
  qpoly_eval (qpoly_deriv p) x + qpoly_eval (qpoly_deriv v) x.
Proof.
  induction p as [|a p IH]; intros v x.
  - change (qpoly_add nil v) with v.
    change (qpoly_deriv (@nil Q)) with (@nil Q).
    change (qpoly_eval (@nil Q) x) with 0%Q.
    symmetry.
    apply Qplus_0_l.
  - destruct v as [|b v'].
    + change (qpoly_add (cons a p) nil) with (cons a p).
      change (qpoly_deriv (@nil Q)) with (@nil Q).
      change (qpoly_eval (@nil Q) x) with 0%Q.
      symmetry.
      apply Qplus_0_r.
    + change (qpoly_add (cons a p) (cons b v'))
        with (cons (a + b) (qpoly_add p v')).
      change (qpoly_deriv (cons (a + b) (qpoly_add p v')))
        with (qpoly_add (qpoly_add p v')
              (cons 0 (qpoly_deriv (qpoly_add p v')))).
      rewrite (qpoly_eval_add (qpoly_add p v')
                (cons 0 (qpoly_deriv (qpoly_add p v'))) x).
      rewrite (qpoly_eval_add p v' x).
      change (qpoly_eval (cons 0 (qpoly_deriv (qpoly_add p v'))) x)
        with (0 + x * qpoly_eval (qpoly_deriv (qpoly_add p v')) x).
      rewrite (IH v' x).
      change (qpoly_deriv (cons a p))
        with (qpoly_add p (cons 0 (qpoly_deriv p))).
      rewrite (qpoly_eval_add p (cons 0 (qpoly_deriv p)) x).
      change (qpoly_eval (cons 0 (qpoly_deriv p)) x)
        with (0 + x * qpoly_eval (qpoly_deriv p) x).
      change (qpoly_deriv (cons b v'))
        with (qpoly_add v' (cons 0 (qpoly_deriv v'))).
      rewrite (qpoly_eval_add v' (cons 0 (qpoly_deriv v')) x).
      change (qpoly_eval (cons 0 (qpoly_deriv v')) x)
        with (0 + x * qpoly_eval (qpoly_deriv v') x).
      ring.
Qed.

(* ------------------------------------------------------------------ *)
(* The lw0_F system proper (S05 final-segment construction; the second cut of the ENDPOINT6 §D correct route). *)
(* Pillar I: the eval-layer additivity of deriv through add (at level m); pillar CD: the cons-shift *)
(* Leibniz identity (t·W)^{(S m)} == t·W^{(S m)} + (S m)·W^{(m)} (the degree factor *)
(* Z.of_nat (S m) # 1 cannot be dropped). The two pillars are joined by m-induction on their conjunction: the cons-cons step of I(S m) *)
(* takes CD(m) plus a list-induction bootstrap on p; CD(S m) takes I(S m) + CD(m) + *)
(* a deriv_iter reordering. Zero length induction and zero revived deleted pieces (neither deleted-piece statement reappears; *)
(* this is a fresh statement face). *)
(* ------------------------------------------------------------------ *)

Lemma lw0_deriv_iter_cons_add_joint :
  forall m : nat,
    (forall p v x,
      qpoly_eval (qpoly_deriv_iter m (qpoly_add p v)) x ==
      qpoly_eval (qpoly_deriv_iter m p) x + qpoly_eval (qpoly_deriv_iter m v) x)
    /\ (forall c w x,
      qpoly_eval (qpoly_deriv_iter (Datatypes.S m) (cons c w)) x ==
      x * qpoly_eval (qpoly_deriv_iter (Datatypes.S m) w) x
      + (Z.of_nat (Datatypes.S m) # 1) * qpoly_eval (qpoly_deriv_iter m w) x).
Proof.
  induction m as [|m [IHadd IHcons]].
  - split.
    + intros p v x.
      change (qpoly_deriv_iter 0 (qpoly_add p v)) with (qpoly_add p v).
      change (qpoly_deriv_iter 0 p) with p.
      change (qpoly_deriv_iter 0 v) with v.
      apply qpoly_eval_add.
    + intros c w x.
      change (qpoly_deriv_iter 1 (cons c w)) with (qpoly_deriv (cons c w)).
      rewrite (qpoly_eval_deriv_cons c w x).
      change (qpoly_deriv_iter 1 w) with (qpoly_deriv w).
      change (qpoly_deriv_iter 0 w) with w.
      change (Z.of_nat 1 # 1) with 1%Q.
      rewrite Qmult_1_l.
      ring.
  - assert (Istep : forall p v x,
        qpoly_eval (qpoly_deriv_iter (Datatypes.S m) (qpoly_add p v)) x ==
        qpoly_eval (qpoly_deriv_iter (Datatypes.S m) p) x
        + qpoly_eval (qpoly_deriv_iter (Datatypes.S m) v) x).
    { induction p as [|a p IHp]; intros v x.
      - change (qpoly_add nil v) with v.
        rewrite (lw0_deriv_iter_nil (Datatypes.S m)).
        change (qpoly_eval nil x) with 0%Q.
        symmetry. apply Qplus_0_l.
      - destruct v as [|b v'].
        + rewrite qpoly_add_r_nil.
          rewrite (lw0_deriv_iter_nil (Datatypes.S m)).
          change (qpoly_eval nil x) with 0%Q.
          symmetry. apply Qplus_0_r.
        + change (qpoly_add (cons a p) (cons b v'))
            with (cons (a + b) (qpoly_add p v')).
          rewrite (IHcons (a + b) (qpoly_add p v') x).
          rewrite (IHp v' x).
          rewrite (IHadd p v' x).
          rewrite (IHcons a p x).
          rewrite (IHcons b v' x).
          ring. }
    split.
    + exact Istep.
    + intros c w x.
      change (qpoly_deriv_iter (Datatypes.S (Datatypes.S m)) (cons c w))
        with (qpoly_deriv (qpoly_deriv_iter (Datatypes.S m) (cons c w))).
      rewrite (qpoly_deriv_iter_commute m (cons c w)).
      change (qpoly_deriv (cons c w))
        with (qpoly_add w (cons 0 (qpoly_deriv w))).
      rewrite (Istep w (cons 0 (qpoly_deriv w)) x).
      rewrite (IHcons 0 (qpoly_deriv w) x).
      rewrite <- (qpoly_deriv_iter_commute (Datatypes.S m) w).
      rewrite <- (qpoly_deriv_iter_commute m w).
      assert (Hz : Z.of_nat (Datatypes.S (Datatypes.S m))
                   = (Z.of_nat (Datatypes.S m) + 1)%Z) by lia.
      rewrite Hz.
      assert (Hcoef : ((Z.of_nat (Datatypes.S m) + 1) # 1)%Q
                      == (Z.of_nat (Datatypes.S m) # 1) + 1%Q).
      { unfold Qeq. simpl. lia. }
      rewrite Hcoef.
      ring.
Qed.

(* Public statement of pillar I (eval-layer additivity at level m). *)
Lemma lw0_deriv_iter_add_eval : forall m p v x,
  qpoly_eval (qpoly_deriv_iter m (qpoly_add p v)) x ==
  qpoly_eval (qpoly_deriv_iter m p) x + qpoly_eval (qpoly_deriv_iter m v) x.
Proof. intros m p v x. exact (proj1 (lw0_deriv_iter_cons_add_joint m) p v x). Qed.

(* Public statement of pillar CD (the cons-shift Leibniz identity). *)
Lemma lw0_deriv_iter_cons_eval : forall m c w x,
  qpoly_eval (qpoly_deriv_iter (Datatypes.S m) (cons c w)) x ==
  x * qpoly_eval (qpoly_deriv_iter (Datatypes.S m) w) x
  + (Z.of_nat (Datatypes.S m) # 1) * qpoly_eval (qpoly_deriv_iter m w) x.
Proof. intros m c w x. exact (proj2 (lw0_deriv_iter_cons_add_joint m) c w x). Qed.

(* The degree-exhaustion budget predicate (double-spend form): trivially true on nil; the cons head is not guaranteed to vanish in 0 steps, *)
(* the S n step splits the budget into two expenditures over the two sublists (S n and n, one each). *)
Fixpoint lw0_die (p : qpoly) (n : nat) : bool :=
  match p with
  | nil => true
  | cons _ p' =>
      match n with
      | Datatypes.O => false
      | Datatypes.S n' => lw0_die p' (Datatypes.S n') && lw0_die p' n'
      end
  end.

(* Budget honored: when die p n = true the n-fold iterated derivative is pointwise zero (eval layer). *)
Lemma lw0_die_zero : forall p n x,
  lw0_die p n = true -> qpoly_eval (qpoly_deriv_iter n p) x == 0%Q.
Proof.
  induction p as [|a p IH]; intros n x Hn.
  - rewrite (lw0_deriv_iter_nil n). reflexivity.
  - destruct n as [|n'].
    + simpl in Hn. discriminate Hn.
    + simpl in Hn. apply andb_true_iff in Hn. destruct Hn as [H1 H2].
      rewrite (lw0_deriv_iter_cons_eval n' a p x).
      rewrite (IH (Datatypes.S n') x H1).
      rewrite (IH n' x H2).
      ring.
Qed.

(* The Q-level carrier of the alternating sign (-1)^j. *)
Fixpoint lw0_alt (j : nat) : Q :=
  match j with
  | Datatypes.O => 1%Q
  | Datatypes.S j' => Qopp (lw0_alt j')
  end.

Lemma lw0_alt_opp : forall j : nat, lw0_alt (Datatypes.S j) == Qopp (lw0_alt j).
Proof. intros j. reflexivity. Qed.

(* The eval-layer coherence of the second deriv pass through scalar (the cons-0 core, list induction). *)
Lemma lw0_deriv2_scalar_eval : forall c p x,
  qpoly_eval (qpoly_deriv_iter 2 (qpoly_scalar c p)) x
  == c * qpoly_eval (qpoly_deriv_iter 2 p) x.
Proof.
  intros c p. induction p as [|b p IH]; intros x.
  - change (qpoly_scalar c nil) with (@nil Q).
    rewrite (lw0_deriv_iter_nil 2).
    change (qpoly_eval nil x) with 0%Q.
    ring.
  - change (qpoly_scalar c (cons b p)) with (cons (c * b) (qpoly_scalar c p)).
    change (qpoly_deriv_iter 2 (cons (c * b) (qpoly_scalar c p)))
      with (qpoly_deriv (qpoly_deriv (cons (c * b) (qpoly_scalar c p)))).
    change (qpoly_deriv (cons (c * b) (qpoly_scalar c p)))
      with (qpoly_add (qpoly_scalar c p)
              (cons 0 (qpoly_deriv (qpoly_scalar c p)))).
    rewrite (lw0_deriv_add_eval (qpoly_scalar c p)
               (cons 0 (qpoly_deriv (qpoly_scalar c p))) x).
    rewrite (qpoly_eval_deriv_scalar c p x).
    rewrite (qpoly_eval_scalar c (qpoly_deriv p) x).
    rewrite (qpoly_eval_deriv_cons 0 (qpoly_deriv (qpoly_scalar c p)) x).
    rewrite (qpoly_eval_deriv_scalar c p x).
    rewrite (qpoly_eval_scalar c (qpoly_deriv p) x).
    change (qpoly_deriv (qpoly_deriv (qpoly_scalar c p)))
      with (qpoly_deriv_iter 2 (qpoly_scalar c p)).
    rewrite (IH x).
    change (qpoly_deriv_iter 2 (cons b p))
      with (qpoly_deriv (qpoly_deriv (cons b p))).
    change (qpoly_deriv (cons b p)) with (qpoly_add p (cons 0 (qpoly_deriv p))).
    rewrite (lw0_deriv_add_eval p (cons 0 (qpoly_deriv p)) x).
    rewrite (qpoly_eval_deriv_cons 0 (qpoly_deriv p) x).
    change (qpoly_deriv (qpoly_deriv p)) with (qpoly_deriv_iter 2 p).
    ring.
Qed.

(* The alternating-sum operator: lw0_F f J = Σ_{j<=J} (-1)^j · f^{(2j)} (at the list level, lowest degree first). *)
Fixpoint lw0_F_aux (f : qpoly) (c : Q) (J : nat) : qpoly :=
  match J with
  | Datatypes.O => qpoly_scalar c f
  | Datatypes.S J' =>
      qpoly_add (lw0_F_aux f c J')
        (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
           (qpoly_deriv_iter (2 * Datatypes.S J') f))
  end.

Definition lw0_F (f : qpoly) (J : nat) : qpoly := lw0_F_aux f 1%Q J.

(* F plus its second derivative equals c·f + tail term (the closed form of the alternating cancellation; the tail coefficient is (-1)^J). *)
Lemma lw0_F_aux_plus_deriv2 : forall J f c x,
  qpoly_eval (lw0_F_aux f c J) x
  + qpoly_eval (qpoly_deriv_iter 2 (lw0_F_aux f c J)) x ==
  c * qpoly_eval f x
  + c * lw0_alt J * qpoly_eval (qpoly_deriv_iter (2 * Datatypes.S J) f) x.
Proof.
  induction J as [|J' IH]; intros f c x.
  - change (lw0_F_aux f c 0) with (qpoly_scalar c f).
    rewrite (qpoly_eval_scalar c f x).
    rewrite (lw0_deriv2_scalar_eval c f x).
    change (lw0_alt 0%nat) with 1%Q.
    change (2 * Datatypes.S 0)%nat with 2%nat.
    ring.
  - change (lw0_F_aux f c (Datatypes.S J'))
      with (qpoly_add (lw0_F_aux f c J')
              (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                 (qpoly_deriv_iter (2 * Datatypes.S J') f))).
    rewrite (qpoly_eval_add (lw0_F_aux f c J')
              (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                 (qpoly_deriv_iter (2 * Datatypes.S J') f)) x).
    rewrite (lw0_deriv_iter_add_eval 2 (lw0_F_aux f c J')
               (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                  (qpoly_deriv_iter (2 * Datatypes.S J') f)) x).
    transitivity (c * qpoly_eval f x
                  + c * lw0_alt J' * qpoly_eval (qpoly_deriv_iter (2 * Datatypes.S J') f) x
                  + (qpoly_eval (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                       (qpoly_deriv_iter (2 * Datatypes.S J') f)) x
                    + qpoly_eval (qpoly_deriv_iter 2
                         (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                            (qpoly_deriv_iter (2 * Datatypes.S J') f))) x)).
    + rewrite <- (IH f c x). ring.
    + rewrite (qpoly_eval_scalar (c * lw0_alt (Datatypes.S J'))%Q
                (qpoly_deriv_iter (2 * Datatypes.S J') f) x).
      rewrite (lw0_deriv2_scalar_eval (c * lw0_alt (Datatypes.S J'))%Q
                 (qpoly_deriv_iter (2 * Datatypes.S J') f) x).
      rewrite <- (lw0_qp_deriv_iter_plus 2 (2 * Datatypes.S J') f).
    replace (2 + 2 * Datatypes.S J')%nat
      with (2 * Datatypes.S (Datatypes.S J'))%nat by lia.
    rewrite (lw0_alt_opp J').
    ring.
Qed.

(* Delivered face: under an exhausted tail budget, F + the second derivative of F == f (alternating cancellation + tail annihilation). *)
Lemma lw0_F_plus_deriv2 : forall f J x,
  lw0_die f (2 * Datatypes.S J) = true ->
  qpoly_eval (lw0_F f J) x + qpoly_eval (qpoly_deriv_iter 2 (lw0_F f J)) x
  == qpoly_eval f x.
Proof.
  intros f J x Hdie.
  unfold lw0_F.
  rewrite (lw0_F_aux_plus_deriv2 J f 1%Q x).
  rewrite (lw0_die_zero f (2 * Datatypes.S J) x Hdie).
  ring.
Qed.


(* ========================================================================== *)
(* Tail-segment construction: Real-layer packaging (the lw0_*_series_real family), the last brick of the S05 wave *)
(* ------------------------------------------------------------              *)
(* Mission: wrap the S10 series partial-sum stand-in layer into the S02 Real layer, and with the two S10 *)
(*   Defined shells (cauchy_real_sin / cauchy_real_cos) establish pointwise-zero-difference transport shells. *)
(* Dependencies: S10_KVQuantTrig (sc_sin_partial_cauchy_bounded / *)
(*   sc_cos_partial_cauchy_bounded, the two Cauchy source pieces; cauchy_real_sin/cos); *)
(*   S02_CauchyComplete (Real/real_eq/q_abs_self_zero/Qle_to_QleT'/ *)
(*   Qcompare_comp/Qlt_alt, visible transitively through the Require face of S10). *)
(* Benchmarks: the S02 real_const constant embedding (a Defined computable precedent) and real_eq_refl *)
(*   (the pointwise-zero-difference equality pattern). *)
(* Constructivity: the whole piece is closed by Defined/Qed, zero admitted literals; the wrapping projection bodies take the pointwise S10 partial-sum form, *)
(*   and the Cauchy bound closes reflexively with B := Qabs q (QleT' (Qabs q) (Qabs q)). *)
(* Build recipe: as in the header; S10_KVQuantTrig.vo must be ready in the vo tree. *)
(* Same-name-different-body warning: after the Require of this segment, sin_partial / cos_partial refer to the *)
(*   S10 bodies (different bodies sharing names with the stand-in layer earlier in this file); all references in this segment *)
(*   are to the S10 bodies, as required by the unfold route of the transport shells; the resolved faces fixed earlier in the file are unaffected. *)
(* ========================================================================== *)

(* The S10 head family uses Require Import (not Export), so the S02 Real-layer names do not pass through; *)
(* this segment Requires S02 explicitly (Real/real_eq/q_abs_self_zero etc.) before S10. *)

(* Delivered face: the Real-layer wrapping of the sin series at q (projection body pointwise sin_partial n q). *)
Definition lw0_sin_series_real (q : Q) : Real.
Proof.
  exists (fun n : nat => sin_partial n q).
  intros eps Heps.
  destruct (sc_sin_partial_cauchy_bounded (Qabs q) eps
             (Qle_to_QleT' 0 (Qabs q) (Qabs_nonneg q)) Heps) as [N HN].
  exists N. intros m n Hm Hn.
  apply (HN m n Hm Hn q). apply Qle_to_QleT'. apply Qle_refl.
Defined.

(* Delivered face: the Real-layer wrapping of the cos series at q (projection body pointwise cos_partial n q). *)
Definition lw0_cos_series_real (q : Q) : Real.
Proof.
  exists (fun n : nat => cos_partial n q).
  intros eps Heps.
  destruct (sc_cos_partial_cauchy_bounded (Qabs q) eps
             (Qle_to_QleT' 0 (Qabs q) (Qabs_nonneg q)) Heps) as [N HN].
  exists N. intros m n Hm Hn.
  apply (HN m n Hm Hn q). apply Qle_to_QleT'. apply Qle_refl.
Defined.

(* Transport shell: the S10 double Defined shells and this file's wrapping are equal in the Real layer (the pointwise-zero-difference route; *)
(* both-side projections reduce identically by conversion: closed by Qabs_wd + Qeq_refl, with the Qcompare_comp bridge). *)
Lemma lw0_sin_series_real_eq : forall q : Q,
  real_eq (cauchy_real_sin (real_const q)) (lw0_sin_series_real q).
Proof.
  intros q eps Heps. exists O. intros n Hn.
  (* Both-side projections reduce by conversion to sin_partial n q: closed by Qabs_wd then Qeq_refl *)
  assert (Hz : Qabs (projT1 (cauchy_real_sin (real_const q)) n
               - projT1 (lw0_sin_series_real q) n) == 0).
  { apply (Qeq_trans _ (Qabs (sin_partial n q - sin_partial n q)) _).
    - apply Qabs_wd. apply Qeq_refl.
    - exact (qeqT_imp_qeq _ _ (q_abs_self_zero _)). }
  unfold QltT, Qlt_bool.
  assert (H0lt : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hcmp0 : Qcompare 0 eps = Lt) by (apply Qlt_alt; exact H0lt).
  assert (Hcmp : Qcompare (Qabs (projT1 (cauchy_real_sin (real_const q)) n
               - projT1 (lw0_sin_series_real q) n)) eps = Lt).
  { assert (Hc1 : Qcompare (Qabs (projT1 (cauchy_real_sin (real_const q)) n
                 - projT1 (lw0_sin_series_real q) n)) eps = Qcompare 0 eps).
    { exact (Qcompare_comp _ 0 Hz eps eps (Qeq_refl eps)). }
    rewrite Hc1. exact Hcmp0. }
  rewrite Hcmp. reflexivity.
Qed.

(* Transport shell: the symmetric cos-side piece. *)
Lemma lw0_cos_series_real_eq : forall q : Q,
  real_eq (cauchy_real_cos (real_const q)) (lw0_cos_series_real q).
Proof.
  intros q eps Heps. exists O. intros n Hn.
  (* Both-side projections reduce by conversion to cos_partial n q: closed by Qabs_wd then Qeq_refl *)
  assert (Hz : Qabs (projT1 (cauchy_real_cos (real_const q)) n
               - projT1 (lw0_cos_series_real q) n) == 0).
  { apply (Qeq_trans _ (Qabs (cos_partial n q - cos_partial n q)) _).
    - apply Qabs_wd. apply Qeq_refl.
    - exact (qeqT_imp_qeq _ _ (q_abs_self_zero _)). }
  unfold QltT, Qlt_bool.
  assert (H0lt : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hcmp0 : Qcompare 0 eps = Lt) by (apply Qlt_alt; exact H0lt).
  assert (Hcmp : Qcompare (Qabs (projT1 (cauchy_real_cos (real_const q)) n
               - projT1 (lw0_cos_series_real q) n)) eps = Lt).
  { assert (Hc1 : Qcompare (Qabs (projT1 (cauchy_real_cos (real_const q)) n
                 - projT1 (lw0_cos_series_real q) n)) eps = Qcompare 0 eps).
    { exact (Qcompare_comp _ 0 Hz eps eps (Qeq_refl eps)). }
    rewrite Hc1. exact Hcmp0. }
  rewrite Hcmp. reflexivity.
Qed.


(* ================= Section 5: integrality of the endpoint functional value ================= *)
(* Section body source: LW0Integrality2.v, current state 932 lines, md5
   2f53d4d44043134dae107b28c889be14 (the K_integer main-witness-in-section version), captured on
   2026 09 29. Embedded adaptation face: qpoly_zero, qpoly_opp and lw0_mono share shapes and names
   with Section 4; take the Section 4 copies, zero redefinition in this section; the Require face, the
   extraction face and the axiom self-audit face merge into the file-level tail section. Re-verify
   against the S07 finalized version by the triple. *)

(* ------------------------------------------------------------------ *)
(* S05 adaptation shell (pending merge; see header).                   *)
(* ------------------------------------------------------------------ *)


Lemma lw0_eval_opp : forall p x,
  qpoly_eval (qpoly_opp p) x == - (qpoly_eval p x).
Proof.
  intro p; induction p as [|a p IH]; intro x; simpl.
  - ring.
  - rewrite IH; ring.
Qed.

Lemma lw0_Qmake_plus : forall x y : Z,
  (x # 1)%Q + (y # 1)%Q == ((x + y) # 1)%Q.
Proof.
  intros x y. unfold Qeq, Qeq_bool. simpl.
  repeat rewrite Z.mul_1_r. reflexivity.
Qed.

(* The Qmake-atom glue bridge: ((1+z)#1) is a Qmake atom for ring; this    *)
(* turns it into the Qplus form 1 + (z#1) that ring closes.                *)
Lemma lw0_Qmake_succ : forall z : Z, ((1 + z) # 1)%Q == 1 + (z # 1)%Q.
Proof.
  intros z. unfold Qeq, Qeq_bool. simpl.
  repeat rewrite Z.mul_1_r. reflexivity.
Qed.

(* Handover note: the setoid rewrite of the Qeq lemma with the Qmake head would descend into a Qeq_bool expansion- *)
(* shaped search and fail (first-hand .err evidence). So every (1+z)#1 atom reshaping avoids rewrite, *)
(* and instead uses the Leibniz twin piece below + pure replace (no setoid machinery). *)
Lemma lw0_Qmake_succ_eq : forall z : Z,
  ((1 + z) # 1)%Q = (1 + (z # 1)%Q)%Q.
Proof.
  intros z.
  replace (1 + (z # 1)%Q)%Q with (Qmake (1 * 1 + z * 1) (1 * 1))
    by reflexivity.
  apply f_equal2.
  - lia.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The coefficient functional: j-th coefficient of a coefficient list. *)
(* ------------------------------------------------------------------ *)

Fixpoint lw0_coef (j : nat) (p : QPoly) {struct p} : Q :=
  match p with
  | nil => 0%Q
  | cons a p' =>
      match j with
      | 0%nat => a
      | Datatypes.S j' => lw0_coef j' p'
      end
  end.

Lemma lw0_coef_add : forall (j : nat) (p q : QPoly),
  lw0_coef j (qpoly_add p q) == lw0_coef j p + lw0_coef j q.
Proof.
  intros j p; revert j; induction p as [|a p IH]; intros j q.
  - destruct q as [|b q]; simpl; ring.
  - destruct q as [|b q].
    + simpl. ring.
    + destruct j as [|j'].
      * simpl. reflexivity.
      * change (qpoly_add (cons a%Q p) (cons b%Q q))
          with (cons (a + b)%Q (qpoly_add p q)).
        change (lw0_coef (Datatypes.S j') (cons (a + b)%Q (qpoly_add p q)))
          with (lw0_coef j' (qpoly_add p q)).
        change (lw0_coef (Datatypes.S j') (cons a%Q p)) with (lw0_coef j' p).
        change (lw0_coef (Datatypes.S j') (cons b%Q q)) with (lw0_coef j' q).
        apply (IH j' q).
Qed.

Lemma lw0_coef_scalar : forall j a p,
  lw0_coef j (qpoly_scalar a p) == a * lw0_coef j p.
Proof.
  intros j a p; revert j; induction p as [|b p IH]; intros j.
  - simpl. ring.
  - destruct j as [|j'].
    + simpl. ring.
    + change (qpoly_scalar a (cons b%Q p))
        with (cons (a * b)%Q (qpoly_scalar a p)).
      change (lw0_coef (Datatypes.S j') (cons (a * b)%Q (qpoly_scalar a p)))
        with (lw0_coef j' (qpoly_scalar a p)).
      change (lw0_coef (Datatypes.S j') (cons b%Q p)) with (lw0_coef j' p).
      apply (IH j').
Qed.

Lemma lw0_coef_opp : forall j p,
  lw0_coef j (qpoly_opp p) == - (lw0_coef j p).
Proof.
  intros j p; revert j; induction p as [|a p IH]; intros j.
  - simpl. ring.
  - destruct j as [|j'].
    + simpl. ring.
    + change (qpoly_opp (cons a%Q p)) with (cons (- a)%Q (qpoly_opp p)).
      change (lw0_coef (Datatypes.S j') (cons (- a)%Q (qpoly_opp p)))
        with (lw0_coef j' (qpoly_opp p)).
      change (lw0_coef (Datatypes.S j') (cons a%Q p)) with (lw0_coef j' p).
      apply (IH j').
Qed.

Lemma lw0_coef_deriv : forall j p,
  lw0_coef j (qpoly_deriv p)
  == (Z.of_nat (Datatypes.S j) # 1)%Q * lw0_coef (Datatypes.S j) p.
Proof.
  intros j p; revert j; induction p as [|a p IH]; intro j; simpl.
  - ring.
  - rewrite lw0_coef_add.
    destruct j as [|j'].
    + simpl. ring.
    + simpl (lw0_coef (Datatypes.S j') (cons 0%Q (qpoly_deriv p))).
      rewrite (IH j').
      replace (Z.pos (PosDef.Pos.of_succ_nat (Datatypes.S j')))
        with (Z.of_nat (Datatypes.S (Datatypes.S j')))%Z by reflexivity.
      replace (Z.of_nat (Datatypes.S (Datatypes.S j')))
        with (1 + Z.of_nat (Datatypes.S j'))%Z by lia.
      replace ((1 + Z.of_nat (Datatypes.S j')) # 1)%Q
        with (1 + (Z.of_nat (Datatypes.S j') # 1))%Q
        by (symmetry; apply lw0_Qmake_succ_eq).
      ring.
Qed.

(* Coefficients of iterated derivatives, in multiplied form (no         *)
(* division): coefficient j of the k-th derivative carries the          *)
(* falling product q_fact (j+k) / q_fact j.                             *)
Lemma lw0_coef_iter_mul : forall k j p,
  lw0_coef j (qpoly_deriv_iter k p) * q_fact j
  == q_fact (j + k) * lw0_coef (j + k) p.
Proof.
  induction k as [|k IH]; intros j p.
  - rewrite Nat.add_0_r. rewrite Qmult_comm. reflexivity.
  - assert (IHj := IH (Datatypes.S j) p).
    replace (Datatypes.S j + k)%nat with (Datatypes.S (j + k))%nat in IHj by lia.
    replace (j + Datatypes.S k)%nat with (Datatypes.S (j + k))%nat by lia.
    simpl (qpoly_deriv_iter (Datatypes.S k) p).
    rewrite lw0_coef_deriv.
    rewrite (fun k => qeqT_imp_qeq _ _ (q_fact_succ k)) in IHj. rewrite (fun k => qeqT_imp_qeq _ _ (q_fact_succ k)) in IHj.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ (j + k))).
    rewrite (Qmult_comm (Z.of_nat (Datatypes.S j) # 1)%Q
               (lw0_coef (Datatypes.S j) (qpoly_deriv_iter k p))).
    rewrite <- (Qmult_assoc (lw0_coef (Datatypes.S j) (qpoly_deriv_iter k p))
               (Z.of_nat (Datatypes.S j) # 1)%Q (q_fact j)).
    exact IHj.
Qed.

(* THE linear law: iterated derivation is additive at the coef layer.   *)
Lemma lw0_coef_iter_add : forall k j u v,
  lw0_coef j (qpoly_deriv_iter k (qpoly_add u v))
  == lw0_coef j (qpoly_deriv_iter k u) + lw0_coef j (qpoly_deriv_iter k v).
Proof.
  induction k as [|k IH]; intros j u v; simpl.
  - apply lw0_coef_add.
  - rewrite !lw0_coef_deriv, (IH (Datatypes.S j) u v). ring.
Qed.

Lemma lw0_coef_iter_scalar : forall k j a p,
  lw0_coef j (qpoly_deriv_iter k (qpoly_scalar a p))
  == a * lw0_coef j (qpoly_deriv_iter k p).
Proof.
  induction k as [|k IH]; intros j a p; simpl.
  - apply lw0_coef_scalar.
  - rewrite lw0_coef_deriv, lw0_coef_deriv, (IH (Datatypes.S j) a p). ring.
Qed.

Lemma lw0_coef_iter_opp : forall k j p,
  lw0_coef j (qpoly_deriv_iter k (qpoly_opp p))
  == - lw0_coef j (qpoly_deriv_iter k p).
Proof.
  induction k as [|k IH]; intros j p; simpl.
  - apply lw0_coef_opp.
  - rewrite lw0_coef_deriv, lw0_coef_deriv, (IH (Datatypes.S j) p). ring.
Qed.

(* ------------------------------------------------------------------ *)
(* The eval-layer bridge: coefficientwise equality gives pointwise     *)
(* evaluation equality; iterated-congruence and iterated additivity    *)
(* at the eval layer follow (this breaks the registered deadlock).     *)
(* ------------------------------------------------------------------ *)

Lemma lw0_eval_at_zero : forall p : QPoly, qpoly_eval p 0 == lw0_coef 0 p.
Proof.
  destruct p as [|a p]; simpl; ring.
Qed.

Lemma lw0_eval_deriv_coef0 : forall k p,
  qpoly_eval (qpoly_deriv_iter k p) 0 == q_fact k * lw0_coef k p.
Proof.
  induction k as [|k IH]; intro p.
  - rewrite lw0_eval_at_zero. simpl. ring.
  - simpl (qpoly_deriv_iter (Datatypes.S k) p).
    rewrite lw0_eval_at_zero.
    rewrite lw0_coef_deriv.
    replace (Z.of_nat (Datatypes.S 0)) with 1%Z by lia.
    assert (Hq1 : q_fact (Datatypes.S 0) == 1%Q) by (simpl; ring).
    pose proof (lw0_coef_iter_mul k (Datatypes.S 0) p) as Hm.
    rewrite Hq1 in Hm.
    replace (Datatypes.S 0 + k)%nat with (Datatypes.S k) in Hm by lia.
    rewrite Qmult_1_r in Hm.
    rewrite Hm. ring.
Qed.

Lemma lw0_eval_zero_coef : forall p x,
  (forall j, lw0_coef j p == 0) -> qpoly_eval p x == 0.
Proof.
  induction p as [|a p IH]; intros x H; simpl in *.
  - ring.
  - assert (Ha : a == 0) by (apply (H 0%nat)).
    assert (Hp : forall j, lw0_coef j p == 0)
      by (intro j; apply (H (Datatypes.S j))).
    rewrite Ha, (IH x Hp). ring.
Qed.

Lemma lw0_eval_len_indep : forall p q x,
  (forall j, lw0_coef j p == lw0_coef j q) -> qpoly_eval p x == qpoly_eval q x.
Proof.
  induction p as [|a p IH]; intros q x H.
  - destruct q as [|b q].
    + simpl. ring.
    + symmetry. apply lw0_eval_zero_coef. intro j. destruct j as [|j'].
      * assert (H0 := H 0%nat). simpl in H0. symmetry. exact H0.
      * assert (Hs := H (Datatypes.S j')). simpl in Hs. symmetry. exact Hs.
  - destruct q as [|b q].
    + apply lw0_eval_zero_coef. intro j. destruct j as [|j'].
      * assert (H0 := H 0%nat). simpl in H0. exact H0.
      * assert (Hs := H (Datatypes.S j')). simpl in Hs. exact Hs.
    + assert (Hab : a == b) by (apply (H 0%nat)).
      assert (Hpq : forall j, lw0_coef j p == lw0_coef j q).
      { intro j.
        assert (Hs := H (Datatypes.S j)). simpl in Hs. exact Hs. }
      simpl. rewrite Hab, (IH q x Hpq). ring.
Qed.

Lemma lw0_coef_iter_congr : forall k u v,
  (forall j, lw0_coef j u == lw0_coef j v) ->
  forall j, lw0_coef j (qpoly_deriv_iter k u)
            == lw0_coef j (qpoly_deriv_iter k v).
Proof.
  induction k as [|k IH]; intros u v H j.
  - apply H.
  - simpl. rewrite lw0_coef_deriv, (IH u v H), lw0_coef_deriv. reflexivity.
Qed.

Lemma lw0_eval_iter_congr : forall k u v x,
  (forall j, lw0_coef j u == lw0_coef j v) ->
  qpoly_eval (qpoly_deriv_iter k u) x
  == qpoly_eval (qpoly_deriv_iter k v) x.
Proof.
  intros k u v x H. apply lw0_eval_len_indep. apply (lw0_coef_iter_congr k u v H).
Qed.

(* Iterated derivation is additive at the eval layer: the coef bridge   *)
(* (coef_iter_add + coef_add + eval_len_indep) closes the registered    *)
(* deadlock shape qpoly_eval_deriv_iter_add.                            *)
Lemma lw0_eval_deriv_iter_add : forall k u v x,
  qpoly_eval (qpoly_deriv_iter k (qpoly_add u v)) x
  == qpoly_eval (qpoly_deriv_iter k u) x + qpoly_eval (qpoly_deriv_iter k v) x.
Proof.
  intros k u v x.
  transitivity (qpoly_eval
                  (qpoly_add (qpoly_deriv_iter k u) (qpoly_deriv_iter k v)) x).
  - apply lw0_eval_len_indep. intro j.
    rewrite lw0_coef_iter_add, lw0_coef_add. reflexivity.
  - rewrite qpoly_eval_add. reflexivity.
Qed.

Lemma lw0_eval_deriv_iter_scalar : forall k a p x,
  qpoly_eval (qpoly_deriv_iter k (qpoly_scalar a p)) x
  == a * qpoly_eval (qpoly_deriv_iter k p) x.
Proof.
  intros k a p x.
  transitivity (qpoly_eval (qpoly_scalar a (qpoly_deriv_iter k p)) x).
  - apply lw0_eval_len_indep. intro j.
    rewrite lw0_coef_iter_scalar, lw0_coef_scalar. reflexivity.
  - rewrite qpoly_eval_scalar. reflexivity.
Qed.

Lemma lw0_eval_iter_opp : forall k p x,
  qpoly_eval (qpoly_deriv_iter k (qpoly_opp p)) x
  == - qpoly_eval (qpoly_deriv_iter k p) x.
Proof.
  intros k p x.
  transitivity (qpoly_eval (qpoly_opp (qpoly_deriv_iter k p)) x).
  - apply lw0_eval_len_indep. intro j.
    rewrite lw0_coef_iter_opp, lw0_coef_opp. reflexivity.
  - rewrite lw0_eval_opp. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The shift law for t*P and the qtail recursion, both via the bridge. *)
(* ------------------------------------------------------------------ *)

Definition lw0_pred_iter (k : nat) (w : QPoly) : QPoly :=
  match k with
  | 0%nat => w
  | Datatypes.S k' => qpoly_deriv_iter k' w
  end.

Lemma lw0_shift_deriv : forall k w x,
  qpoly_eval (qpoly_deriv_iter k (cons 0 w)) x
  == x * qpoly_eval (qpoly_deriv_iter k w) x
  + (Z.of_nat k # 1)%Q * qpoly_eval (lw0_pred_iter k w) x.
Proof.
  induction k as [|k IH]; intros w x.
  - simpl. ring.
  - rewrite qpoly_deriv_iter_commute.
    change (qpoly_deriv (cons 0 w))
      with (qpoly_add w (cons 0 (qpoly_deriv w))).
    rewrite lw0_eval_deriv_iter_add.
    rewrite (IH (qpoly_deriv w) x).
    rewrite <- (qpoly_deriv_iter_commute k w).
    destruct k as [|k'].
    + change (lw0_pred_iter 0%nat (qpoly_deriv w)) with (qpoly_deriv w).
      change (qpoly_deriv_iter (Datatypes.S 0) w) with (qpoly_deriv w).
      change (lw0_pred_iter (Datatypes.S 0) w) with (qpoly_deriv_iter 0%nat w).
      change (qpoly_deriv_iter 0%nat w) with w.
      replace (Z.of_nat 0) with 0%Z by lia.
      replace (Z.of_nat (Datatypes.S 0)) with 1%Z by lia.
      ring.
    + change (lw0_pred_iter (Datatypes.S k') (qpoly_deriv w))
        with (qpoly_deriv_iter k' (qpoly_deriv w)).
      rewrite <- (qpoly_deriv_iter_commute k' w).
      change (lw0_pred_iter (Datatypes.S (Datatypes.S k')) w)
        with (qpoly_deriv_iter (Datatypes.S k') w).
      replace (Z.of_nat (Datatypes.S (Datatypes.S k')))
        with (1 + Z.of_nat (Datatypes.S k'))%Z by lia.
      replace (Z.of_nat (Datatypes.S k')) with (1 + Z.of_nat k')%Z by lia.
      replace ((1 + (1 + Z.of_nat k')) # 1)%Q
        with (1 + ((1 + Z.of_nat k') # 1))%Q
        by (symmetry; apply lw0_Qmake_succ_eq).
      replace ((1 + Z.of_nat k') # 1)%Q
        with (1 + (Z.of_nat k' # 1))%Q
        by (symmetry; apply lw0_Qmake_succ_eq).
      ring.
Qed.

(* The rational tail polynomial P |-> q*P - t*P (the factor (q-t)). *)
Definition lw0_qtail (q : Q) (P : QPoly) : QPoly :=
  qpoly_add (qpoly_scalar q P) (cons 0 (qpoly_opp P)).

(* The one-step derivative congruence D(qtail q P) = qtail q P' - P,   *)
(* proved at the coef layer (list Leibniz is false; eval is the goal).  *)
Lemma lw0_qtail_deriv_congr : forall q P j,
  lw0_coef j (qpoly_deriv (lw0_qtail q P))
  == lw0_coef j (qpoly_add (lw0_qtail q (qpoly_deriv P)) (qpoly_opp P)).
Proof.
  intros q P j. unfold lw0_qtail.
  rewrite lw0_coef_deriv.
  rewrite lw0_coef_add. rewrite lw0_coef_add. rewrite lw0_coef_add.
  rewrite lw0_coef_scalar. rewrite lw0_coef_scalar.
  destruct j as [|j'].
  - simpl. rewrite lw0_coef_opp.
    rewrite (lw0_coef_deriv 0%nat P).
    replace (Z.of_nat (Datatypes.S 0)) with 1%Z by lia.
    ring.
  - simpl (lw0_coef (Datatypes.S (Datatypes.S j')) (cons 0%Q (qpoly_opp P))).
    simpl (lw0_coef (Datatypes.S j') (cons 0%Q (qpoly_opp (qpoly_deriv P)))).
    rewrite lw0_coef_opp. rewrite lw0_coef_opp.
    rewrite lw0_coef_deriv. rewrite lw0_coef_deriv.
    replace (Z.of_nat (Datatypes.S (Datatypes.S j')))
      with (1 + Z.of_nat (Datatypes.S j'))%Z by lia.
    replace ((1 + Z.of_nat (Datatypes.S j')) # 1)%Q
      with (1 + (Z.of_nat (Datatypes.S j') # 1))%Q
      by (symmetry; apply lw0_Qmake_succ_eq).
    ring.
Qed.

(* The qtail recursion: eval(D^k(qtail q P)) q == -k * P^(k-1) (q).     *)
(* Pinned recurrence, now closed through the coef bridge.               *)
Lemma lw0_qtail_step : forall q P k,
  qpoly_eval (qpoly_deriv_iter k (lw0_qtail q P)) q
  == - ((Z.of_nat k # 1)%Q * qpoly_eval (lw0_pred_iter k P) q).
Proof.
  intros q P k. revert P. induction k as [|k IH]; intros P.
  - unfold lw0_qtail. simpl.
    rewrite (qpoly_eval_add (qpoly_scalar q P) (cons 0%Q (qpoly_opp P)) q).
    rewrite (qpoly_eval_scalar q P q). simpl.
    rewrite (lw0_eval_opp P q). ring.
  - rewrite qpoly_deriv_iter_commute.
    rewrite (lw0_eval_iter_congr k (qpoly_deriv (lw0_qtail q P))
               (qpoly_add (lw0_qtail q (qpoly_deriv P)) (qpoly_opp P)) q
               (fun j => lw0_qtail_deriv_congr q P j)).
    rewrite (lw0_eval_deriv_iter_add k (lw0_qtail q (qpoly_deriv P))
               (qpoly_opp P) q).
    rewrite (IH (qpoly_deriv P)).
    rewrite (lw0_eval_iter_opp k P q).
    change (lw0_pred_iter (Datatypes.S k) P) with (qpoly_deriv_iter k P).
    destruct k as [|k'].
    + replace (Z.of_nat 0) with 0%Z by lia.
      replace (Z.of_nat (Datatypes.S 0)) with 1%Z by lia.
      change (lw0_pred_iter 0%nat (qpoly_deriv P)) with (qpoly_deriv P).
      change (qpoly_deriv_iter 0%nat P) with P.
      ring.
    + change (lw0_pred_iter (Datatypes.S k') (qpoly_deriv P))
        with (qpoly_deriv_iter k' (qpoly_deriv P)).
      rewrite <- (qpoly_deriv_iter_commute k' P).
      replace (Z.of_nat (Datatypes.S (Datatypes.S k')))
        with (1 + Z.of_nat (Datatypes.S k'))%Z by lia.
      replace (Z.of_nat (Datatypes.S k')) with (1 + Z.of_nat k')%Z by lia.
      replace ((1 + (1 + Z.of_nat k')) # 1)%Q
        with (1 + ((1 + Z.of_nat k') # 1))%Q
        by (symmetry; apply lw0_Qmake_succ_eq).
      replace ((1 + Z.of_nat k') # 1)%Q
        with (1 + (Z.of_nat k' # 1))%Q
        by (symmetry; apply lw0_Qmake_succ_eq).
      ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Niven polynomial machinery: mono, q-t power, scaled product; the    *)
(* 0-endpoint zero branch (step 1, first half of the trisection).      *)
(* ------------------------------------------------------------------ *)


Lemma lw0_coef_mul_mono_lt : forall n k (W : QPoly), (k < n)%nat ->
  lw0_coef k (qpoly_mul (lw0_mono n) W) == 0.
Proof.
  induction n as [|m IH]; intros k W Hk.
  - lia.
  - destruct k as [|k'].
    + change (lw0_mono (Datatypes.S m)) with (cons 0 (lw0_mono m)).
      change (qpoly_mul (cons 0 (lw0_mono m)) W)
        with (qpoly_add (qpoly_scalar 0%Q W)
                        (cons 0 (qpoly_mul (lw0_mono m) W))).
      rewrite lw0_coef_add, lw0_coef_scalar.
      simpl (lw0_coef 0%nat (cons 0%Q (qpoly_mul (lw0_mono m) W))).
      ring.
    + change (lw0_mono (Datatypes.S m)) with (cons 0 (lw0_mono m)).
      change (qpoly_mul (cons 0 (lw0_mono m)) W)
        with (qpoly_add (qpoly_scalar 0%Q W)
                        (cons 0 (qpoly_mul (lw0_mono m) W))).
      rewrite lw0_coef_add, lw0_coef_scalar.
      simpl (lw0_coef (Datatypes.S k') (cons 0%Q (qpoly_mul (lw0_mono m) W))).
      assert (IH0 : lw0_coef k' (qpoly_mul (lw0_mono m) W) == 0%Q)
        by (apply (IH k' W ltac:(lia))).
      rewrite IH0.
      ring.
Qed.

Lemma lw0_coef_mul_mono_ge : forall n k (W : QPoly), (n <= k)%nat ->
  lw0_coef k (qpoly_mul (lw0_mono n) W) == lw0_coef (k - n) W.
Proof.
  induction n as [|m IH]; intros k W Hk.
  - replace (k - 0)%nat with k by lia.
    change (qpoly_mul (lw0_mono 0) W)
      with (qpoly_add (qpoly_scalar 1%Q W) (cons 0%Q (@nil Q))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    destruct k as [|k''].
    + simpl. ring.
    + simpl (lw0_coef (Datatypes.S k'') (cons 0%Q (@nil Q))). ring.
  - destruct k as [|k']; [ lia | ].
    change (lw0_mono (Datatypes.S m)) with (cons 0 (lw0_mono m)).
    change (qpoly_mul (cons 0 (lw0_mono m)) W)
      with (qpoly_add (qpoly_scalar 0%Q W)
                      (cons 0 (qpoly_mul (lw0_mono m) W))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    simpl (lw0_coef (Datatypes.S k') (cons 0%Q (qpoly_mul (lw0_mono m) W))).
    rewrite (IH k' W ltac:(lia)).
    replace (Datatypes.S k' - Datatypes.S m)%nat with (k' - m)%nat by lia.
    ring.
Qed.

Fixpoint lw0_qminus_pow (q : Q) (n : nat) : QPoly :=
  match n with
  | 0%nat => cons 1 nil
  | Datatypes.S m =>
      qpoly_mul (lw0_qminus_pow q m) (cons q (cons (-1)%Q nil))
  end.

(* Named lw0_niven_f_z: the plain name lw0_niven_f denotes the Q-domain  *)
(* polynomial (q b : Q) form carried by LW0_PiAsm; this Z-base           *)
(* coefficient form takes the suffixed name.                             *)
Definition lw0_niven_f_z (q : Q) (b : Z) (n : nat) : QPoly :=
  qpoly_scalar ((Zpower_nat b n) # (Pos.of_nat (fact n)))%Q
    (qpoly_mul (lw0_mono n) (lw0_qminus_pow q n)).

(* Step 1, 0-endpoint: derivatives of order below n vanish at 0. *)
Lemma lw0_niven_deriv_zero_0 : forall q b n k, (k < n)%nat ->
  qpoly_eval (qpoly_deriv_iter k (lw0_niven_f_z q b n)) 0 == 0.
Proof.
  intros q b n k Hk. unfold lw0_niven_f_z.
  rewrite lw0_eval_deriv_iter_scalar, lw0_eval_deriv_coef0.
  assert (H0 : lw0_coef k
                 (qpoly_mul (lw0_mono n) (lw0_qminus_pow q n)) == 0%Q)
    by (apply (lw0_coef_mul_mono_lt n k (lw0_qminus_pow q n) Hk)).
  rewrite H0.
  ring.
Qed.

(* Pascal closed form of the (q-t)^n coefficients (mandate item 6). *)
Lemma lw0_coef_mul_h0 : forall (A : QPoly) q,
  lw0_coef 0%nat (qpoly_mul A (cons q (cons (-1)%Q nil)))
  == q * lw0_coef 0%nat A.
Proof.
  induction A as [|a A IH]; intro q.
  - simpl. ring.
  - change (qpoly_mul (cons a A) (cons q (cons (-1)%Q nil)))
      with (qpoly_add (qpoly_scalar a (cons q (cons (-1)%Q nil)))
                      (cons 0 (qpoly_mul A (cons q (cons (-1)%Q nil))))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    simpl (lw0_coef 0%nat (cons q (cons (-1)%Q nil))).
    simpl (lw0_coef 0%nat (cons 0%Q (qpoly_mul A (cons q (cons (-1)%Q nil))))).
    simpl (lw0_coef 0%nat (cons a%Q A)).
    ring.
Qed.

Lemma lw0_coef_mul_hS : forall (A : QPoly) q j,
  lw0_coef (Datatypes.S j) (qpoly_mul A (cons q (cons (-1)%Q nil)))
  == q * lw0_coef (Datatypes.S j) A - lw0_coef j A.
Proof.
  induction A as [|a A IH]; intros q j.
  - simpl. ring.
  - change (qpoly_mul (cons a A) (cons q (cons (-1)%Q nil)))
      with (qpoly_add (qpoly_scalar a (cons q (cons (-1)%Q nil)))
                      (cons 0 (qpoly_mul A (cons q (cons (-1)%Q nil))))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    destruct j as [|j'].
    + simpl (lw0_coef (Datatypes.S 0) (cons q (cons (-1)%Q nil))).
      simpl (lw0_coef (Datatypes.S 0)
               (cons 0%Q (qpoly_mul A (cons q (cons (-1)%Q nil))))).
      simpl (lw0_coef (Datatypes.S 0) (cons a A)).
      simpl (lw0_coef 0%nat (cons a A)).
      rewrite (lw0_coef_mul_h0 A q). ring.
    + simpl (lw0_coef (Datatypes.S (Datatypes.S j'))
               (cons q (cons (-1)%Q nil))).
      simpl (lw0_coef (Datatypes.S (Datatypes.S j'))
               (cons 0%Q (qpoly_mul A (cons q (cons (-1)%Q nil))))).
      rewrite (IH q j').
      destruct j' as [|j''].
      * simpl. ring.
      * simpl (lw0_coef (Datatypes.S (Datatypes.S (Datatypes.S j'')))
                  (cons q (cons (-1)%Q nil))).
        simpl (lw0_coef (Datatypes.S (Datatypes.S (Datatypes.S j'')))
                  (cons a%Q A)).
        simpl (lw0_coef (Datatypes.S (Datatypes.S j'')) (cons a%Q A)).
        ring.
Qed.

Lemma lw0_coef_qminus_pow : forall n q j,
  lw0_coef j (lw0_qminus_pow q n)
  == bpa_binom n j * q_pow (-1)%Q j * q_pow q (n - j)%nat.
Proof.
  induction n as [|m IH]; intros q j.
  - destruct j as [|j'].
    + simpl. ring.
    + simpl (lw0_coef (Datatypes.S j') (lw0_qminus_pow q 0)).
      simpl (bpa_binom 0 (Datatypes.S j')).
      simpl (q_pow (-1)%Q (Datatypes.S j')).
      simpl (q_pow q (0 - Datatypes.S j')).
      ring.
  - change (lw0_qminus_pow q (Datatypes.S m))
      with (qpoly_mul (lw0_qminus_pow q m) (cons q (cons (-1)%Q nil))).
    destruct j as [|j'].
    + rewrite (lw0_coef_mul_h0 (lw0_qminus_pow q m) q), (IH q 0%nat).
      rewrite (bpa_binom_0 (Datatypes.S m)), (bpa_binom_0 m).
      simpl (q_pow (-1)%Q 0).
      replace (Datatypes.S m - 0)%nat with (Datatypes.S m) by lia.
      replace (m - 0)%nat with m by lia.
      rewrite (fun x n0 => qeqT_imp_qeq _ _ (q_pow_succ x n0)). ring.
    + rewrite (lw0_coef_mul_hS (lw0_qminus_pow q m) q j').
      rewrite (IH q (Datatypes.S j')), (IH q j').
      rewrite (bpa_binom_pascal m j').
      replace (Datatypes.S m - Datatypes.S j')%nat with (m - j')%nat by lia.
      simpl (q_pow (-1)%Q (Datatypes.S j')).
      destruct (Nat.leb (Datatypes.S j') m) eqn:Hb.
      * apply Nat.leb_le in Hb.
        assert (HM : q_pow q (m - Datatypes.S j')%nat * q == q_pow q (m - j')%nat).
        { replace (m - j')%nat with (Datatypes.S (m - Datatypes.S j'))%nat by lia.
          rewrite (fun x n0 => qeqT_imp_qeq _ _ (q_pow_succ x n0)). ring. }
        rewrite <- HM. ring.
      * apply Nat.leb_gt in Hb.
        assert (Ho1 : bpa_binom m (Datatypes.S j') == 0%Q)
          by exact (qeqT_imp_qeq _ _ (bpa_binom_out m (Datatypes.S j') Hb)).
        rewrite Ho1.
        ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Factorial divisibility (step 3): q_fact k = q_fact n * (w#1), with  *)
(* the integer witness built by the nat falling product lw0_ratio      *)
(* (no division anywhere).                                             *)
(* ------------------------------------------------------------------ *)

(* lw0_ratio n k = product of i over n+1 .. k (1 when k <= n). *)
Fixpoint lw0_ratio (n k : nat) : nat :=
  match k with
  | 0%nat => 1%nat
  | Datatypes.S k' =>
      if Nat.leb n k' then (Datatypes.S k' * lw0_ratio n k')%nat else 1%nat
  end.

Lemma lw0_fact_ratio : forall k n, (n <= k)%nat ->
  fact k = (fact n * lw0_ratio n k)%nat.
Proof.
  induction k as [|k' IH]; intros n Hk.
  - replace n with 0%nat by lia. reflexivity.
  - destruct (Nat.leb n k') eqn:Hb.
    + assert (Hle : (n <= k')%nat) by (apply Nat.leb_le; exact Hb).
      assert (Hf : fact (Datatypes.S k') = (Datatypes.S k' * fact k')%nat)
        by reflexivity.
      simpl (lw0_ratio n (Datatypes.S k')). rewrite Hb.
      rewrite Hf, (IH n Hle).
      rewrite Nat.mul_assoc, (Nat.mul_comm (Datatypes.S k') (fact n)).
      rewrite <- Nat.mul_assoc. reflexivity.
    + change (lw0_ratio n (Datatypes.S k'))
        with (if Nat.leb n k' then (Datatypes.S k' * lw0_ratio n k')%nat
              else 1%nat).
      rewrite Hb.
      replace (if false then (Datatypes.S k' * lw0_ratio n k')%nat else 1%nat)
        with 1%nat by reflexivity.
      apply Nat.leb_gt in Hb.
      replace n with (Datatypes.S k') by lia.
      rewrite Nat.mul_1_r. reflexivity.
Qed.

Lemma lw0_Qmake_mul : forall x y : Z, (x # 1)%Q * (y # 1)%Q == ((x * y) # 1)%Q.
Proof. intros x y. reflexivity. Qed.

Lemma lw0_qfact_Z : forall n, q_fact n == ((Z.of_nat (fact n)) # 1)%Q.
Proof.
  induction n as [|m IH].
  - reflexivity.
  - rewrite (fun k => qeqT_imp_qeq _ _ (q_fact_succ k)), IH.
    assert (Hf : fact (Datatypes.S m) = (Datatypes.S m * fact m)%nat)
      by reflexivity.
    rewrite Hf.
    assert (Hm : ((Z.of_nat (Datatypes.S m) # 1)%Q
                  * ((Z.of_nat (fact m)) # 1)%Q)%Q
                 == ((Z.of_nat (Datatypes.S m) * Z.of_nat (fact m)) # 1)%Q)
      by (apply (lw0_Qmake_mul (Z.of_nat (Datatypes.S m))
                  (Z.of_nat (fact m)))).
    rewrite Hm, <- Nat2Z.inj_mul. reflexivity.
Qed.

Lemma lw0_int_fact_div : forall n k, (n <= k)%nat ->
  sigT (fun w : Z => Qeq (q_fact k) (q_fact n * (w # 1)%Q)).
Proof.
  intros n k Hk.
  assert (Hr := lw0_fact_ratio k n Hk).
  exists (Z.of_nat (lw0_ratio n k)).
  assert (H1 : q_fact k == ((Z.of_nat (fact k)) # 1)%Q) by apply lw0_qfact_Z.
  assert (H2 : q_fact n == ((Z.of_nat (fact n)) # 1)%Q) by apply lw0_qfact_Z.
  assert (H3 : ((Z.of_nat (fact n)) # 1)%Q * ((Z.of_nat (lw0_ratio n k)) # 1)%Q
               == ((Z.of_nat (fact n) * Z.of_nat (lw0_ratio n k)) # 1)%Q)
    by (apply (lw0_Qmake_mul (Z.of_nat (fact n)) (Z.of_nat (lw0_ratio n k)))).
  rewrite H1, H2, H3, <- Nat2Z.inj_mul, <- Hr.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* S07 assembly: the lo/hi closed forms over the corrected errata      *)
(* formulas.  z_lo := (-1)^(k-n) * C(n,k-n) * (k!/n!) * a^(2n-k)       *)
(* * b^(k-n) (generations-pinned errata form); the division-free       *)
(* factor (k!/n!) is carried by the in-file witness lw0_ratio.  The    *)
(* nat binomial and the sign live in the minimal local block below:    *)
(* the final shape follows the pending LW2Binom delivery.              *)
(* ------------------------------------------------------------------ *)

Fixpoint lw0_binom (n k : nat) {struct n} : nat :=
  match n with
  | 0%nat =>
      match k with
      | 0%nat => 1%nat
      | Datatypes.S _ => 0%nat
      end
  | Datatypes.S n' =>
      match k with
      | 0%nat => 1%nat
      | Datatypes.S k' => (lw0_binom n' k' + lw0_binom n' (Datatypes.S k'))%nat
      end
  end.

Lemma lw0_binom_pascal : forall n k : nat,
  lw0_binom (Datatypes.S n) (Datatypes.S k)
    = (lw0_binom n k + lw0_binom n (Datatypes.S k))%nat.
Proof. intros n k. reflexivity. Qed.

Lemma lw0_binom_0 : forall n : nat, lw0_binom n 0%nat = 1%nat.
Proof. intros n. destruct n as [|n']; reflexivity. Qed.

Lemma lw0_binom_out : forall n k : nat, (n < k)%nat -> lw0_binom n k = 0%nat.
Proof.
  intros n. induction n as [|n' IH]; intros k Hk.
  - destruct k as [|k']; [ lia | reflexivity ].
  - destruct k as [|k']; [ lia | ].
    change (lw0_binom (Datatypes.S n') (Datatypes.S k'))
      with (lw0_binom n' k' + lw0_binom n' (Datatypes.S k'))%nat.
    rewrite (IH k' ltac:(lia)), (IH (Datatypes.S k') ltac:(lia)).
    reflexivity.
Qed.

(* The sign factor (-1)^m over Z (self-built stand-in for the pending  *)
(* LW2Binom zsign; nat_rect-shaped Zpower_nat refuses simpl/unfold,    *)
(* so the sign is built by its own nat recursion -- same mathematics). *)
Fixpoint lw0_zsign (m : nat) : Z :=
  match m with
  | 0%nat => 1%Z
  | Datatypes.S m' => (- lw0_zsign m')%Z
  end.

Lemma lw0_zsign_step : forall m : nat,
  lw0_zsign (Datatypes.S m) = (- lw0_zsign m)%Z.
Proof. intros m. reflexivity. Qed.

(* The corrected lo closed form (errata formula, generations-pinned):  *)
(* z_lo = (-1)^(k-n) * C(n,k-n) * (k!/n!) * a^(2n-k) * b^(k-n), with   *)
(* the (k!/n!) factor carried by the division-free witness lw0_ratio   *)
(* and glued through the in-file Qmake bridge lw0_Qmake_mul.           *)
Definition lw0_z_lo (a b : Z) (n k : nat) : Q :=
  ((lw0_zsign (k - n) * Z.of_nat (lw0_binom n (k - n))
     * Zpower_nat a ((2 * n) - k) * Zpower_nat b (k - n)) # 1)%Q
  * ((Z.of_nat (lw0_ratio n k)) # 1)%Q.

Lemma lw0_z_lo_integer : forall (a b : Z) (n k : nat),
  sigT (fun w : Z => Qeq (lw0_z_lo a b n k) ((w # 1)%Q)).
Proof.
  intros a b n k.
  exists (lw0_zsign (k - n) * Z.of_nat (lw0_binom n (k - n))
          * Zpower_nat a ((2 * n) - k) * Zpower_nat b (k - n)
          * Z.of_nat (lw0_ratio n k))%Z.
  unfold lw0_z_lo.
  apply (lw0_Qmake_mul
          (lw0_zsign (k - n) * Z.of_nat (lw0_binom n (k - n))
            * Zpower_nat a ((2 * n) - k) * Zpower_nat b (k - n))
          (Z.of_nat (lw0_ratio n k))).
Qed.

(* The hi closed form: dual of the errata formula under k <- 2n-k,     *)
(* z_hi = (-1)^(n-k) * C(n,n-k) * ((2n-k)!/n!) * a^k * b^(n-k), again  *)
(* carrying the n! in the ratio witness lw0_ratio n (2n-k).  Shape     *)
(* note: the mandate text of z_hi was not delivered with this seat;    *)
(* this dual is built by the same craft and stands until the mandate   *)
(* original is verified.                                               *)
Definition lw0_z_hi (a b : Z) (n k : nat) : Q :=
  ((lw0_zsign (n - k) * Z.of_nat (lw0_binom n (n - k))
     * Zpower_nat a k * Zpower_nat b (n - k)) # 1)%Q
  * ((Z.of_nat (lw0_ratio n (2 * n - k))) # 1)%Q.

Lemma lw0_z_hi_integer : forall (a b : Z) (n k : nat), (k <= n)%nat ->
  sigT (fun w : Z => Qeq (lw0_z_hi a b n k) ((w # 1)%Q)).
Proof.
  intros a b n k Hk.
  exists (lw0_zsign (n - k) * Z.of_nat (lw0_binom n (n - k))
          * Zpower_nat a k * Zpower_nat b (n - k)
          * Z.of_nat (lw0_ratio n (2 * n - k)))%Z.
  unfold lw0_z_hi.
  apply (lw0_Qmake_mul
          (lw0_zsign (n - k) * Z.of_nat (lw0_binom n (n - k))
            * Zpower_nat a k * Zpower_nat b (n - k))
          (Z.of_nat (lw0_ratio n (2 * n - k)))).
Qed.

(* ================================================================== *)
(* The K_integer assembly section (the decision record and the triple are in the file header; the comments of this section describe only the mathematics). *)
(* Statement-face convention: the K value is the Q value of F(0)+F(q); F(x)=Sum_j (-1)^j f^(2j)(x) *)
(* (the even-degree grid k=2j). The lo branch is the closed form f^(2j)(0) of lw0_z_lo a b n (2j) *)
(* (the n<=2j branch, a green piece without premises); the hi branch is f^(2j)(q) through the dual index *)
(* lw0_z_hi a b n of 2*(n-j) (the k<=n premise is given by the guard). For the 2j<n branch the true endpoint value is zero, covered *)
(* by the already-green piece lw0_niven_deriv_zero_0 (see lw0_K_leg_else_zero). *)
(* Endpoint-evaluation interface target: qpoly_eval (qpoly_deriv_iter k f) 0, the bridge *)
(* lw0_eval_deriv_coef0 (already green); the connecting lemmas are built along it. *)
(* ================================================================== *)

(* --- Q finite sums and the sigT integer-witness closure (K assembly infrastructure) --- *)

Fixpoint lw0_qsum (g : nat -> Q) (m : nat) : Q :=
  match m with
  | 0%nat => g 0%nat
  | Datatypes.S m' => lw0_qsum g m' + g (Datatypes.S m')
  end.

(* The sigT witness is closed under Q addition: witness = (z1+z2), the bridge lw0_Qmake_plus. *)
Lemma lw0_sigT_plus : forall v1 v2 : Q,
  sigT (fun w : Z => Qeq v1 ((w # 1)%Q)) ->
  sigT (fun w : Z => Qeq v2 ((w # 1)%Q)) ->
  sigT (fun w : Z => Qeq (v1 + v2) ((w # 1)%Q)).
Proof.
  intros v1 v2 [z1 Hz1] [z2 Hz2].
  exists (z1 + z2)%Z.
  assert (Hs : v1 + v2 == (z1 # 1)%Q + (z2 # 1)%Q)
    by (apply Qplus_comp; assumption).
  transitivity ((z1 # 1)%Q + (z2 # 1)%Q)%Q.
  - exact Hs.
  - apply lw0_Qmake_plus.
Qed.

(* The sigT witness is closed under scaling by (z#1)-type Z atoms: witness = (u*z), the bridge lw0_Qmake_mul. *)
Lemma lw0_sigT_Zscale : forall (u : Z) (v : Q),
  sigT (fun w : Z => Qeq v ((w # 1)%Q)) ->
  sigT (fun w : Z => Qeq ((u # 1)%Q * v) ((w # 1)%Q)).
Proof.
  intros u v [z Hz].
  exists (u * z)%Z.
  assert (Hm : (u # 1)%Q * v == (u # 1)%Q * (z # 1)%Q)
    by (apply Qmult_comp; [apply Qeq_refl | exact Hz]).
  transitivity ((u # 1)%Q * (z # 1)%Q)%Q.
  - exact Hm.
  - apply lw0_Qmake_mul.
Qed.

(* The sigT witness of a finite sum: if each term is witnessed then the sum is witnessed. *)
Lemma lw0_qsum_integer : forall (g : nat -> Q) (m : nat),
  (forall j : nat, sigT (fun w : Z => Qeq (g j) ((w # 1)%Q))) ->
  sigT (fun w : Z => Qeq (lw0_qsum g m) ((w # 1)%Q)).
Proof.
  intros g m.
  induction m as [|m' IH]; intros Hg.
  - exact (Hg 0%nat).
  - change (lw0_qsum g (Datatypes.S m'))
      with (lw0_qsum g m' + g (Datatypes.S m'))%Q.
    apply lw0_sigT_plus.
    + apply IH. exact Hg.
    + exact (Hg (Datatypes.S m')).
Qed.

(* --- The quasi-form of the K closed form (pinned at three points, see the section head) and the main integer witness --- *)

(* The j-th term (even-degree grid k=2j): (-1)^j · [the lo branch f^(2j)(0) + the hi branch f^(2j)(q)], *)
(* both branches carried inside the n<=2j guarded branch; for the 2j<n branch the true value is zero (pieces used, see below). *)
Definition lw0_K_leg (a b : Z) (n j : nat) : Q :=
  (lw0_zsign j # 1)%Q *
  (if Nat.leb n (2 * j)
   then lw0_z_lo a b n (2 * j) + lw0_z_hi a b n (2 * (n - j))
   else (0 # 1)%Q).

Definition lw0_K (a b : Z) (n : nat) : Q :=
  lw0_qsum (lw0_K_leg a b n) n.

(* The zero-value use piece of the F(0) branch: for the 2j<n branch the true endpoint value == the else branch (0#1). Hooks the already-green piece *)
(* lw0_niven_deriv_zero_0 (deriv_iter 2j evaluates to zero at the origin). *)
Lemma lw0_K_leg_else_zero : forall (q : Q) (b : Z) (n j : nat),
  (2 * j < n)%nat ->
  qpoly_eval (qpoly_deriv_iter (2 * j) (lw0_niven_f_z q b n)) 0 == (0 # 1)%Q.
Proof.
  intros q b n j Hj.
  rewrite (lw0_niven_deriv_zero_0 q b n (2 * j) Hj).
  reflexivity.
Qed.

(* Single-term witness: the two guarded branches are assembled separately (the lo leg is premise-free; the hi leg's k<=n premise comes from the guard). *)
Lemma lw0_K_leg_integer : forall (a b : Z) (n j : nat),
  sigT (fun w : Z => Qeq (lw0_K_leg a b n j) ((w # 1)%Q)).
Proof.
  intros a b n j. unfold lw0_K_leg.
  destruct (Nat.leb n (2 * j)) eqn:Hg.
  - apply Nat.leb_le in Hg.
    change (if true then lw0_z_lo a b n (2 * j) + lw0_z_hi a b n (2 * (n - j))
            else (0 # 1)%Q)
      with (lw0_z_lo a b n (2 * j) + lw0_z_hi a b n (2 * (n - j)))%Q.
    apply lw0_sigT_Zscale.
    apply lw0_sigT_plus.
    + exact (lw0_z_lo_integer a b n (2 * j)).
    + assert (Hhi : (2 * (n - j) <= n)%nat) by lia.
      exact (lw0_z_hi_integer a b n (2 * (n - j)) Hhi).
  - exists 0%Z.
    change (if false then lw0_z_lo a b n (2 * j) + lw0_z_hi a b n (2 * (n - j))
            else (0 # 1)%Q)
      with ((0 # 1)%Q)%Q.
    transitivity (((lw0_zsign j * 0)%Z # 1)%Q).
    + apply lw0_Qmake_mul.
    + rewrite Z.mul_0_r. reflexivity.
Qed.

(* The main integer witness: the sigT convention form of the Q value of K = F(0)+F(q), *)
(* composed from the lo/hi two branches. *)
Lemma lw0_K_integer : forall (a b : Z) (n : nat),
  sigT (fun w : Z => Qeq (lw0_K a b n) ((w # 1)%Q)).
Proof.
  intros a b n. unfold lw0_K.
  apply lw0_qsum_integer.
  intros j. apply lw0_K_leg_integer.
Qed.


(* ================= Section 6: the lower-bound witness and the irrationality assembly ================= *)
(* Explicit index selection, the premise band of the contradiction witness, and the irrationality assembly. *)

(* ---------- The strict order of real constants over the rational order ---------- *)

(* The sigT witness of real_lt (real_const x) (real_const y) gives a pointwise QltT eps (y-x),
   which, conjoined with QltT 0 eps, yields QltT x y via Qlt_trans and Qlt_minus_iff. *)
Lemma lw0_real_lt_const_Qlt : forall x y : Q,
  real_lt (real_const x) (real_const y) -> QltT x y.
Proof.
  intros x y H.
  destruct H as [eps [Heps [N HN]]].
  pose proof (HN N (NatLe_lift N N (Nat.le_refl N))) as Hlt.
  cbn [projT1 real_const] in Hlt.
  assert (Hpos : Qlt 0 (y - x)%Q).
  { apply (Qlt_trans 0 eps (y - x)%Q).
    - exact (QltT_to_Qlt 0 eps Heps).
    - exact (QltT_to_Qlt eps (y - x)%Q Hlt). }
  assert (Hxy : Qlt x y).
  { exact (proj2 (Qlt_minus_iff x y) Hpos). }
  exact (Qlt_to_QltT x y Hxy).
Qed.

(* ---------- Endpoint values at rational points ---------- *)

(* sin endpoint value: sin(q) = 0 transported from the real_pi_geom point via real_sin_eq_compat. *)
Lemma lw0_sin_endpoint_transport : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  real_eq (cauchy_real_sin (real_const (a / b))) real_zero.
Proof.
  intros a b Hp.
  apply (real_eq_trans (cauchy_real_sin (real_const (a / b)))
                       (cauchy_real_sin real_pi_geom) real_zero).
  - apply real_sin_eq_compat. apply real_eq_sym. exact Hp.
  - exact pi_geom_sin_pi_zero.
Qed.

(* cos endpoint value: cos(q) = -1 transported from the real_pi_geom point via real_cos_eq_compat. *)
Lemma lw0_cos_endpoint_transport : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  real_eq (cauchy_real_cos (real_const (a / b))) (real_const (-1)%Q).
Proof.
  intros a b Hp.
  apply (real_eq_trans (cauchy_real_cos (real_const (a / b)))
                       (cauchy_real_cos real_pi_geom) (real_const (-1)%Q)).
  - apply real_cos_eq_compat. apply real_eq_sym. exact Hp.
  - exact pi_geom_cos_pi_neg_one.
Qed.

(* The And-type conjunction shell of the endpoint-value chain (an assembly-layer supply). *)
Lemma lw0_endpoint_transport : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  And (real_eq (cauchy_real_sin (real_const (a / b))) real_zero)
      (real_eq (cauchy_real_cos (real_const (a / b))) (real_const (-1)%Q)).
Proof.
  intros a b Hp. split.
  - apply lw0_sin_endpoint_transport. exact Hp.
  - apply lw0_cos_endpoint_transport. exact Hp.
Qed.

(* ---------- Two-sided bounds at the hypothetical rational point ---------- *)

(* From the two-sided Real bounds on Hp and pi (real_pi_geom_between), the conversion pieces give the
   two-sided Q bounds 3 < q < 10/3 for q = a/b: the left side via real_lt_eq_lt, the right side via
   real_eq_lt_lt. *)
Lemma lw0_pi_asm_q_bounds : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  And (QltT 3 (a / b)) (QltT (a / b) (10 / 3)).
Proof.
  intros a b Hp.
  destruct real_pi_geom_between as [Hgt Hlt].
  split.
  - apply lw0_real_lt_const_Qlt.
    exact (real_lt_eq_lt (real_const 3) real_pi_geom
                         (real_const (a / b)) Hgt Hp).
  - apply lw0_real_lt_const_Qlt.
    exact (real_eq_lt_lt (real_const (a / b)) real_pi_geom
                         (real_const (10 / 3))
                         (real_eq_sym real_pi_geom (real_const (a / b)) Hp)
                         Hlt).
Qed.

(* ---------- The Niven polynomial family ---------- *)

(* The lowest-degree-first coefficient list of the monomial t^m: t^0 = [1], t^{m+1} = t^m * [0;1]. *)
Fixpoint lw0_pi_mono (m : nat) : qpoly :=
  match m with
  | 0%nat => cons 1%Q nil
  | Datatypes.S m' => qpoly_mul (lw0_pi_mono m') (cons 0%Q (cons 1%Q nil))
  end.

Lemma lw0_pi_mono_eval : forall (m : nat) (t : Q),
  qpoly_eval (lw0_pi_mono m) t == q_pow t m.
Proof.
  intros m t. induction m as [| m IH].
  - cbn [lw0_pi_mono qpoly_eval q_pow]. ring.
  - cbn [lw0_pi_mono]. rewrite qpoly_eval_mul, IH.
    cbn [qpoly_eval q_pow]. ring.
Qed.

(* The lowest-degree-first coefficient list of the binomial (q - t)^n: multiply in the list [q; -1] successively. *)
Fixpoint lw0_pi_qminus_pow (q : Q) (n : nat) : qpoly :=
  match n with
  | 0%nat => cons 1%Q nil
  | Datatypes.S m =>
      qpoly_mul (lw0_pi_qminus_pow q m) (cons q (cons (-1)%Q nil))
  end.

Lemma lw0_pi_qminus_pow_eval : forall (q t : Q) (n : nat),
  qpoly_eval (lw0_pi_qminus_pow q n) t == q_pow (q - t) n.
Proof.
  intros q t n. induction n as [| n IH].
  - cbn [lw0_pi_qminus_pow qpoly_eval q_pow]. ring.
  - cbn [lw0_pi_qminus_pow]. rewrite qpoly_eval_mul, IH.
    cbn [qpoly_eval q_pow]. ring.
Qed.

(* Niven scaling: the polynomial carrier of f_n = (b^n / n!) * t^n * (q - t)^n. *)
Definition lw0_niven_f (q b : Q) (n : nat) : qpoly :=
  qpoly_scalar (q_pow b n / q_fact n)
    (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n)).

(* Evaluation identity: eval(f_n, t) == b^n * t^n * (q - t)^n / n!. *)
Lemma lw0_niven_f_eval : forall (q b t : Q) (n : nat),
  qpoly_eval (lw0_niven_f q b n) t ==
  q_pow b n * q_pow t n * q_pow (q - t) n / q_fact n.
Proof.
  intros q b t n.
  unfold lw0_niven_f.
  rewrite qpoly_eval_scalar, qpoly_eval_mul,
          lw0_pi_mono_eval, lw0_pi_qminus_pow_eval.
  unfold Qdiv. ring.
Qed.



(* ---------- Explicit index selection ---------- *)

(* The explicit n-selection function: given the denominator information b (nat face) of a rational
   q = a/b and the precision order k, output
       lw0_n_select b k = 22 + 2 * max k b,
   i.e. the explicit max function of n in b and the domination threshold. Mathematical content: the
   output n is always of the even form 22 + 2k' (k' = max k b), so n >= 22 always enters the factorial
   domination domain, and n >= 2b >= b, covering the integrality selection n >= b (the lower bound needed
   by the denominator-divisibility accounting of the Niven family f_n). *)
Definition lw0_n_select (b k : nat) : nat := (22 + 2 * Nat.max k b)%nat.

(* Spec one (integrality): n >= b, the nat-side lower bound for the denominator-divisibility
   accounting, landed at the Set level NatLe via NatLe_lift. *)
Lemma lw0_n_select_ge_b : forall b k : nat,
  NatLe b (lw0_n_select b k).
Proof.
  intros b k. apply NatLe_lift. unfold lw0_n_select. lia.
Qed.

(* Spec two (factorial domination): on the output n, (10/3)^n <= n!; a direct instantiation of the
   even-family combinatorial corollary piece lw0_pi_bound_dominated_even at k' = max k b (the even shape
   of n keeps the parity split branch-free). *)
Lemma lw0_n_select_dominated : forall b k : nat,
  QleT' (q_pow (10 # 3) (lw0_n_select b k)) (q_fact (lw0_n_select b k)).
Proof.
  intros b k. unfold lw0_n_select.
  exact (lw0_pi_bound_dominated_even (Nat.max k b)).
Qed.

(* Spec three (upper bound for arbitrary q): for 0 <= q <= 10/3, q^n <= n!; composed from the power
   monotonicity piece q_pow_mono and spec two via qleT'_trans; the upper bound (10#3) of q is given by
   the right side of lw0_pi_asm_q_bounds (see the lowering bridge below). *)
Lemma lw0_n_select_dominated_of_qle : forall (q : Q) (b k : nat),
  QleT' 0 q -> QleT' q (10 # 3) ->
  QleT' (q_pow q (lw0_n_select b k)) (q_fact (lw0_n_select b k)).
Proof.
  intros q b k H0q Hqu.
  apply (qleT'_trans (q_pow q (lw0_n_select b k))
                     (q_pow (10 # 3) (lw0_n_select b k))
                     (q_fact (lw0_n_select b k))).
  - exact (q_pow_mono q (10 # 3) (lw0_n_select b k) H0q Hqu).
  - exact (lw0_n_select_dominated b k).
Qed.

(* The assumption-face q-bound lowering bridge: the right side QltT (a/b) (10/3) of lw0_pi_asm_q_bounds
   is lowered to QleT' (a/b) (10/3), placing the premise of spec three in position on the final assembly
   face. *)
Lemma lw0_pi_asm_q_bounds_upper_QleT' : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  QleT' (a / b) (10 # 3).
Proof.
  intros a b Hp.
  destruct (lw0_pi_asm_q_bounds a b Hp) as [Hlo Hhi].
  apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hhi.
Qed.

(* Spec four (direct instantiation of the factorial half-base power lower bound): on the output n,
   (n/2)^(n/2) <= n!; the direct instantiation of lw0_fact_lower_growth at the output point n, for use
   by the integrality accounting face. *)
Lemma lw0_n_select_fact_lower : forall b k : nat,
  QleT' (q_pow (lw0_q_of_nat (Nat.div2 (lw0_n_select b k)))
               (Nat.div2 (lw0_n_select b k)))
        (q_fact (lw0_n_select b k)).
Proof.
  intros b k. exact (lw0_fact_lower_growth (lw0_n_select b k)).
Qed.

(* ---------- Inverse conversion at rational constant points ---------- *)

(* Inverse conversion: the inverse dual of the forward piece lw0_real_lt_const_Qlt; the Q-level strict
   order x < y gives the Real-level strict order real_lt (real_const x) (real_const y). Construction:
   eps := (y - x) * (1/2) (from x < y we get the strict sandwich 0 < eps < y - x), N := 0; after
   cbn [projT1 real_const] the pointwise goal reduces to a fixed point, namely the Q-level halving
   inequality. *)
Lemma lw0_real_lt_const_Qlt_inv : forall x y : Q,
  QltT x y -> real_lt (real_const x) (real_const y).
Proof.
  intros x y Hxy.
  assert (Hpos : Qlt 0 (y - x)%Q).
  { exact (proj1 (Qlt_minus_iff x y) (QltT_to_Qlt x y Hxy)). }
  assert (Hhalf : Qlt 0 (1 # 2)) by (unfold Qlt; reflexivity).
  assert (Hepspos : Qlt 0 ((y - x) * (1 # 2))%Q).
  { pose proof (proj2 (Qmult_lt_r 0 (y - x) (1 # 2) Hhalf) Hpos) as Hraw.
    assert (Hzero : (0 * (1 # 2) == 0)%Q) by ring.
    rewrite Hzero in Hraw. exact Hraw. }
  assert (Hepslt : (Qlt ((y - x) * (1 # 2)) (y - x))%Q).
  { apply (proj2 (Qlt_minus_iff ((y - x) * (1 # 2)) (y - x))).
    assert (Hid : ((y - x) + - ((y - x) * (1 # 2))
                   == (y - x) * (1 # 2))%Q) by ring.
    rewrite Hid. exact Hepspos. }
  exists ((y - x) * (1 # 2))%Q.
  split.
  - apply Qlt_to_QltT. exact Hepspos.
  - exists 0%nat. intros n Hn.
    cbn [projT1 real_const].
    apply Qlt_to_QltT. exact Hepslt.
Qed.


(* ---------- The rational-point premise band and the closed form of the metric projection ---------- *)

(* Interface face: the metric-projection lic statement group is taken from the in-library UpReqIrrationalCriterion. *)

(* Left-side transport piece: the left side 3 < q of the two-sided bound on q and 0 < 3 compose by Q
   order transitivity into 0 < q, i.e. the QltT 0 q branch of the explicit premise band of the W-sequence
   lemmas. *)
Lemma lw0_pi_asm_q_pos : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  QltT 0 (a / b).
Proof.
  intros a b Hp.
  destruct (lw0_pi_asm_q_bounds a b Hp) as [Hlo _].
  apply Qlt_to_QltT.
  apply (Qlt_trans 0 3 (a / b)).
  - unfold Qlt. reflexivity.
  - exact (QltT_to_Qlt 3 (a / b) Hlo).
Qed.

(* Premise-band output piece: the explicit premise band of the W-sequence lemmas, QltT 0 q conjoined
   with QleT' q (10/3); both branches come out of Hp (the transitivity and the right-side lowering of the
   two-sided bound on q). *)
Lemma lw0_pi_asm_q_Wband : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  And (QltT 0 (a / b)) (QleT' (a / b) (10 # 3)).
Proof.
  intros a b Hp. split.
  - apply lw0_pi_asm_q_pos. exact Hp.
  - apply lw0_pi_asm_q_bounds_upper_QleT'. exact Hp.
Qed.

(* Spec zero: the output of the explicit n selection is never below 2 (satisfied automatically by the
   22 + 2 * max form), and together with the existing spec one (n >= b) forms the two lower bounds of n
   for the integrality accounting. *)
Lemma lw0_n_select_ge_2 : forall b k : nat,
  NatLe 2 (lw0_n_select b k).
Proof.
  intros b k. apply NatLe_lift. unfold lw0_n_select. lia.
Qed.

(* ---------- Domination final jump: the strict form W_0 < 1 ---------- *)

(* Strict-order right-multiplication monotonicity: QltT x y and 0 < z give QltT (x·z) (y·z). *)
Lemma lw0_qmult_lt_compat_r : forall x y z : Q,
  QltT x y -> QltT 0 z -> QltT (x * z) (y * z).
Proof.
  intros x y z Hxy Hz. apply Qlt_to_QltT.
  apply Qmult_lt_compat_r; apply QltT_to_Qlt; assumption.
Qed.

(* Domination numerical core: for every natural t,
   (5/9)^(22+2t)·(100/9)·(23+2t) < (24+2t)·(11+t)^(11+t).
   t=0 is a single concrete numerical decision; the step: the left side is strictly compressed by
   multiplying (25/81)·(25+2t)/(23+2t) < 1, both factors of the right side are nondecreasing, composed
   via strict-order transitivity. *)
Lemma lw0_pi_w0_lt1_core : forall t : nat,
  QltT (q_pow (5 # 9) (22 + 2 * t) * (100 # 9) * lw0_q_of_nat (23 + 2 * t))
       (lw0_q_of_nat (24 + 2 * t)
        * q_pow (lw0_q_of_nat (11 + t)) (11 + t)).
Proof.
  intro t. induction t as [| t IH].
  - apply Qlt_to_QltT. unfold Qlt, lw0_q_of_nat. vm_compute. reflexivity.
  - (* Step: strict compression on the left, nondecreasing on the right *)
    assert (Hstep : QltT ((25 # 81) * lw0_q_of_nat (23 + 2 * Datatypes.S t))
                          (lw0_q_of_nat (23 + 2 * t))).
    { apply Qlt_to_QltT. unfold Qlt, lw0_q_of_nat. cbn [Qnum Qden Qmult Qinv]. lia. }
    assert (Ezpos : QltT 0 (q_pow (5 # 9) (22 + 2 * t) * (100 # 9))).
    { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
      - apply QltT_to_Qlt. apply lw0_q_pow_pos. apply Qlt_to_QltT.
        unfold Qlt. reflexivity.
      - unfold Qlt. reflexivity. }
    assert (HL : QltT (q_pow (5 # 9) (22 + 2 * Datatypes.S t) * (100 # 9)
                       * lw0_q_of_nat (23 + 2 * Datatypes.S t))%Q
                      (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)
                       * lw0_q_of_nat (23 + 2 * t))%Q).
    { replace (22 + 2 * Datatypes.S t)%nat with ((22 + 2 * t) + 2)%nat by lia.
      apply Qlt_to_QltT.
      rewrite (lw0_q_pow_add (5 # 9) (22 + 2 * t) 2).
      assert (Epow2 : q_pow (5 # 9) 2 == (25 # 81)) by (cbn [q_pow]; reflexivity).
      rewrite Epow2.
      assert (Ering : (q_pow (5 # 9) (22 + 2 * t) * (25 # 81) * (100 # 9)
                       * lw0_q_of_nat (23 + 2 * Datatypes.S t))%Q
                      == ((25 # 81) * lw0_q_of_nat (23 + 2 * Datatypes.S t)
                          * (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)))%Q) by ring.
      rewrite Ering.
      assert (Ering2 : (lw0_q_of_nat (23 + 2 * t)
                        * (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)))%Q
                       == (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)
                           * lw0_q_of_nat (23 + 2 * t))%Q) by ring.
      rewrite <- Ering2.
      apply Qmult_lt_compat_r.
      + apply QltT_to_Qlt. exact Ezpos.
      + apply QltT_to_Qlt. exact Hstep. }
    assert (HR : QleT' (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)
                        * lw0_q_of_nat (23 + 2 * t))%Q
                       (lw0_q_of_nat (24 + 2 * Datatypes.S t)
                        * q_pow (lw0_q_of_nat (11 + Datatypes.S t))
                                (11 + Datatypes.S t))).
    { apply (qleT'_trans _ (lw0_q_of_nat (24 + 2 * t)
                            * q_pow (lw0_q_of_nat (11 + t)) (11 + t))%Q).
      - apply Qle_to_QleT'. apply (Qlt_le_weak _). apply QltT_to_Qlt. exact IH.
      - apply lw0_qcompat4.
        + apply lw0_q_of_nat_nonneg.
        + apply lw0_q_of_nat_le_mono. lia.
        + apply lw0_q_pow_nonnegT. apply lw0_q_of_nat_nonneg.
        + apply (qleT'_trans _
                  (q_pow (lw0_q_of_nat (11 + t))
                         (11 + Datatypes.S t))%Q).
          * replace (11 + Datatypes.S t)%nat
              with (Datatypes.S (11 + t))%nat by lia.
            apply lw0_q_pow_le_succ_pow.
            replace (11 + t)%nat with (Datatypes.S (10 + t))%nat by lia.
            apply lw0_q_of_nat_ge_one.
          * apply lw0_q_pow_mono_base.
            -- apply lw0_q_of_nat_nonneg.
            -- apply lw0_q_of_nat_le_mono. lia. }
    apply (lw0_ltT_leT_trans _ (q_pow (5 # 9) (22 + 2 * t) * (100 # 9)
                                 * lw0_q_of_nat (23 + 2 * t))).
    + exact HL.
    + exact HR.
Qed.

(* Final jump: the strict form W_0 < 1 under the base linkage (the segmented delivery filing is
   cancelled; the proof body is filled in).
   Chain: the premise b <= d enters the power monotonicity along the base linkage (b·(100/9) <=
   d·(100/9) <= (5/9)·(n+2), using 20d <= n); n := lw0_n_select (10*d) k instantiates the two bricks at
   the output point in even form, the domination numerical core ((5/9)^n·(100/9)·(n+1) strictly dominates
   (n+2)·(n/2)^(n/2)) and the two-range split lower bound ((2n+2)! >= (n+2)^(n+1)·(n/2)^(n/2)). The
   numerator side, via power merging (lw0_q_pow_add splitting the (2n+2) exponent) and power confluence
   (lw0_q_pow_mult), equals the (b·(100/9))^n form, pressed by power monotonicity (lw0_q_pow_mono_base)
   into (5/9)^n·(n+2)^n; after the right side of the numerical core is multiplied by (n+2)^n it conflues
   with the split side along the definitional unfolding of powers (rewriting along the Ebridge equalities
   at the Qlt assumption positions), and dividing out the positive factor (2n+2)! drops to 1, giving the
   strict form. *)
Lemma lw0_pi_w0_lt1 : forall (b q : Q) (d k : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3) ->
  QleT' b (lw0_q_of_nat d) ->
  QltT (lw0_Wb b q (lw0_n_select (10 * d) k) 0) 1.
Proof.
  intros b q d k Hb Hq0 Hqu Hbd.
  unfold lw0_n_select.
  remember (22 + 2 * Nat.max k (10 * d))%nat as n eqn:Hn.
  assert (Hge : (20 * d <= n)%nat) by lia.
  assert (HnumR : QleT' 0 (100 # 9)).
  { apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. }
  assert (E100 : q_pow (10 # 3) 2 == (100 # 9)) by reflexivity.
  (* Brick one: the domination numerical core, instantiated at the output point in even form *)
  pose proof (lw0_pi_w0_lt1_core (Nat.max k (10 * d))) as Hcore0.
  replace (22 + 2 * Nat.max k (10 * d))%nat with n%nat in Hcore0 by lia.
  replace (23 + 2 * Nat.max k (10 * d))%nat with (Datatypes.S n)%nat in Hcore0 by lia.
  replace (24 + 2 * Nat.max k (10 * d))%nat with (Datatypes.S (Datatypes.S n))%nat in Hcore0 by lia.
  (* Brick two: the two-range split lower bound, the (n+2)^(n+1)·(n/2)^(n/2) split side of (2n+2)! *)
  pose proof (lw0_qfact_split_lower (23 + 2 * Nat.max k (10 * d))) as Hsplit0.
  assert (Hdv : Nat.div2 (23 + 2 * Nat.max k (10 * d)) = (11 + Nat.max k (10 * d))%nat).
  { replace (23 + 2 * Nat.max k (10 * d))%nat
      with (Datatypes.S (2 * (11 + Nat.max k (10 * d)))) by lia.
    rewrite Nat.div2_succ_double. reflexivity. }
  rewrite Hdv in Hsplit0.
  replace (23 + 2 * Nat.max k (10 * d))%nat with (Datatypes.S n)%nat in Hsplit0 by lia.
  replace (2 * Datatypes.S n)%nat with (2 * n + 2)%nat in Hsplit0 by lia.
  (* The b upper-bound premise along the base linkage: b·(100/9) <= (5/9)·(n+2) *)
  assert (Hmono : QleT' (q_pow (b * (100 # 9)) n)
                        (q_pow ((5 # 9) * lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)).
  { apply lw0_q_pow_mono_base.
    - apply lw0_qmul_le0T.
      + apply lw0_QltT_le. exact Hb.
      + exact HnumR.
    - apply (qleT'_trans _ (lw0_q_of_nat d * (100 # 9))%Q).
      + apply lw0_qcompat_r.
        * exact Hbd.
        * exact HnumR.
      + apply Qle_to_QleT'. unfold Qle, lw0_q_of_nat.
        cbn [Qnum Qden Qmult Qinv]. lia. }
  (* Numerator-side equality: b^n·(10/3)^(2n+2) == (b·(100/9))^n·(100/9) *)
  assert (Eq1 : (q_pow b n * q_pow (10 # 3) (2 * n + 2) * lw0_q_of_nat (n + 1))%Q
                == (q_pow (b * (100 # 9)) n * (100 # 9) * lw0_q_of_nat (n + 1))%Q).
  { replace (2 * n + 2)%nat with (n + (n + 2))%nat by lia.
    rewrite (lw0_q_pow_add (10 # 3) n (n + 2)%nat).
    rewrite (lw0_q_pow_add (10 # 3) n 2%nat).
    rewrite E100.
    rewrite (Qmult_assoc (q_pow b n) (q_pow (10 # 3) n)
                         (q_pow (10 # 3) n * (100 # 9))).
    rewrite (lw0_q_pow_mult b (10 # 3) n).
    rewrite (Qmult_assoc (q_pow (b * (10 # 3)) n) (q_pow (10 # 3) n) (100 # 9)).
    rewrite (lw0_q_pow_mult (b * (10 # 3)) (10 # 3) n).
    assert (E9 : ((b * (10 # 3)) * (10 # 3))%Q == (b * (100 # 9))%Q) by ring.
    rewrite E9. reflexivity. }
  (* Power-merge equality on the right of the numerical core: (5n/9)^n == (5/9)^n·(n+2)^n *)
  assert (Eq2 : (q_pow ((5 # 9) * lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
                 * (100 # 9) * lw0_q_of_nat (n + 1))%Q
                == ((q_pow (5 # 9) n * (100 # 9)
                     * lw0_q_of_nat (Datatypes.S n))
                    * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)%Q).
  { replace (lw0_q_of_nat (Datatypes.S n)) with (lw0_q_of_nat (n + 1))%Q
      by (f_equal; lia).
    rewrite <- (lw0_q_pow_mult (5 # 9)
              (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n). ring. }
  (* Numerator-side domination: Num <= the left side of the numerical core · (n+2)^n *)
  assert (Hnum : QleT' (q_pow b n * q_pow (10 # 3) (2 * n + 2)
                        * lw0_q_of_nat (n + 1))
                       ((q_pow (5 # 9) n * (100 # 9)
                         * lw0_q_of_nat (Datatypes.S n))
                        * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)).
  { apply (qleT'_trans _
            (q_pow (b * (100 # 9)) n * (100 # 9) * lw0_q_of_nat (n + 1))%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Eq1.
    - apply (qleT'_trans _
              (q_pow ((5 # 9) * lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
               * (100 # 9) * lw0_q_of_nat (n + 1))%Q).
      + apply lw0_qcompat_r.
        * apply lw0_qcompat_r; [ exact Hmono | exact HnumR ].
        * apply lw0_q_of_nat_nonneg.
      + apply qeq_leT'. apply qeq_imp_qeqT. exact Eq2. }
  (* Strict bridge: after the right of the numerical core is multiplied by (n+2)^n it conflues with the split side by definitional unfolding *)
  assert (Hppos : QltT 0 (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)).
  { apply lw0_q_pow_pos. apply lw0_q_of_nat_lt0T. lia. }
  assert (Ebridge : ((lw0_q_of_nat (Datatypes.S (Datatypes.S n))
                      * q_pow (lw0_q_of_nat (11 + Nat.max k (10 * d)))
                              (11 + Nat.max k (10 * d)))
                     * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)%Q
                    == (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                              (Datatypes.S n)
                        * q_pow (lw0_q_of_nat (11 + Nat.max k (10 * d)))
                                (11 + Nat.max k (10 * d)))%Q).
  { assert (Epow : q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                   (Datatypes.S n)
                   == (lw0_q_of_nat (Datatypes.S (Datatypes.S n))
                       * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)%Q)
      by reflexivity.
    rewrite Epow. ring. }
  assert (Hcs : QltT ((q_pow (5 # 9) n * (100 # 9)
                       * lw0_q_of_nat (Datatypes.S n))
                      * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
                     (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) (Datatypes.S n)
                      * q_pow (lw0_q_of_nat (11 + Nat.max k (10 * d)))
                              (11 + Nat.max k (10 * d)))).
  { apply Qlt_to_QltT.
    assert (Hstep : Qlt ((q_pow (5 # 9) n * (100 # 9)
                          * lw0_q_of_nat (Datatypes.S n))
                         * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
                        ((lw0_q_of_nat (Datatypes.S (Datatypes.S n))
                          * q_pow (lw0_q_of_nat (11 + Nat.max k (10 * d)))
                                  (11 + Nat.max k (10 * d)))
                         * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)%Q).
    { apply QltT_to_Qlt.
      exact (lw0_qmult_lt_compat_r
               (q_pow (5 # 9) n * (100 # 9)
                * lw0_q_of_nat (Datatypes.S n))
               (lw0_q_of_nat (Datatypes.S (Datatypes.S n))
                * q_pow (lw0_q_of_nat (11 + Nat.max k (10 * d)))
                        (11 + Nat.max k (10 * d)))
               (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
               Hcore0 Hppos). }
    rewrite Ebridge in Hstep. exact Hstep. }
  assert (Hstrict : QltT ((q_pow (5 # 9) n * (100 # 9)
                           * lw0_q_of_nat (Datatypes.S n))
                          * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
                         (q_fact (2 * n + 2))).
  { exact (lw0_ltT_leT_trans
             ((q_pow (5 # 9) n * (100 # 9) * lw0_q_of_nat (Datatypes.S n))
              * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
             (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) (Datatypes.S n)
              * q_pow (lw0_q_of_nat (11 + Nat.max k (10 * d)))
                      (11 + Nat.max k (10 * d)))
             (q_fact (2 * n + 2)) Hcs Hsplit0). }
  assert (Hlt2 : QltT (q_pow b n * q_pow (10 # 3) (2 * n + 2)
                       * lw0_q_of_nat (n + 1))
                      (q_fact (2 * n + 2))).
  { exact (lw0_leT'_ltT_trans
             (q_pow b n * q_pow (10 # 3) (2 * n + 2) * lw0_q_of_nat (n + 1))
             ((q_pow (5 # 9) n * (100 # 9) * lw0_q_of_nat (Datatypes.S n))
              * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
             (q_fact (2 * n + 2)) Hnum Hstrict). }
  (* Strict-form exit: dividing out the positive factor drops to 1; the Hup upper-bound side reconnects *)
  assert (Hzpos : QltT 0 (q_fact (2 * n + 2))).
  { exact (q_fact_pos (2 * n + 2)). }
  assert (Hfin : QltT (q_pow b n * q_pow (10 # 3) (2 * n + 2)
                       * lw0_q_of_nat (n + 1))
                      (1 * q_fact (2 * n + 2))%Q).
  { apply Qlt_to_QltT.
    pose proof (QltT_to_Qlt _ _ Hlt2) as Hstep.
    assert (E1f : (1 * q_fact (2 * n + 2))%Q == q_fact (2 * n + 2)) by ring.
    rewrite <- E1f in Hstep. exact Hstep. }
  pose proof (lw0_div_lt (q_pow b n * q_pow (10 # 3) (2 * n + 2)
                          * lw0_q_of_nat (n + 1))
                         1%Q (q_fact (2 * n + 2)) Hzpos Hfin) as Hdiv.
  exact (lw0_leT'_ltT_trans (lw0_Wb b q n 0)
           (q_pow b n * q_pow (10 # 3) (2 * n + 2) * lw0_q_of_nat (n + 1)
            / q_fact (2 * n + 2))%Q 1%Q
           (lw0_Wb0_upper b q n (lw0_QltT_le b Hb) Hb Hq0 Hqu) Hdiv).
Qed.

(* The apartness exit shell: the zero-wrapping three-jump chain, the metric projection, the product
   projection and the half-period cosine projection converted jump by jump, landing in the Q-face form
   Qabs (2 * cos_zero_seq n - q), for use by the explicit margin witness face of the apartness exit. *)
Lemma lw0_pi_geom_metric_proj : forall (q : Q) (n : nat),
  projT1 (real_metric real_pi_geom (real_const q)) n ==
  Qabs.Qabs ((2 * cos_zero_seq n - q)%Q).
Proof.
  intros q n.
  unfold real_pi_geom.
  rewrite (lic_metric_proj (real_mult (real_const 2) cos_pi_half) q n).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const 2) cos_pi_half n)).
  cbn [projT1 real_const].
  rewrite (qeqT_imp_qeq _ _ (cos_pi_half_proj n)).
  reflexivity.
Qed.


(* The explicit domination of the alternating-sum upper bound and the assembly face of the irrationality contradiction witness. *)

(* ================= Section 6 late segment: the final assembly face ================= *)

(* Assembly-state record: the on-disk supply forms of the seven-step contradiction chain are complete
   for step 1 (the q two-sided bound band lw0_pi_asm_q_Wband), step 2 (the f_n family and the explicit
   index lw0_n_select family), steps 3+4 (the Real two-sided bounds of the W sequence, the composed pieces
   lw0_pi_chain_L_cauchy / lw0_pi_chain_L_bounds of this segment) and step 5 (the integer witness
   lw0_K_integer, in sigT (z#1) form, in the Section 5 pieces); step 6 (the double-decision gate closure
   lw0_pi_contra_gate) and step 7 (the apartness exit lw0_pi_irrational_exit) are on file as genuine
   statements. The statement form of the main statement lw0_pi_irrational is archived verbatim at the end
   of the segment: its proof body lacks the analytic equivalence-layer supply piece, namely the statement
   connecting the W-sequence value and the K value in the Real layer (an S07 increment, named
   lw0_K_leg_connect, of the form real_eq (L(f_n)) (real_const K)), not on disk; the nine conn-family
   names were already placed at the head of this segment (copied verbatim from the connection block of the
   LW0Integrality2 1072 version). Once the equivalence layer and the domination final jump (the strict
   form W_0 < 1) are in place, one archived-chain fill closes the whole. *)

(* ---------- Provenance note of the connection-lemma block: this block is taken from lines 934-1072 of
   the 1072-line version of LW0Integrality2.v (md5 f969ffc898a3e15cf4cb9750b6dab8c1), copied verbatim
   with zero statement-face rewriting; the dependency face (bpa_binom/q_pow/q_fact/lw0_ratio/
   lw0_fact_ratio/lw0_binom/lw0_qfact_Z/lw0_zsign/lw0_Qmake_plus/lw0_eval_deriv_iter_scalar/
   lw0_eval_deriv_coef0/lw0_coef_mul_mono_ge/lw0_coef_qminus_pow) is supplied by the Sections 1/4/5 of
   this file and the Require face; the nine names such as Powpos were measured by grep to be
   collision-free. Placement ruling: placed at the head of the late segment of Section 6 (head placement
   of the late segment), zero changes to the already-green Section 5. ---------- *)

(* ================================================================== *)
(* Connection block: endpoint evaluations of the Niven polynomial meet *)
(* the lo/hi witness closed forms.  With q := (a # Z.pos b) the scaled *)
(* polynomial lw0_niven_f_z q b n is (1/n!) t^n (a - b*t)^n, whose     *)
(* k-th derivative at 0 (k >= n) equals the lo witness z_lo a b n k;   *)
(* at even order the q-endpoint value identifies with the 0-endpoint   *)
(* value (self-reciprocity of t^n (q-t)^n), and the dual-index witness *)
(* z_hi a b n (2*(n-j)) is the definitional re-indexing of z_lo.       *)
(* Division-free craft: the factorial quotient rides lw0_ratio, powers *)
(* glue through Qmake atoms, the positive power mirror is Powpos.      *)
(* ================================================================== *)

Fixpoint Powpos (p : positive) (m : nat) : positive :=
  match m with
  | 0%nat => 1%positive
  | Datatypes.S m' => p * Powpos p m'
  end.

Lemma lw0_posnat_zeq : forall m : nat, (1 <= m)%nat ->
  Zpos (Pos.of_nat m) = Z.of_nat m.
Proof.
  intros m Hm. destruct m as [|m']; [ exfalso; lia | ].
  change (Z.of_nat (Datatypes.S m')) with (Z.pos (Pos.of_succ_nat m')).
  rewrite <- Pos.of_nat_succ.
  reflexivity.
Qed.

Lemma lw0_zpower_nat_add : forall (z : Z) (m n : nat),
  Zpower_nat z (m + n) = (Zpower_nat z m * Zpower_nat z n)%Z.
Proof.
  intros z m n. induction n as [|n IH].
  - rewrite Nat.add_0_r, Z.mul_1_r. reflexivity.
  - replace (m + Datatypes.S n)%nat with (Datatypes.S (m + n))%nat by lia.
    rewrite Zpower_nat_succ_r, IH, Zpower_nat_succ_r. ring.
Qed.

Lemma lw0_zpos_pospow : forall (p : positive) (m : nat),
  Zpos (Powpos p m) = Zpower_nat (Zpos p) m.
Proof.
  intros p m. induction m as [|m IH].
  - reflexivity.
  - change (Powpos p (Datatypes.S m)) with (p * Powpos p m)%positive.
    rewrite Pos2Z.inj_mul, IH, Zpower_nat_succ_r. reflexivity.
Qed.

Lemma lw0_q_pow_qmake : forall (x : Z) (p : positive) (m : nat),
  q_pow ((x # p)%Q) m == ((Zpower_nat x m) # (Powpos p m))%Q.
Proof.
  intros x p m. induction m as [|m IH].
  - reflexivity.
  - change (q_pow (x # p)%Q (Datatypes.S m)) with ((x # p)%Q * q_pow (x # p)%Q m).
    change (Zpower_nat x (Datatypes.S m)) with (x * Zpower_nat x m)%Z.
    change (Powpos p (Datatypes.S m)) with (p * Powpos p m)%positive.
    rewrite IH. reflexivity.
Qed.

Lemma lw0_q_pow_m1 : forall m : nat, q_pow (-1)%Q m == ((lw0_zsign m) # 1)%Q.
Proof.
  intros m. induction m as [|m IH].
  - reflexivity.
  - change (q_pow (-1)%Q (Datatypes.S m)) with ((-1)%Q * q_pow (-1)%Q m).
    change (lw0_zsign (Datatypes.S m)) with (- lw0_zsign m)%Z.
    rewrite IH.
    replace ((-1)%Q * ((lw0_zsign m) # 1)%Q)
      with (((-1 * lw0_zsign m)%Z # 1)%Q) by reflexivity.
    replace (-1 * lw0_zsign m)%Z with (- lw0_zsign m)%Z by ring.
    reflexivity.
Qed.

Lemma lw0_bpa_binom_eq : forall n k : nat,
  bpa_binom n k == (Z.of_nat (lw0_binom n k) # 1)%Q.
Proof.
  intros n. induction n as [|n IH]; intros k.
  - destruct k as [|k].
    + reflexivity.
    + reflexivity.
  - destruct k as [|k].
    + reflexivity.
    + change (bpa_binom (Datatypes.S n) (Datatypes.S k))
        with (bpa_binom n k + bpa_binom n (Datatypes.S k))%Q.
      change (lw0_binom (Datatypes.S n) (Datatypes.S k))
        with (lw0_binom n k + lw0_binom n (Datatypes.S k))%nat.
      rewrite (IH k), (IH (Datatypes.S k)).
      rewrite Nat2Z.inj_add.
      apply lw0_Qmake_plus.
Qed.

Lemma lw0_conn_lo : forall (a : Z) (b : positive) (n k : nat), (n <= k)%nat ->
  qpoly_eval (qpoly_deriv_iter k (lw0_niven_f_z (a # b)%Q (Zpos b) n)) 0
  == lw0_z_lo a (Zpos b) n k.
Proof.
  intros a b n k Hk.
  assert (Hfn : (1 <= fact n)%nat) by (pose proof (fact_neq_0 n); lia).
  unfold lw0_niven_f_z.
  rewrite lw0_eval_deriv_iter_scalar.
  rewrite lw0_eval_deriv_coef0.
  rewrite (lw0_coef_mul_mono_ge n k (lw0_qminus_pow (a # b)%Q n) Hk).
  rewrite (lw0_coef_qminus_pow n (a # b)%Q (k - n)).
  replace (n - (k - n))%nat with (2 * n - k)%nat by lia.
  rewrite (lw0_bpa_binom_eq n (k - n)).
  rewrite lw0_qfact_Z.
  rewrite (lw0_q_pow_m1 (k - n)).
  rewrite (lw0_q_pow_qmake a b (2 * n - k)).
  unfold lw0_z_lo.
  destruct (Nat.leb (k - n) n) eqn:Hb2.
  - apply Nat.leb_le in Hb2.
    assert (Hf : Z.of_nat (fact k) = (Z.of_nat (fact n) * Z.of_nat (lw0_ratio n k))%Z).
    { rewrite <- Nat2Z.inj_mul. f_equal. exact (lw0_fact_ratio k n Hk). }
    assert (Hpow : (Zpower_nat (Zpos b) (k - n) * Zpower_nat (Zpos b) (2 * n - k))%Z
                   = Zpower_nat (Zpos b) n).
    { rewrite <- lw0_zpower_nat_add. f_equal. lia. }
    replace (Zpower_nat (Zpos b) n)
      with (Zpower_nat (Zpos b) (k - n) * Zpower_nat (Zpos b) (2 * n - k))%Z by exact Hpow.
    unfold Qeq, Qeq_bool. simpl.
    rewrite Pos2Z.inj_mul, (lw0_posnat_zeq (fact n) Hfn),
            lw0_zpos_pospow, Hf.
    ring.
  - apply Nat.leb_gt in Hb2.
    assert (H0 : lw0_binom n (k - n) = 0%nat) by (apply lw0_binom_out; exact Hb2).
    rewrite H0. unfold Qeq, Qeq_bool. simpl.
    first [ reflexivity | ring ].
Qed.

Lemma lw0_conn_hi : forall (a : Z) (b : positive) (n j : nat),
  (n <= 2 * j)%nat -> (j <= n)%nat ->
  qpoly_eval (qpoly_deriv_iter (2 * j) (lw0_niven_f_z (a # b)%Q (Zpos b) n)) 0
  == lw0_z_hi a (Zpos b) n (2 * (n - j)).
Proof.
  intros a b n j H1 H2.
  rewrite (lw0_conn_lo a b n (2 * j) H1).
  unfold lw0_z_lo, lw0_z_hi.
  replace (2 * j - n)%nat with (n - (2 * (n - j)))%nat by lia.
  replace (2 * n - 2 * j)%nat with (2 * (n - j))%nat by lia.
  replace (2 * j)%nat with (2 * n - (2 * (n - j)))%nat by lia.
  reflexivity.
Qed.

Print Assumptions lw0_conn_lo.
Print Assumptions lw0_conn_hi.

(* ---------- Small Real-layer equivalence transport shell (the main-statement adapter piece) ---------- *)

(* Left-side equivalence transport: R == S transports R < T to S < T. Construction: the witness takes
   eps·(1/2) (no Qdiv entry, lw0_mul_lt_one supplies the half strict bound); the equivalence face carries
   its own index lower bound and takes the max with the original one, and pointwise, after
   Qabs_Qle_condition lowers to the Q face, the addition congruence piece closes it up. *)
Lemma lw0_real_lt_eq_transport_l : forall R S T : Real,
  real_eq R S -> real_lt R T -> real_lt S T.
Proof.
  intros R S T Hreq Hlt.
  destruct Hlt as [eps [Heps [N HN]]].
  assert (HhalfL : Qlt (eps * (1 # 2)) eps).
  { apply (lw0_mul_lt_one eps (1 # 2)).
    - exact (QltT_to_Qlt 0 eps Heps).
    - unfold Qlt. simpl. lia. }
  assert (HhalfT : QltT 0 (eps * (1 # 2))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - exact (QltT_to_Qlt 0 eps Heps).
    - unfold Qlt. simpl. lia. }
  destruct (Hreq (eps * (1 # 2))%Q HhalfT) as [N' HN'].
  exists (eps * (1 # 2))%Q. split.
  - exact HhalfT.
  - exists (Nat.max N N'). intros n Hn.
    assert (Ha : NatLe N n).
    { apply NatLe_lift. eapply Nat.le_trans;
        [ apply Nat.le_max_l | apply NatLe_drop; exact Hn ]. }
    assert (Hb : NatLe N' n).
    { apply NatLe_lift. eapply Nat.le_trans;
        [ apply Nat.le_max_r | apply NatLe_drop; exact Hn ]. }
    assert (H1 : Qlt eps (projT1 T n - projT1 R n)%Q)
      by (exact (QltT_to_Qlt _ _ (HN n Ha))).
    assert (H2 : Qle (- (eps * (1 # 2))) (projT1 R n - projT1 S n)%Q).
    { destruct (proj1 (Qabs_Qle_condition (projT1 R n - projT1 S n)
                         (eps * (1 # 2))%Q)
                 (Qlt_le_weak (Qabs (projT1 R n - projT1 S n))
                    (eps * (1 # 2))%Q (QltT_to_Qlt _ _ (HN' n Hb)))) as [Hlo _].
      exact Hlo. }
    apply Qlt_to_QltT.
    assert (Hmain : Qlt (eps + (- (eps * (1 # 2)))%Q)
                        ((projT1 T n - projT1 R n) + (projT1 R n - projT1 S n))%Q).
    { apply (Qplus_lt_le_compat eps (projT1 T n - projT1 R n)
               (- (eps * (1 # 2))) (projT1 R n - projT1 S n)).
      - exact H1.
      - exact H2. }
    assert (Hid1 : (eps * (1 # 2) == eps + (- (eps * (1 # 2))))%Q) by ring.
    assert (Hid2 : ((projT1 T n - projT1 R n) + (projT1 R n - projT1 S n)
                    == (projT1 T n - projT1 S n))%Q) by ring.
    rewrite Hid1. rewrite <- Hid2. exact Hmain.
Qed.

(* Right-side equivalence transport: R == S transports T < R to T < S. The construction is the symmetric form of the left-side piece. *)
Lemma lw0_real_lt_eq_transport_r : forall R S T : Real,
  real_eq R S -> real_lt T R -> real_lt T S.
Proof.
  intros R S T Hreq Hlt.
  destruct Hlt as [eps [Heps [N HN]]].
  assert (HhalfL : Qlt (eps * (1 # 2)) eps).
  { apply (lw0_mul_lt_one eps (1 # 2)).
    - exact (QltT_to_Qlt 0 eps Heps).
    - unfold Qlt. simpl. lia. }
  assert (HhalfT : QltT 0 (eps * (1 # 2))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - exact (QltT_to_Qlt 0 eps Heps).
    - unfold Qlt. simpl. lia. }
  destruct (Hreq (eps * (1 # 2))%Q HhalfT) as [N' HN'].
  exists (eps * (1 # 2))%Q. split.
  - exact HhalfT.
  - exists (Nat.max N N'). intros n Hn.
    assert (Ha : NatLe N n).
    { apply NatLe_lift. eapply Nat.le_trans;
        [ apply Nat.le_max_l | apply NatLe_drop; exact Hn ]. }
    assert (Hb : NatLe N' n).
    { apply NatLe_lift. eapply Nat.le_trans;
        [ apply Nat.le_max_r | apply NatLe_drop; exact Hn ]. }
    assert (H1 : Qlt eps (projT1 R n - projT1 T n)%Q)
      by (exact (QltT_to_Qlt _ _ (HN n Ha))).
    assert (H2 : Qle (projT1 R n - projT1 S n)%Q (eps * (1 # 2))).
    { destruct (proj1 (Qabs_Qle_condition (projT1 R n - projT1 S n)
                         (eps * (1 # 2))%Q)
                 (Qlt_le_weak (Qabs (projT1 R n - projT1 S n))
                    (eps * (1 # 2))%Q (QltT_to_Qlt _ _ (HN' n Hb)))) as [_ Hhi].
      exact Hhi. }
    apply Qlt_to_QltT.
    assert (Hmain : Qlt (eps + (- (eps * (1 # 2)))%Q)
                        ((projT1 R n - projT1 T n) + (projT1 S n - projT1 R n))%Q).
    { assert (Hopple : Qle (- (eps * (1 # 2))) (projT1 S n - projT1 R n)).
      { assert (Hopp0 : Qle (- (eps * (1 # 2)))
                          (- (projT1 R n - projT1 S n)))
          by exact (Qopp_le_compat (projT1 R n - projT1 S n)
                      (eps * (1 # 2)) H2).
        assert (Hswap : (- (projT1 R n - projT1 S n)
                         == (projT1 S n - projT1 R n))%Q) by ring.
        rewrite Hswap in Hopp0. exact Hopp0. }
      exact (Qplus_lt_le_compat eps (projT1 R n - projT1 T n)
               (- (eps * (1 # 2))) (projT1 S n - projT1 R n) H1 Hopple). }
    assert (Hid1 : (eps * (1 # 2) == eps + (- (eps * (1 # 2))))%Q) by ring.
    assert (Hid2 : ((projT1 R n - projT1 T n) + (projT1 S n - projT1 R n)
                    == (projT1 S n - projT1 T n))%Q) by ring.
    rewrite Hid1. rewrite <- Hid2. exact Hmain.
Qed.

(* ---------- Composition of steps 3+4: the Cauchy face of the W sequence at the explicit index and the Real two-sided bounds ---------- *)

(* The Cauchy face of the W-sequence alternating sum at the explicit index lw0_n_select d k. *)
Lemma lw0_pi_chain_L_cauchy : forall (B q : Q) (d k : nat),
  QltT 0 B -> QltT 0 q -> QleT' q (10 # 3) ->
  cauchy (fun m : nat => altsum (lw0_Wb B q (lw0_n_select d k)) m).
Proof.
  intros B q d k Hb Hq Hq103.
  apply lw0_Wb_altseq_cauchy;
    [ exact Hb | exact Hq | exact Hq103 | unfold lw0_n_select; lia ].
Qed.

(* Two-sided bounds of steps 3+4: 0 < L(f_n) and L(f_n) < W_0 (the Real-level sigT witness form). *)
Lemma lw0_pi_chain_L_bounds : forall (B q : Q) (d k : nat)
                             (Hc : cauchy (fun m : nat => altsum (lw0_Wb B q (lw0_n_select d k)) m)),
  QltT 0 B -> QltT 0 q -> QleT' q (10 # 3) ->
  And (real_lt real_zero (lw0_L_of_seq (lw0_Wb B q (lw0_n_select d k)) Hc))
      (real_lt (lw0_L_of_seq (lw0_Wb B q (lw0_n_select d k)) Hc)
               (real_const (lw0_Wb B q (lw0_n_select d k) 0))).
Proof.
  intros B q d k Hc Hb Hq Hq103. split.
  - apply lw0_L_f_n_pos;
      [ exact Hb | exact Hq | exact Hq103 | unfold lw0_n_select; lia ].
  - apply lw0_L_f_n_upper;
      [ exact Hb | exact Hq | exact Hq103 | unfold lw0_n_select; lia ].
Qed.

(* ---------- Step 6: the double-decision gate of integer order plus Q order ---------- *)

(* v is strictly sandwiched between 0 and 1 and v carries the integer load (z#1): the trichotomy
   decision on z (zero / negative / positive) lands each branch in Id false true. The zero and negative
   branches are refuted by the pointwise decidable literal reduction of QltT 0 v; the positive branch is
   refuted by the Q order transitivity of 1 <= (z#1) and (z#1) < 1 giving QltT 1 1. *)
Lemma lw0_pi_contra_gate : forall (v : Q) (z : Z),
  QltT 0 v -> QltT v 1 -> Qeq v ((z # 1)%Q) -> Id false true.
Proof.
  intros v z Hv0 Hv1 Hz.
  destruct z as [| p | p].
  - assert (Hc : (0 ?= v)%Q = (0 ?= (0 # 1))%Q).
    { exact (Qcompare_comp 0 0 (Qeq_refl 0) v (0 # 1) Hz). }
    unfold QltT, Qlt_bool in Hv0. rewrite Hc in Hv0. cbn in Hv0. inversion Hv0.
  - assert (Hc : ((Z.pos p # 1) ?= 1)%Q = (v ?= 1)%Q).
    { exact (Qcompare_comp (Z.pos p # 1) v (Qeq_sym v (Z.pos p # 1) Hz) 1 1 (Qeq_refl 1)). }
    assert (Hge : QleT' 1 ((Z.pos p) # 1)%Q).
    { unfold QleT'. destruct p; reflexivity. }
    unfold QltT, Qlt_bool in Hv1. rewrite <- Hc in Hv1.
    assert (Hbad : QltT 1 1).
    { apply (lw0_leT'_ltT_trans 1 ((Z.pos p) # 1) 1); assumption. }
    unfold QltT, Qlt_bool in Hbad. cbn in Hbad. inversion Hbad.
  - assert (Hc : (0 ?= v)%Q = (0 ?= (Z.neg p # 1))%Q).
    { exact (Qcompare_comp 0 0 (Qeq_refl 0) v (Z.neg p # 1) Hz). }
    unfold QltT, Qlt_bool in Hv0. rewrite Hc in Hv0. cbn in Hv0. inversion Hv0.
Qed.

(* ---------- Step 7: the apartness exit (elimination of the absurdity) ---------- *)

(* Id false true eliminates into any Set goal; the exit witness takes the explicit positive form c := 1. *)
Lemma lw0_pi_irrational_exit : forall a b : Q,
  Id false true ->
  sigT (fun c : Q => And (QltT 0 c)
          (real_lt (real_const c)
             (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b Habs. inversion Habs.
Qed.

(* ================= Section 6 final segment 2: the K connection supply face ================= *)

(* [Verification ruling] The verified shape of real_eq: S02_CauchyComplete
   L399 real_eq (x y : Real) : Set := forall eps : Q, QltT 0 eps ->
   sigT (fun N : nat => forall n : nat, NatLe N n ->
     QltT (Qabs (projT1 x n - projT1 y n)) eps). This is the pointwise eps-difference witness form.
   The prescription of form 2 is the tail-term estimate (|altsum W n - c| < eps for n >= N), not a
   whole-range identity.
   Conversion chain (pinned): the filling face instantiates b q : Q as a' := Qnum q, b' := Qden q
   (b' : positive, exactly the conn coefficient argument type), and (a' # b')%Q == q comes out directly
   from the Qmake normal form; the K closed form := lw0_K a' b' n_sel with n_sel := lw0_n_select (10*d) k.
   [Counterexample ruling] The coarse pairing of form 2, real_eq (L(f_n)) (real_const (lw0_K a' b'
   n_sel)), computed at n := 2 and q := b := 1, is false: conn_lo has proved z_lo to be the closed form of
   f^(k)(0) (for f(t)=t^2(1-t)^2/2 a direct computation gives f''(0)=1=z_lo(2) and f''''(0)=12=z_lo(4),
   with K := lw0_qsum = -(1+1) + (12+12) = 22), while the limit of altsum (lw0_Wb 1 1 2) computes to
   1/240 - 1/4032 + 1/172800 - ... about 0.00392, different from 22. The K closed form carries (2j)!/n!
   factorial growth while the Wb terms carry (2n+2j+2)! factorial domination: the two quantities have
   different scales, so the canonical equivalence face must carry an explicit normalization factor; that
   factor, together with the Wb-term-level IBP telescope identity, has no archive and no on-disk proof
   (the _tlw113/156 audit reached the same verdict: different sources, an analytic fact).
   Therefore supply form 2 of segment 2 is a false statement and is not delivered; the two already-proved
   bridge lemmas below are delivered instead (corresponding to the half bridge plus the distilled real_eq
   prescription piece), and the pinning of the normalization factor is spun off into a later piece.
   Filling the main statement with the coarse pairing is forbidden. *)

(* The corresponding half bridge: z_lo and z_hi agree pointwise on the even-degree grid (a direct consequence of conn_lo/conn_hi). *)
Lemma lw0_z_lo_hi_mirror : forall (a : Z) (b : positive) (n j : nat),
  (n <= 2 * j)%nat -> (j <= n)%nat ->
  lw0_z_lo a (Zpos b) n (2 * j) == lw0_z_hi a (Zpos b) n (2 * (n - j)).
Proof.
  intros a b n j H1 H2.
  rewrite <- (lw0_conn_hi a b n j H1 H2).
  apply Qeq_sym. apply lw0_conn_lo. exact H1.
Qed.

(* The distilled real_eq prescription piece (the Real-layer completed form of form 2): the tail-term
   estimate of the alternating sum is lifted in one step to real_eq (L(W)) (real_const c). Unpacked
   directly from the pointwise eps-difference witness form (the S02 L399 shape): the witness N is copied
   from the N of the tail-term estimate, and pointwise the projections are converted and simplified to
   close. *)
Lemma lw0_real_eq_const_tail : forall (W : nat -> Q) (c : Q)
                             (Hc : cauchy (fun m : nat => altsum W m)),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall n : nat, NatLe N n ->
       QltT (Qabs (altsum W n - c)) eps)) ->
  real_eq (lw0_L_of_seq W Hc) (real_const c).
Proof.
  intros W c Hc Htail eps Heps.
  destruct (Htail eps Heps) as [N HN].
  exists N. intros n Hn.
  change (projT1 (lw0_L_of_seq W Hc) n) with (altsum W n).
  change (projT1 (real_const c) n) with c.
  exact (HN n Hn).
Qed.

Print Assumptions lw0_z_lo_hi_mirror.
Print Assumptions lw0_real_eq_const_tail.

(* ================= Section 6 final segment 2: the second supply construction face (the corrected form of the connection bridge) ================= *)

(* [Course correction, along item 2 of the dispatch mathematical course] The bounded object is
   realigned to the IBP telescope of the same f as the conn block: the L object takes the telescope term
   sequence lw0_Ktel_seq, whose j-th term is the unsigned branch of the same closed forms
   lw0_z_lo a b n (2j) + lw0_z_hi a b n (2(n-j)) as the conn block (the n<=2j guard as in lw0_K_leg, plus
   the j<=n truncation), of the same source and scale as the conn block (the terms are the closed forms of
   the f^(2j) endpoint values themselves). The Q-level telescope identity: altsum Ktel (S i) ==
   lw0_qsum lw0_K_leg i (for i<=n; the (-1)^j alternation of altsum cancels term by term against the
   zsign j of K_leg, the sign lemma lw0_alt_zsign), and at i:=n the right side is lw0_K (by definition).
   After the tail truncation the sequence is constant, and via the on-file distilled piece
   lw0_real_eq_const_tail it is lifted in one step to a real_eq. The numerical criterion (measured at
   (a,b,n)=(1,1,2)): altsum Ktel 3 == lw0_K 1 1 2 == 22 (closed verbatim by vm_compute, see
   lw0_Ktel_num22); 22 vs 22, no 0.0039-type mismatch.
   [Loud margin archive] The Real-layer transport statements of the Wb sequence (the term-by-term Beta
   form of the sin series, with the 0<L<W_0 bound face covered by the already-green
   lw0_pi_chain_L_bounds) and of the Ktel sequence under the pi condition real_eq real_pi_geom
   (real_const q) (q=a/b; the classical content I(q)=F(0)-cos q·F(q)+sin q·F'(q), which at sin pi=0 and
   cos pi=-1 equals F(0)+F(pi)=K; on-file assets pi_geom_sin_pi_zero / pi_geom_cos_pi_neg_one /
   lw0_F_plus_deriv2) remain the residual gap of segment 2; no over-promising here. *)

(* Sign bridge: lw0_alt and lw0_zsign have the same value at the Q level (the bridge for the
   term-by-term cancellation of the telescope alternation against the K_leg signs). *)
Lemma lw0_alt_zsign : forall j : nat, lw0_alt j == (lw0_zsign j # 1)%Q.
Proof.
  induction j as [|j IH].
  - reflexivity.
  - rewrite lw0_alt_opp. rewrite IH. rewrite lw0_zsign_step. reflexivity.
Qed.

(* Parity value piece: the literal values of lw0_alt at even/odd indices (the step uses lw0_alt_opp;
   the joint induction sidesteps the substitution of the inductive premise by destruct). *)
Lemma lw0_alt_parity : forall m : nat,
  (Nat.even m = true -> lw0_alt m == 1%Q) /\
  (Nat.even m = false -> lw0_alt m == (-1)%Q).
Proof.
  induction m as [|m [IH1 IH2]].
  - split; intro He.
    + reflexivity.
    + cbn in He. discriminate He.
  - split; intro He.
    + rewrite Nat.even_succ in He. rewrite <- Nat.negb_even in He.
      destruct (Nat.even m) eqn:Em; cbn [negb] in He.
      * discriminate He.
      * rewrite lw0_alt_opp. rewrite (IH2 eq_refl). reflexivity.
    + rewrite Nat.even_succ in He. rewrite <- Nat.negb_even in He.
      destruct (Nat.even m) eqn:Em; cbn [negb] in He.
      * rewrite lw0_alt_opp. rewrite (IH1 eq_refl). reflexivity.
      * discriminate He.
Qed.

Lemma lw0_alt_even_val : forall m : nat, Nat.even m = true -> lw0_alt m == 1%Q.
Proof. intros m He. exact (proj1 (lw0_alt_parity m) He). Qed.

Lemma lw0_alt_odd_val : forall m : nat, Nat.even m = false -> lw0_alt m == (-1)%Q.
Proof. intros m He. exact (proj2 (lw0_alt_parity m) He). Qed.

(* The telescope term sequence: for j<=n the n<=2j branch carries the same closed forms as the conn block; zero truncation of tail terms. *)
Definition lw0_Ktel_seq (a b : Z) (n j : nat) : Q :=
  if andb (Nat.leb j n) (Nat.leb n (2 * j))
  then lw0_z_lo a b n (2 * j) + lw0_z_hi a b n (2 * (n - j))
  else (0 # 1)%Q.

(* Term-by-term alignment: the alternations cancel, alt j·Ktel j == K_leg j (j<=n). *)
Lemma lw0_Ktel_leg_alt : forall (a b : Z) (n j : nat), (j <= n)%nat ->
  lw0_alt j * lw0_Ktel_seq a b n j == lw0_K_leg a b n j.
Proof.
  intros a b n j Hj. unfold lw0_Ktel_seq, lw0_K_leg.
  assert (E1 : Nat.leb j n = true) by (apply Nat.leb_le; exact Hj).
  rewrite E1. cbn [andb]. rewrite lw0_alt_zsign.
  destruct (Nat.leb n (2 * j)); ring.
Qed.

(* One altsum step: altsum W (S m) == altsum W m + alt m·W m. *)
Lemma lw0_acc_sgp_one : forall (W : nat -> Q) (m : nat),
  altsum_acc (altsum_sgp m) W m 1 == lw0_alt m * W m.
Proof.
  intros W m. unfold altsum_sgp. destruct (Nat.even m) eqn:Em.
  - rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_T f k m)). rewrite (fun sg f k => qeqT_imp_qeq _ _ (altsum_acc_0_eq sg f k)).
    rewrite (lw0_alt_even_val m Em). ring.
  - rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_F f k m)). rewrite (fun sg f k => qeqT_imp_qeq _ _ (altsum_acc_0_eq sg f k)).
    rewrite (lw0_alt_odd_val m Em). ring.
Qed.

Lemma lw0_Ktel_altsum_step : forall (W : nat -> Q) (m : nat),
  altsum W (Datatypes.S m) == altsum W m + lw0_alt m * W m.
Proof.
  intros W m.
  replace (Datatypes.S m)%nat with (m + 1)%nat by lia.
  rewrite lw0_altsum_add. rewrite lw0_acc_sgp_one. apply Qeq_refl.
Qed.

(* The Q-level telescope identity (partial-sum form): for i<=n, altsum Ktel (S i) == qsum K_leg i. *)
Lemma lw0_Ktel_partial : forall (a b : Z) (n i : nat), (i <= n)%nat ->
  altsum (lw0_Ktel_seq a b n) (Datatypes.S i) == lw0_qsum (lw0_K_leg a b n) i.
Proof.
  intros a b n i. induction i as [|i IH]; intro Hi.
  - cbn [lw0_qsum]. rewrite lw0_Ktel_altsum_step.
    assert (H0 : altsum (lw0_Ktel_seq a b n) 0%nat == 0)
      by (unfold altsum; exact (qeqT_imp_qeq _ _ (altsum_acc_0_eq true (lw0_Ktel_seq a b n) 0))).
    rewrite H0. unfold lw0_K_leg, lw0_Ktel_seq.
    rewrite lw0_alt_zsign. cbn [lw0_zsign Nat.leb andb Nat.mul]. ring.
  - cbn [lw0_qsum]. rewrite lw0_Ktel_altsum_step.
    assert (Hi' : (i <= n)%nat) by lia.
    rewrite (IH Hi').
    apply Qplus_comp; [ apply Qeq_refl | apply lw0_Ktel_leg_alt; exact Hi ].
Qed.

(* Tail-zero piece: for j out of range (S n <= j), Ktel j == 0; the acc tail is zero as well. *)
Lemma lw0_Ktel_acc_zero : forall (a b : Z) (n r k : nat) (sg : bool),
  (Datatypes.S n <= k)%nat ->
  altsum_acc sg (lw0_Ktel_seq a b n) k r == 0.
Proof.
  intros a b n r. induction r as [|r IH]; intros k sg Hk.
  - exact (qeqT_imp_qeq _ _ (altsum_acc_0_eq sg (lw0_Ktel_seq a b n) k)).
  - assert (Hz : lw0_Ktel_seq a b n k == 0).
    { unfold lw0_Ktel_seq.
      assert (Ef : Nat.leb k n = false) by (apply Nat.leb_gt; lia).
      rewrite Ef. cbn [andb]. reflexivity. }
    destruct sg.
    + rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_T f k m)). rewrite Hz.
      rewrite (IH (Datatypes.S k) false) by lia. ring.
    + rewrite (fun f k m => qeqT_imp_qeq _ _ (altsum_acc_F f k m)). rewrite Hz.
      rewrite (IH (Datatypes.S k) true) by lia. ring.
Qed.

(* Tail stability: for m >= S n the sequence is constant. *)
Lemma lw0_Ktel_stable : forall (a b : Z) (n m : nat), (Datatypes.S n <= m)%nat ->
  altsum (lw0_Ktel_seq a b n) m == altsum (lw0_Ktel_seq a b n) (Datatypes.S n).
Proof.
  intros a b n m Hm. destruct m as [|m'].
  { inversion Hm. }
  replace (Datatypes.S m') with (Datatypes.S n + (m' - n))%nat by lia.
  rewrite lw0_altsum_add. rewrite lw0_Ktel_acc_zero by lia. ring.
Qed.

(* The Q-level telescope identity (closed form): for m >= S n, altsum Ktel m == lw0_K a b n. *)
Lemma lw0_Ktel_tail : forall (a b : Z) (n m : nat), (Datatypes.S n <= m)%nat ->
  altsum (lw0_Ktel_seq a b n) m == lw0_K a b n.
Proof.
  intros a b n m Hm.
  rewrite (lw0_Ktel_stable a b n m Hm).
  rewrite (lw0_Ktel_partial a b n n (Nat.le_refl n)).
  unfold lw0_K. apply Qeq_refl.
Qed.

(* Cauchy witness: a constant tail implies Cauchy (the witness N := S n). *)
Lemma lw0_Ktel_cauchy : forall (a b : Z) (n : nat),
  cauchy (fun m : nat => altsum (lw0_Ktel_seq a b n) m).
Proof.
  intros a b n eps Heps. exists (Datatypes.S n)%nat. intros m m' Hm Hm'.
  assert (Ht1 : altsum (lw0_Ktel_seq a b n) m == lw0_K a b n)
    by (apply lw0_Ktel_tail; exact (NatLe_drop _ _ Hm)).
  assert (Ht2 : altsum (lw0_Ktel_seq a b n) m' == lw0_K a b n)
    by (apply lw0_Ktel_tail; exact (NatLe_drop _ _ Hm')).
  assert (Hz : Qabs (altsum (lw0_Ktel_seq a b n) m
                     - altsum (lw0_Ktel_seq a b n) m') == 0).
  { apply (Qeq_trans _ (Qabs (lw0_K a b n - lw0_K a b n)) _).
    - apply Qabs_wd. apply Qminus_comp; assumption.
    - exact (qeqT_imp_qeq _ _ (q_abs_self_zero _)). }
  unfold QltT, Qlt_bool.
  assert (H0lt : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hcmp0 : Qcompare 0 eps = Lt) by (apply Qlt_alt; exact H0lt).
  assert (Hcmp : Qcompare (Qabs (altsum (lw0_Ktel_seq a b n) m
                     - altsum (lw0_Ktel_seq a b n) m')) eps = Qcompare 0 eps).
  { exact (Qcompare_comp _ 0 Hz eps eps (Qeq_refl eps)). }
  rewrite Hcmp. rewrite Hcmp0. reflexivity.
Qed.

(* The corrected form of the equivalence bridge (the supply statement of segment 2, named after
   lw0_K_leg_connect): the telescope realization L and the constant K are equal in the Real layer.
   Compared with the old coarse pairing: the L object is changed from the Wb alternating sequence (the
   0.0039 type) to the conn same-source telescope sequence (the 22 type), so the equivalence holds
   unconditionally. *)
Lemma lw0_K_leg_connect : forall (a b : Z) (n : nat),
  real_eq (lw0_L_of_seq (lw0_Ktel_seq a b n) (lw0_Ktel_cauchy a b n))
          (real_const (lw0_K a b n)).
Proof.
  intros a b n. apply lw0_real_eq_const_tail.
  intros eps Heps. exists (Datatypes.S n)%nat. intros m Hm.
  assert (Ht : altsum (lw0_Ktel_seq a b n) m == lw0_K a b n)
    by (apply lw0_Ktel_tail; exact (NatLe_drop _ _ Hm)).
  assert (Hz : Qabs (altsum (lw0_Ktel_seq a b n) m - lw0_K a b n) == 0).
  { apply (Qeq_trans _ (Qabs (lw0_K a b n - lw0_K a b n)) _).
    - apply Qabs_wd. apply Qminus_comp; [ exact Ht | apply Qeq_refl ].
    - exact (qeqT_imp_qeq _ _ (q_abs_self_zero _)). }
  unfold QltT, Qlt_bool.
  assert (H0lt : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hcmp0 : Qcompare 0 eps = Lt) by (apply Qlt_alt; exact H0lt).
  assert (Hcmp : Qcompare (Qabs (altsum (lw0_Ktel_seq a b n) m
                     - lw0_K a b n)) eps = Qcompare 0 eps).
  { exact (Qcompare_comp _ 0 Hz eps eps (Qeq_refl eps)). }
  rewrite Hcmp. rewrite Hcmp0. reflexivity.
Qed.

(* Numerical self-consistency criterion ((a,b,n)=(1,1,2)): both sides are 22, closed verbatim by vm_compute. *)
Lemma lw0_Ktel_num22 :
  (altsum (lw0_Ktel_seq 1%Z 1%Z 2%nat) 3%nat == (22 # 1)%Q) /\
  (lw0_K 1%Z 1%Z 2%nat == (22 # 1)%Q).
Proof. split; vm_compute; reflexivity. Qed.

Print Assumptions lw0_alt_zsign.
Print Assumptions lw0_alt_even_val.
Print Assumptions lw0_alt_odd_val.
Print Assumptions lw0_Ktel_leg_alt.
Print Assumptions lw0_acc_sgp_one.
Print Assumptions lw0_Ktel_altsum_step.
Print Assumptions lw0_Ktel_partial.
Print Assumptions lw0_Ktel_acc_zero.
Print Assumptions lw0_Ktel_stable.
Print Assumptions lw0_Ktel_tail.
Print Assumptions lw0_Ktel_cauchy.
Print Assumptions lw0_K_leg_connect.
Print Assumptions lw0_Ktel_num22.

Lemma lw0_Wb_norm_eq : forall (b q : Q) (n j : nat),
  QeqT (q_fact n * lw0_Wb b q n j)
       (q_pow b n * q_pow q (2*n + 2*j + 2) * q_fact (n + 2*j + 1) /
        (q_fact (2*j + 1) * q_fact (2*n + 2*j + 2))).
Proof.
  intros b q n j. apply qeq_imp_qeqT.
  unfold lw0_Wb, Qdiv.
  rewrite <- (Qmult_assoc (q_fact n) (q_fact (2*j + 1)) (q_fact (2*n + 2*j + 2))).
  rewrite (Qinv_mult_distr (q_fact n) (q_fact (2*j + 1) * q_fact (2*n + 2*j + 2))).
  rewrite (Qmult_comm ((q_pow b n * q_pow q (2*n + 2*j + 2)) * q_fact (n + 2*j + 1))
                      ((/ (q_fact n)) * (/ (q_fact (2*j + 1) * q_fact (2*n + 2*j + 2))))).
  rewrite (Qmult_assoc (q_fact n)
                       ((/ (q_fact n)) * (/ (q_fact (2*j + 1) * q_fact (2*n + 2*j + 2))))
                       ((q_pow b n * q_pow q (2*n + 2*j + 2)) * q_fact (n + 2*j + 1))).
  rewrite (Qmult_assoc (q_fact n) (/ (q_fact n))
                       (/ (q_fact (2*j + 1) * q_fact (2*n + 2*j + 2)))).
  rewrite (Qmult_inv_r (q_fact n) (lw0_q_fact_ne0 n)).
  ring.
Qed.

(* ============================================================
   [Statement-two slice 2] The telescope connection core (pure Q-level algebra, zero analysis):
   the telescope term is the integration-by-parts kernel-side closed form of
   f_n(t)=b^n t^n (q-t)^n / q_fact n:
   the j-th term is the value at q of the (2j+1)-fold zero-based antiderivative of f_n, the Q-level
   computable form
     q_pow b n · q_pow q (2n+2j+2) · q_fact (n+2j+1) divided by
     (q_fact (2j+1) · q_fact (2n+2j+2));
   the integration-by-parts engine lw0_qp_pair_ibp (paired-product form) generates this sequence term by
   term along the kernel chain; the list-level verbatim derivation is deferred to the Real-layer lesson
   (the q^6 two-side inequality is on file; no over-promising at the Q level).
   The term-by-term transition is supplied directly by the already-green slice-1 piece lw0_Wb_norm_eq
   (the QeqT face);
   the iterative-step recursion goes along lw0_Wb_ratio_eq through the transition translation (a pure
   Qmult_assoc finish);
   the altsum prefix identity follows the same construction as lw0_Ktel_partial. Numerical criterion
   (b,q,n)=(1,1,2): the j=0 term is 1/120 and the j=1 term with alternating sign is -1/2016, verbatim
   equal to the two slice-1 anchors, cross-checking the transition numerically. The division shapes have
   zero ring-direct proofs: the division forms of the cut face are all digested via the already-green
   transitions and vm_compute, and the recursion side is pure Qmult_assoc.
   ============================================================ *)

Definition lw0_Wtel_seq (b q : Q) (n j : nat) : Q :=
  q_pow b n * q_pow q (2*n + 2*j + 2) * q_fact (n + 2*j + 1) /
  (q_fact (2*j + 1) * q_fact (2*n + 2*j + 2)).

(* Term-by-term transition: the normalized Wb term = the telescope term (supplied directly by the already-green slice-1 piece, the QeqT face). *)
Lemma lw0_Wtel_norm_bridge : forall (b q : Q) (n j : nat),
  QeqT (q_fact n * lw0_Wb b q n j) (lw0_Wtel_seq b q n j).
Proof. intros b q n j. exact (lw0_Wb_norm_eq b q n j). Qed.

(* The iterative-step recursion: the (S j)-th telescope term = the j-th term times the fixed ratio (along lw0_Wb_ratio_eq). *)
Lemma lw0_Wtel_ratio_step : forall (b q : Q) (n j : nat),
  QeqT (lw0_Wtel_seq b q n (Datatypes.S j))
       (lw0_Wtel_seq b q n j *
        (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3) /
         (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
          lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))).
Proof.
  intros b q n j. apply qeq_imp_qeqT.
  assert (HA := qeqT_imp_qeq _ _ (lw0_Wtel_norm_bridge b q n (Datatypes.S j))).
  assert (HB := qeqT_imp_qeq _ _ (lw0_Wtel_norm_bridge b q n j)).
  assert (HR := lw0_Wb_ratio_eq b q n j).
  rewrite <- HA. rewrite HR. rewrite <- HB. apply Qmult_assoc.
Qed.

(* The altsum prefix identity: the alternating-sum prefix of the telescope terms = the alternating qsum
   prefix of the normalized Wb terms (the same construction as lw0_Ktel_partial, term by term through the
   transition piece). *)
Lemma lw0_Wtel_altsum_prefix : forall (b q : Q) (n i : nat),
  QeqT (altsum (fun j : nat => lw0_Wtel_seq b q n j) (Datatypes.S i))
       (lw0_qsum (fun j : nat => lw0_alt j * (q_fact n * lw0_Wb b q n j)) i).
Proof.
  intros b q n i. apply qeq_imp_qeqT.
  induction i as [|i IH].
  - cbn [lw0_qsum]. rewrite lw0_Ktel_altsum_step.
    assert (H0q : QeqT (altsum (fun j : nat => lw0_Wtel_seq b q n j) 0%nat) 0%Q).
    { unfold altsum. exact (altsum_acc_0_eq true (fun j : nat => lw0_Wtel_seq b q n j) 0). }
    rewrite (qeqT_imp_qeq _ _ H0q).
    assert (HB := qeqT_imp_qeq _ _ (lw0_Wtel_norm_bridge b q n 0%nat)).
    rewrite HB. cbv beta. ring.
  - cbn [lw0_qsum]. rewrite lw0_Ktel_altsum_step. rewrite IH.
    assert (HB := qeqT_imp_qeq _ _ (lw0_Wtel_norm_bridge b q n (Datatypes.S i))).
    apply Qplus_comp; [ apply Qeq_refl | rewrite HB; cbv beta; apply Qeq_refl ].
Qed.

(* Two instances of the numerical criterion: (b,q,n)=(1,1,2). *)
Lemma lw0_Wtel_num120 :
  QeqT (lw0_Wtel_seq 1 1 2 0) (1 # 120)%Q.
Proof. vm_compute; reflexivity. Qed.

Lemma lw0_Wtel_num2016 :
  QeqT (lw0_alt 1 * lw0_Wtel_seq 1 1 2 1) (Qopp (1 # 2016)%Q).
Proof. vm_compute; reflexivity. Qed.

Print Assumptions lw0_Wtel_norm_bridge.
Print Assumptions lw0_Wtel_ratio_step.
Print Assumptions lw0_Wtel_altsum_prefix.
Print Assumptions lw0_Wtel_num120.
Print Assumptions lw0_Wtel_num2016.

(* ================= Section 6.5 final segment 3: the B-lane engine face (the F-functional IBP route) ================= *)
(* Provenance: the engine block of the B-lane F-functional IBP route; the base dependency list is below; the *)
(* baseline snapshot verification is on file (snapshot and source face byte-for-byte equal). *)
(* Insertion anchor = after the engine base block, before the main-statement archive area. The namespace lw0_pitB_ is fully isolated (zero name collisions with the A lane). *)
(* Survey conclusion: the engine-level half-finished F-IBP pieces are on file: lw0_qp_pair_ibp (the step identity, general in R S q), *)
(* the four pairing-linearity pieces (lw0_qp_pair_add_l/r, lw0_qp_pair_scalar_l/r), qpoly_eval_mul, *)
(* qpoly_deriv_mul, the F-family lw0_F_plus_deriv2 (F+F''=f, the die budget lw0_die_zero), and the sigma/gamma derivative relations *)
(* (lw0_sin_qp_deriv_eval: σ_N'=γ_N; lw0_cos_qp_deriv_eval: γ_{SN}'=-σ_N), the Real-layer wrapping and *)
(* the endpoint transports (lw0_sin_series_real_eq / lw0_cos_series_real_eq / lw0_endpoint_transport). *)
(* This block delivers the B-lane engine piece: the double IBP transfer (general f, g, q), the step piece in paired-product form, pure polynomial layer, *)
(* not touching the series tail term (the A-lane risk point is naturally bypassed). Margins (two items): (alpha) the Wb-to-pairing-integral Beta bridge *)
(* (the term-by-term identity altsum Wb m = <f_n, σ_{m+1}>, a Vandermonde-type alternating term sum); (beta) the three-term convergence assembly *)
(* (σ_M(q)→0, γ_M(q)→-1, <F,τ_M>→0; the pi premise is consumed at the Real layer via lw0_endpoint_transport; *)
(* the cos side is proof-free alongside (alpha) and lw0_Wb_altseq_cauchy). *)
(* Archived goal forms (final assembly takes whichever arrives first, same form as the A lane): the body = *)
(*   real_eq real_pi_geom (real_const (a # b)) ->                                            *)
(*   real_eq (lw0_L_of_seq (lw0_Wb a' b' n) HcW) (lw0_L_of_seq (lw0_Ktel_seq a b n) HcK); *)
(* the composite = same premises -> real_eq (lw0_L_of_seq (lw0_Wb a' b' n_sel) HcW) (real_const (lw0_K a b n_sel)) *)
(* = body + the lw0_K_leg_connect transport (conversions: a'=Qnum q, b'=Zpos (Qden q), *)
(* n_sel=lw0_n_select (10*d) k). Layer discipline: the pi premise is consumed only via lw0_sin_endpoint_transport / *)
(* lw0_cos_endpoint_transport at the Real layer; any Q-layer sin_Q(a/b)==0 form is forbidden (the irrationality of pi is the theorem). *)

(* The B-lane engine piece: the double IBP transfer. Proof = two instantiations of lw0_qp_pair_ibp (R:=f', S:=g and R:=f, S:=g'), *)
(* the common term <f', g'> eliminated by Q-ring substitution; the boundary exchange is (fg')(q)-(fg')(0)-(f'g)(q)+(f'g)(0). *)
Lemma lw0_pitB_ibp_dbl : forall (f g : qpoly) (q : Q),
  lw0_qp_pair f (qpoly_deriv_iter 2 g) q ==
  lw0_qp_pair (qpoly_deriv_iter 2 f) g q
  + (qpoly_eval (qpoly_mul f (qpoly_deriv g)) q
       - qpoly_eval (qpoly_mul f (qpoly_deriv g)) 0)
  - (qpoly_eval (qpoly_mul (qpoly_deriv f) g) q
       - qpoly_eval (qpoly_mul (qpoly_deriv f) g) 0).
Proof.
  intros f g q.
  change (qpoly_deriv_iter 2 f) with (qpoly_deriv (qpoly_deriv f)).
  change (qpoly_deriv_iter 2 g) with (qpoly_deriv (qpoly_deriv g)).
  assert (HA := lw0_qp_pair_ibp (qpoly_deriv f) g q).
  assert (HB := lw0_qp_pair_ibp f (qpoly_deriv g) q).
  rewrite <- HA. rewrite <- HB.
  ring.
Qed.

Print Assumptions lw0_pitB_ibp_dbl.

(* ---------- _tlw209 (alpha) Beta bridge block ----------
   Composition: twelve engine pieces + the bridge core lw0_pitB_bridge_aux + the main bridge
   lw0_pitB_bridge
   Source: the engine and the main bridge were verified gate-by-gate as whole pieces before being merged
   into this block
   Anchor: after Print Assumptions lw0_pitB_ibp_dbl. and before the main-statement archive area
   Statement face: lw0_pitB_bridge is in pinned form, verbatim unchanged *)

(* ===== Engine one: the ai family of left multiplication by the two-element list [0;1] ===== *)
Lemma lw0_pitB_ai_mul01 : forall g k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul (cons 0%Q (cons 1%Q nil)) g) k) x
  == x * qpoly_eval (lw0_qp_ai g (Datatypes.S k)) x.
Proof.
  intros g k x.
  change (qpoly_mul (cons 0%Q (cons 1%Q nil)) g)
    with (qpoly_add (qpoly_scalar 0%Q g) (cons 0%Q (qpoly_mul (cons 1%Q nil) g))).
  rewrite (lw0_qp_ai_add (qpoly_scalar 0%Q g) (cons 0%Q (qpoly_mul (cons 1%Q nil) g)) k x).
  rewrite (lw0_qp_ai_scalar 0%Q g k x).
  rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (cons 1%Q nil) g) k x).
  change (qpoly_mul (cons 1%Q nil) g)
    with (qpoly_add (qpoly_scalar 1%Q g) (cons 0%Q (qpoly_mul (@nil Q) g))).
  change (qpoly_mul (@nil Q) g) with (@nil Q).
  rewrite (lw0_qp_ai_add (qpoly_scalar 1%Q g) (cons 0%Q (@nil Q)) (Datatypes.S k) x).
  rewrite (lw0_qp_ai_scalar 1%Q g (Datatypes.S k) x).
  rewrite (lw0_qp_ai_zero_head_eval (@nil Q) (Datatypes.S k) x).
  change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S (Datatypes.S k))) x) with 0%Q.
  ring.
Qed.

(* ===== Engine two: re-association of multiplication at the ai layer (induction on the first list, general in B C) ===== *)
Lemma lw0_pitB_ai_mulA : forall A B C k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul (qpoly_mul A B) C) k) x
  == qpoly_eval (lw0_qp_ai (qpoly_mul A (qpoly_mul B C)) k) x.
Proof.
  induction A as [|a A IH]; intros B C k x.
  - change (qpoly_mul (@nil Q) B) with (@nil Q).
    change (qpoly_mul (@nil Q) (qpoly_mul B C)) with (@nil Q).
    reflexivity.
  - change (qpoly_mul (cons a A) B)
      with (qpoly_add (qpoly_scalar a B) (cons 0%Q (qpoly_mul A B))).
    rewrite (lw0_qp_ai_mul_add_l (qpoly_scalar a B) (cons 0%Q (qpoly_mul A B)) C k x).
    rewrite (lw0_qp_ai_mul_scalar_l a B C k x).
    change (qpoly_mul (cons 0%Q (qpoly_mul A B)) C)
      with (qpoly_add (qpoly_scalar 0%Q C) (cons 0%Q (qpoly_mul (qpoly_mul A B) C))).
    rewrite (lw0_qp_ai_add (qpoly_scalar 0%Q C) (cons 0%Q (qpoly_mul (qpoly_mul A B) C)) k x).
    rewrite (lw0_qp_ai_scalar 0%Q C k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (qpoly_mul A B) C) k x).
    change (qpoly_mul (cons a A) (qpoly_mul B C))
      with (qpoly_add (qpoly_scalar a (qpoly_mul B C))
              (cons 0%Q (qpoly_mul A (qpoly_mul B C)))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (qpoly_mul B C))
               (cons 0%Q (qpoly_mul A (qpoly_mul B C))) k x).
    rewrite (lw0_qp_ai_scalar a (qpoly_mul B C) k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul A (qpoly_mul B C)) k x).
    rewrite (IH B C (Datatypes.S k) x).
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

(* ===== Engine three: the monomial left-shift main lemma (the ai family of t^p * g) ===== *)
Lemma lw0_pitB_ai_monoL : forall p g k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul (lw0_pi_mono p) g) k) x
  == q_pow x p * qpoly_eval (lw0_qp_ai g (k + p)) x.
Proof.
  induction p as [|p IH]; intros g k x.
  - change (lw0_pi_mono 0) with (cons 1%Q nil).
    change (qpoly_mul (cons 1%Q nil) g)
      with (qpoly_add (qpoly_scalar 1%Q g) (cons 0%Q (qpoly_mul (@nil Q) g))).
    change (qpoly_mul (@nil Q) g) with (@nil Q).
    rewrite (lw0_qp_ai_add (qpoly_scalar 1%Q g) (cons 0%Q (@nil Q)) k x).
    rewrite (lw0_qp_ai_scalar 1%Q g k x).
    rewrite (lw0_qp_ai_zero_head_eval (@nil Q) k x).
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S k)) x) with 0%Q.
    change (q_pow x 0) with 1%Q.
    replace (k + 0)%nat with k by lia.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - change (lw0_pi_mono (Datatypes.S p))
      with (qpoly_mul (lw0_pi_mono p) (cons 0%Q (cons 1%Q nil))).
    rewrite (lw0_pitB_ai_mulA (lw0_pi_mono p) (cons 0%Q (cons 1%Q nil)) g k x).
    rewrite (IH (qpoly_mul (cons 0%Q (cons 1%Q nil)) g) k x).
    rewrite (lw0_pitB_ai_mul01 g (k + p)%nat x).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x p)).
    replace (k + Datatypes.S p)%nat with (Datatypes.S (k + p)) by lia.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

(* ===== Engine four: the two-element right-multiplication family (induction on the multiplied list) ===== *)
Lemma lw0_pitB_ai_pair2 : forall g a b k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul g (cons a (cons b nil))) k) x
  == a * qpoly_eval (lw0_qp_ai g k) x
     + b * (x * qpoly_eval (lw0_qp_ai g (Datatypes.S k)) x).
Proof.
  induction g as [|c g IH]; intros a b k x.
  - change (qpoly_mul (@nil Q) (cons a (cons b nil))) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai (@nil Q) k) x) with 0%Q.
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S k)) x) with 0%Q.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - change (qpoly_mul (cons c g) (cons a (cons b nil)))
      with (qpoly_add (qpoly_scalar c (cons a (cons b nil)))
              (cons 0%Q (qpoly_mul g (cons a (cons b nil))))).
    rewrite (lw0_qp_ai_add (qpoly_scalar c (cons a (cons b nil)))
               (cons 0%Q (qpoly_mul g (cons a (cons b nil)))) k x).
    rewrite (lw0_qp_ai_scalar c (cons a (cons b nil)) k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul g (cons a (cons b nil))) k x).
    rewrite (IH a b (Datatypes.S k) x).
    rewrite (lw0_qp_ai_cons_eval a (cons b nil) k x).
    rewrite (lw0_qp_ai_cons_eval b (@nil Q) (Datatypes.S k) x).
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S (Datatypes.S k))) x) with 0%Q.
    rewrite (lw0_qp_ai_cons_eval c g k x).
    rewrite (lw0_qp_ai_cons_eval c g (Datatypes.S k) x).
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

Lemma lw0_pitB_div_scale : forall a d E : Q, ~ E == 0 -> a / d == a * E / (E * d).
Proof.
  intros a d E HE.
  unfold Qdiv.
  rewrite Qinv_mult_distr.
  assert (Hm : (a * E * (Qinv E * Qinv d))%Q == ((a * (E * Qinv E)) * Qinv d)%Q) by ring.
  rewrite Hm.
  rewrite (Qmult_inv_r E HE).
  ring.
Qed.

(* ===== Engine five: the E family, the term-by-term integral closed form of (q-t)^n (the Beta kernel) ===== *)
Lemma lw0_pitB_E : forall n q k,
  qpoly_eval (lw0_qp_ai (lw0_pi_qminus_pow q n) k) q
  == q_pow q n * q_fact n * q_fact k / q_fact (n + k + 1).
Proof.
  intros n q. induction n as [|n IH]; intros k.
  - change (lw0_pi_qminus_pow q 0) with (cons 1%Q nil).
    rewrite (lw0_qp_ai_cons_eval 1%Q (@nil Q) k q).
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S k)) q) with 0%Q.
    change (q_pow q 0) with 1%Q.
    change (q_fact 0) with 1%Q.
    replace (0 + k + 1)%nat with (Datatypes.S k) by lia.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ k)).
    assert (Hk0 : ~ q_fact k == 0%Q).
    { intro Hc. apply (Qlt_not_eq 0 (q_fact k) (QltT_to_Qlt _ _ (q_fact_pos k))).
      symmetry. exact Hc. }
    assert (Hm2 : (1 * 1 * q_fact k * (Qinv (Z.of_nat (Datatypes.S k) # 1) * Qinv (q_fact k)))%Q
                  == ((1 * 1 * (q_fact k * Qinv (q_fact k))) * Qinv (Z.of_nat (Datatypes.S k) # 1))%Q) by ring.
    assert (Hbase : (1 * 1 * q_fact k / ((Z.of_nat (Datatypes.S k) # 1) * q_fact k)
                     == 1 / (Z.of_nat (Datatypes.S k) # 1))%Q).
    { unfold Qdiv. rewrite Qinv_mult_distr. rewrite Hm2.
      rewrite (Qmult_inv_r (q_fact k) Hk0). ring. }
    rewrite Hbase. unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - change (lw0_pi_qminus_pow q (Datatypes.S n))
      with (qpoly_mul (lw0_pi_qminus_pow q n) (cons q (cons (-1)%Q nil))).
    rewrite (lw0_pitB_ai_pair2 (lw0_pi_qminus_pow q n) q (-1)%Q k q).
    rewrite (IH k). rewrite (IH (Datatypes.S k)).
    change (q_pow q (Datatypes.S n)) with (q * q_pow q n)%Q.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)). rewrite (qeqT_imp_qeq _ _ (q_fact_succ k)).
    replace (n + Datatypes.S k + 1)%nat with (Datatypes.S (n + k + 1)) by lia.
    replace (Datatypes.S n + k + 1)%nat with (Datatypes.S (n + k + 1)) by lia.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + k + 1))).
    assert (Hz : (Z.of_nat (Datatypes.S (n + k + 1))
                  = (Z.of_nat (Datatypes.S n) + Z.of_nat (Datatypes.S k)))%Z).
    { lia. }
    assert (Hzq : (Z.of_nat (Datatypes.S (n + k + 1)) # 1)%Q
                  == ((Z.of_nat (Datatypes.S n) # 1) + (Z.of_nat (Datatypes.S k) # 1))%Q).
    { unfold Qeq. cbn [Qnum Qden Qplus Qmult]. rewrite Hz. lia. }
    rewrite Hzq.
    assert (HE : ~ ((Z.of_nat (Datatypes.S n) # 1) + (Z.of_nat (Datatypes.S k) # 1))%Q == 0%Q).
    { intros Hc.
      assert (H1 : Qlt 0 (Z.of_nat (Datatypes.S n) # 1))
        by (apply QltT_to_Qlt; apply lw0_q_of_nat_lt0T_S).
      assert (H2 : Qlt 0 (Z.of_nat (Datatypes.S k) # 1))
        by (apply QltT_to_Qlt; apply lw0_q_of_nat_lt0T_S).
      assert (Hs : Qlt (0 + 0)%Q ((Z.of_nat (Datatypes.S n) # 1)
                                   + (Z.of_nat (Datatypes.S k) # 1))%Q)
        by (apply Qplus_lt_compat; [exact H1 | exact H2]).
      rewrite Qplus_0_l in Hs.
      apply (Qlt_not_eq 0 ((Z.of_nat (Datatypes.S n) # 1)
                           + (Z.of_nat (Datatypes.S k) # 1))%Q Hs).
      symmetry. exact Hc. }
    rewrite (lw0_pitB_div_scale (q_pow q n * q_fact n * q_fact k)
                  (q_fact (n + k + 1))
                  ((Z.of_nat (Datatypes.S n) # 1) + (Z.of_nat (Datatypes.S k) # 1))%Q
                  HE).
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.



(* ===== Engine six: the ai family of sin_aux (pure ai-form tail shift) ===== *)
Lemma lw0_pitB_ai_sin_aux : forall j acc k x,
  qpoly_eval (lw0_qp_ai (lw0_sin_aux j acc) k) x
  == qpoly_eval (lw0_qp_ai (lw0_sin_qp j) k) x
     + q_pow x (Datatypes.S (Datatypes.S (2 * j)))
       * qpoly_eval (lw0_qp_ai acc (k + Datatypes.S (Datatypes.S (2 * j)))) x.
Proof.
  induction j as [|M IH]; intros acc k x.
  - change (lw0_sin_aux 0 acc)
      with (cons 0%Q (cons (q_pow (-1) 0 / q_fact 1)%Q acc)).
    rewrite (lw0_qp_ai_zero_head_eval (cons (q_pow (-1) 0 / q_fact 1)%Q acc) k x).
    rewrite (lw0_qp_ai_cons_eval (q_pow (-1) 0 / q_fact 1)%Q acc (Datatypes.S k) x).
    change (lw0_sin_qp 0) with (cons 0%Q (cons (q_pow (-1) 0 / q_fact 1)%Q (@nil Q))).
    rewrite (lw0_qp_ai_zero_head_eval (cons (q_pow (-1) 0 / q_fact 1)%Q (@nil Q)) k x).
    rewrite (lw0_qp_ai_cons_eval (q_pow (-1) 0 / q_fact 1)%Q (@nil Q) (Datatypes.S k) x).
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S (Datatypes.S k))) x) with 0%Q.
    change (Datatypes.S (Datatypes.S (2 * 0))) with 2%nat.
    replace (k + 2)%nat with (Datatypes.S (Datatypes.S k)) by lia.
    cbn [q_pow].
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - set (c := (q_pow (-1) (Datatypes.S M)
               / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%Q).
    change (lw0_sin_aux (Datatypes.S M) acc) with (lw0_sin_aux M (cons 0%Q (cons c acc))).
    change (lw0_sin_qp (Datatypes.S M)) with (lw0_sin_aux M (cons 0%Q (cons c (@nil Q)))).
    rewrite (IH (cons 0%Q (cons c acc)) k x).
    rewrite (IH (cons 0%Q (cons c (@nil Q))) k x).
    rewrite (lw0_qp_ai_zero_head_eval (cons c acc)
               (k + Datatypes.S (Datatypes.S (2 * M))) x).
    rewrite (lw0_qp_ai_zero_head_eval (cons c (@nil Q))
               (k + Datatypes.S (Datatypes.S (2 * M))) x).
    rewrite (lw0_qp_ai_cons_eval c acc
               (Datatypes.S (k + Datatypes.S (Datatypes.S (2 * M)))) x).
    rewrite (lw0_qp_ai_cons_eval c (@nil Q)
               (Datatypes.S (k + Datatypes.S (Datatypes.S (2 * M)))) x).
    change (qpoly_eval (lw0_qp_ai (@nil Q)
              (Datatypes.S (Datatypes.S (k + Datatypes.S (Datatypes.S (2 * M)))))) x)
      with 0%Q.
    replace (Datatypes.S (Datatypes.S (2 * Datatypes.S M)))
      with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))) by lia.
    replace (k + Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))%nat
      with (Datatypes.S (Datatypes.S (k + Datatypes.S (Datatypes.S (2 * M))))) by lia.
    change (q_pow x (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * M))))))
      with (x * (x * q_pow x (Datatypes.S (Datatypes.S (2 * M))))%Q)%Q.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

(* ===== Engine seven: the pairing-product-side sin_aux family (F general form, induction on the F list) ===== *)
Lemma lw0_pitB_ai_mul_sin_aux : forall F j acc k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul F (lw0_sin_aux j acc)) k) x
  == qpoly_eval (lw0_qp_ai (qpoly_mul F (lw0_sin_qp j)) k) x
     + q_pow x (Datatypes.S (Datatypes.S (2 * j)))
       * qpoly_eval (lw0_qp_ai (qpoly_mul F acc)
                              (k + Datatypes.S (Datatypes.S (2 * j)))) x.
Proof.
  induction F as [|a F IH]; intros j acc k x.
  - change (qpoly_mul (@nil Q) (lw0_sin_aux j acc)) with (@nil Q).
    change (qpoly_mul (@nil Q) (lw0_sin_qp j)) with (@nil Q).
    change (qpoly_mul (@nil Q) acc) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai (@nil Q) k) x) with 0%Q.
    change (qpoly_eval (lw0_qp_ai (@nil Q) (k + Datatypes.S (Datatypes.S (2 * j)))) x)
      with 0%Q.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - change (qpoly_mul (cons a F) (lw0_sin_aux j acc))
      with (qpoly_add (qpoly_scalar a (lw0_sin_aux j acc))
              (cons 0%Q (qpoly_mul F (lw0_sin_aux j acc)))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (lw0_sin_aux j acc))
               (cons 0%Q (qpoly_mul F (lw0_sin_aux j acc))) k x).
    rewrite (lw0_qp_ai_scalar a (lw0_sin_aux j acc) k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul F (lw0_sin_aux j acc)) k x).
    rewrite (lw0_pitB_ai_sin_aux j acc k x).
    rewrite (IH j acc (Datatypes.S k) x).
    change (qpoly_mul (cons a F) (lw0_sin_qp j))
      with (qpoly_add (qpoly_scalar a (lw0_sin_qp j))
              (cons 0%Q (qpoly_mul F (lw0_sin_qp j)))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (lw0_sin_qp j))
               (cons 0%Q (qpoly_mul F (lw0_sin_qp j))) k x).
    rewrite (lw0_qp_ai_scalar a (lw0_sin_qp j) k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul F (lw0_sin_qp j)) k x).
    change (qpoly_mul (cons a F) acc)
      with (qpoly_add (qpoly_scalar a acc) (cons 0%Q (qpoly_mul F acc))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a acc) (cons 0%Q (qpoly_mul F acc))
               (k + Datatypes.S (Datatypes.S (2 * j))) x).
    rewrite (lw0_qp_ai_scalar a acc (k + Datatypes.S (Datatypes.S (2 * j))) x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul F acc)
               (k + Datatypes.S (Datatypes.S (2 * j))) x).
    replace (Datatypes.S (k + Datatypes.S (Datatypes.S (2 * j))))%nat
      with (Datatypes.S k + Datatypes.S (Datatypes.S (2 * j)))%nat by lia.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

(* ===== Engine eight: stripping a leading zero coefficient on the right ===== *)
Lemma lw0_pitB_ai_mul_cons0 : forall F w k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul F (cons 0%Q w)) k) x
  == x * qpoly_eval (lw0_qp_ai (qpoly_mul F w) (Datatypes.S k)) x.
Proof.
  induction F as [|a F IH]; intros w k x.
  - change (qpoly_mul (@nil Q) (cons 0%Q w)) with (@nil Q).
    change (qpoly_mul (@nil Q) w) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai (@nil Q) k) x) with 0%Q.
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S k)) x) with 0%Q.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - change (qpoly_mul (cons a F) (cons 0%Q w))
      with (qpoly_add (qpoly_scalar a (cons 0%Q w))
              (cons 0%Q (qpoly_mul F (cons 0%Q w)))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (cons 0%Q w))
               (cons 0%Q (qpoly_mul F (cons 0%Q w))) k x).
    rewrite (lw0_qp_ai_scalar a (cons 0%Q w) k x).
    rewrite (lw0_qp_ai_zero_head_eval w k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul F (cons 0%Q w)) k x).
    rewrite (IH w (Datatypes.S k) x).
    change (qpoly_mul (cons a F) w)
      with (qpoly_add (qpoly_scalar a w) (cons 0%Q (qpoly_mul F w))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a w) (cons 0%Q (qpoly_mul F w))
               (Datatypes.S k) x).
    rewrite (lw0_qp_ai_scalar a w (Datatypes.S k) x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul F w) (Datatypes.S k) x).
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

(* ===== Engine nine: stripping a constant head on the right ===== *)
Lemma lw0_pitB_ai_mul_cons1 : forall F c k x,
  qpoly_eval (lw0_qp_ai (qpoly_mul F (cons c%Q (@nil Q))) k) x
  == c * qpoly_eval (lw0_qp_ai F k) x.
Proof.
  induction F as [|a F IH]; intros c k x.
  - change (qpoly_mul (@nil Q) (cons c%Q (@nil Q))) with (@nil Q).
    change (qpoly_eval (lw0_qp_ai (@nil Q) k) x) with 0%Q.
    change (qpoly_eval (lw0_qp_ai (@nil Q) k) x) with 0%Q.
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
  - change (qpoly_mul (cons a F) (cons c%Q (@nil Q)))
      with (qpoly_add (qpoly_scalar a (cons c%Q (@nil Q)))
              (cons 0%Q (qpoly_mul F (cons c%Q (@nil Q))))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a (cons c%Q (@nil Q)))
               (cons 0%Q (qpoly_mul F (cons c%Q (@nil Q)))) k x).
    rewrite (lw0_qp_ai_scalar a (cons c%Q (@nil Q)) k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul F (cons c%Q (@nil Q))) k x).
    rewrite (IH c (Datatypes.S k) x).
    rewrite (lw0_qp_ai_cons_eval c (@nil Q) k x).
    change (qpoly_eval (lw0_qp_ai (@nil Q) (Datatypes.S k)) x) with 0%Q.
    rewrite (lw0_qp_ai_cons_eval a F k x).
    unfold Qdiv. rewrite ?Qinv_mult_distr. ring.
Qed.

(* ===== Engine ten: one altsum step (the tail term sign = (-1)^m) ===== *)
Lemma lw0_pitB_acc_S : forall sg f k m,
  altsum_acc sg f k (Datatypes.S m)
  == altsum_acc sg f k m
     + (if sg then q_pow (-1) m else Qopp (q_pow (-1) m)) * f (k + m)%nat.
Proof.
  intros sg f k m. revert sg k.
  induction m as [|m IH]; intros sg k.
  - cbn [altsum_acc].
    replace (k + 0)%nat with k by lia.
    destruct sg; cbn [q_pow]; ring.
  - assert (Hstep : forall (sg0 : bool) (j n : nat),
        altsum_acc sg0 f j (Datatypes.S n)
        == (if sg0 then f j else Qopp (f j))
           + altsum_acc (negb sg0) f (Datatypes.S j) n)
      by (intros sg0 j n; destruct sg0; reflexivity).
    rewrite (Hstep sg k (Datatypes.S m)).
    rewrite (Hstep sg k m).
    rewrite (IH (negb sg) (Datatypes.S k)).
    replace (Datatypes.S k + m)%nat with (k + Datatypes.S m)%nat by lia.
    change (q_pow (-1) (Datatypes.S m)) with ((-1) * q_pow (-1) m)%Q.
    destruct sg; cbn [negb]; ring.
Qed.

Lemma lw0_pitB_altsum_S : forall W m,
  altsum W (Datatypes.S m) == altsum W m + q_pow (-1) m * W m.
Proof.
  intros W m. unfold altsum.
  rewrite (lw0_pitB_acc_S true W 0 m).
  replace (0 + m)%nat with m by lia.
  reflexivity.
Qed.

(* ===== Engine eleven: the additive split of q_pow (for aligning power atoms) ===== *)
Lemma lw0_pitB_q_pow_add : forall (x : Q) (a b : nat),
  q_pow x (a + b)%nat == q_pow x a * q_pow x b.
Proof.
  intros x a b. induction a as [|a IH].
  - replace (0 + b)%nat with b by lia.
    cbn [q_pow]. ring.
  - replace (Datatypes.S a + b)%nat with (Datatypes.S (a + b)) by lia.
    cbn [q_pow]. rewrite IH. ring.
Qed.

(* ===== Engine twelve: cancellation of a nonzero Qeq factor ===== *)
Lemma lw0_pitB_Qeq_cancel_l : forall (z X Y : Q),
  ~ z == 0 -> z * X == z * Y -> X == Y.
Proof.
  intros z X Y Hz H.
  assert (Hs : (Qinv z * (z * X))%Q == (Qinv z * (z * Y))%Q)
    by (rewrite H; reflexivity).
  assert (Hm : (Qinv z * (z * X))%Q == ((z * Qinv z) * X)%Q) by ring.
  assert (Hm2 : (Qinv z * (z * Y))%Q == ((z * Qinv z) * Y)%Q) by ring.
  rewrite Hm in Hs. rewrite Hm2 in Hs.
  rewrite (Qmult_inv_r z Hz) in Hs.
  rewrite (Qmult_1_l X) in Hs. rewrite (Qmult_1_l Y) in Hs.
  exact Hs.
Qed.

(* ===== The bridge core (division-free form, induction on m) =====
   N²·altsum(S m) == b^n·q·q^n·A_m, where A_m = eval(ai(qmp^n · sin_qp m) n) q. *)
Lemma lw0_pitB_bridge_aux : forall (n : nat) (b q : Q) (m : nat),
  q_fact n * (q_fact n * altsum (lw0_Wb b q n) (Datatypes.S m))
  == q_pow b n * (q * (q_pow q n
       * qpoly_eval (lw0_qp_ai (qpoly_mul (lw0_pi_qminus_pow q n) (lw0_sin_qp m)) n) q)).
Proof.
  intros n b q. induction m as [|m IH].
  - unfold altsum. cbn [altsum_acc].
    change (lw0_sin_qp 0) with (cons 0%Q (cons (q_pow (-1) 0 / q_fact 1)%Q (@nil Q))).
    rewrite (lw0_pitB_ai_mul_cons0 (lw0_pi_qminus_pow q n)
               (cons (q_pow (-1) 0 / q_fact 1)%Q (@nil Q)) n q).
    rewrite (lw0_pitB_ai_mul_cons1 (lw0_pi_qminus_pow q n)
               (q_pow (-1) 0 / q_fact 1)%Q (Datatypes.S n) q).
    rewrite (lw0_pitB_E n q (Datatypes.S n)).
    unfold lw0_Wb.
    replace (n + 2 * 0 + 1)%nat with (Datatypes.S n) by lia.
    replace (n + Datatypes.S n + 1)%nat with (2 * n + 2 * 0 + 2)%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)).
    replace (2 * 0 + 1)%nat with 1%nat by lia.
    change (q_fact 1) with ((Z.of_nat 1 # 1) * q_fact 0)%Q.
    change (q_fact 0) with 1%Q.
    change (q_pow (-1) 0) with 1%Q.
    replace (2 * n + 2 * 0 + 2)%nat with (Datatypes.S n + Datatypes.S n)%nat by lia.
    rewrite (lw0_pitB_q_pow_add q (Datatypes.S n) (Datatypes.S n)).
    rewrite (lw0_q_pow_S q n).
    unfold Qdiv. rewrite ?Qinv_mult_distr.
    assert (Hn0 : ~ q_fact n == 0%Q).
    { intro Hc. apply (Qlt_not_eq 0 (q_fact n) (QltT_to_Qlt _ _ (q_fact_pos n))).
      symmetry. exact Hc. }
    assert (Hc1 : (q_pow b n * (q * q_pow q n * (q * q_pow q n)) *
                    ((Z.of_nat (S n) # 1) * q_fact n) *
                    (/ q_fact n * (/ (Z.of_nat 1 # 1) * / 1)
                       * / q_fact (S n + S n)))%Q
                  == (q_pow b n * (q * q_pow q n * (q * q_pow q n)) *
                      (Z.of_nat (S n) # 1) * (q_fact n * / q_fact n)
                      * (/ (Z.of_nat 1 # 1) * / 1) * / q_fact (S n + S n))%Q)
      by ring.
    rewrite Hc1. rewrite (Qmult_inv_r (q_fact n) Hn0).
    ring.
  - rewrite (lw0_pitB_altsum_S (lw0_Wb b q n) (Datatypes.S m)).
    assert (Hsp : (q_fact n * (q_fact n
                    * (altsum (lw0_Wb b q n) (Datatypes.S m)
                       + q_pow (-1) (Datatypes.S m) * lw0_Wb b q n (Datatypes.S m))))%Q
                  == (q_fact n * (q_fact n * altsum (lw0_Wb b q n) (Datatypes.S m))
                      + q_fact n * (q_fact n * (q_pow (-1) (Datatypes.S m) * lw0_Wb b q n (Datatypes.S m))))%Q)
      by ring.
    rewrite Hsp. rewrite IH.
    change (lw0_sin_qp (Datatypes.S m))
      with (lw0_sin_aux m (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S m)
                      / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * m)))))%Q
                 (@nil Q)))).
    rewrite (lw0_pitB_ai_mul_sin_aux (lw0_pi_qminus_pow q n) m
               (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S m)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * m)))))%Q
                     (@nil Q))) n q).
    replace (n + Datatypes.S (Datatypes.S (2 * m)))%nat with (n + 2 * m + 2)%nat by lia.
    rewrite (lw0_pitB_ai_mul_cons0 (lw0_pi_qminus_pow q n)
               (cons (q_pow (-1) (Datatypes.S m)
                       / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * m)))))%Q
                  (@nil Q)) (n + 2 * m + 2)%nat q).
    rewrite (lw0_pitB_ai_mul_cons1 (lw0_pi_qminus_pow q n)
               (q_pow (-1) (Datatypes.S m)
                / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * m)))))%Q
               (Datatypes.S (n + 2 * m + 2)) q).
    rewrite (lw0_pitB_E n q (Datatypes.S (n + 2 * m + 2))).
    replace (n + Datatypes.S (n + 2 * m + 2) + 1)%nat
      with (2 * n + 2 * Datatypes.S m + 2)%nat by lia.
    unfold lw0_Wb.
    replace (2 * Datatypes.S m + 1)%nat
      with (Datatypes.S (Datatypes.S (Datatypes.S (2 * m))))%nat by lia.
    replace (n + 2 * Datatypes.S m + 1)%nat
      with (Datatypes.S (n + 2 * m + 2))%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + 2 * m + 2))).
    replace (2 * n + 2 * Datatypes.S m + 2)%nat
      with (Datatypes.S n + (n + Datatypes.S (Datatypes.S (Datatypes.S (2 * m)))))%nat by lia.
    rewrite (lw0_pitB_q_pow_add q (Datatypes.S n)
               (n + Datatypes.S (Datatypes.S (Datatypes.S (2 * m))))).
    rewrite (lw0_pitB_q_pow_add q n
               (Datatypes.S (Datatypes.S (Datatypes.S (2 * m))))).
    change (q_pow q (Datatypes.S (Datatypes.S (Datatypes.S (2 * m)))))
      with (q * q_pow q (Datatypes.S (Datatypes.S (2 * m))))%Q.
    rewrite (lw0_q_pow_S q n).
    unfold Qdiv. rewrite ?Qinv_mult_distr.
    assert (Hn0 : ~ q_fact n == 0%Q).
    { intro Hc. apply (Qlt_not_eq 0 (q_fact n) (QltT_to_Qlt _ _ (q_fact_pos n))).
      symmetry. exact Hc. }
    assert (Hc1 : (q_fact n *
                    (q_fact n *
                     (q_pow (-1) (S m) *
                      (q_pow b n * (q * q_pow q n * (q_pow q n * (q * q_pow q (S (S (2 * m)))))) *
                       ((Z.of_nat (S (n + 2 * m + 2)) # 1) * q_fact (n + 2 * m + 2)) *
                       (/ q_fact n * / q_fact (S (S (S (2 * m)))) *
                        / q_fact (S n + (n + S (S (S (2 * m))))))))))%Q
                  == (q_fact n *
                      (q_pow (-1) (S m) *
                       (q_pow b n * (q * q_pow q n * (q_pow q n * (q * q_pow q (S (S (2 * m)))))) *
                        (Z.of_nat (S (n + 2 * m + 2)) # 1) * q_fact (n + 2 * m + 2) *
                        (q_fact n * / q_fact n) * / q_fact (S (S (S (2 * m)))) *
                        / q_fact (S n + (n + S (S (S (2 * m))))))))%Q)
      by ring.
    rewrite Hc1. rewrite (Qmult_inv_r (q_fact n) Hn0).
    ring.
Qed.

(* ===== The main bridge (the statement face is in pinned form; do not modify) ===== *)
Lemma lw0_pitB_bridge : forall (m : nat) (b q : Q) (n : nat),
  altsum (lw0_Wb b q n) (Datatypes.S m)
  == 1 / q_fact n * lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q.
Proof.
  intros m b q n.
  assert (Hn0 : ~ q_fact n == 0%Q).
  { intro Hc. apply (Qlt_not_eq 0 (q_fact n) (QltT_to_Qlt _ _ (q_fact_pos n))).
    symmetry. exact Hc. }
  unfold lw0_niven_f.
  rewrite (lw0_qp_pair_scalar_l (q_pow b n / q_fact n)
             (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n)) (lw0_sin_qp m) q).
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval
            (cons 0
               (lw0_qp_ai
                  (qpoly_mul
                     (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n)) (lw0_sin_qp m)) 0)) q)
    with (0 + q * qpoly_eval
            (lw0_qp_ai
               (qpoly_mul
                  (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n)) (lw0_sin_qp m)) 0) q).
  rewrite (lw0_pitB_ai_mulA (lw0_pi_mono n) (lw0_pi_qminus_pow q n) (lw0_sin_qp m) 0 q).
  rewrite (lw0_pitB_ai_monoL n (qpoly_mul (lw0_pi_qminus_pow q n) (lw0_sin_qp m)) 0 q).
  replace (0 + n)%nat with n by lia.
  assert (Haux := lw0_pitB_bridge_aux n b q m).
  assert (Hpack : (q_fact n * (q_fact n
                   * (1 / q_fact n
                      * (q_pow b n / q_fact n
                         * (0 + q * (q_pow q n
                              * qpoly_eval (lw0_qp_ai (qpoly_mul (lw0_pi_qminus_pow q n)
                                             (lw0_sin_qp m)) n) q))))))%Q
                  == (q_pow b n * (q * (q_pow q n
                       * qpoly_eval (lw0_qp_ai (qpoly_mul (lw0_pi_qminus_pow q n)
                                      (lw0_sin_qp m)) n) q)))%Q).
  { unfold Qdiv.
    assert (Hm : (q_fact n * (q_fact n
                  * (1 * Qinv (q_fact n)
                     * (q_pow b n * Qinv (q_fact n)
                        * (0 + q * (q_pow q n
                             * qpoly_eval (lw0_qp_ai (qpoly_mul (lw0_pi_qminus_pow q n)
                                            (lw0_sin_qp m)) n) q))))))%Q
                 == (q_fact n * Qinv (q_fact n)
                     * (q_fact n * Qinv (q_fact n)
                        * (q_pow b n * (q * (q_pow q n
                             * qpoly_eval (lw0_qp_ai (qpoly_mul (lw0_pi_qminus_pow q n)
                                            (lw0_sin_qp m)) n) q)))))%Q) by ring.
    rewrite Hm.
    assert (Hz1 : (q_fact n * / q_fact n)%Q == 1%Q)
      by exact (Qmult_inv_r (q_fact n) Hn0).
    rewrite Hz1. rewrite ?Qmult_1_l. reflexivity. }
  rewrite <- Hpack in Haux.
  apply (lw0_pitB_Qeq_cancel_l (q_fact n) _ _ Hn0).
  apply (lw0_pitB_Qeq_cancel_l (q_fact n) _ _ Hn0).
  exact Haux.
Qed.


(* ---------- _tlw245 (beta) Beta block (the proved final version) ----------
   Provenance: the proved final version of the beta block (pwi transcription + the 35 anchors of the
   block).
   Base: attn/_tlw282_working.v (segment 2's dc2ecc8f + the w0_lt1 live body + 157), md5
   02910c6f88313ecd8ee202b393dc2231 (7,326 lines).
   Insertion anchor: the same seam after Print Assumptions lw0_pitB_ibp_dbl. (L6550) and before the
   main-statement archive banner (L7101) (the new 282 coordinate table); namespace isolation = every beta
   name carries the full prefix; lw0_qp_pair had collided with the same-named piece of the segment-2 base
   (L2896); ruling (a) dedup: delete the in-block copy (the original block L1530-1532) and redirect the
   in-block use face and the PA anchor to the segment-2 supply (qpoly is the QPoly notation alias of the
   same source, pinned by the three proofs at 282 base L48/L695); after the dedup the declaration of that
   name in the whole file is unique, a genuine zero conflict.
   Idempotence-guard dependency: the GUARD_MARK string (_tlw245 (beta) Beta block) must appear verbatim in
   this block's header comment. *)

(* ================= Section 6.6 final segment 4: the B-lane three-term convergence prerequisite face ================= *)
(* Obstruction record: the Hznat residual of geomscale was cleared via the stdlib Qround *)
(* Qceiling_resp_le (monotonicity of Qceiling) + Qceiling_Z; the four corresponding gamma pieces and *)
(* the pwi pairing-tail engine are supplemented in this block. The red-line and recipe pitfall records are on file. *)
(* Provenance: the B-lane three-term convergence prerequisite block; the base = the engine block as a whole, *)
(* the baseline snapshot verification is on file (snapshot and source face byte-for-byte equal). *)
(* Insertion anchor = after the engine block, before the main-statement archive area. The namespace lw0_pitB_conv_ is fully isolated *)
(* (zero collisions with the other lw0_pitB_* names of the (alpha) bridge face or with the engine piece lw0_pitB_ibp_dbl). *)
(* Mission: the prerequisites of the three-term convergence assembly, the Real-layer limit lemmas of the sigma/gamma truncation objects themselves, decoupled from the exact wording of (alpha): *)
(*   (1) sigma_M → sin divergence control: pointwise factorial domination of the sin truncation tail plus an eps vanishing witness (the sigT face, after *)
(*         the lw0_Wb_vanish form); (2) gamma_M direction control: the same-type body on the cos side (the endpoint -1 splice is left to *)
(*         (beta), the main assembly, consumed at the Real layer via lw0_cos_endpoint_transport); (3) the pairing tail → 0: *)
(*         the pwi weight engine + factorial-domination upper bound + eps witness for the <f, g_M>_q-type pairing tail (the τ_M weight obligation form *)
(*         is pinned: QleT' (pwi τ_M 0 c) (Wg * t_M), and (beta) instantiates accordingly). *)
(* Layer discipline: none of the three carries a pi premise (pure convergence analysis, always true); the pi premise is consumed only via lw0_sin/cos_endpoint_transport *)
(* at the Real layer; any Q-layer sin_Q(a/b)==0 form is forbidden. Statement-face self-determination has been exercised: the base sigma/gamma stand-in layer *)
(* (lw0_sin_qp/lw0_cos_qp + sin_partial/cos_partial/sin_term/cos_term) is verified on file, zero new stand-ins. *)
(* Numerical pre-check first (vm_compute, anchor q=1): sin_partial 14 1 ≈ 0.8414709848, *)
(* cos_partial 14 1 ≈ 0.5403023059; the tail difference |σ14−σM|(1) measured compressed for M=0..5, all within *)
(* 2/(2M+1)!; the cos side passes by the same construction; <f_2, σ14−σM>_1 measured within 60/(2M+1)! for all *)
(* (_tlw193_scratch.v, nineteen assertions green in one shot; the record is _tlw193_scratch_numbers.log). *)
(* One-minute kill record of a false proposition: "σ_M(1)→0" is false (the true limit is sin 1), restated in the Cauchy-tail form; *)
(* "γ_M→−1 without premises" is false (γ_M(1)→cos 1); the body takes cos convergence and the -1 splice is left to (beta). *)
(* Recipe red line (a measured pitfall): rewrite is forbidden on QleT' goals (delta expansion eats the match); always *)
(* rewrite on Qeq goals / rewrite on Qle goals (the library precedent form) / qeq_leT' + eq_rect term-level transfer. *)
(* The red line as before: when a Qeq-rewrite cannot penetrate an Id wrapper, use eq-rewrite or exact at the term level; %Q/%nat/Datatypes.S; *)
(* Qabs true = Z.abs and Qmax = gmax Qcompare. No admitted-literal placeholders. *)

(* ---------- Small-piece face: the power yardstick and the geometric yardstick ---------- *)

Lemma lw0_pitB_conv_lw0_succ : forall n : nat,
  QeqT (lw0_q_of_nat (Datatypes.S n)) (1 + lw0_q_of_nat n)%Q.
Proof.
  intro n. apply qeq_imp_qeqT. unfold lw0_q_of_nat.
  assert (Ez : Z.of_nat (Datatypes.S n) = (1 + Z.of_nat n)%Z).
  { change (Datatypes.S n) with (1 + n)%nat. rewrite Nat2Z.inj_add. reflexivity. }
  rewrite Ez. apply lw0_Qmake_succ.
Qed.

Lemma lw0_pitB_conv_mult_le_l : forall (p n m : Q),
  QleT' n m -> QleT' 0 p -> QleT' (p * n) (p * m).
Proof.
  intros p n m Hn H0. apply Qle_to_QleT'.
  assert (E : (p * n)%Q == (n * p)%Q) by ring.
  assert (E2 : (p * m)%Q == (m * p)%Q) by ring.
  rewrite E, E2. apply Qmult_le_compat_r;
    [ exact (QleT'_to_Qle _ _ Hn) | exact (QleT'_to_Qle _ _ H0) ].
Qed.

Lemma lw0_pitB_conv_pow2_ge : forall L : nat,
  QleT' (lw0_q_of_nat (Datatypes.S L)) (q_pow (2#1) L).
Proof.
  intro L. induction L as [| L IH].
  - change (q_pow (2#1) 0) with 1%Q.
    change (lw0_q_of_nat 1) with (1#1)%Q.
    apply qleT'_refl.
  - apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S L)))
                       (1 + lw0_q_of_nat (Datatypes.S L))%Q
                       (q_pow (2#1) (Datatypes.S L))).
    + apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (Datatypes.S L)))
                      (1 + lw0_q_of_nat (Datatypes.S L))%Q).
      exact (lw0_pitB_conv_lw0_succ (Datatypes.S L)).
    + apply Qle_to_QleT'.
      apply (Qle_trans (1 + lw0_q_of_nat (Datatypes.S L))%Q
                       (q_pow (2#1) L + q_pow (2#1) L)%Q
                       (q_pow (2#1) (Datatypes.S L))).
      * apply (Qle_trans (1 + lw0_q_of_nat (Datatypes.S L))%Q
                         (lw0_q_of_nat (Datatypes.S L) + q_pow (2#1) L)%Q _).
        -- apply Qplus_le_compat.
           ** exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one L)).
           ** exact (QleT'_to_Qle _ _ IH).
        -- apply Qplus_le_compat.
           ** exact (QleT'_to_Qle _ _ IH).
           ** apply Qle_refl.
      * change (q_pow (2#1) (Datatypes.S L)) with ((2#1) * q_pow (2#1) L)%Q.
        assert (Ec22 : QeqT (2#1)%Q (1%Q + 1%Q))
          by (unfold QeqT; cbn; reflexivity).
        rewrite (qeqT_imp_qeq _ _ Ec22).
        rewrite (Qmult_plus_distr_l 1%Q 1%Q (q_pow (2#1) L)).
        rewrite (Qmult_1_l (q_pow (2#1) L)).
        apply Qle_refl.
Qed.

Lemma lw0_pitB_conv_half_le1 : forall L : nat, QleT' (q_pow (1#2) L) 1%Q.
Proof.
  intro L. induction L as [| L IH].
  - change (q_pow (1#2) 0) with 1%Q. apply qleT'_refl.
  - apply (qleT'_trans (q_pow (1#2) (Datatypes.S L)) ((1#2) * 1%Q) 1%Q).
    + change (q_pow (1#2) (Datatypes.S L)) with ((1#2) * q_pow (1#2) L)%Q.
      apply (lw0_pitB_conv_mult_le_l (1#2) (q_pow (1#2) L) 1%Q).
      * exact IH.
      * unfold QleT'. reflexivity.
    + unfold QleT'. reflexivity.
Qed.

Lemma lw0_pitB_conv_half_mono : forall a b : nat, (b <= a)%nat ->
  QleT' (q_pow (1#2) a) (q_pow (1#2) b).
Proof.
  intros a b Hba.
  assert (E1 : a%nat = (b + (a - b))%nat).
  { rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hba. }
  assert (Eadd : q_pow (1#2) (b + (a - b))%nat
                 == q_pow (1#2) b * q_pow (1#2) (a - b)) by apply lw0_q_pow_add.
  apply (eq_rect (b + (a - b))%nat (fun n0 : nat => QleT' (q_pow (1#2) n0) (q_pow (1#2) b))).
  - apply (qleT'_trans (q_pow (1#2) (b + (a - b))%nat)
                       (q_pow (1#2) (a - b) * q_pow (1#2) b)
                       (q_pow (1#2) b)).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite Eadd. ring.
    + apply Qle_to_QleT'.
      apply (Qle_trans (q_pow (1#2) (a - b) * q_pow (1#2) b)
                       (1%Q * q_pow (1#2) b) (q_pow (1#2) b)).
      * assert (H02T : QleT' 0 (1#2)%Q) by (unfold QleT'; reflexivity).
        apply (Qmult_le_compat_r (q_pow (1#2) (a - b)) 1%Q (q_pow (1#2) b));
          [ exact (QleT'_to_Qle _ _ (lw0_pitB_conv_half_le1 (a - b)))
          | exact (QleT'_to_Qle _ _ (q_pow_nonneg (1 # 2) b H02T)) ].
      * assert (E1l : (1%Q * q_pow (1#2) b)%Q == (q_pow (1#2) b)%Q) by ring.
        rewrite E1l. apply Qle_refl.
  - exact (eq_sym E1).
Qed.

(* Generalized factorial domination (the pi-free version of the lw0_pi_bound_dominated_odd type). *)
Lemma lw0_pitB_conv_pow_fact_domin : forall (k0 k : nat) (c : Q),
  QleT' 1 c ->
  QleT' (q_pow c k0) (q_fact k0) ->
  QleT' c (lw0_q_of_nat (Datatypes.S k0)) ->
  QleT' (q_pow c (k0 + 2 * k)%nat) (q_fact (k0 + 2 * k)%nat).
Proof.
  intros k0 k c H1 Hbase Hc.
  induction k as [| k IH].
  - assert (E0 : (k0 + 2 * 0)%nat = k0) by apply Nat.add_0_r.
    exact (eq_rect_r (fun n0 : nat => QleT' (q_pow c n0) (q_fact n0)) Hbase E0).
  - assert (E1 : (k0 + 2 * Datatypes.S k)%nat
                 = Datatypes.S (Datatypes.S (k0 + 2 * k))%nat)
      by (rewrite Nat.mul_succ_r, Nat.add_assoc;
          rewrite Nat.add_succ_r, Nat.add_succ_r, Nat.add_0_r; reflexivity).
    assert (Hgoal : QleT' (q_pow c (Datatypes.S (Datatypes.S (k0 + 2 * k))%nat))
                          (q_fact (Datatypes.S (Datatypes.S (k0 + 2 * k))%nat))).
    { apply (lw0_q_pow_fact_step2 c (k0 + 2 * k)%nat).
      - exact H1.
      - assert (E2 : (Datatypes.S k0 + 2 * k)%nat = (Datatypes.S (k0 + 2 * k))%nat) by lia.
        apply (qleT'_trans c (lw0_q_of_nat (Datatypes.S k0))
                           (lw0_q_of_nat (Datatypes.S (k0 + 2 * k))%nat)).
        + exact Hc.
        + exact (eq_rect (Datatypes.S k0 + 2 * k)%nat
                    (fun n0 : nat => QleT' (lw0_q_of_nat (Datatypes.S k0))
                                           (lw0_q_of_nat n0))
                    (lw0_q_of_nat_le_add (Datatypes.S k0) (2 * k)%nat)
                    (Datatypes.S (k0 + 2 * k))%nat E2).
      - exact IH. }
    exact (eq_rect_r (fun n0 : nat => QleT' (q_pow c n0) (q_fact n0)) Hgoal E1).
Qed.

(* The geometric vanishing yardstick: for 0 <= B and 0 < eps there is L with B <= 2^L·eps. *)
Lemma lw0_pitB_conv_div_mul_cancel : forall (a eps : Q),
  QltT 0 eps -> QeqT (a / eps * eps) a.
Proof.
  intros a eps Heps. apply qeq_imp_qeqT.
  assert (Hne : eps == 0%Q -> False)
    by (intro Hneq; exact (match qltT_not_eq_zero eps Heps (qeq_imp_qeqT _ _ Hneq) with end)).
  unfold Qdiv.
  transitivity (a * (eps * / eps))%Q.
  - rewrite <- (Qmult_assoc a%Q (/ eps)%Q eps%Q).
    apply (Qmult_comp a%Q a%Q (Qeq_refl a%Q)).
    apply Qmult_comm.
  - rewrite (Qmult_inv_r eps Hne). apply (Qmult_1_r a%Q).
Qed.

Lemma lw0_pitB_conv_geomscale : forall (B eps : Q),
  QleT' 0 B -> QltT 0 eps ->
  sigT (fun L : nat => QleT' B (q_pow (2#1) L * eps)).
Proof.
  intros B eps HB Heps.
  assert (HBe : Qle 0 (B / eps)).
  { apply Qmult_le_0_compat;
      [ exact (QleT'_to_Qle _ _ HB)
      | apply Qinv_le_0_compat; apply Qlt_le_weak; apply QltT_to_Qlt; exact Heps ]. }
  assert (Hznat : (0 <= Z.succ (Qceiling (B / eps)))%Z).
  { assert (Hz0 : Qceiling 0%Q = 0%Z) by reflexivity.
    pose proof (Qceiling_resp_le 0%Q (B / eps) HBe) as Hm.
    rewrite Hz0 in Hm. apply Z.le_le_succ_r. exact Hm. }
  assert (HL2 : QleT' ((Qceiling (B / eps) + 1)#1)
                      (lw0_q_of_nat (Z.to_nat (Z.succ (Qceiling (B / eps)))))).
  { unfold lw0_q_of_nat.
    assert (EZ : Z.of_nat (Z.to_nat (Z.succ (Qceiling (B / eps))))
                 = (Qceiling (B / eps) + 1)%Z).
    { rewrite Z2Nat.id by exact Hznat. symmetry. apply Z.add_1_r. }
    apply (qeq_leT' ((Qceiling (B / eps) + 1)#1)
                    ((Z.of_nat (Z.to_nat (Z.succ (Qceiling (B / eps)))))#1)).
    apply qeq_imp_qeqT.
    rewrite EZ. apply Qeq_refl. }
  exists (Z.to_nat (Z.succ (Qceiling (B / eps)))).
  assert (Hceil : Qle (B / eps) ((Qceiling (B / eps))#1)) by apply Qle_ceiling.
  apply (qleT'_trans B (B / eps * eps)
                     (q_pow (2#1) (Z.to_nat (Z.succ (Qceiling (B / eps)))) * eps)).
  - apply Qle_to_QleT'.
    rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_div_mul_cancel B eps Heps)).
    apply Qle_refl.
  - apply (qleT'_trans (B / eps * eps) (((Qceiling (B / eps))#1) * eps)
                       (q_pow (2#1) (Z.to_nat (Z.succ (Qceiling (B / eps)))) * eps)).
    + apply Qle_to_QleT'. apply Qmult_le_compat_r;
        [ exact Hceil | apply Qlt_le_weak; exact (QltT_to_Qlt _ _ Heps) ].
    + apply (qleT'_trans (((Qceiling (B / eps))#1) * eps)
                         (((Qceiling (B / eps) + 1)#1) * eps)
                         (q_pow (2#1) (Z.to_nat (Z.succ (Qceiling (B / eps)))) * eps)).
      * apply Qle_to_QleT'. apply Qmult_le_compat_r.
        -- unfold Qle. cbn [Qnum Qden]. rewrite ?Z.mul_1_r.
           apply Z.le_succ_diag_r.
        -- apply Qlt_le_weak; exact (QltT_to_Qlt _ _ Heps).
      * apply (qleT'_trans (((Qceiling (B / eps) + 1)#1) * eps)
                           (lw0_q_of_nat (Z.to_nat (Z.succ (Qceiling (B / eps)))) * eps) _).
        -- apply Qle_to_QleT'. apply Qmult_le_compat_r;
             [ exact (QleT'_to_Qle _ _ HL2)
             | apply Qlt_le_weak; exact (QltT_to_Qlt _ _ Heps) ].
        -- apply Qle_to_QleT'. apply Qmult_le_compat_r.
           ++ apply (Qle_trans
                        (lw0_q_of_nat (Z.to_nat (Z.succ (Qceiling (B / eps)))))
                        (lw0_q_of_nat (S (Z.to_nat (Z.succ (Qceiling (B / eps))))))
                        (q_pow (2#1) (Z.to_nat (Z.succ (Qceiling (B / eps)))))).
            ** exact (QleT'_to_Qle _ _ (lw0_q_of_nat_le_succ (Z.to_nat (Z.succ (Qceiling (B / eps)))))).
            ** exact (QleT'_to_Qle _ _ (lw0_pitB_conv_pow2_ge (Z.to_nat (Z.succ (Qceiling (B / eps)))))).
           ++ apply Qlt_le_weak; exact (QltT_to_Qlt _ _ Heps).
Qed.

(* ---------- Small-piece face: absolute-value algebra ---------- *)

Lemma lw0_pitB_conv_qabs_pow : forall (x : Q) (k : nat),
  QeqT (Qabs (q_pow x k)) (q_pow (Qabs x) k).
Proof.
  intros x k. apply qeq_imp_qeqT. induction k as [| k IH].
  - change (q_pow x 0) with 1%Q. change (q_pow (Qabs x) 0) with 1%Q.
    simpl. reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ x k)), (qeqT_imp_qeq _ _ (q_pow_succ (Qabs x) k)), Qabs_Qmult, IH. reflexivity.
Qed.

Lemma lw0_pitB_conv_m1_cases : forall j : nat,
  sigT (fun b : bool => QeqT (q_pow (-1)%Q j) (if b then 1%Q else (-1)%Q)).
Proof.
  intro j. induction j as [| j IH].
  - exists true. unfold QeqT. cbn. reflexivity.
  - destruct IH as [b Hb]. exists (negb b). apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ Hb) as Hb'.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (-1)%Q j)). destruct b.
    + rewrite Hb'. reflexivity.
    + rewrite Hb'. reflexivity.
Qed.

Lemma lw0_pitB_conv_t_nonneg : forall (c : Q) (k : nat),
  QleT' 0 c -> QleT' 0 (q_pow c k / q_fact k).
Proof.
  intros c k Hc. apply Qle_to_QleT'.
  apply Qmult_le_0_compat.
  - exact (QleT'_to_Qle _ _ (q_pow_nonneg c k Hc)).
  - apply Qinv_le_0_compat. apply (Qlt_le_weak 0). exact (QltT_to_Qlt _ _ (q_fact_pos k)).
Qed.

(* ---------- The halving step of the leading rounded term (generalized N form: 2c² <= (N+1)(N+2); the sin/t_vanish odd ladder takes N=S(2j)) ---------- *)

Lemma lw0_pitB_conv_tstep : forall (c : Q) (N : nat),
  QleT' 0 c ->
  QleT' (2 * q_pow c 2)
        (lw0_q_of_nat (Datatypes.S N)
         * lw0_q_of_nat (Datatypes.S (Datatypes.S N))) ->
  QleT' (q_pow c (Datatypes.S (Datatypes.S N)) / q_fact (Datatypes.S (Datatypes.S N)))
        ((1#2) * (q_pow c N / q_fact N)).
Proof.
  intros c N Hc0 H.
  set (D := lw0_q_of_nat (Datatypes.S N)
             * lw0_q_of_nat (Datatypes.S (Datatypes.S N))) in *.
  assert (Hstep : q_fact (Datatypes.S (Datatypes.S N)) == D * q_fact N).
  { unfold D. rewrite (lw0_q_fact_step2 N). ring. }
  assert (Hpos : QltT 0 D).
  { unfold D. apply Qlt_to_QltT. apply Qmult_lt_0_compat;
      [ unfold Qlt, lw0_q_of_nat; cbn; lia | unfold Qlt, lw0_q_of_nat; cbn; lia ]. }
  assert (HDne : D == 0%Q -> False)
    by (intro HDq; exact (match qltT_not_eq_zero D Hpos (qeq_imp_qeqT _ _ HDq) with end)).
  assert (HDinv : D * / D == 1%Q) by (apply Qmult_inv_r; exact HDne).
  assert (Hinvpos : QleT' 0 (/ D)).
  { apply Qle_to_QleT'. apply Qinv_le_0_compat.
    apply (Qlt_le_weak 0). exact (QltT_to_Qlt _ _ Hpos). }
  assert (Hfactor : (q_pow c (Datatypes.S (Datatypes.S N)) / q_fact (Datatypes.S (Datatypes.S N)))%Q
                    == (c * c * / D) * (q_pow c N / q_fact N)).
  { rewrite Hstep.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ c (Datatypes.S N))),
            (qeqT_imp_qeq _ _ (q_pow_succ c N)).
    unfold Qdiv.
    rewrite (Qinv_mult_distr D (q_fact N)).
    ring. }
  assert (H2ltT : QltT 0 (2#1)%Q) by (unfold QltT, Qlt_bool; reflexivity).
  assert (Hkey : QleT' (c * c * / D) (1#2)).
  { apply Qle_to_QleT'.
    apply (proj1 (Qmult_le_r (c * c * / D) (1#2) (2#1) (QltT_to_Qlt _ _ H2ltT))).
    assert (Er : (c * c * / D * 2%Q)%Q == (2 * c * c * / D)%Q) by ring.
    assert (E2 : q_pow c 2 == c * c)
      by (rewrite (qeqT_imp_qeq _ _ (q_pow_succ c 1)), (qeqT_imp_qeq _ _ (q_pow_succ c 0));
          change (q_pow c 0) with 1%Q; ring).
    assert (H2c2 : Qle (2 * c * c) D).
    { pose proof (QleT'_to_Qle _ _ H) as Hq.
      rewrite E2 in Hq.
      assert (E23 : (2 * (c * c))%Q == (2 * c * c)%Q) by ring.
      rewrite E23 in Hq. exact Hq. }
    apply (Qle_trans (c * c * / D * 2%Q) (2 * c * c * / D) ((1#2) * 2%Q)).
    - rewrite Er. apply Qle_refl.
    - apply (Qle_trans (2 * c * c * / D) (D * / D) ((1#2) * 2%Q)).
      + apply Qmult_le_compat_r.
        * exact H2c2.
        * exact (QleT'_to_Qle _ _ Hinvpos).
      + assert (Eone : (D * / D)%Q == ((1#2) * 2%Q)%Q).
        { rewrite HDinv. reflexivity. }
        rewrite Eone. apply Qle_refl. }
  apply (qleT'_trans (q_pow c (Datatypes.S (Datatypes.S N)) / q_fact (Datatypes.S (Datatypes.S N)))
                     ((c * c * / D) * (q_pow c N / q_fact N))
                     ((1#2) * (q_pow c N / q_fact N))).
  - apply qeq_leT'. apply qeq_imp_qeqT. exact Hfactor.
  - apply Qle_to_QleT'. apply Qmult_le_compat_r.
    + exact (QleT'_to_Qle _ _ Hkey).
    + exact (QleT'_to_Qle _ _ (lw0_pitB_conv_t_nonneg c N Hc0)).
Qed.

(* ---------- Generic tail induction (the sin/cos shared engine) ---------- *)

Lemma lw0_pitB_conv_tail_gen : forall (P Pd w : nat -> Q) (D M : nat),
  (forall n : nat, P (Datatypes.S n) == P n + Pd n) ->
  (forall n : nat, Qabs (Pd n) == w n) ->
  (forall n : nat, QleT' 0 (w n)) ->
  (forall j : nat, (M <= j)%nat -> QleT' (w (Datatypes.S j)) ((1#2) * w j)) ->
  QleT' (Qabs (P (M + D)%nat - P M)) (2 * w M).
Proof.
  intros P Pd w D.
  induction D as [| D IH]; intros M Hstep Habs Hw0 Hhalf.
  - assert (E0 : (M + 0)%nat = M) by apply Nat.add_0_r.
    assert (Hbase : QleT' (Qabs (P M - P M)) (2 * w M)).
    { apply (qleT'_trans (Qabs (P M - P M)) 0%Q (2 * w M)).
      - apply qeq_leT'. exact (q_abs_self_zero (P M)).
      - apply Qle_to_QleT'. apply Qmult_le_0_compat.
        + apply (Qlt_le_weak 0%Q (2#1)%Q).
          apply (QltT_to_Qlt 0%Q (2#1)%Q). unfold QltT. reflexivity.
        + exact (QleT'_to_Qle _ _ (Hw0 M)). }
    exact (eq_rect_r (fun n0 : nat => QleT' (Qabs (P n0 - P M)) (2 * w M)) Hbase E0).
  - assert (E1 : (M + Datatypes.S D)%nat = (Datatypes.S M + D)%nat)
      by (rewrite Nat.add_succ_r, Nat.add_succ_l; reflexivity).
    assert (Hmain : QleT' (Qabs (P (Datatypes.S M + D)%nat - P M)) (2 * w M)).
    { assert (Hz : (P (Datatypes.S M + D)%nat - P M)%Q
                   == Pd M + (P (Datatypes.S M + D)%nat - P (Datatypes.S M))).
      { rewrite (Hstep M). ring. }
      apply (qleT'_trans (Qabs (P (Datatypes.S M + D)%nat - P M))
                         (Qabs (Pd M + (P (Datatypes.S M + D)%nat - P (Datatypes.S M))))
                         (2 * w M)).
      - apply (qeq_leT' (Qabs (P (Datatypes.S M + D)%nat - P M))
                        (Qabs (Pd M + (P (Datatypes.S M + D)%nat - P (Datatypes.S M))))).
      apply qeq_imp_qeqT.
        rewrite Hz. apply Qeq_refl.
      - assert (Htri : Qle (Qabs (Pd M + (P (Datatypes.S M + D)%nat - P (Datatypes.S M))))
                           (Qabs (Pd M) + Qabs (P (Datatypes.S M + D)%nat - P (Datatypes.S M))))
          by apply Qabs_triangle.
        assert (Hih := IH (Datatypes.S M) Hstep Habs Hw0
                          (fun j1 Hj1 => Hhalf j1
                             (Nat.le_trans M (Datatypes.S M) j1
                                (Nat.le_succ_diag_r M) Hj1))).
        apply (qleT'_trans (Qabs (Pd M + (P (Datatypes.S M + D)%nat - P (Datatypes.S M))))
                           (w M + 2 * w (Datatypes.S M)) (2 * w M)).
        + apply Qle_to_QleT'.
          apply (Qle_trans _ (Qabs (Pd M) + Qabs (P (Datatypes.S M + D)%nat - P (Datatypes.S M))) _).
          * exact Htri.
          * apply Qplus_le_compat.
            -- rewrite (Habs M). apply Qle_refl.
            -- exact (QleT'_to_Qle _ _ Hih).
        + apply Qle_to_QleT'.
          apply (Qle_trans (w M + 2 * w (Datatypes.S M))
                           (w M + w M) (2 * w M)).
          * apply Qplus_le_compat.
            -- apply Qle_refl.
            -- apply QleT'_to_Qle.
               apply (qleT'_trans (2 * w (Datatypes.S M))
                                  (2%Q * ((1#2) * w M))
                                  (w M)).
               ++ apply (lw0_pitB_conv_mult_le_l 2%Q (w (Datatypes.S M))
                           ((1#2) * w M) (Hhalf M (Nat.le_refl M))).
                  unfold QleT'. reflexivity.
               ++ apply (qeq_leT' (2%Q * ((1#2) * w M)) (w M)).
               apply qeq_imp_qeqT.
                  (* Final-form determination of Qmult_comp: the Instance Proper (Qeq==>Qeq==>Qeq) Qmult,
   with four explicit parameters x x' y y' returning x==x' -> y==y' -> x*y==x'*y'. The constant leg uses
   a QeqT closed-term certificate. *)
                  assert (Ec2h : QeqT (2%Q * (1#2))%Q 1%Q)
                    by (unfold QeqT; cbn; reflexivity).
                  rewrite (Qmult_assoc 2%Q (1#2) (w M)).
                  rewrite (qeqT_imp_qeq _ _ Ec2h).
                  apply (Qmult_1_l (w M)).
          * apply QleT'_to_Qle.
            apply (qeq_leT' (w M + w M) (2 * w M)).
            apply qeq_imp_qeqT.
            assert (Ec2q : QeqT 2%Q (1%Q + 1%Q))
              by (unfold QeqT; cbn; reflexivity).
            rewrite (qeqT_imp_qeq _ _ Ec2q).
            rewrite (Qmult_plus_distr_l 1%Q 1%Q (w M)).
            rewrite (Qmult_1_l (w M)).
            apply Qeq_refl.
    }
    exact (eq_rect_r (fun n0 : nat => QleT' (Qabs (P n0 - P M)) (2 * w M)) Hmain E1).
Qed.

(* ---------- Lemma one: the sin instance (truncation-tail factorial domination) ---------- *)

Lemma lw0_pitB_conv_sin_term_abs : forall (j : nat) (q : Q),
  QeqT (Qabs (sin_term j q))
       (q_pow (Qabs q) (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))).
Proof.
  intros j q. apply qeq_imp_qeqT. unfold sin_term, Qdiv.
  rewrite Qabs_Qmult, Qabs_Qmult.
  rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_qabs_pow q (Datatypes.S (2 * j)))).
  assert (Hqa : Qabs (Qinv (q_fact (Datatypes.S (2 * j))))
                 == Qinv (q_fact (Datatypes.S (2 * j))))
    by (apply lw0_Qabs_pos_eq; apply Qle_to_QleT'; apply Qinv_le_0_compat;
        apply (Qlt_le_weak 0%Q); exact (QltT_to_Qlt _ _ (q_fact_pos (Datatypes.S (2 * j))))).
  setoid_rewrite Hqa.
  destruct (lw0_pitB_conv_m1_cases j) as [b Hc]. destruct b;
    rewrite (qeqT_imp_qeq _ _ Hc); simpl; ring.
Qed.

Lemma lw0_pitB_conv_sin_tail : forall (q : Q) (M D : nat),
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  QleT' (Qabs (sin_partial (M + D) q - sin_partial M q))
        (2 * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))).
Proof.
  intros q M D Hr.
  assert (Hqnn : QleT' 0 (Qabs q))
    by (apply Qle_to_QleT'; apply Qabs_nonneg).
  (* sin_partial (S m) = sin_partial m + sin_term (S m): an overall S shift on the Pd/w face (the §6.1 recipe). *)
  assert (Hhalf : forall j : nat, (M <= j)%nat ->
           QleT' (q_pow (Qabs q) (Datatypes.S (2 * Datatypes.S (Datatypes.S j)))
                   / q_fact (Datatypes.S (2 * Datatypes.S (Datatypes.S j))))
                 ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * Datatypes.S j))
                            / q_fact (Datatypes.S (2 * Datatypes.S j))))).
  { intros j Hj.
    (* Normalizing 2*S to pure 2*j syntax (add does not reduce under a symbolic variable; no cross-syntax jumps) *)
    assert (E2j : (2 * Datatypes.S j)%nat = Datatypes.S (Datatypes.S (2 * j))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * j) 1).
      rewrite (Nat.add_succ_r (2 * j) 0).
      rewrite Nat.add_0_r. reflexivity. }
    assert (E2j2 : (2 * Datatypes.S (Datatypes.S j))%nat
                   = Datatypes.S (Datatypes.S (2 * Datatypes.S j))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * Datatypes.S j) 1).
      rewrite (Nat.add_succ_r (2 * Datatypes.S j) 0).
      rewrite Nat.add_0_r. reflexivity. }
    rewrite E2j2, E2j.
    apply (lw0_pitB_conv_tstep (Qabs q)
                 (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))).
    - exact Hqnn.
    - (* Hr: 2q^2 <= (2j+1)(2j+2) moved up two hops to (2j+4)(2j+5) (pure 2*j syntax) *)
      apply (qleT'_trans (2 * q_pow (Qabs q) 2)
                         (lw0_q_of_nat (Datatypes.S (2 * j))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                         (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))))).
      + exact (Hr j Hj).
      + apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))))).
        * apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (2 * j)))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
          -- apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (2 * j))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (2 * j)))).
             apply qeq_imp_qeqT. apply Qmult_comm.
          -- apply (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                       (lw0_q_of_nat (Datatypes.S (2 * j)))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
             ++ apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j)))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
                ** apply lw0_q_of_nat_le_succ.
                ** apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                                      (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                                      (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
                   --- apply lw0_q_of_nat_le_succ.
                   --- apply lw0_q_of_nat_le_succ.
             ++ apply lw0_q_of_nat_nonneg.
        * apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))))).
          -- apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
             apply qeq_imp_qeqT. apply Qmult_comm.
          -- apply (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))))).
             ++ apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))))).
                ** apply lw0_q_of_nat_le_succ.
                ** apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                                      (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))
                                      (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))))).
                   --- apply lw0_q_of_nat_le_succ.
                   --- apply lw0_q_of_nat_le_succ.
             ++ apply lw0_q_of_nat_nonneg. }
  assert (HhalfM : QleT' (q_pow (Qabs q) (Datatypes.S (2 * Datatypes.S M))
                            / q_fact (Datatypes.S (2 * Datatypes.S M)))
                         ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                    / q_fact (Datatypes.S (2 * M))))).
  { assert (E2M : (2 * Datatypes.S M)%nat = Datatypes.S (Datatypes.S (2 * M))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * M) 1).
      rewrite (Nat.add_succ_r (2 * M) 0).
      rewrite Nat.add_0_r. reflexivity. }
    rewrite E2M.
    apply (lw0_pitB_conv_tstep (Qabs q) (Datatypes.S (2 * M))).
    - exact Hqnn.
    - (* Hr M: 2q^2 <= (2M+1)(2M+2) moved up one hop to (2M+2)(2M+3) (pure 2*M syntax) *)
      apply (qleT'_trans (2 * q_pow (Qabs q) 2)
                         (lw0_q_of_nat (Datatypes.S (2 * M))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M))))
                         (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M)))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
      + exact (Hr M (Nat.le_refl M)).
      + apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * M))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M)))
                            * lw0_q_of_nat (Datatypes.S (2 * M)))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M)))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
        * apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (2 * M))
                           * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M))))
                          (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M)))
                           * lw0_q_of_nat (Datatypes.S (2 * M)))).
          apply qeq_imp_qeqT. apply Qmult_comm.
        * apply (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M))))
                     (lw0_q_of_nat (Datatypes.S (2 * M)))
                     (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
           ++ apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * M)))
                                 (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * M))))
                                 (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * M)))))).
              ** apply lw0_q_of_nat_le_succ.
              ** apply lw0_q_of_nat_le_succ.
           ++ apply lw0_q_of_nat_nonneg. }
  assert (Ec2h : QeqT (2%Q * (1#2))%Q 1%Q) by (unfold QeqT; cbn; reflexivity).
  apply (qleT'_trans (Qabs (sin_partial (M + D) q - sin_partial M q))
                     (2%Q * ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                               / q_fact (Datatypes.S (2 * M)))))
                     (2 * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))).
  - apply (qleT'_trans (Qabs (sin_partial (M + D) q - sin_partial M q))
                       (2%Q * (q_pow (Qabs q) (Datatypes.S (2 * Datatypes.S M))
                                 / q_fact (Datatypes.S (2 * Datatypes.S M))))
                       (2%Q * ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                          / q_fact (Datatypes.S (2 * M)))))).
    + apply (lw0_pitB_conv_tail_gen (fun n => sin_partial n q)
                                    (fun n => sin_term (Datatypes.S n) q)
                                    (fun n => q_pow (Qabs q) (Datatypes.S (2 * Datatypes.S n))
                                                / q_fact (Datatypes.S (2 * Datatypes.S n)))
                                    D M).
      * intros n. reflexivity.
      * intros n. exact (qeqT_imp_qeq _ _ (lw0_pitB_conv_sin_term_abs (Datatypes.S n) q)).
      * intros n. apply lw0_pitB_conv_t_nonneg. exact Hqnn.
      * intros j Hj. exact (Hhalf j Hj).
    + apply (lw0_pitB_conv_mult_le_l 2%Q
               (q_pow (Qabs q) (Datatypes.S (2 * Datatypes.S M))
                 / q_fact (Datatypes.S (2 * Datatypes.S M)))
               ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * M))
                          / q_fact (Datatypes.S (2 * M)))) HhalfM).
      unfold QleT'. reflexivity.
  - apply (qleT'_trans (2%Q * ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                          / q_fact (Datatypes.S (2 * M)))))
                       (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                       (2 * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))).
    + apply (qeq_leT' (2%Q * ((1#2) * (q_pow (Qabs q) (Datatypes.S (2 * M))
                                        / q_fact (Datatypes.S (2 * M)))))
                      (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))).
    apply qeq_imp_qeqT.
      rewrite (Qmult_assoc 2%Q (1#2) (q_pow (Qabs q) (Datatypes.S (2 * M))
                                          / q_fact (Datatypes.S (2 * M)))).
      rewrite (qeqT_imp_qeq _ _ Ec2h).
      apply (Qmult_1_l (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))).
    + apply (qleT'_trans (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                         (1%Q * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
                         (2 * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))).
      * apply (qeq_leT' (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                        (1%Q * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))).
        apply qeq_imp_qeqT. apply (Qeq_sym _ _ (Qmult_1_l (q_pow (Qabs q) (Datatypes.S (2 * M))
                                              / q_fact (Datatypes.S (2 * M))))).
      * apply Qle_to_QleT'. apply Qmult_le_compat_r.
        -- assert (H12 : QltT 1%Q 2%Q) by (unfold QltT, Qlt_bool; reflexivity).
           exact (Qlt_le_weak 1%Q 2%Q (QltT_to_Qlt 1%Q 2%Q H12)).
        -- exact (QleT'_to_Qle _ _
                    (lw0_pitB_conv_t_nonneg (Qabs q) (Datatypes.S (2 * M)) Hqnn)).
Qed.

(* ---------- Halving iteration and t-vanishing (the eps witness engine) ---------- *)

Lemma lw0_pitB_conv_half_iter : forall (t : nat -> Q) (L M : nat),
  (forall j : nat, (M <= j)%nat -> QleT' (t (Datatypes.S j)) ((1#2) * t j)) ->
  QleT' (t (M + L)%nat) (t M * q_pow (1#2) L).
Proof.
  intros t L. induction L as [| L IH]; intros M Hhalf.
  - assert (E0 : (M + 0)%nat = M) by apply Nat.add_0_r.
    assert (Hbase : QleT' (t M) (t M * q_pow (1#2) 0)).
    { change (q_pow (1#2) 0) with 1%Q.
      apply (qeq_leT' (t M) (t M * 1%Q)).
      apply qeq_imp_qeqT.
      exact (Qeq_sym _ _ (Qmult_1_r (t M))). }
    exact (eq_rect_r (fun n0 : nat => QleT' (t n0) (t M * q_pow (1#2) 0)) Hbase E0).
  - assert (E1 : (M + Datatypes.S L)%nat = (Datatypes.S (M + L))%nat)
      by (rewrite Nat.add_succ_r; reflexivity).
    assert (Hmain : QleT' (t (Datatypes.S ((M + L)%nat))) (t M * q_pow (1#2) (Datatypes.S L))).
    { apply (qleT'_trans (t (Datatypes.S ((M + L)%nat)))
                         ((1#2) * (t M * q_pow (1#2) L))
                         (t M * q_pow (1#2) (Datatypes.S L))).
      - apply (qleT'_trans (t (Datatypes.S ((M + L)%nat)))
                           ((1#2) * t ((M + L)%nat))
                           ((1#2) * (t M * q_pow (1#2) L))).
        + apply Hhalf.
          exact (Nat.le_add_r M L).
        + apply (lw0_pitB_conv_mult_le_l (1#2) (t ((M + L)%nat))
                   (t M * q_pow (1#2) L) (IH M Hhalf)).
          unfold QleT'. reflexivity.
      - apply (qeq_leT' ((1#2) * (t M * q_pow (1#2) L))
                        (t M * q_pow (1#2) (Datatypes.S L))).
      apply qeq_imp_qeqT.
        change (q_pow (1#2) (Datatypes.S L))
          with ((1#2) * q_pow (1#2) L)%Q.
        rewrite (Qmult_assoc (t M) (1#2) (q_pow (1#2) L)).
        rewrite <- (Qmult_comm (1#2) (t M)).
        rewrite <- (Qmult_assoc (1#2) (t M) (q_pow (1#2) L)).
        apply Qeq_refl. }
    exact (eq_rect_r (fun n0 : nat => QleT' (t n0) (t M * q_pow (1#2) (Datatypes.S L))) Hmain E1).
Qed.

(* ---------- The threshold family shared face (c side) ---------- *)

Lemma lw0_pitB_conv_qthr : forall (c : Q) (K j : nat),
  QleT' c (lw0_q_of_nat (Datatypes.S K)) -> QleT' 0 c -> (K <= j)%nat ->
  QleT' (2 * q_pow c 2)
        (lw0_q_of_nat (Datatypes.S (2 * j))
         * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))).
Proof.
  intros c K j HcK Hc0 Hj.
  assert (Hcj : QleT' c (lw0_q_of_nat (Datatypes.S j))).
  { apply (qleT'_trans c (lw0_q_of_nat (Datatypes.S K)) (lw0_q_of_nat (Datatypes.S j))).
    - exact HcK.
    - assert (Ej : Datatypes.S j%nat = (Datatypes.S K + (j - K))%nat).
      { rewrite Nat.add_succ_l. apply f_equal.
        rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hj. }
      apply (eq_rect (Datatypes.S K + (j - K))%nat
                    (fun n0 : nat => QleT' (lw0_q_of_nat (Datatypes.S K)) (lw0_q_of_nat n0))).
      + apply lw0_q_of_nat_le_add.
      + exact (eq_sym Ej). }
  assert (H2pos : QltT 0 (2#1)%Q) by (unfold QltT, Qlt_bool; reflexivity).
  assert (H2lw : QeqT (2%Q * lw0_q_of_nat (Datatypes.S j))
                      (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { assert (E2j : (2 * Datatypes.S j)%nat = Datatypes.S (Datatypes.S (2 * j))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * j) 1).
      rewrite (Nat.add_succ_r (2 * j) 0).
      rewrite Nat.add_0_r. reflexivity. }
    apply (eq_rect (2 * Datatypes.S j)%nat
                   (fun n0 : nat => QeqT (2%Q * lw0_q_of_nat (Datatypes.S j))
                                         (lw0_q_of_nat n0))).
    - apply qeq_imp_qeqT. unfold lw0_q_of_nat, Qeq, Qmult. cbn [Qnum Qden].
      rewrite Nat2Z.inj_mul. reflexivity.
    - exact E2j. }
  assert (H2c : QleT' (2 * c) (2 * lw0_q_of_nat (Datatypes.S j))).
  { apply (lw0_pitB_conv_mult_le_l 2%Q c (lw0_q_of_nat (Datatypes.S j)) Hcj).
    unfold QleT'. reflexivity. }
  assert (H2c2 : Qle (2 * c)
                     (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { apply QleT'_to_Qle.
    apply (qleT'_trans (2 * c) (2 * lw0_q_of_nat (Datatypes.S j))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
    - exact H2c.
    - apply (qeq_leT' (2 * lw0_q_of_nat (Datatypes.S j))
                      (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
    apply qeq_imp_qeqT.
      exact (qeqT_imp_qeq _ _ H2lw). }
  assert (Emul2 : forall k : nat, (2 * k)%nat = (k + k)%nat).
  { intro k. rewrite (Nat.mul_comm 2 k). rewrite (Nat.mul_succ_r k 1).
    rewrite Nat.mul_1_r. reflexivity. }
  assert (Hj2 : (j <= 2 * j)%nat).
  { rewrite (Emul2 j). apply Nat.le_add_r. }
  assert (Ejj : (Datatypes.S j + j)%nat = Datatypes.S (2 * j)%nat).
  { rewrite Nat.add_succ_l. rewrite (Emul2 j). reflexivity. }
  assert (Hmid : QleT' (lw0_q_of_nat (Datatypes.S j))
                       (lw0_q_of_nat (Datatypes.S (2 * j)))).
  { apply (eq_rect (Datatypes.S j + j)%nat
                   (fun n0 : nat => QleT' (lw0_q_of_nat (Datatypes.S j))
                                          (lw0_q_of_nat n0))
                   (lw0_q_of_nat_le_add (Datatypes.S j) j)
                   (Datatypes.S (2 * j))%nat Ejj). }
  apply (qleT'_trans (2 * q_pow c 2) (c * (2 * c))
                     (lw0_q_of_nat (Datatypes.S (2 * j))
                      * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  - apply (qeq_leT' (2 * q_pow c 2) (c * (2 * c))).
  apply qeq_imp_qeqT.
    assert (E2 : q_pow c 2 == c * c)
      by (rewrite (qeqT_imp_qeq _ _ (q_pow_succ c 1)), (qeqT_imp_qeq _ _ (q_pow_succ c 0));
          change (q_pow c 0) with 1%Q; ring).
    rewrite E2. rewrite (Qmult_comm c (2%Q * c)).
    rewrite <- (Qmult_assoc 2%Q c c).
    apply Qeq_refl.
  - apply Qle_to_QleT'.
    apply (Qle_trans (c * (2 * c))
                     (lw0_q_of_nat (Datatypes.S j) * (2 * c))
                     (lw0_q_of_nat (Datatypes.S (2 * j))
                      * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
    + apply Qmult_le_compat_r;
        [ exact (QleT'_to_Qle _ _ Hcj)
        | apply Qmult_le_0_compat;
            [ apply (Qlt_le_weak 0%Q (2#1)%Q); exact (QltT_to_Qlt 0%Q (2#1)%Q H2pos)
            | exact (QleT'_to_Qle _ _ Hc0) ] ].
    + apply (Qle_trans (lw0_q_of_nat (Datatypes.S j) * (2 * c))
                       (lw0_q_of_nat (Datatypes.S (2 * j)) * (2 * c)) _).
      * apply Qmult_le_compat_r;
          [ exact (QleT'_to_Qle _ _ Hmid)
          | apply Qmult_le_0_compat;
              [ apply (Qlt_le_weak 0%Q (2#1)%Q); exact (QltT_to_Qlt 0%Q (2#1)%Q H2pos)
              | exact (QleT'_to_Qle _ _ Hc0) ] ].
      * exact (QleT'_to_Qle _ _
                 (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (2 * j)))
                    (2 * c)
                    (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                    (Qle_to_QleT' _ _ H2c2) (lw0_q_of_nat_nonneg (Datatypes.S (2 * j))))).
Qed.

(* ---------- The QeqT side-shift bridge (the == transfer for QltT goals, shared by t_vanish/sin_vanish) ---------- *)

Lemma lw0_pitB_conv_qeqL_ltT : forall (a b c : Q),
  QeqT a b -> QltT b c -> QltT a c.
Proof.
  intros a b c Hab Hbc. apply Qlt_to_QltT.
  apply (Qle_lt_trans a b c).
  - apply QleT'_to_Qle. exact (qeq_imp_qle a b Hab).
  - exact (QltT_to_Qlt b c Hbc).
Qed.

Lemma lw0_pitB_conv_qeqR_ltT : forall (a b c : Q),
  QltT a b -> QeqT b c -> QltT a c.
Proof.
  intros a b c Hab Hbc. apply Qlt_to_QltT.
  apply (Qlt_le_trans a b c).
  - exact (QltT_to_Qlt a b Hab).
  - apply QleT'_to_Qle. exact (qeq_imp_qle b c Hbc).
Qed.

Lemma lw0_pitB_conv_t_vanish : forall (c : Q) (eps : Q),
  QleT' 0 c -> QltT 0 eps ->
  sigT (fun M0 : nat => sigT (fun _ : QleT' c (lw0_q_of_nat (Datatypes.S M0)) =>
    forall M : nat, (M0 <= M)%nat ->
    QltT (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))) eps)).
Proof.
  intros c eps Hc0 Heps.
  assert (Hnum0 : (0 <= Qnum c)%Z).
  { assert (Hq : Qle 0 c) by exact (QleT'_to_Qle _ _ Hc0).
    unfold Qle in Hq. cbn [Qnum Qden] in Hq. rewrite Z.mul_1_r in Hq. exact Hq. }
  set (t := fun j : nat => q_pow c (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j))).
  set (M1 := Z.to_nat (Qnum c)).
  assert (Hc1a : Qle c ((Qnum c)#1)).
  { unfold Qle. cbn [Qnum Qden]. rewrite Z.mul_1_r.
    destruct (Z_lt_le_dec 0 (Qnum c)) as [Hpos | Hnonpos].
    - apply (proj1 (Z.le_mul_diag_r (Qnum c) (Z.pos (Qden c)) Hpos)).
      pose proof (Zgt_pos_0 (Qden c)) as Hdp.
      apply (Zlt_le_succ 0). exact (proj1 (Z.gt_lt_iff _ _) Hdp).
    - assert (Hz : Qnum c = 0%Z)
        by (apply Z.le_antisymm; [ exact Hnonpos | exact Hnum0 ]).
      rewrite Hz. apply Z.le_refl. }
  assert (Hc1 : QleT' c (lw0_q_of_nat (Datatypes.S M1))).
  { apply (qleT'_trans c ((Qnum c)#1) (lw0_q_of_nat (Datatypes.S M1))).
    - exact (Qle_to_QleT' _ _ Hc1a).
    - apply (qleT'_trans ((Qnum c)#1) (lw0_q_of_nat M1)
                         (lw0_q_of_nat (Datatypes.S M1))).
      + apply (qeq_leT' ((Qnum c)#1) (lw0_q_of_nat M1)).
      apply qeq_imp_qeqT.
        assert (EZ : Z.of_nat (Z.to_nat (Qnum c)) = Qnum c)
          by (apply Z2Nat.id; exact Hnum0).
        unfold lw0_q_of_nat, M1. rewrite EZ. apply Qeq_refl.
      + apply lw0_q_of_nat_le_succ. }
  assert (Hr : forall j : nat, (M1 <= j)%nat ->
           QleT' (2 * q_pow c 2)
                 (lw0_q_of_nat (Datatypes.S (2 * j))
                  * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { intros j Hj. exact (lw0_pitB_conv_qthr c M1 j Hc1 Hc0 Hj). }
  assert (HhalfM : forall j : nat, (M1 <= j)%nat -> QleT' (t (Datatypes.S j)) ((1#2) * t j)).
  { intros j Hj. unfold t.
    apply (eq_rect (Datatypes.S (Datatypes.S (2 * j))%nat)
                   (fun n0 : nat => QleT' (q_pow c (Datatypes.S n0) / q_fact (Datatypes.S n0))
                                          ((1#2) * (q_pow c (Datatypes.S (2 * j)) / q_fact (Datatypes.S (2 * j)))))).
    - apply (lw0_pitB_conv_tstep c (Datatypes.S (2 * j)) Hc0).
      apply (qleT'_trans (2 * q_pow c 2)
                         (lw0_q_of_nat (Datatypes.S (2 * j))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                         (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
      + exact (Hr j Hj).
      + apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                            * lw0_q_of_nat (Datatypes.S (2 * j)))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
        * apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (2 * j))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                            * lw0_q_of_nat (Datatypes.S (2 * j)))).
          apply qeq_imp_qeqT. apply Qmult_comm.
        * apply (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                           (lw0_q_of_nat (Datatypes.S (2 * j)))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
          -- apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j)))
                                (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                                (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
             ++ apply lw0_q_of_nat_le_succ.
             ++ apply lw0_q_of_nat_le_succ.
          -- apply lw0_q_of_nat_nonneg.
    - rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * j) 1).
      rewrite (Nat.add_succ_r (2 * j) 0).
      rewrite Nat.add_0_r. reflexivity. }
  assert (Heps2 : QltT 0 ((1#2) * eps)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply (QltT_to_Qlt 0%Q (1#2)%Q). unfold QltT. reflexivity.
    - exact (QltT_to_Qlt _ _ Heps). }
  destruct (lw0_pitB_conv_geomscale (t M1) ((1#2) * eps)
             (lw0_pitB_conv_t_nonneg c (Datatypes.S (2 * M1)) Hc0) Heps2) as [L HL].
  exists (M1 + L)%nat.
  assert (Hmono2 : QleT' (lw0_q_of_nat (Datatypes.S M1))
                         (lw0_q_of_nat (Datatypes.S (M1 + L)))).
  { apply (eq_rect (Datatypes.S M1 + L)%nat
                   (fun n0 : nat => QleT' (lw0_q_of_nat (Datatypes.S M1))
                                          (lw0_q_of_nat n0))).
    - apply lw0_q_of_nat_le_add.
    - apply Nat.add_succ_l. }
  exists (qleT'_trans c (lw0_q_of_nat (Datatypes.S M1))
                        (lw0_q_of_nat (Datatypes.S (M1 + L))) Hc1 Hmono2).
  intros M HM.
  assert (HMe : (M1 <= M)%nat).
  { apply (Nat.le_trans M1 (M1 + L) M).
    - apply Nat.le_add_r.
    - exact HM. }
  assert (HMm : (L <= M - M1)%nat).
  { rewrite Nat.add_comm in HM. exact (Nat.le_add_le_sub_r L M M1 HM). }
  assert (Hdec : QleT' (t M) (q_pow (1#2) L * t M1)).
  { assert (E1 : (M1 + (M - M1))%nat = M)
      by (rewrite Nat.add_comm; apply Nat.sub_add; exact HMe).
    apply (eq_rect (M1 + (M - M1))%nat
                  (fun n0 : nat => QleT' (t n0) (q_pow (1#2) L * t M1))).
    - apply (qleT'_trans (t ((M1 + (M - M1))%nat))
                         (t M1 * q_pow (1#2) ((M - M1)%nat))
                         (q_pow (1#2) L * t M1)).
      + exact (lw0_pitB_conv_half_iter t (M - M1) M1 HhalfM).
      + apply (qleT'_trans (t M1 * q_pow (1#2) ((M - M1)%nat))
                           (q_pow (1#2) ((M - M1)%nat) * t M1)
                           (q_pow (1#2) L * t M1)).
        * apply (qeq_leT' (t M1 * q_pow (1#2) ((M - M1)%nat))
                          (q_pow (1#2) ((M - M1)%nat) * t M1)).
        apply qeq_imp_qeqT.
          exact (Qmult_comm (t M1) (q_pow (1#2) ((M - M1)%nat))).
        * apply Qle_to_QleT'. apply Qmult_le_compat_r.
          -- exact (QleT'_to_Qle _ _
                      (lw0_pitB_conv_half_mono (M - M1) L HMm)).
          -- exact (QleT'_to_Qle _ _
                      (lw0_pitB_conv_t_nonneg c (Datatypes.S (2 * M1)) Hc0)).
    - exact E1. }
  assert (Hchain : QleT' (t M) ((1#2) * eps)).
  { apply (qleT'_trans (t M)
                       (q_pow (1#2) L * t M1)
                       ((1#2) * eps)).
    - exact Hdec.
    - apply (qleT'_trans (q_pow (1#2) L * t M1)
                         (q_pow (1#2) L * (q_pow (2#1) L * ((1#2) * eps)))
                         ((1#2) * eps)).
      + apply (lw0_pitB_conv_mult_le_l (q_pow (1#2) L) (t M1)
                 (q_pow (2#1) L * ((1#2) * eps)) HL).
        apply q_pow_nonneg.
        assert (H2p : QleT' 0 (2#1)%Q) by (unfold QleT'; reflexivity).
        exact H2p.
      + apply (qeq_leT' (q_pow (1#2) L * (q_pow (2#1) L * ((1#2) * eps)))
                        ((1#2) * eps)).
      apply qeq_imp_qeqT.
        assert (Ec12 : QeqT ((1#2) * (2#1))%Q 1%Q)
          by (unfold QeqT; cbn; reflexivity).
        rewrite (Qmult_assoc (q_pow (1#2) L) (q_pow (2#1) L) ((1#2) * eps)).
        rewrite (lw0_q_pow_mult (1#2) (2#1) L).
        rewrite (qeqT_imp_qeq _ _ Ec12).
        rewrite (lw0_q_pow_one L).
        apply Qmult_1_l. }
  apply (lw0_leT'_ltT_trans (t M) ((1#2) * eps) eps).
  + exact Hchain.
  + apply Qlt_to_QltT.
    apply (Qlt_le_trans ((1#2) * eps) (1%Q * eps) eps).
    * apply (Qmult_lt_compat_r (1#2)%Q 1%Q eps).
      -- exact (QltT_to_Qlt _ _ Heps).
      -- apply (QltT_to_Qlt 0%Q 1%Q). unfold QltT. reflexivity.
    * apply QleT'_to_Qle. apply (qeq_leT' (1%Q * eps) eps).
apply qeq_imp_qeqT. apply (Qmult_1_l eps).

Qed.

(* ---------- Lemma one final form: the Cauchy-tail eps witness of σ_M → sin ---------- *)

Lemma lw0_pitB_conv_sin_vanish : forall (q : Q) (eps : Q), QltT 0 eps ->
  sigT (fun M0 : nat => forall M N : nat, (M0 <= M)%nat -> (M <= N)%nat ->
    QltT (Qabs (sin_partial N q - sin_partial M q)) eps).
Proof.
  intros q eps Heps.
  assert (Hqnn : QleT' 0 (Qabs q))
    by (apply Qle_to_QleT'; apply Qabs_nonneg).
  assert (Hq4 : QltT 0 ((1#4) * eps)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply (QltT_to_Qlt 0%Q (1#4)%Q). unfold QltT. reflexivity.
    - exact (QltT_to_Qlt _ _ Heps). }
  destruct (lw0_pitB_conv_t_vanish (Qabs q) ((1#4) * eps) Hqnn Hq4)
    as [M0 [HcM0 HM0]].
  exists M0. intros M N HM HN.
  assert (Ed : N%nat = (M + (N - M))%nat)
    by (symmetry; rewrite Nat.add_comm; apply Nat.sub_add; exact HN).
  apply (eq_rect (M + (N - M))%nat
                 (fun n0 : nat => QltT (Qabs (sin_partial n0 q - sin_partial M q)) eps)).
  - apply (lw0_leT'_ltT_trans
             (Qabs (sin_partial (M + (N - M)) q - sin_partial M q))
             (2 * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
             eps).
    + exact (lw0_pitB_conv_sin_tail q M (N - M)
               (fun j Hj => lw0_pitB_conv_qthr (Qabs q) M0 j HcM0
                               Hqnn (Nat.le_trans M0 M j HM Hj))).
    + assert (Hlt1 : QltT (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))
                            + q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                           (((1#4) * eps) + ((1#4) * eps))).
      { apply Qlt_to_QltT. apply Qplus_lt_compat;
          [ apply QltT_to_Qlt; exact (HM0 M HM)
          | apply QltT_to_Qlt; exact (HM0 M HM) ]. }
      assert (Ec2 : QeqT 2%Q (1%Q + 1%Q)) by (unfold QeqT; cbn; reflexivity).
      assert (E2c : QeqT (2%Q * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
                         (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))
                          + q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))).
      { apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ Ec2).
        rewrite (Qmult_plus_distr_l 1%Q 1%Q
                   (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))).
        rewrite (Qmult_1_l (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))).
        apply Qeq_refl. }
      assert (E3c : QeqT (((1#4) * eps) + ((1#4) * eps)) ((1#2) * eps)).
      { apply qeq_imp_qeqT.
        transitivity (((1#4) + (1#4))%Q * eps).
        - rewrite <- (Qmult_plus_distr_l (1#4) (1#4) eps). apply Qeq_refl.
        - assert (Ec24s : QeqT ((1#4) + (1#4))%Q (1#2))
            by (unfold QeqT; cbn; reflexivity).
          apply (Qmult_comp ((1#4) + (1#4))%Q (1#2)%Q
                   (qeqT_imp_qeq _ _ Ec24s) eps%Q eps%Q).
          apply Qeq_refl. }
      assert (Hlt2T : QltT ((1#2) * eps) eps).
      { apply Qlt_to_QltT.
        apply (Qlt_le_trans ((1#2) * eps) (1%Q * eps) eps).
        * apply (Qmult_lt_compat_r (1#2)%Q 1%Q eps).
          -- exact (QltT_to_Qlt _ _ Heps).
          -- apply (QltT_to_Qlt 0%Q 1%Q). unfold QltT. reflexivity.
        * apply QleT'_to_Qle. apply (qeq_leT' (1%Q * eps) eps).
          apply qeq_imp_qeqT. apply (Qmult_1_l eps). }
      apply Qlt_to_QltT.
      apply (Qlt_le_trans (2%Q * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
                          ((1#2) * eps) eps).
      * apply QltT_to_Qlt.
        apply (lw0_pitB_conv_qeqL_ltT
                 (2%Q * (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
                 (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))
                  + q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                 ((1#2) * eps) E2c).
        apply (lw0_pitB_conv_qeqR_ltT
                 (q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))
                  + q_pow (Qabs q) (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                 (((1#4) * eps) + ((1#4) * eps)) ((1#2) * eps) Hlt1 E3c).
      * exact (Qlt_le_weak ((1#2) * eps) eps
                 (QltT_to_Qlt ((1#2) * eps) eps Hlt2T)).
  - exact (eq_sym Ed).
Qed.

(* ---------- (gamma) Lemma two: the four cos-instance pieces (zero direct Prop; the 2j index follows the tstep N general form) ---------- *)

Lemma lw0_pitB_conv_cos_term_abs : forall (j : nat) (q : Q),
  QeqT (Qabs (cos_term j q))
       (q_pow (Qabs q) (2 * j) / q_fact (2 * j)).
Proof.
  intros j q. apply qeq_imp_qeqT. unfold cos_term, Qdiv.
  rewrite Qabs_Qmult, Qabs_Qmult.
  rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_qabs_pow q (2 * j))).
  assert (Hqa : Qabs (Qinv (q_fact (2 * j))) == Qinv (q_fact (2 * j)))
    by (apply lw0_Qabs_pos_eq; apply Qle_to_QleT'; apply Qinv_le_0_compat;
        apply (Qlt_le_weak 0%Q); exact (QltT_to_Qlt _ _ (q_fact_pos (2 * j)))).
  setoid_rewrite Hqa.
  destruct (lw0_pitB_conv_m1_cases j) as [b Hc]. destruct b;
    rewrite (qeqT_imp_qeq _ _ Hc); simpl; ring.
Qed.

Lemma lw0_pitB_conv_cos_tail : forall (q : Q) (M D : nat),
  (forall j : nat, (M <= j)%nat ->
     QleT' (2 * q_pow (Qabs q) 2)
           (lw0_q_of_nat (Datatypes.S (2 * j))
            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))) ->
  QleT' (Qabs (cos_partial (M + D) q - cos_partial M q))
        (2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
Proof.
  intros q M D Hr.
  assert (Hqnn : QleT' 0 (Qabs q))
    by (apply Qle_to_QleT'; apply Qabs_nonneg).
  assert (Hhalf : forall j : nat, (M <= j)%nat ->
           QleT' (q_pow (Qabs q) (2 * Datatypes.S (Datatypes.S j))
                   / q_fact (2 * Datatypes.S (Datatypes.S j)))
                 ((1#2) * (q_pow (Qabs q) (2 * Datatypes.S j)
                            / q_fact (2 * Datatypes.S j)))).
  { intros j Hj.
    assert (E2j : (2 * Datatypes.S j)%nat = Datatypes.S (Datatypes.S (2 * j))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * j) 1).
      rewrite (Nat.add_succ_r (2 * j) 0).
      rewrite Nat.add_0_r. reflexivity. }
    assert (E2j2 : (2 * Datatypes.S (Datatypes.S j))%nat
                   = Datatypes.S (Datatypes.S (2 * Datatypes.S j))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * Datatypes.S j) 1).
      rewrite (Nat.add_succ_r (2 * Datatypes.S j) 0).
      rewrite Nat.add_0_r. reflexivity. }
    rewrite E2j2, E2j.
    apply (lw0_pitB_conv_tstep (Qabs q)
                 (Datatypes.S (Datatypes.S (2 * j)))).
    - exact Hqnn.
    - apply (qleT'_trans (2 * q_pow (Qabs q) 2)
                         (lw0_q_of_nat (Datatypes.S (2 * j))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                         (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))
                          * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
      + exact (Hr j Hj).
      + apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                           (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))
                            * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
        * apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (2 * j)))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
          -- apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (2 * j))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (2 * j)))).
             apply qeq_imp_qeqT. apply Qmult_comm.
          -- apply (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                       (lw0_q_of_nat (Datatypes.S (2 * j)))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
             ++ apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (2 * j)))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
                ** apply lw0_q_of_nat_le_succ.
                ** apply lw0_q_of_nat_le_succ.
             ++ apply lw0_q_of_nat_nonneg.
        * apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
          -- apply (qeq_leT' (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j)))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                             (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))
                              * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
             apply qeq_imp_qeqT. apply Qmult_comm.
          -- apply (lw0_pitB_conv_mult_le_l (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
             ++ apply (qleT'_trans (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
                                   (lw0_q_of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))).
                ** apply lw0_q_of_nat_le_succ.
                ** apply lw0_q_of_nat_le_succ.
             ++ apply lw0_q_of_nat_nonneg. }
  assert (HhalfM : QleT' (q_pow (Qabs q) (2 * Datatypes.S M)
                            / q_fact (2 * Datatypes.S M))
                         ((1#2) * (q_pow (Qabs q) (2 * M)
                                    / q_fact (2 * M)))).
  { assert (E2M : (2 * Datatypes.S M)%nat = Datatypes.S (Datatypes.S (2 * M))).
    { rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * M) 1).
      rewrite (Nat.add_succ_r (2 * M) 0).
      rewrite Nat.add_0_r. reflexivity. }
    rewrite E2M.
    apply (lw0_pitB_conv_tstep (Qabs q) (2 * M)).
    - exact Hqnn.
    - exact (Hr M (Nat.le_refl M)). }
  assert (Ec2h : QeqT (2%Q * (1#2))%Q 1%Q) by (unfold QeqT; cbn; reflexivity).
  apply (qleT'_trans (Qabs (cos_partial (M + D) q - cos_partial M q))
                     (2%Q * ((1#2) * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))))
                     (2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))).
  - apply (qleT'_trans (Qabs (cos_partial (M + D) q - cos_partial M q))
                       (2%Q * (q_pow (Qabs q) (2 * Datatypes.S M)
                                 / q_fact (2 * Datatypes.S M)))
                       (2%Q * ((1#2) * (q_pow (Qabs q) (2 * M)
                                          / q_fact (2 * M))))).
    + apply (lw0_pitB_conv_tail_gen (fun n => cos_partial n q)
                                    (fun n => cos_term (Datatypes.S n) q)
                                    (fun n => q_pow (Qabs q) (2 * Datatypes.S n)
                                                / q_fact (2 * Datatypes.S n))
                                    D M).
      * intros n. reflexivity.
      * intros n. exact (qeqT_imp_qeq _ _ (lw0_pitB_conv_cos_term_abs (Datatypes.S n) q)).
      * intros n. apply lw0_pitB_conv_t_nonneg. exact Hqnn.
      * intros j Hj. exact (Hhalf j Hj).
    + apply (lw0_pitB_conv_mult_le_l 2%Q
               (q_pow (Qabs q) (2 * Datatypes.S M) / q_fact (2 * Datatypes.S M))
               ((1#2) * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))) HhalfM).
      unfold QleT'. reflexivity.
  - apply (qleT'_trans (2%Q * ((1#2) * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))))
                       (q_pow (Qabs q) (2 * M) / q_fact (2 * M))
                       (2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))).
    + apply (qeq_leT' (2%Q * ((1#2) * (q_pow (Qabs q) (2 * M) / q_fact (2 * M))))
                      (q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
    apply qeq_imp_qeqT.
      rewrite (Qmult_assoc 2%Q (1#2) (q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
      rewrite (qeqT_imp_qeq _ _ Ec2h).
      apply (Qmult_1_l (q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
    + apply (qleT'_trans (q_pow (Qabs q) (2 * M) / q_fact (2 * M))
                         (1%Q * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))
                         (2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))).
      * apply (qeq_leT' (q_pow (Qabs q) (2 * M) / q_fact (2 * M))
                        (1%Q * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))).
        apply qeq_imp_qeqT. apply (Qeq_sym _ _ (Qmult_1_l (q_pow (Qabs q) (2 * M)
                                              / q_fact (2 * M)))).
      * apply Qle_to_QleT'. apply Qmult_le_compat_r.
        -- assert (H12 : QltT 1%Q 2%Q) by (unfold QltT, Qlt_bool; reflexivity).
           exact (Qlt_le_weak 1%Q 2%Q (QltT_to_Qlt 1%Q 2%Q H12)).
        -- exact (QleT'_to_Qle _ _
                    (lw0_pitB_conv_t_nonneg (Qabs q) (2 * M) Hqnn)).
Qed.

(* ---------- (gamma) The even-index version of the threshold family: the third gamma-side piece (tstep N:=2j taken with zero shift) ---------- *)

Lemma lw0_pitB_conv_t_vanish_even : forall (c : Q) (eps : Q),
  QleT' 0 c -> QltT 0 eps ->
  sigT (fun M0 : nat => sigT (fun _ : QleT' c (lw0_q_of_nat (Datatypes.S M0)) =>
    forall M : nat, (M0 <= M)%nat ->
    QltT (q_pow c (2 * M) / q_fact (2 * M)) eps)).
Proof.
  intros c eps Hc0 Heps.
  assert (Hnum0 : (0 <= Qnum c)%Z).
  { assert (Hq : Qle 0 c) by exact (QleT'_to_Qle _ _ Hc0).
    unfold Qle in Hq. cbn [Qnum Qden] in Hq. rewrite Z.mul_1_r in Hq. exact Hq. }
  set (t := fun j : nat => q_pow c (2 * j) / q_fact (2 * j)).
  set (M1 := Z.to_nat (Qnum c)).
  assert (Hc1a : Qle c ((Qnum c)#1)).
  { unfold Qle. cbn [Qnum Qden]. rewrite Z.mul_1_r.
    destruct (Z_lt_le_dec 0 (Qnum c)) as [Hpos | Hnonpos].
    - apply (proj1 (Z.le_mul_diag_r (Qnum c) (Z.pos (Qden c)) Hpos)).
      pose proof (Zgt_pos_0 (Qden c)) as Hdp.
      apply (Zlt_le_succ 0). exact (proj1 (Z.gt_lt_iff _ _) Hdp).
    - assert (Hz : Qnum c = 0%Z)
        by (apply Z.le_antisymm; [ exact Hnonpos | exact Hnum0 ]).
      rewrite Hz. apply Z.le_refl. }
  assert (Hc1 : QleT' c (lw0_q_of_nat (Datatypes.S M1))).
  { apply (qleT'_trans c ((Qnum c)#1) (lw0_q_of_nat (Datatypes.S M1))).
    - exact (Qle_to_QleT' _ _ Hc1a).
    - apply (qleT'_trans ((Qnum c)#1) (lw0_q_of_nat M1)
                         (lw0_q_of_nat (Datatypes.S M1))).
      + apply (qeq_leT' ((Qnum c)#1) (lw0_q_of_nat M1)).
      apply qeq_imp_qeqT.
        assert (EZ : Z.of_nat (Z.to_nat (Qnum c)) = Qnum c)
          by (apply Z2Nat.id; exact Hnum0).
        unfold lw0_q_of_nat, M1. rewrite EZ. apply Qeq_refl.
      + apply lw0_q_of_nat_le_succ. }
  assert (Hr : forall j : nat, (M1 <= j)%nat ->
           QleT' (2 * q_pow c 2)
                 (lw0_q_of_nat (Datatypes.S (2 * j))
                  * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))).
  { intros j Hj. exact (lw0_pitB_conv_qthr c M1 j Hc1 Hc0 Hj). }
  assert (HhalfM : forall j : nat, (M1 <= j)%nat -> QleT' (t (Datatypes.S j)) ((1#2) * t j)).
  { intros j Hj. unfold t.
    apply (eq_rect (Datatypes.S (Datatypes.S (2 * j))%nat)
                   (fun n0 : nat => QleT' (q_pow c n0 / q_fact n0)
                                          ((1#2) * (q_pow c (2 * j) / q_fact (2 * j))))).
    - apply (lw0_pitB_conv_tstep c (2 * j) Hc0). exact (Hr j Hj).
    - rewrite Nat.mul_succ_r.
      rewrite (Nat.add_succ_r (2 * j) 1).
      rewrite (Nat.add_succ_r (2 * j) 0).
      rewrite Nat.add_0_r. reflexivity. }
  assert (Heps2 : QltT 0 ((1#2) * eps)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply (QltT_to_Qlt 0%Q (1#2)%Q). unfold QltT. reflexivity.
    - exact (QltT_to_Qlt _ _ Heps). }
  destruct (lw0_pitB_conv_geomscale (t M1) ((1#2) * eps)
             (lw0_pitB_conv_t_nonneg c (2 * M1) Hc0) Heps2) as [L HL].
  exists (M1 + L)%nat.
  assert (Hmono2 : QleT' (lw0_q_of_nat (Datatypes.S M1))
                         (lw0_q_of_nat (Datatypes.S (M1 + L)))).
  { apply (eq_rect (Datatypes.S M1 + L)%nat
                   (fun n0 : nat => QleT' (lw0_q_of_nat (Datatypes.S M1))
                                          (lw0_q_of_nat n0))).
    - apply lw0_q_of_nat_le_add.
    - apply Nat.add_succ_l. }
  exists (qleT'_trans c (lw0_q_of_nat (Datatypes.S M1))
                        (lw0_q_of_nat (Datatypes.S (M1 + L))) Hc1 Hmono2).
  intros M HM.
  assert (HMe : (M1 <= M)%nat).
  { apply (Nat.le_trans M1 (M1 + L) M).
    - apply Nat.le_add_r.
    - exact HM. }
  assert (HMm : (L <= M - M1)%nat).
  { rewrite Nat.add_comm in HM. exact (Nat.le_add_le_sub_r L M M1 HM). }
  assert (Hdec : QleT' (t M) (q_pow (1#2) L * t M1)).
  { assert (E1 : (M1 + (M - M1))%nat = M)
      by (rewrite Nat.add_comm; apply Nat.sub_add; exact HMe).
    apply (eq_rect (M1 + (M - M1))%nat
                  (fun n0 : nat => QleT' (t n0) (q_pow (1#2) L * t M1))).
    - apply (qleT'_trans (t ((M1 + (M - M1))%nat))
                         (t M1 * q_pow (1#2) ((M - M1)%nat))
                         (q_pow (1#2) L * t M1)).
      + exact (lw0_pitB_conv_half_iter t (M - M1) M1 HhalfM).
      + apply (qleT'_trans (t M1 * q_pow (1#2) ((M - M1)%nat))
                           (q_pow (1#2) ((M - M1)%nat) * t M1)
                           (q_pow (1#2) L * t M1)).
        * apply (qeq_leT' (t M1 * q_pow (1#2) ((M - M1)%nat))
                          (q_pow (1#2) ((M - M1)%nat) * t M1)).
        apply qeq_imp_qeqT.
          exact (Qmult_comm (t M1) (q_pow (1#2) ((M - M1)%nat))).
        * apply Qle_to_QleT'. apply Qmult_le_compat_r.
          -- exact (QleT'_to_Qle _ _
                      (lw0_pitB_conv_half_mono (M - M1) L HMm)).
          -- exact (QleT'_to_Qle _ _
                      (lw0_pitB_conv_t_nonneg c (2 * M1) Hc0)).
    - exact E1. }
  assert (Hchain : QleT' (t M) ((1#2) * eps)).
  { apply (qleT'_trans (t M)
                       (q_pow (1#2) L * t M1)
                       ((1#2) * eps)).
    - exact Hdec.
    - apply (qleT'_trans (q_pow (1#2) L * t M1)
                         (q_pow (1#2) L * (q_pow (2#1) L * ((1#2) * eps)))
                         ((1#2) * eps)).
      + apply (lw0_pitB_conv_mult_le_l (q_pow (1#2) L) (t M1)
                 (q_pow (2#1) L * ((1#2) * eps)) HL).
        apply q_pow_nonneg.
        assert (H2p : QleT' 0 (2#1)%Q) by (unfold QleT'; reflexivity).
        exact H2p.
      + apply (qeq_leT' (q_pow (1#2) L * (q_pow (2#1) L * ((1#2) * eps)))
                        ((1#2) * eps)).
      apply qeq_imp_qeqT.
        assert (Ec12 : QeqT ((1#2) * (2#1))%Q 1%Q)
          by (unfold QeqT; cbn; reflexivity).
        rewrite (Qmult_assoc (q_pow (1#2) L) (q_pow (2#1) L) ((1#2) * eps)).
        rewrite (lw0_q_pow_mult (1#2) (2#1) L).
        rewrite (qeqT_imp_qeq _ _ Ec12).
        rewrite (lw0_q_pow_one L).
        apply Qmult_1_l. }
  apply (lw0_leT'_ltT_trans (t M) ((1#2) * eps) eps).
  + exact Hchain.
  + apply Qlt_to_QltT.
    apply (Qlt_le_trans ((1#2) * eps) (1%Q * eps) eps).
    * apply (Qmult_lt_compat_r (1#2)%Q 1%Q eps).
      -- exact (QltT_to_Qlt _ _ Heps).
      -- apply (QltT_to_Qlt 0%Q 1%Q). unfold QltT. reflexivity.
    * apply QleT'_to_Qle. apply (qeq_leT' (1%Q * eps) eps).
apply qeq_imp_qeqT. apply (Qmult_1_l eps).

Qed.

(* ---------- (gamma) Lemma two final form: the Cauchy-tail eps witness of γ_M → cos ---------- *)

Lemma lw0_pitB_conv_cos_vanish : forall (q : Q) (eps : Q), QltT 0 eps ->
  sigT (fun M0 : nat => forall M N : nat, (M0 <= M)%nat -> (M <= N)%nat ->
    QltT (Qabs (cos_partial N q - cos_partial M q)) eps).
Proof.
  intros q eps Heps.
  assert (Hqnn : QleT' 0 (Qabs q))
    by (apply Qle_to_QleT'; apply Qabs_nonneg).
  assert (Hq4 : QltT 0 ((1#4) * eps)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply (QltT_to_Qlt 0%Q (1#4)%Q). unfold QltT. reflexivity.
    - exact (QltT_to_Qlt _ _ Heps). }
  destruct (lw0_pitB_conv_t_vanish_even (Qabs q) ((1#4) * eps) Hqnn Hq4)
    as [M0 [HcM0 HM0]].
  exists M0. intros M N HM HN.
  assert (Ed : N%nat = (M + (N - M))%nat)
    by (symmetry; rewrite Nat.add_comm; apply Nat.sub_add; exact HN).
  apply (eq_rect (M + (N - M))%nat
                 (fun n0 : nat => QltT (Qabs (cos_partial n0 q - cos_partial M q)) eps)).
  - apply (lw0_leT'_ltT_trans
             (Qabs (cos_partial (M + (N - M)) q - cos_partial M q))
             (2 * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))
             eps).
    + exact (lw0_pitB_conv_cos_tail q M (N - M)
               (fun j Hj => lw0_pitB_conv_qthr (Qabs q) M0 j HcM0
                               Hqnn (Nat.le_trans M0 M j HM Hj))).
    + assert (Hlt1 : QltT (q_pow (Qabs q) (2 * M) / q_fact (2 * M)
                            + q_pow (Qabs q) (2 * M) / q_fact (2 * M))
                           (((1#4) * eps) + ((1#4) * eps))).
      { apply Qlt_to_QltT. apply Qplus_lt_compat;
          [ apply QltT_to_Qlt; exact (HM0 M HM)
          | apply QltT_to_Qlt; exact (HM0 M HM) ]. }
      assert (Ec2 : QeqT 2%Q (1%Q + 1%Q)) by (unfold QeqT; cbn; reflexivity).
      assert (E2c : QeqT (2%Q * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))
                         (q_pow (Qabs q) (2 * M) / q_fact (2 * M)
                          + q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
      { apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ Ec2).
        rewrite (Qmult_plus_distr_l 1%Q 1%Q
                   (q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
        rewrite (Qmult_1_l (q_pow (Qabs q) (2 * M) / q_fact (2 * M))).
        apply Qeq_refl. }
      assert (E3c : QeqT (((1#4) * eps) + ((1#4) * eps)) ((1#2) * eps)).
      { apply qeq_imp_qeqT.
        transitivity (((1#4) + (1#4))%Q * eps).
        - rewrite <- (Qmult_plus_distr_l (1#4) (1#4) eps). apply Qeq_refl.
        - assert (Ec24s : QeqT ((1#4) + (1#4))%Q (1#2))
            by (unfold QeqT; cbn; reflexivity).
          apply (Qmult_comp ((1#4) + (1#4))%Q (1#2)%Q
                   (qeqT_imp_qeq _ _ Ec24s) eps%Q eps%Q).
          apply Qeq_refl. }
      assert (Hlt2T : QltT ((1#2) * eps) eps).
      { apply Qlt_to_QltT.
        apply (Qlt_le_trans ((1#2) * eps) (1%Q * eps) eps).
        * apply (Qmult_lt_compat_r (1#2)%Q 1%Q eps).
          -- exact (QltT_to_Qlt _ _ Heps).
          -- apply (QltT_to_Qlt 0%Q 1%Q). unfold QltT. reflexivity.
        * apply QleT'_to_Qle. apply (qeq_leT' (1%Q * eps) eps).
          apply qeq_imp_qeqT. apply (Qmult_1_l eps). }
      apply Qlt_to_QltT.
      apply (Qlt_le_trans (2%Q * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))
                          ((1#2) * eps) eps).
      * apply QltT_to_Qlt.
        apply (lw0_pitB_conv_qeqL_ltT
                 (2%Q * (q_pow (Qabs q) (2 * M) / q_fact (2 * M)))
                 (q_pow (Qabs q) (2 * M) / q_fact (2 * M)
                  + q_pow (Qabs q) (2 * M) / q_fact (2 * M))
                 ((1#2) * eps) E2c).
        apply (lw0_pitB_conv_qeqR_ltT
                 (q_pow (Qabs q) (2 * M) / q_fact (2 * M)
                  + q_pow (Qabs q) (2 * M) / q_fact (2 * M))
                 (((1#4) * eps) + ((1#4) * eps)) ((1#2) * eps) Hlt1 E3c).
      * exact (Qlt_le_weak ((1#2) * eps) eps
                 (QltT_to_Qlt ((1#2) * eps) eps Hlt2T)).
  - exact (eq_sym Ed).
Qed.

(* ---------- (gamma) The pwi pairing-tail weight engine + the two pair pieces (zero direct Prop; the τ_M obligation form QleT' (pwi τ 0 c) (Wg * t_M)) ---------- *)

(* pwi p k c := Σ_j |p_j|·|c|^{j+1}/(k+j+1), the term-by-term dominating weight of |c·eval(ai p k)(c)|. *)
Fixpoint lw0_pitB_conv_pwi (p : QPoly) (k : nat) (c : Q) : Q :=
  match p with
  | nil => 0%Q
  | cons a p' => Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                 + Qabs c * lw0_pitB_conv_pwi p' (Datatypes.S k) c
  end.

Lemma lw0_pitB_conv_pwi_step : forall (a : Q) (p : QPoly) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi (cons a p) k c)
       (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
        + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
Proof.
  intros a p k c. apply qeq_imp_qeqT. reflexivity.
Qed.

Lemma lw0_pitB_conv_pwi_scalar : forall (a : Q) (p : QPoly) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi (qpoly_scalar a p) k c)
       (Qabs a * lw0_pitB_conv_pwi p k c).
Proof.
  intros a p. induction p as [| b p IH]; intros k c.
  - change (lw0_pitB_conv_pwi (qpoly_scalar a nil) k c) with 0%Q.
    change (lw0_pitB_conv_pwi nil k c) with 0%Q.
    apply qeq_imp_qeqT. ring.
  - change (lw0_pitB_conv_pwi (qpoly_scalar a (cons b p)) k c)
      with (Qabs (a * b) * (Qabs c / lw0_q_of_nat (Datatypes.S k))
            + Qabs c * lw0_pitB_conv_pwi (qpoly_scalar a p) (Datatypes.S k) c).
    change (Qabs a * lw0_pitB_conv_pwi (cons b p) k c)
      with (Qabs a * (Qabs b * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                       + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c)).
    apply qeq_imp_qeqT.
    rewrite Qabs_Qmult.
    rewrite (qeqT_imp_qeq _ _ (IH (Datatypes.S k) c)).
    ring.
Qed.

Lemma lw0_pitB_conv_pwi_opp : forall (p : QPoly) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi (qpoly_scalar (-1)%Q p) k c)
       (lw0_pitB_conv_pwi p k c).
Proof.
  intros p k c. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_pwi_scalar (-1)%Q p k c)).
  assert (Ec1 : QeqT (Qabs (-1)%Q) 1%Q) by (unfold QeqT; cbn; reflexivity).
  rewrite (qeqT_imp_qeq _ _ Ec1).
  apply (Qmult_1_l (lw0_pitB_conv_pwi p k c)).
Qed.

Lemma lw0_pitB_conv_pwi_add_le : forall (p q : QPoly) (k : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi (qpoly_add p q) k c)
        (lw0_pitB_conv_pwi p k c + lw0_pitB_conv_pwi q k c).
Proof.
  intro p. induction p as [| a p IH]; intros q k c.
  - change (lw0_pitB_conv_pwi (qpoly_add nil q) k c)
      with (lw0_pitB_conv_pwi q k c).
    change (lw0_pitB_conv_pwi nil k c) with 0%Q.
    apply (qeq_leT' (lw0_pitB_conv_pwi q k c) (0%Q + lw0_pitB_conv_pwi q k c)).
    apply qeq_imp_qeqT.
    rewrite Qplus_0_l. apply Qeq_refl.
  - destruct q as [| b q'].
    + change (lw0_pitB_conv_pwi (qpoly_add (cons a p) nil) k c)
        with (lw0_pitB_conv_pwi (cons a p) k c).
      change (lw0_pitB_conv_pwi nil k c) with 0%Q.
      apply (qeq_leT' (lw0_pitB_conv_pwi (cons a p) k c)
                      (lw0_pitB_conv_pwi (cons a p) k c + 0%Q)).
      apply qeq_imp_qeqT.
      rewrite Qplus_0_r. apply Qeq_refl.
    + assert (HH0 : QleT' 0 (Qabs c / lw0_q_of_nat (Datatypes.S k))).
      { apply Qle_to_QleT'. apply Qmult_le_0_compat.
        - apply Qabs_nonneg.
        - apply Qinv_le_0_compat. apply Qlt_le_weak.
          apply (Qlt_le_trans 0%Q 1%Q (lw0_q_of_nat (Datatypes.S k))).
          + apply QltT_to_Qlt. unfold QltT. reflexivity.
          + apply QleT'_to_Qle. apply lw0_q_of_nat_ge_one. }
      change (lw0_pitB_conv_pwi (qpoly_add (cons a p) (cons b q')) k c)
        with (Qabs (a + b) * (Qabs c / lw0_q_of_nat (Datatypes.S k))
              + Qabs c * lw0_pitB_conv_pwi (qpoly_add p q') (Datatypes.S k) c).
      change (lw0_pitB_conv_pwi (cons a p) k c)
        with (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
              + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
      change (lw0_pitB_conv_pwi (cons b q') k c)
        with (Qabs b * (Qabs c / lw0_q_of_nat (Datatypes.S k))
              + Qabs c * lw0_pitB_conv_pwi q' (Datatypes.S k) c).
      apply (qleT'_trans
               (Qabs (a + b) * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                + Qabs c * lw0_pitB_conv_pwi (qpoly_add p q') (Datatypes.S k) c)
               ((Qabs a + Qabs b) * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                + (Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c
                   + Qabs c * lw0_pitB_conv_pwi q' (Datatypes.S k) c))
               (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c
                + (Qabs b * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                   + Qabs c * lw0_pitB_conv_pwi q' (Datatypes.S k) c))).
      * apply Qle_to_QleT'. apply Qplus_le_compat.
        -- apply Qmult_le_compat_r.
           ++ exact (Qabs_triangle a b).
           ++ exact (QleT'_to_Qle _ _ HH0).
        -- apply QleT'_to_Qle.
           apply (qleT'_trans
             (Qabs c * lw0_pitB_conv_pwi (qpoly_add p q') (Datatypes.S k) c)
             (Qabs c * (lw0_pitB_conv_pwi p (Datatypes.S k) c
                       + lw0_pitB_conv_pwi q' (Datatypes.S k) c))
             (Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c
             + Qabs c * lw0_pitB_conv_pwi q' (Datatypes.S k) c)).
           ++ apply (lw0_pitB_conv_mult_le_l (Qabs c)
                    (lw0_pitB_conv_pwi (qpoly_add p q') (Datatypes.S k) c)
                    (lw0_pitB_conv_pwi p (Datatypes.S k) c
                     + lw0_pitB_conv_pwi q' (Datatypes.S k) c)
                    (IH q' (Datatypes.S k) c)).
              apply Qle_to_QleT'. apply Qabs_nonneg.
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

Lemma lw0_pitB_conv_pwi_mul_le : forall (a : Q) (f g : QPoly) (k : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi (qpoly_mul (cons a f) g) k c)
        (Qabs a * lw0_pitB_conv_pwi g k c
         + Qabs c * lw0_pitB_conv_pwi (qpoly_mul f g) (Datatypes.S k) c).
Proof.
  intros a f g k c.
  change (qpoly_mul (cons a f) g)
    with (qpoly_add (qpoly_scalar a g) (cons 0 (qpoly_mul f g))).
  apply (qleT'_trans
           (lw0_pitB_conv_pwi
              (qpoly_add (qpoly_scalar a g) (cons 0 (qpoly_mul f g))) k c)
           (lw0_pitB_conv_pwi (qpoly_scalar a g) k c
            + lw0_pitB_conv_pwi (cons 0 (qpoly_mul f g)) k c)
           (Qabs a * lw0_pitB_conv_pwi g k c
            + Qabs c * lw0_pitB_conv_pwi (qpoly_mul f g) (Datatypes.S k) c)).
  - exact (lw0_pitB_conv_pwi_add_le (qpoly_scalar a g)
             (cons 0 (qpoly_mul f g)) k c).
  - change (lw0_pitB_conv_pwi (cons 0 (qpoly_mul f g)) k c)
      with (Qabs 0 * (Qabs c / lw0_q_of_nat (Datatypes.S k))
            + Qabs c * lw0_pitB_conv_pwi (qpoly_mul f g) (Datatypes.S k) c).
    apply (qeq_leT'
             (lw0_pitB_conv_pwi (qpoly_scalar a g) k c
              + (Qabs 0 * (Qabs c / lw0_q_of_nat (Datatypes.S k))
                 + Qabs c * lw0_pitB_conv_pwi (qpoly_mul f g) (Datatypes.S k) c))
             (Qabs a * lw0_pitB_conv_pwi g k c
              + Qabs c * lw0_pitB_conv_pwi (qpoly_mul f g) (Datatypes.S k) c)).
    apply qeq_imp_qeqT.
    + rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_pwi_scalar a g k c)).
      assert (Ec0 : QeqT (Qabs 0%Q) 0%Q) by (unfold QeqT; cbn; reflexivity).
      rewrite (qeqT_imp_qeq _ _ Ec0).
      ring.
Qed.

Lemma lw0_pitB_conv_pwi_ai_le : forall (p : QPoly) (k : nat) (c : Q),
  QleT' (Qabs (c * qpoly_eval (lw0_qp_ai p k) c))
        (lw0_pitB_conv_pwi p k c).
Proof.
  intro p. induction p as [| a p IH]; intros k c.
  - change (lw0_pitB_conv_pwi nil k c) with 0%Q.
    apply (qeq_leT' (Qabs (c * qpoly_eval (lw0_qp_ai nil k) c)) 0%Q).
    apply qeq_imp_qeqT.
    change (qpoly_eval (lw0_qp_ai nil k) c) with 0%Q.
    rewrite (Qmult_0_r c). apply Qeq_refl.
  - assert (Hltpos : Qlt 0 ((Z.of_nat (Datatypes.S k) # 1)%Q)).
    { apply (Qlt_le_trans 0%Q 1%Q ((Z.of_nat (Datatypes.S k) # 1)%Q)).
      - apply QltT_to_Qlt. unfold QltT. reflexivity.
      - exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one k)). }
    change (lw0_pitB_conv_pwi (cons a p) k c)
      with (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
            + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
    apply (qleT'_trans
             (Qabs (c * qpoly_eval (lw0_qp_ai (cons a p) k) c))
             (Qabs (c * (a / (Z.of_nat (Datatypes.S k) # 1)%Q))
              + Qabs (c * (c * qpoly_eval (lw0_qp_ai p (Datatypes.S k)) c)))
             (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
              + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c)).
    + apply Qle_to_QleT'.
      rewrite (lw0_qp_ai_cons_eval a p k c).
      assert (Esplit : c * (a / (Z.of_nat (Datatypes.S k) # 1)%Q
                            + c * qpoly_eval (lw0_qp_ai p (Datatypes.S k)) c)
                     == c * (a / (Z.of_nat (Datatypes.S k) # 1)%Q)
                      + c * (c * qpoly_eval (lw0_qp_ai p (Datatypes.S k)) c)) by ring.
      rewrite (Qabs_wd _ _ Esplit).
      apply Qabs_triangle.
    + apply Qle_to_QleT'. apply Qplus_le_compat.
      * assert (Ehead : Qabs (c * (a * / (Z.of_nat (Datatypes.S k) # 1)%Q))
                        == Qabs a * (Qabs c * / (Z.of_nat (Datatypes.S k) # 1)%Q)).
        { rewrite Qabs_Qmult, Qabs_Qmult.
          rewrite (lw0_Qabs_pos_eq (Qinv ((Z.of_nat (Datatypes.S k) # 1)%Q)))
            by (apply Qle_to_QleT'; apply Qinv_le_0_compat;
                apply Qlt_le_weak; exact Hltpos).
          ring. }
        unfold Qdiv, lw0_q_of_nat.
        rewrite Ehead. apply Qle_refl.
      * rewrite Qabs_Qmult.
        apply QleT'_to_Qle.
        apply (lw0_pitB_conv_mult_le_l (Qabs c)
                 (Qabs (c * qpoly_eval (lw0_qp_ai p (Datatypes.S k)) c))
                 (lw0_pitB_conv_pwi p (Datatypes.S k) c)
                 (IH (Datatypes.S k) c)).
        apply Qle_to_QleT'. apply Qabs_nonneg.
Qed.


Lemma lw0_pitB_conv_pair_weight_bound : forall (f g : QPoly) (q : Q),
  QleT' (Qabs (lw0_qp_pair f g q))
        (lw0_pitB_conv_pwi (qpoly_mul f g) 0 q).
Proof.
  intros f g q.
  apply (qleT'_trans (Qabs (lw0_qp_pair f g q))
                     (Qabs (q * qpoly_eval (lw0_qp_ai (qpoly_mul f g) 0) q))
                     (lw0_pitB_conv_pwi (qpoly_mul f g) 0 q)).
  - apply qeq_leT'. apply qeq_imp_qeqT.
    unfold lw0_qp_pair, lw0_qp_antideriv. cbn [qpoly_eval].
    apply Qabs_wd. ring.
  - exact (lw0_pitB_conv_pwi_ai_le (qpoly_mul f g) 0 q).
Qed.

Lemma lw0_pitB_conv_pair_vanish : forall (tau : nat -> QPoly) (Wg c eps : Q),
  QleT' 0 c -> QltT 0 eps -> QltT 0 Wg ->
  (forall M : nat,
     QleT' (lw0_pitB_conv_pwi (tau M) 0 c)
           (Wg * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))) ->
  sigT (fun M0 : nat => forall M : nat, (M0 <= M)%nat ->
    QltT (Qabs (c * qpoly_eval (lw0_qp_ai (tau M) 0) c)) eps).
Proof.
  intros tau Wg c eps Hc0 Heps HWg Hob.
  assert (Hne : Wg == 0%Q -> False)
    by (intros Hw0; exact (match qltT_not_eq_zero Wg HWg (qeq_imp_qeqT _ _ Hw0) with end)).
  assert (HepsW : QltT 0 (eps * / Wg)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - exact (QltT_to_Qlt _ _ Heps).
    - apply Qinv_lt_0_compat. exact (QltT_to_Qlt _ _ HWg). }
  destruct (lw0_pitB_conv_t_vanish c (eps * / Wg)%Q Hc0 HepsW)
    as [M0 [_ HM0]].
  exists M0. intros M HM.
  specialize (HM0 M HM).
  apply (lw0_leT'_ltT_trans
           (Qabs (c * qpoly_eval (lw0_qp_ai (tau M) 0) c))
           (Wg * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
           eps).
  - apply (qleT'_trans
             (Qabs (c * qpoly_eval (lw0_qp_ai (tau M) 0) c))
             (lw0_pitB_conv_pwi (tau M) 0 c)
             (Wg * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))).
    + exact (lw0_pitB_conv_pwi_ai_le (tau M) 0 c).
    + exact (Hob M).
  - apply (lw0_pitB_conv_qeqR_ltT
             (Wg * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
             (eps * / Wg * Wg)%Q eps).
    + apply (lw0_pitB_conv_qeqL_ltT
               (Wg * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M))))
               (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)) * Wg)
               (eps * / Wg * Wg)%Q).
      * apply qeq_imp_qeqT. apply Qmult_comm.
      * apply Qlt_to_QltT.
        apply (Qmult_lt_compat_r
                 (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))
                 (eps * / Wg)%Q Wg).
        -- exact (QltT_to_Qlt _ _ HWg).
        -- exact (QltT_to_Qlt _ _ HM0).
    + apply qeq_imp_qeqT.
      rewrite <- Qmult_assoc, (Qmult_comm (/ Wg)%Q Wg), (Qmult_inv_r Wg Hne).
      apply (Qmult_1_r eps).
Qed.

(* ---------- With-block PA anchor (N_beta = 35 = 25 declared + the ten pwi pieces appended name by name; the decision-package anchor count 198 + N_beta supply) ---------- *)
Print Assumptions lw0_pitB_conv_lw0_succ.
Print Assumptions lw0_pitB_conv_mult_le_l.
Print Assumptions lw0_pitB_conv_pow2_ge.
Print Assumptions lw0_pitB_conv_half_le1.
Print Assumptions lw0_pitB_conv_half_mono.
Print Assumptions lw0_pitB_conv_pow_fact_domin.
Print Assumptions lw0_pitB_conv_div_mul_cancel.
Print Assumptions lw0_pitB_conv_geomscale.
Print Assumptions lw0_pitB_conv_qabs_pow.
Print Assumptions lw0_pitB_conv_m1_cases.
Print Assumptions lw0_pitB_conv_t_nonneg.
Print Assumptions lw0_pitB_conv_tstep.
Print Assumptions lw0_pitB_conv_tail_gen.
Print Assumptions lw0_pitB_conv_sin_term_abs.
Print Assumptions lw0_pitB_conv_sin_tail.
Print Assumptions lw0_pitB_conv_half_iter.
Print Assumptions lw0_pitB_conv_qthr.
Print Assumptions lw0_pitB_conv_qeqL_ltT.
Print Assumptions lw0_pitB_conv_qeqR_ltT.
Print Assumptions lw0_pitB_conv_t_vanish.
Print Assumptions lw0_pitB_conv_sin_vanish.
Print Assumptions lw0_pitB_conv_cos_term_abs.
Print Assumptions lw0_pitB_conv_cos_tail.
Print Assumptions lw0_pitB_conv_t_vanish_even.
Print Assumptions lw0_pitB_conv_cos_vanish.
Print Assumptions lw0_pitB_conv_pwi.
Print Assumptions lw0_pitB_conv_pwi_step.
Print Assumptions lw0_pitB_conv_pwi_scalar.
Print Assumptions lw0_pitB_conv_pwi_opp.
Print Assumptions lw0_pitB_conv_pwi_add_le.
Print Assumptions lw0_pitB_conv_pwi_mul_le.
Print Assumptions lw0_pitB_conv_pwi_ai_le.
Print Assumptions lw0_qp_pair.
Print Assumptions lw0_pitB_conv_pair_weight_bound.
Print Assumptions lw0_pitB_conv_pair_vanish.



(* [Provenance] The base = the whole sandbox file _tlw175 LW0PiIrrational.v, 6,577 lines, md5
   2b104ee962b90d9a4129fe593d13249d (recorded equal before and after the cp into _tlw183_sbx).
   Placement anchor = after the _tlw175 block (Print Assumptions lw0_Ktel_num22) and before the
   main-statement archive area; no existing-line changes and no Separate Extraction list changes with the
   block (this block adds no new computable names). *)
(* [Mathematical verdict (measured in this segment)] The classical decomposition identity
   I(q)=F(0)-cos q·F(q)+sin q·F'(q) (I(q)= integral from 0 to q of f_n·sin, F=Σ(-1)^j f^(2j)) is
   confirmed by two independent hand computations: at (a,b,n,q)=(1,1,2,1), I(1)≈0.00786 agrees with
   11-11·cos1-6·sin1≈0.007849 (F(0)=11, F(1)=11, F'(1)=-6; K=F(0)+F(q)=22). At q=1 (no pi premise)
   I(1)≈0.00786 ≠ 22 = K, so the premise-free transport statement is false, re-confirming the
   counterexample ruling of _tlw175; under the pi condition (sin q=0 and cos q=-1),
   I(q)=F(0)+F(q)=K closes. *)
(* [Verbatim archive of the two transport statements (the final-assembly consumption form; the proof
   bodies are not landed = a loud missing-supply declaration; no false statements, no admitted literals,
   following the _tlw175 precedent)]
   [The vm_compute verdict of this segment (measured at n=2, b=1, q=1)]: lw0_Wb 1 1 2 0 = 1/240, while
   the first term of the integral of f_2·sin = (1/2)·B(4,3)·1 = 1/120, hence Wb_j = 1/q_fact n times the
   true series term (Wb_1 = 1/4032 = (-1/2016)/2 by the same token; the _tlw173 measurement 0.00392
   matches the truncated altsum Wb partial sum against I(1)/2 = 0.00393). The transport statement must
   therefore carry the / q_fact n normalization on the K side.
   Statement one (the transport body):
   Lemma lw0_pi_transport_Wb_Ktel : forall (B q : Q) (n : nat)
     (Hc : cauchy (fun m : nat => altsum (lw0_Wb B q n) m)),
     real_eq real_pi_geom (real_const (Qnum q # Zpos (Qden q))) ->
     real_eq (lw0_L_of_seq (lw0_Wb B q n) Hc)
             (lw0_L_of_seq (lw0_Ktel_seq (Qnum q) (Zpos (Qden q)) n)
                           (lw0_Ktel_cauchy (Qnum q) (Zpos (Qden q)) n)).
   (Variant: the real_eq form of L(Wb) and real_const (lw0_K a' b' n / q_fact n):
   one of the two forms, depending on whether the Ktel side multiplies q_fact n in step; to be fixed once
   the normalization bridge is pinned.)
   Statement two (the composite corollary, the K side with the q_fact n normalization, the
   final-assembly consumption-form candidate):
   Lemma lw0_pi_transport_Wb_K : forall (B q : Q) (n : nat)
     (Hc : cauchy (fun m : nat => altsum (lw0_Wb B q n) m)),
     real_eq real_pi_geom (real_const (Qnum q # Zpos (Qden q))) ->
     real_eq (lw0_L_of_seq (lw0_Wb B q n) Hc)
             (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)).
   [Index-face warning (loud; the first issue of the follow-up pieces)]: the self-consistency of the
   integer carrying position of Kq under the K/n! normalization (lw0_K_integer gives K=(w#1); K/n! need
   not be integral) with the gate wiring of the main statement is not pinned; the normalization bridge
   between the /n! of the Wb definition face and the Ktel/K faces (without /n!) (multiplying the Wb side
   by q_fact n, or changing the base of the L object) must be pinned before filling; coarse pairing is
   forbidden.) *)
(* [Cross-check against the _tlw174 pre-run Hconn (final-assembly verification)] Hconn (Variable):
   forall (B q : Q) (n : nat) (Hc : cauchy ...),
   real_eq (lw0_L_of_seq (lw0_Wb B q n) Hc) (real_const Kq).
   Final-assembly substitution: Hconn := fun B q n Hc =>
   lw0_pi_transport_Wb_K B q n Hc Hpi (the pi premise threads through to the main-statement assumption
   position Hpi: real_eq real_pi_geom (real_const (a / b)), which differs from the Variable face by one
   assumption argument only); instantiate B:=Qabs b, q:=a/b, n:=lw0_n_select (10*d0) 0%nat, Hc:=the
   step-2 Cauchy face (lw0_pi_chain_L_cauchy (Qabs b) (a/b) (10*d0) 0 Hab Hq0 Hq103) and
   Kq:=lw0_K (Qnum (a/b)) (Zpos (Qden (a/b))) (lw0_n_select (10*d0) 0) (the integer witness
   lw0_K_integer comes along); the six-step wiring of _tlw174 (steps 1 / 3+4 / supply 3 / the gate) is
   unchanged. *)

(* ---- The pi-condition corollary brick (a green piece of this segment): 1 + cos q == 0 (the Real
   layer) ----
   The first brick of the Real-layer assembly of the decomposition identity: the pi premise is lowered
   by lw0_cos_endpoint_transport to cos q = -1, then closed as 1 + cos q == 0 by the two-sided Real
   congruence piece lw0_sin_plus_eq_compat. The sin q == 0 side is already on file
   (lw0_sin_endpoint_transport green). *)

Lemma lw0_real_const_refl : forall c : Q, real_eq (real_const c) (real_const c).
Proof.
  intros c. apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT. cbn [projT1 real_const]. ring.
Qed.

Lemma lw0_one_plus_neg_one_zero :
  real_eq (real_plus (real_const 1) (real_const (-1)%Q)) (real_const 0).
Proof.
  apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_const 1) (real_const (-1)%Q) n)),
          (qeqT_imp_qeq _ _ (real_opp_proj (real_const (-1)%Q) n)),
          (qeqT_imp_qeq _ _ (real_const_proj 1 n)),
          (qeqT_imp_qeq _ _ (real_const_proj (-1)%Q n)),
          (qeqT_imp_qeq _ _ (real_const_proj 0 n)).
  ring.
Qed.

Lemma lw0_pi_one_plus_cos_zero : forall a b : Q,
  real_eq real_pi_geom (real_const (a / b)) ->
  real_eq (real_plus (real_const 1) (cauchy_real_cos (real_const (a / b))))
          (real_const 0).
Proof.
  intros a b Hp.
  apply (real_eq_trans
    (real_plus (real_const 1) (cauchy_real_cos (real_const (a / b))))
    (real_plus (real_const 1) (real_const (-1)%Q))
    (real_const 0)).
  - apply lw0_sin_plus_eq_compat.
    + apply lw0_real_const_refl.
    + apply lw0_cos_endpoint_transport. exact Hp.
  - exact lw0_one_plus_neg_one_zero.
Qed.

Print Assumptions lw0_real_const_refl.
Print Assumptions lw0_one_plus_neg_one_zero.
Print Assumptions lw0_pi_one_plus_cos_zero.

(* ================= Section 6 final segment 4: the normalization bridge + reinforced domination (_tlw190) construction face ================= *)
(* [Provenance] The base = the whole sandbox file _tlw183 LW0PiIrrational.v, 6,662 lines, md5
   a52dad5a5126c53aef8a3b2bff41697a (recorded equal before and after the cp into _tlw190_sbx).
   Placement anchor = after the _tlw183 block (Print Assumptions lw0_pi_one_plus_cos_zero) and before
   the main-statement archive area; zero existing-line changes and zero Separate Extraction list changes
   with the block (every new name of this block is a Lemma, pure proof face, no new computable definition
   names).
   Namespace: lw0_pitS_* (the pi transport Scale bridge face) + the Part-B main name lw0_pi_w0n_lt1.
   [Arch-1 calibration (per the verdict of _tlw183: each lw0_Wb term = 1/q_fact n times a series term of
   the integral of f_n·sin, so under the pi condition L(Wb) = K/q_fact n, not K)] The bounded object is
   changed to the scaled sequence Wb' := fun j => q_fact n * lw0_Wb b q n j (termwise Q multiplication,
   Cauchy preserved):
   Part A(a) the normalization bridge = termwise linearity of altsum (Q level) + Cauchy preserved under
   positive scaling + the Real-layer bridge
   real_eq (L(Wb')) (real_mult (real_const (q_fact n)) (L(Wb)))
   (the pointwise real_mult form; landed green at zero cost after surveying S02 real_mult_proj);
   Part A(b) the final-assembly composite form = scale-up after the statement-two transport and q_fact
   elimination, decomposed into three statements:
   S1 = lw0_pitS_scale_const (const-transport, green), S2 = the archived statement two of _tlw183 (the
   transport supply donor; this block closes it first at an assumption position via the conditional
   assembly piece lw0_pitS_compose_Wbn_K), S3 = lw0_pitS_qfact_elim (Q-level elimination, green).
   Self-consistency of the integer position of Kq: the RHS of the final-assembly composite form takes
   real_const (lw0_K a' b' n) directly (no /n!); the whole /n! is absorbed by the q_fact n of the Wb'
   numerator side, and the (w#1) carrying position of lw0_K_integer remains usable as is.
   [Numerical-first record (the vm_compute hard evidence of the green pieces lw0_pitS_num_* of this
   block)] (1,1,n) j=0 scaled value q_fact n·Wb_0: for n=2 gives 1/120, and for n=3, n=5, n=42 (the
   lw0_n_select (10·1) 0 of d=1, k=0) all < 1; the two states of the bridge: altsum Wb' 3 == 2·altsum
   Wb 3 and Wb 3 == (1/2)·Wb' 3 (omitting the factor q_fact n halves it wrongly; both states checked);
   the two states of the elimination: q_fact 2·(lw0_K 1 1 2 / q_fact 2) == lw0_K 1 1 2 == 22.
   [Part-B route (reinforced domination = the q_fact numerator-side upgrade of segment 3, W'_0 < 1)]
   The closed form q_fact n·Wb_0 == b^n·q^(2n+2)·(n+1)!/(2n+2)!, via the factor table of
   lw0_q_fact_split ((2n+2)! = (n+1)!·(n+2)···(2n+2)) and the tail-segment power lower bound
   lw0_fact_range_ge_pow, is pressed to d^n·(100/9)^(S n)/(n+2)^(S n), then via the (5/9) linear ratio
   q_of_nat d·(100/9) <= (5/9)·(n+2) (implied by 20d <= n+2, implied by n = 22+2·max k (10d)
   >= 22+20d) and the closed numerical anchors (5/9)^n <= 5/9 and 500/81 < 24 <= n+2 it ends below 1. *)

(* ---- Q-level small pieces ---- *)

Lemma lw0_pitS_qne0_of_pos : forall x : Q, QltT 0 x -> ~ (x == 0).
Proof.
  intros x H Hz. exact (Qlt_not_eq 0 x (QltT_to_Qlt 0 x H) (Qeq_sym x 0 Hz)).
Qed.

Lemma lw0_pitS_q_pow_ne0 : forall (x : Q) (n : nat), ~ (x == 0) -> ~ (q_pow x n == 0).
Proof.
  intros x n H0. induction n as [|n IH].
  - intro Hz. vm_compute in Hz. discriminate.
  - intro Hz. destruct (Qmult_integral x (q_pow x n) Hz) as [Hx | Hx];
      [ exact (H0 Hx) | exact (IH Hx) ].
Qed.

Lemma lw0_pitS_qof_add : forall a b : nat,
  lw0_q_of_nat (a + b)%nat == lw0_q_of_nat a + lw0_q_of_nat b.
Proof.
  intros a b. unfold lw0_q_of_nat, Qeq, Qplus. cbn [Qnum Qden].
  rewrite Nat2Z.inj_add. lia.
Qed.

Lemma lw0_pitS_qof_mul : forall a b : nat,
  lw0_q_of_nat (a * b)%nat == lw0_q_of_nat a * lw0_q_of_nat b.
Proof.
  intros a b. unfold lw0_q_of_nat, Qeq, Qmult. cbn [Qnum Qden].
  rewrite Nat2Z.inj_mul. lia.
Qed.

Lemma lw0_pitS_q_pow_mul : forall (x y : Q) (t : nat),
  q_pow x t * q_pow y t == q_pow (x * y) t.
Proof.
  intros x y t. induction t as [|t IH].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ x t)),
            (qeqT_imp_qeq _ _ (q_pow_succ y t)),
            (qeqT_imp_qeq _ _ (q_pow_succ (x * y) t)).
    rewrite <- IH. ring.
Qed.

Lemma lw0_pitS_qmul_div_cancel : forall c a d : Q,
  ~ (c == 0) -> ~ (d == 0) -> c * (a * / (c * d)) == a * / d.
Proof.
  intros c a d Hc0 Hd0.
  assert (Hcd : ~ (c * d == 0)).
  { intro Hz. destruct (Qmult_integral c d Hz) as [Hx | Hx];
      [ exact (Hc0 Hx) | exact (Hd0 Hx) ]. }
  assert (EL : (c * a * / (c * d)) * (c * d) == c * a).
  { rewrite <- (Qmult_assoc (c * a) (/ (c * d)) (c * d)),
      (Qmult_comm (/ (c * d)) (c * d)), (Qmult_inv_r (c * d) Hcd),
      Qmult_1_r. reflexivity. }
  assert (ER : (a * / d) * (c * d) == c * a).
  { rewrite <- (Qmult_assoc a (/ d) (c * d)), (Qmult_comm (/ d) (c * d)),
      <- (Qmult_assoc c d (/ d)), (Qmult_inv_r d Hd0).
    rewrite Qmult_1_r, (Qmult_comm a c). reflexivity. }
  assert (XL : (c * a * / (c * d) * (c * d)) * / (c * d)
               == c * a * / (c * d)).
  { rewrite <- Qmult_assoc, (Qmult_inv_r (c * d) Hcd), Qmult_1_r. reflexivity. }
  assert (XR : (a * / d * (c * d)) * / (c * d) == a * / d).
  { rewrite <- Qmult_assoc, (Qmult_inv_r (c * d) Hcd), Qmult_1_r. reflexivity. }
  assert (EY : (c * a * / (c * d) * (c * d)) * / (c * d)
               == (a * / d * (c * d)) * / (c * d)).
  { rewrite EL, ER. reflexivity. }
  apply (Qeq_trans _ (c * a * / (c * d))).
  - rewrite Qmult_assoc. reflexivity.
  - apply (Qeq_trans _ ((a * / d * (c * d)) * / (c * d))).
    + rewrite <- EY, EL. reflexivity.
    + exact XR.
Qed.

Lemma lw0_pitS_div_lt_one : forall x y : Q, QltT 0 y -> QltT x y -> QltT (x / y) 1.
Proof.
  intros x y Hy0 Hxy.
  assert (Hy : ~ (y == 0)) by (exact (lw0_pitS_qne0_of_pos y Hy0)).
  apply Qlt_to_QltT. rewrite <- (Qmult_inv_r y Hy).
  apply Qmult_lt_compat_r.
  - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hy0.
  - apply QltT_to_Qlt. exact Hxy.
Qed.

Lemma lw0_pitS_qmult_reg_r : forall x y z : Q,
  QltT 0 z -> QleT' (x * z) (y * z) -> QleT' x y.
Proof.
  intros x y z Hz0 H.
  assert (Hne : ~ (z == 0)) by (exact (lw0_pitS_qne0_of_pos z Hz0)).
  assert (E : ((y * z) * / z)%Q == y).
  { rewrite <- (Qmult_assoc y z (/ z)), (Qmult_inv_r z Hne), Qmult_1_r.
    reflexivity. }
  apply (qleT'_trans _ ((y * z) * / z)%Q).
  - apply (qleT'_trans _ ((x * z) * / z)%Q).
    + apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite <- (Qmult_assoc x z (/ z)), (Qmult_inv_r z Hne), Qmult_1_r.
      reflexivity.
    + apply Qle_to_QleT'. apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ H).
      * apply (Qlt_le_weak 0). apply Qinv_lt_0_compat.
        apply QltT_to_Qlt. exact Hz0.
  - apply qeq_leT'. apply qeq_imp_qeqT. exact E.
Qed.

Lemma lw0_pitS_pow_dec_helper : forall (x : Q) (t : nat),
  QleT' 0 x -> QleT' x 1 -> QleT' (q_pow x (Datatypes.S t)) (q_pow x t).
Proof.
  intros x t H0 H1.
  apply (qleT'_trans _ (x * q_pow x t)%Q).
  - apply qeq_leT'. exact (q_pow_succ x t).
  - apply (qleT'_trans _ (1 * q_pow x t)%Q).
    + apply Qle_to_QleT'. apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ H1).
      * apply QleT'_to_Qle. apply q_pow_nonneg. exact H0.
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite Qmult_1_l. reflexivity.
Qed.

Lemma lw0_pitS_pow_le_base : forall (x : Q) (n : nat),
  QleT' 0 x -> QleT' x 1 -> (1 <= n)%nat -> QleT' (q_pow x n) x.
Proof.
  intros x n H0 H1 Hn.
  assert (Haux : forall t : nat, QleT' (q_pow x (Datatypes.S t)) x).
  { intro t. induction t as [|t IH].
    - cbn [q_pow]. apply Qle_to_QleT'.
      rewrite Qmult_1_r. apply Qle_refl.
    - apply (qleT'_trans _ (q_pow x (Datatypes.S t))).
      + apply lw0_pitS_pow_dec_helper; assumption.
      + exact IH. }
  destruct n as [|n']; [ lia | apply Haux ].
Qed.

(* ---- Part A(a)-1: termwise scalar linearity of altsum (Q level) ---- *)

Lemma lw0_pitS_altsum_scale : forall (V : nat -> Q) (c : Q) (m : nat),
  altsum (fun j : nat => c * V j) m == c * altsum V m.
Proof.
  intros V c m. induction m as [|m IH].
  - unfold altsum.
    rewrite (qeqT_imp_qeq _ _ (altsum_acc_0_eq true (fun j : nat => c * V j) 0%nat)),
            (qeqT_imp_qeq _ _ (altsum_acc_0_eq true V 0%nat)). ring.
  - replace (Datatypes.S m)%nat with (m + 1)%nat by lia.
    rewrite lw0_altsum_add, lw0_altsum_add, !lw0_acc_sgp_one, IH. ring.
Qed.

(* ---- Part A(a)-2: Cauchy preserved under positive scaling ---- *)

Lemma lw0_pitS_cauchy_scale : forall (V : nat -> Q) (c : Q),
  QltT 0 c -> cauchy (fun m : nat => altsum V m) ->
  cauchy (fun m : nat => altsum (fun j : nat => c * V j) m).
Proof.
  intros V c Hc0 Hc eps Heps.
  assert (Hne : ~ (c == 0)) by (exact (lw0_pitS_qne0_of_pos c Hc0)).
  assert (Hepc : QltT 0 (eps / c)%Q).
  { apply Qlt_to_QltT. unfold Qdiv. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. exact Heps.
    - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hc0. }
  destruct (Hc (eps / c)%Q Hepc) as [N HN].
  exists N. intros m m' Hm Hm'.
  apply Qlt_to_QltT.
  rewrite (lw0_pitS_altsum_scale V c m), (lw0_pitS_altsum_scale V c m').
  assert (Hc0le : QleT' 0 c).
  { apply Qle_to_QleT'. apply (Qlt_le_weak 0). apply QltT_to_Qlt. exact Hc0. }
  assert (Ed : (Qabs (c * altsum V m - c * altsum V m'))%Q
               == (c * Qabs (altsum V m - altsum V m'))%Q).
  { apply (Qeq_trans _ (Qabs (c * (altsum V m - altsum V m')))%Q).
    - apply Qabs_wd. ring.
    - rewrite Qabs_Qmult, (lw0_Qabs_pos_eq c Hc0le). reflexivity. }
  rewrite Ed.
  assert (Hlt : QltT (Qabs (altsum V m - altsum V m')) (eps / c)%Q)
    by (apply HN; assumption).
  assert (Hsc : Qlt (c * Qabs (altsum V m - altsum V m')) (c * (eps / c))%Q).
  { rewrite (Qmult_comm c (Qabs (altsum V m - altsum V m'))),
      (Qmult_comm c (eps / c)).
    apply Qmult_lt_compat_r;
      [ apply QltT_to_Qlt; exact Hc0 | apply QltT_to_Qlt; exact Hlt ]. }
  assert (E2 : (c * (eps / c))%Q == eps).
  { unfold Qdiv. field. exact Hne. }
  rewrite E2 in Hsc. exact Hsc.
Qed.

(* ---- Part A(a)-3: the Real-layer normalization bridge (Arch-1 statement verbatim: L(Wb') ≡ q_fact n·L(Wb)) ---- *)

Lemma lw0_pitS_sbridge_scale : forall (b q : Q) (n : nat)
  (Hc : cauchy (fun m : nat => altsum (lw0_Wb b q n) m)),
  real_eq (lw0_L_of_seq (fun j : nat => q_fact n * lw0_Wb b q n j)
                        (lw0_pitS_cauchy_scale (lw0_Wb b q n) (q_fact n)
                          (q_fact_pos n) Hc))
          (real_mult (real_const (q_fact n)) (lw0_L_of_seq (lw0_Wb b q n) Hc)).
Proof.
  intros b q n Hc. apply real_eq_of_zero_diff. intro m.
  apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (real_mult_proj (real_const (q_fact n)) (lw0_L_of_seq (lw0_Wb b q n) Hc) m)) as Hmp.
  rewrite Hmp. cbn [projT1 real_const lw0_L_of_seq].
  rewrite lw0_pitS_altsum_scale. ring.
Qed.

(* ---- Part A(b)-S1: const-transport (the composite working draft; minimal linearity at the L layer) ---- *)

Lemma lw0_pitS_const_eq : forall u v : Q, u == v -> real_eq (real_const u) (real_const v).
Proof.
  intros u v H. apply real_eq_of_zero_diff. intro m.
  apply qeq_imp_qeqT. cbn [projT1 real_const]. rewrite H. ring.
Qed.

Lemma lw0_pitS_scale_const : forall (V : nat -> Q) (c y : Q)
  (Hc : cauchy (fun m : nat => altsum V m))
  (Hc' : cauchy (fun m : nat => altsum (fun j : nat => c * V j) m)),
  QltT 0 c ->
  real_eq (lw0_L_of_seq V Hc) (real_const y) ->
  real_eq (lw0_L_of_seq (fun j : nat => c * V j) Hc') (real_const (c * y)).
Proof.
  intros V c y Hc Hc' Hc0 H eps Heps.
  assert (Hne : ~ (c == 0)) by (exact (lw0_pitS_qne0_of_pos c Hc0)).
  assert (Hepc : QltT 0 (eps / c)%Q).
  { apply Qlt_to_QltT. unfold Qdiv. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. exact Heps.
    - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hc0. }
  destruct (H (eps / c)%Q Hepc) as [N HN].
  cbn [projT1 real_const] in HN.
  exists N. intros m Hm.
  cbn [projT1 lw0_L_of_seq real_const].
  apply Qlt_to_QltT.
  rewrite lw0_pitS_altsum_scale.
  assert (Hlt : QltT (Qabs (altsum V m - y)) (eps / c)%Q) by (apply HN; exact Hm).
  assert (Hc0le : QleT' 0 c).
  { apply Qle_to_QleT'. apply (Qlt_le_weak 0). apply QltT_to_Qlt. exact Hc0. }
  assert (Ed : (Qabs (c * altsum V m - c * y))%Q
               == (c * Qabs (altsum V m - y))%Q).
  { apply (Qeq_trans _ (Qabs (c * (altsum V m - y)))%Q).
    - apply Qabs_wd. ring.
    - rewrite Qabs_Qmult, (lw0_Qabs_pos_eq c Hc0le). reflexivity. }
  rewrite Ed.
  assert (Hsc : Qlt (c * Qabs (altsum V m - y)) (c * (eps / c))%Q).
  { rewrite (Qmult_comm c (Qabs (altsum V m - y))), (Qmult_comm c (eps / c)).
    apply Qmult_lt_compat_r;
      [ apply QltT_to_Qlt; exact Hc0 | apply QltT_to_Qlt; exact Hlt ]. }
  assert (E2 : (c * (eps / c))%Q == eps).
  { unfold Qdiv. field. exact Hne. }
  rewrite E2 in Hsc. exact Hsc.
Qed.

(* ---- Part A(b)-S3: q_fact elimination (Q level; the algebraic ground for the /n!-free direct carrying of the integer position of Kq) ---- *)

Lemma lw0_pitS_qfact_elim : forall (a b : Z) (n : nat),
  q_fact n * (lw0_K a b n / q_fact n) == lw0_K a b n.
Proof.
  intros a b n. unfold Qdiv. field.
  exact (lw0_q_fact_ne0 n).
Qed.

(* ---- Part A(b) conditional assembly (green): statement two in place is the final-assembly composite form ---- *)

Lemma lw0_pitS_compose_Wbn_K : forall (B q : Q) (n : nat)
  (Hc : cauchy (fun m : nat => altsum (lw0_Wb B q n) m)),
  real_eq (lw0_L_of_seq (lw0_Wb B q n) Hc)
          (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)) ->
  real_eq (lw0_L_of_seq (fun j : nat => q_fact n * lw0_Wb B q n j)
                        (lw0_pitS_cauchy_scale (lw0_Wb B q n) (q_fact n)
                          (q_fact_pos n) Hc))
          (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n)).
Proof.
  intros B q n Hc H2.
  apply (real_eq_trans
    (lw0_L_of_seq (fun j : nat => q_fact n * lw0_Wb B q n j)
                  (lw0_pitS_cauchy_scale (lw0_Wb B q n) (q_fact n)
                    (q_fact_pos n) Hc))
    (real_const (q_fact n * (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)))
    (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n))).
  - exact (lw0_pitS_scale_const (lw0_Wb B q n) (q_fact n)
             (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n) Hc
             (lw0_pitS_cauchy_scale (lw0_Wb B q n) (q_fact n)
               (q_fact_pos n) Hc)
             (q_fact_pos n) H2).
  - apply lw0_pitS_const_eq. apply lw0_pitS_qfact_elim.
Qed.

(* ---- The two-state numerical criterion (vm_compute hard evidence) ---- *)

Lemma lw0_pitS_num_bridge :
  (altsum (fun j : nat => q_fact 2 * lw0_Wb 1 1 2 j) 3
   == 2 * altsum (lw0_Wb 1 1 2) 3)%Q /\
  (altsum (lw0_Wb 1 1 2) 3
   == (1 # 2) * altsum (fun j : nat => q_fact 2 * lw0_Wb 1 1 2 j) 3)%Q.
Proof. split; vm_compute; reflexivity. Qed.

Lemma lw0_pitS_num_elim :
  (q_fact 2 * (lw0_K 1%Z 1%Z 2%nat / q_fact 2) == lw0_K 1%Z 1%Z 2%nat)%Q /\
  (lw0_K 1%Z 1%Z 2%nat == (22 # 1)%Q).
Proof. split; vm_compute; reflexivity. Qed.

Lemma lw0_pitS_num_w0n :
  Qlt (q_fact 2 * lw0_Wb 1 1 2 0) 1 /\
  Qlt (q_fact 3 * lw0_Wb 1 1 3 0) 1 /\
  Qlt (q_fact 5 * lw0_Wb 1 1 5 0) 1 /\
  (q_fact 2 * lw0_Wb 1 1 2 0 == (1 # 120))%Q /\
  Qlt (q_fact (lw0_n_select (10 * 1) 0)
       * lw0_Wb 1 1 (lw0_n_select (10 * 1) 0) 0) 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- Part B step 1 closed form: the j = 0 scaling identity (the q_fact numerator side absorbs the /n! of the definition face) ---- *)

Lemma lw0_pitS_Wbn0_scale_eq : forall (b q : Q) (n : nat),
  q_fact n * lw0_Wb b q n 0 ==
  q_pow b n * q_pow q (2 * n + 2) * q_fact (n + 1) / q_fact (2 * n + 2).
Proof.
  intros b q n. unfold lw0_Wb, Qdiv.
  replace (n + 2 * 0 + 1)%nat with (Datatypes.S n) by lia.
  replace (2 * n + 2 * 0 + 2)%nat with (Datatypes.S (Datatypes.S (2 * n))) by lia.
  replace (2 * 0 + 1)%nat with 1%nat by lia.
  replace (2 * n + 2)%nat with (Datatypes.S (Datatypes.S (2 * n))) by lia.
  replace (n + 1)%nat with (Datatypes.S n) by lia.
  assert (E1 : q_fact 1%nat == 1%Q) by reflexivity.
  rewrite E1, Qmult_1_r.
  apply (lw0_pitS_qmul_div_cancel (q_fact n)).
  - exact (lw0_q_fact_ne0 n).
  - apply lw0_pitS_qne0_of_pos. apply q_fact_pos.
Qed.

(* ---- The Part-B core: reinforced domination for every n >= 22+20d ---- *)

Lemma lw0_pitS_w0n_core : forall (b q : Q) (d n : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3) -> QleT' b (lw0_q_of_nat d) ->
  (22 + 2 * (10 * d) <= n)%nat ->
  QltT (q_fact n * lw0_Wb b q n 0) 1.
Proof.
  intros b q d n Hb Hq0 Hq103 Hbd Hn.
  assert (Hd1 : (1 <= d)%nat).
  { destruct d as [|d'].
    - exfalso.
      assert (Hz : QltT 0 (lw0_q_of_nat 0))
        by (apply (lw0_ltT_leT_trans 0 b (lw0_q_of_nat 0) Hb Hbd)).
      cbn [lw0_q_of_nat] in Hz. unfold QltT, Qlt_bool in Hz.
      cbn in Hz. inversion Hz.
    - lia. }
  assert (Hdp : QltT 0 (lw0_q_of_nat d)).
  { destruct d as [|d']; [ exfalso; lia | ].
    apply (lw0_ltT_leT_trans 0 1 (lw0_q_of_nat (Datatypes.S d'))).
    - apply Qlt_to_QltT. unfold Qlt. reflexivity.
    - apply lw0_q_of_nat_ge_one. }
  assert (Hp2 : QltT 0 (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                              (Datatypes.S n))).
  { apply lw0_q_pow_pos.
    apply (lw0_ltT_leT_trans 0 1 (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))).
    - apply Qlt_to_QltT. unfold Qlt. reflexivity.
    - apply lw0_q_of_nat_ge_one. }
  assert (HRpos : QltT 0 (lw0_fact_range (Datatypes.S n) (Datatypes.S n))).
  { apply (lw0_ltT_leT_trans 0
             (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                    (Datatypes.S n)) _ Hp2
             (lw0_fact_range_ge_pow (Datatypes.S n) (Datatypes.S n))). }
  assert (Hlin : QleT' (lw0_q_of_nat d * (100 # 9))
                       ((5 # 9) * lw0_q_of_nat (n + 2))).
  { assert (E100 : ((100 # 9) * 9)%Q == 100%Q) by reflexivity.
    assert (E5x9 : ((5 # 9) * lw0_q_of_nat (n + 2) * 9)%Q
                   == (5 * lw0_q_of_nat (n + 2))%Q) by ring.
    apply (lw0_pitS_qmult_reg_r _ _ 9).
    - apply Qlt_to_QltT. unfold Qlt. reflexivity.
    - apply Qle_to_QleT'.
      apply (Qle_trans _ (lw0_q_of_nat d * 100)%Q).
      + apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. ring.
      + apply (Qle_trans _ (lw0_q_of_nat (5 * (n + 2)))).
        * apply QleT'_to_Qle.
          apply (qleT'_trans _ (lw0_q_of_nat (100 * d))).
          -- apply qeq_leT'. apply qeq_imp_qeqT.
             assert (Eq1 : (lw0_q_of_nat d * 100)%Q
                           == lw0_q_of_nat (100 * d)%nat).
             { rewrite (lw0_pitS_qof_mul 100 d).
               replace (lw0_q_of_nat 100)%Q with 100%Q by reflexivity.
               apply Qmult_comm. }
             exact Eq1.
          -- apply lw0_q_of_nat_le_mono. lia.
        * apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT.
          assert (Eq2 : (5 * lw0_q_of_nat (n + 2))%Q
                        == lw0_q_of_nat (5 * (n + 2))%nat).
          { rewrite (lw0_pitS_qof_mul 5 (n + 2)).
            replace (lw0_q_of_nat 5)%Q with 5%Q by reflexivity.
            reflexivity. }
          symmetry in Eq2.
          assert (Eall : (lw0_q_of_nat (5 * (n + 2))
                          == (5 # 9) * lw0_q_of_nat (n + 2) * 9)%Q).
          { apply (Qeq_trans _ (5 * lw0_q_of_nat (n + 2))%Q).
            - exact Eq2.
            - symmetry. exact E5x9. }
          exact Eall. }
  replace (n + 2)%nat with (Datatypes.S (Datatypes.S n))%nat in Hlin by lia.
  assert (H509 : QleT' 0 (5 # 9))
    by (apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia).
  assert (H511 : QleT' (5 # 9) 1)
    by (apply Qle_to_QleT'; unfold Qle; cbn [Qnum Qden]; lia).
  assert (Hp : QleT' 0 (lw0_q_of_nat d * (100 # 9))%Q).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (0 * (100 # 9))%Q).
    - rewrite Qmult_0_l. apply Qle_refl.
    - apply Qmult_le_compat_r.
      + exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg d)).
      + apply QleT'_to_Qle. apply Qle_to_QleT'.
        unfold Qle. cbn [Qnum Qden]. lia. }
  assert (Hmono : QleT' (q_pow (lw0_q_of_nat d * (100 # 9)) n)
                        (q_pow ((5 # 9) * lw0_q_of_nat
                                  (Datatypes.S (Datatypes.S n))) n))
    by (apply lw0_q_pow_mono_base; [ exact Hp | exact Hlin ]).
  assert (Pform : (q_pow (10 / 3) (Datatypes.S n + Datatypes.S n)
                   == (100 # 9) * q_pow (100 # 9) n)%Q).
  { rewrite (lw0_q_pow_add (10 / 3) (Datatypes.S n) (Datatypes.S n)),
      (lw0_pitS_q_pow_mul (10 / 3) (10 / 3) (Datatypes.S n)).
    assert (E1009 : ((10 / 3) * (10 / 3))%Q == (100 # 9)%Q) by reflexivity.
    rewrite E1009. exact (qeqT_imp_qeq _ _ (q_pow_succ (100 # 9) n)). }
  assert (HMsucc : (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
                    * lw0_q_of_nat (Datatypes.S (Datatypes.S n))
                    == q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                             (Datatypes.S n))%Q).
  { rewrite (Qmult_comm (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
              (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))).
    rewrite <- (qeqT_imp_qeq _ _ (q_pow_succ (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)).
    reflexivity. }
  assert (Hqt : forall u v w : Q, u == v -> QltT w u -> QltT w v).
  { intros u v w Huv Hwu. apply Qlt_to_QltT. rewrite <- Huv.
    apply QltT_to_Qlt. exact Hwu. }
  assert (H500 : QltT (500 # 81)
                       (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))).
  { apply (lw0_ltT_leT_trans (500 # 81) (lw0_q_of_nat 24) _).
    - apply Qlt_to_QltT. vm_compute. reflexivity.
    - apply lw0_q_of_nat_le_mono. lia. }
  assert (Hstr : QltT (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
                       * (500 # 81))%Q
                      (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                             (Datatypes.S n))).
  { apply (Hqt _ _ _ HMsucc).
    apply Qlt_to_QltT.
    rewrite (Qmult_comm (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
              (500 # 81)),
            (Qmult_comm (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n)
              (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))).
    apply Qmult_lt_compat_r.
    - apply QltT_to_Qlt. apply lw0_q_pow_pos.
      apply (lw0_ltT_leT_trans 0 1
               (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))).
      + apply Qlt_to_QltT. unfold Qlt. reflexivity.
      + apply lw0_q_of_nat_ge_one.
    - apply QltT_to_Qlt. exact H500. }
  assert (Hbig : QleT' (q_pow (lw0_q_of_nat d) n
                        * ((100 # 9) * q_pow (100 # 9) n))%Q
                       (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
                        * (500 # 81))%Q).
  { apply (qleT'_trans _
      (q_pow (lw0_q_of_nat d * (100 # 9)) n * (100 # 9))%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite <- (lw0_pitS_q_pow_mul (lw0_q_of_nat d) (100 # 9) n). ring.
    - apply (qleT'_trans _
        (q_pow ((5 # 9) * lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
         * (100 # 9))%Q).
      + apply Qle_to_QleT'. apply Qmult_le_compat_r.
        * exact (QleT'_to_Qle _ _ Hmono).
        * apply QleT'_to_Qle. apply Qle_to_QleT'.
          unfold Qle. cbn [Qnum Qden]. lia.
      + apply (qleT'_trans _
          (q_pow (5 # 9) n
           * q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
           * (100 # 9))%Q).
        * apply qeq_leT'. apply qeq_imp_qeqT.
          rewrite (lw0_pitS_q_pow_mul (5 # 9)
                    (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n).
          reflexivity.
        * apply (qleT'_trans _
            (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
             * (q_pow (5 # 9) n * (100 # 9)))%Q).
          -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
          -- apply (qleT'_trans _
              (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
               * ((5 # 9) * (100 # 9)))%Q).
            ++ apply Qle_to_QleT'.
               rewrite (Qmult_comm (q_pow (lw0_q_of_nat
                                            (Datatypes.S (Datatypes.S n))) n)
                         (q_pow (5 # 9) n * (100 # 9))),
                       (Qmult_comm (q_pow (lw0_q_of_nat
                                            (Datatypes.S (Datatypes.S n))) n)
                         ((5 # 9) * (100 # 9))).
               apply Qmult_le_compat_r.
               ** apply Qmult_le_compat_r.
                  assert (Hn1 : (1 <= n)%nat) by lia.
                  --- exact (QleT'_to_Qle _ _
                        (lw0_pitS_pow_le_base (5 # 9) n H509 H511 Hn1)).
                  --- apply QleT'_to_Qle. apply Qle_to_QleT'.
                     unfold Qle. cbn [Qnum Qden]. lia.
               ** exact (QleT'_to_Qle _ _
                          (lw0_q_pow_nonnegT (lw0_q_of_nat
                            (Datatypes.S (Datatypes.S n))) n
                            (lw0_q_of_nat_nonneg
                              (Datatypes.S (Datatypes.S n))))).
            ++ apply qeq_leT'. apply qeq_imp_qeqT. reflexivity. }
  assert (Hb0 : QleT' 0 b)
    by (apply Qle_to_QleT'; apply (Qlt_le_weak 0); apply QltT_to_Qlt; exact Hb).
  assert (Hbpow : QleT' (q_pow b n) (q_pow (lw0_q_of_nat d) n))
    by (apply lw0_q_pow_mono_base; [ exact Hb0 | exact Hbd ]).
  assert (Hqp : QleT' (q_pow q (Datatypes.S n + Datatypes.S n))
                      (q_pow (10 / 3) (Datatypes.S n + Datatypes.S n)))
    by (apply lw0_q_pow_mono_base; [ exact Hq0 | exact Hq103 ]).
  assert (Hprod : QleT' (q_pow b n * q_pow q (Datatypes.S n + Datatypes.S n))%Q
                        (q_pow (lw0_q_of_nat d) n
                         * q_pow (10 / 3) (Datatypes.S n + Datatypes.S n))%Q).
  { apply (qleT'_trans _ (q_pow (lw0_q_of_nat d) n
                          * q_pow q (Datatypes.S n + Datatypes.S n))%Q).
    - apply Qle_to_QleT'. apply Qmult_le_compat_r.
      + exact (QleT'_to_Qle _ _ Hbpow).
      + apply QleT'_to_Qle. apply q_pow_nonneg. exact Hq0.
    - apply Qle_to_QleT'.
      rewrite (Qmult_comm (q_pow (lw0_q_of_nat d) n)
                (q_pow q (Datatypes.S n + Datatypes.S n))),
              (Qmult_comm (q_pow (lw0_q_of_nat d) n)
                (q_pow (10 / 3) (Datatypes.S n + Datatypes.S n))).
      apply Qmult_le_compat_r.
      + exact (QleT'_to_Qle _ _ Hqp).
      + apply QleT'_to_Qle. apply q_pow_nonneg.
        exact (lw0_q_of_nat_nonneg d). }
  apply Qlt_to_QltT. rewrite lw0_pitS_Wbn0_scale_eq.
  replace (2 * n + 2)%nat with (Datatypes.S n + Datatypes.S n)%nat by lia.
  replace (n + 1)%nat with (Datatypes.S n)%nat by lia.
  rewrite lw0_q_fact_split.
  apply QltT_to_Qlt.
  apply (lw0_leT'_ltT_trans _
    (q_pow (lw0_q_of_nat d) n * q_pow (10 / 3) (Datatypes.S n + Datatypes.S n)
     / q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
             (Datatypes.S n))%Q).
  - apply Qle_to_QleT'. unfold Qdiv.
    replace (10 * / 3)%Q with (10 / 3)%Q by reflexivity.
    rewrite <- (Qmult_assoc (q_pow b n * q_pow q (Datatypes.S n + Datatypes.S n))
              (q_fact (Datatypes.S n))
              (/ (q_fact (Datatypes.S n)
                  * lw0_fact_range (Datatypes.S n) (Datatypes.S n)))).
    rewrite (Qinv_mult_distr (q_fact (Datatypes.S n))
              (lw0_fact_range (Datatypes.S n) (Datatypes.S n))).
    rewrite (Qmult_assoc (q_fact (Datatypes.S n)) (/ (q_fact (Datatypes.S n)))
              (/ (lw0_fact_range (Datatypes.S n) (Datatypes.S n)))).
    rewrite (Qmult_inv_r (q_fact (Datatypes.S n))
              (lw0_q_fact_ne0 (Datatypes.S n))).
    rewrite Qmult_1_l.
    apply Qmult_le_compat_nonneg.
    + split.
      * exact (QleT'_to_Qle _ _
                (lw0_qmul_le0T (q_pow b n)
                  (q_pow q (Datatypes.S n + Datatypes.S n))
                  (lw0_q_pow_nonnegT b n Hb0)
                  (lw0_q_pow_nonnegT q (Datatypes.S n + Datatypes.S n) Hq0))).
      * exact (QleT'_to_Qle _ _ Hprod).
    + split.
      * apply (Qlt_le_weak 0). apply Qinv_lt_0_compat.
        apply QltT_to_Qlt. exact HRpos.
      * apply QleT'_to_Qle.
        exact (lw0_inv_le (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n)))
                            (Datatypes.S n))
                (lw0_fact_range (Datatypes.S n) (Datatypes.S n))
                Hp2 HRpos
                (lw0_fact_range_ge_pow (Datatypes.S n) (Datatypes.S n))).
  - apply lw0_pitS_div_lt_one.
    + exact Hp2.
    + apply (lw0_leT'_ltT_trans _
        (q_pow (lw0_q_of_nat d) n
         * ((100 # 9) * q_pow (100 # 9) n))%Q).
      * apply qeq_leT'. apply qeq_imp_qeqT. rewrite Pform. reflexivity.
      * apply (lw0_leT'_ltT_trans _
          (q_pow (lw0_q_of_nat (Datatypes.S (Datatypes.S n))) n
           * (500 # 81))%Q).
        -- exact Hbig.
        -- exact Hstr.
Qed.

(* ============================================================
   Module: lw0_pi_d0_of / lw0_pi_d0_absorb (d0 natural-number absorption)
   Mission: for every positive rational |b|, give the natural-number threshold
         d0 := Z.to_nat (Z.succ (Qceiling (Qabs b))) (ceiling plus one;
         |b| is strictly less than d0 with no negative-truncation ambiguity), and prove
         QleT' (Qabs b) (lw0_q_of_nat d0), i.e. |b| is absorbed by the nat-to-Q embedding of d0;
         consumed by the fourth premise QleT' b (lw0_q_of_nat d) of lw0_pi_w0n_lt1 with b := Qabs b
         and d := d0 substituted directly, selecting the threshold by b.
   Dependencies: the lw0_q_of_nat interface of this file (the nat-to-Q embedding) and the QleT'/QltT
         order types with their bridge lemmas Qle_to_QleT' and QltT_to_Qlt; Stdlib QArith
         (Qle_ceiling, Qle_trans, Qlt_le_weak), ZArith (Z.to_nat, Z.succ, Z2Nat.id), Lia.
   References: Niven, A simple proof that pi is irrational (1947), the threshold selection inside
         that chain; the ceiling-witness recipe as in lw0_Wb_vanish of this file (Qceiling ceiling +
         Z.to_nat (Z.succ ...)).
   Constructivity: the statements are carried at the Set level (QltT/QleT', nat); zero axioms, zero
         admissions, zero classical logic; supports Separate Extraction.
   Build: coqc -Q ConstructiveWorld_vo "" LW0PiIrrational.v (the standalone pre-verification form:
         Require Import LW0PiIrrational. in the check file, double loadpath -Q . ""
         -Q ConstructiveWorld_vo "")
   ============================================================ *)

Definition lw0_pi_d0_of (b : Q) : nat := Z.to_nat (Z.succ (Qceiling (Qabs b))).

Lemma lw0_pi_d0_absorb : forall b : Q,
  QltT 0 (Qabs b) -> QleT' (Qabs b) (lw0_q_of_nat (lw0_pi_d0_of b)).
Proof.
  intros b Hab.
  assert (Hbpos : Qlt 0 (Qabs b)) by (apply QltT_to_Qlt; exact Hab).
  assert (Hcq : Qle 0 (Qceiling (Qabs b) # 1)).
  { apply (Qle_trans 0 (Qabs b) (Qceiling (Qabs b) # 1)).
    - apply (Qlt_le_weak 0). exact Hbpos.
    - apply Qle_ceiling. }
  assert (Hcpos : (0 <= Qceiling (Qabs b))%Z) by (unfold Qle in Hcq; simpl in Hcq; lia).
  apply Qle_to_QleT'.
  unfold lw0_pi_d0_of, lw0_q_of_nat.
  rewrite Z2Nat.id by lia.
  apply (Qle_trans (Qabs b) (Qceiling (Qabs b) # 1)
                   ((Z.succ (Qceiling (Qabs b))) # 1)).
  - apply Qle_ceiling.
  - unfold Qle. simpl. lia.
Qed.

Print Assumptions lw0_pi_d0_absorb.

(* ---- The Part-B main name: reinforced domination (the q_fact n numerator-side upgrade of segment 3, W'_0 < 1) ---- *)

Lemma lw0_pi_w0n_lt1 : forall (b q : Q) (d k : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3) -> QleT' b (lw0_q_of_nat d) ->
  QltT (q_fact (lw0_n_select (10 * d) k)
        * lw0_Wb b q (lw0_n_select (10 * d) k) 0) 1.
Proof.
  intros b q d k H1 H2 H3 H4.
  apply (lw0_pitS_w0n_core b q d (lw0_n_select (10 * d) k) H1 H2 H3 H4).
  unfold lw0_n_select. pose proof (Nat.le_max_r k (10 * d)). lia.
Qed.

Print Assumptions lw0_pitS_qne0_of_pos.
Print Assumptions lw0_pitS_q_pow_ne0.
Print Assumptions lw0_pitS_qof_add.
Print Assumptions lw0_pitS_qof_mul.
Print Assumptions lw0_pitS_q_pow_mul.
Print Assumptions lw0_pitS_qmul_div_cancel.
Print Assumptions lw0_pitS_div_lt_one.
Print Assumptions lw0_pitS_qmult_reg_r.
Print Assumptions lw0_pitS_pow_dec_helper.
Print Assumptions lw0_pitS_pow_le_base.
Print Assumptions lw0_pitS_altsum_scale.
Print Assumptions lw0_pitS_cauchy_scale.
Print Assumptions lw0_pitS_sbridge_scale.
Print Assumptions lw0_pitS_const_eq.
Print Assumptions lw0_pitS_scale_const.
Print Assumptions lw0_pitS_qfact_elim.
Print Assumptions lw0_pitS_compose_Wbn_K.
Print Assumptions lw0_pitS_num_bridge.
Print Assumptions lw0_pitS_num_elim.
Print Assumptions lw0_pitS_num_w0n.
Print Assumptions lw0_pitS_Wbn0_scale_eq.
Print Assumptions lw0_pitS_w0n_core.
Print Assumptions lw0_pi_w0n_lt1.

(* ---------- The pi transport statement face (the tail-term-estimate assumption form) ---------- *)
(* Module name and mathematical mission: lw0_pi_transport_Wb_K_tail, the Real-layer transport
   statement between the Wb alternating-sum sequence and the q_fact-normalized K under the pi premise,
   in the canonical instantiation form (the sequence B slot pinned to the denominator position of q,
   (Zpos (Qden q) # 1)); the residual analytic gap (an explicit N(eps) witness jointly given by the
   sin/cos partial-sum tail bounds, the Niven decomposition assembled in the Real layer) is carried as an
   explicit tail-term-estimate assumption; eliminating that assumption yields the final-assembly
   transport statement.
   Dependency list: lw0_real_eq_const_tail, lw0_Wb, lw0_K, q_fact, lw0_altsum_add,
   lw0_altseq_rem_le, lw0_Wb_seq_nonneg, lw0_Wb_seq_decr, lw0_QltT_le, altsum, altsum_sgp (all green on
   file, all defined before this block).
   Reference lines: the statement form follows the corrected transport statement of the main-statement
   archive area (B universally eliminated, pinned to the (Zpos (Qden q) # 1) canonical instantiation
   form); the tail-term assumption form follows the premise position of lw0_real_eq_const_tail verbatim.
   Constructivity note: the statement and the two tail pieces are carried entirely at Set
   (QeqT/QltT/real_eq/cauchy/sigT), zero bare Prop; the tail-term pairing bound (the leading-term
   domination form from arbitrary starts) is the mechanical-face instance of the explicit N(eps) witness
   construction, consumed later when the pi bridge conflues and eliminates the tail assumption.
   Build: coqc -Q ConstructiveWorld_vo "" -Q . "" (the file name follows its box). *)
Lemma lw0_pi_transport_Wb_K_tail : forall (q : Q) (n : nat)
  (Hc : cauchy (fun m : nat => altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m)),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall m : nat, NatLe N m ->
       QltT (Qabs (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m
                    - lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)) eps)) ->
  real_eq (lw0_L_of_seq (lw0_Wb (Zpos (Qden q) # 1)%Q q n) Hc)
          (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)).
Proof.
  intros q n Hc Ht.
  apply (lw0_real_eq_const_tail (lw0_Wb (Zpos (Qden q) # 1)%Q q n)
           (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n) Hc).
  exact Ht.
Qed.

(* The tail-term pairing bound: the absolute value of the forward difference of the Wb alternating sum
   is dominated by the starting term; the leading-term domination form under nonnegativity + decrease
   (collected directly by the remainder engine), the raw material piece for the explicit N(eps) witness
   construction. *)
Lemma lw0_Wb_altsum_pair_tail : forall (b q : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3) -> (2 <= n)%nat ->
  forall (m r : nat),
  QleT' (Qabs (altsum (lw0_Wb b q n) (m + r)%nat - altsum (lw0_Wb b q n) m))
        (lw0_Wb b q n m).
Proof.
  intros b q n Hb Hq Hq103 Hn m r.
  assert (Ed : (altsum (lw0_Wb b q n) (m + r)%nat
                - altsum (lw0_Wb b q n) m)%Q
               == altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r).
  { rewrite lw0_altsum_add. ring. }
  apply (qleT'_trans
           (Qabs (altsum (lw0_Wb b q n) (m + r)%nat
                  - altsum (lw0_Wb b q n) m)%Q)
           (Qabs (altsum_acc (altsum_sgp m) (lw0_Wb b q n) m r))
           (lw0_Wb b q n m)).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_wd. exact Ed.
  - apply lw0_altseq_rem_le.
    + intros k. apply lw0_Wb_seq_nonneg;
        [ apply lw0_QltT_le; exact Hb | exact Hq ].
    + intros k. apply lw0_Wb_seq_decr;
        [ apply lw0_QltT_le; exact Hb | exact Hq | exact Hq103 | exact Hn ].
Qed.

Print Assumptions lw0_pi_transport_Wb_K_tail.
Print Assumptions lw0_Wb_altsum_pair_tail.

(* ---------- The pi bridge carrier block: the value-recognition half of N(eps) · the qp pairing
   convergence carrying form (transport eps chain segment 2) ----------
   Module name and mathematical mission: turn the value-recognition half of the explicit tail assumption
   Ht of 311 lw0_pi_transport_Wb_K_tail into a genuine tactic chain. The main piece
   lw0_pi_pair_conv_altsum_tail, along the alpha bridge lw0_pitB_bridge (altsum(Wb)(S m) ==
   (1/n!)·<f,σ_m>, zero premises, green on file), reduces the Wb-side eps tail form to the qp-pairing-side
   convergence form (the native habitat of the Niven IBP machine); the carrier piece
   lw0_pi_transport_Wb_K_ht_gap lands a statement face per the prescribed supply interface (same type as
   lw0_pi_transport_Wb_K_ht plus one explicit gap premise position); the residual analytic gap (the
   Real-layer convergence <f,σ_m>(q) → K = the pi-premise elimination + the IBP telescope + the endpoint
   K_leg closure, i.e. the margin of the three-term convergence assembly of B-lane segment 3 (beta)) is
   carried as an explicit assumption, and a one-line proof body (the pair_conv confluence) closes the PA
   to zero: the GAPASUME recipe follows the 311 precedent; the prescribed name lw0_pi_transport_Wb_K_ht
   is vacated by this block, and after the final form eliminates the gap, the one line
   "lw0_pi_transport_Wb_K_ht q n Hpi := _ht_gap q n Hpi <niven instance>" lands the supply and the three
   lines of 321 Part B take effect as is.
   Dependency list: lw0_pi_transport_Wb_K_tail (no direct use in this block; its use is in the three
   lines of the final form; the direct dependency face of this block is as follows), lw0_pitB_bridge,
   lw0_Wb_altseq_cauchy, lw0_Wb, lw0_K, lw0_niven_f, lw0_sin_qp, lw0_qp_pair, lw0_div_lt, NatLe_drop,
   NatLe_lift, Qcompare_comp, Qlt_to_QltT, QltT_to_Qlt, Qmult_lt_0_compat, Qmult_1_r, Qabs_wd, altsum,
   q_fact, q_fact_pos (all green on file, all defined before this block).
   Reference lines: the statement face follows the prescribed supply signature verbatim (the corrected
   form of the pi premise band red-point 1 survey, real_const ((Qnum q # Qden q)%Q); the ill-typed Zpos
   form of the 299 draft is forbidden to revive); the gap assumption form follows the eps-sigT form of
   the conclusion of lw0_pitB_conv_pair_vanish; the Hab exit-use chain follows the §1.8(2) ruling, and
   the positivity relay micro-piece lw0_pi_b_den_pos closes at the constructor level (Qcompare
   0 < Zpos p); the tail-bound division elimination uses lw0_div_lt verbatim.
   Constructivity note: the whole piece is carried at Set (QeqT/QltT/real_eq/cauchy/sigT), zero bare
   Prop; zero admitted literals (the four forbidden words are never written); the pi premise is consumed
   zero times at the carrier face (the 321 Part C precedent: carrying without using is compliant; the use
   site is inside the final-form gap instance); the segment-3 lift was already fixed in the proof body of
   _tail (apply lw0_real_eq_const_tail), and the main piece of this block is the mechanical full supply of
   the final Ht slot.
   Build: coqc -Q ConstructiveWorld_vo "" -Q . "" (the file name follows its box). *)

(* The Hab exit-use relay micro-piece (§1.8(2)): the positivity of the pinned-bound denominator
   position b' := (Zpos (Qden q) # 1), closed at the Qcompare constructor level (Qnum 0 = Z0,
   Z.compare 0 (Zpos p) = Lt). *)
Lemma lw0_pi_b_den_pos : forall q : Q, QltT 0 ((Zpos (Qden q) # 1)%Q).
Proof.
  intros q. destruct (Qden q); reflexivity.
Qed.

(* The pi-premise representation bridge micro-piece: q/1 == q, the input bridge at the pinned q for
   the endpoint transport pieces (the a/b forms such as lw0_sin_endpoint_transport) (Qinv (1#1)
   definitional reduction, finished by Qmult_1_r). *)
Lemma lw0_pi_qdiv_one_self : forall q : Q, (q / 1)%Q == q.
Proof.
  intros q.
  assert (E1 : (Qinv (1 # 1))%Q == (1 # 1)%Q) by reflexivity.
  unfold Qdiv. rewrite E1. apply Qmult_1_r.
Qed.

(* The Cauchy certificate at the pinned b' (the Hc supply; the relay instance of the Hab exit-use
   chain): the generic piece lw0_Wb_altseq_cauchy instantiated at B := b', with the positivity slot fed
   lw0_pi_b_den_pos. *)
Lemma lw0_pi_b'_altseq_cauchy : forall (q : Q) (n : nat),
  QltT 0 q -> QleT' q (10 / 3) -> (2 <= n)%nat ->
  cauchy (fun m : nat => altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m).
Proof.
  intros q n Hq Hq103 Hn.
  apply lw0_Wb_altseq_cauchy.
  - apply lw0_pi_b_den_pos.
  - exact Hq.
  - exact Hq103.
  - exact Hn.
Qed.

(* The Qeq-to-right-side QltT conversion micro-piece (a Qcompare_comp turn; the E446/QEQREWRITE
   compliant channel: a Qeq rewrite must not penetrate the QltT shell; first switch carriers at the
   Qcompare layer and then reinject). *)
Lemma lw0_pi_qeq_ltT_r : forall x y e : Q, x == y -> QltT y e -> QltT x e.
Proof.
  intros x y e Hxy Hy.
  unfold QltT, Qlt_bool in Hy.
  assert (Hcmp : (x ?= e)%Q = (y ?= e)%Q)
    by exact (Qcompare_comp x y Hxy e e (Qeq_refl e)).
  unfold QltT, Qlt_bool. rewrite Hcmp. exact Hy.
Qed.

(* The main piece: qp pairing convergence implies the Wb-side eps tail form (the mechanical full
   supply of the Ht slot of 311 _tail).
   Carrier switch along the alpha bridge lw0_pitB_bridge: altsum(Wb)(S m) == (1/n!)·<f,σ_m>; the
   difference is closed under (1/n!)·(<f,σ_m>-c) (ring after unfold Qdiv); the tail-bound pairing is
   counted with (eps·n!) (aligned verbatim with the y*z argument order of lw0_div_lt); the absolute-value
   scale is closed at the Qabs_wd face and then the division elimination lw0_div_lt collects it directly;
   the successor exponents rotate through NatLe_drop / NatLe_lift. *)
Lemma lw0_pi_pair_conv_altsum_tail : forall (b q : Q) (n : nat) (c : Q),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun M : nat => forall m : nat, NatLe M m ->
       QltT (Qabs (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q - c)) eps)) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall m' : nat, NatLe N m' ->
    QltT (Qabs (altsum (lw0_Wb b q n) m' - c / q_fact n)) eps).
Proof.
  intros b q n c Hpair eps Heps.
  assert (Hqf : QltT 0 (q_fact n)).
  { apply q_fact_pos. }
  assert (Hscale : QltT 0 (eps * q_fact n)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. exact Heps.
    - apply QltT_to_Qlt. apply q_fact_pos. }
  destruct (Hpair (eps * q_fact n) Hscale) as [M HM].
  exists (Datatypes.S M). intros m' Hm'.
  assert (Hle : (Datatypes.S M <= m')%nat) by exact (NatLe_drop _ _ Hm').
  destruct m' as [|m].
  - exfalso. lia.
  - assert (HmM : NatLe M m) by (apply NatLe_lift; lia).
    specialize (HM m HmM).
    assert (Hbr := lw0_pitB_bridge m b q n).
    apply (lw0_pi_qeq_ltT_r
             (Qabs (altsum (lw0_Wb b q n) (Datatypes.S m) - c / q_fact n))
             (Qabs (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q - c)
              / q_fact n) eps).
    + assert (HE : Qabs (altsum (lw0_Wb b q n) (Datatypes.S m) - c / q_fact n)
                   == Qabs (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q - c)
                      / q_fact n).
      { assert (Hinvpos : Qle 0 (1 * / q_fact n)).
        { apply Qmult_le_0_compat.
          - unfold Qle. cbn [Qnum Qden]. lia.
          - apply Qinv_le_0_compat. apply (Qlt_le_weak 0). apply QltT_to_Qlt. apply q_fact_pos. }
        apply (Qeq_trans
                 (Qabs (altsum (lw0_Wb b q n) (Datatypes.S m) - c / q_fact n))
                 (Qabs (1 / q_fact n
                        * (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q
                           - c)))
                 (Qabs (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q - c)
                  / q_fact n)).
        - apply Qabs_wd. rewrite Hbr. unfold Qdiv. ring.
        - change (1 / q_fact n) with (1 * / q_fact n).
          rewrite Qabs_Qmult.
          rewrite (Qabs_pos (1 * / q_fact n) Hinvpos).
          unfold Qdiv. ring. }
      exact HE.
    + exact (lw0_div_lt
               (Qabs (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) q - c))
               eps (q_fact n) Hqf HM).
Qed.

(* The carrier piece (the GAPASUME recipe follows the 311 precedent; the same type as the 321
   prescribed supply interface plus a gap position):
   the segment-2 supply carrying form. The residual analytic gap = the Real-layer convergence
   <f,σ_m>(q) → K (the Niven IBP telescope + the pi-premise elimination + the endpoint K_leg closure,
   i.e. the margin of the three-term convergence assembly of B-lane segment 3 (beta); the final-form
   construction is checked verbatim against this assumption face); the pi premise is carried in the
   red-point-1 survey corrected form (real_const ((Qnum q # Qden q)%Q)), with its use site inside the
   final-form gap instance (lw0_sin_endpoint_transport / lw0_cos_endpoint_transport consumed via the
   lw0_pi_qdiv_one_self representation bridge). The proof body closes in one line (the pair_conv
   confluence).
   The prescribed name lw0_pi_transport_Wb_K_ht is vacated and not occupied: after the final form
   eliminates the gap, the one line
   Lemma lw0_pi_transport_Wb_K_ht : forall q n, <pi premise> -> <Ht form> :=
     fun q n Hpi => lw0_pi_transport_Wb_K_ht_gap q n Hpi <niven instance>
   lands the supply, and the three lines of 321 Part B go into the main piece as is, becoming the live
   final form. *)
Lemma lw0_pi_transport_Wb_K_ht_gap : forall (q : Q) (n : nat),
  real_eq real_pi_geom (real_const ((Qnum q # Qden q)%Q)) ->
  (forall eps : Q, QltT 0 eps ->
     sigT (fun M : nat => forall m : nat, NatLe M m ->
       QltT (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp m) q
                   - lw0_K (Qnum q) (Zpos (Qden q)) n)) eps)) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall m : nat, NatLe N m ->
    QltT (Qabs (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m
                 - lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)) eps).
Proof.
  intros q n Hpi Hgap.
  exact (lw0_pi_pair_conv_altsum_tail (Zpos (Qden q) # 1)%Q q n
           (lw0_K (Qnum q) (Zpos (Qden q)) n) Hgap).
Qed.

(* ---------- With-block PA anchor ---------- *)
Print Assumptions lw0_pi_b_den_pos.
Print Assumptions lw0_pi_qdiv_one_self.
Print Assumptions lw0_pi_b'_altseq_cauchy.
Print Assumptions lw0_pi_qeq_ltT_r.
Print Assumptions lw0_pi_pair_conv_altsum_tail.
Print Assumptions lw0_pi_transport_Wb_K_ht_gap.

(* ---- The pair of pi-pinned endpoint micro-pieces (the pinned point = the canonical spelling
        (Qnum q # Qden q);
        the endpoint pair in a/b form must not be instantiated with the num/den pair, a wrong point
        q/(Qden q);
        this pair supplies any pinned point directly through the compat core) ---- *)
Lemma lw0_pi_pin_sin_zero : forall q : Q,
  real_eq real_pi_geom (real_const (Qnum q # Qden q)) ->
  real_eq (cauchy_real_sin (real_const (Qnum q # Qden q))) real_zero.
Proof.
  intros q Hpi.
  apply (real_eq_trans (cauchy_real_sin (real_const (Qnum q # Qden q)))
                       (cauchy_real_sin real_pi_geom) real_zero).
  - apply real_sin_eq_compat. apply real_eq_sym. exact Hpi.
  - exact pi_geom_sin_pi_zero.
Qed.

Lemma lw0_pi_pin_cos_neg_one : forall q : Q,
  real_eq real_pi_geom (real_const (Qnum q # Qden q)) ->
  real_eq (cauchy_real_cos (real_const (Qnum q # Qden q))) (real_const (-1)%Q).
Proof.
  intros q Hpi.
  apply (real_eq_trans (cauchy_real_cos (real_const (Qnum q # Qden q)))
                       (cauchy_real_cos real_pi_geom) (real_const (-1)%Q)).
  - apply real_cos_eq_compat. apply real_eq_sym. exact Hpi.
  - exact pi_geom_cos_pi_neg_one.
Qed.

Print Assumptions lw0_pi_pin_sin_zero.
Print Assumptions lw0_pi_pin_cos_neg_one.

(* ---- Segment 3 main-piece block (a completion note of the final-form replacement): the live final form of the main piece is in place. The count of Theorem lw0_pi_transport_Wb_K at line start is 1 (inside the archive band, every PA of the block closed clean); the original comment-form piece at this position (a statement-face draft + skeleton assembly notes) has been dismantled, its duty done. ---- *)

(* ---- Segment 5: the F-family budget monotonicity piece (the first brick of the slice B2 die chain)
   ----
   [Mission] if lw0_die p m = true and m <= k then lw0_die p k = true: the budget-monotonicity base of
   the supply chain of the F-family use sites (the die (2·S J) position of lw0_F_plus_deriv2); the list
   length of niven_f_z is 2n+1 (the convolution mono n·qminus_pow q n), and B2 proves along this file's
   die-mul chain n <= J -> die (lw0_niven_f_z q b n) (2·S J) = true.
   [Dependencies] the lw0_die definition (the double-spend Fixpoint) / andb_true_iff / NatLe arithmetic
   lia.
   [References] the F-family section-head notes (the use forms of lw0_F_aux/lw0_F_plus_deriv2).
   [Constructivity note] bool equation face + nat arithmetic, zero Q layer, zero Prop carriers; zero
   axioms, zero classical logic.
   [Build] same as segment 4. *)
Lemma lw0_die_budget_mono : forall (p : QPoly) (m k : nat),
  lw0_die p m = true -> (m <= k)%nat -> lw0_die p k = true.
Proof.
  induction p as [|a p IH]; intros m k Hm Hk.
  - reflexivity.
  - destruct m as [|m'].
    + cbn [lw0_die] in Hm. discriminate Hm.
    + cbn [lw0_die] in Hm. apply andb_true_iff in Hm.
      destruct Hm as [H1 H2].
      destruct k as [|k'].
      * lia.
      * cbn [lw0_die]. apply andb_true_iff. split.
        -- apply (IH (Datatypes.S m') (Datatypes.S k')); [ exact H1 | lia ].
        -- apply (IH m' k'); [ exact H2 | lia ].
Qed.

Print Assumptions lw0_die_budget_mono.

(* ---------- The six sharp-form pieces of the die chain (self-built, landed at the proof-body level of a single Section 3) ---------- *)
(* [Mission] six pieces of the supply chain of the F-family use sites (the die (2·S J) position of
   lw0_F_plus_deriv2):
   die-scalar elimination / die-add sub-additivity (the newly surveyed piece 341) / the sharp form of
   die-mul (the exact budget S(a+b); under iterated mul the budget slack of the loose form of 328 (7)
   accumulates and cannot be closed, the sharp ruling of 341) / the two branch pieces mono·qminus_pow /
   the final niven_f piece (the J:=n direct substitution form).
   [Dependencies] the lw0_die definition (the double-spend form) / qpoly_add·scalar·mul (the Section 1
   area) / the neighboring block above, segment 5 lw0_die_budget_mono / the definition faces of
   lw0_pi_mono·qminus_pow·niven_f / andb_true_iff / lia.
   [References] the self-built form on the 282 side of items (6)(7) of the 328 B2 gap list (the loose
   form of box 205 is of a different construction and must not be mixed in); the six self-built pieces
   match the diechain draft statement face verbatim (four proof-body corrections registered loudly in the
   347/347R receipts; the fourth = 347R: the g0/g' unbound defect of the S a' branch of piece 3, the
   argument restored to g as a whole).
   [Constructivity note] bool equation face + nat arithmetic, zero Q layer, zero Prop carriers; zero
   admissions, zero assumptions, zero classical logic.
   [Build] wrapped by cpu_guard; coqc -Q . "" -Q ConstructiveWorld_vo "" (9.1 full paths). *)
Lemma lw0_die_scalar : forall (c : Q) (p : qpoly) (M : nat),
  lw0_die (qpoly_scalar c p) M = lw0_die p M.
Proof.
  intros c p. induction p as [|b p IH]; intros M.
  - reflexivity.
  - destruct M as [|M'].
    + reflexivity.
    + cbn [lw0_die qpoly_scalar].
      rewrite (IH (Datatypes.S M')). rewrite (IH M'). reflexivity.
Qed.
Print Assumptions lw0_die_scalar.

Lemma lw0_die_add : forall (M : nat) (p q : qpoly),
  lw0_die p M = true -> lw0_die q M = true ->
  lw0_die (qpoly_add p q) M = true.
Proof.
  intros M p. revert M. induction p as [|a p' IH]; intros M q Hp Hq.
  - exact Hq.
  - destruct q as [|b q'].
    + exact Hp.
    + destruct M as [|M'].
      * cbn [lw0_die] in Hp. discriminate Hp.
      * cbn [lw0_die] in Hp. cbn [lw0_die] in Hq.
        apply andb_true_iff in Hp. destruct Hp as [Hp1 Hp2].
        apply andb_true_iff in Hq. destruct Hq as [Hq1 Hq2].
        cbn [lw0_die qpoly_add]. apply andb_true_iff. split.
        -- exact (IH (Datatypes.S M') q' Hp1 Hq1).
        -- exact (IH M' q' Hp2 Hq2).
Qed.
Print Assumptions lw0_die_add.

Lemma lw0_die_mul_sharp : forall (f g : qpoly) (a b : nat),
  lw0_die f (Datatypes.S a) = true -> lw0_die g (Datatypes.S b) = true ->
  lw0_die (qpoly_mul f g) (Datatypes.S (a + b)) = true.
Proof.
  intros f g. induction f as [|f0 f IH]; intros a b Hf Hg.
  - reflexivity.
  - destruct a as [|a'].
    + destruct f as [|x f'].
      * replace (Datatypes.S (Datatypes.O + b))%nat
          with (Datatypes.S b)%nat by lia.
        apply (lw0_die_add (Datatypes.S b) (qpoly_scalar f0 g) (cons 0%Q nil)).
        -- rewrite lw0_die_scalar. exact Hg.
        -- reflexivity.
      * cbn [lw0_die] in Hf. apply andb_true_iff in Hf.
        destruct Hf as [Hf1 Hf2]. discriminate Hf2.
    + cbn [lw0_die] in Hf. apply andb_true_iff in Hf.
      destruct Hf as [Hf1 Hf2].
      replace (Datatypes.S (Datatypes.S a' + b))%nat
        with (Datatypes.S (Datatypes.S (a' + b)))%nat by lia.
      apply (lw0_die_add (Datatypes.S (Datatypes.S (a' + b)))
               (qpoly_scalar f0 g)
               (cons 0%Q (qpoly_mul f g))).
      * rewrite lw0_die_scalar.
        apply (lw0_die_budget_mono _ (Datatypes.S b)
                 (Datatypes.S (Datatypes.S (a' + b))) Hg). lia.
      * cbn [lw0_die]. apply andb_true_iff. split.
        -- apply (lw0_die_budget_mono _ (Datatypes.S (a' + b))
                    (Datatypes.S (Datatypes.S (a' + b)))
                    (IH a' b Hf2 Hg)). lia.
        -- exact (IH a' b Hf2 Hg).
Qed.
Print Assumptions lw0_die_mul_sharp.

Lemma lw0_pi_mono_die : forall m : nat,
  lw0_die (lw0_pi_mono m) (Datatypes.S m) = true.
Proof.
  induction m as [|m IH].
  - reflexivity.
  - cbn [lw0_pi_mono].
    replace (Datatypes.S (Datatypes.S m))%nat
      with (Datatypes.S (m + 1))%nat by lia.
    apply (lw0_die_mul_sharp (lw0_pi_mono m) (cons 0%Q (cons 1%Q nil)) m 1).
    + exact IH.
    + reflexivity.
Qed.
Print Assumptions lw0_pi_mono_die.

Lemma lw0_pi_qminus_pow_die : forall (q : Q) (n : nat),
  lw0_die (lw0_pi_qminus_pow q n) (Datatypes.S n) = true.
Proof.
  intros q n. induction n as [|n IH].
  - reflexivity.
  - cbn [lw0_pi_qminus_pow].
    replace (Datatypes.S (Datatypes.S n))%nat
      with (Datatypes.S (n + 1))%nat by lia.
    apply (lw0_die_mul_sharp (lw0_pi_qminus_pow q n)
             (cons q (cons (-1)%Q nil)) n 1).
    + exact IH.
    + reflexivity.
Qed.
Print Assumptions lw0_pi_qminus_pow_die.

Lemma lw0_niven_f_die : forall (q b : Q) (n : nat),
  lw0_die (lw0_niven_f q b n) (2 * Datatypes.S n) = true.
Proof.
  intros q b n. unfold lw0_niven_f.
  rewrite lw0_die_scalar.
  apply (lw0_die_budget_mono _ (Datatypes.S (n + n)) (2 * Datatypes.S n)).
  - apply (lw0_die_mul_sharp (lw0_pi_mono n) (lw0_pi_qminus_pow q n) n n).
    + exact (lw0_pi_mono_die n).
    + exact (lw0_pi_qminus_pow_die q n).
  - lia.
Qed.
Print Assumptions lw0_niven_f_die.

(* ---------- Segment 2b interface contract block (R1 = the sign-fixed repair form of 355 §4 R1
   verbatim; R2 = the GAPASUME carrying-form handover) ----------
   [Genealogy] 332 requirement shaping, then 341 interface original e1aada59, then the 355 verdict (a
   wholesale sign flip of the staged boundary indices made the vanishing face a false statement; frozen),
   then this block lands the R1 repair form of 355 §4. The pre-landing counter-test was rerun green
   (verified by an independent counter-test script): the staged form's generic-point limits are nonzero,
   re-confirmed at three instances (m=15: -3.080605 / -155.337141 / +1713.975340); the repaired rtail body
   ≡ pair(F,σ_m+σ″_m) is exactly zero at 4 instances × m=1..9.
   [R1] the two boundary sign differences of the telescope = the F term carries (-1) and the F' term
   drops (-1) (the staged form was flipped wholesale; names/types/premises/other terms unchanged).
   [R2 gap = the goal form of the final-form segment] (1) HK: lw0_K (Qnum q) (Zpos (Qden q)) n ==
   F(0)+F(q) (the K closed form; exactly true at the six F0 instances n=0..5, no precedent on file);
   (2) Hpair: pair(f,σ_m)(q) - [F(0)+F'(q)σ_m(q)-F(q)σ'_m(q)] → 0 (i.e. the vanishing of
   pair(F,σ_m+σ″_m) = the IBP identity + the poly-level F_plus_deriv2 variant [governed by NOEVALIFT
   L1860] + the three σ″ pieces + the pwi chain assembly). The proof body of the carrying form is closed
   (three steps: Qabs_wd + lw0_pi_qeq_ltT_r + ring, zero axioms, zero gap shells); the final-form landing
   recipe (the ht clause, the 9809-area precedent) = after proving (1)(2) of the final form, land
   lw0_pitB_pair_rtail_vanish in one line (this block vacates the name slot); the 2c use form awaits the
   final form, or is rewritten with the (1)(2) premises lifted. *)

(* Interface face 1/3: the tail-term generic name (the type face frozen at 341 e1aada59; the body = the form pinned by 355 §4 R1; zero unfolding in 2c, opaque) *)
Definition lw0_pitB_pair_rtail (q : Q) (n m : nat) : Q :=
  lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp m) q
  - lw0_K (Qnum q) (Zpos (Qden q)) n
  + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
      * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
  - qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
      * qpoly_eval (lw0_sin_qp m) q.

(* Interface face 2/3: the telescope identity (the R1 repair form = 355 §4 R1 verbatim; the proof body is unfold + ring at zero cost) *)
Lemma lw0_pitB_pair_telescope : forall (q : Q) (n m : nat),
  lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp m) q
  == lw0_K (Qnum q) (Zpos (Qden q)) n
     + (-1)%Q * qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
         * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
     + qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
         * qpoly_eval (lw0_sin_qp m) q
     + lw0_pitB_pair_rtail q n m.
Proof.
  intros q n m.
  unfold lw0_pitB_pair_rtail.
  ring.
Qed.

(* Interface face 3/3: tail-term vanishing, the GAPASUME carrying form (the gap = (1) HK + (2) Hpair
   of the note above; both premises carried, zero axioms; the conclusion face = interface face 3 of
   341 e1aada59 verbatim; the final-form name slot is vacated and not occupied) *)
Lemma lw0_pitB_pair_rtail_vanish_gap : forall (q : Q) (n : nat),
  lw0_K (Qnum q) (Zpos (Qden q)) n
  == qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) 0
     + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q ->
  (forall eps : Q, QltT 0 eps ->
     sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
       QltT (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp m) q
                   - qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) 0
                   - qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                       * qpoly_eval (lw0_sin_qp m) q
                   + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                       * qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q)) eps)) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
    QltT (Qabs (lw0_pitB_pair_rtail q n m)) eps).
Proof.
  intros q n HK Hpair eps Heps.
  destruct (Hpair eps Heps) as [Mt HMt].
  exists Mt.
  intros m Hm.
  specialize (HMt m Hm).
  apply (lw0_pi_qeq_ltT_r
           (Qabs (lw0_pitB_pair_rtail q n m))
           (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                              (lw0_sin_qp m) q
                  - qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) 0
                  - qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                      * qpoly_eval (lw0_sin_qp m) q
                  + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                      * qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q)) eps).
  - apply Qabs_wd.
    unfold lw0_pitB_pair_rtail.
    rewrite HK.
    ring.
  - exact HMt.
Qed.

(* ---------- With-block PA anchor (the three new names judged Closed one shot each) ---------- *)
Print Assumptions lw0_pitB_pair_rtail.
Print Assumptions lw0_pitB_pair_telescope.
Print Assumptions lw0_pitB_pair_rtail_vanish_gap.

(* ---------- Main-statement archive (the statement form verbatim; the proof body awaits the one-step supply) ---------- *)

(* Theorem lw0_pi_irrational :
     forall a b : Q,
       QltT 0 (Qabs b) ->
       real_eq real_pi_geom (real_const (a / b)) ->
       sigT (fun c : Q => And (QltT 0 c)
               (real_lt (real_const c)
                  (real_metric real_pi_geom (real_const (a / b))))).

   Archived chain: Hp supplies lw0_pi_asm_q_Wband with 0 < q <= 10/3 (step 1); take
   n := lw0_n_select d k, lw0_niven_f gives f_n (step 2); B := Qabs b feeds
   lw0_pi_chain_L_cauchy / lw0_pi_chain_L_bounds to give 0 < L(f_n) < W_0
   (steps 3+4); lw0_K_integer supplies K = (z#1) (step 5); after the Q-level equivalence connection
   statement between the W-sequence value and the K value (the S07 increment lw0_K_leg_connect) is in
   place, feed lw0_pi_contra_gate to get Id false true (step 6), and via lw0_pi_irrational_exit
   get the apartness exit (step 7). *)

(* Missing-supply declaration (a fail-loud missing-supply declaration): the proof body of the main
   statement is not filled in. Three-layer state: (1) the brick layer: the nine connection-block names
   are on file (at the head of this segment, copied verbatim from the LW0Integrality2 1072 version);
   (2) the analytic equivalence layer: lw0_K_leg_connect (form 2: real_eq (lw0_L_of_seq ...)
   (real_const (lw0_K a' b' n)), the IBP telescope identity between the Wb alternating term sum and the
   derivative endpoint sum) is missing; (3) the domination final jump: the originally recorded strict
   form W_0 < 1 is missing (the in-file lw0_Wb0_dominated right side is only of (n/2)^(n/2) domination
   strength). State update: (3) is partially completed. lw0_qfact_split_lower (the two-range split lower
   bound) and lw0_pi_w0_lt1_core (the domination numerical core) have entered this file green; the proof
   body of the final-jump piece lw0_pi_w0_lt1 (the strict form W_0 < 1, of the form
   QltT (lw0_Wb b q (lw0_n_select (10*d) k) 0) 1, with premises including the base linkage
   QleT' b (lw0_q_of_nat d)) is not landed; archived at the end of the segment. The proof body of the
   main statement still awaits filling (missing (2) and the (3) final-jump piece). Also: form 1 (Qeq
   directly connecting W_0 == K) and form 3 (the finite truncation altsum == K) were shown false by
   numerical checks at n=2 and are forbidden. No admitted-literal placeholders. *)
     (* (Archive complete; activated citation (activated at the landing point = the dead-name position of the native segment-2 archive area; this area = the segment-3 copy kept in comment state, forever forbidden to activate).) *)

(* Assumption face and extraction face: every statement Closed; the computable content fully Separately Extracted. *)
From Stdlib Require Import Extraction.
(* The extraction face as the section-order union: Section 1, the three qpoly names | Section 1, the
   three factorial-engine names | Section 3, one tail-W machinery name | Section 4, the three
   antiderivative machinery names | Section 5, sixteen integrality machinery names | Section 6, the
   twenty-two names of the early segment. The single-command multi-line form: multiple Separate
   Extraction commands overwrite each other's main output (pitfall 7 of rehearsal two). *)
(* ---------- The main statement (activated and promoted; this area = the only activated landing point of the native segment-2 archive area) ---------- *)


     (* Missing-supply declaration (closed): archive complete and activated. The proof body of the main statement has been filled in per the F3 corrected form (the activation landing point = this area; the segment-3-area copy stays in comment state and is forever forbidden to activate; the activation-uniqueness red line, red point (3) of 280). *)

(* Assumption face and extraction face: every statement Closed; the computable content fully Separately Extracted. *)
From Stdlib Require Import Extraction.
(* The extraction face as the section-order union: Section 1, the three qpoly names | Section 1, the
   three factorial-engine names | Section 3, one tail-W machinery name | Section 4, the three
   antiderivative machinery names | Section 5, sixteen integrality machinery names | Section 6, the
   twenty-two names of the early segment. The single-command multi-line form: multiple Separate
   Extraction commands overwrite each other's main output (pitfall 7 of rehearsal two). *)
Print Assumptions qpoly_deriv_mul.
Print Assumptions qpoly_deriv_comp_scale.
Print Assumptions qpoly_deriv_iter_succ.
Print Assumptions qpoly_deriv_iter_commute.
Print Assumptions lw0_sin_reflection.
Print Assumptions lw0_gap_dichotomy.
Print Assumptions lw0_sin_pos_pi.
Print Assumptions lw0_fact_lower_growth.
Print Assumptions lw0_pi_bound_dominated_even.
Print Assumptions lw0_pi_bound_dominated_odd.
Print Assumptions lw0_Wb_lt01.
Print Assumptions lw0_L_f_n_pos.
Print Assumptions lw0_L_f_n_upper.
Print Assumptions lw0_Wb0_dominated.
Print Assumptions lw0_real_const_le.
Print Assumptions lw0_qp_antideriv_deriv.
Print Assumptions lw0_qp_antideriv_deriv_at.
Print Assumptions lw0_qp_pair_add_l.
Print Assumptions lw0_qp_pair_ibp.
Print Assumptions lw0_qp_pair_ibp_family.
Print Assumptions lw0_qp_ai_deriv_ft_pow.
Print Assumptions lw0_sin_aux_eval.
Print Assumptions lw0_sin_qp_eval.
Print Assumptions lw0_sin_qp_zero_eval.
Print Assumptions lw0_cos_aux_eval.
Print Assumptions lw0_cos_partial_zero.
Print Assumptions lw0_cos_qp_eval.
Print Assumptions lw0_cos_qp_zero_eval.
Print Assumptions lw0_sin_aux_deriv_eval.
Print Assumptions lw0_cos_aux_deriv_eval_S.
Print Assumptions lw0_sin_qp_deriv_eval.
Print Assumptions lw0_cos_qp_deriv_eval.
Print Assumptions lw0_real_lt_const_Qlt.
Print Assumptions lw0_sin_endpoint_transport.
Print Assumptions lw0_cos_endpoint_transport.
Print Assumptions lw0_endpoint_transport.
Print Assumptions lw0_pi_asm_q_bounds.
Print Assumptions lw0_pi_mono_eval.
Print Assumptions lw0_pi_qminus_pow_eval.
Print Assumptions lw0_niven_f.
Print Assumptions lw0_niven_f_eval.
Print Assumptions lw0_n_select.
Print Assumptions lw0_n_select_ge_b.
Print Assumptions lw0_n_select_dominated.
Print Assumptions lw0_n_select_dominated_of_qle.
Print Assumptions lw0_pi_asm_q_bounds_upper_QleT'.
Print Assumptions lw0_n_select_fact_lower.
Print Assumptions lw0_real_lt_const_Qlt_inv.
Print Assumptions lw0_pi_asm_q_pos.
Print Assumptions lw0_pi_asm_q_Wband.
Print Assumptions lw0_n_select_ge_2.
Print Assumptions lw0_pi_geom_metric_proj.

(* The Closed self-audit face of the three Section-4 adapter pieces + all Section-5 integrality statements + the two Section-3 tail vanishing witnesses. *)
Print Assumptions qpoly_zero.
Print Assumptions qpoly_opp.
Print Assumptions lw0_mono.
Print Assumptions lw0_eval_opp.
Print Assumptions lw0_Qmake_plus.
Print Assumptions lw0_Qmake_succ.
Print Assumptions lw0_Qmake_succ_eq.
Print Assumptions lw0_coef.
Print Assumptions lw0_coef_add.
Print Assumptions lw0_coef_scalar.
Print Assumptions lw0_coef_opp.
Print Assumptions lw0_coef_deriv.
Print Assumptions lw0_coef_iter_mul.
Print Assumptions lw0_coef_iter_add.
Print Assumptions lw0_coef_iter_scalar.
Print Assumptions lw0_coef_iter_opp.
Print Assumptions lw0_eval_at_zero.
Print Assumptions lw0_eval_deriv_coef0.
Print Assumptions lw0_eval_zero_coef.
Print Assumptions lw0_eval_len_indep.
Print Assumptions lw0_coef_iter_congr.
Print Assumptions lw0_eval_iter_congr.
Print Assumptions lw0_eval_deriv_iter_add.
Print Assumptions lw0_eval_deriv_iter_scalar.
Print Assumptions lw0_eval_iter_opp.
Print Assumptions lw0_pred_iter.
Print Assumptions lw0_shift_deriv.
Print Assumptions lw0_qtail.
Print Assumptions lw0_qtail_deriv_congr.
Print Assumptions lw0_qtail_step.
Print Assumptions lw0_coef_mul_mono_lt.
Print Assumptions lw0_coef_mul_mono_ge.
Print Assumptions lw0_qminus_pow.
Print Assumptions lw0_niven_f_z.
Print Assumptions lw0_niven_deriv_zero_0.
Print Assumptions lw0_coef_mul_h0.
Print Assumptions lw0_coef_mul_hS.
Print Assumptions lw0_coef_qminus_pow.
Print Assumptions lw0_ratio.
Print Assumptions lw0_fact_ratio.
Print Assumptions lw0_Qmake_mul.
Print Assumptions lw0_qfact_Z.
Print Assumptions lw0_int_fact_div.
Print Assumptions lw0_binom.
Print Assumptions lw0_binom_pascal.
Print Assumptions lw0_binom_0.
Print Assumptions lw0_binom_out.
Print Assumptions lw0_zsign.
Print Assumptions lw0_zsign_step.
Print Assumptions lw0_z_lo.
Print Assumptions lw0_z_lo_integer.
Print Assumptions lw0_z_hi.
Print Assumptions lw0_z_hi_integer.
Print Assumptions lw0_Wb_vanish.
Print Assumptions lw0_Wb_altseq_cauchy.
(* Assumption-free audit addendum: the Section-4 section-body update addenda + the Section-5 K assembly segment + the Section-6 late-segment assembly face. *)
Print Assumptions qpoly_map.
Print Assumptions lw0_q_abs_div.
Print Assumptions lw0_q_eq_le.
Print Assumptions lw0_q_mult_le_l.
Print Assumptions lw0_qp_ai_abs_bound.
Print Assumptions lw0_pair_abs_bound.
Print Assumptions lw0_deriv_iter_nil.
Print Assumptions lw0_deriv_add_eval.
Print Assumptions lw0_deriv_iter_cons_add_joint.
Print Assumptions lw0_deriv_iter_add_eval.
Print Assumptions lw0_deriv_iter_cons_eval.
Print Assumptions lw0_die.
Print Assumptions lw0_die_zero.
Print Assumptions lw0_alt.
Print Assumptions lw0_alt_opp.
Print Assumptions lw0_deriv2_scalar_eval.
Print Assumptions lw0_F_aux_plus_deriv2.
Print Assumptions lw0_F_plus_deriv2.
Print Assumptions lw0_sin_series_real.
Print Assumptions lw0_cos_series_real.
Print Assumptions lw0_sin_series_real_eq.
Print Assumptions lw0_cos_series_real_eq.
Print Assumptions lw0_qsum.
Print Assumptions lw0_sigT_plus.
Print Assumptions lw0_sigT_Zscale.
Print Assumptions lw0_qsum_integer.
Print Assumptions lw0_K_leg_else_zero.
Print Assumptions lw0_K_leg_integer.
Print Assumptions lw0_K_integer.
Print Assumptions lw0_pi_chain_L_cauchy.
Print Assumptions lw0_pi_chain_L_bounds.
Print Assumptions lw0_pi_contra_gate.
Print Assumptions lw0_pi_irrational_exit.
(* Assumption-free audit addendum: the Section-6 late-segment connection-lemma block + the small equivalence transport shell (the conn_lo/conn_hi audit lines came with the connection block). *)
Print Assumptions Powpos.
Print Assumptions lw0_posnat_zeq.
Print Assumptions lw0_zpower_nat_add.
Print Assumptions lw0_zpos_pospow.
Print Assumptions lw0_q_pow_qmake.
Print Assumptions lw0_q_pow_m1.
Print Assumptions lw0_bpa_binom_eq.
Print Assumptions lw0_real_lt_eq_transport_l.
Print Assumptions lw0_real_lt_eq_transport_r.
(* Assumption-free audit addendum for the domination final-jump bricks (lw0_qfact_split_lower + lw0_pi_w0_lt1_core). *)
Print Assumptions lw0_q_pow_add.
Print Assumptions lw0_qfact_split_lower.
Print Assumptions lw0_qmult_lt_compat_r.
Print Assumptions lw0_pi_w0_lt1_core.
Print Assumptions lw0_pi_w0_lt1.

(* ================= Slice 361R one: the q-endpoint derivative fact pieces (the M-correspondence main lemma + the accompanying small-piece family) ================= *)
(* ================================================================== *)
(* Slice 361R one: the q-endpoint derivative fact pieces (the M-correspondence main lemma + the accompanying small-piece family) *)
(* Material source: the frozen draft 358R §2.2-2.4; the recipe changes as decided: *)
(*   (1) assoc must be laid on D1(scalar-left)+D2(add-left) (determined by the recursion structure of the first slot of mul) *)
(*   (2) the boundary j=0 abandons the falling/binomial reading, using the self-contained B(i,m) correspondence family (the double binomial recurrences) *)
(*   (3) the delivered piece = lw0_niven_deriv_mirror_even (the eval D^(2j) f q == ... 0 form) *)
(*   (4) the B/M coefficient shapes take the lw0_alt direct product (the draft's (lw0_alt # 1) Qmake face # the left argument must be Z; a Z-slot typo corrected) *)
(* The whole block born-in-place, using only existing on-file pieces, zero new axioms. *)
(* ================================================================== *)

(* ---- Right-zero elimination: add p nil == p (laid on mul_add_left; the cons branch definitionally reflexive) ---- *)
Lemma lw0_add_nil_r : forall p : QPoly, qpoly_add p nil = p.
Proof.
  intro p. destruct p as [|a p].
  - reflexivity.
  - reflexivity.
Qed.

(* ---- Right-zero coefficientwise: the coef of mul p nil is all zero (laid on mul_comm; already proved coefwise) ---- *)
Lemma lw0_mul_nil_r_coef : forall (p : QPoly) (j : nat),
  lw0_coef j (qpoly_mul p nil) == 0.
Proof.
  induction p as [|a p IH]; intro j.
  - cbn [qpoly_mul lw0_coef]. ring.
  - change (qpoly_mul (cons a%Q p) nil)
      with (qpoly_add (qpoly_scalar a nil) (cons 0%Q (qpoly_mul p nil))).
    cbn [qpoly_scalar qpoly_add].
    destruct j as [|j']; cbn [lw0_coef].
    + ring.
    + rewrite (IH j'). ring.
Qed.

(* ---- D1: scalar through the first slot of mul (coef level, induction on the B list) ---- *)
Lemma lw0_mul_scalar_left : forall (a : Q) (B C : QPoly) (j : nat),
  lw0_coef j (qpoly_mul (qpoly_scalar a B) C)
  == a * lw0_coef j (qpoly_mul B C).
Proof.
  intros a B. induction B as [|b B IH]; intros C j.
  - cbn [qpoly_scalar qpoly_mul lw0_coef]. ring.
  - cbn [qpoly_scalar].
    change (qpoly_mul (cons (a * b)%Q (qpoly_scalar a B)) C)
      with (qpoly_add (qpoly_scalar (a * b)%Q C)
                      (cons 0%Q (qpoly_mul (qpoly_scalar a B) C))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    change (qpoly_mul (cons b%Q B) C)
      with (qpoly_add (qpoly_scalar b C) (cons 0%Q (qpoly_mul B C))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    destruct j as [|j'].
    + cbn [lw0_coef]. ring.
    + cbn [lw0_coef]. rewrite (IH C j'). ring.
Qed.

(* ---- D2: add through the first slot of mul (coef level, induction on the U list, V branch) ---- *)
Lemma lw0_mul_add_left : forall (U V C : QPoly) (j : nat),
  lw0_coef j (qpoly_mul (qpoly_add U V) C)
  == lw0_coef j (qpoly_mul U C) + lw0_coef j (qpoly_mul V C).
Proof.
  induction U as [|a U IH]; intros V C j.
  - cbn [qpoly_add qpoly_mul lw0_coef]. ring.
  - destruct V as [|c V].
    + rewrite lw0_add_nil_r.
      change (qpoly_mul (cons a%Q U) C)
        with (qpoly_add (qpoly_scalar a C) (cons 0%Q (qpoly_mul U C))).
      rewrite !lw0_coef_add, !lw0_coef_scalar.
      destruct j as [|j']; cbn [lw0_coef qpoly_mul lw0_coef]; ring.
    + cbn [qpoly_add].
      change (qpoly_mul (cons (a + c)%Q (qpoly_add U V)) C)
        with (qpoly_add (qpoly_scalar (a + c)%Q C)
                        (cons 0%Q (qpoly_mul (qpoly_add U V) C))).
      change (qpoly_mul (cons a%Q U) C)
        with (qpoly_add (qpoly_scalar a C) (cons 0%Q (qpoly_mul U C))).
      change (qpoly_mul (cons c%Q V) C)
        with (qpoly_add (qpoly_scalar c C) (cons 0%Q (qpoly_mul V C))).
      rewrite !lw0_coef_add, !lw0_coef_scalar.
      destruct j as [|j'].
      * cbn [lw0_coef]. ring.
      * cbn [lw0_coef]. rewrite (IH V C j'). ring.
Qed.

(* ---- mul-cons0 first slot: t·X through multiplication (no induction, given directly by coef_add/scalar) ---- *)
Lemma lw0_mul_cons0_left : forall (X C : QPoly) (j : nat),
  lw0_coef j (qpoly_mul (cons 0%Q X) C)
  == lw0_coef j (cons 0%Q (qpoly_mul X C)).
Proof.
  intros X C j.
  change (qpoly_mul (cons 0%Q X) C)
    with (qpoly_add (qpoly_scalar 0%Q C) (cons 0%Q (qpoly_mul X C))).
  rewrite lw0_coef_add, lw0_coef_scalar.
  destruct j as [|j']; cbn [lw0_coef]; ring.
Qed.

(* ---- A1: associativity of mul (coef level; laid on D1+D2+cons0_left) ---- *)
Lemma lw0_mul_assoc : forall (A B C : QPoly) (j : nat),
  lw0_coef j (qpoly_mul A (qpoly_mul B C))
  == lw0_coef j (qpoly_mul (qpoly_mul A B) C).
Proof.
  induction A as [|a A IH]; intros B C j.
  - cbn [qpoly_mul lw0_coef]. ring.
  - change (qpoly_mul (cons a%Q A) (qpoly_mul B C))
      with (qpoly_add (qpoly_scalar a (qpoly_mul B C))
                      (cons 0%Q (qpoly_mul A (qpoly_mul B C)))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    change (qpoly_mul (cons a%Q A) B)
      with (qpoly_add (qpoly_scalar a B) (cons 0%Q (qpoly_mul A B))).
    rewrite lw0_mul_add_left.
    rewrite lw0_mul_scalar_left.
    rewrite lw0_mul_cons0_left.
    destruct j as [|j'].
    + cbn [lw0_coef]. ring.
    + cbn [lw0_coef]. rewrite (IH B C j'). ring.
Qed.

(* ---- Left unit: [1] through multiplication (coef level) ---- *)
Lemma lw0_mul_unit_left : forall (X : QPoly) (j : nat),
  lw0_coef j (qpoly_mul (cons 1%Q nil) X) == lw0_coef j X.
Proof.
  intros X j.
  change (qpoly_mul (cons 1%Q nil) X)
    with (qpoly_add (qpoly_scalar 1%Q X) (cons 0%Q (qpoly_mul nil X))).
  rewrite lw0_coef_add, lw0_coef_scalar.
  destruct j as [|j']; cbn [lw0_coef qpoly_mul]; ring.
Qed.

(* ---- Right unit: multiply through [1] (coef level, induction on the X list) ---- *)
Lemma lw0_mul_unit_right : forall (X : QPoly) (j : nat),
  lw0_coef j (qpoly_mul X (cons 1%Q nil)) == lw0_coef j X.
Proof.
  induction X as [|a X IH]; intros j.
  - cbn [qpoly_mul lw0_coef]. ring.
  - change (qpoly_mul (cons a%Q X) (cons 1%Q nil))
      with (qpoly_add (qpoly_scalar a (cons 1%Q nil))
                      (cons 0%Q (qpoly_mul X (cons 1%Q nil)))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    destruct j as [|j'].
    + cbn [lw0_coef]. ring.
    + cbn [lw0_coef]. rewrite (IH j'). ring.
Qed.

(* ---- A2: cons0 through the right slot of mul (coef level, induction on the A list) ---- *)
Lemma lw0_mul_cons0_right : forall (A B : QPoly) (j : nat),
  lw0_coef j (qpoly_mul A (cons 0%Q B))
  == lw0_coef j (cons 0%Q (qpoly_mul A B)).
Proof.
  induction A as [|a A IH]; intros B j.
  - cbn [qpoly_mul lw0_coef]. destruct j as [|j']; ring.
  - change (qpoly_mul (cons a%Q A) (cons 0%Q B))
      with (qpoly_add (qpoly_scalar a (cons 0%Q B))
                      (cons 0%Q (qpoly_mul A (cons 0%Q B)))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    destruct j as [|j'].
    + cbn [lw0_coef]. ring.
    + cbn [lw0_coef]. rewrite (IH B j').
      change (qpoly_mul (cons a%Q A) B)
        with (qpoly_add (qpoly_scalar a B) (cons 0%Q (qpoly_mul A B))).
      rewrite lw0_coef_add, lw0_coef_scalar.
      ring.
Qed.

(* ---- A-mul commutativity (coef level; nested double induction on A/B) ---- *)
Lemma lw0_mul_comm : forall (A B : QPoly) (j : nat),
  lw0_coef j (qpoly_mul A B) == lw0_coef j (qpoly_mul B A).
Proof.
  induction A as [|a A IHA]; intros B; induction B as [|b B IHB]; intros j.
  - cbn [qpoly_mul lw0_coef]. ring.
  - rewrite lw0_mul_nil_r_coef. cbn [qpoly_mul lw0_coef]. ring.
  - rewrite lw0_mul_nil_r_coef. cbn [qpoly_mul lw0_coef]. ring.
  - change (qpoly_mul (cons a%Q A) (cons b%Q B))
      with (qpoly_add (qpoly_scalar a (cons b%Q B))
                      (cons 0%Q (qpoly_mul A (cons b%Q B)))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    change (qpoly_mul (cons b%Q B) (cons a%Q A))
      with (qpoly_add (qpoly_scalar b (cons a%Q A))
                      (cons 0%Q (qpoly_mul B (cons a%Q A)))).
    rewrite lw0_coef_add, lw0_coef_scalar.
    destruct j as [|j'].
    + cbn [lw0_coef]. ring.
    + cbn [lw0_coef].
      rewrite (IHA (cons b%Q B) j').
      change (qpoly_mul (cons b%Q B) A)
        with (qpoly_add (qpoly_scalar b A) (cons 0%Q (qpoly_mul B A))).
      rewrite lw0_coef_add, lw0_coef_scalar.
      rewrite <- (IHB j').
      change (qpoly_mul (cons a%Q A) B)
        with (qpoly_add (qpoly_scalar a B) (cons 0%Q (qpoly_mul A B))).
      rewrite lw0_coef_add, lw0_coef_scalar.
      destruct j' as [|j''].
      * cbn [lw0_coef]. ring.
      * cbn [lw0_coef]. rewrite (IHA B j''). ring.
Qed.

(* ---- A-tail: right multiplication by the linear factor [q;-1] == qtail (given directly by h0/hS) ---- *)
Lemma lw0_lintail_qtail : forall (q : Q) (P : QPoly) (j : nat),
  lw0_coef j (qpoly_mul P (cons q (cons (-1)%Q nil)))
  == lw0_coef j (lw0_qtail q P).
Proof.
  intros q P j. unfold lw0_qtail.
  destruct j as [|j'].
  - rewrite lw0_coef_mul_h0.
    rewrite lw0_coef_add, lw0_coef_scalar.
    cbn [lw0_coef]. ring.
  - rewrite lw0_coef_mul_hS.
    rewrite lw0_coef_add, lw0_coef_scalar.
    cbn [lw0_coef]. rewrite lw0_coef_opp. ring.
Qed.

(* ---- coef extensionality under cons0 (a small bridge) ---- *)
Lemma lw0_cons0_congr : forall (A B : QPoly) (j : nat),
  (forall i, lw0_coef i A == lw0_coef i B) ->
  lw0_coef j (cons 0%Q A) == lw0_coef j (cons 0%Q B).
Proof.
  intros A B j H. destruct j as [|j'].
  - cbn [lw0_coef]. reflexivity.
  - cbn [lw0_coef]. apply H.
Qed.

(* ---- pi_mono step: the t·t^i form == cons0 t^i (composed from A2+unit_right) ---- *)
Lemma lw0_pi_mono_cons0 : forall (i j : nat),
  lw0_coef j (lw0_pi_mono (Datatypes.S i))
  == lw0_coef j (cons 0%Q (lw0_pi_mono i)).
Proof.
  intros i j. cbn [lw0_pi_mono].
  rewrite lw0_mul_cons0_right.
  destruct j as [|j'].
  - cbn [lw0_coef]. reflexivity.
  - cbn [lw0_coef]. apply lw0_mul_unit_right.
Qed.

(* ---- pi_qminus step: the ×[q;-1] form == qtail (given directly by A-tail) ---- *)
Lemma lw0_pi_qminus_qtail : forall (q : Q) (i j : nat),
  lw0_coef j (lw0_pi_qminus_pow q (Datatypes.S i))
  == lw0_coef j (lw0_qtail q (lw0_pi_qminus_pow q i)).
Proof.
  intros q i j. cbn [lw0_pi_qminus_pow]. apply lw0_lintail_qtail.
Qed.

(* ---- right multiplication by [0;1] == cons0 (the t·X shift composition piece) ---- *)
Lemma lw0_mul_tshift : forall (X : QPoly) (j : nat),
  lw0_coef j (qpoly_mul X (cons 0%Q (cons 1%Q nil)))
  == lw0_coef j (cons 0%Q X).
Proof.
  intros X j. rewrite lw0_mul_cons0_right.
  destruct j as [|j'].
  - cbn [lw0_coef]. reflexivity.
  - cbn [lw0_coef]. apply lw0_mul_unit_right.
Qed.

(* ---- the derivative closed form of qtail at 0 (the qtail definition + the shift/opp four pieces) ---- *)
Lemma lw0_qtail_eval_0 : forall (q : Q) (P : QPoly) (m : nat),
  qpoly_eval (qpoly_deriv_iter (Datatypes.S m) (lw0_qtail q P)) 0
  == q * qpoly_eval (qpoly_deriv_iter (Datatypes.S m) P) 0
     - (Z.of_nat (Datatypes.S m) # 1)%Q * qpoly_eval (qpoly_deriv_iter m P) 0.
Proof.
  intros q P m. unfold lw0_qtail.
  rewrite lw0_eval_deriv_iter_add.
  rewrite lw0_eval_deriv_iter_scalar.
  rewrite lw0_shift_deriv.
  change (lw0_pred_iter (Datatypes.S m) (qpoly_opp P))
    with (qpoly_deriv_iter m (qpoly_opp P)).
  rewrite (lw0_eval_iter_opp m P 0).
  ring.
Qed.

(* ---- the derivative vanishing piece for constant polynomials ---- *)
Lemma lw0_deriv_iter_one : forall (m : nat) (x : Q),
  qpoly_eval (qpoly_deriv_iter (Datatypes.S m) (cons 1%Q nil)) x == 0.
Proof.
  intros m x.
  assert (Hd : qpoly_deriv_iter (Datatypes.S m) (cons 1%Q nil) = cons 0%Q nil).
  { induction m as [|m IH].
    - reflexivity.
    - change (qpoly_deriv_iter (Datatypes.S (Datatypes.S m)) (cons 1%Q nil))
        with (qpoly_deriv (qpoly_deriv_iter (Datatypes.S m) (cons 1%Q nil))).
      rewrite IH. reflexivity. }
  rewrite Hd. cbn [qpoly_eval]. ring.
Qed.

(* ---- the even-index sign piece: alt(j+j) == 1 ---- *)
Lemma lw0_alt_double : forall j : nat, lw0_alt (j + j)%nat == 1%Q.
Proof.
  induction j as [|j IH].
  - reflexivity.
  - replace (Datatypes.S j + Datatypes.S j)%nat with (Datatypes.S (j + Datatypes.S j)) by lia.
    rewrite lw0_alt_opp.
    replace (j + Datatypes.S j)%nat with (Datatypes.S (j + j)) by lia.
    rewrite lw0_alt_opp, IH. ring.
Qed.

(* ---- the zero-subtraction power piece: q_pow (x-0) n == q_pow x (carried by the Qmul-position ring morphism; the argument positions of q_pow are not Proper) ---- *)
Lemma lw0_q_pow_m0 : forall (x : Q) (n : nat), q_pow (x - 0)%Q n == q_pow x n.
Proof.
  intros x n. induction n as [|n IH].
  - reflexivity.
  - change (q_pow (x - 0)%Q (Datatypes.S n)) with ((x - 0)%Q * q_pow (x - 0)%Q n).
    change (q_pow x (Datatypes.S n)) with (x * q_pow x n).
    rewrite IH.
    assert (Hx0 : (x - 0)%Q == x) by ring.
    rewrite Hx0.
    reflexivity.
Qed.

(* ---- the B family: the mono-to-qminus single-factor correspondence (the self-contained carrier of the boundary j=0; the coefficient shape as in M) ---- *)
Lemma lw0_pi_mirror_bnd : forall (q : Q) (i m : nat),
  qpoly_eval (qpoly_deriv_iter m (lw0_pi_mono i)) q
  == lw0_alt m *
     qpoly_eval (qpoly_deriv_iter m (lw0_pi_qminus_pow q i)) 0.
Proof.
  intros q i. induction i as [|i IH]; intros m.
  - destruct m as [|m].
    + cbn [qpoly_deriv_iter lw0_pi_mono lw0_pi_qminus_pow qpoly_eval lw0_alt].
      ring.
    + cbn [lw0_pi_mono lw0_pi_qminus_pow].
      rewrite lw0_deriv_iter_one, lw0_deriv_iter_one.
      ring.
  - destruct m as [|m].
    + cbn [qpoly_deriv_iter lw0_alt].
      rewrite lw0_pi_mono_eval, lw0_pi_qminus_pow_eval.
      rewrite lw0_q_pow_m0.
      ring.
    + (* LHS: the pi_mono step cons0-ized, then shift_deriv@q *)
      change (lw0_pi_mono (Datatypes.S i))
        with (qpoly_mul (lw0_pi_mono i) (cons 0%Q (cons 1%Q nil))).
      rewrite (lw0_eval_iter_congr (Datatypes.S m) _
                 (cons 0%Q (lw0_pi_mono i)) q
                 (fun j => lw0_pi_mono_cons0 i j)).
      rewrite lw0_shift_deriv.
      change (lw0_pred_iter (Datatypes.S m) (lw0_pi_mono i))
        with (qpoly_deriv_iter m (lw0_pi_mono i)).
      (* RHS: the pi_qminus step qtail-ized, then qtail_eval_0 *)
      change (lw0_pi_qminus_pow q (Datatypes.S i))
        with (qpoly_mul (lw0_pi_qminus_pow q i) (cons q (cons (-1)%Q nil))).
      rewrite (lw0_eval_iter_congr (Datatypes.S m) _
                 (lw0_qtail q (lw0_pi_qminus_pow q i)) 0
                 (fun j => lw0_pi_qminus_qtail q i j)).
      rewrite lw0_qtail_eval_0.
      rewrite (IH (Datatypes.S m)), (IH m).
      rewrite lw0_alt_opp.
      ring.
Qed.

(* ---- the M main lemma: the k-th order q/0 endpoint correspondence of pi_mono×pi_qminus (the 358R draft §2.2 verbatim) ---- *)
Lemma lw0_niven_mirror : forall (q : Q) (i j k : nat),
  qpoly_eval (qpoly_deriv_iter k (qpoly_mul (lw0_pi_mono i) (lw0_pi_qminus_pow q j))) q
  == lw0_alt k *
     qpoly_eval (qpoly_deriv_iter k (qpoly_mul (lw0_pi_qminus_pow q i) (lw0_pi_mono j))) 0.
Proof.
  intros q i j k. revert i j.
  induction k as [|k IH]; intros i j.
  - cbn [qpoly_deriv_iter].
    rewrite qpoly_eval_mul, qpoly_eval_mul.
    rewrite lw0_pi_mono_eval, lw0_pi_qminus_pow_eval,
            lw0_pi_qminus_pow_eval, lw0_pi_mono_eval.
    destruct j as [|j'].
    + cbn [q_pow lw0_alt].
      rewrite lw0_q_pow_m0. ring.
    + cbn [q_pow lw0_alt].
      assert (Hqq : (q - q)%Q == 0%Q) by ring.
      rewrite Hqq. ring.
  - destruct j as [|j'].
    + (* Boundary j=0: the unit bridge (right), then the B family *)
      cbn [lw0_pi_qminus_pow lw0_pi_mono].
      rewrite (lw0_eval_iter_congr (Datatypes.S k)
                 (qpoly_mul (lw0_pi_mono i) (cons 1%Q nil))
                 (lw0_pi_mono i) q
                 (fun j0 => lw0_mul_unit_right (lw0_pi_mono i) j0)).
      rewrite (lw0_eval_iter_congr (Datatypes.S k)
                 (qpoly_mul (lw0_pi_qminus_pow q i) (cons 1%Q nil))
                 (lw0_pi_qminus_pow q i) 0
                 (fun j0 => lw0_mul_unit_right (lw0_pi_qminus_pow q i) j0)).
      apply (lw0_pi_mirror_bnd q i (Datatypes.S k)).
    + (* The main step: strip qtail at the q endpoint / strip cons0 at the 0 endpoint *)
      change (lw0_pi_qminus_pow q (Datatypes.S j'))
        with (qpoly_mul (lw0_pi_qminus_pow q j') (cons q (cons (-1)%Q nil))).
      rewrite (lw0_eval_iter_congr (Datatypes.S k)
                 (qpoly_mul (lw0_pi_mono i)
                    (qpoly_mul (lw0_pi_qminus_pow q j') (cons q (cons (-1)%Q nil))))
                 (qpoly_mul (qpoly_mul (lw0_pi_mono i) (lw0_pi_qminus_pow q j'))
                    (cons q (cons (-1)%Q nil))) q
                 (fun j0 => lw0_mul_assoc (lw0_pi_mono i) (lw0_pi_qminus_pow q j')
                              (cons q (cons (-1)%Q nil)) j0)).
      rewrite (lw0_eval_iter_congr (Datatypes.S k)
                 (qpoly_mul (qpoly_mul (lw0_pi_mono i) (lw0_pi_qminus_pow q j'))
                    (cons q (cons (-1)%Q nil)))
                 (lw0_qtail q (qpoly_mul (lw0_pi_mono i) (lw0_pi_qminus_pow q j'))) q
                 (fun j0 => lw0_lintail_qtail q _ j0)).
      rewrite lw0_qtail_step.
      change (lw0_pred_iter (Datatypes.S k) (qpoly_mul (lw0_pi_mono i) (lw0_pi_qminus_pow q j')))
        with (qpoly_deriv_iter k (qpoly_mul (lw0_pi_mono i) (lw0_pi_qminus_pow q j'))).
      rewrite (IH i j').
      change (lw0_pi_mono (Datatypes.S j'))
        with (qpoly_mul (lw0_pi_mono j') (cons 0%Q (cons 1%Q nil))).
      rewrite (lw0_eval_iter_congr (Datatypes.S k)
                 (qpoly_mul (lw0_pi_qminus_pow q i)
                    (qpoly_mul (lw0_pi_mono j') (cons 0%Q (cons 1%Q nil))))
                 (qpoly_mul (qpoly_mul (lw0_pi_qminus_pow q i) (lw0_pi_mono j'))
                    (cons 0%Q (cons 1%Q nil))) 0
                 (fun j0 => lw0_mul_assoc (lw0_pi_qminus_pow q i) (lw0_pi_mono j')
                              (cons 0%Q (cons 1%Q nil)) j0)).
      rewrite (lw0_eval_iter_congr (Datatypes.S k)
                 (qpoly_mul (qpoly_mul (lw0_pi_qminus_pow q i) (lw0_pi_mono j'))
                    (cons 0%Q (cons 1%Q nil)))
                 (cons 0%Q (qpoly_mul (lw0_pi_qminus_pow q i) (lw0_pi_mono j'))) 0
                 (fun j0 => lw0_mul_tshift _ j0)).
      rewrite lw0_shift_deriv.
      change (lw0_pred_iter (Datatypes.S k) (qpoly_mul (lw0_pi_qminus_pow q i) (lw0_pi_mono j')))
        with (qpoly_deriv_iter k (qpoly_mul (lw0_pi_qminus_pow q i) (lw0_pi_mono j'))).
      rewrite lw0_alt_opp.
      ring.
Qed.

(* ---- the delivered piece of slice one: the q-endpoint derivative facts (even orders, the full niven_f form) ---- *)
Lemma lw0_niven_deriv_mirror_even : forall (q b : Q) (n j : nat),
  qpoly_eval (qpoly_deriv_iter (2 * j)%nat (lw0_niven_f q b n)) q
  == qpoly_eval (qpoly_deriv_iter (2 * j)%nat (lw0_niven_f q b n)) 0.
Proof.
  intros q b n j. unfold lw0_niven_f.
  rewrite (lw0_eval_deriv_iter_scalar (2 * j)%nat _ _ q).
  rewrite (lw0_eval_deriv_iter_scalar (2 * j)%nat _ _ 0).
  rewrite (lw0_niven_mirror q n n (2 * j)%nat).
  rewrite (lw0_eval_iter_congr (2 * j)%nat
             (qpoly_mul (lw0_pi_qminus_pow q n) (lw0_pi_mono n))
             (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n)) 0
             (fun i => lw0_mul_comm (lw0_pi_qminus_pow q n) (lw0_pi_mono n) i)).
  replace (2 * j)%nat with (j + j)%nat by lia.
  rewrite lw0_alt_double.
  ring.
Qed.
Print Assumptions lw0_add_nil_r.
Print Assumptions lw0_mul_nil_r_coef.
Print Assumptions lw0_mul_scalar_left.
Print Assumptions lw0_mul_add_left.
Print Assumptions lw0_mul_cons0_left.
Print Assumptions lw0_mul_assoc.
Print Assumptions lw0_mul_unit_left.
Print Assumptions lw0_mul_unit_right.
Print Assumptions lw0_mul_cons0_right.
Print Assumptions lw0_mul_comm.
Print Assumptions lw0_lintail_qtail.
Print Assumptions lw0_cons0_congr.
Print Assumptions lw0_pi_mono_cons0.
Print Assumptions lw0_pi_qminus_qtail.
Print Assumptions lw0_mul_tshift.
Print Assumptions lw0_qtail_eval_0.
Print Assumptions lw0_deriv_iter_one.
Print Assumptions lw0_alt_double.
Print Assumptions lw0_q_pow_m0.
Print Assumptions lw0_pi_mirror_bnd.
Print Assumptions lw0_niven_mirror.
Print Assumptions lw0_niven_deriv_mirror_even.
(* ================= Slice 365 two: the (1) HK K closed-form assembly (lw0_K_closure_F0Fq) ================= *)
(* ================================================================== *)
(* Slice 365 two: the K closed-form assembly (the 358R two-slice split, slice two; using the .vo assets of slice 361R one) *)
(* Material source: the frozen draft 358R §2.5 assembly pieces A10-A12 + the §3 load ledger; the statement face = the 355R receipt *)
(* §7.1.3 (1) HK slot verbatim (a file copy, the PROOFVAR-UNDESTRUCT recipe). *)
(* Proof body: the F expansion = Σ alt j·f^(2j) (A10) + bounded termwise extensionality of qsum (A11) + term-by-term pairing *)
(* of K_leg (using the conn_lo/conn_hi bridges + mirror_even + zero_0; the b-slot canonical pairing load position *)
(* the mismatch counterexample 20 ≠ 24 was confirmed by hand, and the assembly aligns with the (Zpos (Qden q) # 1) slot throughout). *)
(* The whole block born-in-place, using only existing on-file pieces, zero new axioms. *)
(* ================================================================== *)

(* ---- cons head-coefficient assimilation: equal head Q values + tail coefwise imply whole-list coefwise ---- *)
Lemma lw0_cons_coef_congr : forall (a a' : Q) (A B : QPoly),
  a == a' -> (forall i : nat, lw0_coef i A == lw0_coef i B) ->
  forall j : nat, lw0_coef j (cons a A) == lw0_coef j (cons a' B).
Proof.
  intros a a' A B Ha H j.
  destruct j as [|j'].
  - cbn [lw0_coef]. exact Ha.
  - cbn [lw0_coef]. apply H.
Qed.

(* ---- coefwise assimilation of the first slot of mul (induction on the A list; given directly by the D1/D2 expansions) ---- *)
Lemma lw0_coef_mul_congr : forall (A U V : QPoly),
  (forall i : nat, lw0_coef i U == lw0_coef i V) ->
  forall j : nat, lw0_coef j (qpoly_mul A U) == lw0_coef j (qpoly_mul A V).
Proof.
  intros A. induction A as [|c A IH]; intros U V H j.
  - cbn [qpoly_mul lw0_coef]. ring.
  - change (qpoly_mul (cons c%Q A) U)
      with (qpoly_add (qpoly_scalar c U) (cons 0%Q (qpoly_mul A U))).
    change (qpoly_mul (cons c%Q A) V)
      with (qpoly_add (qpoly_scalar c V) (cons 0%Q (qpoly_mul A V))).
    rewrite !lw0_coef_add, !lw0_coef_scalar.
    destruct j as [|j'].
    + cbn [lw0_coef]. rewrite (H 0%nat). apply Qeq_refl.
    + cbn [lw0_coef]. rewrite (H (Datatypes.S j')). rewrite (IH U V H j').
      apply Qeq_refl.
Qed.

(* ---- the qminus family bridge: the pi/mul forms and the z forms are fixpoint-structurally isomorphic, identical coefwise ---- *)
Lemma lw0_pi_qminus_z_bridge : forall (q : Q) (i j : nat),
  lw0_coef j (lw0_pi_qminus_pow q i) == lw0_coef j (lw0_qminus_pow q i).
Proof.
  intros q i. induction i as [|i IH]; intro j.
  - reflexivity.
  - cbn [lw0_pi_qminus_pow lw0_qminus_pow].
    rewrite (lw0_mul_comm (lw0_pi_qminus_pow q i) (cons q (cons (-1)%Q nil)) j).
    rewrite (lw0_mul_comm (lw0_qminus_pow q i) (cons q (cons (-1)%Q nil)) j).
    apply lw0_coef_mul_congr. exact IH.
Qed.

(* ---- the mono family bridge: the pi/t· forms and the z/cons forms (laid on 361R pi_mono_cons0 + cons0_congr) ---- *)
Lemma lw0_pi_mono_z_bridge : forall (i j : nat),
  lw0_coef j (lw0_pi_mono i) == lw0_coef j (lw0_mono i).
Proof.
  intros i. induction i as [|i IH]; intro j.
  - reflexivity.
  - rewrite lw0_pi_mono_cons0.
    change (lw0_mono (Datatypes.S i)) with (cons 0%Q (lw0_mono i)).
    exact (lw0_cons0_congr (lw0_pi_mono i) (lw0_mono i) j IH).
Qed.

(* ---- the closed form of q_pow (x#1): interconverted with Zpower_nat (closed definitionally by Qmake_mul) ---- *)
Lemma lw0_q_pow_one_base : forall (x : Z) (n : nat),
  q_pow (x # 1)%Q n == (Zpower_nat x n # 1)%Q.
Proof.
  intros x. induction n as [|n IH].
  - reflexivity.
  - change (q_pow (x # 1)%Q (Datatypes.S n))
      with ((x # 1)%Q * q_pow (x # 1)%Q n).
    rewrite IH.
    change (Zpower_nat x (Datatypes.S n)) with (x * Zpower_nat x n)%Z.
    apply lw0_Qmake_mul.
Qed.

(* ---- the niven scalar bridge: the Z-base closed form of b^n/n! (the division face eliminated via q_int_inv; ---- *)
(* ---- Qinv does not reduce on Z.of_nat elements = the first red point; switched to the two-stage Hmul + q_int_inv) ---- *)
Lemma lw0_niven_scalar_bridge : forall (x : Z) (n : nat),
  q_pow (x # 1)%Q n / q_fact n == (Zpower_nat x n # Pos.of_nat (fact n))%Q.
Proof.
  intros x n.
  assert (Hfn : (1 <= fact n)%nat) by (pose proof (fact_neq_0 n); lia).
  assert (Hz : (0 < Z.of_nat (fact n))%Z).
  { destruct (fact n) as [|k] eqn:Ek; [ exfalso; lia | lia ]. }
  assert (Hmul : q_pow (x # 1)%Q n
                 == (Zpower_nat x n # Pos.of_nat (fact n))%Q * (Z.of_nat (fact n) # 1)%Q).
  { rewrite lw0_q_pow_one_base. unfold Qeq, Qmult. cbn [Qnum Qden].
    rewrite Pos.mul_1_r, (lw0_posnat_zeq (fact n) Hfn). ring. }
  rewrite lw0_qfact_Z, Hmul.
  change ((Zpower_nat x n # Pos.of_nat (fact n))%Q * (Z.of_nat (fact n) # 1)%Q /
          (Z.of_nat (fact n) # 1)%Q)
    with ((Zpower_nat x n # Pos.of_nat (fact n))%Q * (Z.of_nat (fact n) # 1)%Q *
          / (Z.of_nat (fact n) # 1)%Q).
  assert (Hre : (Zpower_nat x n # Pos.of_nat (fact n))%Q * (Z.of_nat (fact n) # 1)%Q *
                / (Z.of_nat (fact n) # 1)%Q
                == (Zpower_nat x n # Pos.of_nat (fact n))%Q
                   * ((Z.of_nat (fact n) # 1)%Q * / (Z.of_nat (fact n) # 1)%Q)).
  { apply Qeq_sym. apply Qmult_assoc. }
  rewrite Hre.
  rewrite (lw0_q_int_inv (Z.of_nat (fact n)) Hz).
  ring.
Qed.

(* ---- the niven family bridge (A8): the pi-side bQ load form == the z-side Z-base form (coefwise; the canonical b-slot pairing position) ---- *)
Lemma lw0_niven_pi_z_bridge : forall (a : Z) (b : positive) (n j : nat),
  lw0_coef j (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)
  == lw0_coef j (lw0_niven_f_z (a # b)%Q (Zpos b) n).
Proof.
  intros a b n j. unfold lw0_niven_f, lw0_niven_f_z.
  rewrite !lw0_coef_scalar.
  rewrite (lw0_niven_scalar_bridge (Zpos b) n).
  assert (Hm : lw0_coef j (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow (a # b)%Q n))
               == lw0_coef j (qpoly_mul (lw0_mono n) (lw0_qminus_pow (a # b)%Q n))).
  { transitivity (lw0_coef j (qpoly_mul (lw0_pi_mono n) (lw0_qminus_pow (a # b)%Q n))).
    - apply lw0_coef_mul_congr. intro i. apply lw0_pi_qminus_z_bridge.
    - transitivity (lw0_coef j (qpoly_mul (lw0_qminus_pow (a # b)%Q n) (lw0_pi_mono n))).
      + apply lw0_mul_comm.
      + transitivity (lw0_coef j (qpoly_mul (lw0_qminus_pow (a # b)%Q n) (lw0_mono n))).
        * apply lw0_coef_mul_congr. intro i. apply lw0_pi_mono_z_bridge.
        * apply lw0_mul_comm. }
  rewrite Hm. apply Qeq_refl.
Qed.

(* ---- pi-side endpoint fact, the zero branch (the ab form; eval_iter_congr crosses the bridge using the z-side certified pieces) ---- *)
Lemma lw0_niven_deriv_zero_0_ab : forall (a : Z) (b : positive) (n k : nat),
  (k < n)%nat ->
  qpoly_eval (qpoly_deriv_iter k (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) 0 == 0.
Proof.
  intros a b n k Hk.
  transitivity (qpoly_eval (qpoly_deriv_iter k (lw0_niven_f_z (a # b)%Q (Zpos b) n)) 0).
  - apply (lw0_eval_iter_congr k _ _ 0 (fun j => lw0_niven_pi_z_bridge a b n j)).
  - apply lw0_niven_deriv_zero_0. exact Hk.
Qed.

(* ---- pi-side endpoint fact, the lo closed branch (the ab form; supplied directly by conn_lo) ---- *)
Lemma lw0_niven_deriv_conn_lo_ab : forall (a : Z) (b : positive) (n k : nat),
  (n <= k)%nat ->
  qpoly_eval (qpoly_deriv_iter k (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) 0
  == lw0_z_lo a (Zpos b) n k.
Proof.
  intros a b n k Hk.
  transitivity (qpoly_eval (qpoly_deriv_iter k (lw0_niven_f_z (a # b)%Q (Zpos b) n)) 0).
  - apply (lw0_eval_iter_congr k _ _ 0 (fun j => lw0_niven_pi_z_bridge a b n j)).
  - apply lw0_conn_lo. exact Hk.
Qed.

(* ---- pi-side endpoint fact, the hi closed branch (the ab form; supplied directly by conn_hi) ---- *)
Lemma lw0_niven_deriv_conn_hi_ab : forall (a : Z) (b : positive) (n j : nat),
  (n <= 2 * j)%nat -> (j <= n)%nat ->
  qpoly_eval (qpoly_deriv_iter (2 * j)%nat (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) 0
  == lw0_z_hi a (Zpos b) n (2 * (n - j))%nat.
Proof.
  intros a b n j H1 H2.
  transitivity (qpoly_eval (qpoly_deriv_iter (2 * j)%nat (lw0_niven_f_z (a # b)%Q (Zpos b) n)) 0).
  - apply (lw0_eval_iter_congr (2 * j)%nat _ _ 0 (fun i => lw0_niven_pi_z_bridge a b n i)).
  - apply lw0_conn_hi; assumption.
Qed.

(* ---- A10: the F expansion = Σ alt j·f^(2j) (the lw0_qsum definition step; given directly by qpoly_eval_add/scalar) ---- *)
Lemma lw0_F_eval_qsum : forall (f : qpoly) (J : nat) (x : Q),
  qpoly_eval (lw0_F f J) x
  == lw0_qsum (fun j : nat => lw0_alt j * qpoly_eval (qpoly_deriv_iter (2 * j)%nat f) x) J.
Proof.
  intros f J x. induction J as [|J' IH].
  - unfold lw0_F, lw0_F_aux. cbn [lw0_qsum].
    change (qpoly_deriv_iter (2 * 0)%nat f) with f.
    change (lw0_alt 0%nat) with 1%Q.
    rewrite qpoly_eval_scalar. ring.
  - unfold lw0_F. cbn [lw0_F_aux].
    change (lw0_F_aux f 1%Q J') with (lw0_F f J').
    rewrite qpoly_eval_add, qpoly_eval_scalar.
    rewrite IH. cbn [lw0_qsum]. ring.
Qed.

(* ---- A11: bounded termwise extensionality of qsum (pointwise equality j <= m implies equal sums; the split of a sum of two functions carried by the same piece) ---- *)
Lemma lw0_qsum_ext2 : forall (g h1 h2 : nat -> Q) (m : nat),
  (forall j : nat, (j <= m)%nat -> g j == h1 j + h2 j) ->
  lw0_qsum g m == lw0_qsum h1 m + lw0_qsum h2 m.
Proof.
  intros g h1 h2 m. induction m as [|m IH]; intro H.
  - cbn [lw0_qsum]. apply (H 0%nat (Nat.le_0_l 0%nat)).
  - cbn [lw0_qsum].
    rewrite (IH (fun j Hj => H j (Nat.le_le_succ_r _ _ Hj))).
    rewrite (H (Datatypes.S m) (Nat.le_refl (Datatypes.S m))).
    ring.
Qed.

(* ---- the (1) HK main piece: the K closed form (the statement face = the 355R §7.1.3 (1) HK slot verbatim; the early destruct decision (a,b) form) ---- *)
Lemma lw0_K_closure_F0Fq : forall (q : Q) (n : nat),
  lw0_K (Qnum q) (Zpos (Qden q)) n
  == qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) 0
     + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q.
Proof.
  intros q n. destruct q as [a b]. cbn [Qnum Qden].
  rewrite (lw0_F_eval_qsum (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n 0).
  rewrite (lw0_F_eval_qsum (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n ((a # b)%Q)).
  apply (lw0_qsum_ext2 (lw0_K_leg a (Zpos b) n)).
  intros j Hj. cbn beta. unfold lw0_K_leg.
  destruct (Nat.leb n (2 * j)) eqn:Hle.
  - apply Nat.leb_le in Hle.
    change (if true
            then lw0_z_lo a (Zpos b) n (2 * j) + lw0_z_hi a (Zpos b) n (2 * (n - j))
            else (0 # 1)%Q)
      with (lw0_z_lo a (Zpos b) n (2 * j) + lw0_z_hi a (Zpos b) n (2 * (n - j)))%Q.
    rewrite (lw0_alt_zsign j).
    rewrite (lw0_niven_deriv_conn_lo_ab a b n (2 * j)%nat Hle).
    rewrite (lw0_niven_deriv_mirror_even (a # b)%Q (Zpos b # 1)%Q n j).
    rewrite (lw0_niven_deriv_conn_hi_ab a b n j Hle Hj).
    ring.
  - apply Nat.leb_gt in Hle.
    change (if false
            then lw0_z_lo a (Zpos b) n (2 * j) + lw0_z_hi a (Zpos b) n (2 * (n - j))
            else (0 # 1)%Q)
      with (0 # 1)%Q.
    rewrite (lw0_niven_deriv_mirror_even (a # b)%Q (Zpos b # 1)%Q n j).
    rewrite (lw0_niven_deriv_zero_0_ab a b n (2 * j)%nat Hle).
    ring.
Qed.

(* ---- With-block PA anchor (slice 365 two; each shot judged Closed) ---- *)
Print Assumptions lw0_cons_coef_congr.
Print Assumptions lw0_coef_mul_congr.
Print Assumptions lw0_pi_qminus_z_bridge.
Print Assumptions lw0_pi_mono_z_bridge.
Print Assumptions lw0_q_pow_one_base.
Print Assumptions lw0_niven_scalar_bridge.
Print Assumptions lw0_niven_pi_z_bridge.
Print Assumptions lw0_niven_deriv_zero_0_ab.
Print Assumptions lw0_niven_deriv_conn_lo_ab.
Print Assumptions lw0_niven_deriv_conn_hi_ab.
Print Assumptions lw0_F_eval_qsum.
Print Assumptions lw0_qsum_ext2.
Print Assumptions lw0_K_closure_F0Fq.

(* ---------- The final-form prerequisite machinery of segment 2b-epsilon (a GAPASUME re-handover,
   with the sigma-double-prime route bypass registered) ----------
   [Genealogy] the gap goal form frozen at 355R §7.1.3, then closed by slice 365 two ((1) HK,
   lw0_K_closure_F0Fq on file), then assembled by this block.
   [Form] the vacated-name clause for the final form lw0_pitB_pair_rtail_vanish is maintained: the
   premise carrying form must not usurp the regex gate (2) of the 360 prerequisite gate (fail-loud: if
   the true form is absent it must be machine-visible with count 0); this piece = the on-file direct
   supply elimination of the (1) HK slot (lw0_K_closure_F0Fq q n directly supplies the first premise of
   vanish_gap, the type faces equal as verified by Check) + (2) the Hpair slot = the 355R §7.1.3 goal
   form carried explicitly verbatim (this block's statement face and the second premise of vanish_gap are
   byte-identical in source, the generator's single-source extraction is not re-struck, and the receipt
   normalization table is equal) + the conclusion face = interface face 3 of 341 e1aada59 verbatim.
   [Bypass registration] the full proof of (2) Hpair = the E_m equivalent rewrite [ibp_dbl +
   F_plus_deriv2_poly + sin_deriv2] + the pwi shift-weight bounds [not adopted] + instantiations of
   conv_pair_vanish, a hundred-line-scale engineering effort too large; this block consumes zero of the
   six sigma-double-prime pieces (landed at 363), and the proof body is one line (the vanish_gap direct
   supply), zero new analytic faces.
   [Final-form recipe] after (2) Hpair is closed by lw0_pitB_pair_conv (the closed form of the (2) Hpair
   conclusion face), the three final-form lines turnkey (the full text in the handover section of receipt
   366) are installed; after the final form is installed the 360 regex gate counts 1, a genuine
   satisfaction, and the L213 use spelling of block v4 2c-3 is unchanged. *)

Lemma lw0_pitB_pair_rtail_vanish_hpair : forall (q : Q) (n : nat),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
       QltT (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                               (lw0_sin_qp m) q
                   - qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) 0
                   - qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
                       * qpoly_eval (lw0_sin_qp m) q
                   + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
                       * qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q)) eps)) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
    QltT (Qabs (lw0_pitB_pair_rtail q n m)) eps).
Proof.
  intros q n Hpair eps Heps.
  exact (lw0_pitB_pair_rtail_vanish_gap q n (lw0_K_closure_F0Fq q n) Hpair eps Heps).
Qed.

(* ---------- With-block PA anchor (the (1) HK elimination + the (2) Hpair carrying face judged Closed) ---------- *)
Print Assumptions lw0_pitB_pair_rtail_vanish_hpair.
(* ================= 363: the three sigma-double-prime pieces + the poly-level F_plus_deriv2 variant ================= *)
(* ================================================================== *)
(* 363: the second of the three supply classes of the 355R GAPASUME handover: *)
(*   (1) the three poly-level identity pieces of sigma-double-prime (the statement faces frozen at the _tlw341 diechain draft L135-144; *)
(*     the three names lw0_sin_qp_deriv_poly / lw0_cos_qp_deriv_poly / lw0_sin_qp_deriv2 *)
(*     kept verbatim); (2) the poly-level F_plus_deriv2 variant lw0_F_plus_deriv2_poly. *)
(* [Table-alignment fine-tuning order] the `==` of the frozen statement faces has no type carrier on qpoly = list Q (the stdlib *)
(*   Qeq : Q -> Q -> Prop; the main piece at line 10,808 measured zero poly-level == on file; the L3460-area library *)
(*   note records explicitly that list-level derivative equations are not a reliable invariant under the lowest-degree-first-with-trailing-zeros representation) *)
(*   the equality carrier is switched to this block's lw0_qpoly_eq (coefficient-level positional equality of lw0_coef), the three names and operand *)
(*   structures kept verbatim; the use side lands losslessly via lw0_eval_len_indep (on file). *)
(* [Recipe] NOEVALIFT L1860 throughout: zero eval bridges (lw0_sin_qp_deriv_eval / *)
(*   lw0_cos_qp_deriv_eval consumed zero times), the only route = direct proof by induction on the aux list structure (the recipe counterpart = *)
(*   the poly-level redo of lw0_sin_aux_deriv_eval / lw0_cos_aux_deriv_eval_S); *)
(*   the red-point position = the qpoly_add structural step of qpoly_deriv (resolved by the lw0_coef_deriv coefficient bridge). *)
(* [Number-construction] the sin list-induction acc-generalized main lemma is composable: the Wp transform ((2j+2+r)·acc_r) fits the list *)
(*   recursion prefix pair (0, σ_j) exactly ((2j+3)·σ_j = ε_j); the cos-side master_C form *)
(*   (tail start 2j+2) fits likewise; the F block = the die-free closed-form pure algebra induction + the *)
(*   coefficient annihilation of die-to-deriv_iter (lw0_die_coef_zero × lw0_coef_deriv_iter_zero). *)
(* The whole block born-in-place, using only existing on-file pieces, zero new axioms. *)
(* ================================================================== *)

(* ---- D1 poly equality carrier: coefficient-level positional equality ---- *)
Definition lw0_qpoly_eq (p q : qpoly) :=
  forall j : nat, lw0_coef j p == lw0_coef j q.

(* ---- D2 trailing-zero shift: the coefficient list of t^m·p (lowest degree first) ---- *)
Fixpoint qpoly_shift (n : nat) (p : qpoly) : qpoly :=
  match n with
  | Datatypes.O => p
  | Datatypes.S m => cons 0%Q (qpoly_shift m p)
  end.

(* ---- the three Qmake bridge lemmas (Z successor / addition / equality transport) ---- *)
Lemma lw0_qmake_Z_succ : forall n : nat,
  (Z.of_nat (Datatypes.S n) # 1)%Q == ((Z.of_nat n # 1) + 1)%Q.
Proof.
  intro n.
  assert (Hn : Z.of_nat (Datatypes.S n) = (Z.of_nat n + 1)%Z) by lia.
  unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn; lia.
Qed.

Lemma lw0_qmake_add : forall n m : nat,
  (Z.of_nat (n + m) # 1)%Q == ((Z.of_nat n # 1) + (Z.of_nat m # 1))%Q.
Proof.
  intros n m.
  assert (Hn : Z.of_nat (n + m) = (Z.of_nat n + Z.of_nat m)%Z) by lia.
  unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn; lia.
Qed.

Lemma lw0_qmake_eq : forall z1 z2 : Z, z1 = z2 -> (z1 # 1)%Q == (z2 # 1)%Q.
Proof.
  intros z1 z2 H. unfold Qeq; cbn [Qnum Qden]; rewrite H; lia.
Qed.

Lemma lw0_qmake_2 : (Z.of_nat (Datatypes.S (Datatypes.S Datatypes.O)) # 1)%Q
                    == (1 + 1)%Q.
Proof. unfold Qeq; cbn [Qnum Qden Qplus Qmult]; lia. Qed.

Lemma lw0_qmake_1 : (Z.of_nat (Datatypes.S Datatypes.O) # 1)%Q == 1%Q.
Proof. unfold Qeq; cbn [Qnum Qden]; lia. Qed.

(* ---- the three equality pieces (reflexivity / symmetry / transitivity) ---- *)
Lemma lw0_qpoly_eq_refl : forall p : qpoly, lw0_qpoly_eq p p.
Proof. intros p j. apply Qeq_refl. Qed.

Lemma lw0_qpoly_eq_sym : forall p q : qpoly,
  lw0_qpoly_eq p q -> lw0_qpoly_eq q p.
Proof. intros p q H j. apply Qeq_sym. apply H. Qed.

Lemma lw0_qpoly_eq_trans : forall p q r : qpoly,
  lw0_qpoly_eq p q -> lw0_qpoly_eq q r -> lw0_qpoly_eq p r.
Proof. intros p q r H1 H2 j. apply Qeq_trans with (lw0_coef j q).
  apply H1. apply H2. Qed.

(* ---- cons congruence / addition congruence / associativity of addition ---- *)
Lemma lw0_cons_congr : forall (a b : Q) (p q : qpoly),
  a == b -> lw0_qpoly_eq p q -> lw0_qpoly_eq (cons a p) (cons b q).
Proof.
  intros a b p q Hab Hp j. destruct j as [|j'].
  - simpl. exact Hab.
  - simpl. exact (Hp j').
Qed.

Lemma lw0_qpoly_eq_add : forall p1 q1 p2 q2 : qpoly,
  lw0_qpoly_eq p1 q1 -> lw0_qpoly_eq p2 q2 ->
  lw0_qpoly_eq (qpoly_add p1 p2) (qpoly_add q1 q2).
Proof.
  intros p1 q1 p2 q2 H1 H2 j.
  rewrite lw0_coef_add, lw0_coef_add.
  apply Qeq_trans with (lw0_coef j q1 + lw0_coef j p2)%Q.
  - rewrite (H1 j). ring.
  - rewrite (H2 j). ring.
Qed.

Lemma lw0_qpoly_add_assoc : forall p q r : qpoly,
  lw0_qpoly_eq (qpoly_add (qpoly_add p q) r) (qpoly_add p (qpoly_add q r)).
Proof.
  intros p q r k. repeat rewrite lw0_coef_add. ring.
Qed.

(* ---- deriv congruence (red-point resolution: the lw0_coef_deriv coefficient bridge) ---- *)
Lemma lw0_qpoly_eq_deriv : forall p q : qpoly,
  lw0_qpoly_eq p q -> lw0_qpoly_eq (qpoly_deriv p) (qpoly_deriv q).
Proof.
  intros p q H j.
  rewrite lw0_coef_deriv, (H (Datatypes.S j)), lw0_coef_deriv. reflexivity.
Qed.

(* ---- the shift coefficient family ---- *)
Lemma lw0_coef_shift : forall (n r : nat) (p : qpoly),
  lw0_coef (n + r)%nat (qpoly_shift n p) == lw0_coef r p.
Proof.
  induction n as [|n IH]; intros r p.
  - simpl. reflexivity.
  - replace (Datatypes.S n + r)%nat with (Datatypes.S (n + r))%nat by lia.
    simpl. exact (IH r p).
Qed.

Lemma lw0_coef_shift_1 : forall (r : nat) (p : qpoly),
  lw0_coef (Datatypes.S r) (qpoly_shift 1 p) == lw0_coef r p.
Proof. intros r p. exact (lw0_coef_shift 1 r p). Qed.

Lemma lw0_coef_shift_2 : forall (r : nat) (p : qpoly),
  lw0_coef (Datatypes.S (Datatypes.S r)) (qpoly_shift 2 p) == lw0_coef r p.
Proof. intros r p. exact (lw0_coef_shift 2 r p). Qed.

Lemma lw0_coef_shift_lt : forall (m k : nat) (p : qpoly),
  (k < m)%nat -> lw0_coef k (qpoly_shift m p) == 0%Q.
Proof.
  induction m as [|m IH]; intros k p Hk.
  - exfalso. lia.
  - destruct k as [|k'].
    + reflexivity.
    + simpl. apply IH. lia.
Qed.

(* The uniform coefficient shape of a one-step shift (the k·w_k closed form after deriv; the k=0 branch 0·w_0 = 0 by zero absorption) *)
Lemma lw0_shift1_deriv_coef : forall (k : nat) (w : qpoly),
  lw0_coef k (qpoly_shift 1 (qpoly_deriv w)) == (Z.of_nat k # 1)%Q * lw0_coef k w.
Proof.
  intros k w. destruct k as [|k'].
  - rewrite (lw0_coef_shift_lt 1 0 (qpoly_deriv w)) by lia.
    change (Z.of_nat Datatypes.O # 1)%Q with 0%Q.
    symmetry. apply Qmult_0_l.
  - rewrite lw0_coef_shift_1, lw0_coef_deriv. reflexivity.
Qed.

(* ---- the five shift pieces: distributivity / composition / push-in / the zero list / congruence ---- *)
Lemma lw0_shift_add : forall (m : nat) (p q : qpoly),
  lw0_qpoly_eq (qpoly_shift m (qpoly_add p q))
               (qpoly_add (qpoly_shift m p) (qpoly_shift m q)).
Proof.
  induction m as [|m IH]; intros p q k.
  - reflexivity.
  - destruct k as [|k'].
    + cbn [lw0_coef qpoly_shift qpoly_add]. ring.
    + cbn [lw0_coef qpoly_shift qpoly_add]. exact (IH p q k').
Qed.

Lemma lw0_shift_shift : forall (m n : nat) (p : qpoly),
  lw0_qpoly_eq (qpoly_shift (m + n) p) (qpoly_shift m (qpoly_shift n p)).
Proof.
  induction m as [|m IH]; intros n p k.
  - reflexivity.
  - replace (Datatypes.S m + n)%nat with (Datatypes.S (m + n))%nat by lia.
    destruct k as [|k'].
    + reflexivity.
    + cbn [lw0_coef qpoly_shift]. exact (IH n p k').
Qed.

Lemma lw0_shift_push : forall (m : nat) (y : Q) (w : qpoly),
  lw0_qpoly_eq (qpoly_shift (Datatypes.S m) (cons y w))
               (qpoly_add (qpoly_shift (Datatypes.S m) (cons y nil))
                          (qpoly_shift (Datatypes.S (Datatypes.S m)) w)).
Proof.
  induction m as [|m IH]; intros y w.
  - cbn [qpoly_shift qpoly_add].
    apply lw0_cons_congr; [ring |].
    apply lw0_cons_congr; [ring | apply lw0_qpoly_eq_refl].
  - cbn [qpoly_shift qpoly_add].
    apply lw0_cons_congr; [ring | apply IH].
Qed.

Lemma lw0_shift_nil : forall m : nat, lw0_qpoly_eq (qpoly_shift m nil) nil.
Proof.
  induction m as [|m IH].
  - intro k. reflexivity.
  - intro k. destruct k as [|k'].
    + reflexivity.
    + simpl. exact (IH k').
Qed.

Lemma lw0_shift_congr : forall (m : nat) (p q : qpoly),
  lw0_qpoly_eq p q -> lw0_qpoly_eq (qpoly_shift m p) (qpoly_shift m q).
Proof.
  intros m p q H k.
  destruct (Nat.le_gt_cases m k) as [Hle | Hgt].
  - assert (Hr : k = (m + (k - m))%nat) by lia.
    rewrite Hr.
    rewrite (lw0_coef_shift m (k - m) p).
    rewrite (lw0_coef_shift m (k - m) q).
    apply H.
  - rewrite (lw0_coef_shift_lt m k p Hgt).
    rewrite (lw0_coef_shift_lt m k q Hgt). ring.
Qed.

(* ---- binary cons vs shift2 disassembly (the head-pair pinned form) ---- *)
Lemma lw0_cons2_shift2 : forall (a b : Q) (w : qpoly),
  lw0_qpoly_eq (cons a (cons b w))
               (qpoly_add (cons a (cons b nil)) (qpoly_shift 2 w)).
Proof.
  intros a b w k. rewrite lw0_coef_add. destruct k as [|k'].
  - cbn [lw0_coef]. rewrite (lw0_coef_shift_lt 2 0 w) by lia. ring.
  - destruct k' as [|k''].
    + cbn [lw0_coef]. rewrite (lw0_coef_shift_lt 2 1 w) by lia. ring.
    + rewrite lw0_coef_shift_2.
      cbn [lw0_coef].
      ring.
Qed.

(* ---- the scalar duality piece (head-pair assembly) ---- *)
Lemma lw0_scal_pair_shift : forall (c x y : Q) (w : qpoly),
  lw0_qpoly_eq (qpoly_scalar c (cons x (cons y w)))
               (qpoly_add (qpoly_scalar c (cons x (cons y nil)))
                          (qpoly_shift 2 (qpoly_scalar c w))).
Proof.
  intros c x y w k. cbn [qpoly_scalar].
  rewrite lw0_coef_add. destruct k as [|k'].
  - rewrite (lw0_coef_shift_lt 2 0 (qpoly_scalar c w)) by lia.
    cbn [lw0_coef].
    ring.
  - destruct k' as [|k''].
    + rewrite (lw0_coef_shift_lt 2 1 (qpoly_scalar c w)) by lia.
      cbn [lw0_coef].
      ring.
    + rewrite lw0_coef_shift_2.
      cbn [lw0_coef].
      ring.
Qed.

(* ---- the sin-list scalar assembly (supplying the master_C step) ---- *)
Lemma lw0_sin_aux_scal_append : forall (j : nat) (c : Q) (w : qpoly),
  lw0_qpoly_eq (qpoly_scalar c (lw0_sin_aux j w))
               (qpoly_add (qpoly_scalar c (lw0_sin_aux j nil))
                          (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                       (qpoly_scalar c w))).
Proof.
  induction j as [|j IH]; intros c w k.
  - cbn [lw0_sin_aux qpoly_scalar].
    rewrite lw0_coef_add. destruct k as [|k'].
    + rewrite (lw0_coef_shift_lt (Datatypes.S (Datatypes.S (0 + 0))) Datatypes.O (qpoly_scalar c w)) by lia.
      cbn [lw0_coef].
      ring.
    + destruct k' as [|k''].
      * rewrite (lw0_coef_shift_lt (Datatypes.S (Datatypes.S (0 + 0))) (Datatypes.S Datatypes.O) (qpoly_scalar c w)) by lia.
        cbn [lw0_coef].
        ring.
      * rewrite lw0_coef_shift_2.
        cbn [lw0_coef].
        ring.
  - cbn [lw0_sin_aux].
    set (cig := (q_pow (-1) (Datatypes.S j)
                 / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q).
    rewrite (IH c (cons 0%Q (cons cig w)) k).
    rewrite (lw0_coef_add k (qpoly_scalar c (lw0_sin_aux j nil))
               (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                            (qpoly_scalar c (cons 0%Q (cons cig w))))).
    rewrite (lw0_coef_add k (qpoly_scalar c (lw0_sin_aux j (cons 0%Q (cons cig nil))))
               (qpoly_shift (Datatypes.S (Datatypes.S (Datatypes.S j + Datatypes.S j)))
                            (qpoly_scalar c w))).
    rewrite (IH c (cons 0%Q (cons cig nil)) k).
    rewrite (lw0_coef_add k (qpoly_scalar c (lw0_sin_aux j nil))
               (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                            (qpoly_scalar c (cons 0%Q (cons cig nil))))).
    (* The qpoly-layer identity chain of the S1 term (constructed term by term with congruence combinators,
       zero forall-form rewrites:
       barrier law: under lw0_coef/qpoly_shift there are zero morphisms, and forall-form lemmas match
       only at the root body; the precedent is on file) *)
    pose proof (lw0_shift_congr (Datatypes.S (Datatypes.S (j + j)))
                  (qpoly_scalar c (cons 0%Q (cons cig w)))
                  (qpoly_add (qpoly_scalar c (cons 0%Q (cons cig nil)))
                             (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O))
                                          (qpoly_scalar c w)))
                  (lw0_scal_pair_shift c 0%Q cig w)) as Hid1.
    pose proof (lw0_shift_add (Datatypes.S (Datatypes.S (j + j)))
                  (qpoly_scalar c (cons 0%Q (cons cig nil)))
                  (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O))
                               (qpoly_scalar c w))) as Hid2.
    pose proof (lw0_shift_shift (Datatypes.S (Datatypes.S (j + j)))
                  (Datatypes.S (Datatypes.S Datatypes.O)) (qpoly_scalar c w)) as Hid3.
    pose proof (lw0_qpoly_eq_sym _ _ Hid3) as Hid3s.
    pose proof (lw0_qpoly_eq_trans _ _ _ Hid1 Hid2) as Hid12.
    pose proof (lw0_qpoly_eq_add _ _ _ _
                  (lw0_qpoly_eq_refl (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                      (qpoly_scalar c (cons 0%Q (cons cig nil)))))
                  Hid3s) as HidF.
    pose proof (lw0_qpoly_eq_trans _ _ _ Hid12 HidF) as Hid.
    specialize (Hid k).
    rewrite Hid.
    rewrite (lw0_coef_add k (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                            (qpoly_scalar c (cons 0%Q (cons cig nil))))
               (qpoly_shift (Datatypes.S (Datatypes.S (j + j)) + Datatypes.S (Datatypes.S Datatypes.O))
                            (qpoly_scalar c w))).
    replace (Datatypes.S (Datatypes.S (j + j)) + 2)%nat
      with (Datatypes.S (Datatypes.S (Datatypes.S j + Datatypes.S j)))%nat
      by lia.
    ring.
Qed.

(* ---- the two aux-list congruence pieces (supplying the master step) ---- *)
Lemma lw0_cos_aux_congr : forall (j : nat) (w1 w2 : qpoly),
  lw0_qpoly_eq w1 w2 -> lw0_qpoly_eq (lw0_cos_aux j w1) (lw0_cos_aux j w2).
Proof.
  induction j as [|j IH]; intros w1 w2 H k.
  - destruct k as [|k'].
    + reflexivity.
    + simpl. exact (H k').
  - cbn [lw0_cos_aux].
    apply IH. intro k0. destruct k0 as [|k0].
    + reflexivity.
    + destruct k0 as [|k0'].
      * reflexivity.
      * simpl. exact (H k0').
Qed.

Lemma lw0_sin_aux_congr : forall (j : nat) (w1 w2 : qpoly),
  lw0_qpoly_eq w1 w2 -> lw0_qpoly_eq (lw0_sin_aux j w1) (lw0_sin_aux j w2).
Proof.
  induction j as [|j IH]; intros w1 w2 H k.
  - destruct k as [|k'].
    + reflexivity.
    + destruct k' as [|k''].
      * reflexivity.
      * simpl. exact (H k'').
  - cbn [lw0_sin_aux].
    apply IH. intro k0. destruct k0 as [|k0].
    + reflexivity.
    + destruct k0 as [|k0'].
      * reflexivity.
      * simpl. exact (H k0').
Qed.

(* ---- the D3/D4 transformers: tail carriers ((2j+2+r)·acc_r) / ((2j+3+r)·acc_r) ---- *)
Definition lw0_Wp (j : nat) (acc : qpoly) : qpoly :=
  qpoly_add (qpoly_scalar (Z.of_nat (Datatypes.S (Datatypes.S (j + j))) # 1)%Q acc)
            (qpoly_shift 1 (qpoly_deriv acc)).

Definition lw0_Xc (j : nat) (acc : qpoly) : qpoly :=
  qpoly_add (qpoly_scalar
               (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))) # 1)%Q
               acc)
            (qpoly_shift 1 (qpoly_deriv acc)).

Lemma lw0_Wp_nil : forall j : nat, lw0_qpoly_eq (lw0_Wp j nil) nil.
Proof.
  intros j k. unfold lw0_Wp.
  rewrite lw0_coef_add, lw0_coef_scalar.
  destruct k; simpl; ring.
Qed.

Lemma lw0_Xc_nil : forall j : nat, lw0_qpoly_eq (lw0_Xc j nil) nil.
Proof.
  intros j k. unfold lw0_Xc.
  rewrite lw0_coef_add, lw0_coef_scalar.
  destruct k; simpl; ring.
Qed.

(* ---- the Wp push-in: Wp j (0::c::acc) = 0 :: ((2j+3)·c) :: Wp (S j) acc ---- *)
Lemma lw0_Wp_push : forall (j : nat) (c : Q) (acc : qpoly),
  lw0_qpoly_eq (lw0_Wp j (cons 0%Q (cons c acc)))
               (cons 0%Q
                  (cons ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))) # 1)%Q * c)%Q
                        (lw0_Wp (Datatypes.S j) acc))).
Proof.
  intros j c acc k.
  unfold lw0_Wp.
  rewrite lw0_coef_add, lw0_coef_scalar.
  destruct k as [|k'].
  - rewrite (lw0_coef_shift_lt 1 0 (qpoly_deriv (cons 0%Q (cons c acc)))) by lia.
    cbn [lw0_coef].
    ring.
  - destruct k' as [|k''].
    + rewrite lw0_coef_shift_1, lw0_coef_deriv.
      cbn [lw0_coef].
      rewrite (lw0_qmake_Z_succ (Datatypes.S (Datatypes.S (j + j)))), lw0_qmake_1. ring.
    + rewrite lw0_coef_shift_1, lw0_coef_deriv.
      cbn [lw0_coef].
      unfold lw0_Wp.
      rewrite lw0_coef_add, lw0_coef_scalar, lw0_shift1_deriv_coef.
      cbn [lw0_coef].
      replace (Datatypes.S (Datatypes.S k''))%nat with (k'' + 2)%nat by lia.
      replace (Datatypes.S j + Datatypes.S j)%nat
        with (Datatypes.S (Datatypes.S (j + j)))%nat by lia.
      replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))))%nat
        with ((Datatypes.S (Datatypes.S (j + j))) + 2)%nat by lia.
      rewrite (lw0_qmake_add k'' (Datatypes.S (Datatypes.S Datatypes.O))).
      rewrite (lw0_qmake_add (Datatypes.S (Datatypes.S (j + j)))
                (Datatypes.S (Datatypes.S Datatypes.O))).
      rewrite lw0_qmake_2.
      ring.
Qed.

(* ---- the Xc push-in: Xc j (0::c::acc) = 0 :: ((2j+4)·c) :: Xc (S j) acc ---- *)
Lemma lw0_Xc_push : forall (j : nat) (c : Q) (acc : qpoly),
  lw0_qpoly_eq (lw0_Xc j (cons 0%Q (cons c acc)))
               (cons 0%Q
                  (cons ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j))))) # 1)%Q * c)%Q
                        (lw0_Xc (Datatypes.S j) acc))).
Proof.
  intros j c acc k.
  unfold lw0_Xc.
  rewrite lw0_coef_add, lw0_coef_scalar.
  destruct k as [|k'].
  - rewrite (lw0_coef_shift_lt 1 0 (qpoly_deriv (cons 0%Q (cons c acc)))) by lia.
    cbn [lw0_coef].
    ring.
  - destruct k' as [|k''].
    + rewrite lw0_coef_shift_1, lw0_coef_deriv.
      cbn [lw0_coef].
      replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))))%nat
        with ((Datatypes.S (Datatypes.S (Datatypes.S (j + j))))
                + Datatypes.S Datatypes.O)%nat by lia.
      rewrite lw0_qmake_add, lw0_qmake_1. ring.
    + rewrite lw0_coef_shift_1, lw0_coef_deriv.
      cbn [lw0_coef].
      unfold lw0_Xc.
      rewrite lw0_coef_add, lw0_coef_scalar, lw0_shift1_deriv_coef.
      cbn [lw0_coef].
      replace (Datatypes.S (Datatypes.S k''))%nat with (k'' + 2)%nat by lia.
      replace (Datatypes.S j + Datatypes.S j)%nat
        with (Datatypes.S (Datatypes.S (j + j)))%nat by lia.
      replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j))))))%nat
        with ((Datatypes.S (Datatypes.S (Datatypes.S (j + j)))) + 2)%nat by lia.
      rewrite (lw0_qmake_add k'' (Datatypes.S (Datatypes.S Datatypes.O))).
      rewrite (lw0_qmake_add (Datatypes.S (Datatypes.S (Datatypes.S (j + j))))
                (Datatypes.S (Datatypes.S Datatypes.O))).
      rewrite lw0_qmake_2.
      ring.
Qed.

(* ---- the two Qmake arithmetic key pieces (Hkey/Hkey2 promoted to top level; the master use face made exact) ---- *)
Lemma lw0_sin_qmake_key : forall j : nat,
  ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (j + j))))) # 1)%Q
    * ((q_pow (-1) (Datatypes.S j)
        / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)
  == ((q_pow (-1) (Datatypes.S j)
       / q_fact (Datatypes.S (Datatypes.S (2 * j)))))%Q.
Proof.
  intros j.
  transitivity ((((Z.of_nat (Datatypes.S (Datatypes.S (j + j)))) # 1)%Q + 1)
    * ((q_pow (-1) (Datatypes.S j)
        / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)).
  - rewrite (lw0_qmake_Z_succ (Datatypes.S (Datatypes.S (j + j)))). ring.
  - replace (Datatypes.S (Datatypes.S (j + j)))%nat
      with (Datatypes.S (Datatypes.S (2 * j)))%nat by lia.
    assert (Hpos : (0 < Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Z) by lia.
    assert (Hn3 : Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))
                = (Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) + 1)%Z) by lia.
    assert (Hz3 : ((Z.of_nat (Datatypes.S (Datatypes.S (2 * j))) # 1)%Q + 1)
                == (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))) # 1))
      by (unfold Qeq; cbn [Qnum Qden Qplus Qmult]; rewrite Hn3; lia).
    rewrite Hz3.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (Datatypes.S (2 * j))))).
    rewrite (lw0_q_div_int_mul_gen
               (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))
               (q_pow (-1) (Datatypes.S j))
               (q_fact (Datatypes.S (Datatypes.S (2 * j)))) Hpos).
    reflexivity.
Qed.

Lemma lw0_cos_qmake_key : forall j : nat,
  ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))))) # 1)%Q
    * ((q_pow (-1) (Datatypes.S (Datatypes.S j))
        / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S j))))%Q)
  == (-1)%Q * ((q_pow (-1) (Datatypes.S j)
                / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q).
Proof.
  intros j.
  assert (Hpos : (0 < Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))%Z)
    by lia.
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))))%nat
    with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%nat by lia.
  replace (Datatypes.S (Datatypes.S (2 * Datatypes.S j)))%nat
    with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%nat by lia.
  change (q_pow (-1) (Datatypes.S (Datatypes.S j)))
    with ((-1)%Q * q_pow (-1) (Datatypes.S j))%Q.
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))).
  rewrite (lw0_q_div_int_mul_gen
             (Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))))
             ((-1)%Q * q_pow (-1) (Datatypes.S j))%Q
             (q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j))))) Hpos).
  unfold Qdiv. ring.
Qed.

(* ---- master_S: the poly-level main lemma of the derivative of the sin list (acc generalized; NOEVALIFT direct proof) ---- *)
Lemma lw0_sin_aux_deriv_poly_gen : forall (j : nat) (acc : qpoly),
  lw0_qpoly_eq (qpoly_deriv (lw0_sin_aux j acc)) (lw0_cos_aux j (lw0_Wp j acc)).
Proof.
  induction j as [|j IH]; intros acc.
  - intro k.
    change (lw0_sin_aux Datatypes.O acc)
      with (cons 0%Q (cons (q_pow (-1) 0 / q_fact 1)%Q acc)).
    change (lw0_cos_aux Datatypes.O (lw0_Wp Datatypes.O acc))
      with (cons (q_pow (-1) 0 / q_fact 0)%Q (lw0_Wp Datatypes.O acc)).
    rewrite lw0_coef_deriv.
    destruct k as [|k'].
    + change (Z.of_nat (Datatypes.S Datatypes.O)) with 1%Z.
      cbn [lw0_coef].
      change (q_pow (-1) 0 / q_fact 1) with 1%Q.
      change (q_pow (-1) 0 / q_fact 0) with 1%Q.
      ring.
    + cbn [lw0_coef].
      unfold lw0_Wp.
      rewrite lw0_coef_add, lw0_coef_scalar, lw0_shift1_deriv_coef.
      replace (Datatypes.S (Datatypes.S k'))%nat
        with (Datatypes.S (Datatypes.S (0 + 0)) + k')%nat by lia.
      rewrite lw0_qmake_add.
      ring.
  - change (lw0_sin_aux (Datatypes.S j) acc)
      with (lw0_sin_aux j (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S j)
                      / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                 acc))).
    change (lw0_cos_aux (Datatypes.S j) (lw0_Wp (Datatypes.S j) acc))
      with (lw0_cos_aux j (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S j)
                      / q_fact (Datatypes.S (Datatypes.S (2 * j))))%Q
                 (lw0_Wp (Datatypes.S j) acc)))).
    apply (lw0_qpoly_eq_trans _ (lw0_cos_aux j (lw0_Wp j (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S j)
                      / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                 acc))))).
    + exact (IH (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S j)
                      / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                 acc))).
    + apply lw0_cos_aux_congr.
      apply (lw0_qpoly_eq_trans _ (cons 0%Q
              (cons ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (j + j)))) # 1)%Q
                      * (q_pow (-1) (Datatypes.S j)
                         / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q
                 (lw0_Wp (Datatypes.S j) acc)))).
      * exact (lw0_Wp_push j (q_pow (-1) (Datatypes.S j)
                           / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q acc).
      * apply lw0_cons_congr.
        -- ring.
        -- apply lw0_cons_congr.
           ++ exact (lw0_sin_qmake_key j).
           ++ apply lw0_qpoly_eq_refl.
Qed.

(* ---- master_C: the poly-level main lemma of the derivative of the cos list (acc generalized; tail start 2j+2) ---- *)
Lemma lw0_cos_aux_deriv_S_poly_gen : forall (j : nat) (acc : qpoly),
  lw0_qpoly_eq (qpoly_deriv (lw0_cos_aux (Datatypes.S j) acc))
               (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux j nil))
                          (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                       (lw0_Xc j acc))).
Proof.
  induction j as [|j IH]; intros acc.
  - intro k.
    change (lw0_cos_aux (Datatypes.S Datatypes.O) acc)
      with (cons (q_pow (-1) 0 / q_fact 0)%Q
              (cons 0%Q
                 (cons (q_pow (-1) (Datatypes.S Datatypes.O)
                         / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.O))))%Q
                    acc))).
    change (lw0_sin_aux Datatypes.O nil)
      with (cons 0%Q (cons (q_pow (-1) 0 / q_fact 1)%Q nil)).
    rewrite lw0_coef_deriv.
    rewrite lw0_coef_add.
    destruct k as [|k'].
    + rewrite (lw0_coef_shift_lt (Datatypes.S (Datatypes.S (Datatypes.O + Datatypes.O))) Datatypes.O (lw0_Xc Datatypes.O acc)) by lia.
      rewrite lw0_coef_scalar.
      cbn [lw0_coef].
      change (Z.of_nat (Datatypes.S Datatypes.O)) with 1%Z.
      ring.
    + destruct k' as [|k''].
      * rewrite (lw0_coef_shift_lt (Datatypes.S (Datatypes.S (Datatypes.O + Datatypes.O))) (Datatypes.S Datatypes.O) (lw0_Xc Datatypes.O acc)) by lia.
        rewrite lw0_coef_scalar.
        cbn [lw0_coef].
        change (q_pow (-1) 0 / q_fact 1) with 1%Q.
        change (q_pow (-1) (Datatypes.S Datatypes.O)
                  / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.O))))
          with ((-1) # 2)%Q.
        change (Z.of_nat (Datatypes.S (Datatypes.S Datatypes.O)) # 1) with (1 + 1)%Q.
        ring.
      * rewrite lw0_coef_shift_2.
        unfold lw0_Xc.
        rewrite lw0_coef_add, !lw0_coef_scalar, lw0_shift1_deriv_coef.
        cbn [lw0_coef].
        replace (Datatypes.S (Datatypes.S (Datatypes.S k'')))%nat
          with (Datatypes.S (Datatypes.S (Datatypes.S (0 + 0))) + k'')%nat by lia.
        rewrite lw0_qmake_add.
        ring.
  - change (lw0_cos_aux (Datatypes.S (Datatypes.S j)) acc)
      with (lw0_cos_aux (Datatypes.S j) (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S (Datatypes.S j))
                      / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S j))))%Q
                 acc))).
    change (lw0_sin_aux (Datatypes.S j) nil)
      with (lw0_sin_aux j (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S j)
                      / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                 nil))).
    replace (Datatypes.S (Datatypes.S (Datatypes.S j + Datatypes.S j)))%nat
      with (Datatypes.S (Datatypes.S (j + j)) + 2)%nat by lia.
    apply (lw0_qpoly_eq_trans _ (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux j nil)) (qpoly_shift (Datatypes.S (Datatypes.S (j + j))) (lw0_Xc j (cons 0%Q (cons (q_pow (-1) (Datatypes.S (Datatypes.S j)) / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S j))))%Q acc)))))).
    + exact (IH (cons 0%Q
              (cons (q_pow (-1) (Datatypes.S (Datatypes.S j))
                      / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S j))))%Q
                 acc))).
    + apply (lw0_qpoly_eq_trans _ (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux j nil)) (qpoly_shift (Datatypes.S (Datatypes.S (j + j))) (cons 0%Q (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j) / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q (lw0_Xc (Datatypes.S j) acc)))))).
      * apply lw0_qpoly_eq_add.
        -- apply lw0_qpoly_eq_refl.
        -- apply lw0_shift_congr.
           apply (lw0_qpoly_eq_trans _ (cons 0%Q
                    (cons ((Z.of_nat (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (j + j))))) # 1)%Q
                            * (q_pow (-1) (Datatypes.S (Datatypes.S j))
                               / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S j))))%Q)%Q
                       (lw0_Xc (Datatypes.S j) acc)))).
           ++ exact (lw0_Xc_push j (q_pow (-1) (Datatypes.S (Datatypes.S j))
                                / q_fact (Datatypes.S (Datatypes.S (2 * Datatypes.S j))))%Q acc).
           ++ apply lw0_cons_congr.
              ** ring.
              ** apply lw0_cons_congr.
                 --- exact (lw0_cos_qmake_key j).
                 --- apply lw0_qpoly_eq_refl.
      * apply (lw0_qpoly_eq_trans _ (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux j nil)) (qpoly_add (qpoly_shift (Datatypes.S (Datatypes.S (j + j))) (cons 0%Q (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j) / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q nil))) (qpoly_shift (Datatypes.S (Datatypes.S (j + j))) (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O)) (lw0_Xc (Datatypes.S j) acc)))))).
        -- apply lw0_qpoly_eq_add.
           ++ apply lw0_qpoly_eq_refl.
           ++ apply (lw0_qpoly_eq_trans _ (qpoly_shift (Datatypes.S (Datatypes.S (j + j))) (qpoly_add (cons 0%Q (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j) / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q nil)) (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O)) (lw0_Xc (Datatypes.S j) acc))))).
           --- apply lw0_shift_congr.
               exact (lw0_cons2_shift2 0%Q
                        ((-1)%Q * (q_pow (-1) (Datatypes.S j) / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q
                        (lw0_Xc (Datatypes.S j) acc)).
           --- exact (lw0_shift_add (Datatypes.S (Datatypes.S (j + j)))
                       (cons 0%Q
                          (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j) / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q
                             nil))
                       (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O))
                                    (lw0_Xc (Datatypes.S j) acc))).
        -- apply (lw0_qpoly_eq_trans _
                    (qpoly_add (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux j nil))
                               (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                            (cons ((-1)%Q * 0%Q)%Q
                                               (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j)
                                                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q
                                                  nil))))
                              (qpoly_shift (Datatypes.S (Datatypes.S (j + j)) + 2)
                                           (lw0_Xc (Datatypes.S j) acc)))).
           ++ apply (lw0_qpoly_eq_trans _
                       (qpoly_add (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux j nil))
                                  (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                               (cons 0%Q
                                                  (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j)
                                                             / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q
                                                     nil))))
                                 (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                              (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O))
                                                           (lw0_Xc (Datatypes.S j) acc))))).
              ** exact (lw0_qpoly_eq_sym _ _
                          (lw0_qpoly_add_assoc (qpoly_scalar (-1)%Q (lw0_sin_aux j nil))
                             (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                          (cons 0%Q
                                             (cons ((-1)%Q * (q_pow (-1) (Datatypes.S j)
                                                        / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q)%Q
                                               nil)))
                             (qpoly_shift (Datatypes.S (Datatypes.S (j + j)))
                                          (qpoly_shift (Datatypes.S (Datatypes.S Datatypes.O))
                                                       (lw0_Xc (Datatypes.S j) acc))))).
              ** apply lw0_qpoly_eq_add.
                 --- apply lw0_qpoly_eq_add.
                     +++ apply lw0_qpoly_eq_refl.
                     +++ apply lw0_shift_congr. apply lw0_cons_congr.
                         ---- ring.
                         ---- apply lw0_qpoly_eq_refl.
                 --- exact (lw0_qpoly_eq_sym _ _
                              (lw0_shift_shift (Datatypes.S (Datatypes.S (j + j)))
                                 (Datatypes.S (Datatypes.S Datatypes.O))
                                 (lw0_Xc (Datatypes.S j) acc))).
           ++ apply lw0_qpoly_eq_add.
              ** exact (lw0_qpoly_eq_sym _ _
                          (lw0_sin_aux_scal_append j (-1)%Q
                             (cons 0%Q
                                (cons (q_pow (-1) (Datatypes.S j)
                                        / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                                   nil)))).
              ** apply lw0_qpoly_eq_refl.
Qed.

(* ---- the three sigma-double-prime pieces (frozen names; the carrier = lw0_qpoly_eq, see the block head for the table-alignment fine-tuning order) ---- *)
Lemma lw0_sin_qp_deriv_poly : forall N : nat,
  lw0_qpoly_eq (qpoly_deriv (lw0_sin_qp N)) (lw0_cos_qp N).
Proof.
  intro N. unfold lw0_sin_qp, lw0_cos_qp.
  apply (lw0_qpoly_eq_trans _ (lw0_cos_aux N (lw0_Wp N nil))).
  - apply lw0_sin_aux_deriv_poly_gen.
  - apply (lw0_qpoly_eq_trans _ (lw0_cos_aux N nil)).
    + apply lw0_cos_aux_congr. apply lw0_Wp_nil.
    + apply lw0_qpoly_eq_refl.
Qed.

Lemma lw0_cos_qp_deriv_poly : forall N : nat,
  lw0_qpoly_eq (qpoly_deriv (lw0_cos_qp (Datatypes.S N)))
               (qpoly_scalar (-1)%Q (lw0_sin_qp N)).
Proof.
  intro N. unfold lw0_cos_qp, lw0_sin_qp.
  apply (lw0_qpoly_eq_trans _ (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux N nil))
            (qpoly_shift (Datatypes.S (Datatypes.S (N + N))) (lw0_Xc N nil)))).
  - apply lw0_cos_aux_deriv_S_poly_gen.
  - apply (lw0_qpoly_eq_trans _ (qpoly_add (qpoly_scalar (-1)%Q (lw0_sin_aux N nil)) (qpoly_shift (Datatypes.S (Datatypes.S (N + N))) (qpoly_scalar (-1)%Q nil)))).
    + apply lw0_qpoly_eq_add.
      * apply lw0_qpoly_eq_refl.
      * apply lw0_shift_congr. exact (lw0_Xc_nil N).
    + exact (lw0_qpoly_eq_sym _ _ (lw0_sin_aux_scal_append N (-1)%Q nil)).
Qed.

Lemma lw0_sin_qp_deriv2 : forall m : nat,
  lw0_qpoly_eq (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S m)))
               (qpoly_scalar (-1)%Q (lw0_sin_qp m)).
Proof.
  intro m.
  change (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S m)))
    with (qpoly_deriv (qpoly_deriv (lw0_sin_qp (Datatypes.S m)))).
  apply (lw0_qpoly_eq_trans _ (qpoly_deriv (lw0_cos_qp (Datatypes.S m)))).
  - apply lw0_qpoly_eq_deriv. apply lw0_sin_qp_deriv_poly.
  - apply lw0_cos_qp_deriv_poly.
Qed.

(* ---- the F block: the three coefficient-ized die-semantics pieces ---- *)
Lemma lw0_die_coef_zero : forall (f : qpoly) (k : nat),
  lw0_die f k = true -> forall j : nat, (k <= j)%nat -> lw0_coef j f == 0%Q.
Proof.
  induction f as [|a f' IH]; intros k H j Hj.
  - reflexivity.
  - destruct k as [|k'].
    + simpl in H. discriminate H.
    + simpl in H. apply andb_true_iff in H. destruct H as [H1 H2].
      destruct j as [|j'].
      * exfalso. lia.
      * simpl. apply (IH k' H2 j'). lia.
Qed.

Lemma lw0_coef_deriv_iter_zero : forall (n m : nat) (p : qpoly),
  lw0_coef (m + n)%nat p == 0%Q -> lw0_coef m (qpoly_deriv_iter n p) == 0%Q.
Proof.
  induction n as [|n IH]; intros m p H.
  - replace (m + 0)%nat with m in H by lia. exact H.
  - rewrite qpoly_deriv_iter_succ, lw0_coef_deriv.
    assert (H0 : lw0_coef (Datatypes.S m) (qpoly_deriv_iter n p) == 0%Q).
    { apply (IH (Datatypes.S m) p).
      replace (Datatypes.S m + n)%nat with (m + Datatypes.S n)%nat by lia.
      exact H. }
    rewrite H0. apply Qmult_0_r.
Qed.

Lemma lw0_die_deriv_iter_zero : forall (f : qpoly) (n : nat),
  lw0_die f (Datatypes.S n) = true ->
  forall m : nat, lw0_coef m (qpoly_deriv_iter (Datatypes.S n) f) == 0%Q.
Proof.
  intros f n Hf m.
  apply (lw0_coef_deriv_iter_zero (Datatypes.S n) m f).
  replace (m + Datatypes.S n)%nat with (Datatypes.S n + m)%nat by lia.
  apply (lw0_die_coef_zero f (Datatypes.S n) Hf (Datatypes.S n + m)). lia.
Qed.

(* Deduplication record: the original duplicate-named piece lw0_coef_iter_scalar of this block has been
   deduplicated, reusing the in-service main version (the L4660 area, argument order k j a p); the two
   use sites below were rewritten to the in-service argument order (the defect source: the
   recipe-completeness FAIL, fifth defect, of §6.3 of receipt 368; the five shots of 363 died early
   before reaching this position). *)

(* ---- the die-free closed form of F_aux (pure algebra induction; the eval counterpart is the poly-level redo of lw0_F_aux_plus_deriv2) ---- *)
Lemma lw0_F_aux_plus_deriv2_poly : forall (J : nat) (f : qpoly) (c : Q),
  lw0_qpoly_eq (qpoly_add (lw0_F_aux f c J) (qpoly_deriv_iter 2 (lw0_F_aux f c J)))
               (qpoly_add (qpoly_scalar c f)
                          (qpoly_scalar (c * lw0_alt J)%Q
                             (qpoly_deriv_iter (2 * Datatypes.S J) f))).
Proof.
  induction J as [|J' IH]; intros f c.
  - intro k.
    change (lw0_F_aux f c Datatypes.O) with (qpoly_scalar c f).
    repeat rewrite lw0_coef_add.
    rewrite (lw0_coef_iter_scalar 2 k c f).
    repeat rewrite lw0_coef_scalar.
    change (lw0_alt Datatypes.O) with 1%Q.
    change (qpoly_deriv_iter (2 * Datatypes.S Datatypes.O) f) with (qpoly_deriv_iter 2 f).
    ring.
  - intro k.
    change (lw0_F_aux f c (Datatypes.S J'))
      with (qpoly_add (lw0_F_aux f c J')
                      (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                         (qpoly_deriv_iter (2 * Datatypes.S J') f))).
    repeat rewrite lw0_coef_add.
    rewrite (lw0_coef_iter_add 2 k (lw0_F_aux f c J')
               (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                  (qpoly_deriv_iter (2 * Datatypes.S J') f))).
    rewrite (lw0_coef_iter_scalar 2 k (c * lw0_alt (Datatypes.S J'))%Q
               (qpoly_deriv_iter (2 * Datatypes.S J') f)).
    rewrite <- (lw0_qp_deriv_iter_plus 2 (2 * Datatypes.S J') f).
    replace (2 + 2 * Datatypes.S J')%nat
      with (2 * Datatypes.S (Datatypes.S J'))%nat by lia.
    assert (Hih : lw0_coef k (lw0_F_aux f c J')
                     + lw0_coef k (qpoly_deriv_iter 2 (lw0_F_aux f c J'))
                  == c * lw0_coef k f
                     + (c * lw0_alt J')%Q
                         * lw0_coef k (qpoly_deriv_iter (2 * Datatypes.S J') f)).
    { unfold lw0_qpoly_eq in IH. specialize (IH f c k).
      repeat rewrite lw0_coef_add in IH. repeat rewrite lw0_coef_scalar in IH. exact IH. }
    transitivity (lw0_coef k (lw0_F_aux f c J')
                 + lw0_coef k (qpoly_deriv_iter 2 (lw0_F_aux f c J'))
                 + lw0_coef k (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                                (qpoly_deriv_iter (2 * Datatypes.S J') f))
                 + (c * lw0_alt (Datatypes.S J'))%Q
                     * lw0_coef k (qpoly_deriv_iter (2 * Datatypes.S (Datatypes.S J')) f)).
    + repeat rewrite lw0_coef_add. repeat rewrite lw0_coef_scalar. ring.
    + rewrite Hih.
      repeat rewrite lw0_coef_add. repeat rewrite lw0_coef_scalar.
      rewrite (lw0_alt_opp J').
      ring.
Qed.

(* ---- the delivered piece: the poly-level F_plus_deriv2 variant (the 355R §R2 supply) ---- *)
Lemma lw0_F_plus_deriv2_poly : forall (f : qpoly) (J : nat),
  lw0_die f (2 * Datatypes.S J) = true ->
  lw0_qpoly_eq (qpoly_add (lw0_F f J) (qpoly_deriv_iter 2 (lw0_F f J))) f.
Proof.
  intros f J Hf k. unfold lw0_F.
  rewrite (lw0_F_aux_plus_deriv2_poly J f 1%Q k).
  repeat rewrite lw0_coef_add. repeat rewrite lw0_coef_scalar.
  assert (Hz : lw0_coef k (qpoly_deriv_iter (2 * Datatypes.S J) f) == 0%Q).
  { replace (2 * Datatypes.S J)%nat with (Datatypes.S (2 * J + 1))%nat by lia.
    apply (lw0_die_deriv_iter_zero f (2 * J + 1)).
    replace (Datatypes.S (2 * J + 1))%nat with (2 * Datatypes.S J)%nat by lia.
    exact Hf. }
  rewrite Hz. ring.
Qed.

(* ---- With-block PA anchor (the six names judged Closed one shot each) ---- *)
Print Assumptions lw0_sin_qp_deriv_poly.
Print Assumptions lw0_cos_qp_deriv_poly.
Print Assumptions lw0_sin_qp_deriv2.
Print Assumptions lw0_F_plus_deriv2_poly.
Print Assumptions lw0_sin_aux_deriv_poly_gen.
Print Assumptions lw0_cos_aux_deriv_S_poly_gen.

(* The assembly instance base: f := niven_f q (1/den q) n (verbatim @11076); F := lw0_F f n. *)
Definition lw0_pitB_pair_conv_f (q : Q) (n : nat) : qpoly :=
  lw0_niven_f q (Zpos (Qden q) # 1)%Q n.

(* Zero-prefix shift: the coefficient sequence shifted as a whole by m positions, m zero coefficients padded at the low-degree end. *)
Fixpoint lw0_pitB_conv_zero_shift (m : nat) (p : QPoly) : QPoly :=
  match m with
  | Datatypes.O => p
  | Datatypes.S m' => cons 0%Q (lw0_pitB_conv_zero_shift m' p)
  end.

(* The incremental monomial δ_j = x^{2j+1}/(2j+1)! (isomorphic to the instantiated piece δ_M, a positive-coefficient carrier). *)
Definition lw0_pitB_pair_conv_delta (j : nat) : qpoly :=
  qpoly_scalar (1 / q_fact (Datatypes.S (2 * j)))%Q
    (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil)).

(* The qpoly_shift isomorphic form of the δ main piece (used by the sin_inc coef split; reconnected by the bridge lemmas). *)
Definition lw0_pitB_pair_conv_delta' (j : nat) : qpoly :=
  qpoly_scalar (1 / q_fact (Datatypes.S (2 * j)))%Q
    (qpoly_shift (Datatypes.S (2 * j)) (cons 1%Q nil)).

(* ---- Supplementary segment zero: the coefficient-level equality Type carrier (the standard face ruled by the main session) ---- *)

Definition lw0_qpoly_eqT (p q : qpoly) : Type :=
  forall j : nat, QeqT (lw0_coef j p) (lw0_coef j q).

Lemma lw0_qpoly_eqT_of_prop : forall p q : qpoly,
  lw0_qpoly_eq p q -> lw0_qpoly_eqT p q.
Proof.
  intros p q H j. apply qeq_imp_qeqT. exact (H j).
Qed.

Lemma lw0_qpoly_eq_prop_of_eqT : forall p q : qpoly,
  lw0_qpoly_eqT p q -> lw0_qpoly_eq p q.
Proof.
  intros p q H j. apply qeqT_imp_qeq. apply H.
Qed.

Lemma lw0_qpoly_eqT_refl : forall p : qpoly, lw0_qpoly_eqT p p.
Proof.
  intro p. apply lw0_qpoly_eqT_of_prop. apply lw0_qpoly_eq_refl.
Qed.

Lemma lw0_qpoly_eqT_sym : forall p q : qpoly,
  lw0_qpoly_eqT p q -> lw0_qpoly_eqT q p.
Proof.
  intros p q H. apply lw0_qpoly_eqT_of_prop.
  apply lw0_qpoly_eq_sym. apply lw0_qpoly_eq_prop_of_eqT. exact H.
Qed.

Lemma lw0_qpoly_eqT_trans : forall p q r : qpoly,
  lw0_qpoly_eqT p q -> lw0_qpoly_eqT q r -> lw0_qpoly_eqT p r.
Proof.
  intros p q r H1 H2. apply lw0_qpoly_eqT_of_prop.
  apply (lw0_qpoly_eq_trans p q r).
  - apply lw0_qpoly_eq_prop_of_eqT. exact H1.
  - apply lw0_qpoly_eq_prop_of_eqT. exact H2.
Qed.

Lemma lw0_qpoly_eqT_add : forall p1 q1 p2 q2 : qpoly,
  lw0_qpoly_eqT p1 q1 -> lw0_qpoly_eqT p2 q2 ->
  lw0_qpoly_eqT (qpoly_add p1 p2) (qpoly_add q1 q2).
Proof.
  intros p1 q1 p2 q2 H1 H2. apply lw0_qpoly_eqT_of_prop.
  apply lw0_qpoly_eq_add.
  - apply lw0_qpoly_eq_prop_of_eqT. exact H1.
  - apply lw0_qpoly_eq_prop_of_eqT. exact H2.
Qed.

Lemma lw0_qpoly_eqT_cons_congr : forall (a b : Q) (p q : qpoly),
  a == b -> lw0_qpoly_eqT p q -> lw0_qpoly_eqT (cons a p) (cons b q).
Proof.
  intros a b p q Hab H. apply lw0_qpoly_eqT_of_prop.
  apply lw0_cons_congr.
  - exact Hab.
  - apply lw0_qpoly_eq_prop_of_eqT. exact H.
Qed.

(* ---- Supplementary segment one: the poly-level congruence piece family (mul in both arguments / scalar / ai / pair in both arguments) ---- *)

Lemma lw0_pitB_pair_conv_scalar_congr : forall (c : Q) (p q : qpoly),
  lw0_qpoly_eqT p q -> lw0_qpoly_eqT (qpoly_scalar c p) (qpoly_scalar c q).
Proof.
  intros c p q H j. apply qeq_imp_qeqT.
  rewrite lw0_coef_scalar, lw0_coef_scalar.
  rewrite (qeqT_imp_qeq _ _ (H j)). reflexivity.
Qed.

Lemma lw0_pitB_pair_conv_mul_r : forall (f g1 g2 : qpoly),
  lw0_qpoly_eqT g1 g2 -> lw0_qpoly_eqT (qpoly_mul f g1) (qpoly_mul f g2).
Proof.
  intros f. induction f as [|a f IH]; intros g1 g2 H.
  - cbn [qpoly_mul]. apply lw0_qpoly_eqT_refl.
  - cbn [qpoly_mul]. apply lw0_qpoly_eqT_add.
    + apply lw0_pitB_pair_conv_scalar_congr. exact H.
    + apply lw0_qpoly_eqT_cons_congr.
      * reflexivity.
      * apply IH. exact H.
Qed.

(* mul left-argument congruence (the slot-(1) supply; three hops laid on the coef-level lw0_mul_comm). *)
Lemma lw0_pitB_pair_conv_mul_comm_eqT : forall A B : qpoly,
  lw0_qpoly_eqT (qpoly_mul A B) (qpoly_mul B A).
Proof.
  intros A B j. apply qeq_imp_qeqT.
  rewrite (lw0_mul_comm A B j). reflexivity.
Qed.

Lemma lw0_pitB_pair_conv_mul_l : forall (g f1 f2 : qpoly),
  lw0_qpoly_eqT f1 f2 -> lw0_qpoly_eqT (qpoly_mul f1 g) (qpoly_mul f2 g).
Proof.
  intros g f1 f2 H.
  apply (lw0_qpoly_eqT_trans _ (qpoly_mul g f1)).
  - apply lw0_pitB_pair_conv_mul_comm_eqT.
  - apply (lw0_qpoly_eqT_trans _ (qpoly_mul g f2)).
    + apply lw0_pitB_pair_conv_mul_r. exact H.
    + apply lw0_pitB_pair_conv_mul_comm_eqT.
Qed.

(* ai coefficient expansion: the j-th coefficient = p_j / (S (j+k) # 1) (the recursive degree index k carried). *)
Lemma lw0_pitB_pair_conv_coef_ai : forall (p : qpoly) (k j : nat),
  lw0_coef j (lw0_qp_ai p k)
  == lw0_coef j p / (Z.of_nat (Datatypes.S (j + k)) # 1)%Q.
Proof.
  induction p as [|a p IH]; intros k j.
  - cbn [lw0_qp_ai]. destruct j as [|j']; reflexivity.
  - destruct j as [|j'].
    + reflexivity.
    + cbn [lw0_qp_ai lw0_coef].
      replace (Datatypes.S (Datatypes.S j' + k))%nat
        with (Datatypes.S (j' + Datatypes.S k))%nat by lia.
      rewrite <- (IH (Datatypes.S k) j').
      reflexivity.
Qed.

Lemma lw0_pitB_pair_conv_ai_congr : forall (p q : qpoly) (k : nat),
  lw0_qpoly_eqT p q -> lw0_qpoly_eqT (lw0_qp_ai p k) (lw0_qp_ai q k).
Proof.
  intros p q k H j. apply qeq_imp_qeqT.
  rewrite lw0_pitB_pair_conv_coef_ai, lw0_pitB_pair_conv_coef_ai.
  rewrite (qeqT_imp_qeq _ _ (H j)). reflexivity.
Qed.

(* The poly-level congruence of pair in the second argument (the mul_r, ai_congr, cons 0, eval_len_indep
   down-carrier chain; zero eval extensionality bridges, one-way poly to eval). *)
Lemma lw0_pitB_pair_conv_pair_congr_r : forall (f g1 g2 : qpoly) (x : Q),
  lw0_qpoly_eqT g1 g2 -> QeqT (lw0_qp_pair f g1 x) (lw0_qp_pair f g2 x).
Proof.
  intros f g1 g2 x H. apply qeq_imp_qeqT. apply lw0_eval_len_indep.
  intro j. unfold lw0_qp_pair, lw0_qp_antideriv.
  destruct j as [|j'].
  - reflexivity.
  - apply lw0_cons_congr.
    + reflexivity.
    + apply lw0_qpoly_eq_prop_of_eqT.
      apply lw0_pitB_pair_conv_ai_congr. apply lw0_pitB_pair_conv_mul_r. exact H.
Qed.

(* The poly-level congruence of pair in the first argument (the slot-(1) supply; the mul_l counterpart chain). *)
Lemma lw0_pitB_pair_conv_pair_congr_l : forall (f1 f2 g : qpoly) (x : Q),
  lw0_qpoly_eqT f1 f2 -> QeqT (lw0_qp_pair f1 g x) (lw0_qp_pair f2 g x).
Proof.
  intros f1 f2 g x H. apply qeq_imp_qeqT. apply lw0_eval_len_indep.
  intro j. unfold lw0_qp_pair, lw0_qp_antideriv.
  destruct j as [|j'].
  - reflexivity.
  - apply lw0_cons_congr.
    + reflexivity.
    + apply lw0_qpoly_eq_prop_of_eqT.
      apply lw0_pitB_pair_conv_ai_congr. apply lw0_pitB_pair_conv_mul_l. exact H.
Qed.

(* ---- Supplementary segment two: the zero_shift-to-qpoly_shift bridge (a structurally isomorphic cons chain) ---- *)

Lemma lw0_pitB_pair_conv_zshift_bridge : forall (n : nat) (p : qpoly),
  lw0_qpoly_eqT (lw0_pitB_conv_zero_shift n p) (qpoly_shift n p).
Proof.
  induction n as [|n IH]; intros p.
  - cbn [lw0_pitB_conv_zero_shift qpoly_shift]. apply lw0_qpoly_eqT_refl.
  - cbn [lw0_pitB_conv_zero_shift qpoly_shift].
    apply lw0_qpoly_eqT_cons_congr.
    + reflexivity.
    + apply IH.
Qed.

Lemma lw0_pitB_pair_conv_delta_br : forall j : nat,
  lw0_qpoly_eqT (lw0_pitB_pair_conv_delta j) (lw0_pitB_pair_conv_delta' j).
Proof.
  intro j. apply lw0_pitB_pair_conv_scalar_congr.
  apply lw0_pitB_pair_conv_zshift_bridge.
Qed.

(* ---- Supplementary segment three: the sin_aux coef splice piece (acc exit depth 2j+2; hi takes position first for use by the lo bound segment) ---- *)

Lemma lw0_pitB_pair_conv_sin_aux_hi : forall (j : nat) (acc : qpoly) (r : nat),
  lw0_coef ((2 * j + 2 + r)%nat) (lw0_sin_aux j acc)
  == lw0_coef ((2 * j + 2 + r)%nat) (lw0_sin_aux j nil) + lw0_coef r acc.
Proof.
  induction j as [|j IH]; intros acc r.
  - replace (2 * 0 + 2 + r)%nat with (Datatypes.S (Datatypes.S r))%nat by lia.
    cbn [lw0_sin_aux lw0_coef]. ring.
  - cbn [lw0_sin_aux].
    replace (2 * Datatypes.S j + 2 + r)%nat
      with (2 * j + 2 + (r + 2))%nat by lia.
    rewrite (IH (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S j)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                     acc)) (r + 2)%nat).
    rewrite (IH (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S j)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                     nil)) (r + 2)%nat).
    replace (r + 2)%nat with (Datatypes.S (Datatypes.S r))%nat by lia.
    cbn [lw0_coef]. ring.
Qed.

Lemma lw0_pitB_pair_conv_sin_aux_lo : forall (j : nat) (acc : qpoly) (k : nat),
  (k < Datatypes.S (Datatypes.S (2 * j)))%nat ->
  lw0_coef k (lw0_sin_aux j acc) == lw0_coef k (lw0_sin_aux j nil).
Proof.
  induction j as [|j IH]; intros acc k Hk.
  - destruct k as [|k'].
    + reflexivity.
    + destruct k' as [|k''].
      * reflexivity.
      * exfalso. lia.
  - cbn [lw0_sin_aux].
    destruct (le_lt_dec (Datatypes.S (Datatypes.S (2 * j)))%nat k) as [Hge | Hlt].
    + replace k with ((2 * j + 2 + (k - (2 * j + 2)))%nat) by lia.
      rewrite (lw0_pitB_pair_conv_sin_aux_hi j (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S j)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                     acc)) (k - (2 * j + 2))%nat).
      rewrite (lw0_pitB_pair_conv_sin_aux_hi j (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S j)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                     nil)) (k - (2 * j + 2))%nat).
      destruct (k - (2 * j + 2))%nat as [|b] eqn:HD.
      * cbn [lw0_coef]. ring.
      * destruct b as [|b'] eqn:HD2.
        -- cbn [lw0_coef]. ring.
        -- exfalso. lia.
    + assert (Hk' : (k < Datatypes.S (Datatypes.S (2 * j)))%nat) by lia.
      assert (H1 := IH (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S j)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                     acc)) k Hk').
      assert (H2 := IH (cons 0%Q
                  (cons (q_pow (-1) (Datatypes.S j)
                          / q_fact (Datatypes.S (Datatypes.S (Datatypes.S (2 * j)))))%Q
                     nil)) k Hk').
      rewrite H1, H2. reflexivity.
Qed.

(* ---- Supplementary segment four: the σ increment piece (poly level; the real form = (-1)^{S j}·δ_{S j}) ---- *)

(* The division right-inverse micro-piece: aligning a/d and a·(1/d) under Qeq (a ring-normal-form
   difference; closed by ring after Qdiv expands Qinv; used for division alignment in the sin_inc pivot
   archive). *)
Lemma lw0_pitB_pair_conv_qdiv_mult_inv : forall a d : Q, a / d == a * (1 / d)%Q.
Proof.
  intros a d. unfold Qdiv. ring.
Qed.

Lemma lw0_pitB_pair_conv_sin_inc : forall j : nat,
  lw0_qpoly_eqT (qpoly_add (lw0_sin_qp (Datatypes.S j))
                            (qpoly_scalar (-1)%Q (lw0_sin_qp j)))
                (qpoly_scalar (q_pow (-1) (Datatypes.S j))%Q
                              (lw0_pitB_pair_conv_delta' (Datatypes.S j))).
Proof.
  intro j. unfold lw0_sin_qp, lw0_pitB_pair_conv_delta'.
  cbn [lw0_sin_aux]. intro k.
  apply qeq_imp_qeqT.
  rewrite lw0_coef_add, lw0_coef_scalar, lw0_coef_scalar.
  destruct (le_lt_dec (Datatypes.S (Datatypes.S (2 * j)))%nat k) as [Hge | Hlt].
  - replace k with ((Datatypes.S (Datatypes.S (2 * j)) + (k - Datatypes.S (Datatypes.S (2 * j))))%nat)
      by lia.
    replace (Datatypes.S (Datatypes.S (2 * j)))%nat
      with (2 * j + 2)%nat by lia.
    rewrite lw0_pitB_pair_conv_sin_aux_hi.
    rewrite lw0_pitB_pair_conv_sin_aux_hi.
    rewrite lw0_coef_scalar.
    destruct (k - (2 * j + 2))%nat as [|b] eqn:HD.
    + rewrite lw0_coef_shift_lt by lia. cbn [lw0_coef]. ring.
    + replace (2 * j + 2 + Datatypes.S b)%nat
        with (Datatypes.S (2 * Datatypes.S j) + b)%nat by lia.
      rewrite lw0_coef_shift.
      destruct b as [|b'] eqn:HD2.
      * cbn [lw0_coef].
        replace (Datatypes.S (2 * j + 2))%nat
          with (Datatypes.S (2 * Datatypes.S j))%nat by lia.
        rewrite Qmult_1_r.
        rewrite <- (lw0_pitB_pair_conv_qdiv_mult_inv
                      (q_pow (-1) (Datatypes.S j))%Q
                      (q_fact (Datatypes.S (2 * Datatypes.S j)))).
        assert (Hcancel : forall A : Q,
                   (A + 0%Q + (q_pow (-1) (Datatypes.S j)
                                / q_fact (Datatypes.S (2 * Datatypes.S j)))%Q)
                   + (-1)%Q * (A + 0%Q)
                   == (q_pow (-1) (Datatypes.S j)
                       / q_fact (Datatypes.S (2 * Datatypes.S j)))%Q)
          by (intro A; ring).
        apply Hcancel.
      * cbn [lw0_coef]. ring.
  - rewrite lw0_pitB_pair_conv_sin_aux_lo by exact Hlt.
    rewrite lw0_coef_scalar.
    replace (Datatypes.S (Datatypes.S (2 * j)))%nat
      with (2 * j + 2)%nat by lia.
    rewrite lw0_coef_shift_lt by lia.
    ring.
Qed.

(* ---- Supplementary segment five: |q_pow (-1) (S j)| = 1 (the sign-factor sign-swallowing piece) ---- *)

Lemma lw0_pitB_pair_conv_qabs_sign1 : forall j : nat,
  Qabs (q_pow (-1) (Datatypes.S j)) == 1%Q.
Proof.
  intro j.
  rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_qabs_pow (-1)%Q (Datatypes.S j))).
  change (Qabs (-1)%Q) with 1%Q. apply lw0_q_pow_one.
Qed.

(* ---- Supplementary segment six: the slot-(2) elimination supply (the sigma-double-prime pair side; supplied directly by lw0_sin_qp_deriv2) ---- *)

Lemma lw0_pitB_pair_conv_sig2 : forall (q : Q) (n j : nat) (x : Q),
  QeqT (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
          (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S j))) x
        + lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp j) x)
       0%Q.
Proof.
  intros q n j x. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _
            (lw0_pitB_pair_conv_pair_congr_r
               (lw0_F (lw0_pitB_pair_conv_f q n) n)
               (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S j)))
               (qpoly_scalar (-1)%Q (lw0_sin_qp j)) x
               (lw0_qpoly_eqT_of_prop _ _ (lw0_sin_qp_deriv2 j)))).
  rewrite (lw0_qp_pair_scalar_r (-1)%Q
             (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp j) x).
  ring.
Qed.

(* ---- Supplementary segment seven: the slot-(3) elimination supply (the σ increment pair side with the sign factor) ---- *)

Lemma lw0_pitB_pair_conv_sinc : forall (q : Q) (n j : nat) (x : Q),
  QeqT (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
          (lw0_sin_qp (Datatypes.S j)) x
        - lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp j) x)
       ((q_pow (-1) (Datatypes.S j))%Q
        * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
            (lw0_pitB_pair_conv_delta (Datatypes.S j)) x).
Proof.
  intros q n j x. apply qeq_imp_qeqT.
  rewrite <- (lw0_qp_pair_scalar_r (q_pow (-1) (Datatypes.S j))%Q
                (lw0_F (lw0_pitB_pair_conv_f q n) n)
                (lw0_pitB_pair_conv_delta (Datatypes.S j)) x).
  rewrite (qeqT_imp_qeq _ _
            (lw0_pitB_pair_conv_pair_congr_r
               (lw0_F (lw0_pitB_pair_conv_f q n) n)
               (qpoly_scalar (q_pow (-1) (Datatypes.S j))%Q
                  (lw0_pitB_pair_conv_delta (Datatypes.S j)))
               (qpoly_add (lw0_sin_qp (Datatypes.S j))
                          (qpoly_scalar (-1)%Q (lw0_sin_qp j))) x
               (lw0_qpoly_eqT_trans _ _ _
                  (lw0_pitB_pair_conv_scalar_congr (q_pow (-1) (Datatypes.S j))%Q
                     (lw0_pitB_pair_conv_delta (Datatypes.S j))
                     (lw0_pitB_pair_conv_delta' (Datatypes.S j))
                     (lw0_pitB_pair_conv_delta_br (Datatypes.S j)))
                  (lw0_qpoly_eqT_sym _ _ (lw0_pitB_pair_conv_sin_inc j))))).
  rewrite (lw0_qp_pair_add_r (lw0_F (lw0_pitB_pair_conv_f q n) n)
             (lw0_sin_qp (Datatypes.S j))
             (qpoly_scalar (-1)%Q (lw0_sin_qp j)) x).
  rewrite (lw0_qp_pair_scalar_r (-1)%Q
             (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp j) x).
  ring.
Qed.

(* The core chain (the slot-(1) GAPASUME reserved position): E_m == pair(F,σ″_m) + pair(F,σ_m). *)
Lemma lw0_pitB_pair_conv_core : forall (q : Q) (n m : nat),
  (forall x : Q,
     QeqT (lw0_qp_pair (qpoly_deriv_iter 2 (lw0_F (lw0_pitB_pair_conv_f q n) n)) (lw0_sin_qp m) x
          + lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp m) x)
          (lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp m) x)) ->
  lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp m) q
  - qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) 0
  - qpoly_eval (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n)) q
    * qpoly_eval (lw0_sin_qp m) q
  + qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) q
    * qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q
  == lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp m) q
     + lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
         (qpoly_deriv_iter 2 (lw0_sin_qp m)) q.
Proof.
  intros q n m HF2.
  assert (Hz0 : qpoly_eval (lw0_sin_qp m) 0 == 0)
    by (apply lw0_sin_qp_zero_eval).
  assert (Ho1 : qpoly_eval (qpoly_deriv (lw0_sin_qp m)) 0 == 1%Q)
    by (rewrite (lw0_sin_qp_deriv_eval m 0); apply lw0_cos_partial_zero).
  assert (HA := lw0_pitB_ibp_dbl (lw0_F (lw0_pitB_pair_conv_f q n) n)
                                 (lw0_sin_qp m) q).
  assert (HB := qeqT_imp_qeq _ _ (HF2 q)).
  assert (HAm : lw0_qp_pair (qpoly_deriv_iter 2 (lw0_F (lw0_pitB_pair_conv_f q n) n)) (lw0_sin_qp m) q
                == lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp m) q
                 - lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp m) q).
  { transitivity (lw0_qp_pair (qpoly_deriv_iter 2 (lw0_F (lw0_pitB_pair_conv_f q n) n)) (lw0_sin_qp m) q
                  + lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp m) q
                  - lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n) (lw0_sin_qp m) q).
    - ring.
    - rewrite HB. ring. }
  rewrite HAm in HA.
  rewrite (qpoly_eval_mul (lw0_F (lw0_pitB_pair_conv_f q n) n)
             (qpoly_deriv (lw0_sin_qp m)) q) in HA.
  rewrite (qpoly_eval_mul (lw0_F (lw0_pitB_pair_conv_f q n) n)
             (qpoly_deriv (lw0_sin_qp m)) 0) in HA.
  rewrite (qpoly_eval_mul (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n))
             (lw0_sin_qp m) q) in HA.
  rewrite (qpoly_eval_mul (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n))
             (lw0_sin_qp m) 0) in HA.
  rewrite Ho1 in HA. rewrite Hz0 in HA.
  rewrite HA. ring.
Qed.

(* ---- Supplementary segment eight: the Qabs bridge micro-piece (the stdlib has no Qabs_wd name; built by the Qabs_case mechanical route) ---- *)

Lemma lw0_pitB_pair_conv_qabs_canon : forall x : Q,
  Qabs x == (if Qle_bool 0 x then x else (- x)%Q).
Proof.
  intro x.
  apply (Qabs_case x (fun z => z == (if Qle_bool 0 x then x else (- x)%Q))).
  - intros Hx. rewrite (proj2 (Qle_bool_iff 0 x) Hx). reflexivity.
  - intros Hx0. destruct (Qle_bool 0 x) eqn:E.
    + assert (Hz : x == 0%Q).
      { apply (Qle_antisym x 0).
        - exact Hx0.
        - exact (Qle_bool_imp_le 0 x E). }
      rewrite Hz. reflexivity.
    + reflexivity.
Qed.

Lemma lw0_pitB_pair_conv_qabs_wd : forall (x y : Q), x == y -> Qabs x == Qabs y.
Proof.
  intros x y Hxy.
  rewrite (lw0_pitB_pair_conv_qabs_canon x).
  rewrite (lw0_pitB_pair_conv_qabs_canon y).
  destruct (Qle_bool 0 x) eqn:Ex; destruct (Qle_bool 0 y) eqn:Ey.
  - exact Hxy.
  - exfalso.
    assert (Hx0 : 0 <= x) by (apply (Qle_bool_imp_le 0 x Ex)).
    assert (Hby : Qle_bool 0 y = Qle_bool 0 x) by (rewrite Hxy; reflexivity).
    rewrite Hby in Ey. rewrite (proj2 (Qle_bool_iff 0 x) Hx0) in Ey. discriminate Ey.
  - exfalso.
    assert (Hy0 : 0 <= y) by (apply (Qle_bool_imp_le 0 y Ey)).
    assert (Hbx : Qle_bool 0 x = Qle_bool 0 y) by (rewrite Hxy; reflexivity).
    rewrite Hbx in Ex. rewrite (proj2 (Qle_bool_iff 0 y) Hy0) in Ex. discriminate Ex.
  - rewrite Hxy. reflexivity.
Qed.

(* ---- Mounting closure · the 16 fbound pieces (source de-shelled from the _tlw376 run box 80a07e22; the statement faces and proof bodies verbatim unchanged) ---- *)

(* ---------- Copied in: the originals of the shift-domination bricks (the zero-prefix shift and the denominator monotonicity group) ---------- *)

(* A leading zero coefficient contributes nothing to the weight: shifting by one multiplies the weight by exactly |c| and moves the index back by one. *)
Lemma lw0_pitB_conv_pwi_shift1_eq : forall (p : QPoly) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi (cons 0%Q p) k c)
       (Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
Proof.
  intros p k c. apply qeq_imp_qeqT.
  change (lw0_pitB_conv_pwi (cons 0%Q p) k c)
    with (Qabs 0%Q * (Qabs c / lw0_q_of_nat (Datatypes.S k))
          + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
  assert (E0 : QeqT (Qabs 0%Q) 0%Q) by (unfold QeqT; cbn; reflexivity).
  rewrite (qeqT_imp_qeq _ _ E0).
  ring.
Qed.

(* Shift conversion: prefixing m zero coefficients multiplies the weight by exactly |c|^m and shifts the index by m. *)
Lemma lw0_pitB_conv_pwi_zero_shift_eq : forall (m : nat) (p : QPoly) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m p) k c)
       (q_pow (Qabs c) m * lw0_pitB_conv_pwi p (k + m)%nat c).
Proof.
  intro m. induction m as [| m IH]; intros p k c.
  - change (lw0_pitB_conv_zero_shift 0 p) with p.
    change (q_pow (Qabs c) 0) with 1%Q.
    rewrite Nat.add_0_r.
    apply qeq_imp_qeqT. ring.
  - change (lw0_pitB_conv_zero_shift (Datatypes.S m) p)
      with (cons 0%Q (lw0_pitB_conv_zero_shift m p)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
              (lw0_pitB_conv_pwi_shift1_eq (lw0_pitB_conv_zero_shift m p) k c)).
    rewrite (qeqT_imp_qeq _ _ (IH p (Datatypes.S k) c)).
    assert (E1 : (Datatypes.S k + m)%nat = Datatypes.S (k + m)%nat) by lia.
    rewrite E1.
    rewrite (Nat.add_succ_r k m).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (Qabs c) m)).
    ring.
Qed.

(* Termwise antitone of a nonnegative numerator in a positive denominator: the larger the denominator, the smaller the quotient. *)
Lemma lw0_pitB_conv_div_den_mono : forall (x d1 d2 : Q),
  QleT' 0 x -> QleT' 1 d1 -> QleT' d1 d2 ->
  QleT' (x / d2) (x / d1).
Proof.
  intros x d1 d2 Hx0 Hd1 Hd12.
  apply Qle_to_QleT'.
  assert (H01 : Qlt 0 1%Q) by (apply QltT_to_Qlt; unfold QltT; reflexivity).
  assert (Hlt1 : Qlt 0 d1).
  { apply (Qlt_le_trans 0%Q 1%Q d1).
    - exact H01.
    - exact (QleT'_to_Qle _ _ Hd1). }
  assert (Hlt2 : Qlt 0 d2).
  { apply (Qlt_le_trans 0%Q 1%Q d2).
    - exact H01.
    - apply QleT'_to_Qle. exact (qleT'_trans 1%Q d1 d2 Hd1 Hd12). }
  assert (Hne1 : d1 == 0%Q -> False).
  { intros H. exact (Qlt_not_eq 0%Q d1 Hlt1 (Qeq_sym _ _ H)). }
  assert (Hne2 : d2 == 0%Q -> False).
  { intros H. exact (Qlt_not_eq 0%Q d2 Hlt2 (Qeq_sym _ _ H)). }
  assert (HstepA : QleT' (d1 * / d2) 1%Q).
  { apply (qleT'_trans (d1 * / d2)%Q (/ d2 * d2)%Q 1%Q).
    - apply (qleT'_trans (d1 * / d2)%Q (/ d2 * d1)%Q (/ d2 * d2)%Q).
      + apply qeq_leT'. apply qeq_imp_qeqT. ring.
      + apply (lw0_pitB_conv_mult_le_l (/ d2) d1 d2 Hd12).
        apply Qle_to_QleT'. apply Qinv_le_0_compat.
        apply (Qlt_le_weak 0). exact Hlt2.
    - apply qeq_leT'. apply qeq_imp_qeqT. rewrite (Qmult_comm (/ d2) d2).
      apply Qmult_inv_r. exact Hne2. }
  assert (HstepB : QleT' (/ d2) (/ d1)).
  { apply (qleT'_trans (/ d2)%Q (/ d1 * (d1 * / d2))%Q (/ d1)%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (Qmult_assoc (/ d1) d1 (/ d2)).
      rewrite (Qmult_comm (/ d1) d1).
      rewrite (Qmult_inv_r d1 Hne1).
      ring.
    - apply (qleT'_trans (/ d1 * (d1 * / d2))%Q (/ d1 * 1)%Q (/ d1)%Q).
      + apply (lw0_pitB_conv_mult_le_l (/ d1) (d1 * / d2)%Q 1%Q HstepA).
        apply Qle_to_QleT'. apply Qinv_le_0_compat.
        apply (Qlt_le_weak 0). exact Hlt1.
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  apply QleT'_to_Qle.
  apply (lw0_pitB_conv_mult_le_l x (/ d2) (/ d1) HstepB Hx0).
Qed.

(* Denominator-index monotonicity: the weight functional does not increase as the denominator index grows. *)
Lemma lw0_pitB_conv_pwi_k_mono : forall (p : QPoly) (k : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi p (Datatypes.S k) c) (lw0_pitB_conv_pwi p k c).
Proof.
  intro p. induction p as [| a p IH]; intros k c.
  - change (lw0_pitB_conv_pwi nil (Datatypes.S k) c) with 0%Q.
    change (lw0_pitB_conv_pwi nil k c) with 0%Q.
    apply (qeq_leT' 0%Q 0%Q). apply qeq_imp_qeqT. apply Qeq_refl.
  - change (lw0_pitB_conv_pwi (cons a p) (Datatypes.S k) c)
      with (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S (Datatypes.S k)))
            + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S (Datatypes.S k)) c).
    change (lw0_pitB_conv_pwi (cons a p) k c)
      with (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
            + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
    apply (qleT'_trans
             (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S (Datatypes.S k)))
              + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S (Datatypes.S k)) c)
             (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S (Datatypes.S k)))
              + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c)
             (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
              + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c)).
    + apply Qle_to_QleT'. apply Qplus_le_compat.
      * apply Qle_refl.
      * apply QleT'_to_Qle.
        apply (lw0_pitB_conv_mult_le_l (Qabs c)
                 (lw0_pitB_conv_pwi p (Datatypes.S (Datatypes.S k)) c)
                 (lw0_pitB_conv_pwi p (Datatypes.S k) c)
                 (IH (Datatypes.S k) c)).
        apply Qle_to_QleT'. apply Qabs_nonneg.
    + apply Qle_to_QleT'. apply Qplus_le_compat.
      * apply QleT'_to_Qle.
        apply (lw0_pitB_conv_mult_le_l (Qabs a)
                 (Qabs c / lw0_q_of_nat (Datatypes.S (Datatypes.S k)))
                 (Qabs c / lw0_q_of_nat (Datatypes.S k))).
        -- apply (lw0_pitB_conv_div_den_mono (Qabs c)
                    (lw0_q_of_nat (Datatypes.S k))
                    (lw0_q_of_nat (Datatypes.S (Datatypes.S k)))).
           ++ apply Qle_to_QleT'. apply Qabs_nonneg.
           ++ exact (lw0_q_of_nat_ge_one k).
           ++ exact (lw0_q_of_nat_le_succ (Datatypes.S k)).
        -- apply Qle_to_QleT'. apply Qabs_nonneg.
      * apply Qle_refl.
Qed.

(* Multi-step denominator-index monotonicity: after adding j to the index, the weight is at most the weight at the original index. *)
Lemma lw0_pitB_conv_pwi_add_k_mono : forall (p : QPoly) (k j : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi p (k + j)%nat c) (lw0_pitB_conv_pwi p k c).
Proof.
  intros p k j. induction j as [| j IH]; intro c.
  - rewrite Nat.add_0_r. apply Qle_to_QleT'. apply Qle_refl.
  - assert (E : (k + Datatypes.S j)%nat = Datatypes.S (k + j)%nat) by lia.
    rewrite E.
    apply (qleT'_trans (lw0_pitB_conv_pwi p (Datatypes.S (k + j)) c)
                       (lw0_pitB_conv_pwi p (k + j) c)
                       (lw0_pitB_conv_pwi p k c)).
    + exact (lw0_pitB_conv_pwi_k_mono p (k + j) c).
    + exact (IH c).
Qed.

(* ---------- The coefficient weight-bound group (a new face of this file) ---------- *)

(* Nonnegative weights: the weight is a sum of termwise absolute values, hence always nonnegative. *)
Lemma lw0_pitB_conv_pwi_nonneg : forall (p : QPoly) (k : nat) (c : Q),
  QleT' 0 (lw0_pitB_conv_pwi p k c).
Proof.
  intro p. induction p as [| a p IH]; intros k c.
  - change (lw0_pitB_conv_pwi nil k c) with 0%Q.
    apply (qeq_leT' 0%Q 0%Q). apply qeq_imp_qeqT. apply Qeq_refl.
  - change (lw0_pitB_conv_pwi (cons a p) k c)
      with (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
            + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c).
    assert (Hd : Qle 0 (Qabs c / lw0_q_of_nat (Datatypes.S k))).
    { apply Qmult_le_0_compat.
      - apply Qabs_nonneg.
      - apply Qinv_le_0_compat.
        apply Qlt_le_weak.
        apply (Qlt_le_trans 0%Q 1%Q (lw0_q_of_nat (Datatypes.S k))).
        + apply QltT_to_Qlt. unfold QltT. reflexivity.
        + apply QleT'_to_Qle. apply lw0_q_of_nat_ge_one. }
    assert (Hsum : Qle (0 + 0)%Q
              (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
               + Qabs c * lw0_pitB_conv_pwi p (Datatypes.S k) c)%Q).
    { apply Qplus_le_compat.
      - apply Qmult_le_0_compat.
        + apply Qabs_nonneg.
        + exact Hd.
      - apply Qmult_le_0_compat.
        + apply Qabs_nonneg.
        + exact (QleT'_to_Qle _ _ (IH (Datatypes.S k) c)). }
    apply Qle_to_QleT'. rewrite Qplus_0_l in Hsum. exact Hsum.
Qed.

(* The weight of the unit monomial: the weight of x = 1 is exactly |c| divided by the next denominator index. *)
Lemma lw0_pitB_conv_pwi_one_eq : forall (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi (cons 1%Q nil) k c)
       (Qabs c / lw0_q_of_nat (Datatypes.S k)).
Proof.
  intros k c. apply qeq_imp_qeqT.
  change (lw0_pitB_conv_pwi (cons 1%Q nil) k c)
    with (Qabs 1%Q * (Qabs c / lw0_q_of_nat (Datatypes.S k))
          + Qabs c * lw0_pitB_conv_pwi nil (Datatypes.S k) c).
  change (lw0_pitB_conv_pwi nil (Datatypes.S k) c) with 0%Q.
  assert (E1 : QeqT (Qabs 1%Q) 1%Q) by (unfold QeqT; cbn; reflexivity).
  rewrite (qeqT_imp_qeq _ _ E1).
  ring.
Qed.

(* Coefficientwise remote bracketing: for the right factor g, the weight of f expands as |f_j|·|c|^j·pwi g (k+j) c. *)
Fixpoint lw0_pitB_conv_pwi_muliter (f g : QPoly) (k : nat) (c : Q) : Q :=
  match f with
  | nil => 0%Q
  | cons a f' => Qabs a * lw0_pitB_conv_pwi g k c
                 + Qabs c * lw0_pitB_conv_pwi_muliter f' g (Datatypes.S k) c
  end.

(* The product weight nests into the remotely bracketed sum: the product weight does not exceed the coefficientwise remotely bracketed sum. *)
Lemma lw0_pitB_conv_pwi_mul_le_iter : forall (f g : QPoly) (k : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi (qpoly_mul f g) k c)
        (lw0_pitB_conv_pwi_muliter f g k c).
Proof.
  intro f. induction f as [| a f' IH]; intros g k c.
  - change (lw0_pitB_conv_pwi (qpoly_mul nil g) k c) with 0%Q.
    change (lw0_pitB_conv_pwi_muliter nil g k c) with 0%Q.
    apply (qeq_leT' 0%Q 0%Q). apply qeq_imp_qeqT. apply Qeq_refl.
  - apply (qleT'_trans
             (lw0_pitB_conv_pwi (qpoly_mul (cons a f') g) k c)
             (Qabs a * lw0_pitB_conv_pwi g k c
              + Qabs c * lw0_pitB_conv_pwi (qpoly_mul f' g) (Datatypes.S k) c)
             (Qabs a * lw0_pitB_conv_pwi g k c
              + Qabs c * lw0_pitB_conv_pwi_muliter f' g (Datatypes.S k) c)).
    + exact (lw0_pitB_conv_pwi_mul_le a f' g k c).
    + apply Qle_to_QleT'. apply Qplus_le_compat.
      * apply Qle_refl.
      * apply QleT'_to_Qle.
        apply (lw0_pitB_conv_mult_le_l (Qabs c)
                 (lw0_pitB_conv_pwi (qpoly_mul f' g) (Datatypes.S k) c)
                 (lw0_pitB_conv_pwi_muliter f' g (Datatypes.S k) c)).
        -- exact (IH g (Datatypes.S k) c).
        -- apply Qle_to_QleT'. apply Qabs_nonneg.
Qed.

(* The shifted-unit pointwise push-back: the weight of the m-shifted unit at any index is at most
   |c|^m times the weight of the unit (the shift powers are pushed back term by term by the denominator
   monotonicity). *)
Lemma lw0_pitB_conv_pwi_shift_one_domin : forall (m j : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) j c)
        (q_pow (Qabs c) m * lw0_pitB_conv_pwi (cons 1%Q nil) j c).
Proof.
  intros m j c.
  apply (qleT'_trans
          (lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) j c)
          (q_pow (Qabs c) m * lw0_pitB_conv_pwi (cons 1%Q nil) (j + m)%nat c)
          (q_pow (Qabs c) m * lw0_pitB_conv_pwi (cons 1%Q nil) j c)).
  - apply qeq_leT'.
    exact (lw0_pitB_conv_pwi_zero_shift_eq m (cons 1%Q nil) j c).
  - apply (lw0_pitB_conv_mult_le_l (q_pow (Qabs c) m)
             (lw0_pitB_conv_pwi (cons 1%Q nil) (j + m)%nat c)
             (lw0_pitB_conv_pwi (cons 1%Q nil) j c)
             (lw0_pitB_conv_pwi_add_k_mono (cons 1%Q nil) j m c)).
    apply q_pow_nonneg. apply Qle_to_QleT'. apply Qabs_nonneg.
Qed.

(* Scalar extraction from the remotely bracketed sum: when the right factor carries a scalar multiple, the absolute value of the scalar is extracted wholesale. *)
Lemma lw0_pitB_conv_pwi_muliter_scalar : forall (f : QPoly) (s : Q) (m : nat) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi_muliter f (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c)
       (Qabs s * lw0_pitB_conv_pwi_muliter f (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c).
Proof.
  intro f. induction f as [| a f' IH]; intros s m k c.
  - change (lw0_pitB_conv_pwi_muliter nil (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c)
      with 0%Q.
    change (lw0_pitB_conv_pwi_muliter nil (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
      with 0%Q.
    apply qeq_imp_qeqT. rewrite Qmult_0_r. apply Qeq_refl.
  - change (lw0_pitB_conv_pwi_muliter (cons a f')
              (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c)
      with (Qabs a * lw0_pitB_conv_pwi (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c
            + Qabs c * lw0_pitB_conv_pwi_muliter f'
                (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) (Datatypes.S k) c).
    change (Qabs s * lw0_pitB_conv_pwi_muliter (cons a f')
              (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
      with (Qabs s * (Qabs a * lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c
                      + Qabs c * lw0_pitB_conv_pwi_muliter f'
                          (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) (Datatypes.S k) c)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
              (lw0_pitB_conv_pwi_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)).
    rewrite (qeqT_imp_qeq _ _ (IH s m (Datatypes.S k) c)).
    ring.
Qed.

(* Shift-power push-back of the remotely bracketed sum: when the right factor is an m-shifted unit, at most a |c|^m power factor is paid. *)
Lemma lw0_pitB_conv_pwi_muliter_shift : forall (f : QPoly) (m : nat) (k : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi_muliter f (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
        (q_pow (Qabs c) m * lw0_pitB_conv_pwi_muliter f (cons 1%Q nil) k c).
Proof.
  intro f. induction f as [| a f' IH]; intros m k c.
  - change (lw0_pitB_conv_pwi_muliter nil (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
      with 0%Q.
    change (lw0_pitB_conv_pwi_muliter nil (cons 1%Q nil) k c) with 0%Q.
    apply (qeq_leT' 0%Q (q_pow (Qabs c) m * 0%Q)).
    apply qeq_imp_qeqT.
    rewrite Qmult_0_r. apply Qeq_refl.
  - change (lw0_pitB_conv_pwi_muliter (cons a f')
              (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
      with (Qabs a * lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c
            + Qabs c * lw0_pitB_conv_pwi_muliter f'
                (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) (Datatypes.S k) c).
    apply (qleT'_trans
            (Qabs a * lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c
             + Qabs c * lw0_pitB_conv_pwi_muliter f'
                 (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) (Datatypes.S k) c)
            (Qabs a * (q_pow (Qabs c) m * lw0_pitB_conv_pwi (cons 1%Q nil) k c)
             + Qabs c * (q_pow (Qabs c) m
                         * lw0_pitB_conv_pwi_muliter f' (cons 1%Q nil) (Datatypes.S k) c))
            (q_pow (Qabs c) m
             * (Qabs a * lw0_pitB_conv_pwi (cons 1%Q nil) k c
                + Qabs c * lw0_pitB_conv_pwi_muliter f' (cons 1%Q nil) (Datatypes.S k) c))).
    + apply Qle_to_QleT'. apply Qplus_le_compat.
      * apply QleT'_to_Qle.
        apply (lw0_pitB_conv_mult_le_l (Qabs a)
                   (lw0_pitB_conv_pwi (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
                   (q_pow (Qabs c) m * lw0_pitB_conv_pwi (cons 1%Q nil) k c)
                   (lw0_pitB_conv_pwi_shift_one_domin m k c)).
        apply Qle_to_QleT'. apply Qabs_nonneg.
      * apply QleT'_to_Qle.
        apply (lw0_pitB_conv_mult_le_l (Qabs c)
                   (lw0_pitB_conv_pwi_muliter f'
                     (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) (Datatypes.S k) c)
                   (q_pow (Qabs c) m
                    * lw0_pitB_conv_pwi_muliter f' (cons 1%Q nil) (Datatypes.S k) c)
                   (IH m (Datatypes.S k) c)).
        apply Qle_to_QleT'. apply Qabs_nonneg.
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* The restoration identity of the remotely bracketed sum: for a unit right factor, the remotely bracketed sum equals the original weight exactly. *)
Lemma lw0_pitB_conv_pwi_muliter_eq : forall (f : QPoly) (k : nat) (c : Q),
  QeqT (lw0_pitB_conv_pwi_muliter f (cons 1%Q nil) k c)
       (lw0_pitB_conv_pwi f k c).
Proof.
  intro f. induction f as [| a f' IH]; intros k c.
  - change (lw0_pitB_conv_pwi_muliter nil (cons 1%Q nil) k c) with 0%Q.
    change (lw0_pitB_conv_pwi nil k c) with 0%Q.
    apply qeq_imp_qeqT. apply Qeq_refl.
  - change (lw0_pitB_conv_pwi_muliter (cons a f') (cons 1%Q nil) k c)
      with (Qabs a * lw0_pitB_conv_pwi (cons 1%Q nil) k c
            + Qabs c * lw0_pitB_conv_pwi_muliter f' (cons 1%Q nil) (Datatypes.S k) c).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_pwi_one_eq k c)).
    rewrite (qeqT_imp_qeq _ _ (IH (Datatypes.S k) c)).
    change (lw0_pitB_conv_pwi (cons a f') k c)
      with (Qabs a * (Qabs c / lw0_q_of_nat (Datatypes.S k))
            + Qabs c * lw0_pitB_conv_pwi f' (Datatypes.S k) c).
    ring.
Qed.

(* The coefficient weight-bound main piece: the weight of multiplying the monomial s·x^m costs at most |s|·|c|^m times. *)
Lemma lw0_pitB_conv_pwi_mul_shift_domin : forall (f : QPoly) (s : Q) (m : nat) (k : nat) (c : Q),
  QleT' (lw0_pitB_conv_pwi
          (qpoly_mul f (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil)))) k c)
        (Qabs s * (q_pow (Qabs c) m * lw0_pitB_conv_pwi f k c)).
Proof.
  intros f s m k c.
  apply (qleT'_trans
          (lw0_pitB_conv_pwi
            (qpoly_mul f (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil)))) k c)
          (Qabs s * (q_pow (Qabs c) m * lw0_pitB_conv_pwi_muliter f (cons 1%Q nil) k c))
          (Qabs s * (q_pow (Qabs c) m * lw0_pitB_conv_pwi f k c))).
  - apply (qleT'_trans
            (lw0_pitB_conv_pwi
              (qpoly_mul f (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil)))) k c)
            (lw0_pitB_conv_pwi_muliter f (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c)
            (Qabs s * (q_pow (Qabs c) m * lw0_pitB_conv_pwi_muliter f (cons 1%Q nil) k c))).
    + exact (lw0_pitB_conv_pwi_mul_le_iter f
               (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c).
    + apply (qleT'_trans
              (lw0_pitB_conv_pwi_muliter f (qpoly_scalar s (lw0_pitB_conv_zero_shift m (cons 1%Q nil))) k c)
              (Qabs s * lw0_pitB_conv_pwi_muliter f (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
              (Qabs s * (q_pow (Qabs c) m * lw0_pitB_conv_pwi_muliter f (cons 1%Q nil) k c))).
      * apply qeq_leT'.
        exact (lw0_pitB_conv_pwi_muliter_scalar f s m k c).
      * apply (lw0_pitB_conv_mult_le_l (Qabs s)
                 (lw0_pitB_conv_pwi_muliter f (lw0_pitB_conv_zero_shift m (cons 1%Q nil)) k c)
                 (q_pow (Qabs c) m * lw0_pitB_conv_pwi_muliter f (cons 1%Q nil) k c)
                 (lw0_pitB_conv_pwi_muliter_shift f m k c)).
        apply Qle_to_QleT'. apply Qabs_nonneg.
  - apply qeq_leT'. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (lw0_pitB_conv_pwi_muliter_eq f k c)).
    ring.
Qed.

(* The normalized tail-term weight bound: the weight of multiplying f with δ_M = x^{2M+1}/(2M+1)! is
   at most (1+pwi f 0 c)·c^{2M+1}/(2M+1)! (the weight factor taken in a strictly positive carrying
   form). *)
Lemma lw0_pitB_conv_pair_deltamul_weight : forall (F : QPoly) (M : nat) (c : Q),
  QleT' 0 c ->
  QleT' (lw0_pitB_conv_pwi
          (qpoly_mul F (qpoly_scalar (1 / q_fact (Datatypes.S (2 * M)))
                         (lw0_pitB_conv_zero_shift (Datatypes.S (2 * M)) (cons 1%Q nil)))) 0 c)
        ((1 + lw0_pitB_conv_pwi F 0 c)
         * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q).
Proof.
  intros F M c Hc0.
  assert (H01 : Qlt 0 1%Q) by (apply QltT_to_Qlt; unfold QltT; reflexivity).
  assert (Hs0 : QleT' 0 (1 / q_fact (Datatypes.S (2 * M)))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (Qlt_le_weak 0%Q 1%Q H01).
    - apply Qinv_le_0_compat.
      apply (Qle_trans 0%Q 1%Q (q_fact (Datatypes.S (2 * M)))).
      + exact (Qlt_le_weak 0%Q 1%Q H01).
      + exact (QleT'_to_Qle _ _ (lw0_q_fact_ge_one (Datatypes.S (2 * M)))). }
  apply (qleT'_trans
          (lw0_pitB_conv_pwi
            (qpoly_mul F (qpoly_scalar (1 / q_fact (Datatypes.S (2 * M)))
                           (lw0_pitB_conv_zero_shift (Datatypes.S (2 * M)) (cons 1%Q nil)))) 0 c)
          (lw0_pitB_conv_pwi F 0 c
           * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q)
          ((1 + lw0_pitB_conv_pwi F 0 c)
           * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q)).
  - apply (qleT'_trans
            (lw0_pitB_conv_pwi
              (qpoly_mul F (qpoly_scalar (1 / q_fact (Datatypes.S (2 * M)))
                             (lw0_pitB_conv_zero_shift (Datatypes.S (2 * M)) (cons 1%Q nil)))) 0 c)
            (Qabs (1 / q_fact (Datatypes.S (2 * M)))
             * (q_pow (Qabs c) (Datatypes.S (2 * M)) * lw0_pitB_conv_pwi F 0 c))
            (lw0_pitB_conv_pwi F 0 c
             * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q)).
    + exact (lw0_pitB_conv_pwi_mul_shift_domin F (1 / q_fact (Datatypes.S (2 * M)))
               (Datatypes.S (2 * M)) 0 c).
    + apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (lw0_Qabs_pos_eq (1 / q_fact (Datatypes.S (2 * M))) Hs0).
      rewrite (lw0_Qabs_pos_eq c Hc0).
      unfold Qdiv. ring.
  - apply (qleT'_trans
            (lw0_pitB_conv_pwi F 0 c
             * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q)
            ((q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q
             * lw0_pitB_conv_pwi F 0 c)
            ((1 + lw0_pitB_conv_pwi F 0 c)
             * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q)).
    + apply qeq_leT'. apply qeq_imp_qeqT. apply Qmult_comm.
    + apply (qleT'_trans
              ((q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q
               * lw0_pitB_conv_pwi F 0 c)
              ((q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q
               * (1 + lw0_pitB_conv_pwi F 0 c))
              ((1 + lw0_pitB_conv_pwi F 0 c)
               * (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q)).
      * apply (lw0_pitB_conv_mult_le_l
                 (q_pow c (Datatypes.S (2 * M)) / q_fact (Datatypes.S (2 * M)))%Q
                 (lw0_pitB_conv_pwi F 0 c) (1 + lw0_pitB_conv_pwi F 0 c)).
        -- apply Qle_to_QleT'.
           assert (Hle : Qle (lw0_pitB_conv_pwi F 0 c)
                             (lw0_pitB_conv_pwi F 0 c + 1%Q)).
           { apply (Qle_trans (lw0_pitB_conv_pwi F 0 c)
                              (lw0_pitB_conv_pwi F 0 c + 0%Q)
                              (lw0_pitB_conv_pwi F 0 c + 1%Q)).
             - rewrite Qplus_0_r. apply Qle_refl.
             - apply Qplus_le_compat.
               + apply Qle_refl.
               + exact (Qlt_le_weak 0%Q 1%Q H01). }
           rewrite (Qplus_comm 1%Q (lw0_pitB_conv_pwi F 0 c)). exact Hle.
        -- apply Qle_to_QleT'. apply Qmult_le_0_compat.
           ++ exact (QleT'_to_Qle _ _ (q_pow_nonneg c (Datatypes.S (2 * M)) Hc0)).
           ++ apply Qinv_le_0_compat.
              apply (Qle_trans 0%Q 1%Q (q_fact (Datatypes.S (2 * M)))).
              ** exact (Qlt_le_weak 0%Q 1%Q H01).
              ** exact (QleT'_to_Qle _ _ (lw0_q_fact_ge_one (Datatypes.S (2 * M)))).
      * apply qeq_leT'. apply qeq_imp_qeqT. apply Qmult_comm.
Qed.

(* ---- Mounting closure · the one vanish_ex piece (source de-shelled from the _tlw380 run box b85fb0b7) ---- *)

(* The normalized tail-term vanishing instance: the tail family F·x^{2M+1}/(2M+1)! becomes arbitrarily small from some term on. *)
Lemma lw0_pitB_conv_pair_vanish_deltam : forall (F : QPoly) (eps q : Q),
  QltT 0 eps ->
  sigT (fun M0 : nat => forall M : nat, (M0 <= M)%nat ->
    QltT (Qabs (Qabs q * qpoly_eval (lw0_qp_ai
             (qpoly_mul F (qpoly_scalar (1 / q_fact (Datatypes.S (2 * M)))
                            (lw0_pitB_conv_zero_shift (Datatypes.S (2 * M))
                               (cons 1%Q nil)))) 0)
             (Qabs q))) eps).
Proof.
  intros F eps q Heps.
  apply (lw0_pitB_conv_pair_vanish
           (fun M : nat => qpoly_mul F (qpoly_scalar (1 / q_fact (Datatypes.S (2 * M)))
                          (lw0_pitB_conv_zero_shift (Datatypes.S (2 * M))
                             (cons 1%Q nil))))
           (1 + lw0_pitB_conv_pwi F 0 (Qabs q)) (Qabs q) eps).
  - apply Qle_to_QleT'. apply Qabs_nonneg.
  - exact Heps.
  - apply Qlt_to_QltT.
    apply (Qlt_le_trans 0%Q 1%Q (1 + lw0_pitB_conv_pwi F 0 (Qabs q))).
    + apply QltT_to_Qlt. unfold QltT. reflexivity.
    + apply (Qle_trans 1%Q (1 + 0%Q) (1 + lw0_pitB_conv_pwi F 0 (Qabs q))).
      * rewrite Qplus_0_r. apply Qle_refl.
      * apply Qplus_le_compat.
        -- apply Qle_refl.
        -- exact (QleT'_to_Qle _ _ (lw0_pitB_conv_pwi_nonneg F 0 (Qabs q))).
  - intro M. exact (lw0_pitB_conv_pair_deltamul_weight F M (Qabs q)
             (Qle_to_QleT' 0 (Qabs q) (Qabs_nonneg q))).
Qed.

(* ---- Mounting closure · the 15 fplus pieces (the statement-face carrier lw0_qpoly_eq, unified per the §5.3 verbatim-isomorphic verdict to lw0_qpoly_eqT; the L67 carrier definition of the draft block is the unique carrier, and the same-named fplus-side Definition has been deleted) ---- *)

(* ---- the q_fact nonzero piece (Qmult_integral_l elimination keeps it afloat) ---- *)
Lemma lw385_q_fact_neq : forall j : nat, ~ q_fact j == 0%Q.
Proof.
  intro j. intro Hq.
  apply (Qlt_not_eq 0%Q (q_fact j) (QltT_to_Qlt _ _ (q_fact_pos j))).
  apply Qeq_sym. exact Hq.
Qed.

(* ---- Qeq right-addition congruence (atomic-level rewrite, avoiding composite-sum rewrites hitting the Z expansion form) ---- *)
Lemma lw385_Qplus_eq_compat_r : forall x y z : Q, x == y -> x + z == y + z.
Proof. intros x y z H. rewrite H. reflexivity. Qed.

Lemma lw385_Qplus_eq_compat2 : forall a b c d : Q,
  a == b -> a + c + d == b + c + d.
Proof. intros a b c d H. rewrite H. reflexivity. Qed.

(* ---- the Id bridge of the bool equality (the Prop equation at the die position of the main piece entering the Set layer) ---- *)
Lemma lw385_eq_Id : forall b : bool, b = true -> Id b true.
Proof. intros b H. destruct H. apply id_refl. Qed.

Lemma lw385_andb_Id : forall b1 b2 : bool,
  Id (andb b1 b2) true -> And (Id b1 true) (Id b2 true).
Proof.
  intros b1 b2 H. destruct b1; destruct b2.
  - exact (id_refl, id_refl).
  - inversion H.
  - inversion H.
  - inversion H.
Qed.

(* ---- the list-length honor of the die budget (die p n = true -> length p <= n) ---- *)
Lemma lw385_die_length : forall (p : qpoly) (n : nat),
  Id (lw0_die p n) true -> (length p <= n)%nat.
Proof.
  induction p as [|a p IH]; intros n Hd.
  - simpl. apply Nat.le_0_l.
  - destruct n as [|n'].
    + inversion Hd.
    + assert (Hs := lw385_andb_Id _ _ Hd).
      destruct Hs as [H1 H2].
      assert (Hl1 := IH (Datatypes.S n') H1).
      assert (Hl2 := IH n' H2).
      simpl. lia.
Qed.

(* ---- coefficients beyond the list-length bound are zero ---- *)
Lemma lw385_coef_len_zero : forall (p : qpoly) (k : nat),
  (length p <= k)%nat -> lw0_coef k p == 0%Q.
Proof.
  induction p as [|a p IH]; intros k Hk.
  - reflexivity.
  - destruct k as [|k'].
    + simpl in Hk. lia.
    + simpl in Hk. simpl. apply (IH k'). lia.
Qed.

(* ---- the coefficient-level honor of the die budget: after n iterations of differentiation the coefficients vanish position by position ---- *)
Lemma lw385_die_coef_zero : forall (p : qpoly) (n j : nat),
  Id (lw0_die p n) true -> lw0_coef j (qpoly_deriv_iter n p) == 0%Q.
Proof.
  intros p n j Hd.
  assert (Hlen := lw385_die_length p n Hd).
  assert (Hc0 : lw0_coef (j + n) p == 0%Q)
    by (apply lw385_coef_len_zero; lia).
  pose proof (lw0_coef_iter_mul n j p) as H1.
  rewrite Hc0 in H1. rewrite Qmult_0_r in H1.
  rewrite (Qmult_comm (lw0_coef j (qpoly_deriv_iter n p)) (q_fact j)) in H1.
  apply (Qmult_integral_l _ _ (lw385_q_fact_neq j) H1).
Qed.

(* ---- the core chain: the second-derivative telescope of F_aux (coefficient-level, position by
   position; the tail term carried explicitly) ----
   Mathematical form: D²(F_aux J) + F_aux J == c·f + c·(-1)^J·D^{2(S J)} f,
   term-by-term isomorphic to the eval-level main piece lw0_F_aux_plus_deriv2 (@4349). *)
Lemma lw385_F_aux_plus_deriv2_coef : forall (J : nat) (f : qpoly) (c : Q),
  lw0_qpoly_eqT
    (qpoly_add (qpoly_deriv_iter 2 (lw0_F_aux f c J)) (lw0_F_aux f c J))
    (qpoly_add (qpoly_scalar c f)
       (qpoly_scalar (c * lw0_alt J)%Q
          (qpoly_deriv_iter (2 * Datatypes.S J) f))).
Proof.
  induction J as [|J' IH]; intros f c j; apply qeq_imp_qeqT.
  - change (lw0_F_aux f c 0%nat) with (qpoly_scalar c f).
    change (2 * Datatypes.S 0)%nat with 2%nat.
    change (lw0_alt 0%nat) with 1%Q.
    rewrite !lw0_coef_add.
    rewrite (lw0_coef_iter_scalar 2 j c f).
    rewrite !lw0_coef_scalar.
    ring.
  - change (lw0_F_aux f c (Datatypes.S J'))
      with (qpoly_add (lw0_F_aux f c J')
              (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                 (qpoly_deriv_iter (2 * Datatypes.S J') f))).
    rewrite !lw0_coef_add.
    rewrite (lw0_coef_iter_add 2 j (lw0_F_aux f c J')
               (qpoly_scalar (c * lw0_alt (Datatypes.S J'))%Q
                  (qpoly_deriv_iter (2 * Datatypes.S J') f))).
    rewrite !lw0_coef_scalar.
    rewrite (lw0_coef_iter_scalar 2 j (c * lw0_alt (Datatypes.S J'))%Q
               (qpoly_deriv_iter (2 * Datatypes.S J') f)).
    rewrite <- (lw0_qp_deriv_iter_plus 2 (2 * Datatypes.S J') f).
    replace (2 + 2 * Datatypes.S J')%nat
      with (2 * Datatypes.S (Datatypes.S J'))%nat by lia.
    assert (IHj := qeqT_imp_qeq _ _ (IH f c j)).
    transitivity (lw0_coef j (qpoly_deriv_iter 2 (lw0_F_aux f c J'))
                  + lw0_coef j (lw0_F_aux f c J')
                  + (c * lw0_alt (Datatypes.S J'))%Q
                    * lw0_coef j (qpoly_deriv_iter (2 * Datatypes.S J') f)
                  + (c * lw0_alt (Datatypes.S J'))%Q
                    * lw0_coef j (qpoly_deriv_iter
                         (2 * Datatypes.S (Datatypes.S J')) f)).
    + rewrite (lw0_alt_opp J'). ring.
    + transitivity (c * lw0_coef j f
                    + (c * lw0_alt J')%Q
                      * lw0_coef j (qpoly_deriv_iter (2 * Datatypes.S J') f)
                    + (c * lw0_alt (Datatypes.S J'))%Q
                      * lw0_coef j (qpoly_deriv_iter (2 * Datatypes.S J') f)
                    + (c * lw0_alt (Datatypes.S J'))%Q
                      * lw0_coef j (qpoly_deriv_iter
                           (2 * Datatypes.S (Datatypes.S J')) f)).
      * rewrite !lw0_coef_add in IHj. rewrite !lw0_coef_scalar in IHj.
        apply (lw385_Qplus_eq_compat2 _ _ _ _ IHj).
      * rewrite (lw0_alt_opp J'). ring.
Qed.

(* ---- the slot-(1) main piece: F + F″ == f (poly level; the die premise carried at the Set level by Id) ---- *)
Lemma lw385_F_plus_deriv2_coef : forall (f : qpoly) (J : nat),
  Id (lw0_die f (2 * Datatypes.S J)) true ->
  lw0_qpoly_eqT (qpoly_add (qpoly_deriv_iter 2 (lw0_F f J)) (lw0_F f J)) f.
Proof.
  intros f J Hd j. apply qeq_imp_qeqT.
  unfold lw0_F.
  assert (Haux := qeqT_imp_qeq _ _
    (lw385_F_aux_plus_deriv2_coef J f 1%Q j)).
  rewrite !lw0_coef_add in Haux.
  rewrite (lw0_coef_scalar j 1%Q f) in Haux.
  rewrite (lw0_coef_scalar j (1 * lw0_alt J)%Q
             (qpoly_deriv_iter (2 * Datatypes.S J) f)) in Haux.
  rewrite !lw0_coef_add.
  rewrite Haux.
  assert (Hz := lw385_die_coef_zero f (2 * Datatypes.S J) j Hd).
  rewrite Hz. ring.
Qed.

(* ---- the niven instance (the die position supplied directly via lw0_niven_f_die = the eq-to-Id bridge) ---- *)
Lemma lw385_F_plus_deriv2_coef_niven : forall (q b : Q) (n : nat),
  lw0_qpoly_eqT
    (qpoly_add (qpoly_deriv_iter 2 (lw0_F (lw0_niven_f q b n) n))
               (lw0_F (lw0_niven_f q b n) n))
    (lw0_niven_f q b n).
Proof.
  intros q b n. apply lw385_F_plus_deriv2_coef.
  apply lw385_eq_Id. apply lw0_niven_f_die.
Qed.

(* ---- ai·mul zero-coefficient elimination (the missing-length branch of congr) ---- *)
Lemma lw385_ai_mul_zero : forall (g p : qpoly),
  (forall j : nat, lw0_coef j p == 0%Q) ->
  forall (k : nat) (x : Q),
    qpoly_eval (lw0_qp_ai (qpoly_mul p g) k) x == 0%Q.
Proof.
  intros g p. induction p as [|a p IH]; intros Hz k x.
  - reflexivity.
  - assert (Ha : a == 0%Q) by (apply (Hz 0%nat)).
    change (qpoly_mul (cons a p) g)
      with (qpoly_add (qpoly_scalar a g) (cons 0%Q (qpoly_mul p g))).
    rewrite (lw0_qp_ai_add (qpoly_scalar a g)
               (cons 0%Q (qpoly_mul p g)) k x).
    rewrite (lw0_qp_ai_scalar a g k x).
    rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul p g) k x).
    rewrite Ha.
    rewrite (IH (fun j => Hz (Datatypes.S j)) (Datatypes.S k) x).
    ring.
Qed.

(* ---- the pointwise same-value of ai·mul under eqT (the kernel step of the congr on the pair side) ---- *)
Lemma lw385_ai_mul_congr_eval : forall (g p f : qpoly),
  lw0_qpoly_eqT p f ->
  forall (k : nat) (x : Q),
    qpoly_eval (lw0_qp_ai (qpoly_mul p g) k) x
    == qpoly_eval (lw0_qp_ai (qpoly_mul f g) k) x.
Proof.
  intros g p. induction p as [|a p IH]; intros f Hp k x.
  - destruct f as [|b f].
    + apply Qeq_refl.
    + assert (Hz : forall j : nat, lw0_coef j (cons b f) == 0%Q)
        by (intro j; apply Qeq_sym; apply qeqT_imp_qeq; apply Hp).
      transitivity 0%Q.
      * reflexivity.
      * symmetry. exact (lw385_ai_mul_zero g (cons b f) Hz k x).
  - destruct f as [|b f].
    + assert (Hz : forall j : nat, lw0_coef j (cons a p) == 0%Q)
        by (intro j; apply qeqT_imp_qeq; apply Hp).
      transitivity 0%Q.
      * exact (lw385_ai_mul_zero g (cons a p) Hz k x).
      * reflexivity.
    + assert (Hab : a == b%Q) by (apply qeqT_imp_qeq; apply (Hp 0%nat)).
      assert (Htail : lw0_qpoly_eqT p f)
        by (intro j; exact (Hp (Datatypes.S j))).
      change (qpoly_mul (cons a p) g)
        with (qpoly_add (qpoly_scalar a g) (cons 0%Q (qpoly_mul p g))).
      change (qpoly_mul (cons b f) g)
        with (qpoly_add (qpoly_scalar b g) (cons 0%Q (qpoly_mul f g))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a g)
                 (cons 0%Q (qpoly_mul p g)) k x).
      rewrite (lw0_qp_ai_add (qpoly_scalar b g)
                 (cons 0%Q (qpoly_mul f g)) k x).
      rewrite (lw0_qp_ai_scalar a g k x).
      rewrite (lw0_qp_ai_scalar b g k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul p g) k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul f g) k x).
      rewrite Hab.
      rewrite (IH f Htail (Datatypes.S k) x).
      reflexivity.
Qed.

(* ---- the coefficient-level congr of pair in the first argument ---- *)
Lemma lw385_pair_congr_l : forall (p f g : qpoly) (x : Q),
  lw0_qpoly_eqT p f -> QeqT (lw0_qp_pair p g x) (lw0_qp_pair f g x).
Proof.
  intros p f g x Hp. apply qeq_imp_qeqT.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval (cons 0%Q (lw0_qp_ai (qpoly_mul p g) 0)) x)
    with (0 + x * qpoly_eval (lw0_qp_ai (qpoly_mul p g) 0) x)%Q.
  change (qpoly_eval (cons 0%Q (lw0_qp_ai (qpoly_mul f g) 0)) x)
    with (0 + x * qpoly_eval (lw0_qp_ai (qpoly_mul f g) 0) x)%Q.
  rewrite (lw385_ai_mul_congr_eval g p f Hp 0%nat x).
  reflexivity.
Qed.

(* ---- the slot-(1) pair-side redemption form (the premise position of GAPASUME(1) of the 380 skeleton, eliminable verbatim) ---- *)
Lemma lw385_pair_F_plus_deriv2 : forall (f g : qpoly) (J : nat) (x : Q),
  Id (lw0_die f (2 * Datatypes.S J)) true ->
  QeqT (lw0_qp_pair (qpoly_deriv_iter 2 (lw0_F f J)) g x
        + lw0_qp_pair (lw0_F f J) g x)
       (lw0_qp_pair f g x).
Proof.
  intros f g J x Hd. apply qeq_imp_qeqT.
  transitivity (lw0_qp_pair (qpoly_add (qpoly_deriv_iter 2 (lw0_F f J))
                              (lw0_F f J)) g x).
  - exact (Qeq_sym _ _ (lw0_qp_pair_add_l (qpoly_deriv_iter 2 (lw0_F f J))
               (lw0_F f J) g x)).
  - exact (qeqT_imp_qeq _ _
             (lw385_pair_congr_l (qpoly_add (qpoly_deriv_iter 2 (lw0_F f J))
                                  (lw0_F f J)) f g x
                (lw385_F_plus_deriv2_coef f J Hd))).
Qed.

(* ---- the slot-(1) turnkey: the niven base instance (= the HF2 face of the skeleton verbatim, eliminated inside the die position) ---- *)
Lemma lw385_pair_F_plus_deriv2_niven :
  forall (q b : Q) (n m : nat) (x : Q),
  QeqT (lw0_qp_pair (qpoly_deriv_iter 2 (lw0_F (lw0_niven_f q b n) n))
                    (lw0_sin_qp m) x
        + lw0_qp_pair (lw0_F (lw0_niven_f q b n) n) (lw0_sin_qp m) x)
       (lw0_qp_pair (lw0_niven_f q b n) (lw0_sin_qp m) x).
Proof.
  intros q b n m x. apply (lw385_pair_F_plus_deriv2).
  apply lw385_eq_Id. apply lw0_niven_f_die.
Qed.

(* ---- Mounting closure · the 12 sign_sym pieces (source de-shelled from the _tlw392 run box c767fce8; zero carriers, zero renamings) ---- *)

(* ---- the coefficient-sign alternation flip type (b = true: the t to -t stand-in) ---- *)
Fixpoint lw385_flip_aux (b : bool) (p : qpoly) : qpoly :=
  match p with
  | nil => nil
  | cons a p' =>
      match b with
      | true => cons a (lw385_flip_aux false p')
      | false => cons (- a)%Q (lw385_flip_aux true p')
      end
  end.

(* ---- the negative-base reduction of even/odd powers ---- *)
Lemma lw385_q_pow_neg_even : forall (n : nat) (x : Q),
  q_pow (- x)%Q (2 * n) == q_pow x (2 * n).
Proof.
  induction n as [|n IH]; intros x.
  - reflexivity.
  - replace (2 * Datatypes.S n)%nat
      with (Datatypes.S (Datatypes.S (2 * n)))%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (- x)%Q (Datatypes.S (2 * n)))).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (- x)%Q (2 * n))).
    rewrite IH.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (Datatypes.S (2 * n)))).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (2 * n))).
    ring.
Qed.

Lemma lw385_q_pow_neg_odd : forall (n : nat) (x : Q),
  q_pow (- x)%Q (Datatypes.S (2 * n)) == (- q_pow x (Datatypes.S (2 * n)))%Q.
Proof.
  intros n x.
  rewrite (qeqT_imp_qeq _ _ (q_pow_succ (- x)%Q (2 * n))).
  rewrite (lw385_q_pow_neg_even n x).
  rewrite (qeqT_imp_qeq _ _ (q_pow_succ x (2 * n))).
  ring.
Qed.

(* ---- the integral slice of the zero-prefix shift (the n-th order lift of ai on the zero prefix) ---- *)
Lemma lw385_ai_zero_shift : forall (n : nat) (p : qpoly) (k : nat) (x : Q),
  qpoly_eval (lw0_qp_ai (lw0_pitB_conv_zero_shift n p) k) x
  == q_pow x n * qpoly_eval (lw0_qp_ai p (k + n)%nat) x.
Proof.
  induction n as [|n IH]; intros p k x.
  - change (lw0_pitB_conv_zero_shift 0 p) with p.
    change (q_pow x 0) with 1%Q.
    rewrite Nat.add_0_r. rewrite Qmult_1_l. reflexivity.
  - change (lw0_pitB_conv_zero_shift (Datatypes.S n) p)
      with (cons 0%Q (lw0_pitB_conv_zero_shift n p)).
    rewrite (lw0_qp_ai_zero_head_eval (lw0_pitB_conv_zero_shift n p) k x).
    rewrite (IH p (Datatypes.S k) x).
    replace (Datatypes.S k + n)%nat with (k + Datatypes.S n)%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x n)).
    ring.
Qed.

(* ---- the odd monomial certificate: the oddness of the ai family of the δ_j-type t^{2j+1} ---- *)
Lemma lw385_ai_delta_odd : forall (j : nat) (c : Q) (k : nat) (x : Q),
  qpoly_eval (lw0_qp_ai (qpoly_scalar c
    (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil))) k)
    (- x)%Q
  == (- qpoly_eval (lw0_qp_ai (qpoly_scalar c
        (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil))) k)
        x)%Q.
Proof.
  intros j c k x.
  rewrite (lw0_qp_ai_scalar c
             (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil))
             k (- x)%Q).
  rewrite (lw0_qp_ai_scalar c
             (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil))
             k x).
  rewrite (lw385_ai_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil) k (- x)%Q).
  rewrite (lw385_ai_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil) k x).
  rewrite (lw385_q_pow_neg_odd j x).
  rewrite (lw0_qp_ai_cons_eval 1%Q nil
             (k + Datatypes.S (2 * j))%nat (- x)%Q).
  rewrite (lw0_qp_ai_cons_eval 1%Q nil
             (k + Datatypes.S (2 * j))%nat x).
  cbn [lw0_qp_ai qpoly_eval].
  ring.
Qed.

(* ---- the core chain: the flip-side invariant of mul·ai (the bool alternation swallowing the s²
   record) ----
   Mathematical form: [ai(p·g, k)](-x) == ±[ai(flip p·g, k)](x); closed ring level by level under the
   oddness premise on the ai family of g (the (-1)^k alternation of flip carried by the flip of b). *)
Lemma lw385_ai_mul_flip_aux : forall (p : qpoly) (b : bool) (g : qpoly)
                                     (k : nat) (x : Q),
  (forall (j : nat) (y : Q),
     QeqT (qpoly_eval (lw0_qp_ai g j) (- y)%Q)
          (- qpoly_eval (lw0_qp_ai g j) y)%Q) ->
  qpoly_eval (lw0_qp_ai (qpoly_mul p g) k) (- x)%Q
  == (if b then 1 else (-1))%Q
     * qpoly_eval (lw0_qp_ai
          (qpoly_mul (lw385_flip_aux (negb b) p) g) k) x.
Proof.
  induction p as [|a p IH]; intros b g k x Hodd.
  - cbn [qpoly_mul lw385_flip_aux lw0_qp_ai qpoly_eval]. ring.
  - destruct b.
    + change (qpoly_mul (cons a p) g)
        with (qpoly_add (qpoly_scalar a g) (cons 0%Q (qpoly_mul p g))).
      change (lw385_flip_aux (negb true) (cons a p))
        with (cons (- a)%Q (lw385_flip_aux true p)).
      change (qpoly_mul (cons (- a)%Q (lw385_flip_aux true p)) g)
        with (qpoly_add (qpoly_scalar (- a)%Q g)
               (cons 0%Q (qpoly_mul (lw385_flip_aux true p) g))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a g)
                 (cons 0%Q (qpoly_mul p g)) k (- x)%Q).
      rewrite (lw0_qp_ai_add (qpoly_scalar (- a)%Q g)
                 (cons 0%Q (qpoly_mul (lw385_flip_aux true p) g)) k x).
      rewrite (lw0_qp_ai_scalar a g k (- x)%Q).
      rewrite (lw0_qp_ai_scalar (- a)%Q g k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul p g) k (- x)%Q).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (lw385_flip_aux true p) g)
                 k x).
      rewrite (qeqT_imp_qeq _ _ (Hodd k x)).
      rewrite (IH false g (Datatypes.S k) x Hodd).
      change (negb false) with true.
      change (if false then 1 else (-1))%Q with (-1)%Q.
      change (if true then 1 else (-1))%Q with 1%Q.
      ring.
    + change (qpoly_mul (cons a p) g)
        with (qpoly_add (qpoly_scalar a g) (cons 0%Q (qpoly_mul p g))).
      change (lw385_flip_aux (negb false) (cons a p))
        with (cons a (lw385_flip_aux false p)).
      change (qpoly_mul (cons a (lw385_flip_aux false p)) g)
        with (qpoly_add (qpoly_scalar a g)
               (cons 0%Q (qpoly_mul (lw385_flip_aux false p) g))).
      rewrite (lw0_qp_ai_add (qpoly_scalar a g)
                 (cons 0%Q (qpoly_mul p g)) k (- x)%Q).
      rewrite (lw0_qp_ai_add (qpoly_scalar a g)
                 (cons 0%Q (qpoly_mul (lw385_flip_aux false p) g)) k x).
      rewrite (lw0_qp_ai_scalar a g k (- x)%Q).
      rewrite (lw0_qp_ai_scalar a g k x).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul p g) k (- x)%Q).
      rewrite (lw0_qp_ai_zero_head_eval (qpoly_mul (lw385_flip_aux false p) g)
                 k x).
      rewrite (qeqT_imp_qeq _ _ (Hodd k x)).
      rewrite (IH true g (Datatypes.S k) x Hodd).
      change (negb true) with false.
      change (if true then 1 else (-1))%Q with 1%Q.
      change (if false then 1 else (-1))%Q with (-1)%Q.
      ring.
Qed.

Lemma lw385_ai_mul_flip : forall (p g : qpoly) (k : nat) (x : Q),
  (forall (j : nat) (y : Q),
     QeqT (qpoly_eval (lw0_qp_ai g j) (- y)%Q)
          (- qpoly_eval (lw0_qp_ai g j) y)%Q) ->
  qpoly_eval (lw0_qp_ai (qpoly_mul p g) k) (- x)%Q
  == qpoly_eval (lw0_qp_ai (qpoly_mul (lw385_flip_aux false p) g) k) x.
Proof.
  intros p g k x Hodd.
  apply Qeq_trans with
    (1%Q * qpoly_eval (lw0_qp_ai (qpoly_mul (lw385_flip_aux (negb true) p) g) k) x)%Q.
  - exact (lw385_ai_mul_flip_aux p true g k x Hodd).
  - apply Qmult_1_l.
Qed.

(* ---- the same-value transfer of the q slot of pair (Qeq rewriting has no Proper instance; direct proof by the Horner structure) ---- *)
Lemma lw385_qp_eval_q_wd : forall (E : qpoly) (q q' : Q),
  q == q' -> qpoly_eval E q == qpoly_eval E q'.
Proof.
  induction E as [|a E IH]; intros q q' Hq.
  - reflexivity.
  - change (qpoly_eval (cons a E) q) with (a + q * qpoly_eval E q)%Q.
    change (qpoly_eval (cons a E) q') with (a + q' * qpoly_eval E q')%Q.
    rewrite (IH q q' Hq). rewrite Hq. reflexivity.
Qed.

Lemma lw385_pair_q_wd : forall (p g : qpoly) (q q' : Q),
  q == q' -> QeqT (lw0_qp_pair p g q) (lw0_qp_pair p g q').
Proof.
  intros p g q q' Hq. apply qeq_imp_qeqT.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  exact (lw385_qp_eval_q_wd _ _ _ Hq).
Qed.

(* ---- the slot-(4)(alpha) positive-side branch: for 0 <= x, pair agrees at x and |x| ---- *)
Lemma lw385_pair_abs_shore : forall (p g : qpoly) (x : Q),
  QleT' 0 x -> QeqT (lw0_qp_pair p g x) (lw0_qp_pair p g (Qabs x)).
Proof.
  intros p g x Hx.
  apply (lw385_pair_q_wd p g x (Qabs x)).
  apply Qeq_sym. apply Qabs_pos. apply QleT'_to_Qle. exact Hx.
Qed.

(* ---- the slot-(4)(beta) flip-side branch: pair p g (-x) == -pair(flip p, g)(x) ---- *)
Lemma lw385_pair_flip_shore : forall (p g : qpoly) (x : Q),
  (forall (j : nat) (y : Q),
     QeqT (qpoly_eval (lw0_qp_ai g j) (- y)%Q)
          (- qpoly_eval (lw0_qp_ai g j) y)%Q) ->
  QeqT (lw0_qp_pair p g (- x)%Q)
       (- lw0_qp_pair (lw385_flip_aux false p) g x)%Q.
Proof.
  intros p g x Hodd. apply qeq_imp_qeqT.
  unfold lw0_qp_pair, lw0_qp_antideriv.
  change (qpoly_eval (cons 0%Q (lw0_qp_ai (qpoly_mul p g) 0)) (- x)%Q)
    with (0 + (- x)%Q * qpoly_eval (lw0_qp_ai (qpoly_mul p g) 0) (- x)%Q)%Q.
  change (qpoly_eval
            (cons 0%Q (lw0_qp_ai (qpoly_mul (lw385_flip_aux false p) g) 0)) x)
    with (0 + x * qpoly_eval
            (lw0_qp_ai (qpoly_mul (lw385_flip_aux false p) g) 0) x)%Q.
  rewrite (lw385_ai_mul_flip p g 0%nat x Hodd).
  ring.
Qed.

(* ---- the slot-(4) turnkey: the flip-side branch of the δ_j-type odd monomial g (the landing instantiation g := δ_j) ---- *)
Lemma lw385_pair_flip_shore_mono : forall (j : nat) (c : Q) (p : qpoly) (x : Q),
  QeqT (lw0_qp_pair p (qpoly_scalar c
          (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil)))
          (- x)%Q)
       (- lw0_qp_pair (lw385_flip_aux false p) (qpoly_scalar c
          (lw0_pitB_conv_zero_shift (Datatypes.S (2 * j)) (cons 1%Q nil))) x)%Q.
Proof.
  intros j c p x. apply lw385_pair_flip_shore.
  intros j0 y. apply qeq_imp_qeqT. apply lw385_ai_delta_odd.
Qed.


(* ---- the whole-assembly final form (all four slots eliminated: (2)(3) supplied directly in this
   block; (1) the HF2 turnkey enters the slot;
   (4) the alpha/beta branches instantiated (the vanish machine at G:=F / G:=flip F, both instances); the
   statement face has zero premises and zero Prop.
   The conclusion face = the Hpair argument position of @11076 verbatim (the base f carried by
   lw0_pitB_pair_conv_f δ).) ---- *)

Lemma lw0_pitB_pair_conv : forall (q : Q) (n : nat),
  forall eps : Q, QltT 0 eps ->
  sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
    QltT (Qabs (lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp m) q
                - qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) 0
                - qpoly_eval (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n)) q
                  * qpoly_eval (lw0_sin_qp m) q
                + qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) q
                  * qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q)) eps).
Proof.
  intros q n eps Heps.
  assert (HF2 := lw385_pair_F_plus_deriv2_niven q (Zpos (Qden q) # 1)%Q n).
  assert (Hcore := lw0_pitB_pair_conv_core q n).
  assert (Hsig2 := lw0_pitB_pair_conv_sig2 q n).
  assert (Hsinc := lw0_pitB_pair_conv_sinc q n).
  destruct (Qle_bool 0 q) eqn:Hqb.
  - (* The slot-(4) alpha branch (q >= 0): the vanish machine instantiated at G := F; the Hsym leg switched to lw385_pair_abs_shore. *)
    destruct (lw0_pitB_conv_pair_vanish_deltam
                (lw0_F (lw0_pitB_pair_conv_f q n) n) eps q Heps) as [M0 HM0].
    exists (Datatypes.S M0). intros m Hm.
    destruct m as [|j].
    + exfalso. assert (Hle := NatLe_drop _ _ Hm). lia.
    + assert (Hj : (M0 <= Datatypes.S j)%nat).
      { assert (Hle := NatLe_drop _ _ Hm). lia. }
      assert (Hchain :
        lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp (Datatypes.S j)) q
        - qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) 0
        - qpoly_eval (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n)) q
          * qpoly_eval (lw0_sin_qp (Datatypes.S j)) q
        + qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) q
          * qpoly_eval (qpoly_deriv (lw0_sin_qp (Datatypes.S j))) q
        == (q_pow (-1) (Datatypes.S j))%Q
           * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
               (lw0_pitB_pair_conv_delta (Datatypes.S j)) q).
      { rewrite (Hcore (Datatypes.S j) (HF2 (Datatypes.S j))).
        assert (HSneg : lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S j))) q
                        == (- lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_sin_qp j) q)%Q).
        { transitivity (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S j))) q
                          + lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_sin_qp j) q
                          - lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_sin_qp j) q)%Q.
          - ring.
          - rewrite (qeqT_imp_qeq _ _ (Hsig2 j q)). ring. }
        rewrite HSneg.
        rewrite <- (qeqT_imp_qeq _ _ (Hsinc j q)).
        ring. }
      assert (Habs : QeqT
        (Qabs (lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp (Datatypes.S j)) q
              - qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) 0
              - qpoly_eval (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n)) q
                * qpoly_eval (lw0_sin_qp (Datatypes.S j)) q
              + qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) q
                * qpoly_eval (qpoly_deriv (lw0_sin_qp (Datatypes.S j))) q))
        (Qabs ((q_pow (-1) (Datatypes.S j))%Q
               * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                   (lw0_pitB_pair_conv_delta (Datatypes.S j)) q))).
      { apply qeq_imp_qeqT. apply lw0_pitB_pair_conv_qabs_wd. exact Hchain. }
      assert (Hfin :
        QeqT (Qabs ((q_pow (-1) (Datatypes.S j))%Q
                      * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (lw0_pitB_pair_conv_delta (Datatypes.S j)) q))
             (Qabs (Qabs q * qpoly_eval (lw0_qp_ai
                         (qpoly_mul (lw0_F (lw0_pitB_pair_conv_f q n) n)
                            (lw0_pitB_pair_conv_delta (Datatypes.S j))) 0)
                     (Qabs q)))).
      { apply qeq_imp_qeqT.
        transitivity (Qabs (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_pitB_pair_conv_delta (Datatypes.S j)) q)).
        - rewrite Qabs_Qmult.
          rewrite lw0_pitB_pair_conv_qabs_sign1. ring.
        - apply lw0_pitB_pair_conv_qabs_wd.
          transitivity (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (lw0_pitB_pair_conv_delta (Datatypes.S j)) (Qabs q)).
          + exact (qeqT_imp_qeq _ _
                     (lw385_pair_abs_shore (lw0_F (lw0_pitB_pair_conv_f q n) n)
                        (lw0_pitB_pair_conv_delta (Datatypes.S j)) q
                        (Qle_to_QleT' 0 q (Qle_bool_imp_le 0 q Hqb)))).
          + unfold lw0_qp_pair, lw0_qp_antideriv. cbn [qpoly_eval]. ring. }
      exact (lw0_pitB_conv_qeqL_ltT _ _ _ Habs
               (lw0_pitB_conv_qeqL_ltT _ _ _ Hfin (HM0 (Datatypes.S j) Hj))).
  - (* The slot-(4) beta branch (q < 0): the second vanish-machine instance at G := flip F; the flip-side branch changes carrier + Qabs_opp swallows the sign. *)
    assert (Hnle : ~ (0 <= q)%Q).
    { intros Hc. rewrite (proj2 (Qle_bool_iff 0 q) Hc) in Hqb. discriminate Hqb. }
    assert (Hq_u : q == (- Qabs q)%Q).
    { apply (Qabs_case q (fun z => (q == - z)%Q)).
      - intros Hc. rewrite (proj2 (Qle_bool_iff 0 q) Hc) in Hqb. discriminate Hqb.
      - intros Hq0. ring. }
    destruct (lw0_pitB_conv_pair_vanish_deltam
                (lw385_flip_aux false (lw0_F (lw0_pitB_pair_conv_f q n) n)) eps q Heps)
      as [M0 HM0].
    exists (Datatypes.S M0). intros m Hm.
    destruct m as [|j].
    + exfalso. assert (Hle := NatLe_drop _ _ Hm). lia.
    + assert (Hj : (M0 <= Datatypes.S j)%nat).
      { assert (Hle := NatLe_drop _ _ Hm). lia. }
      assert (Hchain :
        lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp (Datatypes.S j)) q
        - qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) 0
        - qpoly_eval (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n)) q
          * qpoly_eval (lw0_sin_qp (Datatypes.S j)) q
        + qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) q
          * qpoly_eval (qpoly_deriv (lw0_sin_qp (Datatypes.S j))) q
        == (q_pow (-1) (Datatypes.S j))%Q
           * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
               (lw0_pitB_pair_conv_delta (Datatypes.S j)) q).
      { rewrite (Hcore (Datatypes.S j) (HF2 (Datatypes.S j))).
        assert (HSneg : lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S j))) q
                        == (- lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_sin_qp j) q)%Q).
        { transitivity (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (qpoly_deriv_iter 2 (lw0_sin_qp (Datatypes.S j))) q
                          + lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_sin_qp j) q
                          - lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_sin_qp j) q)%Q.
          - ring.
          - rewrite (qeqT_imp_qeq _ _ (Hsig2 j q)). ring. }
        rewrite HSneg.
        rewrite <- (qeqT_imp_qeq _ _ (Hsinc j q)).
        ring. }
      assert (Habs : QeqT
        (Qabs (lw0_qp_pair (lw0_pitB_pair_conv_f q n) (lw0_sin_qp (Datatypes.S j)) q
              - qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) 0
              - qpoly_eval (qpoly_deriv (lw0_F (lw0_pitB_pair_conv_f q n) n)) q
                * qpoly_eval (lw0_sin_qp (Datatypes.S j)) q
              + qpoly_eval (lw0_F (lw0_pitB_pair_conv_f q n) n) q
                * qpoly_eval (qpoly_deriv (lw0_sin_qp (Datatypes.S j))) q))
        (Qabs ((q_pow (-1) (Datatypes.S j))%Q
               * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                   (lw0_pitB_pair_conv_delta (Datatypes.S j)) q))).
      { apply qeq_imp_qeqT. apply lw0_pitB_pair_conv_qabs_wd. exact Hchain. }
      assert (Hfin :
        QeqT (Qabs ((q_pow (-1) (Datatypes.S j))%Q
                      * lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                          (lw0_pitB_pair_conv_delta (Datatypes.S j)) q))
             (Qabs (Qabs q * qpoly_eval (lw0_qp_ai
                         (qpoly_mul (lw385_flip_aux false
                                       (lw0_F (lw0_pitB_pair_conv_f q n) n))
                            (lw0_pitB_pair_conv_delta (Datatypes.S j))) 0)
                     (Qabs q)))).
      { apply qeq_imp_qeqT.
        transitivity (Qabs (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                              (lw0_pitB_pair_conv_delta (Datatypes.S j)) q)).
        - rewrite Qabs_Qmult.
          rewrite lw0_pitB_pair_conv_qabs_sign1. ring.
        - transitivity (Qabs (lw0_qp_pair (lw0_F (lw0_pitB_pair_conv_f q n) n)
                                (lw0_pitB_pair_conv_delta (Datatypes.S j))
                                (- Qabs q)%Q)).
          + apply lw0_pitB_pair_conv_qabs_wd.
            exact (qeqT_imp_qeq _ _
                     (lw385_pair_q_wd (lw0_F (lw0_pitB_pair_conv_f q n) n)
                        (lw0_pitB_pair_conv_delta (Datatypes.S j)) q
                        (- Qabs q)%Q Hq_u)).
          + transitivity (Qabs (- lw0_qp_pair (lw385_flip_aux false
                                    (lw0_F (lw0_pitB_pair_conv_f q n) n))
                                (lw0_pitB_pair_conv_delta (Datatypes.S j))
                                (Qabs q))%Q).
            * apply lw0_pitB_pair_conv_qabs_wd.
              exact (qeqT_imp_qeq _ _
                       (lw385_pair_flip_shore_mono (Datatypes.S j)
                          (1 / q_fact (Datatypes.S (2 * Datatypes.S j)))%Q
                          (lw0_F (lw0_pitB_pair_conv_f q n) n) (Qabs q))).
            * change (lw0_pitB_pair_conv_delta (Datatypes.S j))
                with (qpoly_scalar (1 / q_fact (Datatypes.S (2 * Datatypes.S j)))%Q
                        (lw0_pitB_conv_zero_shift (Datatypes.S (2 * Datatypes.S j))
                           (cons 1%Q nil))).
              rewrite Qabs_opp.
              apply lw0_pitB_pair_conv_qabs_wd.
              unfold lw0_qp_pair, lw0_qp_antideriv. cbn [qpoly_eval]. ring. }
      exact (lw0_pitB_conv_qeqL_ltT _ _ _ Habs
               (lw0_pitB_conv_qeqL_ltT _ _ _ Hfin (HM0 (Datatypes.S j) Hj))).
Qed.

(* ---- §7.3 turnkey (the 389 handover prescription: the lw0_pitB_pair_rtail_vanish use proved directly; the three final-form lines copied) ---- *)

Lemma lw0_pitB_pair_conv_turnkey : forall (q : Q) (n : nat),
  forall eps : Q, QltT 0 eps ->
  sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
    QltT (Qabs (lw0_pitB_pair_rtail q n m)) eps).
Proof.
  intros q n eps Heps.
  exact (lw0_pitB_pair_rtail_vanish_hpair q n (lw0_pitB_pair_conv q n) eps Heps).
Qed.

(* ---- With-block PA anchor (the (2) Hpair landing block; Δ=4) ---- *)
Print Assumptions lw0_pitB_pair_conv_sig2.
Print Assumptions lw0_pitB_pair_conv_sinc.
Print Assumptions lw0_pitB_pair_conv.
Print Assumptions lw0_pitB_pair_conv_turnkey.

Lemma lw0_pitB_pair_rtail_vanish : forall (q : Q) (n : nat), forall eps : Q, QltT 0 eps ->
  sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
    QltT (Qabs (lw0_pitB_pair_rtail q n m)) eps).
Proof.
  intros q n eps Heps.
  exact (lw0_pitB_pair_rtail_vanish_hpair q n (lw0_pitB_pair_conv q n) eps Heps).
Qed.

(* ---------- transport F3 segment 2c: the <f,σ_m>(q) → K convergence assembly skeleton (a plain-text
   staged draft, not compiled; compilation verification first, installation after) ----------

   [Mission] Assemble the unique remaining genuine mathematical gap of segment 2, the qp pairing
   convergence <f_n,σ_m>(q) → K' (notation: f_n := lw0_niven_f q (Zpos (Qden q) # 1)%Q n,
   σ_m := lw0_sin_qp m, K' := lw0_K (Qnum q) (Zpos (Qden q)) n) into the Hgap-closing main piece
   lw0_pitB_pair_conv_K (its statement face = the gap premise position of lw0_pi_transport_Wb_K_ht_gap
   verbatim), and with it land the one-line _ht supply and the three final-form lines. The assembly has
   four steps:
     (1) the telescope identity (the upstream 2b supply lw0_pitB_pair_telescope: a pure Qeq identity with
       zero pi premises, the endpoint closed value K' already carried inside its statement face; the goal
       difference is reduced through its carrier switch to three branches:
       F(q)·(σ_m'(q)+1), (-1)·F'(q)·σ_m(q), and the tail term lw0_pitB_pair_rtail q n m);
     (2) the σ/γ truncation vanishing (the sin_tail/cos_tail two pieces of this block: the pi premise is
       consumed at the Real layer through the compat core (real_sin_eq_compat / real_cos_eq_compat +
       the pi_geom_* constant pieces) with values sin q=0 and cos q=-1; the real_eq pointwise
       eps-difference witness form is unpacked + the pinned-point-to-bare-point carrier switch + the
       σ_m/σ_m' evaluation bridges (lw0_sin_qp_eval / lw0_sin_qp_deriv_eval));
     (3) the <F,τ_M> tail → 0 (the upstream 2b supply lw0_pitB_pair_rtail_vanish: inside its body it
       closes along lw0_pitB_conv_pair_weight_bound, the pwi weight obligation form, and the t_vanish
       factorial domination chain; zero repetition in this block);
     (4) the endpoint closed value (the recognition of K' is carried inside the statement face of the 2b
       telescope; the z_lo/z_hi even-grid + the Ktel chain (lw0_Ktel_leg_alt/lw0_Ktel_partial/
       lw0_Ktel_tail/lw0_K_leg_connect) use ledger is on the 2b side, zero repetition in this block).
   [Dependencies] upstream on file (line numbers of the 2a landing state, md5 a9a3649e / 10,028 lines
   measured, re-measured before installation):
   lw0_sin_qp_eval(L3561) / lw0_sin_qp_deriv_eval(L3974) / real_sin_eq_compat, real_cos_eq_compat,
   pi_geom_sin_pi_zero, pi_geom_cos_pi_neg_one (the S02/S10 import faces) / the
   lw0_sin_endpoint_transport(L5404) template / lw0_pi_qeq_ltT_r(L9663, landed at 2a) /
   lw0_pi_transport_Wb_K_ht_gap(L9740, landed at 2a) / lw0_pi_transport_Wb_K_tail(L9557) /
   lw0_leT'_ltT_trans(L1193) / Qabs_Qmult / Qabs_triangle / Qminus_0_r / Qmult_lt_0_compat /
   Qlt_to_QltT / QltT_to_Qlt / Qcompare_comp / Qlt_le_weak / Qle_refl / Qlt_refl / Qplus_le_compat /
   Qplus_lt_compat_l / Qplus_lt_compat_r / Qmult_le_compat_l / Qmult_lt_compat_r / Qmult_inv_r /
   Qinv_mult_distr / Qlt_not_eq / Qle_trans / Qlt_le_trans / Qlt_trans / Qabs_wd / Qplus_0_r /
   Qmult_1_l / Qmult_1_r / Qabs_nonneg / NatLe_drop / NatLe_lift (stdlib / import faces; use precedents =
   inside the 2a main-piece body and the L8745 area of the lw0_pitB_conv_pair_vanish body and the L7354
   area of the lw0_pitB_conv_div_mul_cancel body).
   Upstream 2b supply interfaces (the use face of this block; the statement-face demand side fixes the
   form, and 2b is answerable to this form at installation or updates the use names and arguments of this
   block after table-alignment fine-tuning; see the segment 2c construction order):
     Lemma lw0_pitB_pair_telescope : forall (q : Q) (n m : nat),
       lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) (lw0_sin_qp m) q
       == lw0_K (Qnum q) (Zpos (Qden q)) n
          + qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q
              * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
          + (-1)%Q * qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q
              * qpoly_eval (lw0_sin_qp m) q
          + lw0_pitB_pair_rtail q n m.
     Lemma lw0_pitB_pair_rtail_vanish : forall (q : Q) (n : nat),
       forall eps : Q, QltT 0 eps ->
       sigT (fun Mt : nat => forall m : nat, NatLe Mt m ->
         QltT (Qabs (lw0_pitB_pair_rtail q n m)) eps).
   Here lw0_pitB_pair_rtail : Q -> nat -> nat -> Q is the tail-term generic name supplied by the 2b
   block Definition (this block never unfolds it, consuming it only through the two pieces above); both
   interfaces have zero q-bound premises (t_vanish / pair_weight_bound only need QleT' 0 (Qabs q), and
   Qabs_nonneg is on file for free; the QltT 0 q / QleT' q (10/3) premises of the 2b draft of the
   construction order are eliminated on this carrier, and the table-alignment fine-tuning has been
   accounted for).
   [References] the statement face = the gap premise position of lw0_pi_transport_Wb_K_ht_gap verbatim
   (the GAPASUME gap face); the pi premise corrected form real_const ((Qnum q # Qden q)%Q); the
   Real-layer unpack shape = the real_eq pointwise eps-difference witness form (the S02 L399 shape
   card); the eps split bound follows the (1#4)*eps family recipe inside lw0_pitB_conv_sin_vanish (the
   L8106-8110 on-file precedent); the Qeq carrier-switch turn follows the HE turn of the 2a main piece
   (the double-certificate positions Qabs_wd + Qcompare_comp); division elimination follows the
   transitivity ring split + Qmult_inv_r closure recipe inside lw0_pitB_conv_div_mul_cancel (L7354).
   [Constructivity note] the whole piece carried at Set (QeqT/QltT/real_eq/sigT), zero bare Prop
   branches; the pi premise is consumed only through the compat core at the Real layer (any Q-layer
   sin_Q(q)==0 form is forbidden); Qeq rewriting must not penetrate the QltT/QleT' shells (carrier
   switches always lw0_pi_qeq_ltT_r / Qcompare_comp); zero admitted terminals, zero aborts, zero
   axiomatized shells, zero new argument faces; [anticipated issue #n] placeholders are notes on the
   expected defects of the first verification only, not missing proofs.
   [Build] born-in-place verification first (a standalone file Requiring the main file, judged in one
   shot, then installed into the main file); the installation order = 2a (landed), then 2b, then this
   block (with _ht / the final form with the block); after installation the four gates double-shot + the
   fifth certificate; the insertion anchor (a string anchor, re-measured before landing, line numbers
   forbidden to copy) = after the 2a block-tail PA line
   Print Assumptions lw0_pi_transport_Wb_K_ht_gap. and in the same seam before the head banner of the
   main-statement archive area (the 2b block sits before this block, the dependency order has zero
   forward references). *)

(* ============ 2c-0 the representation-switch micro-piece pair: the sin/cos partial sums at the pinned spelling agree with the bare point ============ *)

(* Top-level rewrite at the Qeq face (the QltT shell untouched; sin_partial/cos_partial evaluate identically on Q-equal terms). *)
Lemma lw0_pitB_pair_pin_sin : forall (P q : Q) (m : nat),
  P == q -> sin_partial m P == sin_partial m q.
Proof.
  intros P q m Hpq. rewrite Hpq. apply Qeq_refl.
Qed.

Lemma lw0_pitB_pair_pin_cos : forall (P q : Q) (m : nat),
  P == q -> cos_partial m P == cos_partial m q.
Proof.
  intros P q m Hpq. rewrite Hpq. apply Qeq_refl.
Qed.

(* ============ 2c-1 the σ truncation tail piece (the Real-layer consumption of the pi premise sin q = 0, giving the Q-level pointwise tail bound) ============ *)

(* Unpacking the Real-layer real_eq pointwise eps-difference witness form (the S02 L399 shape). The
   unpack projection faces: the change table of the m-th term of cauchy_real_sin (real_const P) against
   sin_partial m P, and the zero face of the real_zero projection, are the first-shot verification
   judgment positions [anticipated issue #4]. *)
Lemma lw0_pitB_pair_sin_tail : forall q : Q,
  real_eq (cauchy_real_sin (real_const ((Qnum q # Qden q)%Q))) real_zero ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QltT (Qabs (qpoly_eval (lw0_sin_qp m) q)) eps).
Proof.
  intros q Hsin0 eps Heps.
  assert (Hr : (Qnum q # Qden q)%Q == q) by reflexivity.
  unfold real_eq in Hsin0.
  destruct (Hsin0 eps Heps) as [N HN].  (* [349R repair R1: the premise face of real_eq = QltT (surveyed from the S02 L399 source face); the QltT_to_Qlt down-carrier form has a type mismatch: substitute Heps directly] *)
  (* [Anticipated issue #4: the eps premise type (the Qlt/iff bridge) and the argument order of the
     real_eq expansion are judged by the verification Check; for the iff form split by proj, for the Qlt
     form substitute directly.] *)
  exists N. intros m Hm.
  specialize (HN m Hm).
  apply (lw0_pi_qeq_ltT_r (Qabs (qpoly_eval (lw0_sin_qp m) q))
                          (Qabs (sin_partial m ((Qnum q # Qden q)%Q) - 0%Q)) eps).
  - assert (HE : Qabs (qpoly_eval (lw0_sin_qp m) q)
                 == Qabs (sin_partial m ((Qnum q # Qden q)%Q) - 0%Q)).
    { apply Qabs_wd.
      rewrite (lw0_pitB_pair_pin_sin _ q m Hr).  (* [349R repair R8 (the result of verification two): pin first. In the original order rewrite <- (lw0_sin_qp_eval m q) looks for sin_partial m q while the goal is sin_partial m P (a syntactic position with P ≠ q); Found no subterm was measured; after swapping, the eval elimination reaches the goal; the cos_tail same position is a forward rewrite and has no such defect (the verification-two control)] *)
      rewrite <- (lw0_sin_qp_eval m q).
      symmetry. apply Qplus_0_r. }  (* [349R repair R3: the stdlib 9.1 has no Qminus_0_r by that name (zero hits in the full QArith_base source); x-0 converts to x+0; the main piece @4220 same-type precedent] *)
    exact HE.
  - change (sin_partial m ((Qnum q # Qden q)%Q) - 0%Q)
      with (projT1 (cauchy_real_sin (real_const ((Qnum q # Qden q)%Q))) m
            - projT1 real_zero m).
    (* [Anticipated issue #4: both branches of the change table judged by verification: if the projection
       definition reduces to sin_partial m P / 0 directly, the change passes; otherwise unfold one step
       along the definition face.] *)
    exact HN.
Qed.

(* ============ 2c-2 the γ truncation tail piece (the Real-layer consumption of the pi premise cos q = -1, giving the Q-level pointwise tail bound) ============ *)

(* The σ_m' evaluation bridge = lw0_sin_qp_deriv_eval (eval(deriv(σ_m)) x == cos_partial m x,
   L3974 on file verbatim); the cos value -1 via the zero face of the real_const (-1) projection. *)
Lemma lw0_pitB_pair_cos_tail : forall q : Q,
  real_eq (cauchy_real_cos (real_const ((Qnum q # Qden q)%Q))) (real_const (-1)%Q) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QltT (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) eps).
Proof.
  intros q Hcosm1 eps Heps.
  assert (Hr : (Qnum q # Qden q)%Q == q) by reflexivity.
  unfold real_eq in Hcosm1.
  destruct (Hcosm1 eps Heps) as [N HN].  (* [349R repair R2: as R1] *)
  exists N. intros m Hm.
  specialize (HN m Hm).
  apply (lw0_pi_qeq_ltT_r
           (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
           (Qabs (cos_partial m ((Qnum q # Qden q)%Q) - (-1)%Q)) eps).
  - assert (HE : Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                 == Qabs (cos_partial m ((Qnum q # Qden q)%Q) - (-1)%Q)).
    { apply Qabs_wd.
      rewrite (lw0_sin_qp_deriv_eval m q).
      rewrite (lw0_pitB_pair_pin_cos _ q m Hr).
      ring. }
    exact HE.
  - change (cos_partial m ((Qnum q # Qden q)%Q) - (-1)%Q)
      with (projT1 (cauchy_real_cos (real_const ((Qnum q # Qden q)%Q))) m
            - projT1 (real_const (-1)%Q) m).
    (* [Anticipated issue #4 at the same position: the cos-side projection change table judged by verification.] *)
    exact HN.
Qed.

(* ============ 2c-3 the main piece (the Hgap closer): <f,σ_m>(q) → K' ============ *)

(* The telescope carrier switch (2b-A, a Qeq-face rewrite on the Qabs_wd branch) + the three-branch
   eps trisection bounds:
   X1 := 1 + (|Fq|+|Fdq|), D := 3·X1, eps1 := eps·/D; closing
   |Fq|·eps1 + (|Fdq|·eps1 + eps1) == (1/3)·eps (division elimination along the recipe inside
   lw0_pitB_conv_div_mul_cancel: a transitivity ring split + Qmult_inv_r),
   the tail gate (1/3)·eps < eps (Qmult_lt_compat_r, the monotone direction 0<z gives x<y implies
   x·z<y·z). *)
Lemma lw0_pitB_pair_conv_K : forall (q : Q) (n : nat),
  real_eq real_pi_geom (real_const ((Qnum q # Qden q)%Q)) ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun M : nat => forall m : nat, NatLe M m ->
    QltT (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                            (lw0_sin_qp m) q
                - lw0_K (Qnum q) (Zpos (Qden q)) n)) eps).
Proof.
  intros q n Hpi eps Heps.
  (* The pi endpoint-value pair (supplied directly by the compat core at the pinned point; the 314 segment 0-pose recipe, the pinned spelling in the QMAKEPOS corrected form) *)
  assert (Hsin0 : real_eq (cauchy_real_sin (real_const ((Qnum q # Qden q)%Q)))
                          real_zero).
  { apply (real_eq_trans (cauchy_real_sin (real_const ((Qnum q # Qden q)%Q)))
                         (cauchy_real_sin real_pi_geom) real_zero).
    - apply real_sin_eq_compat. apply real_eq_sym. exact Hpi.
    - exact pi_geom_sin_pi_zero. }
  assert (Hcosm1 : real_eq (cauchy_real_cos (real_const ((Qnum q # Qden q)%Q)))
                           (real_const (-1)%Q)).
  { apply (real_eq_trans (cauchy_real_cos (real_const ((Qnum q # Qden q)%Q)))
                         (cauchy_real_cos real_pi_geom) (real_const (-1)%Q)).
    - apply real_cos_eq_compat. apply real_eq_sym. exact Hpi.
    - exact pi_geom_cos_pi_neg_one. }
  (* The eps trisection baseline: X1 := 1 + (|Fq|+|Fdq|), D := 3·X1, eps1 := eps·/D *)
  pose (Fq := qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n) q).
  pose (Fdq := qpoly_eval
                 (qpoly_deriv (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q n) n)) q).
  pose (X1 := (1 + (Qabs Fq + Qabs Fdq))%Q).
  assert (H1le : Qle 1%Q X1).
  { apply (Qle_trans 1%Q (1 + 0%Q)%Q X1).
    - rewrite Qplus_0_r. apply Qle_refl.
    - unfold X1. apply Qplus_le_compat.
      + apply Qle_refl.
      + apply (Qplus_le_compat 0%Q (Qabs Fq) 0%Q (Qabs Fdq)); apply Qabs_nonneg. }
  (* Qplus_le_compat and Qle_refl establish 1 <= X1. *)
  assert (HX1lt : Qlt 0%Q X1).
  { apply (Qlt_le_trans 0%Q 1%Q X1).
    - apply (QltT_to_Qlt 0%Q 1%Q). unfold QltT. reflexivity.
    - exact H1le. }
  assert (HX1ne : ~ X1 == 0%Q) by (intro Hc; exact (Qlt_not_eq 0%Q X1 HX1lt (Qeq_sym X1 0%Q Hc))).
  assert (HD : QltT 0 (3 * X1)%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply (QltT_to_Qlt 0%Q 3%Q). unfold QltT. reflexivity.
    - exact HX1lt. }
  pose (eps1 := (eps * / (3 * X1))%Q).
  assert (Heps1 : QltT 0 eps1).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - exact (QltT_to_Qlt _ _ Heps).
    - apply Qinv_lt_0_compat. exact (QltT_to_Qlt _ _ HD). }
  (* The three-tail witness takes M := the successor of the max (a NatLe_lift turn, the same type inside the main piece of 2a) *)
  destruct (lw0_pitB_pair_rtail_vanish q n eps1 Heps1) as [Mt HMt].
  destruct (lw0_pitB_pair_cos_tail q Hcosm1 eps1 Heps1) as [Mc HMc].
  destruct (lw0_pitB_pair_sin_tail q Hsin0 eps1 Heps1) as [Ms HMs].
  exists (Datatypes.S (Nat.max Mt (Nat.max Mc Ms))). intros m Hm.
  assert (Hmle : (Datatypes.S (Nat.max Mt (Nat.max Mc Ms)) <= m)%nat) by exact (NatLe_drop (Datatypes.S (Nat.max Mt (Nat.max Mc Ms))) m Hm).
  assert (HmMt : NatLe Mt m) by (apply NatLe_lift; lia).
  assert (HmMc : NatLe Mc m) by (apply NatLe_lift; lia).
  assert (HmMs : NatLe Ms m) by (apply NatLe_lift; lia).
  specialize (HMt m HmMt). specialize (HMc m HmMc). specialize (HMs m HmMs).
  apply (lw0_pi_qeq_ltT_r
           (Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                              (lw0_sin_qp m) q
                  - lw0_K (Qnum q) (Zpos (Qden q)) n))
           (Qabs ((-1)%Q * Fq * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                  + (Fdq * qpoly_eval (lw0_sin_qp m) q
                     + lw0_pitB_pair_rtail q n m))) eps).  (* [349R patch E1 (authorized by the R3 arbitration order): under the R1 sign-fixed form the true identity is pair-K' == -Fq(σ'+1)+Fdqσ+rtail: both boundary terms of the RHS flip sign; the 355-proposed Qabs_opp turn fails at the rtail term (the +rtail inside the brackets flips too), a construction-level survey registered loudly] *)
  - assert (HE : Qabs (lw0_qp_pair (lw0_niven_f q (Zpos (Qden q) # 1)%Q n)
                                   (lw0_sin_qp m) q
                    - lw0_K (Qnum q) (Zpos (Qden q)) n)
                 == Qabs ((-1)%Q * Fq * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                          + (Fdq * qpoly_eval (lw0_sin_qp m) q
                             + lw0_pitB_pair_rtail q n m))).  (* [349R patch E2 (R3): as E1: the HE proof body unchanged (Qabs_wd + the telescope rewrite + ring close under the R1 form)] *)
    { apply Qabs_wd.
      rewrite (lw0_pitB_pair_telescope q n m).
      (* [Anticipated issue #6: table alignment of the 2b-A landing form: when the Qeq setoid instance is
         missing and one falls back to the expanded form, switch to unfold Qeq + a transitivity ring
         split (the zero-rewrite recipe of 328 c3/c4 on file); sign discrepancies with the ± form of the
         2b actual implementation are absorbed at the ring face.] *)
      unfold Fq, Fdq, X1. ring. }
    exact HE.
  - (* The triangle bound confluence: |A+B+C| <= |Fq|·eps1 + (|Fdq|·eps1 + |tail|) < eps *)
    assert (HabsA : Qle (Qabs ((-1)%Q * Fq * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)))
                        (Qabs Fq * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))).
    { (* [349R patch E4a (R3): Habs restated after the (-1) shift; explicit routing avoiding Qmult_assoc (the old HabsB tactic has no x*(y*z) subterm match on the left-associated triple product; a measured must-red position in the staged draft)] *)
      rewrite (Qabs_Qmult ((-1)%Q * Fq)
                (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)).
      rewrite (Qabs_Qmult (-1)%Q Fq).
      change (Qabs (-1)%Q) with 1%Q. rewrite Qmult_1_l.
      apply Qle_refl. }
    assert (HabsB : Qle (Qabs (Fdq * qpoly_eval (lw0_sin_qp m) q))
                        (Qabs Fdq * Qabs (qpoly_eval (lw0_sin_qp m) q))).
    { rewrite Qabs_Qmult. apply Qle_refl. }  (* [349R patch E4b (R3): as E4a: the old HabsA pattern substitution] *)
    assert (Hle : Qle (Qabs ((-1)%Q * Fq * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)
                              + (Fdq * qpoly_eval (lw0_sin_qp m) q
                                  + lw0_pitB_pair_rtail q n m)))  (* [349R patch E3 (R3): as E1] *)
                       (Qabs Fq * eps1
                        + (Qabs Fdq * eps1
                           + Qabs (lw0_pitB_pair_rtail q n m)))).
    { apply (Qle_trans _
               (Qabs ((-1)%Q * Fq * (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))
                + Qabs (Fdq * qpoly_eval (lw0_sin_qp m) q
                        + lw0_pitB_pair_rtail q n m))).
      - apply Qabs_triangle.
      - apply Qplus_le_compat.
        + apply (Qle_trans _
                    (Qabs Fq * Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q))).
          * exact HabsA.
          * (* Commute multiplication to apply Qmult_le_compat_r. *)
            rewrite !(Qmult_comm (Qabs Fq)).
            apply Qmult_le_compat_r.
            -- exact (Qlt_le_weak _ _ (QltT_to_Qlt _ _ HMc)).
            -- apply Qabs_nonneg.
        + apply (Qle_trans _
                    (Qabs (Fdq * qpoly_eval (lw0_sin_qp m) q)
                     + Qabs (lw0_pitB_pair_rtail q n m))).
          * apply Qabs_triangle.
          * apply Qplus_le_compat.
            -- apply (Qle_trans _ (Qabs Fdq * Qabs (qpoly_eval (lw0_sin_qp m) q))).
               ++ exact HabsB.
               ++ rewrite !(Qmult_comm (Qabs Fdq)).  (* [349R repair R5: as R4] *)
                  apply Qmult_le_compat_r.
                  ** exact (Qlt_le_weak _ _ (QltT_to_Qlt _ _ HMs)).
                  ** apply Qabs_nonneg.
            -- apply Qle_refl. }
    assert (Hlt1 : Qlt (Qabs Fq * eps1
                        + (Qabs Fdq * eps1
                           + Qabs (lw0_pitB_pair_rtail q n m)))
                       (Qabs Fq * eps1 + (Qabs Fdq * eps1 + eps1))).
    { apply (proj2 (Qplus_lt_r _ _ _)).  (* [349R repair R6: the stdlib has no Qplus_lt_compat_l/r; split into the two consecutive r forms by proj2 of Qplus_lt_r (the QArith_base L1192 iff), semantically isomorphic] *)
      apply (proj2 (Qplus_lt_r _ _ _)).
      exact (QltT_to_Qlt _ _ HMt). }
    assert (Hsum : Qeq (Qabs Fq * eps1 + (Qabs Fdq * eps1 + eps1))
                       ((1 # 3) * eps)%Q).
    { unfold eps1.
      transitivity (eps * (X1 * Qinv (3 * X1)))%Q.
      - unfold X1. ring.
      - rewrite Qinv_mult_distr.
        transitivity (eps * (Qinv 3%Q * (X1 * Qinv X1)))%Q.
        + unfold X1. ring.
        + rewrite (Qmult_inv_r X1 HX1ne).
          rewrite Qmult_1_r.
          change (Qinv 3%Q) with (1 # 3)%Q.
          ring. }
    (* [Anticipated issue #8: the premise-free form of Qinv_mult_distr of Hsum judged by verification
       (QREWRITE card item 4 records it registered as premise-free; if red, unfold Qdiv and redo along
       the transitivity ring-split recipe inside div_mul_cancel).] *)
    apply Qlt_to_QltT.
    assert (Hlt2 : Qlt ((1 # 3) * eps)%Q eps%Q).
    { assert (Hlt0 : Qlt ((1 # 3) * eps)%Q (1 * eps)%Q).  (* [349R repair R7: with the original 1*eps intermediate the second leg eps<eps is always false (a mathematical defect); the explicit instantiation of Qmult_lt_compat_r proves it directly + the Qmult_1_l bridge (the Qeq rewrite on a Qlt face, L1848 on file)] *)
      { apply (Qmult_lt_compat_r (1 # 3)%Q 1%Q eps).
        - exact (QltT_to_Qlt _ _ Heps).
        - unfold Qlt. reflexivity. }
      rewrite Qmult_1_l in Hlt0. exact Hlt0. }
    apply (Qlt_trans _ (Qabs Fq * eps1 + (Qabs Fdq * eps1 + eps1))).
    + apply (Qle_lt_trans _
               (Qabs Fq * eps1
                + (Qabs Fdq * eps1 + Qabs (lw0_pitB_pair_rtail q n m)))).
      * exact Hle.
      * exact Hlt1.
    + rewrite Hsum. exact Hlt2.
Qed.

(* ============ 2c-4 the one-line `_ht` supply (the prescribed name slot; verbatim §6.1 of the construction order) ============ *)

Lemma lw0_pi_transport_Wb_K_ht : forall (q : Q) (n : nat),
  real_eq real_pi_geom (real_const ((Qnum q # Qden q)%Q)) ->
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m : nat, NatLe N m ->
      QltT (Qabs (altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m
                   - lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)) eps).
Proof.
  intros q n Hpi.
  apply (lw0_pi_transport_Wb_K_ht_gap q n Hpi).
  exact (lw0_pitB_pair_conv_K q n Hpi).
Qed.

(* ============ 2c-5 the three final-form lines (the 321 Part B as is; the pi premise corrected form; the Theorem guard ledger updated with it) ============ *)

Theorem lw0_pi_transport_Wb_K : forall (q : Q) (n : nat)
  (Hc : cauchy (fun m : nat =>
           altsum (lw0_Wb (Zpos (Qden q) # 1)%Q q n) m)),
  real_eq real_pi_geom (real_const ((Qnum q # Qden q)%Q)) ->
  real_eq (lw0_L_of_seq (lw0_Wb (Zpos (Qden q) # 1)%Q q n) Hc)
          (real_const (lw0_K (Qnum q) (Zpos (Qden q)) n / q_fact n)).
Proof.
  intros q n Hc Hpi. apply lw0_pi_transport_Wb_K_tail.
  exact (lw0_pi_transport_Wb_K_ht q n Hpi).
Qed.

(* ============ With-block PA anchor (the seven lines) ============ *)
Print Assumptions lw0_pitB_pair_pin_sin.
Print Assumptions lw0_pitB_pair_pin_cos.
Print Assumptions lw0_pitB_pair_sin_tail.
Print Assumptions lw0_pitB_pair_cos_tail.
Print Assumptions lw0_pitB_pair_conv_K.
Print Assumptions lw0_pi_transport_Wb_K_ht.
Print Assumptions lw0_pi_transport_Wb_K.
Theorem lw0_pi_irrational :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    real_eq real_pi_geom (real_const (a / b)) ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b Hab Hpi.
  (* Card 2 | step 1 premise band [L5633] *)
  destruct (lw0_pi_asm_q_Wband a b Hpi) as [Hq0 Hq103].
  (* Hq0 : QltT 0 (a / b)   Hq103 : QleT' (a / b) (10 # 3) *)
  (* Card 3 | steps 2-4 the index and the interface (the F3 side-effect: the B slot pinned to b', the Hab exit-use chain keeps the premise face) *)
  pose (b' := (Zpos (Qden (a / b)) # 1)%Q).
  assert (Hb'pos : QltT 0 b') by reflexivity.
  (* At the Zpos constructor level: 0 ?= Zpos (Qden (a/b)) * 1 reduces to Lt at the Zpos head (314 §2.2.1) *)
  pose (d0 := lw0_pi_d0_of b').
  pose (Hd0abs := lw0_pi_d0_absorb b' Hb'pos).
  assert (Hd0abs' : QleT' b' (lw0_q_of_nat d0)).
  { exact Hd0abs. }
  pose (n_sel := lw0_n_select (10 * d0) 0).
  pose (Hc' := lw0_pi_chain_L_cauchy b' (a / b) (10 * d0) 0 Hb'pos Hq0 Hq103).
  destruct (lw0_pi_chain_L_bounds b' (a / b) (10 * d0) 0 Hc' Hb'pos Hq0 Hq103)
    as [Hlow Hup].
  (* Card 4 | step 5 the integer witness *)
  destruct (lw0_K_integer (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel) as [z Hz].
  (* Card 5 | step 6 position-1 input: the three lines of the P2 bridge (also verifying the shape: if exact Hpi passes directly, delete the bridge; red point 2 of 314) *)
  assert (Hpitr : real_eq real_pi_geom
                  (real_const (Qnum (a / b) # Qden (a / b)))).
  { apply (real_eq_trans real_pi_geom (real_const (a / b))
                                  (real_const (Qnum (a / b) # Qden (a / b)))).
    - exact Hpi.
    - apply lw0_pitS_const_eq. reflexivity. }
  pose (H2 := lw0_pi_transport_Wb_K (a / b) n_sel Hc' Hpitr).
  pose (Hw0n := lw0_pi_w0n_lt1 b' (a / b) d0 0 Hb'pos
                (lw0_QltT_le (a / b) Hq0) Hq103 Hd0abs').
  (* Rational-side carrier transport for the endpoint functional value. *)
  assert (HeqK : ((lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel)
                  * q_fact n_sel)%Q
                 == lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel).
  { rewrite (Qmult_comm (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel)
                        (q_fact n_sel)).
    apply lw0_pitS_qfact_elim. }
  pose (Qposf := q_fact_pos n_sel).
  (* R3 the lower bound crosses to the Real layer via H2 + R4 the carrier switch (the zero-carrier seam of P1: (1) delta passes directly at the first response, if red then the (2)(3) bridges of P1 of 303) *)
  pose (HlowT := lw0_real_lt_eq_transport_r
                   (lw0_L_of_seq (lw0_Wb b' (a / b) n_sel) Hc')
                   (real_const (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel
                                  / q_fact n_sel)) real_zero H2 Hlow).
  pose (Hqf := lw0_real_lt_const_Qlt 0
                  (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel)
                  HlowT).
  (* R5 lower-bound multiplication order + denominator elimination (the Qcompare_comp template = the gate body) *)
  assert (H0lt : QltT 0 (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel)).
  { pose (Hm0 := lw0_qmult_lt_compat_r 0 (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel) (q_fact n_sel) Hqf Qposf).
    apply Qlt_to_QltT.
    apply QltT_to_Qlt in Hm0.
    rewrite Qmult_0_l in Hm0.
    rewrite HeqK in Hm0.
    exact Hm0. }
  (* R6 the upper bound crosses to the Real layer via H2 + R7 the carrier switch + R8 multiplication order denominator elimination *)
  pose (HupT := lw0_real_lt_eq_transport_l
                  (lw0_L_of_seq (lw0_Wb b' (a / b) n_sel) Hc')
                  (real_const (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel
                                 / q_fact n_sel))
                  (real_const (lw0_Wb b' (a / b) n_sel 0)) H2 Hup).
  pose (Hqf' := lw0_real_lt_const_Qlt
                  (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel)
                  (lw0_Wb b' (a / b) n_sel 0) HupT).
  assert (H1' : QltT (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel)
                   (q_fact n_sel * lw0_Wb b' (a / b) n_sel 0)).
  { apply Qlt_to_QltT.
    pose (Hm1 := lw0_qmult_lt_compat_r
                   (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel)
                   (lw0_Wb b' (a / b) n_sel 0) (q_fact n_sel) Hqf' Qposf).
    assert (Hc1 : (((lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel / q_fact n_sel)
                    * q_fact n_sel) ?= (lw0_Wb b' (a / b) n_sel 0 * q_fact n_sel))%Q
                  = (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel
                     ?= (q_fact n_sel * lw0_Wb b' (a / b) n_sel 0))%Q).
    { exact (Qcompare_comp _ _ HeqK _ _ (Qmult_comm _ _)). }
    apply QltT_to_Qlt in Hm1.
    rewrite HeqK in Hm1.
    rewrite (Qmult_comm (lw0_Wb b' (a / b) n_sel 0) (q_fact n_sel)) in Hm1.
    exact Hm1. }
  (* Merging by Qlt transitivity (H1' + Hw0n) *)
  assert (H1lt : QltT (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel) 1).
  { apply Qlt_to_QltT.
    apply Qlt_trans with (q_fact n_sel * lw0_Wb b' (a / b) n_sel 0).
    - apply QltT_to_Qlt. exact H1'.
    - apply QltT_to_Qlt. exact Hw0n. }
  (* Card 6 | step 7 exit closure: the contradiction gate lw0_pi_contra_gate + the exit lw0_pi_irrational_exit *)
  pose (Hcontra := lw0_pi_contra_gate
                     (lw0_K (Qnum (a / b)) (Zpos (Qden (a / b))) n_sel) z H0lt H1lt Hz).
  exact (lw0_pi_irrational_exit a b Hcontra).
Qed.
Print Assumptions lw0_pi_irrational.
Separate Extraction qpoly_mul qpoly_deriv qpoly_eval
  lw0_fact_lower_growth lw0_pi_bound_dominated_even lw0_pi_bound_dominated_odd
  lw0_Wb_ratio_bound
  lw0_qp_antideriv lw0_qp_ai lw0_qp_pair
  lw0_real_lt_const_Qlt lw0_sin_endpoint_transport
  lw0_cos_endpoint_transport lw0_endpoint_transport lw0_pi_asm_q_bounds
  lw0_pi_mono lw0_pi_mono_eval lw0_pi_qminus_pow lw0_pi_qminus_pow_eval
  lw0_niven_f lw0_niven_f_eval
  lw0_n_select lw0_n_select_ge_b lw0_n_select_dominated
  lw0_n_select_dominated_of_qle lw0_pi_asm_q_bounds_upper_QleT'
  lw0_n_select_fact_lower lw0_real_lt_const_Qlt_inv
  lw0_pi_asm_q_pos lw0_pi_asm_q_Wband
  lw0_n_select_ge_2 lw0_pi_geom_metric_proj
  qpoly_zero qpoly_opp lw0_coef lw0_pred_iter lw0_qtail lw0_mono
  lw0_qminus_pow lw0_niven_f_z lw0_ratio lw0_binom lw0_zsign lw0_z_lo
  lw0_z_hi lw0_int_fact_div lw0_z_lo_integer lw0_z_hi_integer
  qpoly_map lw0_alt lw0_die lw0_F_aux lw0_F lw0_sin_series_real
  lw0_cos_series_real lw0_deriv_iter_nil lw0_deriv_add_eval
  lw0_deriv_iter_cons_add_joint lw0_deriv_iter_add_eval
  lw0_deriv_iter_cons_eval lw0_deriv2_scalar_eval lw0_q_abs_div
  lw0_q_eq_le lw0_q_mult_le_l lw0_qp_ai_abs_bound lw0_pair_abs_bound
  lw0_qsum lw0_K_leg lw0_K lw0_Ktel_seq
  lw0_pi_chain_L_cauchy lw0_pi_chain_L_bounds lw0_pi_contra_gate
  lw0_pi_irrational_exit lw0_pi_irrational
  Powpos lw0_posnat_zeq lw0_zpower_nat_add lw0_zpos_pospow
  lw0_q_pow_qmake lw0_q_pow_m1 lw0_bpa_binom_eq
  lw0_conn_lo lw0_conn_hi
  lw0_real_lt_eq_transport_l lw0_real_lt_eq_transport_r
  lw0_q_pow_add lw0_qfact_split_lower lw0_qmult_lt_compat_r
  lw0_pi_w0_lt1_core.
