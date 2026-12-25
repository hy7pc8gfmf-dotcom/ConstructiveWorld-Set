(* Mission.  Signed Padé [n/n] approximation of the exponential over the
   rationals: the coefficient family pade_coeff, the numerator pade_num, the
   denominator pade_den, coefficient positivity pade_coeff_pos and denominator
   symmetry pade_den_sym, closed with normalization at zero, a tail-collapse
   lemma and full n = 1 numerical instances.
   Dependencies.  S01_BaseRing .. S15_TailFEPUp_dep via the in-file Require declarations,
   plus Stdlib QArith.QArith, Arith.Arith and
   Lia.  Library faces consumed: q_fact, q_pow, sum_upto, sum_upto_ext and
   q_fact_pos (S03); QltT with the bridges QltT_to_Qlt and Qlt_to_QltT, and
   the equality bridges qeqT_imp_qeq and qeq_imp_qeqT (S02);
   Qmult_lt_0_compat, Qinv_lt_0_compat and Qmult_inv_r (Stdlib).
   Constructivity.  Premise-free statements: zero axioms, every proof closed
   with Qed, no classical imports, no checker-weakening commands; positivity
   statements carried by the Set-layer comparator QltT.
   Build.  rocq compile -native-compiler no -q -Q <ConstructiveWorld_Live> ""
   -Q . "" UpReqPadeExp_dep.v  (Rocq 9.3.0, vo magic 60bc generation).
   References.  The domain note under S1: pade_coeff n k carries Padé
   coefficient semantics only under the guard (k <= n)%nat, and consumers of
   pade_coeff must carry and use that guard; the integral remainder form and
   its planned sign and bound statements are registered at the file tail as
   next-tier work. *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp_dep.
From Stdlib Require Import QArith.QArith Arith.Arith Lia.

Section PadeExpQ.

(* ===== S1 definitions ===== *)

(* Padé [n/n] coefficient: (2n−k)!·n! / ((2n)!·k!·(n−k)!), as a Q value.
   Domain: (k <= n)%nat.  The formula contains nat subtraction (2*n−k) and
   (n−k); for k > n the truncated subtraction silently yields a bogus value
   (for instance n = 1, k = 2 gives 1/4), which is why the guard exists. *)
Definition pade_coeff (n k : nat) : Q :=
  q_fact (2 * n - k) * q_fact n /
  (q_fact (2 * n) * (q_fact k * q_fact (n - k))).

(* Padé numerator P_n(x) = Σ_{k=0}^{n} c_{n,k}·x^k.  Since sum_upto m f sums
   f over the indices 0..m−1 (S03), the upper bound here is Datatypes.S n. *)
Definition pade_num (n : nat) (x : Q) : Q :=
  sum_upto (Datatypes.S n) (fun k => pade_coeff n k * q_pow x k).

(* Padé denominator Q_n(x) = Σ_{k=0}^{n} (−1)^k·c_{n,k}·x^k, written in the
   alternating-sum form q_pow (- 1)%Q k (kin to the alternating-sum family in
   the library) rather than the direct (−x)^k form, so that the S3 symmetry
   is a genuine termwise opp lemma instead of a definitional triviality. *)
Definition pade_den (n : nat) (x : Q) : Q :=
  sum_upto (Datatypes.S n) (fun k => q_pow (- 1)%Q k * (pade_coeff n k * q_pow x k)).

(* Parity absorption primitive: (−x)^k == (−1)^k·x^k, the core of the S3
   termwise opp step. *)
Lemma pade_q_pow_opp_sign : forall (x : Q) (k : nat),
  q_pow (- x)%Q k == q_pow (- 1)%Q k * q_pow x k.
Proof.
  intros x k. induction k as [| m IH].
  - simpl. reflexivity.
  - change (q_pow (- x)%Q (Datatypes.S m)) with ((- x) * q_pow (- x)%Q m).
    change (q_pow (- 1)%Q (Datatypes.S m)) with ((- 1) * q_pow (- 1)%Q m).
    change (q_pow x (Datatypes.S m)) with (x * q_pow x m).
    setoid_rewrite IH.
    ring.
Qed.

(* The k = 0 coefficient is one for every n (definition sanity; 0 <= n holds
   for all n, so this lemma needs no domain guard). *)
Lemma pade_coeff_0_one : forall n : nat, pade_coeff n 0%nat == 1%Q.
Proof.
  intro n. unfold pade_coeff.
  assert (H1 : (2 * n - 0 = 2 * n)%nat) by lia.
  assert (H2 : (n - 0 = n)%nat) by lia.
  rewrite H1, H2.
  change (q_fact 0%nat) with 1%Q.
  setoid_rewrite Qmult_1_l.
  unfold Qdiv.
  apply Qmult_inv_r.
  intro Hz.
  assert (Hpos : Qlt 0 (q_fact (2 * n) * q_fact n))
    by (apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos).
  unfold Qeq in Hz. unfold Qlt in Hpos. simpl in Hz, Hpos. lia.
Qed.

(* ===== S2 coefficient positivity family (Set-layer statements over QltT) ===== *)

(* Factorial positivity chain: the numerator is a product of two positive
   factors and the denominator a product of three, so Q division positivity
   reduces to a positive numerator times the inverse of a positive
   denominator (Qmult_lt_0_compat with Qinv_lt_0_compat).  Each q_fact_pos
   step reenters through the bridge QltT_to_Qlt because q_fact_pos is stated
   on the QltT comparator.  The guard (k <= n)%nat is the domain
   declaration. *)
Theorem pade_coeff_pos : forall (n k : nat), (k <= n)%nat -> QltT 0 (pade_coeff n k).
Proof.
  intros n k Hk.
  apply Qlt_to_QltT.
  unfold pade_coeff. unfold Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos.
  - apply Qinv_lt_0_compat. apply Qmult_lt_0_compat.
    + apply QltT_to_Qlt. apply q_fact_pos.
    + apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos.
Qed.

(* ===== S3 symmetry ===== *)

(* Denominator symmetry: Q_n(x) == P_n(−x), proved termwise over the finite
   sum (extensionality via sum_upto_ext plus the parity absorption
   primitive); the bridges qeqT_imp_qeq and qeq_imp_qeqT connect the
   library's boolean QeqT equality form to the setoid == form. *)
Theorem pade_den_sym : forall (n : nat) (x : Q), pade_den n x == pade_num n (- x).
Proof.
  intros n x. unfold pade_den, pade_num.
  apply qeqT_imp_qeq.
  apply sum_upto_ext. intro k. cbv beta.
  apply qeq_imp_qeqT.
  setoid_rewrite (pade_q_pow_opp_sign x k).
  ring.
Qed.

(* ===== S4 extras: normalization at zero and closed instances ===== *)

(* Tail-zero sum: if every positive-index term is zero, the sum collapses to
   its first term (the skeleton of the zero-point value lemmas, by induction
   on the upper bound). *)
Lemma pade_sum_tail_zero : forall (n : nat) (f : nat -> Q),
  (forall k, (0 < k)%nat -> f k == 0) -> sum_upto (Datatypes.S n) f == f 0%nat.
Proof.
  intros n f H. induction n as [| m IH].
  - simpl. apply Qplus_0_l.
  - assert (IH' : sum_upto (Datatypes.S m) f == f 0%nat) by (apply IH; exact H).
    simpl.
    setoid_rewrite IH'.
    assert (Hlt : (0 < Datatypes.S m)%nat) by lia.
    setoid_rewrite (H (Datatypes.S m) Hlt).
    apply Qplus_0_r.
Qed.

(* Numerator normalization at x = 0: P_n(0) == 1; the k = 0 term survives and
   every k >= 1 term is cleared by the factor x^k = 0. *)
Lemma pade_num_0_one : forall n : nat, pade_num n 0%Q == 1%Q.
Proof.
  intro n. unfold pade_num.
  transitivity (pade_coeff n 0%nat * q_pow 0%Q 0%nat).
  - apply pade_sum_tail_zero.
    intro k. destruct k as [| m]; intro Hlt; cbv beta.
    + exfalso. lia.
    + change (q_pow 0%Q (Datatypes.S m)) with (0%Q * q_pow 0%Q m).
      setoid_rewrite (Qmult_0_l (q_pow 0%Q m)).
      apply Qmult_0_r.
  - change (q_pow 0%Q 0%nat) with 1%Q.
    setoid_rewrite (pade_coeff_0_one n).
    ring.
Qed.

(* Denominator normalization at x = 0: Q_n(0) == 1, as above and additionally
   (−1)^0 = 1. *)
Lemma pade_den_0_one : forall n : nat, pade_den n 0%Q == 1%Q.
Proof.
  intro n. unfold pade_den.
  transitivity (q_pow (- 1)%Q 0%nat * (pade_coeff n 0%nat * q_pow 0%Q 0%nat)).
  - apply pade_sum_tail_zero.
    intro k. destruct k as [| m]; intro Hlt; cbv beta.
    + exfalso. lia.
    + change (q_pow 0%Q (Datatypes.S m)) with (0%Q * q_pow 0%Q m).
      setoid_rewrite (Qmult_0_l (q_pow 0%Q m)).
      setoid_rewrite (Qmult_0_r (pade_coeff n (Datatypes.S m))).
      apply Qmult_0_r.
  - change (q_pow (- 1)%Q 0%nat) with 1%Q.
    change (q_pow 0%Q 0%nat) with 1%Q.
    setoid_rewrite (pade_coeff_0_one n).
    ring.
Qed.

(* Full n = 1 instances: P_1(x) = 1 + x/2 and Q_1(x) = 1 − x/2, giving 5/4
   and 3/4 at x = 1/2.  vm_compute closes them, an end-to-end numerical check
   of the coefficient formula, the bounded sum and the alternating sign; a
   definition polluted by the truncation trap or a flipped sign turns this
   instance red. *)
Lemma pade_num_1_half : pade_num 1 (1#2) == (5#4).
Proof. vm_compute. reflexivity. Qed.

Lemma pade_den_1_half : pade_den 1 (1#2) == (3#4).
Proof. vm_compute. reflexivity. Qed.

(* ===== Next-tier work register (symmetric, no ad-hoc constructions) =====
   Four planned statements: pade_error_integral, pade_integral_pos,
   pade_error_sign and pade_error_bound, for the Padé [n/n] remainder
   integral form
     eˣ − P_n(x)/Q_n(x) = (−1)^n · x^{2n+1} / ((2n)!·Q_n(x))
                          · ∫₀¹ tⁿ(1−t)ⁿ e^{tx} dt.
   For x >= 0 the integrand is pointwise positive, so the error sign is
   (−1)^n and an explicit error bound is computable.  This tier stays out of
   scope here because the integral form needs constructive integration
   infrastructure that the library does not carry yet.  Upgrade path:
   1. constructive integration of polynomial-type integrands over [0,1]
      (Q-layer piecewise sums with the Cauchy limit face of S02);
   2. pade_integral_pos: a pointwise positive integrand gives a positive
      integral (monotonicity infrastructure), building on
      pade_q_pow_opp_sign, pade_den_sym and pade_coeff_pos, with Q_n(x) > 0
      for x >= 0 continued from coefficient positivity plus an
      alternating-sum lower estimate;
   3. pade_error_bound: an explicit Q bound of the shape
      |remainder| <= e^B·B^{2n+1}/((2n)!·(2n+1)) for |x| <= B, reusing
      q_fact positivity and the library's geometric decay face
      pow_fact_geom. *)

End PadeExpQ.
