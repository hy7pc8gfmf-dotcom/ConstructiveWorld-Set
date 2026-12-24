(* Mission. Psi-chain definition/link face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.

(* ==== Section 1. Set-carried comparison carriers ==== *)

(* Set-carried boolean equality on the naturals, copied from the main
   tree face zzNatEqT (piu_zz_constants.v): truth branch unit, falsehood
   branch Empty_set. An inhabitant of zzNatEqT a b exists exactly when
   a = b, so a face stated over it is carried by Set. *)
Definition zzNatEqT (n m : nat) : Set :=
  match Nat.eqb n m with true => unit | false => Empty_set end.

(* The <= twin, written in the same boolean-carrier pattern. The main
   tree constants file registers no nat order face, so the twin is
   defined in this leaf under the same discipline. *)
Definition zzNatLeT (n m : nat) : Set :=
  match Nat.leb n m with true => unit | false => Empty_set end.

(* ==== Section 2. Prime power search forms ==== *)

(* Boolean primality by bounded divisor scan: p is prime iff 2 <= p and
   no d in [2..p-1] divides p. Used only as the search predicate of
   prime_pow_base; no face below unfolds it. *)
Definition is_prime_b (p : nat) : bool :=
  andb (Nat.leb 2 p)
       (forallb (fun d : nat => negb (Nat.eqb (Nat.modulo p d) 0))
                (seq 2 (Nat.sub p 2))).

(* Decidable test: is m a positive power of p, i.e. m = Nat.pow p k for
   some k >= 1? Bounded search over k in [1..m]; for p >= 2 every exponent
   with Nat.pow p k = m satisfies k <= m, so the range covers all cases. *)
Definition pown_dec (p m : nat) : bool :=
  existsb (fun k : nat => Nat.eqb (Nat.pow p k) m) (seq 1 m).

(* Canonical prime base of m when m is a prime power, None otherwise.
   Bounded search over p in [2..m]; a prime power Nat.pow p k = m with
   k >= 1 has p <= m, so the range covers all cases, and the base of a
   prime power is unique, so the scan order does not matter. *)
Definition prime_pow_base (m : nat) : option nat :=
  find (fun p : nat => andb (is_prime_b p) (pown_dec p m)) (seq 2 m).

(* ==== Section 3. The von Mangoldt weight and the step function ==== *)

(* Von Mangoldt weight at the exponential grain: the prime base p on the
   prime power p^k, the multiplicative unit 1 elsewhere. The real-layer
   reading carries log p on prime powers and 0 elsewhere. *)
Definition Lambda (m : nat) : nat :=
  match prime_pow_base m with
  | Some p => p
  | None => 1
  end.

(* Chebyshev psi as the monotone step function on the naturals: the
   running product of the weights. Each step at S m multiplies in
   Lambda (S m), which is above 1 exactly at prime powers, so psi n
   carries the exponential of the sum of log p over all prime powers
   <= n and is constant between them. *)
Fixpoint psi (n : nat) : nat :=
  match n with
  | O => 1
  | S m => psi m * Lambda (S m)
  end.

(* The explicit running carrier of the weight over [1..n], accumulated
   left to right in the same order as the psi recursion; in this Stdlib
   fold_left takes the function, then the list, then the initial
   accumulator. The real-layer reading of sum_logp n is the sum of
   log p over all prime powers <= n. *)
Definition sum_logp (n : nat) : nat :=
  fold_left Nat.mul (map Lambda (seq 1 n)) 1.

(* ==== Section 4. Faces ==== *)

(* The empty step: psi 0 is the multiplicative unit, the exponential
   carrier of the empty sum of log p. *)
Theorem psi_0 : zzNatEqT (psi 0) 1.
Proof. exact tt. Qed.

(* One step of the explicit sum: splitting seq 1 (S n) at its last
   element is pure list bookkeeping, and fold_left on a singleton list
   reduces by conversion, so no arithmetic lemma is needed here. *)
Theorem sum_logp_S : forall n : nat,
    zzNatEqT (sum_logp (S n)) (sum_logp n * Lambda (S n)).
Proof.
  intro n.
  unfold zzNatEqT, sum_logp.
  rewrite seq_S, map_app, fold_left_app.
  cbn [map fold_left].
  change (1 + n) with (S n).
  rewrite Nat.eqb_refl.
  exact tt.
Qed.

(* The step function coincides with the explicit running carrier. *)
Theorem psi_eq_sumL : forall n : nat, zzNatEqT (psi n) (sum_logp n).
Proof.
  intro n.
  induction n as [| n IH].
  - exact tt.
  - cbn [psi].
    assert (Hstep : sum_logp (S n) = sum_logp n * Lambda (S n)).
    { pose proof (sum_logp_S n) as Hs.
      unfold zzNatEqT in Hs.
      destruct (Nat.eqb (sum_logp (S n)) (sum_logp n * Lambda (S n)))
        eqn:E.
      + apply Nat.eqb_eq in E.
        exact E.
      + destruct Hs. }
    assert (Heq : psi n = sum_logp n).
    { unfold zzNatEqT in IH.
      destruct (Nat.eqb (psi n) (sum_logp n)) eqn:E.
      + apply Nat.eqb_eq in E.
        exact E.
      + destruct IH. }
    unfold zzNatEqT.
    rewrite Heq, Hstep, Nat.eqb_refl.
    exact tt.
Qed.

(* Face theorem: psi n equals the explicit running carrier of the von
   Mangoldt weight over [1..n], displayed with the weight inlined, so
   the carrier of each prime power is its prime base: psi n is the
   product of the prime bases of all prime powers <= n, whose logarithm
   is the sum of log p over all prime powers <= n. The statement is
   carried by Set through zzNatEqT. *)
Theorem psi_eq_sum_logp :
  forall n : nat,
    zzNatEqT (psi n)
      (fold_left Nat.mul
         (map (fun m : nat =>
                 match prime_pow_base m with
                 | Some p => p
                 | None => 1
                 end) (seq 1 n)) 1).
Proof.
  intro n.
  exact (psi_eq_sumL n).
Qed.

(* The weight is above the multiplicative unit: on a prime power it is
   a prime base p drawn by the bounded scan from [2..m], hence at least
   2; off prime powers it is 1. *)
Theorem Lambda_ge_one : forall m : nat, zzNatLeT 1 (Lambda m).
Proof.
  intro m.
  unfold zzNatLeT, Lambda.
  destruct (prime_pow_base m) as [p | ] eqn:E.
  - unfold prime_pow_base in E.
    apply find_some in E.
    destruct E as [Hin _].
    apply in_seq in Hin.
    destruct Hin as [Hlo _].
    assert (H1 : 1 <= p) by lia.
    rewrite (proj2 (Nat.leb_le 1 p) H1).
    exact tt.
  - exact tt.
Qed.

(* One step of psi never decreases it: the step multiplies by a weight
   of at least 1. *)
Theorem psi_step_le : forall n : nat, zzNatLeT (psi n) (psi (S n)).
Proof.
  intro n.
  assert (HL : 1 <= Lambda (S n)).
  { pose proof (Lambda_ge_one (S n)) as Hs.
    unfold zzNatLeT in Hs.
    destruct (Nat.leb 1 (Lambda (S n))) eqn:E.
    + apply Nat.leb_le in E.
      exact E.
    + destruct Hs. }
  unfold zzNatLeT.
  cbn [psi].
  assert (Hle : psi n <= psi n * Lambda (S n)).
  { apply (Nat.le_trans (psi n) (psi n * 1)).
    - rewrite Nat.mul_1_r.
      lia.
    - apply Nat.mul_le_mono_l.
      exact HL. }
  rewrite (proj2 (Nat.leb_le (psi n) (psi n * Lambda (S n))) Hle).
  exact tt.
Qed.

(* psi is monotone on the naturals; the order hypotheses travel in the
   Set-carried form zzNatLeT, so no Prop face is stated. *)
Theorem psi_mono : forall m n : nat, zzNatLeT m n -> zzNatLeT (psi m) (psi n).
Proof.
  intros m n H.
  assert (Hmn : m <= n).
  { unfold zzNatLeT in H.
    destruct (Nat.leb m n) eqn:E.
    + apply Nat.leb_le in E.
      exact E.
    + destruct H. }
  (* The monotonicity induction runs on the Prop order inside this
     proof, which stays within Prop; the exported face is Set-carried. *)
  assert (Hmono : forall a b : nat, a <= b -> psi a <= psi b).
  { intros a b Hab.
    induction Hab as [| b' Hab' IHb].
    - lia.
    - assert (Hstep : psi b' <= psi (S b')).
      { pose proof (psi_step_le b') as Hs.
        unfold zzNatLeT in Hs.
        destruct (Nat.leb (psi b') (psi (S b'))) eqn:Es.
        + apply Nat.leb_le in Es.
          exact Es.
        + destruct Hs. }
      exact (Nat.le_trans (psi a) (psi b') (psi (S b')) IHb Hstep). }
  unfold zzNatLeT.
  rewrite (proj2 (Nat.leb_le (psi m) (psi n)) (Hmono m n Hmn)).
  exact tt.
Qed.
