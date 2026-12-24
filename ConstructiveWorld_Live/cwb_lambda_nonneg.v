(* Mission. Unconditional-consistency closure deliver face (short-name world).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat.

(* Boolean primality by bounded divisor scan: p is prime iff 2 <= p and
   no d in [2..p-1] divides p. Used only as the search predicate of
   prime_pow_base; the face below does not unfold it. *)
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
   Bounded search over p in [2..m+1]; a prime power Nat.pow p k = m with
   k >= 1 has p <= m, so the range covers all cases, and the base of a
   prime power is unique, so the scan order does not matter. *)
Definition prime_pow_base (m : nat) : option nat :=
  find (fun p : nat => andb (is_prime_b p) (pown_dec p m)) (seq 2 m).

(* Von Mangoldt weight at nat grain: the prime base p on the prime power
   p^k, 0 elsewhere. *)
Definition Lambda (m : nat) : nat :=
  match prime_pow_base m with
  | Some p => p
  | None => 0
  end.

(* Every natural is 0 or a successor of a smaller one; induction with the
   two le constructors. *)
Lemma zero_le : forall m : nat, 0 <= m.
Proof.
  induction m as [| m IH].
  - exact (le_n 0).
  - exact (le_S 0 m IH).
Qed.

(* Face: Lambda m is nonnegative for every natural m. Both branches of
   the match return a nat, zero_le gives 0 <= k for every nat k, and ge
   unfolds to the mirrored le, so the face reduces to zero_le. *)
Theorem lambda_nonneg : forall n : nat, Lambda n >= 0.
Proof.
  intro n.
  unfold ge.
  apply zero_le.
Qed.
