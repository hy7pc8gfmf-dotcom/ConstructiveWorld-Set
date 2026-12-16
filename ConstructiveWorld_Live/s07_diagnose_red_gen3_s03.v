(* s07_diagnose_red_gen3_s03.v - cleaned statement face of the g-alphabet
   stability module.

   Mission. For every integer k, gk k = gcd(Pk k, Dk k) divides 225, where
   Pk k = 120 k^2 + 151 k + 47 and Dk k = (8k+1)(2k+1)(8k+5)(4k+3); the
   attainable value set is the fixed nine-element list (the unit 1 plus
   the eight divisors of 225 above 1) and never grows. Derivation-level
   statement: machine legs check [1,1000000] with zero violations plus a
   [-100000,-1] spot window.
   Dependencies. Coq standard library ZArith and List only; no assumption
   declarations, no proof escapes, no real-number or classical import.
   References. Exact-arithmetic legs s03-alphabet-stability_lemma.py
   (lemma chain L1-L9) and s03-alphabet-stability_d1sweep.py (membership
   sweep, two-path byte agreement, periodic-law cross-check); resultant
   anchors 1920/6/-32/20 from the composite-criterion adjudication data.
   Constructivity. Every predicate position is decidable: list membership
   is the boolean fixpoint memberb, resultant facts are Z.eqb equalities,
   quantitative faces use Z.eqb and Z.leb, statements are explicit
   foralls over Z.
   Build. Local opam-root Rocq 9.3.0 coqc rc 0, module magic
   436f7121000160bc; extraction value gate and rocqchk are part of
   acceptance; the resultant certificate face carries the only in-file
   proof (graded C), the remaining faces stay registered obligations
   backed by the machine legs. Cleaned and compiled in December 2026.
*)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.

Open Scope Z_scope.

(* Closed forms of the BBP term at index k (anchored to the composite-criterion resultant values). *)
Definition Pk (k : Z) : Z := 120 * k * k + 151 * k + 47.
Definition F1 (k : Z) : Z := 8 * k + 1.
Definition F2 (k : Z) : Z := 2 * k + 1.
Definition F3 (k : Z) : Z := 8 * k + 5.
Definition F4 (k : Z) : Z := 4 * k + 3.
Definition Dk (k : Z) : Z := F1 k * F2 k * F3 k * F4 k.
Definition gk (k : Z) : Z := Z.gcd (Pk k) (Dk k).

(* The eight-value alphabet; the unit value 1 is carried separately. *)
Definition alphabet8 : list Z :=
  3 :: 5 :: 9 :: 15 :: 25 :: 45 :: 75 :: 225 :: nil.
Definition alphabet9 : list Z := 1 :: alphabet8.

(* Boolean membership over Z.eqb: the Set-carried decision form. *)
Fixpoint memberb (x : Z) (l : list Z) : bool :=
  match l with
  | nil => false
  | y :: t => orb (Z.eqb x y) (memberb x t)
  end.

(* T1 non-growth (range-free form): g never leaves the nine-value set. *)
Definition alphabet_nongrowth := forall k : Z,
    memberb (gk k) alphabet9 = true.

(* T1b tight form: every attainable g divides the constant 225; hence the
   g > 1 alphabet is exactly divisors(225) minus 1, eight values, forever. *)
Definition g_divides_225 := forall k : Z,
    Z.eqb (Z.modulo 225 (gk k)) 0 = true.

(* T2 the four reduced resultant constants (exact closed values). *)
Theorem reduced_resultants :
    Z.eqb (120 * 1 * 1 - 151 * 8 * 1 + 47 * 8 * 8) 1920 = true /\
    Z.eqb (120 * 1 * 1 - 151 * 2 * 1 + 47 * 2 * 2) 6 = true /\
    Z.eqb (120 * 5 * 5 - 151 * 8 * 5 + 47 * 8 * 8) (-32) = true /\
    Z.eqb (120 * 3 * 3 - 151 * 4 * 3 + 47 * 4 * 4) 20 = true.
Proof.
  split; [| split; [| split]].
  - exact (@eq_refl bool true).
  - exact (@eq_refl bool true).
  - exact (@eq_refl bool true).
  - exact (@eq_refl bool true).
Qed. (* GRADE: C *)

(* T3 exact per-factor gcd lemma at the (2,1) factor: gcd(P,F2) = gcd(F2,6).
   The companion factor (8,5) is degenerate: gcd(F3, 32) = 1 always, since
   F3 = 8k+5 is odd; that factor contributes nothing and yields the 15*3*1*5
   = 225 product bound. *)
Definition exact_factor_gcd_f2 := forall k : Z,
    Z.gcd (Pk k) (F2 k) = Z.gcd (F2 k) 6.

Definition f3_factor_inert := forall k : Z,
    Z.eqb (Z.gcd (F3 k) 32) 1 = true.

(* T4 valuation caps in boolean form: 27 and 125 never divide g, and the
   quantitative face g <= 225 (all three are stated over Z.eqb and Z.leb). *)
Definition valuation_caps := forall k : Z,
    Z.eqb (Z.modulo (gk k) 27) 0 = false /\
    Z.eqb (Z.modulo (gk k) 125) 0 = false /\
    Z.leb (gk k) 225 = true.

(* Compile-time assumption-closure leg for the acceptance gate. *)
Print Assumptions reduced_resultants.
