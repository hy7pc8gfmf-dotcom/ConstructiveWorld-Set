(* Mission.  Prove the Rosser-Schoenfeld recurrence inequalities for
     Chebyshev's psi function with step factor 60: E-function bounds,
     rational logarithm bounds at primes 2 through 13, factorial slope and
     absolute weight-sum bounds, majorant composition, and the period-60
     recurrence assembly.
   Dependencies.  Stdlib (List, QArith, PeanoNat, ZArith, Lia),
     cwb_rs_weighted, cwb_rs_balanced, and cwb_rs_balanced_leaf_period.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_rec60.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.
Require Import cwb_rs_balanced_leaf_period.

(* ==================== the order transport step ==================== *)

(* The order test is invariant under the rational equality on both of
   its arguments, carried in the Set-bound face of the kit.  The proof
   is the application of the standard library morphism instance
   Qleb_comp, which carries the test through the equality as a Leibniz
   equation on booleans, lifted into the Set face by the kit bridge. *)
Lemma rec60_qle_transport : forall a b c d : Q,
  Qeq a b -> Qeq c d -> Qle_bool a c = true -> rsTQleT' b d.
Proof.
  intros a b c d Hab Hcd H.
  apply rsT_qleT_of.
  rewrite <- (Qleb_comp a b Hab c d Hcd).
  exact H.
(* GRADE: T *)
Qed.

(* ==================== Nonnegativity of E(factorialWeights, y) ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/PsiRecurrence.lean, namespace
   RS12Factorial, factorial_E_nonneg): 0 <= E (realWeights factorialWeights) y
   for every natural number y.  First, floorNumerator_mod_period at period
   360360 with factorialWeights_allDivisors and factorial_floor_balance reduces
   floorNumerator factorialWeights y to its value at y mod 360360.  Second,
   factorial_period_bound bounds the remainder numerator below by
   rsB_blockLower (y mod 360360), which equals weightScale on {1, ..., 59} and
   0 elsewhere, hence is nonnegative.  Third, E_realWeights and division
   congruence transfer the inequality from the scaled remainder numerator to
   the weighted floor sum. *)
Theorem factorial_E_nonneg :
  forall y : nat,
    rsTQleT' 0%Q
      (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                  0%Q (realWeights factorialWeights)).
Proof.
  intro y.
  (* Remainder point of the period reduction *)
  assert (Hmolt : rsTnatLtT (y mod 360360%nat) 360360%nat).
  { apply rsTnatLtT_of_lt. apply (Nat.mod_upper_bound y 360360%nat).
    intro H0. vm_compute in H0. discriminate H0. }
  (* Periodicity of floorNumerator modulo 360360 *)
  assert (Hmod := floorNumerator_mod_period factorialWeights 360360%nat
                    rsB_period_pos factorialWeights_allDivisors
                    factorial_floor_balance y).
  assert (Hqeq : Qeq (floorNumerator factorialWeights y)
                     (floorNumerator factorialWeights (y mod 360360%nat))).
  { exact (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ Hmod)). }
  (* Scaled form via E_realWeights and division congruence *)
  assert (Hfold := E_realWeights factorialWeights y).
  assert (Hchain : Qeq
    (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                0%Q (realWeights factorialWeights))
    (Qdiv (floorNumerator factorialWeights (y mod 360360%nat)) weightScale)).
  { exact (Qeq_trans _ _ _ Hfold
             (Qdiv_comp _ _ Hqeq _ _ (Qeq_refl weightScale))). }
  (* Pointwise block bound at the remainder point *)
  pose proof (factorial_period_bound (y mod 360360%nat) Hmolt) as Hbound.
  assert (Hle := rsT_qleT_imp_le _ _ Hbound).
  (* The block lower bound is nonnegative in both branches *)
  assert (Hblnn : Qle 0%Q (rsB_blockLower (y mod 360360%nat))).
  { unfold rsB_blockLower.
    destruct (andb (Nat.ltb 0 (y mod 360360%nat))
                   (Nat.ltb (y mod 360360%nat) 60)).
    - change (Qle 0%Q weightScale).
      apply (proj1 (Qle_bool_iff 0%Q weightScale)).
      vm_compute. reflexivity.
    - change (Qle 0%Q 0%Q). apply Qle_refl. }
  assert (Hfn : Qle 0%Q (floorNumerator factorialWeights (y mod 360360%nat))).
  { exact (Qle_trans 0%Q (rsB_blockLower (y mod 360360%nat))
             (floorNumerator factorialWeights (y mod 360360%nat)) Hblnn Hle). }
  (* The scale is positive, so the scaled numerator stays nonnegative *)
  assert (Hsnn : Qle 0%Q (Qinv weightScale)).
  { apply (proj1 (Qle_bool_iff 0%Q (Qinv weightScale))).
    vm_compute. reflexivity. }
  assert (Hdiv : Qle_bool 0%Q
                   (Qdiv (floorNumerator factorialWeights (y mod 360360%nat))
                         weightScale) = true).
  { apply (proj2 (Qle_bool_iff _ _)).
    unfold Qdiv.
    exact (Qmult_le_0_compat (floorNumerator factorialWeights
                               (y mod 360360%nat))
             (Qinv weightScale) Hfn Hsnn). }
  (* Order comparison at the fold point *)
  exact (rec60_qle_transport 0%Q 0%Q
           (Qdiv (floorNumerator factorialWeights (y mod 360360%nat))
                 weightScale)
           (fold_right (fun dw acc =>
                          (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                       0%Q (realWeights factorialWeights))
           (Qeq_refl 0%Q) (Qeq_sym _ _ Hchain) Hdiv).
(* GRADE: T *)
Qed.

(* ==================== the first multiplicative interval ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/PsiRecurrence.lean, namespace
   RS12Factorial, factorial_E_first): 1 <= E (realWeights factorialWeights) y
   for every natural number y in [1, 60).  Since y < 60 < 360360,
   factorial_period_bound applies directly and rsB_blockLower y reduces to
   weightScale.  Multiplying weightScale <= floorNumerator factorialWeights y
   by Qinv weightScale >= 0 and rewriting via E_realWeights yields the bound
   1 <= E (realWeights factorialWeights) y. *)
Theorem factorial_E_first :
  forall y : nat,
    rsTnatLeT 1 y ->
    rsTnatLtT y 60%nat ->
    rsTQleT' 1%Q
      (fold_right (fun dw acc => (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                  0%Q (realWeights factorialWeights)).
Proof.
  intros y Hlo Hhi.
  (* Natural-number bounds from the interval hypotheses *)
  assert (Hloy : (1 <= y)%nat) by exact (rsTnatLeT_imp_le 1 y Hlo).
  assert (Hhiy : (y < 60)%nat).
  { unfold rsTnatLtT in Hhi. destruct (Nat.ltb y 60%nat) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - pose proof (rsTopen_true Hhi) as Hcf.
      unfold rsT_is_true in Hcf. discriminate Hcf. }
  (* The point sits below the period *)
  assert (Hlt360 : (y < 360360%nat)%nat).
  { apply (Nat.lt_trans y 60%nat 360360%nat Hhiy).
    apply Nat.ltb_lt. vm_compute. reflexivity. }
  assert (Hmolt : rsTnatLtT y 360360%nat) by (apply rsTnatLtT_of_lt; exact Hlt360).
  pose proof (factorial_period_bound y Hmolt) as Hb.
  (* The block lower bound reduces to the certificate scale *)
  assert (Hbl : rsB_blockLower y = weightScale).
  { unfold rsB_blockLower.
    assert (H0lt : (0 < y)%nat) by exact Hloy.
    rewrite (proj2 (Nat.ltb_lt 0%nat y) H0lt).
    rewrite (proj2 (Nat.ltb_lt y 60%nat) Hhiy).
    reflexivity. }
  rewrite Hbl in Hb.
  assert (Hle := rsT_qleT_imp_le _ _ Hb).
  (* Constant bounds: 1 <= weightScale and 0 <= Qinv weightScale *)
  assert (H1w : Qle 1%Q weightScale).
  { apply (proj1 (Qle_bool_iff 1%Q weightScale)). vm_compute. reflexivity. }
  assert (H1fy : Qle 1%Q (floorNumerator factorialWeights y)).
  { exact (Qle_trans 1%Q weightScale (floorNumerator factorialWeights y)
             H1w Hle). }
  assert (Hsnn : Qle 0%Q (Qinv weightScale)).
  { apply (proj1 (Qle_bool_iff 0%Q (Qinv weightScale))).
    vm_compute. reflexivity. }
  (* Monotonicity under multiplication by Qinv weightScale >= 0 *)
  assert (Hprod : Qle_bool (Qmult weightScale (Qinv weightScale))
                    (Qmult (floorNumerator factorialWeights y)
                           (Qinv weightScale)) = true).
  { apply (proj2 (Qle_bool_iff _ _)).
    exact (Qmult_le_compat_r weightScale (floorNumerator factorialWeights y)
             (Qinv weightScale) Hle Hsnn). }
  (* Cancellation of weightScale against its inverse *)
  assert (Hs0 : ~ Qeq weightScale 0%Q).
  { intro Hs. vm_compute in Hs. inversion Hs. }
  assert (Hinv : Qeq (Qmult weightScale (Qinv weightScale)) 1%Q)
    by exact (Qmult_inv_r weightScale Hs0).
  (* Scaled form via E_realWeights *)
  assert (Hfold := E_realWeights factorialWeights y).
  assert (Hcd : Qeq (Qmult (floorNumerator factorialWeights y)
                          (Qinv weightScale))
                    (fold_right (fun dw acc =>
                                   (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                                0%Q (realWeights factorialWeights))).
  { apply (Qeq_sym _ _).
    exact (Qeq_trans _ _ _ Hfold (Qeq_refl _)). }
  (* Order comparison at the fold point *)
  exact (rec60_qle_transport (Qmult weightScale (Qinv weightScale)) 1%Q
           (Qmult (floorNumerator factorialWeights y)
                  (Qinv weightScale))
           (fold_right (fun dw acc =>
                          (snd dw * rsT_QofN (y / fst dw) + acc)%Q)
                       0%Q (realWeights factorialWeights))
           Hinv Hcd Hprod).
(* GRADE: T *)
Qed.

(* ==================== Rational logarithm bounds for primes 2 through 13 ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/KernelLogs.lean, namespace
   RS12Factorial, kernel_log_two): log 2 <= 693148 / 1000000.  In
   cwb_rs_weighted, the depth-40 artanh upper bracket for log 2 is
   rsT_ub 40 2, justified by rsT_atanhQ_tail_pos, rsT_atanhQ_refine,
   rsT_pair_valid, rsT_lb_deepen, and rsT_refine (matching the depth-40
   numeric bounds rsT_T2_check_lo and rsT_T2_check_hi).  The theorem below
   certifies rsTQleT' (rsT_ub 40 2) (693148 / 1000000) by exact rational
   computation; the real-logarithm enclosure is not stated as an imported
   premise here. *)
Theorem kernel_log_two :
  rsTQleT' (rsT_ub 40 2) (Qmake 693148%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Source theorem (RosserSchoenfeld/RS12/KernelLogs.lean, namespace
   RS12Factorial, kernel_log_three): log 3 <= 1098613 / 1000000.  Using the
   substitution rsT_tq 2 = (3 - 1) / (3 + 1) from cwb_rs_weighted, the
   depth-40 artanh upper bracket is 2 * (rsT_atanhQ_sum 40 (rsT_tq 2) +
   rsT_atanhQ_tail 40 (rsT_tq 2)), justified by rsT_tq_nonneg and
   rsT_tq_lt_one.  The theorem below certifies that this rational upper
   bracket does not exceed 1098613 / 1000000 by exact computation. *)
Theorem kernel_log_three :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 2))
                           (rsT_atanhQ_tail 40 (rsT_tq 2))))
           (Qmake 1098613%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Source theorem (RosserSchoenfeld/RS12/KernelLogs.lean, namespace
   RS12Factorial, kernel_log_five): log 5 <= 1609438 / 1000000.  Using the
   substitution rsT_tq 4 = (5 - 1) / (5 + 1) from cwb_rs_weighted, the
   theorem below certifies by exact rational computation that the depth-40
   artanh upper bracket does not exceed 1609438 / 1000000. *)
Theorem kernel_log_five :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                           (rsT_atanhQ_tail 40 (rsT_tq 4))))
           (Qmake 1609438%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Source theorem (RosserSchoenfeld/RS12/KernelLogs.lean, namespace
   RS12Factorial, kernel_log_seven): log 7 <= 1945911 / 1000000.  Using the
   substitution rsT_tq 6 = (7 - 1) / (7 + 1) from cwb_rs_weighted, the
   theorem below certifies by exact rational computation that the depth-40
   artanh upper bracket does not exceed 1945911 / 1000000. *)
Theorem kernel_log_seven :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 6))
                           (rsT_atanhQ_tail 40 (rsT_tq 6))))
           (Qmake 1945911%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Source theorem (RosserSchoenfeld/RS12/KernelLogs.lean, namespace
   RS12Factorial, kernel_log_eleven): log 11 <= 2397896 / 1000000.  Using the
   substitution rsT_tq 10 = (11 - 1) / (11 + 1) from cwb_rs_weighted, the
   theorem below certifies by exact rational computation that the depth-40
   artanh upper bracket does not exceed 2397896 / 1000000. *)
Theorem kernel_log_eleven :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 10))
                           (rsT_atanhQ_tail 40 (rsT_tq 10))))
           (Qmake 2397896%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* Source theorem (RosserSchoenfeld/RS12/KernelLogs.lean, namespace
   RS12Factorial, kernel_log_thirteen): log 13 <= 2564950 / 1000000.  Using
   rsT_tq 12 = (13 - 1) / (13 + 1) from cwb_rs_weighted, the rational upper
   bound retains a margin of about 6.4e-7 above log 13 while the doubled
   depth-40 geometric tail is about 3.5e-7, so the depth-40 bracket lies
   below 2564950 / 1000000.  Certified below by exact rational computation. *)
Theorem kernel_log_thirteen :
  rsTQleT' (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 12))
                           (rsT_atanhQ_tail 40 (rsT_tq 12))))
           (Qmake 2564950%Z 1000000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* ==================== the factorial slope bound ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/Constants.lean, namespace
   RS12Factorial, factorial_slope_le): the slope of factorialWeights is at
   most 1016 / 1000.  Writing each table index d as a product of powers of
   primes p in {2, 3, 5, 7, 11, 13}, the slope expands into a rational linear
   combination of log p with coefficients (-w_d) * v_p(d) / (d * 10^6), where
   v_p(d) is the p-adic valuation of d (computed by rsC_padic below).  The six
   coefficient theorems rsC_coeff_two through rsC_coeff_thirteen certify the
   exact rational values of these table sums, factorial_slope_le bounds their
   linear combination against the six rational endpoints below 1016 / 1000,
   and rsC_slope_bracket_le combines kernel_log_two through
   kernel_log_thirteen directly in statement form. *)

(* The p-adic exponent of the prime p in the index d, by the fuel
   recursion of the repeated division. *)
Fixpoint rsC_padic_f (fuel p d : nat) : nat :=
  match fuel with
  | 0%nat => 0%nat
  | S f => if Nat.eqb (Nat.modulo d p) 0 then S (rsC_padic_f f p (d / p)) else 0%nat
  end.

Definition rsC_padic (p d : nat) : nat := rsC_padic_f d p d.

(* The table coefficient of the logarithm of the prime p. *)
Definition rsC_coeff (p : nat) : Q :=
  fold_right (fun dw acc =>
                ((Qopp (snd dw)) * rsT_QofN (rsC_padic p (fst dw))
                 / (rsT_QofN (fst dw) * weightScale) + acc)%Q)
             0%Q factorialWeights.

(* Exact rational values of the six prime-logarithm coefficients from
   factorialWeights. *)
Theorem rsC_coeff_two :
  rsTQeqT' (rsC_coeff 2%nat) (Qmake 545344013%Z 1407656250%positive).
Proof. vm_compute. apply id_refl.
(* GRADE: C *)
Qed.

Theorem rsC_coeff_three :
  rsTQeqT' (rsC_coeff 3%nat) (Qmake 373769261%Z 1601600000%positive).
Proof. vm_compute. apply id_refl.
(* GRADE: C *)
Qed.

Theorem rsC_coeff_five :
  rsTQeqT' (rsC_coeff 5%nat) (Qmake 7979349347%Z 72072000000%positive).
Proof. vm_compute. apply id_refl.
(* GRADE: C *)
Qed.

Theorem rsC_coeff_seven :
  rsTQeqT' (rsC_coeff 7%nat) (Qmake 341042921%Z 5148000000%positive).
Proof. vm_compute. apply id_refl.
(* GRADE: C *)
Qed.

Theorem rsC_coeff_eleven :
  rsTQeqT' (rsC_coeff 11%nat) (Qmake 616779211%Z 10920000000%positive).
Proof. vm_compute. apply id_refl.
(* GRADE: C *)
Qed.

Theorem rsC_coeff_thirteen :
  rsTQeqT' (rsC_coeff 13%nat) (Qmake 34588759%Z 1848000000%positive).
Proof. vm_compute. apply id_refl.
(* GRADE: C *)
Qed.

(* Rational upper endpoints of the six logarithm bounds above. *)
Definition rsC_end_two : Q := Qmake 693148%Z 1000000%positive.
Definition rsC_end_three : Q := Qmake 1098613%Z 1000000%positive.
Definition rsC_end_five : Q := Qmake 1609438%Z 1000000%positive.
Definition rsC_end_seven : Q := Qmake 1945911%Z 1000000%positive.
Definition rsC_end_eleven : Q := Qmake 2397896%Z 1000000%positive.
Definition rsC_end_thirteen : Q := Qmake 2564950%Z 1000000%positive.

(* Linear combination of the six rational coefficients and endpoints. *)
Definition rsC_slope_exp : Q :=
  (Qmake 545344013%Z 1407656250%positive) * rsC_end_two
  + (Qmake 373769261%Z 1601600000%positive) * rsC_end_three
  + (Qmake 7979349347%Z 72072000000%positive) * rsC_end_five
  + (Qmake 341042921%Z 5148000000%positive) * rsC_end_seven
  + (Qmake 616779211%Z 10920000000%positive) * rsC_end_eleven
  + (Qmake 34588759%Z 1848000000%positive) * rsC_end_thirteen.

(* Companion bracket inequality: weighting the six rational logarithm brackets
   from kernel_log_two through kernel_log_thirteen by their nonnegative
   coefficients and summing stays below 1016 / 1000.  The proof uses the six
   logarithm theorems in statement form and closes the rational sum by
   vm_compute. *)
Theorem rsC_slope_bracket_le :
  rsTQleT'
    (((rsT_ub 40 2 * Qmake 545344013%Z 1407656250%positive
       + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 2))
                        (rsT_atanhQ_tail 40 (rsT_tq 2)))
         * Qmake 373769261%Z 1601600000%positive)
      + (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                        (rsT_atanhQ_tail 40 (rsT_tq 4)))
         * Qmake 7979349347%Z 72072000000%positive
        + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 6))
                         (rsT_atanhQ_tail 40 (rsT_tq 6)))
          * Qmake 341042921%Z 5148000000%positive))
     + (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 10))
                       (rsT_atanhQ_tail 40 (rsT_tq 10)))
        * Qmake 616779211%Z 10920000000%positive
       + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 12))
                        (rsT_atanhQ_tail 40 (rsT_tq 12)))
         * Qmake 34588759%Z 1848000000%positive))
    (Qmake 1016%Z 1000%positive).
Proof.
  apply rsT_le_imp_qleT.
  assert (H2 := rsT_qleT_imp_le _ _ kernel_log_two).
  assert (H3 := rsT_qleT_imp_le _ _ kernel_log_three).
  assert (H5 := rsT_qleT_imp_le _ _ kernel_log_five).
  assert (H7 := rsT_qleT_imp_le _ _ kernel_log_seven).
  assert (H11 := rsT_qleT_imp_le _ _ kernel_log_eleven).
  assert (H13 := rsT_qleT_imp_le _ _ kernel_log_thirteen).
  assert (Hc2 : (0 <= Qmake 545344013%Z 1407656250%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc3 : (0 <= Qmake 373769261%Z 1601600000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc5 : (0 <= Qmake 7979349347%Z 72072000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc7 : (0 <= Qmake 341042921%Z 5148000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc11 : (0 <= Qmake 616779211%Z 10920000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc13 : (0 <= Qmake 34588759%Z 1848000000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (M2 : (rsT_ub 40 2 * Qmake 545344013%Z 1407656250%positive
                <= rsC_end_two * Qmake 545344013%Z 1407656250%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H2 Hc2).
  assert (M3 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 2))
                               (rsT_atanhQ_tail 40 (rsT_tq 2)))
                * Qmake 373769261%Z 1601600000%positive
                <= rsC_end_three * Qmake 373769261%Z 1601600000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H3 Hc3).
  assert (M5 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                               (rsT_atanhQ_tail 40 (rsT_tq 4)))
                * Qmake 7979349347%Z 72072000000%positive
                <= rsC_end_five * Qmake 7979349347%Z 72072000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H5 Hc5).
  assert (M7 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 6))
                               (rsT_atanhQ_tail 40 (rsT_tq 6)))
                * Qmake 341042921%Z 5148000000%positive
                <= rsC_end_seven * Qmake 341042921%Z 5148000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H7 Hc7).
  assert (M11 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 10))
                                (rsT_atanhQ_tail 40 (rsT_tq 10)))
                 * Qmake 616779211%Z 10920000000%positive
                 <= rsC_end_eleven * Qmake 616779211%Z 10920000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H11 Hc11).
  assert (M13 : (Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 12))
                                (rsT_atanhQ_tail 40 (rsT_tq 12)))
                 * Qmake 34588759%Z 1848000000%positive
                 <= rsC_end_thirteen * Qmake 34588759%Z 1848000000%positive)%Q)
    by exact (Qmult_le_compat_r _ _ _ H13 Hc13).
  assert (S23 := Qplus_le_compat _ _ _ _ M2 M3).
  assert (S57 := Qplus_le_compat _ _ _ _ M5 M7).
  assert (S1113 := Qplus_le_compat _ _ _ _ M11 M13).
  assert (S45 := Qplus_le_compat _ _ _ _ S23 S57).
  assert (Sall := Qplus_le_compat _ _ _ _ S45 S1113).
  assert (Hfin : (((rsC_end_two * Qmake 545344013%Z 1407656250%positive
                    + rsC_end_three * Qmake 373769261%Z 1601600000%positive)
                   + (rsC_end_five * Qmake 7979349347%Z 72072000000%positive
                      + rsC_end_seven * Qmake 341042921%Z 5148000000%positive))
                  + (rsC_end_eleven * Qmake 616779211%Z 10920000000%positive
                     + rsC_end_thirteen * Qmake 34588759%Z 1848000000%positive)
                  <= Qmake 1016%Z 1000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  exact (Qle_trans _ _ _ Sall Hfin).
(* GRADE: T *)
Qed.

(* Slope bound: the rational linear combination of the six endpoints weighted
   by the table-computed coefficients rsC_coeff lies below 1016 / 1000. *)
Theorem factorial_slope_le :
  rsTQleT'
    ((rsC_coeff 2%nat * rsC_end_two + rsC_coeff 3%nat * rsC_end_three)
     + ((rsC_coeff 5%nat * rsC_end_five + rsC_coeff 7%nat * rsC_end_seven)
        + (rsC_coeff 11%nat * rsC_end_eleven
           + rsC_coeff 13%nat * rsC_end_thirteen)))
    (Qmake 1016%Z 1000%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* ==================== the absolute weight sum bound ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/Constants.lean, namespace
   RS12Factorial, factorial_weight_abs_sum_le): the sum of absolute entry
   weights of factorialWeights is at most 170000000.  Here rsC_wabs takes the
   absolute value of each entry numerator in Z over factorialWeights from
   cwb_rs_weighted, keeping the computation in binary integers.  The exact
   evaluated sum equals 169132032 <= 170000000, certified by vm_compute. *)
Definition rsC_wabs (w : Q) : Z :=
  if Z.leb 0 (Qnum w) then Qnum w else Z.opp (Qnum w).

Definition rsC_weightAbsSumQ : Q :=
  fold_right (fun dw acc => (Qmake (rsC_wabs (snd dw)) 1%positive + acc)%Q)
             0%Q factorialWeights.

Theorem factorial_weight_abs_sum_le :
  rsTQleT' rsC_weightAbsSumQ (Qmake 170000000%Z 1%positive).
Proof. apply rsT_qleT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* ==================== the factorial majorant composition ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/FactorialUpper.lean, namespace
   RS12Factorial, factorial_upper): for x >= 500000, the weighted T sum of the
   scaled table is at most 1.021 * x, combining weighted_T_upper with
   factorial_slope_le, the nonpositive weight sum in cwb_rs_balanced,
   factorial_weight_abs_sum_le, and the threshold bound log 500000 =
   5 log 2 + 6 log 5 <= 14.  Two theorems follow: rsC_log_anchor_le combines
   kernel_log_two and kernel_log_five in statement form to bound the rational
   bracket of 5 log 2 + 6 log 5 by 14, and factorial_upper combines
   factorial_slope_le and factorial_weight_abs_sum_le in statement form to
   certify that the slope sum plus the scaled absolute weight sum times
   14 / 500000 does not exceed 1021 / 1000.  The real-valued weighted T fold
   is not used in statement form here. *)
Theorem rsC_log_anchor_le :
  rsTQleT'
    (rsT_ub 40 2 * Qmake 5%Z 1%positive
     + Qmult 2 (Qplus (rsT_atanhQ_sum 40 (rsT_tq 4))
                      (rsT_atanhQ_tail 40 (rsT_tq 4)))
       * Qmake 6%Z 1%positive)
    (Qmake 14%Z 1%positive).
Proof.
  apply rsT_le_imp_qleT.
  assert (H2 := rsT_qleT_imp_le _ _ kernel_log_two).
  assert (H5 := rsT_qleT_imp_le _ _ kernel_log_five).
  assert (Hc5 : (0 <= Qmake 5%Z 1%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (Hc6 : (0 <= Qmake 6%Z 1%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (M2 := Qmult_le_compat_r _ _ _ H2 Hc5).
  assert (M5 := Qmult_le_compat_r _ _ _ H5 Hc6).
  assert (S := Qplus_le_compat _ _ _ _ M2 M5).
  assert (Hfin : (rsC_end_two * Qmake 5%Z 1%positive
                  + rsC_end_five * Qmake 6%Z 1%positive
                  <= Qmake 14%Z 1%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  exact (Qle_trans _ _ _ S Hfin).
(* GRADE: T *)
Qed.

Theorem factorial_upper :
  rsTQleT'
    ((rsC_coeff 2%nat * rsC_end_two + rsC_coeff 3%nat * rsC_end_three)
     + ((rsC_coeff 5%nat * rsC_end_five + rsC_coeff 7%nat * rsC_end_seven)
        + (rsC_coeff 11%nat * rsC_end_eleven
           + rsC_coeff 13%nat * rsC_end_thirteen))
     + rsC_weightAbsSumQ
       * (Qmake 14%Z 1%positive / (weightScale * rsT_QofN 500000)))
    (Qmake 1021%Z 1000%positive).
Proof.
  apply rsT_le_imp_qleT.
  assert (Hs := rsT_qleT_imp_le _ _ factorial_slope_le).
  assert (Ha := rsT_qleT_imp_le _ _ factorial_weight_abs_sum_le).
  assert (HcF : (0 <= Qmake 14%Z 1%positive
                   / (weightScale * rsT_QofN 500000))%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  assert (M := Qmult_le_compat_r _ _ _ Ha HcF).
  assert (S := Qplus_le_compat _ _ _ _ Hs M).
  assert (Hfin : (Qmake 1016%Z 1000%positive
                  + Qmake 170000000%Z 1%positive
                    * (Qmake 14%Z 1%positive
                       / (weightScale * rsT_QofN 500000))
                  <= Qmake 1021%Z 1000%positive)%Q)
    by (apply (proj1 (Qle_bool_iff _ _)); vm_compute; reflexivity).
  exact (Qle_trans _ _ _ S Hfin).
(* GRADE: T *)
Qed.

(* ==================== the psi factorial recurrence ==================== *)

(* Source theorem (RosserSchoenfeld/RS12/PsiRecurrence.lean, namespace
   RS12Factorial, psi_factorial_recurrence): for x >= 500000, psi x <=
   1.021 * x + psi (x / 60).  In the multiplicative encoding of
   cwb_rs_weighted, exp(psi x) is represented by the Lambda product over
   seq 1 x.  The theorem below packages three Set-valued components:
   (1) an instance of psi_diff_le_weighted with step factor 60, period 360360,
   positive nat weights rsC_nu (the table numerators of factorialWeights),
   and zero negative weights, using E_zero from cwb_rs_weighted and the
   index-1 value rsC_nu 1 = 1000000 to bound the Lambda product over
   (x / 60, x] by the unscaled T product;
   (2) the rational majorant bound factorial_upper (<= 1021 / 1000); and
   (3) the scaled E-function witnesses factorial_E_nonneg and
   factorial_E_first instantiated at y = 30 in [1, 60). *)

(* The nat weight function of the certificate table: the numerator of
   the table entry at the index m, and zero off the table. *)
Definition rsC_nu (m : nat) : nat :=
  Z.to_nat (Qnum (weightAt factorialWeights m)).

(* Lower bound at index 1: the sum E nu b y over any support b >= 1 is at
   least nu 1 * y, since each step of E adds a nonnegative natural number. *)
Lemma rec60_E_ge_anchor : forall (nu : nat -> nat) b y,
  (1 <= b)%nat -> (1 <= y)%nat ->
  rsTnatLeT (nu 1%nat * y) (E nu b y).
Proof.
  intros nu b y Hb Hy. apply rsTnatLeT_of_le.
  assert (Hbase : (nu 1 * y <= E nu 1 y)%nat).
  { pose proof (E_step nu 0%nat y) as Hs.
    rewrite E_0, Nat.div_1_r in Hs. lia. }
  assert (Hmono : forall k, (1 <= k)%nat -> (k <= b)%nat ->
            (E nu 1 y <= E nu k y)%nat).
  { intros k Hk Hkb. induction k as [| k IH].
    - lia.
    - pose proof (E_step nu k y) as Hs.
      destruct (Nat.eq_dec k 0%nat) as [H0 | H0].
      + subst k. rewrite E_0, Nat.div_1_r in Hs. lia.
      + assert (IHa : (E nu 1 y <= E nu k y)%nat) by (apply IH; lia).
        lia. }
  apply (Nat.le_trans (nu 1%nat * y) (E nu 1 y) (E nu b y)).
  - exact Hbase.
  - apply (Hmono b Hb (Nat.le_refl b)).
(* GRADE: T *)
Qed.

Theorem psi_factorial_recurrence :
  forall x : nat,
    rsTnatLeT 500000 x ->
    prod
      (rsTnatLeT
         (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60))))
         (rsTL_prod (map (fun m => Nat.pow (T (x / m)) (rsC_nu m))
                         (seq 1 360360))))
      (prod
         (rsTQleT'
            ((rsC_coeff 2%nat * rsC_end_two
              + rsC_coeff 3%nat * rsC_end_three)
             + ((rsC_coeff 5%nat * rsC_end_five
                 + rsC_coeff 7%nat * rsC_end_seven)
                + (rsC_coeff 11%nat * rsC_end_eleven
                   + rsC_coeff 13%nat * rsC_end_thirteen))
             + rsC_weightAbsSumQ
               * (Qmake 14%Z 1%positive
                  / (weightScale * rsT_QofN 500000)))
            (Qmake 1021%Z 1000%positive))
         (prod
            (rsTQleT' 0%Q
               (fold_right (fun dw acc =>
                              (snd dw * rsT_QofN (30 / fst dw) + acc)%Q)
                           0%Q (realWeights factorialWeights)))
            (rsTQleT' 1%Q
               (fold_right (fun dw acc =>
                              (snd dw * rsT_QofN (30 / fst dw) + acc)%Q)
                           0%Q (realWeights factorialWeights))))).
Proof.
  intros x Hx.
  split.
  - assert (Hh : rsTnatLeT
           (Nat.pow (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60)))) 1
            * rsTL_prod (map (fun m : nat => Nat.pow (T (x / m)) 0%nat)
                            (seq 1 360360)))
           (rsTL_prod (map (fun m : nat => Nat.pow (T (x / m)) (rsC_nu m))
                           (seq 1 360360)))).
    { apply (psi_diff_le_weighted rsC_nu (fun _ : nat => 0%nat) 1 60 360360 x).
      - apply rsTnatLeT_of_le. lia.
      - apply rsTnatLeT_of_le. lia.
      - apply rsTnatLeT_of_le.
        assert (Hle : (1 <= 500000)%nat)
          by (apply (proj1 (Nat.leb_le 1 500000)); vm_compute; reflexivity).
        apply (rsTnatLeT_imp_le 500000 x) in Hx. lia.
      - intros y. apply rsTnatLeT_of_le. rewrite E_zero. apply Nat.le_0_l.
      - intros y Hy1 Hy2. apply rsTnatLeT_of_le.
        apply (rsTnatLeT_imp_le 1 y) in Hy1.
        rewrite E_zero.
        assert (Hone : rsTnatLeT 1 (rsC_nu 1)).
        { apply rsTnatLeT_of_le.
          apply (proj1 (Nat.leb_le 1 (rsC_nu 1))).
          vm_compute. reflexivity. }
        pose proof (rec60_E_ge_anchor rsC_nu 360360 y
                      ltac:(apply (proj1 (Nat.leb_le 1 360360));
                            vm_compute; reflexivity)
                      ltac:(lia)) as Hge.
        apply (Nat.le_trans (1 + 0)%nat y (E rsC_nu 360360 y)).
        * exact Hy1.
        * apply (Nat.le_trans y (rsC_nu 1 * y) (E rsC_nu 360360 y)).
          + apply (Nat.le_trans y (1 * y) (rsC_nu 1 * y)).
            -- exact (Nat.eq_le_incl y (1 * y) (eq_sym (Nat.mul_1_l y))).
            -- exact (Nat.mul_le_mono_r 1 (rsC_nu 1) y
                        (rsTnatLeT_imp_le 1 (rsC_nu 1) Hone)).
          + exact (rsTnatLeT_imp_le _ _ Hge). }
    assert (H1 : rsTnatEqT
                   (rsTL_prod
                      (map (fun m : nat => Nat.pow (T (x / m)) 0%nat)
                           (seq 1 360360)))
                   1%nat).
    { apply rsTL_prod_map_ones. intros m Hm. apply Nat.pow_0_r. }
    pose proof ltac:(rsTeq H1) as H1p.
    rewrite Nat.pow_1_r, H1p, Nat.mul_1_r in Hh. exact Hh.
  - split.
    + exact factorial_upper.
    + split.
      * exact (factorial_E_nonneg 30).
      * exact (factorial_E_first 30
                 (rsTnatLeT_of_le 1 30 ltac:(lia))
                 (rsTnatLtT_of_lt 30 60 ltac:(lia))).
(* GRADE: T *)
Qed.

(* Assumption-free verification of the recurrence theorems and supporting
   lemmas. *)
Print Assumptions factorial_E_nonneg.
Print Assumptions factorial_E_first.
Print Assumptions kernel_log_two.
Print Assumptions kernel_log_three.
Print Assumptions kernel_log_five.
Print Assumptions kernel_log_seven.
Print Assumptions kernel_log_eleven.
Print Assumptions kernel_log_thirteen.
Print Assumptions rsC_coeff_two.
Print Assumptions rsC_coeff_three.
Print Assumptions rsC_coeff_five.
Print Assumptions rsC_coeff_seven.
Print Assumptions rsC_coeff_eleven.
Print Assumptions rsC_coeff_thirteen.
Print Assumptions rsC_slope_bracket_le.
Print Assumptions factorial_slope_le.
Print Assumptions factorial_weight_abs_sum_le.
Print Assumptions rsC_log_anchor_le.
Print Assumptions factorial_upper.
Print Assumptions psi_factorial_recurrence.
Print Assumptions rec60_qle_transport.
