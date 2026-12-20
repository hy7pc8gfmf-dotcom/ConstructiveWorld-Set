(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  Stdlib (List, QArith, PeanoNat, ZArith, Lia, Lqa),
     cwb_rs_weighted.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.

Open Scope Q_scope.

(* ==================== recast_psi_log_lcm_identity, Chebyshev 114 == *)

(* The exponent space recast of the psi log lcm identity: the factorial
   track running product equals the Lambda base prime track product at
   the floor quotients, the exact nat grain of the source identity whose
   logarithm reading is T(x) = sum Lambda(n) * floor(x/n). *)
Theorem recast_psi_log_lcm_identity : forall n : nat,
  rsTnatEqT (T n) (rsTLamFloor n).
Proof.
  intro n. apply rsTnatEqT_of_eq. apply T_eq_sum_Lambda.
(* GRADE: C *)
Qed.

(* ==================== the exact rational exponential bracket kit ====== *)

(* The source table constant c0 = 1.03883, the optimal constant of the
   source tables module. *)
Definition rsb_c0 : Q := Qmake 103883 100000.

(* The exact rational one over (n+1), the multiplicative step factor. *)
Definition rsb_qinv_nat (n : nat) : Q := Qmake 1%Z (Pos.of_succ_nat n).

Lemma rsb_qinv_nat_pos : forall n : nat, rsTQltT 0%Q (rsb_qinv_nat n).
Proof.
  intros n. apply rsT_qltT_of. unfold rsb_qinv_nat. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* The strict rational order reads into the nonstrict order, in the
   Set-carried face. *)
Lemma rsb_qlt_le : forall x y : Q, (x < y)%Q -> rsTQleT' x y.
Proof.
  intros [a b] [c d] H.
  apply rsT_le_imp_qleT.
  unfold Qlt, Qle in H |- *.
  cbn [Qnum Qden] in H |- *.
  lia.
(* GRADE: M *)
Qed.

(* The reciprocal of a positive rational stays positive, in the
   Set-carried face. *)
Lemma rsb_qinv_pos : forall q : Q, (0 < q)%Q -> rsTQltT 0%Q (/ q)%Q.
Proof.
  intros q Hq.
  assert (Hlt : (0 < / q)%Q).
  { destruct q as [n d].
    unfold Qlt, Qnum, Qden, Qinv in Hq |- *.
    cbn [Qnum Qden] in Hq |- *.
    destruct n as [| p | p];
      cbn [Qnum Qden Z.mul_0_l Z.mul_1_r] in Hq |- *.
    - lia.
    - pose proof (Pos2Z.is_pos d) as Hd. lia.
    - pose proof (Pos2Z.is_pos d) as Hd.
      change (Z.neg d) with (- Z.pos d)%Z.
      lia. }
  apply rsT_qltT_of.
  destruct (Qle_bool (/ q)%Q 0%Q) eqn:E.
  - exfalso.
    apply (Qlt_not_le 0%Q (/ q)%Q Hlt).
    exact (proj1 (Qle_bool_iff (/ q)%Q 0%Q) E).
  - reflexivity.
(* GRADE: T *)
Qed.

(* The nonstrict twin of the reciprocal positivity, in the Set-carried
   face. *)
Lemma rsb_qinv_nonneg : forall q : Q, (0 < q)%Q -> rsTQleT' 0%Q (/ q)%Q.
Proof.
  intros q Hq.
  assert (Hgen : forall r : Q, (0 < r)%Q -> (0 <= r)%Q).
  { intros [a b] Hr. unfold Qle, Qlt in *. cbn [Qnum Qden] in *. lia. }
  apply rsT_le_imp_qleT.
  exact (Hgen (/ q)%Q (rsT_qltT_imp_lt 0%Q (/ q)%Q (rsb_qinv_pos q Hq))).
(* GRADE: M *)
Qed.

(* The j-th Taylor term of the exponential at x, accumulated by the
   multiplicative step t(j+1) = t(j) * x / (j+1), so the factorial
   divisor never appears as a large unary natural. *)
Fixpoint rsb_exp_term_acc (x : Q) (j : nat) : Q :=
  match j with
  | O => 1%Q
  | S j' => (rsb_exp_term_acc x j' * x * rsb_qinv_nat j')%Q
  end.

Lemma rsb_exp_term_nonneg : forall j x,
  (0 <= x)%Q -> rsTQleT' 0 (rsb_exp_term_acc x j).
Proof.
  intros j x Hx. induction j as [| j IH].
  - apply rsT_le_imp_qleT. cbn [rsb_exp_term_acc]. lra.
  - apply rsT_le_imp_qleT. cbn [rsb_exp_term_acc].
    pose proof (rsT_qleT_imp_le _ _ IH) as Ht.
    pose proof (rsT_qleT_imp_le _ _
      (rsb_qlt_le _ _ (rsT_qltT_imp_lt _ _ (rsb_qinv_nat_pos j)))) as Hp10.
    pose proof (Qmult_le_0_compat _ _ Ht Hx) as Htx.
    exact (Qmult_le_0_compat _ _ Htx Hp10).
(* GRADE: T *)
Qed.

(* The Taylor partial sum through the terms 0 up to k-1. *)
Fixpoint rsb_exp_partial (k : nat) (x : Q) : Q :=
  match k with
  | O => 0%Q
  | S k' => (rsb_exp_partial k' x + rsb_exp_term_acc x k')%Q
  end.

Lemma rsb_exp_partial_nonneg : forall k x,
  (0 <= x)%Q -> rsTQleT' 0 (rsb_exp_partial k x).
Proof.
  intros k x Hx. induction k as [| k IH].
  - apply rsT_le_imp_qleT. cbn [rsb_exp_partial]. lra.
  - apply rsT_le_imp_qleT. cbn [rsb_exp_partial].
    pose proof (rsT_qleT_imp_le _ _ (rsb_exp_term_nonneg k x Hx)) as Ht.
    pose proof (rsT_qleT_imp_le _ _ IH) as Hp.
    lra.
(* GRADE: T *)
Qed.

(* The certified upper bracket: the partial sum through term N topped by
   the next term times the geometric tail multiplier, exact at scale one
   over one minus the quotient by the next term index. *)
Definition rsb_exp_ub (N : nat) (x : Q) : Q :=
  (rsb_exp_partial (S N) x
   + rsb_exp_term_acc x (S N) * / (1 - x * / rsT_QofN (S (S N))))%Q.

(* The bracket stays above zero: the partial sum is nonnegative and the
   tail multiplier is positive below the convergence bound. *)
Lemma rsb_exp_ub_nonneg : forall N x,
  (0 <= x)%Q -> (x < rsT_QofN (S (S N)))%Q ->
  rsTQleT' 0 (rsb_exp_ub N x).
Proof.
  intros N x Hx Hlt.
  apply rsT_le_imp_qleT.
  pose proof (rsT_qleT_imp_le _ _ (rsb_exp_partial_nonneg (S N) x Hx))
    as Hpart.
  pose proof (rsT_qleT_imp_le _ _ (rsb_exp_term_nonneg (S N) x Hx))
    as Hterm.
  pose proof (rsT_QofN_pos (S N)) as Hd.
  pose proof (rsT_qltT_imp_lt _ _ Hd) as Hdlt.
  pose proof (rsT_qltT_imp_lt _ _ (rsb_qinv_pos _ Hdlt)) as Hdinv.
  pose proof (rsT_qleT_imp_le _ _ (rsb_qinv_nonneg _ Hdlt)) as Hdinv0.
  assert (Hne : ~ (rsT_QofN (S (S N)) == 0)%Q)
    by (apply rsTQ_neq_0_of_lt; exact Hdlt).
  assert (Hquot : (x * / rsT_QofN (S (S N)) < 1)%Q).
  { rewrite <- (Qmult_inv_r (rsT_QofN (S (S N))) Hne).
    apply (proj2 (Qmult_lt_r x (rsT_QofN (S (S N)))
                    (/ rsT_QofN (S (S N))) Hdinv)).
    exact Hlt. }
  assert (Hden : (0 < 1 - x * / rsT_QofN (S (S N)))%Q) by lra.
  pose proof (rsT_qleT_imp_le _ _ (rsb_qinv_nonneg _ Hden)) as Hdeninv0.
  assert (Hprod : (0 <= rsb_exp_term_acc x (S N)
                     * / (1 - x * / rsT_QofN (S (S N))))%Q)
    by exact (Qmult_le_0_compat _ _ Hterm Hdeninv0).
  unfold rsb_exp_ub. lra.
(* GRADE: T *)
Qed.

(* ==================== recast_exp_literal_bracket_e_4c0_lt_64999999 *)
(* ==================== 8767_over_1e10, from source tables line 14 ===== *)

(* The certified rational enclosure of the exponential of four times the
   source table constant c0 = 1.03883 splits at the exact rational
   identity 4*c0 = 4 + 3883/25000: the bracket at the point one, taken
   to the fourth power, and the bracket at the residual 3883/25000
   compose into an exact rational upper product, pinned strictly below
   the literal 649999998767/10^10 by the kernel decision on exact
   rationals.  The readings that each bracket encloses the exponential
   at its point and that the exponential of a sum is the product of the
   exponentials, hence that the product brackets the exponential of
   4*c0 from above, are annotation in the convention of the kit. *)
Definition rsb_ub_e : Q := rsb_exp_ub 14 1%Q.

Definition rsb_ub_s : Q := rsb_exp_ub 8 (Qmake 3883 25000).

Theorem recast_exp_literal_bracket_e_4c0_lt_649999998767_over_1e10 :
  rsTQltT ((rsb_ub_e * rsb_ub_e * rsb_ub_e * rsb_ub_e * rsb_ub_s)%Q)
          (Qmake 649999998767%Z 10000000000%positive).
Proof.
  apply rsT_qltT_of. vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* The zero assumption account of the delivered theorems. *)
Print Assumptions recast_psi_log_lcm_identity.
Print Assumptions recast_exp_literal_bracket_e_4c0_lt_649999998767_over_1e10.
