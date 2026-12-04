(* ========================================================================= *)
(* Module   : abl_tail_logbridge                                             *)
(* Mission.   Closed-form Real-layer specialization theorems for six         *)
(*            logarithm, reciprocal-order, subtraction-positivity, and       *)
(*            natural-number embedding properties: equivalence compatibility *)
(*            of [log], left inversion [log_inv (exp_neg x) == x], strict    *)
(*            antitonicity of [inv_pos], positivity of [req_minus b a] for   *)
(*            [a < b], strict positivity [0 < log (1 + 1)], and successor    *)
(*            monotonicity [real_of_nat t <= real_of_nat (S t)].             *)
(* Dependencies. Stdlib [Arith.Arith]; [S01_BaseRing], [S02_CauchyComplete], *)
(*            [S04_RealExpLogConv], [S07_RealSetoidExpLog]                   *)
(*            ([real_inv_pos_lt_contra]), [S08_RealMainlineDPO]              *)
(*            ([real_of_nat]), [S13_NLiveAudit] ([real_of_nat_le_mono_aux]), *)
(*            [UpReqAlgebra] ([req_minus]), [G05_LogSmall]                   *)
(*            ([logd_log_compat_real], [logd_log_inv_exp_neg_real],          *)
(*            [logd_log_two_pos_real]).                                      *)
(* References. Constructive real logarithm, reciprocal, and natural-number   *)
(*            embedding identities over [Real]: [G05_LogSmall]               *)
(*            ([logd_log_compat_real], [logd_log_inv_exp_neg_real],          *)
(*            [logd_log_two_pos_real]), [S07_RealSetoidExpLog]               *)
(*            ([real_inv_pos_lt_contra]), [S13_NLiveAudit]                   *)
(*            ([real_of_nat_le_mono_aux]), [UpReqAlgebra] ([req_minus]).     *)
(* Constructivity. Every statement is Set-carried over [req]/[real_eq],      *)
(*            [lt]/[real_lt], and [le]/[real_le]; zero Prop statements and   *)
(*            zero Prop components in Set carriers. All six theorems close   *)
(*            with [Defined] so witnesses remain transparent; zero axioms,   *)
(*            zero admits, zero classical logic, and zero [Qed].             *)
(* Build.     rocq c -native-compiler no -q -Q <library root> ""             *)
(*            abl_tail_logbridge.v                                           *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S04_RealExpLogConv.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S13_NLiveAudit.
Require Import UpReqAlgebra.
Require Import G05_LogSmall.

(* ============================================================ *)
(* Section 1: logarithm equivalence compatibility and inversion *)
(* ============================================================ *)

Theorem tspbl_log_req_compat_real :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

Theorem tspbl_log_inv_exp_neg_real : forall x : Real,
  req (log_inv (exp_neg x) (exp_neg_pos x)) x.
Proof.
  intro x.
  exact (logd_log_inv_exp_neg_real x).
Defined.

(* ============================================================ *)
(* Section 2: strict reciprocal order and strict subtraction    *)
(* ============================================================ *)

Theorem tspbl_inv_pos_lt_compat_real :
  forall a b : Real, forall Ha : lt zero a, forall Hb : lt zero b,
    lt a b -> lt (inv_pos b Hb) (inv_pos a Ha).
Proof.
  intros a b Ha Hb Hab.
  exact (real_inv_pos_lt_contra a b Ha Hb Hab).
Defined.

Theorem tspbl_lt_minus_nonneg_real : forall a b : Real,
  lt a b -> lt zero (req_minus b a).
Proof.
  intros a b Hab. unfold req_minus.
  exact (real_eq_lt_lt real_zero (real_plus a (real_opp a))
           (real_plus b (real_opp a))
           (real_eq_sym (real_plus a (real_opp a)) real_zero
              (real_plus_opp a))
           (real_lt_plus_compat_lt_le a b (real_opp a) (real_opp a) Hab
              (real_le_refl (real_opp a)))).
Defined.

(* ============================================================ *)
(* Section 3: positivity of log 2 and natural-number embedding  *)
(* ============================================================ *)

Theorem tspbl_log_two_pos_real :
  real_lt real_zero
    (real_log (real_plus real_one real_one)
       (real_plus_positive real_one real_one
          real_lt_zero_one real_lt_zero_one)).
Proof.
  exact logd_log_two_pos_real.
Defined.

Theorem tspbl_of_nat_le_succ_real : forall t : nat,
  real_le (real_of_nat t) (real_of_nat (Nat.succ t)).
Proof.
  intro t.
  apply (real_of_nat_le_mono_aux t (Nat.succ t)).
  apply Nat.le_succ_diag_r.
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (all six exported theorems)      *)
(* ============================================================ *)

Print Assumptions tspbl_log_req_compat_real.
Print Assumptions tspbl_log_inv_exp_neg_real.
Print Assumptions tspbl_inv_pos_lt_compat_real.
Print Assumptions tspbl_lt_minus_nonneg_real.
Print Assumptions tspbl_log_two_pos_real.
Print Assumptions tspbl_of_nat_le_succ_real.
