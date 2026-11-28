(* ========================================================================= *)
(* Module   : UpReqKLSTangent                                               *)
(* Mission. The strict-tangent block of relative entropy on the Set faces:  *)
(*    the four-term bound 1 - t + t^2/2 - t^3/6 <= exp_partial_n(-t) on     *)
(*    0<=t<=1, n>=3 (decidable QleT' face); strict tangents 1+w<e^w (w<0)   *)
(*    and log x<x-1 on either side of 1; the tangent-point discharge        *)
(*    (log u=u-1 -> u=1); the Gibbs equality theorem on {true;false} with   *)
(*    the discharge injected unconditionally; two KL strict-positivity      *)
(*    theorems (non-constant energy; one-sided p<=q).                       *)
(* Dependencies. S02_CauchyComplete (Real and the real_lt/real_le/real_eq  *)
(*    Set faces, QleT'/Qle bridges, real_lt_irrefl, real_eq_refl),          *)
(*    S03_QExp (exp_partial, cauchy_real_exp), S07_RealSetoidExpLog         *)
(*    (real_log, real_weak_trich, RealSetoid.real_lt_compat),               *)
(*    S08_RealMainlineDPO (real_list_sum, real_kl_term), G07_KLWall (the    *)
(*    klst provider lemmas), G08_Gibbs (gibbe2_gibbs_equality_bool);        *)
(*    Stdlib QArith/List.                                                   *)
(* References. G07_KLWall :2360/:2382/:182/:2683/:502/:2786; G08_Gibbs      *)
(*    :1543.                                                                *)
(* Constructivity. All conclusion faces are Set-carried (QleT' at the Q     *)
(*    station; real_lt/real_le/real_eq are S02 :513/:582/:586 witness-      *)
(*    valued Set faces), so every conclusion extracts. Premise slots keep   *)
(*    the provider interfaces: the two KL disjunction premises use the      *)
(*    Set-level sum Or (S01 :47, A + B) exactly as G07 :2786 states it,     *)
(*    and real_le's Or face is S02 :586's own carrier form; no Prop is      *)
(*    nested into any Set carrier here. Proof bodies use constructive       *)
(*    steps only; every proof closes with Defined, so no Qed justification  *)
(*    is owed. Zero axioms, zero admits, zero classical imports.            *)
(* Build. coqc -native-compiler no -q -Q <development root> "" UpReqKLSTangent.v *)
(* ========================================================================= *)
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import List.
Import ListNotations.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import G07_KLWall.
Require Import G08_Gibbs.

(* ============================================================ *)
(* Part A: Q-layer four-term alternating partial-sum lower bound        *)
(* ============================================================ *)

(* 1 - t + t^2/2 - t^3/6 <= exp_partial_n(-t) for all 0 <= t <= 1 and   *)
(* n >= 3, stated and concluded on the decidable Qle_bool face.         *)
Lemma t1_ep_four_terms : forall (m : nat) (t : Q),
  QleT' 0 t -> QleT' t 1 ->
  QleT' (1 - t + t * t * (1#2) - t * t * t * (1#6))
        (exp_partial (Datatypes.S (Datatypes.S (Datatypes.S m))) (- t)).
Proof.
  intros m t Ht0 Ht1.
  exact (klst_ep_four_terms m t (QleT'_to_Qle _ _ Ht0) (QleT'_to_Qle _ _ Ht1)).
Defined.

(* Strict exponential tangent on the Real carrier: w < 0 gives 1+w < e^w. *)
Lemma t1_exp_tangent_neg : forall w : Real,
  real_lt w real_zero ->
  real_lt (real_plus real_one w) (cauchy_real_exp w).
Proof.
  exact klst_exp_tangent_neg.
Defined.

(* ============================================================ *)
(* Part B: the tangent point is one                                     *)
(* ============================================================ *)

(* If log u = u - 1 then u = 1: the lower-side tangent gives            *)
(* log u < u - 1 for u < 1 and the upper-side one for u > 1, and either *)
(* contradicts the assumed equality by irreflexivity of <.              *)
Lemma t1_log_eq_linear_inject : forall (u : Real) (Hu : real_lt real_zero u),
  real_eq (real_log u Hu) (real_plus u (real_opp real_one)) ->
  real_eq u real_one.
Proof.
  intros u Hu Heq.
  apply (real_weak_trich u real_one).
  - intro Hlt.
    assert (Htan : real_lt (real_log u Hu) (real_plus u (real_opp real_one)))
      by exact (klst_log_tangent_neg u Hu Hlt).
    exact (real_lt_irrefl (real_plus u (real_opp real_one))
             (RealSetoid.real_lt_compat (real_log u Hu)
                             (real_plus u (real_opp real_one))
                             (real_plus u (real_opp real_one))
                             (real_plus u (real_opp real_one))
                             Heq
                             (real_eq_refl (real_plus u (real_opp real_one)))
                             Htan)).
  - intro Hlt.
    assert (Htan : real_lt (real_log u Hu) (real_plus u (real_opp real_one)))
      by exact (klst_log_tangent_pos u Hu Hlt).
    exact (real_lt_irrefl (real_plus u (real_opp real_one))
             (RealSetoid.real_lt_compat (real_log u Hu)
                             (real_plus u (real_opp real_one))
                             (real_plus u (real_opp real_one))
                             (real_plus u (real_opp real_one))
                             Heq
                             (real_eq_refl (real_plus u (real_opp real_one)))
                             Htan)).
Defined.

(* ============================================================ *)
(* Part C: the Gibbs equality theorem, injection premise discharged     *)
(* ============================================================ *)

Theorem t1_gibbe2_gibbs_equality_bool :
  forall (p q : bool -> Real)
    (Hp : forall s : bool, real_lt real_zero (p s))
    (Hq : forall s : bool, real_lt real_zero (q s))
    (Hnp : real_eq (real_list_sum bool p [true; false]) real_one)
    (Hnq : real_eq (real_list_sum bool q [true; false]) real_one),
  real_eq (real_list_sum bool
             (fun s : bool => real_kl_term (p s) (q s) (Hp s) (Hq s))
             [true; false])
          real_zero ->
  forall s : bool, real_eq (p s) (q s).
Proof.
  intros p q Hp Hq Hnp Hnq Hkl s.
  exact (gibbe2_gibbs_equality_bool p q Hp Hq Hnp Hnq Hkl
           t1_log_eq_linear_inject s).
Defined.

(* ============================================================ *)
(* Part D: non-constant energy implies a strictly positive KL sum       *)
(* ============================================================ *)

Theorem t1_kl_energy_nonconst : forall (X : Type) (l1 : list X) (s0 : X)
  (l2 : list X) (p q : X -> Real)
  (Hp : forall s : X, real_lt real_zero (p s))
  (Hq : forall s : X, real_lt real_zero (q s))
  (Hpq : forall s : X, Or (real_le (p s) (q s)) (real_le (q s) (p s)))
  (Hnormp : real_eq (real_list_sum X p (l1 ++ s0 :: l2)) real_one)
  (Hnormq : real_eq (real_list_sum X q (l1 ++ s0 :: l2)) real_one)
  (Hdiv : Or (real_lt (p s0) (q s0)) (real_lt (q s0) (p s0))),
  real_lt real_zero
    (real_list_sum X (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
       (l1 ++ s0 :: l2)).
Proof.
  intros X l1 s0 l2 p q Hp Hq Hpq Hnormp Hnormq Hdiv.
  exact (klst_kl_energy_nonconst X l1 s0 l2 p q Hp Hq Hpq Hnormp Hnormq Hdiv).
Defined.

(* ============================================================ *)
(* Part E: one-sided p <= q form of the same strictness                 *)
(* ============================================================ *)

Theorem t1_kl_sum_strict_from_le : forall (X : Type) (l1 : list X) (s0 : X)
  (l2 : list X) (p q : X -> Real)
  (Hp : forall s : X, real_lt real_zero (p s))
  (Hq : forall s : X, real_lt real_zero (q s))
  (Hpq : forall s : X, real_le (p s) (q s))
  (Hnormp : real_eq (real_list_sum X p (l1 ++ s0 :: l2)) real_one)
  (Hnormq : real_eq (real_list_sum X q (l1 ++ s0 :: l2)) real_one)
  (Hdiv : real_lt (p s0) (q s0)),
  real_lt real_zero
    (real_list_sum X (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
       (l1 ++ s0 :: l2)).
Proof.
  intros X l1 s0 l2 p q Hp Hq Hpq Hnormp Hnormq Hdiv.
  exact (klst_kl_sum_strict X l1 s0 l2 p q Hp Hq Hpq Hnormp Hnormq Hdiv).
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per theorem above            *)
(* ============================================================ *)

Print Assumptions t1_ep_four_terms.
Print Assumptions t1_exp_tangent_neg.
Print Assumptions t1_log_eq_linear_inject.
Print Assumptions t1_gibbe2_gibbs_equality_bool.
Print Assumptions t1_kl_energy_nonconst.
Print Assumptions t1_kl_sum_strict_from_le.
