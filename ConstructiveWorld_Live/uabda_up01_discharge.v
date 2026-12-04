(* ========================================================================= *)
(* Module   : uabda_up01_discharge                                          *)
(* Mission. Strict positivity faces of the alignment partition world: (1)   *)
(*            over an abstract ordered ring with states and finite sums,    *)
(*            [Z_align] is positive given a sum-positivity premise          *)
(*            ([uabda_up01_zalign_pos]); (2)-(3) on the one-point           *)
(*            Cauchy-real world the sum [uab_unit_sum] is positive given    *)
(*            pointwise positivity ([uabda_up01_align_sum_pos],             *)
(*            [uabda_up01_fwloop_sum_pos]); (4) the one-point partition is  *)
(*            positive unconditionally ([uabda_up01_zalign_unit_world]).    *)
(* Dependencies. S01_BaseRing ([RealInterfaceEnhanced], [StateSpace],       *)
(*            [SumOver], [Id], interface [lt]), S02_CauchyComplete ([Real], *)
(*            [real_zero], [real_lt]), S05_AlignmentGRPO ([Z_align]), the   *)
(*            landed unit-sum module ([uab_unit_sum]), and the four named   *)
(*            supply theorems of abl_tail_supply_70.                        *)
(* References. abl_tail_supply_70.v ([tsp_up01_Z_align_unit] is the landed  *)
(*            one-point partition carrier), S05_AlignmentGRPO.v             *)
(*            ([Z_align]), S01_BaseRing.v (ring and state interface).       *)
(* Constructivity. Every statement face is Set-carried: interface [lt] is   *)
(*            [R -> R -> Set], [real_lt] is Set-valued, all premises are    *)
(*            Set faces; zero Prop statements, zero embedded Prop           *)
(*            components, zero axioms, zero classical logic; each proof is  *)
(*            an explicit application of a landed theorem, closed with      *)
(*            [Defined] (transparent); no [Qed] closure needed.             *)
(* Build.   rocq c -native-compiler no -q -Q <tree root> ""                *)
(*            uabda_up01_discharge.v                                        *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S05_AlignmentGRPO.
Require Import UpAblT13c_G13.
Require Import abl_tail_supply_70.

(* ============================================================ *)
(* Section 1. Conditional positivity of [Z_align] over an        *)
(*   abstract [RealInterfaceEnhanced], [StateSpace], [SumOver]:  *)
(*   the positivity premise of the partition function is        *)
(*   reduced to a single sum-positivity premise.                *)
(* ============================================================ *)

Section UabdaUp01Align.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.
Local Existing Instance RI_base.

Let R := @R RI.
Let S := @S RI SS.
Let zero := @zero RI.
Let lt := @lt RI.
Let sum_over_S := @sum_over_S RI SS SO.

Variable reward : S -> R.          (* reward function r(s) *)
Variable beta : R.                (* KL regularization temperature, beta > 0 *)
Variable beta_pos : lt zero beta.
Variable pi_ref : S -> R.         (* reference policy *)
Variable pi_ref_pos : forall s : S, lt zero (pi_ref s).
Variable sum_over_S_pos : forall (f : S -> R),
  (forall s : S, lt zero (f s)) -> lt zero (sum_over_S f).

Theorem uabda_up01_zalign_pos :
  lt zero (Z_align reward beta beta_pos pi_ref).
Proof.
  exact (tsp_up01_Z_align_pos_slot reward beta beta_pos pi_ref pi_ref_pos
           sum_over_S_pos).
Defined.

End UabdaUp01Align.

(* ============================================================ *)
(* Section 2. Concrete one-point world on the Cauchy real       *)
(*   carrier [Real]: the one-point sum [uab_unit_sum] is        *)
(*   strictly positive as soon as every value is. Two named     *)
(*   faces of the same obligation (alignment slot and           *)
(*   firewall-loop slot).                                       *)
(* ============================================================ *)

Theorem uabda_up01_align_sum_pos :
  forall (f : unit -> Real),
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (uab_unit_sum f).
Proof.
  intros f H.
  exact (tsp_up01_align_sum_over_S_pos f H).
Defined.

Theorem uabda_up01_fwloop_sum_pos :
  forall (f : unit -> Real),
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (uab_unit_sum f).
Proof.
  intros f H.
  exact (tsp_up01_fwloop_sum_over_S_pos f H).
Defined.

(* ============================================================ *)
(* Section 3. Unconditional positivity of the concrete one-point*)
(*   partition function [tsp_up01_Z_align_unit], with no        *)
(*   premise beyond the temperature and reference-policy        *)
(*   positivity hypotheses.                                     *)
(* ============================================================ *)

Theorem uabda_up01_zalign_unit_world :
  forall (reward : unit -> Real) (beta : Real)
         (beta_pos : real_lt real_zero beta)
         (pi_ref : unit -> Real)
         (pi_ref_pos : forall s : unit, real_lt real_zero (pi_ref s)),
    real_lt real_zero (tsp_up01_Z_align_unit reward beta beta_pos pi_ref).
Proof.
  intros reward beta beta_pos pi_ref pi_ref_pos.
  exact (tsp_up01_Z_align_pos_unit_world reward beta beta_pos pi_ref
           pi_ref_pos).
Defined.

(* ============================================================ *)
(* Section 4. Assumption audit (one line per theorem)           *)
(* ============================================================ *)

Print Assumptions uabda_up01_zalign_pos.
Print Assumptions uabda_up01_align_sum_pos.
Print Assumptions uabda_up01_fwloop_sum_pos.
Print Assumptions uabda_up01_zalign_unit_world.
