(* ========================================================================= *)
(* Module   : uabda_up01_discharge                                           *)
(* Mission. Discharge three interface assumptions of the AlignIdWorld        *)
(*   section of Arch_Up_01 against the supplied theorems of                  *)
(*   abl_tail_supply_70: positivity of Z_align is closed from pi_ref         *)
(*   positivity plus sum_over_S positivity, so the assumption face at        *)
(*   line 478 drops from two premises to one; the two sum_over_S             *)
(*   positivity slots of lines 481-482 and 786-787 are closed pointwise      *)
(*   on the single-state world; the bare positivity premise of               *)
(*   UpDpoSensMain at lines 1867-1868 stays an open premise, since no        *)
(*   closed form is available to unfold.                                     *)
(* Dependencies. S01_BaseRing, S05_AlignmentGRPO, abl_tail_supply_70,        *)
(*   plus the alignment auxiliary library the supply module builds on        *)
(*   (all read-only, already compiled for Rocq 9.3.0).                       *)
(* References. Arch_Up_01.v lines 478, 481-482, 786-787, 1867-1868;          *)
(*   abl_tail_supply_70: tsp_up01_Z_align_pos_slot,                          *)
(*   tsp_up01_align_sum_over_S_pos, tsp_up01_fwloop_sum_over_S_pos,          *)
(*   tsp_up01_Z_align_pos_unit_world.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <vo pool> "" -Q <rolling vo> ""   *)
(*   -Q <build dir> "" uabda_up01_discharge.v                                *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S05_AlignmentGRPO.
Require Import UpAblT13c_G13.
Require Import abl_tail_supply_70.

(* Section 1. AlignIdWorld section environment, in the same order and
   shape as Arch_Up_01.v lines 455-482. Positivity of Z_align follows
   from positivity of pi_ref plus positivity of sum_over_S, so the
   assumption face drops from two premises to one. Both order
   predicates below are Set valued: lt is the RealInterfaceEnhanced
   projection of type R -> R -> Set. *)

Section UabdaUp01Align.

Context {RI : RealInterfaceEnhanced}.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.
Local Existing Instance RI_base.

Let R := @R RI.
Let S := @S RI SS.
Let zero := @zero RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let opp := @opp RI.
Let inv_pos := @inv_pos RI.
Let lt := @lt RI.
Let sum_over_S := @sum_over_S RI SS SO.

Variable reward : S -> R.
Variable beta : R.
Variable beta_pos : lt zero beta.
Variable pi_ref : S -> R.
Variable pi_ref_pos : forall s : S, lt zero (pi_ref s).
Variable sum_over_S_pos : forall (f : S -> R),
  (forall s : S, lt zero (f s)) -> lt zero (sum_over_S f).

(* Discharged form of line 478: the statement face no longer carries
   the Z_align_pos premise. *)
Theorem uabda_up01_zalign_pos :
  lt zero (Z_align reward beta beta_pos pi_ref).
Proof.
  exact (tsp_up01_Z_align_pos_slot reward beta beta_pos pi_ref pi_ref_pos
           sum_over_S_pos).
Defined.

End UabdaUp01Align.

(* Section 2. Pointwise reading of lines 481-482 in the single-state
   world. The abstract SumOver class carries no strict positivity
   field, so a general statement keeps its premise; on the
   single-state world the closed supplied form applies, and the match
   below is verbatim. The carrier here is the Cauchy complete real
   module of the Set tree; uab_unit_sum evaluates the sum as the
   single point lookup f tt. *)

Theorem uabda_up01_align_sum_pos :
  forall (f : unit -> S02_CauchyComplete.Real),
    (forall s : unit,
       S02_CauchyComplete.real_lt S02_CauchyComplete.real_zero (f s)) ->
    S02_CauchyComplete.real_lt S02_CauchyComplete.real_zero (uab_unit_sum f).
Proof.
  intros f H.
  exact (tsp_up01_align_sum_over_S_pos f H).
Defined.

(* Section 3. Same-shape reading of lines 786-787 in the single-state
   world. *)

Theorem uabda_up01_fwloop_sum_pos :
  forall (f : unit -> S02_CauchyComplete.Real),
    (forall s : unit,
       S02_CauchyComplete.real_lt S02_CauchyComplete.real_zero (f s)) ->
    S02_CauchyComplete.real_lt S02_CauchyComplete.real_zero (uab_unit_sum f).
Proof.
  intros f H.
  exact (tsp_up01_fwloop_sum_over_S_pos f H).
Defined.

(* Section 4. Full-argument closed form of line 478 read in the
   single-state world, with no open premises. The aligned expression
   is tsp_up01_Z_align_unit, the unit world form of Z_align. *)

Theorem uabda_up01_zalign_unit_world :
  forall (reward : unit -> S02_CauchyComplete.Real)
         (beta : S02_CauchyComplete.Real)
         (beta_pos : S02_CauchyComplete.real_lt
                       S02_CauchyComplete.real_zero beta)
         (pi_ref : unit -> S02_CauchyComplete.Real),
    (forall s : unit,
       S02_CauchyComplete.real_lt
         S02_CauchyComplete.real_zero (pi_ref s)) ->
    S02_CauchyComplete.real_lt S02_CauchyComplete.real_zero
      (tsp_up01_Z_align_unit reward beta beta_pos pi_ref).
Proof.
  intros reward beta beta_pos pi_ref pi_ref_pos.
  exact (tsp_up01_Z_align_pos_unit_world reward beta beta_pos pi_ref
           pi_ref_pos).
Defined.

(* Assumption audit, one print per theorem; each must report closed
   under the global context. *)

Print Assumptions uabda_up01_zalign_pos.
Print Assumptions uabda_up01_align_sum_pos.
Print Assumptions uabda_up01_fwloop_sum_pos.
Print Assumptions uabda_up01_zalign_unit_world.
