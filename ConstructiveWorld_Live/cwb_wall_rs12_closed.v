(* ===================================================================== *)
(* File        : cwb_wall_rs12_closed.v                                  *)
(* Mission. confluence flip leaf closing the canonical wall_S_rs12_form  *)
(*   of the Rosser-Schoenfeld Track-2 wall by the registered confluent   *)
(*   term outer_wall_full_of_psi (psi_upper_all hwin_window              *)
(*   cwb_wall_hstep_closed_thm).                                         *)
(* Statements. wall_S_rs12_closed : wall_S_rs12_form.                    *)
(* Dependencies. cwb_rs_induct, cwb_rs_induct_leaf_crowns,               *)
(*   cwb_wall_hwin_closed, cwb_wall_hstep_closed, cwb_wall_rs12,         *)
(*   cwb_wall_outer_window_close.                                        *)
(* Constructivity. purely constructive and Set-carried; kernel-closed    *)
(*   (Print Assumptions clean); transparent Defined.                     *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_crowns.
Require Import cwb_wall_hwin_closed.
Require Import cwb_wall_hstep_closed.
Require Import cwb_wall_rs12.
Require Import cwb_wall_outer_window_close.

Open Scope Q_scope.

Theorem wall_S_rs12_closed : wall_S_rs12_form.
Proof.
  exact (outer_wall_full_of_psi
          (psi_upper_all hwin_window cwb_wall_hstep_closed_thm)).
Defined.

Print Assumptions wall_S_rs12_closed.
