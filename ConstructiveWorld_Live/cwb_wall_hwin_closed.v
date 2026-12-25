(* ===================================================================== *)
(* File        : cwb_wall_hwin_closed.v                                  *)
(* Mission. minimal confluence leaf closing the Hwin window [601,        *)
(*   500000] of the Rosser-Schoenfeld psi ladder by feeding hwin_pin     *)
(*   from cwb_wall_hwin_leaf into hwin_window_of_pin from                *)
(*   cwb_wall_hwin_track.                                                *)
(* Statements. hwin_window : forall m, zzNatLeT 601 m -> zzNatLeT m      *)
(*   500000 -> rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.       *)
(* Dependencies. cwb_rs_induct, cwb_rs_induct_leaf_struct,               *)
(*   cwb_wall_hwin_leaf, cwb_wall_hwin_track.                            *)
(* Constructivity. purely constructive and Set-carried; kernel-closed    *)
(*   (Print Assumptions clean); transparent Defined.                     *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_wall_hwin_leaf.
Require Import cwb_wall_hwin_track.
Open Scope Q_scope.

Theorem hwin_window :
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  exact (hwin_window_of_pin hwin_pin).
Defined.
