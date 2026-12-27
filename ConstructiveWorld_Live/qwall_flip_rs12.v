(* ===================================================================== *)
(* File        : qwall_flip_rs12.v                                       *)
(* Mission. the canonical flip of the Q-line rs12 wall: the carrier      *)
(*   wall_S_rs12_form of cwb_wall_rs12 asserted under its canonical face *)
(*   name wall_S_rs12 as a Theorem. Route: psi_upper_all fed with both   *)
(*   closed instances hwin_window and cwb_wall_hstep_closed_thm gives    *)
(*   the psi-side bound; the psi-side bound is carried to the lcm        *)
(*   comparison by the outer-window closer outer_wall_full_of_psi (via   *)
(*   outer_xfer_lcm64_N and wallcp89_swap_transport), whose premise-free *)
(*   assertion wall_S_rs12_closed is cast in cwb_wall_rs12_closed        *)
(*   (PA-Closed, fresh vo).                                              *)
(* Status note. NOT consumed: the count-3 carrier qwall_psi_lcm_full     *)
(*   (its dependency leaf qwall_psi_value_layer had no .vo; the P1 face  *)
(*   stays open, re-route via work/_qwflip_rs12_vl_compile.cmd) and the  *)
(*   auxiliary B=128 face at qwall_rs12.v:784.                           *)
(* Statements. Theorem wall_S_rs12 : wall_S_rs12_form; route Check pins  *)
(*   (zero persistent surface) over both closed instances.               *)
(* Dependencies. cwb_wall_cp89 (wallcp89_B, wallcp89_M), cwb_wall_rs12   *)
(*   (wall_S_rs12_form), cwb_rs_induct, cwb_rs_induct_leaf_struct,       *)
(*   cwb_rs_induct_leaf_analytic, cwb_rs_induct_leaf_crowns              *)
(*   (psi_upper_all), cwb_wall_hwin_closed, cwb_wall_hstep_closed,       *)
(*   cwb_wall_rs12_closed (wall_S_rs12_closed).                          *)
(* References. shared_task_cache q_canonical_faces.wall_S_rs12 erratum:  *)
(*   B = wallcp89_B = 10^10, NOT 128.                                    *)
(* Constructivity. kernel-closed faces (Print Assumptions clean); no     *)
(*   Coq.Reals and no classical imports; the flip is a transparent       *)
(*   Defined theorem whose single consumer is the closed kit-wave face.  *)
(* Build. coqc -native-compiler no -bytecode-compiler yes -q over the    *)
(*   seven-root -Q sandbox set, empty aliases; target qwall_flip_rs12.v  *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import NArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.QArith.

Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cwb_rs_induct_leaf_crowns.
Require Import cwb_wall_hwin_closed.
Require Import cwb_wall_hstep_closed.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12.
Require Import cwb_wall_rs12_closed.

Local Open Scope nat_scope.

(* ==================== Section 1. route pins (statement-level) ======= *)

(* the two closed instances of the route, verbatim the 12-04 probe     *)
(* shapes: the window instance (antecedent one) and the recurrence     *)
(* instance (antecedent two), both PA-Closed on the current tree       *)
Check (hwin_window :
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q).
Check (cwb_wall_hstep_closed_thm : cwb_wall_hstep_form).

(* the psi-side bound at every point: the two-premise crowns           *)
(* composition, type-checked on the two closed instances; the closed   *)
(* face consumed in Section 2 feeds exactly this composition to the    *)
(* outer-window closer outer_wall_full_of_psi                         *)
Check (fun Hwin : forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
         rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q =>
       psi_upper_all Hwin cwb_wall_hstep_closed_thm).

(* ==================== Section 2. the canonical flip ================= *)

(* the carrier wall_S_rs12_form (cwb_wall_rs12.v:75-78) asserted under *)
(* its canonical face name; proof = the kit-wave closed face           *)
(* wall_S_rs12_closed (cwb_wall_rs12_closed), i.e. outer_wall_full_    *)
(* of_psi applied to psi_upper_all fed with both closed instances      *)
Theorem wall_S_rs12 : wall_S_rs12_form.
Proof.
  exact wall_S_rs12_closed.
Defined.

(* ==================== Section 3. the assumption audit ============== *)

Print Assumptions wall_S_rs12.
