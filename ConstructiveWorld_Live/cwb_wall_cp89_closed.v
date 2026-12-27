(* ===================================================================== *)
(* File        : cwb_wall_cp89_closed.v                                  *)
(* Mission. confluence flip leaf closing the canonical wall_S_cp89_form *)
(*   of the CP-route stem by direct taking of the closed shared-carrier *)
(*   statement wall_S_rs12_closed : wall_S_rs12_form, where the two     *)
(*   forms share the nat carriers hl_le_t / hl_lcm_upto and the wall    *)
(*   constants wallcp89_B / wallcp89_M verbatim (cwb_wall_rs12 Require  *)
(*   Imports cwb_wall_cp89; the two form Definitions unfold to the      *)
(*   same type).                                                        *)
(* Statements. wall_S_cp89 : wall_S_cp89_form. Purely constructive,     *)
(*   Set-carried, zero axioms, zero admits, transparent Defined.        *)
(* Dependencies. cwb_wall_cp89 (form carrier), cwb_wall_rs12_closed     *)
(*   (the closed donor-route theorem).                                  *)
(* Constructivity. purely constructive and Set-carried; kernel-closed   *)
(*   (Print Assumptions clean); transparent Defined.                    *)
(* Build. coqc (Rocq 9.3.0) with the bytecode compiler, rc=0; vo header *)
(*   magic 436f7121 000160bc; vo mtime newer than source.               *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Arith.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12_closed.

Theorem wall_S_cp89 : wall_S_cp89_form.
Proof.
  exact wall_S_rs12_closed.
Defined.

Print Assumptions wall_S_cp89.
