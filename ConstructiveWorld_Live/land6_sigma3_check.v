(* Mission. land6_sigma3_check module (pi-norm formalization, sigma = 3 face check).
   Dependencies. the standard library; local: C0_SetOrderQ hya_ln2_sigma nair_lcm_bound.
   References. pi-norm records RED32-007..014 (return batch pi-red32-002).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* land6 face check: the sigma = 3 unconditional corollary check module.     *)
(* Reads the certified ConstructiveWorld_Live tree only (read-only): the     *)
(* corollary nair_sigma3_face_unconditional : hya_ln2_sigma3_face is         *)
(* defined at nair_lcm_bound.v:1516-1518, proof term exact                   *)
(* (hya_ln2_sigma3_cond nair_lattice2_supply).  Two Definitions carry the    *)
(* check, both of type hya_ln2_sigma3_face: the corollary adoption and the   *)
(* independent Section-discharge re-derivation.  Scope: nothing here proves  *)
(* normality of ln2 or pi; the R4/R5 barrier results are untouched.          *)
(* Build. coqc -q -native-compiler no -bytecode-compiler yes                *)
(*        -Q ConstructiveWorld_Live "" -Q . "" land6_sigma3_check.v          *)
(* ========================================================================= *)

Require Import C0_SetOrderQ.
Require Import hya_ln2_sigma.
Require Import nair_lcm_bound.

(* [unconditional] corollary adoption: nair_sigma3_face_unconditional.       *)
Definition land6_sigma3_corollary_bite : hya_ln2_sigma3_face :=
  nair_sigma3_face_unconditional.

(* [unconditional] independent re-derivation: Section-conditional            *)
(* Theorem hya_ln2_sigma3_cond applied to the RED32-008 lattice2 supply.     *)
Definition land6_section_discharge_bite : hya_ln2_sigma3_face :=
  hya_ln2_sigma3_cond nair_lattice2_supply.

Print Assumptions nair_sigma3_face_unconditional.
Print Assumptions nair_lattice2_supply.
Print Assumptions land6_sigma3_corollary_bite.
Print Assumptions land6_section_discharge_bite.
