(* Mission. adj_ln2close_check module (pi-norm formalization, return batch pi-red32-002).
   Dependencies. the standard library; local: hya_ln2_sigma nair_lcm_bound.
   References. pi-norm formalization tickets RED32-007..014 (return batch pi-red32-002).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* adj_ln2close_check.v - ln2 closure adjudication module (ZBY58 normalization batch). *)
(* Independent type checks plus an assumption census on the live modules.   *)
(* Consumes only the live hya_ln2_sigma and nair_lcm_bound. Zero writes     *)
(* outside this adjudication module. Pure construction: admission-free and  *)
(* postulate-free.                                                         *)

Require Import hya_ln2_sigma.
Require Import nair_lcm_bound.

(* Check 1: the Nair supply theorem has exactly the live lattice2 face type. *)
Definition adj_supply_bite : hya_ln2_lattice2_face := nair_lattice2_supply.

(* Check 2: the live Section carrier discharged with the supply (red32-008  *)
(* single-point promotion shape, re-checked against the live modules).      *)
Definition adj_section_discharge_bite : hya_ln2_sigma3_face :=
  hya_ln2_sigma3_cond nair_lattice2_supply.

(* Check 3: the unconditional corollary itself has the live sigma3 face type. *)
Definition adj_corollary_type_bite : hya_ln2_sigma3_face :=
  nair_sigma3_face_unconditional.

Print Assumptions nair_lattice2_supply.
Print Assumptions nair_sigma3_face_unconditional.
Print Assumptions adj_section_discharge_bite.
Print Assumptions adj_corollary_type_bite.
