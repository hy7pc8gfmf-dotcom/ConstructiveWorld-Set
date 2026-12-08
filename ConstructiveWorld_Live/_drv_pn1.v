(* ========================================================================= *)
(* Mission:        Joint verification driver for the first-layer digit       *)
(*                 theorems: loads pn1_runlength and pn1_witness, checks     *)
(*                 all exported main theorems, runs Print Assumptions on     *)
(*                 each, and extracts nextDiffDigit via Separate Extraction. *)
(* Dependencies:   Rocq Stdlib (Extraction), C0_SetOrderQ, C0_DigitStream,   *)
(*                 pn1_runlength, pn1_witness.                               *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation.                                            *)
(* Constructivity: Zero assumption imports expected on every audit (literal output       *)
(*                 Closed under the global context); Obj.magic-free OCaml    *)
(*                 extraction of nextDiffDigit.                              *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" _drv_pn1.v                                        *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import C0_SetOrderQ C0_DigitStream pn1_runlength pn1_witness.

(* ------------------------------------------------------------------------- *)
(* 1. Signature Checks: pn1_runlength                                        *)
(* ------------------------------------------------------------------------- *)

Check dioph_sep_to_irrat_measure.
Check dioph_sep_to_nonbadic.
Check irrat_measure_to_dioph_sep.
Check run_const_spec.
Check run_const_D_spec.
Check run_of_zeros_power_bound.
Check run_of_maxdigits_power_bound.
Check run_of_zeros_power_bound_D.
Check run_of_maxdigits_power_bound_D.
Check run_of_zeros_bound_N_start.
Check run_of_maxdigits_bound_N_start.
Check run_of_zeros_bound_N.
Check run_of_maxdigits_bound_N.
Check run_of_zeros_bound_from_start.
Check run_of_maxdigits_bound_from_start.
Check run_of_zeros_bound.
Check run_of_maxdigits_bound.
Check word_zeros_bound.
Check word_maxdigits_bound.
Check irrat_measure_run_of_zeros_bound.
Check irrat_measure_run_of_maxdigits_bound.

(* ------------------------------------------------------------------------- *)
(* 2. Signature Checks: pn1_witness                                          *)
(* ------------------------------------------------------------------------- *)

Check nextDiffDigit.
Check nextDiffDigit_imw.
Check infinite_two_digits.

(* ------------------------------------------------------------------------- *)
(* 3. Axiom-Freedom Audits: pn1_runlength and pn1_witness                    *)
(* ------------------------------------------------------------------------- *)

Print Assumptions dioph_sep_to_irrat_measure.
Print Assumptions dioph_sep_to_nonbadic.
Print Assumptions irrat_measure_to_dioph_sep.
Print Assumptions run_const_spec.
Print Assumptions run_const_D_spec.
Print Assumptions run_of_zeros_power_bound.
Print Assumptions run_of_maxdigits_power_bound.
Print Assumptions run_of_zeros_power_bound_D.
Print Assumptions run_of_maxdigits_power_bound_D.
Print Assumptions run_of_zeros_bound_N_start.
Print Assumptions run_of_maxdigits_bound_N_start.
Print Assumptions run_of_zeros_bound_N.
Print Assumptions run_of_maxdigits_bound_N.
Print Assumptions run_of_zeros_bound_from_start.
Print Assumptions run_of_maxdigits_bound_from_start.
Print Assumptions run_of_zeros_bound.
Print Assumptions run_of_maxdigits_bound.
Print Assumptions word_zeros_bound.
Print Assumptions word_maxdigits_bound.
Print Assumptions irrat_measure_run_of_zeros_bound.
Print Assumptions irrat_measure_run_of_maxdigits_bound.
Print Assumptions nextDiffDigit.
Print Assumptions nextDiffDigit_imw.
Print Assumptions infinite_two_digits.

(* ------------------------------------------------------------------------- *)
(* 4. OCaml Extraction: nextDiffDigit                                        *)
(* ------------------------------------------------------------------------- *)

Extraction Language OCaml.
Separate Extraction nextDiffDigit.
