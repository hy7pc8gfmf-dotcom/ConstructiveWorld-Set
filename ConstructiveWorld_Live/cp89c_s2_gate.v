(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s2_leaf_period.
Require Import cp89c_s2_leaf_range.
Require Import cp89c_s2_leaf_mean.
Require Import cp89c_s2_leaf_divisor.

(* period leaf *)
Check cp89_Ffold.
Check cp89_F.
Check cp89_Ffold_shift.
Check cp89_seqN.
Check cp89_F_tau_window.
Check cp89_seqN_in.
Check cp89_F_tau_window_in.
Check cp89_F_shift_tau_zero.
Check cp89_F_period.
Check cp89_F_period_mul.
Check cp89_F_mod.
(* range leaf *)
Check cp89_F_in_range.
Check cp89_F_in_range_spec.
Check cp89_F_window_ok_true.
Check cp89_F_range_window.
Check cp89_F_bounds.
(* mean leaf *)
Check cp89_F_sum_tau.
Check cp89_F_mean.
(* divisor leaf *)
Check cp89_divisor_vsum.
Check cp89_F_divisor_ok.
Check cp89_F_divisor_ok_true.

Print Assumptions cp89_F_shift_tau_zero.
Print Assumptions cp89_F_period.
Print Assumptions cp89_F_window_ok_true.
Print Assumptions cp89_F_bounds.
Print Assumptions cp89_F_mean.
Print Assumptions cp89_F_divisor_ok_true.
