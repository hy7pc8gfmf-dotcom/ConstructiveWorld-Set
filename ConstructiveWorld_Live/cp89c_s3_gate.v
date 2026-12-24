(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List.

Require Import leaf_machine.
Require Import cp89c_s3_leaf_pairs.

(* the two tables and their row count, in the data leaf *)
Check Ipairs.
Check Jpairs.
Check cp89_data_pairs_count.
(* the interval-table leaf *)
Check cp89_I_ok.
Check cp89_J_ok.
Check cp89_pairs_scan_true.
Check cp89_seqN_in_interval.
Check cp89_I_ok_spec.
Check cp89_J_ok_spec.
Check cp89_pairs_upper_valid.
Check cp89_pairs_lower_valid.

Print Assumptions cp89_pairs_scan_true.
Print Assumptions cp89_I_ok_spec.
Print Assumptions cp89_J_ok_spec.
Print Assumptions cp89_pairs_upper_valid.
Print Assumptions cp89_pairs_lower_valid.
