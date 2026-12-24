(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Import cp89c_s1_leaf_table.
Require Import cp89c_s1_leaf_vsum.
Require Import cp89c_s1_leaf_gamma.
Require Import cp89c_s1_leaf_ratio.

(* table leaf *)
Check cp89_R17.
Check cp89_v.
Check cp89_v_window.
Check cp89_v_of_vtab.
Check cp89_v_window_ok.
Check cp89_v_window_ok_true.
(* weight-sum leaf *)
Check cp89_vsum_Z.
Check cp89_vsum_Z_eq.
(* absolute-moment leaf *)
Check cp89_gamma.
Check cp89_gamma_eq.
(* rational-sum leaf *)
Check cp89_vsum_ratio.
Check cp89_v_cond114.

Print Assumptions cp89_v_window_ok_true.
Print Assumptions cp89_vsum_Z_eq.
Print Assumptions cp89_gamma_eq.
Print Assumptions cp89_v_cond114.
