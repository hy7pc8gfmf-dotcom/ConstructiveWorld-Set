(* Mission: cp89 closure stage face (structural).
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List.

Require Import leaf_events_e.
Require Import leaf_replay.
Require Import cp89c_s4_leaf_sweep.
Require Import cp89c_s4_leaf_facts.

(* sweep leaf *)
Check cp89_spf.
Check cp89_pp_event.
Check cp89_pps_of.
Check cp89_expected_pps.
Check cp89_events_qp.
Check cp89_sweep_eq.
(* facts leaf *)
Check cp89_spf_none_step.
Check cp89_spf_none_bound.
Check cp89_spf_total.
Check cp89_zip_spec.
Check cp89_events_eq_map.
Check cp89_events_eq.
Check cp89_scaled_count.
Check cp89_sweep_count.
Check cp89_sweep_count_up.
Check cp89_sweep_count_lo.
(* the replay of the data leaves walks the scaled list *)
Check cp89_data_acc_replay_run.
Print cp89_data_acc_replay_run.
Check events_scaled.

Print Assumptions cp89_sweep_eq.
Print Assumptions cp89_spf_none_step.
Print Assumptions cp89_spf_none_bound.
Print Assumptions cp89_spf_total.
Print Assumptions cp89_zip_spec.
Print Assumptions cp89_events_eq_map.
Print Assumptions cp89_events_eq.
Print Assumptions cp89_scaled_count.
Print Assumptions cp89_sweep_count.
Print Assumptions cp89_sweep_count_up.
Print Assumptions cp89_sweep_count_lo.
