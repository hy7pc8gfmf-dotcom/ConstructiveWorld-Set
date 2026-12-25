(* Mission: cp89 closure stage face (structural).
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Import leaf_replay.
Require Import cp89c_s6_leaf_fseg_clscan.

Local Open Scope N_scope.

(* the chunk cl face: every pinned cl of the stock chunk is at most 2^40
   times the certified atanh lower bracket of its base prime *)
Lemma fseg_cl_true_e : forallb cl_check cp89_data_events_scaled_e = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_cl_of_e : forall e, In e cp89_data_events_scaled_e -> cl_check e = true.
Proof.
  intros e He.
  exact (proj1 (forallb_forall cl_check cp89_data_events_scaled_e)
           fseg_cl_true_e e He).
Qed.

Print Assumptions fseg_cl_true_e.
Print Assumptions fseg_cl_of_e.
