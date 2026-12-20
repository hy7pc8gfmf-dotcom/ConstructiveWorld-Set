(* Mission. certificate leaf of the balanced RS closure.
   Purpose. the certificate leaf that seals the balanced RS closure: it carries no
     statement of its own and exists to re-export the closure leaves in
     topological order.
   Interface. the re-exported leaves leaf_machine, leaf_fscan, leaf_constants,
     leaf_lnkit, leaf_pp113, leaf_splits_a, leaf_splits_b, leaf_splits_c,
     leaf_splits_d, leaf_events_a, leaf_events_b, leaf_events_c,
     leaf_events_d, leaf_events_e, leaf_replay, leaf_wall, leaf_wb_a,
     leaf_wb_b.
   Dependencies. the standard library and the eighteen closure leaves re-exported below.
   Evidence. no closing audit block of its own; the leaf's acceptance
     rides on the topological compile gate over the whole closure.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Exit-codes. none of its own; the leaf defines no process exit code, and
     every command it cites keeps the codes declared by its owning tool.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)

From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_machine.
Require Export leaf_fscan.
Require Export leaf_constants.
Require Export leaf_lnkit.
Require Export leaf_pp113.
Require Export leaf_splits_a.
Require Export leaf_splits_b.
Require Export leaf_splits_c.
Require Export leaf_splits_d.
Require Export leaf_events_a.
Require Export leaf_events_b.
Require Export leaf_events_c.
Require Export leaf_events_d.
Require Export leaf_events_e.
Require Export leaf_replay.
Require Export leaf_wall.
Require Export leaf_wb_a.
Require Export leaf_wb_b.
