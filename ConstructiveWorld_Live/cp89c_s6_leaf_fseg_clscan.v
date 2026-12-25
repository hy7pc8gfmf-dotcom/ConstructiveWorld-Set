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

Local Open Scope N_scope.
Local Open Scope Q_scope.

Definition cl_check (e : N * N * N * N) : bool :=
  match e with
  | (q, p, cu, cl) =>
      Qle_bool (cp89_data_qN cl)
               (Qmult (cp89_data_qN cp89_data_two40) (cp89_data_logp_lb p))
  end.

Definition cl_scan : bool := forallb cl_check events_scaled.

Lemma cl_scan_true : cl_scan = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions cl_scan_true.
