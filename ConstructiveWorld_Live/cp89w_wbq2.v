(* Mission. cp89 supply face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import Arith Bool List.
Require Import cp89w_wbq0.

Lemma cp89w_wbchk_e2 : cp89w_wbchk cp89w_e2 = true.
Proof. vm_compute. reflexivity. Qed.
