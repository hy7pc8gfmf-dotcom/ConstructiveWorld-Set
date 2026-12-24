(* Mission. Unconditional-consistency closure deliver face (short-name world).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith ZArith Arith.
Require Export leaf_pp113.

Definition pn : N := Z.to_N (Z.of_nat (99991%nat)).

Lemma one_item : Qle_bool (cp89_data_logp_lb pn)
                          (cp89_data_logp_ub pn) = true.
Proof. vm_compute. reflexivity. Qed.
