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

Definition cp89_F_sum_tau : Z :=
  fold_right (fun x acc => Z.add (cp89_F x) acc) (0 : Z) cp89_F_tau_window.

Lemma cp89_F_mean : (2 * cp89_F_sum_tau = 3 * 30030)%Z.
Proof. vm_compute. reflexivity. Qed.
