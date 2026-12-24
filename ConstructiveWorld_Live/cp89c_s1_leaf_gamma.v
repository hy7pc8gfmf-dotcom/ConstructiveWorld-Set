(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s1_leaf_table.

Definition cp89_gamma : N :=
  fold_right (fun k acc => N.add (N.mul (Z.to_N (Z.abs (cp89_v k))) k) acc)
             (0 : N) cp89_R17.

Lemma cp89_gamma_eq : N.eqb cp89_gamma (451 : N) = true.
Proof. vm_compute. reflexivity. Qed.
