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

Definition cp89_vsum_Z : Z :=
  fold_right (fun k acc => Z.add (cp89_v k) acc) (0 : Z) cp89_R17.

Lemma cp89_vsum_Z_eq : Z.eqb cp89_vsum_Z (Z.opp (3 : Z)) = true.
Proof. vm_compute. reflexivity. Qed.
