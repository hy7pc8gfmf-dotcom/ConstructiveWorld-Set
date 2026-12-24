(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List Qreduction.

Require Import leaf_machine.
Require Import cp89c_s1_leaf_table.

Definition cp89_vsum_ratio : Q :=
  fold_right (fun k acc => Qplus (Qmake (cp89_v k) (cp89_data_Npos k)) acc)
             (Qmake (0 : Z) xH) cp89_R17.

Lemma cp89_v_cond114 : Qeq_bool (Qred cp89_vsum_ratio) (Qmake (0 : Z) xH) = true.
Proof. vm_compute. reflexivity. Qed.
