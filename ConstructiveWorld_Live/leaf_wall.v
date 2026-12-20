(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_replay.


(* ---------------- block G: wall direct segment [1,120] ---------------- *)
Definition cp89_data_lcm_upto (m : N) : N :=
  fold_left (fun a n => N.lcm a (N.of_nat n)) (seq (1 : nat) (N.to_nat m)) (1 : N).
Definition cp89_data_wall_scan : bool :=
  forallb (fun n => N.leb (cp89_data_lcm_upto (N.mul (4 : N) (N.of_nat n)))
                          (N.pow (65 : N) (N.of_nat n)))
          (seq (1 : nat) (120 : nat)).
Lemma cp89_data_wall_scan_true : cp89_data_wall_scan = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_wall_scan_true.

