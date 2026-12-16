(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_machine.


Definition cp89_data_F_bounds : bool :=
  forallb (fun n => andb (Z.leb (Z.opp (1 : Z)) (cp89_data_F (N.of_nat n)))
                         (Z.leb (cp89_data_F (N.of_nat n)) (4 : Z)))
          (seq (0 : nat) (N.to_nat cp89_data_tau)).
Lemma cp89_data_F_bounds_true : cp89_data_F_bounds = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_F_mean : bool :=
  Z.eqb (Z.mul (2 : Z)
            (fold_right (fun n acc => Z.add (cp89_data_F (N.of_nat n)) acc) Z0
                        (seq (0 : nat) (N.to_nat cp89_data_tau))))
        (Z.mul (3 : Z) (30030 : Z)).
Lemma cp89_data_F_mean_true : cp89_data_F_mean = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_F_period : bool :=
  forallb (fun n => Z.eqb (cp89_data_F (N.add (N.of_nat n) cp89_data_tau))
                          (cp89_data_F (N.of_nat n)))
          (seq (0 : nat) (N.to_nat cp89_data_tau)).
Lemma cp89_data_F_period_true : cp89_data_F_period = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions cp89_data_F_bounds_true.

