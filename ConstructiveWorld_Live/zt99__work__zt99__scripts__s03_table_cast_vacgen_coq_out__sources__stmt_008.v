(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_008.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the coprimality row with the n_chk7 and tau_z pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins n_chk7, tau_z transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_008.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

Theorem t_gcd_one : Z.gcd n_chk7 tau_z = 1.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_gcd_one.
