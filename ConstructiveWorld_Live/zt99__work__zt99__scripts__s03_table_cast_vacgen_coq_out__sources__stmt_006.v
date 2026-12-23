(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_006.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the tau factorization row with the tau_z pin inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pin tau_z transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_006.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pin, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition tau_z : Z := 28530421714662509.

Theorem t_tau_factorization :
  (223 * 197389 * 648157247)%Z = tau_z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_tau_factorization.
