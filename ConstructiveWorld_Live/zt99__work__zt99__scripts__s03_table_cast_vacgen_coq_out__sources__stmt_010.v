(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_010.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed dp31 floor row with its dependency pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins floor31, n_chk7, tau_z transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_010.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 tfix face dp31 row for the closing form. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition floor31 : Z := 71032053341370017275057734228103.
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

(* dp1-31 identity: floor(N * 10^31 / tau) = floor31 (digit-by-digit agreement row). *)
Theorem t_dp31_floor :
  ((n_chk7 * (10^31)) / tau_z)%Z = floor31.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_dp31_floor.
