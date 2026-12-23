(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_011.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed dp45 floor row with its dependency pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins n_chk7, tau_z, t45 transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_011.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 tfix face dp45 row for the closing form. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.
Definition t45 : Z := 7103205334137001727505773422810327743458582113.

(* floor pin at 45 digits. *)
Theorem t_dp45_floor :
  ((n_chk7 * (10^45)) / tau_z)%Z = t45.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_dp45_floor.
