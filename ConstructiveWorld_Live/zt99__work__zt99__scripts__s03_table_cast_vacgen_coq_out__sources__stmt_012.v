(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_012.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed dp46 floor row with its dependency pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins n_chk7, tau_z, t46 transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_012.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 tfix face dp46 row for the closing form. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.
Definition t46 : Z := 71032053341370017275057734228103277434585821130.

(* floor pin at 46 digits. *)
Theorem t_dp46_floor :
  ((n_chk7 * (10^46)) / tau_z)%Z = t46.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_dp46_floor.
