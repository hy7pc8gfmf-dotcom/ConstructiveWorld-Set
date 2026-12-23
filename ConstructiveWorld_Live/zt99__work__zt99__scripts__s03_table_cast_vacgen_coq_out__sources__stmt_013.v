(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_013.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed ceil-bound row with its dependency pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins n_chk7, tau_z, floor31 transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_013.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 tfix face ceil row for the closing form. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.
Definition floor31 : Z := 71032053341370017275057734228103.

(* as-cast compared a Z-domain < (a Prop) with boolean true; re-encoded as the
   Z.ltb boolean form, identical intended claim (zt99 tfix face precedent). *)
Theorem t_ceil_from_above :
  (Z.ltb (n_chk7 * 10000000000000000000000000000000) (tau_z * (floor31 + 1)))%bool = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_ceil_from_above.
