(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_004.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the band13 nesting row with its band edge and cross-scale pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins band12_lo_num, band12_hi_num, band13_lo_num, band13_hi_num, scale12, scale13 transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_004.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition band12_lo_num : Z := 7103205334137.
Definition band12_hi_num : Z := 7103205334138.
Definition band13_lo_num : Z := 71032053341370.
Definition band13_hi_num : Z := 71032053341371.
Definition scale12 : Z := 1000000000000.
Definition scale13 : Z := 10000000000000.

Theorem t_band13_nest :
  ((Z.eqb (band13_lo_num * scale12) (band12_lo_num * scale13))
   && (Z.ltb (band13_hi_num * scale12) (band12_hi_num * scale13)))%bool = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_band13_nest.
