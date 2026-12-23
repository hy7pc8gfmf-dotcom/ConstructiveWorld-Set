(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_003.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the band13 width row with its band13 edge pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins band13_lo_num, band13_hi_num transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_003.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition band13_lo_num : Z := 71032053341370.
Definition band13_hi_num : Z := 71032053341371.

Theorem t_band13_width : (band13_hi_num - band13_lo_num)%Z = 1.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_band13_width.
