(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_005.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the band12 split row with its band12 edge pins inlined so the row compiles standalone. *)
(* Dependencies. From Stdlib Require Import ZArith. Pins band12_lo_num, band12_hi_num transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_005.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* value pins, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition band12_lo_num : Z := 7103205334137.
Definition band12_hi_num : Z := 7103205334138.

Theorem t_band12_split :
  ((Z.eqb (band12_lo_num / 10) 710320533413)
   && (Z.eqb (band12_lo_num mod 10) 7)
   && (Z.eqb (band12_hi_num mod 10) 8))%bool = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_band12_split.
