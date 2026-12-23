(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_001.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the band-lo derivation row with the floor31 sibling wired from the landed zt97 band13 table face and the band12_lo_num pin inlined. *)
(* Dependencies. From Stdlib Require Import ZArith. floor31 wired from the landed zt97 band13 table face; pin band12_lo_num transcribed byte-identical from the zt99 v5 canonical table face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted; the proof closes by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_001.v *)
(* References. repair-triage.json row (zt99 s03_table_cast family); zt99 v5 canonical table face return-package pins; zt97 band13 table face for floor31. *)
From Stdlib Require Import ZArith.
Require Import zt97__zt97_band_coqcast_20261219__work__zt97__scripts__s01_band_coq_band13_table.
Open Scope Z_scope.

(* value pin, byte-identical to the zt99 v5 canonical table face (return-package source). *)
Definition band12_lo_num : Z := 7103205334137.

Theorem t_band_lo_derivation :
  (floor31 / 10000000000000000000)%Z = band12_lo_num.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions t_band_lo_derivation.
