(* zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_vacgen_coq_out__sources__stmt_007.v -
   return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed floor31 lock bite as landed; the statement
   text is byte-verbatim from the born-dirty source; the proof body is the
   canonical vm_compute Qed form of the sibling definition face. *)
(* Dependencies. From Stdlib Require Import ZArith; sibling definition face
   zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces
   (dep-map closure: mu_locked_num, zz_scale, tau_anchor, zz_floor31). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v *)
(* References. repair-triage.json row stmt_007 (dep-tau); dep-map.json hit
   mu_locked_num, defined in the Prop-mirror-excluded sibling face. *)

From Stdlib Require Import ZArith.
Require Import
  zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.
Open Scope Z_scope.

Theorem tau_lock_floor31 :
  (mu_locked_num * zz_scale) / tau_anchor = zz_floor31.
Proof. vm_compute. reflexivity. Qed.
