(* zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_vacgen_coq_out__sources__stmt_003.v -
   return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed anchor bite as landed; the statement text
   is byte-verbatim from the born-dirty source; the proof body is the
   canonical vm_compute Qed form of the sibling definition face. *)
(* Dependencies. From Stdlib Require Import ZArith; sibling definition face
   zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces
   (dep-map closure: in_zz_bracket, tau_anchor_sigma, tau_anchor). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v *)
(* References. repair-triage.json row stmt_003 (dep-tau); dep-map.json hit
   in_zz_bracket, defined in the Prop-mirror-excluded sibling face. *)

From Stdlib Require Import ZArith.
Require Import
  zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.
Open Scope Z_scope.

Theorem tau_anchor_in_bracket :
  in_zz_bracket tau_anchor_sigma tau_anchor = true.
Proof. vm_compute. reflexivity. Qed.
