(* zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_vacgen_coq_out__sources__stmt_005.v -
   return-package statement face, repair43 batch. *)
(* Mission. Carry the transcribed sigma-uniqueness bite as landed; the
   statement text is byte-verbatim from the born-dirty source; the proof
   body is the canonical vm_compute Qed form of the sibling definition face. *)
(* Dependencies. From Stdlib Require Import ZArith; sibling definition face
   zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces
   (dep-map closure: zz_sigma_unique, tau_anchor, tau_anchor_sigma). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v *)
(* References. repair-triage.json row stmt_005 (dep-tau); dep-map.json hit
   zz_sigma_unique, defined in the Prop-mirror-excluded sibling face. *)

From Stdlib Require Import ZArith.
Require Import
  zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.
Open Scope Z_scope.

Theorem tau_anchor_sigma_unique :
  zz_sigma_unique tau_anchor = Some tau_anchor_sigma.
Proof. vm_compute. reflexivity. Qed.
