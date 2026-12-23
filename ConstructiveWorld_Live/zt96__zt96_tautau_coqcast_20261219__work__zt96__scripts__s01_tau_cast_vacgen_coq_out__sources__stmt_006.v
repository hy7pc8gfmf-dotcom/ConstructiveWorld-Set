(* zt96 s01-tau-cast vacgen stmt_006 statement face, repair43 batch. *)
(* Mission. Carry the tau bracket smaller-witness existence check as a boolean conjunction face. *)
(* Dependencies. From Stdlib Require Import ZArith; Require Import the s01_tau_cast_faces sibling face. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" <this-file>.v *)
(* References. repair-triage.json row; tau-cast sibling statement face in the same batch. *)

From Stdlib Require Import ZArith.
Require Import zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.
Open Scope Z_scope.
Theorem tau_bracket_smaller_witness_exists :
  andb (andb (0 <? tau_witness_q)
             (in_zz_bracket tau_witness_p tau_witness_q))
       (tau_witness_q <? tau_anchor) = true.
Proof. vm_compute; reflexivity. Qed.