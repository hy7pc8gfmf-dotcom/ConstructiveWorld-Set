(* zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_vacgen_coq_out__sources__stmt_008.v -
   return-package statement face, repair43 batch. *)
(* Mission. Carry the tau lock digits transcription statement; the dep
   closure seat has landed the sibling definition face, so the four named
   constants resolve and this statement face now carries its proof body in
   the canonical vm_compute Qed form of the sibling face. *)
(* Dependencies. From Stdlib Require Import ZArith; sibling definition face
   zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces
   (mu_locked_num, zz_scale46, tau_anchor, mu_lock_digits_32_46). *)
(* Constructivity. Set-carried statement over Z; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v *)
(* References. repair-triage.json row (import-Q); the deferred-sibling gap
   GAP-[REPAIR43]-[4] is closed by the landed sibling face (mu_locked_num,
   zz_scale46, mu_lock_digits_32_46 defined there today). *)

From Stdlib Require Import ZArith.
Require Import
  zt96__zt96_tautau_coqcast_20261219__work__zt96__scripts__s01_tau_cast_faces.
Open Scope Z_scope.

Theorem tau_lock_digits :
  ((mu_locked_num * zz_scale46) / tau_anchor) mod 1000000000000000 =
  mu_lock_digits_32_46.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions tau_lock_digits.
