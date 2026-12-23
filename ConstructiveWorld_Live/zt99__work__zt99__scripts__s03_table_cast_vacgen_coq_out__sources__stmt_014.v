(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_014.v - return-package statement face, repair43 batch. *)
(* Mission. Floor identity at 47 digits: dividing the CHK7 numerator scaled by the 47th power of ten by tau_z gives t47. *)
(* Dependencies. From Stdlib Require Import ZArith. Require Import Zt99Defs (sibling value pins, dep-map closure). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row stmt_014; prior batch zt99 s03 table cast face. *)

From Stdlib Require Import ZArith.
Require Import Zt99Defs.

Theorem t_dp47_floor :
  ((n_chk7 * (10^47)) / tau_z)%Z = t47.
Proof. vm_compute. reflexivity. Qed.
