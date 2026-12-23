(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_019.v - return-package statement face, repair43 batch. *)
(* Mission. Prefix truncation: dividing hcage50 by the 30th power of ten gives the twenty-digit read hcage20. *)
(* Dependencies. From Stdlib Require Import ZArith. Require Import Zt99Defs (sibling value pins, dep-map closure). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row stmt_019; prior batch zt99 s03 table cast face. *)

From Stdlib Require Import ZArith.
Require Import Zt99Defs.

Theorem t_hcage_prefix :
  (hcage50 / (Z.pow 10 30))%Z = hcage20.
Proof. vm_compute. reflexivity. Qed.
