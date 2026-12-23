(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_015.v - return-package statement face, repair43 batch. *)
(* Mission. Digit chain: t46 equals ten times t45, and t47 equals ten times t46 plus two. *)
(* Dependencies. From Stdlib Require Import ZArith. Require Import Zt99Defs (sibling value pins, dep-map closure). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row stmt_015; prior batch zt99 s03 table cast face. *)

From Stdlib Require Import ZArith.
Require Import Zt99Defs.

Theorem t_digit_chain :
  ((Z.eqb t46 (t45 * 10))
   && (Z.eqb t47 (t46 * 10 + 2)))%bool = true.
Proof. vm_compute. reflexivity. Qed.
