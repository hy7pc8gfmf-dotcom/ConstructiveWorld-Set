(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_018.v - return-package statement face, repair43 batch. *)
(* Mission. Window decomposition face: the digit checks over 39, 45 and 48 pair off by equality and inequality as transcribed. *)
(* Dependencies. From Stdlib Require Import ZArith (leaf statement face; no sibling pins). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row stmt_018; prior batch zt99 s03 table cast face. *)

From Stdlib Require Import ZArith.

Theorem t_decomp_45_48 :
  ((Z.eqb (36 + 2 + 1) 39)
   && (negb (Z.eqb 39 45))
   && (negb (Z.eqb 39 48))
   && (Z.eqb (36 + 9) 45)
   && (negb (Z.eqb 45 48)))%bool = true.
Proof. vm_compute. reflexivity. Qed.
