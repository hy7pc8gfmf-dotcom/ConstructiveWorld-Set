(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_017.v - return-package statement face, repair43 batch. *)
(* Mission. Scale algebra: the product of the 31st and the 16th powers of ten is the 47th power of ten. *)
(* Dependencies. From Stdlib Require Import ZArith (leaf statement face; no sibling pins). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row stmt_017; prior batch zt99 s03 table cast face. *)

From Stdlib Require Import ZArith.

Theorem t_scale_algebra :
  ((Z.pow 10 31) * (Z.pow 10 16))%Z = (Z.pow 10 47).
Proof. vm_compute. reflexivity. Qed.
