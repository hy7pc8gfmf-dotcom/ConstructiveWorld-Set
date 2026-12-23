(* zt99__work__zt99__scripts__s03_table_cast_vacgen_coq_out__sources__stmt_016.v - return-package statement face, repair43 batch. *)
(* Mission. Discriminator face: taking t46 modulo the 14th power of ten gives the B1 discriminator string disc14. *)
(* Dependencies. From Stdlib Require Import ZArith. Require Import Zt99Defs (sibling value pins, dep-map closure). *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json row stmt_016; prior batch zt99 s03 table cast face. *)

From Stdlib Require Import ZArith.
Require Import Zt99Defs.

Theorem t_disc14 :
  (t46 mod 100000000000000)%Z = disc14.
Proof. vm_compute. reflexivity. Qed.
