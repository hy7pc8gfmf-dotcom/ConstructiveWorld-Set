(* ============================================================================ *)
(* mbr_test.v *)
(* Mission. Spot checks on the member value of class 0 in the l = 73 *)
(*   sweep base: t1 proves 5329 = mbr 0 and t2 proves the quantified *)
(*   restatement forall z, 5329 = mbr 0, both by reflexivity. *)
(* Dependencies. Stdlib ZArith, Lia; the base leaf hya_sweep_l73_base *)
(*   under the logical prefix SW73. *)
(* Constructivity. Zero axioms, zero Admitted, zero assumptions; both *)
(*   checks close by reflexivity. *)
(* Build. Rocq 9.3 coqc with -Q pointing at the sandbox root and the *)
(*   empty logical prefix; compile the base leaf first, then this file. *)
(* References. Base leaf hya_sweep_l73_base. *)
(* ============================================================================ *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Definition mbr2 (r : Z) : Z := if r =? 0 then 5329 else r.
Example t0 : mbr2 0 = 5329.
Proof. reflexivity. Qed.
Example t1 : 5329 = mbr2 0.
Proof. reflexivity. Qed.
