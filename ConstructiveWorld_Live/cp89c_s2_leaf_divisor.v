(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List.

Require Import cp89c_s1_leaf_table.
Require Import cp89c_s2_leaf_period.

Definition cp89_divisor_vsum (x : N) : Z :=
  fold_right (fun k acc => if N.eqb (N.modulo x k) (0 : N) then Z.add (cp89_v k) acc else acc)
             (0 : Z) cp89_R17.

(* The points 1 <= x <= 30030 cover every nonzero residue class modulo    *)
(* the period.  The point x = 0 is left out: there every entry divides,   *)
(* while F(0) - F(0) vanishes.                                           *)
Definition cp89_F_divisor_ok : bool :=
  forallb (fun x => Z.eqb (Z.sub (cp89_F x) (cp89_F (N.pred x))) (cp89_divisor_vsum x))
          (cp89_seqN (N.to_nat (30030 : N)) (1 : N)).

Lemma cp89_F_divisor_ok_true : cp89_F_divisor_ok = true.
Proof. vm_compute. reflexivity. Qed.
