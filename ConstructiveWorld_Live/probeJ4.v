(* Mission. Unconditional-consistency closure deliver face (short-name world).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith ZArith Arith List.
Require Export leaf_pp113.

Definition sub5 : list (N * N * N) :=
  ((99787 : N), (16 : N), (34243 : N)) :: ((99793 : N), (16 : N), (34249 : N)) ::
  ((99809 : N), (16 : N), (34265 : N)) :: ((99871 : N), (16 : N), (34327 : N)) ::
  ((99991 : N), (16 : N), (34455 : N)) :: nil.

Lemma sub5_kit : forallb (fun pan => match pan with
                      | (p, a, num) =>
                          Qle_bool (cp89_data_logp_lb p) (cp89_data_logp_ub p)
                      end) sub5 = true.
Proof. vm_compute. reflexivity. Qed.
