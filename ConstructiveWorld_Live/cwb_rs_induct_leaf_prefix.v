(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import PeanoNat QArith.QArith.
Require Import cwb_rs_induct_close.
Open Scope Q_scope.

Theorem psi_prefix_600 : rsiQleT (rsi_psi_ub 600) (rsi_QofZ 6919 * rsi_cQ).
Proof.
  apply (rsi_checkPsiBlock_sound_prefix 600 0 0 6919).
  - apply Nat.le_refl.
  - exact rsi_psi_initial_check.
  - apply rsi_qleT_of. vm_compute. reflexivity.
  (* GRADE: T *)
Qed.
Print Assumptions psi_prefix_600.
