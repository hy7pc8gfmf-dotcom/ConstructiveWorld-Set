(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List Lia Lqa.

Require Import leaf_constants.
Require Import leaf_replay.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_fseg_clscan.
Require Import cp89c_s6_leaf_fseg_lower.

Local Open Scope N_scope.

(* ==================== the deliverable faces ================================= *)

Theorem psi_lower_finite_segment : forall x : nat, (227 <= x < 100000)%nat ->
  fsQleT (Qmult Lminus_cert (cp89_data_qN (N.of_nat x))) (psiN x).
Proof. exact cp89c_s6_leaf_fseg_lower.psi_lower_finite_segment. Qed.

(* the twin face at the 25/26 literal, from the strict order
   Lminus_cert > 25/26 certified in leaf_constants *)
Theorem psi_lower_fseg_25_26 : forall x : nat, (227 <= x < 100000)%nat ->
  fsQleT (Qmult (25 # 26)%Q (cp89_data_qN (N.of_nat x))) (psiN x).
Proof. exact cp89c_s6_leaf_fseg_lower.psi_lower_fseg_25_26. Qed.

(* the audit prints: the forwarded faces are the closed statements of    *)
(* the engine leaf cp89c_s6_leaf_fseg_lower                              *)
Print Assumptions psi_lower_finite_segment.
Print Assumptions psi_lower_fseg_25_26.
