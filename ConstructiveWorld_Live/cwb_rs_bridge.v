(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  The five leaves of this family: cwb_rs_bridge_leaf_small,
     cwb_rs_bridge_leaf_psiinteger, cwb_rs_bridge_leaf_witness,
     cwb_rs_bridge_leaf_finitebridge, cwb_rs_bridge_leaf_transfer; the
     standard library arrives through them.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
Require Export cwb_rs_bridge_leaf_small.
Require Export cwb_rs_bridge_leaf_psiinteger.
Require Export cwb_rs_bridge_leaf_witness.
Require Export cwb_rs_bridge_leaf_finitebridge.
Require Export cwb_rs_bridge_leaf_transfer.
