(* Mission.  Re-export module combining cwb_rs_balanced_leaf_join0 and
     cwb_rs_balanced_leaf_cert11, with Check commands verifying the exported
     signatures factorial_join_0_360360 and factorial_certificate_11.
   Dependencies.  cwb_rs_balanced_leaf_join0 and cwb_rs_balanced_leaf_cert11.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_bridge.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Export cwb_rs_balanced_leaf_join0.
Require Export cwb_rs_balanced_leaf_cert11.

Check factorial_join_0_360360.
Check factorial_certificate_11.
