(* Mission.  Standalone certificate module exporting the twelfth interval block
     certificate factorial_certificate_11 on [330330, 360360) for the
     Rosser-Schoenfeld factorial weights.
   Dependencies.  cwb_rs_weighted and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_cert11.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Theorem factorial_certificate_11 : rsB_blockCert factorialWeights 330330 360360.
Proof. exact cwb_rs_balanced.factorial_certificate_11. (* GRADE: C *) Qed.

Print Assumptions factorial_certificate_11.
