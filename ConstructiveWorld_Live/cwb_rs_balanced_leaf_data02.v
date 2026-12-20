(* Mission.  Standalone certificate module exporting the block certificate
     rsB_shard_cert02 on [60060, 90090) for the Rosser-Schoenfeld factorial
     weights.
   Dependencies.  cwb_rs_weighted and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_data02.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Lemma rsB_shard_cert02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact factorial_certificate_02. (* GRADE: C *) Qed.
Print Assumptions rsB_shard_cert02.
