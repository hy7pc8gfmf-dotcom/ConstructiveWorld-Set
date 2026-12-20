(* Mission.  Interval-certificate module exporting factorial_certificate_08
     through factorial_certificate_10 over [240240, 330330).
   Dependencies.  cwb_rs_weighted and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_join0s3.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* Final group of three 30030-point interval certificates over [240240, 330330). *)
Lemma factorial_certificate_08 : rsB_blockCert factorialWeights 240240 270270.
Proof. exact cwb_rs_balanced.factorial_certificate_08. Qed.
Lemma factorial_certificate_09 : rsB_blockCert factorialWeights 270270 300300.
Proof. exact cwb_rs_balanced.factorial_certificate_09. Qed.
Lemma factorial_certificate_10 : rsB_blockCert factorialWeights 300300 330330.
Proof. exact cwb_rs_balanced.factorial_certificate_10. (* GRADE: C *) Qed.

Print Assumptions factorial_certificate_08.
Print Assumptions factorial_certificate_09.
Print Assumptions factorial_certificate_10.
