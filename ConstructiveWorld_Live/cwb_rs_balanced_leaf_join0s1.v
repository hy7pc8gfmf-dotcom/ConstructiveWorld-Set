(* Mission.  Interval-certificate module exporting factorial_certificate_01
     through factorial_certificate_03 over [30030, 120120).
   Dependencies.  cwb_rs_weighted and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_join0s1.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* First group of three 30030-point interval certificates over [30030, 120120). *)
Lemma factorial_certificate_01 : rsB_blockCert factorialWeights 30030 60060.
Proof. exact cwb_rs_balanced.factorial_certificate_01. Qed.
Lemma factorial_certificate_02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact cwb_rs_balanced.factorial_certificate_02. Qed.
Lemma factorial_certificate_03 : rsB_blockCert factorialWeights 90090 120120.
Proof. exact cwb_rs_balanced.factorial_certificate_03. (* GRADE: C *) Qed.

Print Assumptions factorial_certificate_01.
Print Assumptions factorial_certificate_02.
Print Assumptions factorial_certificate_03.
