(* Mission.  Interval-certificate module exporting factorial_certificate_04,
     factorial_certificate_06, and factorial_certificate_07.
   Dependencies.  cwb_rs_weighted and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_join0s2.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* Middle group of three 30030-point interval certificates: [120120, 150150),
   [180180, 210210), and [210210, 240240). *)
Lemma factorial_certificate_04 : rsB_blockCert factorialWeights 120120 150150.
Proof. exact cwb_rs_balanced.factorial_certificate_04. Qed.
Lemma factorial_certificate_06 : rsB_blockCert factorialWeights 180180 210210.
Proof. exact cwb_rs_balanced.factorial_certificate_06. Qed.
Lemma factorial_certificate_07 : rsB_blockCert factorialWeights 210210 240240.
Proof. exact cwb_rs_balanced.factorial_certificate_07. (* GRADE: C *) Qed.

Print Assumptions factorial_certificate_04.
Print Assumptions factorial_certificate_06.
Print Assumptions factorial_certificate_07.
