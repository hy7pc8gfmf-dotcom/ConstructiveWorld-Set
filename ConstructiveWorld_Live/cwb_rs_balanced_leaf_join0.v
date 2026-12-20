(* Mission.  Interval-merging module combining the twelve block certificates
     over [0, 360360) into factorial_join_0_360360.
   Dependencies.  cwb_rs_weighted and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_join0.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

(* Binary merge tree combining the twelve 30030-point interval certificates. *)
Lemma factorial_join_30030_90090 : rsB_blockCert factorialWeights 30030 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_01 factorial_certificate_02). (* GRADE: C *) Qed.
Lemma factorial_join_0_90090 : rsB_blockCert factorialWeights 0 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_00 factorial_join_30030_90090). (* GRADE: C *) Qed.
Lemma factorial_join_120120_180180 : rsB_blockCert factorialWeights 120120 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_04 factorial_certificate_05). (* GRADE: C *) Qed.
Lemma factorial_join_90090_180180 : rsB_blockCert factorialWeights 90090 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_03 factorial_join_120120_180180). (* GRADE: C *) Qed.
Lemma factorial_join_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_90090 factorial_join_90090_180180). (* GRADE: C *) Qed.
Lemma factorial_join_210210_270270 : rsB_blockCert factorialWeights 210210 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_07 factorial_certificate_08). (* GRADE: C *) Qed.
Lemma factorial_join_180180_270270 : rsB_blockCert factorialWeights 180180 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_06 factorial_join_210210_270270). (* GRADE: C *) Qed.
Lemma factorial_join_300300_360360 : rsB_blockCert factorialWeights 300300 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_10 factorial_certificate_11). (* GRADE: C *) Qed.
Lemma factorial_join_270270_360360 : rsB_blockCert factorialWeights 270270 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_09 factorial_join_300300_360360). (* GRADE: C *) Qed.
Lemma factorial_join_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_180180_270270 factorial_join_270270_360360). (* GRADE: C *) Qed.

(* Full-period certificate combining the two half-period intervals
   [0, 180180) and [180180, 360360). *)
Theorem factorial_join_0_360360 : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           factorial_join_0_180180 factorial_join_180180_360360).
  (* GRADE: C *)
Qed.

Print Assumptions factorial_join_0_360360.
