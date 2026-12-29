(* Seat: s03-table-cast
   Wave: zt99-v5flip-final-20261219
   Criteria: SHARED-zt99-20261219.md section 2 row s03-table-cast (v5 canonical table cast face, Coq runbook)
   Timestamp: 2026-12-19
   Write-domain: work/zt99/scripts/ (statement face only; zero compile this wave per SHARED header "zero-compile wave")

   v5 canonical table statement face (compile-pending; runbook in findings/s03-table-cast.md).
   Zero axioms, zero Parameters, zero Hypotheses, zero Admitted. Computation theorems are
   vm_compute-closed boolean faces; universal/enclosure faces are Prop-typed Definitions
   cast as statement faces only, never asserted (SHARED section-9 maturity cap).
   Compile runbook note: the wave glob keeps the hyphenated file name; the compile-authorized
   wave must copy this file to an underscore name first (Coq module names reject '-',
   the zt97 s01-band-coq tsk_0016 precedent) and compile under Rocq 9.3 / vo magic 60bc.
*)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* ---- value pins (digit faces of the v5 canonical table) ---- *)

(* ZZ2020 published 31 fractional digits as one integer 7 + dp1..dp31
   (SHARED-zt99-20261219.md:11 dp1-31 row; cards/mu-gap-verdict-20261210.md:24). *)
Definition floor31 : Z := 71032053341370017275057734228103.

(* mu unconditional band (SHARED-zt99-20261219.md:9), numerators at 10^12. *)
Definition band12_lo_num : Z := 7103205334137.
Definition band12_hi_num : Z := 7103205334138.
Definition scale12 : Z := 1000000000000.

(* 13dp tightened band (SHARED-zt99-20261219.md:10), numerators at 10^13. *)
Definition band13_lo_num : Z := 71032053341370.
Definition band13_hi_num : Z := 71032053341371.
Definition scale13 : Z := 10000000000000.

(* CHK7 tau cross anchor (SHARED-zt99-20261219.md:11). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

(* floor pins at 45/46/47 digits (zt96 T4 lock vector; zt98 claims c05-c10 shapes;
   re-derived by work/zt99/scripts/s03-table-cast_verify.py V15). *)
Definition t45 : Z := 7103205334137001727505773422810327743458582113.
Definition t46 : Z := 71032053341370017275057734228103277434585821130.
Definition t47 : Z := 710320533413700172750577342281032774345858211302.

(* B1 discriminator string 77434585821130 as dp33..46 of the ratio
   (SHARED-zt99-20261219.md:15; zt98 off-by-one resolution c08). *)
Definition disc14 : Z := 77434585821130.

(* mu_hcage anti-mix faces: SHARED 20dp face and the zt75 50dp read
   (SHARED-zt99-20261219.md:17; zt75-d4acoq-20261216/data/synthesis-4gen.md:57). *)
Definition hcage20 : Z := 438941735335759384377.
Definition hcage50 : Z := 438941735335759384377129658374457269124294077429728.

(* ---- computation-backed table theorems (vm_compute-closed; compile-ready) ---- *)

(* band_lo derivation: floor31 // 10^19 = band12_lo numerator. *)

(* one-theorem probe, block byte-verbatim from upstream face *)
Theorem t_decomp_45_48 :
  ((Z.eqb (36 + 2 + 1) 39)
   && (negb (Z.eqb 39 45))
   && (negb (Z.eqb 39 48))
   && (Z.eqb (36 + 9) 45)
   && (negb (Z.eqb 45 48)))%bool = true.
Proof. vm_compute. reflexivity. Qed.
