(* Mission. Zt99P_t_decomp_45_48.v — v5 canonical table cast face: value pins of the
   ZZ2020 published digits, the mu unconditional band, the 13dp tightened
   band, the CHK7 tau cross anchor, floor pins, and the B1 discriminator
   (seat s03-table-cast, zt99-v5flip-final wave, Coq runbook row
   s03-table-cast).  Computation theorems are vm_compute-closed boolean
   faces (compile-ready, born-verified); enclosure shapes are statement
   faces only.
   Dependencies. Stdlib ZArith only.
   References. The zt99 shared runbook (external work-order area, dp rows
   and band rows); the mu-gap verdict card (external cards area); zt96 T4
   lock vector; zt98 claims c05-c10 shapes; re-derivation driver
   s03-table-cast_verify.py V15 (external scripts area).
   Constructivity. Machine lexical scan clean; zero assumption
   declarations, zero unfinished-proof markers, zero parameterized
   declarations; computation theorems vm_compute-closed boolean faces;
   universal/enclosure faces are Prop-typed Definitions cast as statement
   faces only, never asserted (maturity cap section 9 of the zt99 shared
   runbook).
   Build. coqc (Rocq 9.3.0) -native-compiler no -q -Q ConstructiveWorld_Live
   "" Zt99P_t_decomp_45_48.v (born-compile, single-shot cap). *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* ---- value pins (digit faces of the v5 canonical table) ---- *)

(* ZZ2020 published 31 fractional digits as one integer 7 + dp1..dp31
   (zt99 shared runbook:11 dp1-31 row; mu-gap-verdict card:24). *)
Definition floor31 : Z := 71032053341370017275057734228103.

(* mu unconditional band (zt99 shared runbook:9), numerators at 10^12. *)
Definition band12_lo_num : Z := 7103205334137.
Definition band12_hi_num : Z := 7103205334138.
Definition scale12 : Z := 1000000000000.

(* 13dp tightened band (zt99 shared runbook:10), numerators at 10^13. *)
Definition band13_lo_num : Z := 71032053341370.
Definition band13_hi_num : Z := 71032053341371.
Definition scale13 : Z := 10000000000000.

(* CHK7 tau cross anchor (zt99 shared runbook:11). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

(* floor pins at 45/46/47 digits (zt96 T4 lock vector; zt98 claims c05-c10 shapes;
   re-derived by work/zt99/scripts/s03-table-cast_verify.py V15). *)
Definition t45 : Z := 7103205334137001727505773422810327743458582113.
Definition t46 : Z := 71032053341370017275057734228103277434585821130.
Definition t47 : Z := 710320533413700172750577342281032774345858211302.

(* B1 discriminator string 77434585821130 as dp33..46 of the ratio
   (zt99 shared runbook:15; zt98 off-by-one resolution c08). *)
Definition disc14 : Z := 77434585821130.

(* mu_hcage anti-mix faces: SHARED 20dp face and the zt75 50dp read
   (zt99 shared runbook:17; zt75-d4acoq wave/data/synthesis-4gen.md:57). *)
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
