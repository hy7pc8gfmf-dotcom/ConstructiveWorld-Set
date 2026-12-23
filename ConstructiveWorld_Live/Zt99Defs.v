(* Zt99Defs.v - return-package definition face, repair43 batch. *)
(* Mission. Carry the transcribed value pins as landed; content untouched by this repair. *)
(* Dependencies. From Stdlib Require Import ZArith. (stdlib only; zero sibling requires per dep-map) *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" <this-file>.v *)
(* References. repair-triage.json rows stmt_014/015/016/019; wash-repair/dep-map.json hits. *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* ---- value pins (digit faces of the v5 canonical table) ---- *)

(* ZZ2020 published 31 fractional digits as one integer 7 + dp1..dp31
   (SHARED-zt99 prior batch dp1-31 row; mu-gap-verdict prior batch:24). *)
Definition floor31 : Z := 71032053341370017275057734228103.

(* mu unconditional band (SHARED-zt99 prior batch), numerators at 10^12. *)
Definition band12_lo_num : Z := 7103205334137.
Definition band12_hi_num : Z := 7103205334138.
Definition scale12 : Z := 1000000000000.

(* 13dp tightened band (SHARED-zt99 prior batch), numerators at 10^13. *)
Definition band13_lo_num : Z := 71032053341370.
Definition band13_hi_num : Z := 71032053341371.
Definition scale13 : Z := 10000000000000.

(* CHK7 tau cross anchor (SHARED-zt99 prior batch). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

(* floor pins at 45/46/47 digits (zt96 T4 lock vector; zt98 claims c05-c10 shapes;
   re-derived by work/zt99/scripts/s03-table-cast_verify.py V15). *)
Definition t45 : Z := 7103205334137001727505773422810327743458582113.
Definition t46 : Z := 71032053341370017275057734228103277434585821130.
Definition t47 : Z := 710320533413700172750577342281032774345858211302.

(* B1 discriminator string 77434585821130 as dp33..46 of the ratio
   (SHARED-zt99 prior batch; zt98 off-by-one resolution c08). *)
Definition disc14 : Z := 77434585821130.

(* mu_hcage anti-mix faces: SHARED 20dp face and the zt75 50dp read
   (SHARED-zt99 prior batch; zt75-d4acoq prior batch/data/synthesis-4gen.md:57). *)
Definition hcage20 : Z := 438941735335759384377.
Definition hcage50 : Z := 438941735335759384377129658374457269124294077429728.

(* ---- computation-backed table theorems (vm_compute-closed; compile-ready) ---- *)

(* band_lo derivation: floor31 // 10^19 = band12_lo numerator. *)
