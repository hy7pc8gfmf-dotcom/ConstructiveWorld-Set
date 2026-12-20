(* zt98__s05_assembly_scroll_exam.v - return-package statement face, push61 batch. *)
(* Mission. Carry the transcribed statement face as landed; content untouched. *)
(* Dependencies. From Stdlib Require Import ZArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" zt98__s05_assembly_scroll_exam.v *)
(* s05_assembly_scroll_exam.v
   Purpose: assembly final-verification exam scroll, Coq statement face
     (seat s05-assembly-scroll, wave zt98-prior batch; ticket SHARED-zt98-prior batch.md
     section 2 row "s05-assembly-scroll | assembly final-verification scroll minting,
     PA=0 full core, final-verification-authority declaration form").
   Interface: Z-layer boolean comparison table over the wave anchor set; every
     verdict is recomputed by vm_compute (no hand-coded true), zero axioms,
     zero admitted, zero hypotheses, zero parameters; one Print Assumptions
     per theorem closes the PA=0 evidence into the compile log.
   Anchors (byte-located):
     N31  = floor31(1+sigma/tau)  SHARED-zt97-prior batch.md:12 (ZZ2020 published digits)
     N    = 202657443708768877    SHARED-zt98-prior batch.md:11 (CHK7 integer lift)
     TAU  = 28530421714662509     SHARED-zt98-prior batch.md:12 (tau hard bound)
     bands per SHARED-zt98-prior batch.md:9-10.
   Exit: compile green under the pinned Rocq 9.3.0 shim (vo magic 60bc),
     15 x "Closed under the global context", rocqchk -bytecode-compiler yes PASS.
   Maturity: machine-certified comparisons over consumed anchors (Tier A
     mechanics, Tier B anchors); this file asserts no new mathematics and
     carries no claim-facet closure (final-verification authority = dispatcher).
*)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* Anchors, exact. *)
Definition N31 : Z := 71032053341370017275057734228103.
Definition N : Z := 202657443708768877.
Definition TAU : Z := 28530421714662509.

(* Scales, computed by Z.pow (no hand-typed zero runs). *)
Definition POW4 : Z := 10 ^ 4.
Definition POW5 : Z := 10 ^ 5.
Definition POW8 : Z := 10 ^ 8.
Definition POW12 : Z := 10 ^ 12.
Definition POW13 : Z := 10 ^ 13.
Definition POW19 : Z := 10 ^ 19.
Definition POW31 : Z := 10 ^ 31.

(* Band edges, byte-located. *)
Definition BAND_LO : Z := 7103205334137.
Definition BAND_HI : Z := 7103205334138.
Definition BAND13_LO : Z := 71032053341370.
Definition BAND13_HI : Z := 71032053341371.

(* e01: band_lo derivation: floor31 // 10^19 = 7103205334137 (13-digit form). *)
Theorem e01_band_lo_derivation : (Z.eqb (N31 / POW19) BAND_LO) = true.
Proof. vm_compute. reflexivity. Qed.

(* e02/e03: strict containment of N/tau in the 12dp mu band, both edges. *)
Theorem e02_band12_lo_lt_N_over_tau : (BAND_LO * TAU <? N * POW12) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem e03_N_over_tau_lt_band12_hi : (N * POW12 <? BAND_HI * TAU) = true.
Proof. vm_compute. reflexivity. Qed.

(* e04: strict containment of N/tau in the 13dp tightened band, both edges. *)
Theorem e04_N_over_tau_in_band13 :
  (andb (BAND13_LO * TAU <=? N * POW13) (N * POW13 <? BAND13_HI * TAU)) = true.
Proof. vm_compute. reflexivity. Qed.

(* e05: dp1-31 lift identity: (N * 10^31) div TAU = floor31. *)
Theorem e05_dp31_lift_identity : (Z.eqb (N * POW31 / TAU) N31) = true.
Proof. vm_compute. reflexivity. Qed.

(* e06: the lift remainder is positive and proper (the exact tail numerator). *)
Theorem e06_tail_positive_proper :
  (andb (0 <? N * POW31 mod TAU) (N * POW31 mod TAU <? TAU)) = true.
Proof. vm_compute. reflexivity. Qed.

(* e07: the lift is in lowest terms: gcd(N, tau) = 1. *)
Theorem e07_gcd_N_tau_one : (Z.eqb (Z.gcd N TAU) 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* e08: tau hard bound factorization, 17-digit odd composite. *)
Theorem e08_tau_factorization : (Z.eqb (223 * 197389 * 648157247) TAU) = true.
Proof. vm_compute. reflexivity. Qed.

(* e09: Farey window premise instantiated at tau_w = tau: tau^2 < 10^33. *)
Theorem e09_farey_premise_tau : (TAU * TAU <? 10 ^ 33) = true.
Proof. vm_compute. reflexivity. Qed.

(* e10: unique integer lift of the 31dp grid cell
   [floor31/10^31, (floor31+1)/10^31): exactly one denominator-tau fraction,
   and the lift is N. Window width tau/10^31 < 1 forces at most one integer;
   the count computes to exactly one here. ceil(p/q) = (p + q - 1) / q. *)
Theorem e10_unique_lift :
  (andb (Z.eqb ((N31 * TAU + POW31 - 1) / POW31) N)
        (Z.eqb (((N31 + 1) * TAU + POW31 - 1) / POW31
                - ((N31 * TAU + POW31 - 1) / POW31)) 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* e11: the 13th fractional digit of the anchor is 0: band13_lo = band12_lo * 10. *)
Theorem e11_band13_lo_extends_band12_lo : (Z.eqb BAND13_LO (BAND_LO * 10)) = true.
Proof. vm_compute. reflexivity. Qed.

(* e12: floor gap: band_lo - 7.1032 = 5334137/10^12 exactly (5.334137e-6). *)
Theorem e12_floor_gap_exact :
  (Z.eqb (BAND_LO - 71032 * POW8) 5334137) = true.
Proof. vm_compute. reflexivity. Qed.

(* e13: strict chain value face over the consumed anchors:
   7.10186 < 7.1032 < band_lo < floor31/10^31 and (floor31+1)/10^31 < band_hi. *)
Theorem e13_strict_chain_value_face :
  (andb (710186 * POW4 <? 71032 * POW5)
  (andb (71032 * POW12 <? BAND_LO * 10000)
  (andb (BAND_LO * POW31 <? N31 * POW12)
        ((N31 + 1) * POW12 <? BAND_HI * POW31)))) = true.
Proof. vm_compute. reflexivity. Qed.

(* e14: wound-account arithmetic facts (zt98 SHARED :16; zt75 verdict R2):
   36+2+1 = 39, 39 <> 45, 36+9 = 45, 48-45 = 3. *)
Theorem e14_b2_wound_arithmetic :
  (andb (Z.eqb (36 + 2 + 1) 39)
  (andb (negb (Z.eqb 39 45))
  (andb (Z.eqb (36 + 9) 45)
        (Z.eqb (48 - 45) 3)))) = true.
Proof. vm_compute. reflexivity. Qed.

(* e15: exact tail-difference prefix: (N*10^31 - tau*floor31) * 10^16 / tau
   = 2774345858211302, pinning the 2.774345858211302e-32 leading digits. *)
Theorem e15_tail_diff_prefix :
  (Z.eqb ((N * POW31 - TAU * N31) * 10 ^ 16 / TAU) 2774345858211302) = true.
Proof. vm_compute. reflexivity. Qed.

(* Assumption closure: every theorem must print "Closed under the global context". *)
Print Assumptions e01_band_lo_derivation.
Print Assumptions e02_band12_lo_lt_N_over_tau.
Print Assumptions e03_N_over_tau_lt_band12_hi.
Print Assumptions e04_N_over_tau_in_band13.
Print Assumptions e05_dp31_lift_identity.
Print Assumptions e06_tail_positive_proper.
Print Assumptions e07_gcd_N_tau_one.
Print Assumptions e08_tau_factorization.
Print Assumptions e09_farey_premise_tau.
Print Assumptions e10_unique_lift.
Print Assumptions e11_band13_lo_extends_band12_lo.
Print Assumptions e12_floor_gap_exact.
Print Assumptions e13_strict_chain_value_face.
Print Assumptions e14_b2_wound_arithmetic.
Print Assumptions e15_tail_diff_prefix.
