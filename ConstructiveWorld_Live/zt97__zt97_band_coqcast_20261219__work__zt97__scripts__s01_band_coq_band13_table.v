(* zt97__zt97_band_coqcast_20261219__work__zt97__scripts__s01_band_coq_band13_table.v - return-package statement face, push61 batch. *)
(* Mission. Carry the transcribed statement face as landed; content untouched. *)
(* Dependencies. From Stdlib Require Import ZArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" zt97__zt97_band_coqcast_20261219__work__zt97__scripts__s01_band_coq_band13_table.v *)
(* s01-band-coq_band13_table.v
   Purpose: 13dp tight-band Coq comparison leg (seat s01-band-coq, wave zt97-prior batch).
   Interface: machine-verified Z-arithmetic comparison table pinning the 13dp band
     (71032053341370/10^13, 71032053341371/10^13) against the ZZ2020 31-digit anchor
     floor31 = 71032053341370017275057734228103 and the SHARED 12dp band.
   Dependencies: Rocq 9.3.0 ZArith only (no axioms, no lia, no Q files).
   Evidence: mirrors the Fraction battery s01-band-coq_band13_machine.py checks
     c1..c12 (same comparisons, second implementation, row-for-row agreement).
   Exit: compile green under rocq 9.3 (vo magic 60bc) + Print Assumptions Closed
     on every theorem + verify_vo four-piece verdict.
*)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* Anchors, exact, from SHARED-zt97-prior batch.md section 0.
   floor31 is the ZZ2020 published 31-digit truncation of mu = 1 + sigma/tau:
   floor31 = floor(mu * 10^31), digits byte-identical to piu_zz_constants.v:82
   as mirrored in card mu-gap-verdict-prior batch.md. *)
Definition floor31 : Z := 71032053341370017275057734228103.

(* 13dp tightened band edges as scaled integers: band13_lo/10^13 = 7.1032053341370,
   band13_hi/10^13 = 7.1032053341371. *)
Definition band13_lo : Z := 71032053341370.
Definition band13_hi : Z := 71032053341371.

(* SHARED 12dp band edges: 7.103205334137 and 7.103205334138. *)
Definition band12_lo : Z := 7103205334137.
Definition band12_hi : Z := 7103205334138.

(* Powers of ten used as cross-scales, computed by Z.pow (no hand-typed zeros). *)
Definition pow12 : Z := 10 ^ 12.
Definition pow13 : Z := 10 ^ 13.
Definition pow18 : Z := 10 ^ 18.
Definition pow19 : Z := 10 ^ 19.
Definition pow31 : Z := 10 ^ 31.

(* c1: 13dp band lower edge <= anchor rational (cross-scale 10^18 = 10^31/10^13). *)
Theorem t_c1_band13_lo_le_floor31 :
  (band13_lo * pow18 <=? floor31) = true.
Proof. vm_compute. reflexivity. Qed.

(* c2: anchor rational < 13dp band upper edge. *)
Theorem t_c2_floor31_lt_band13_hi :
  (floor31 <? band13_hi * pow18) = true.
Proof. vm_compute. reflexivity. Qed.

(* c3: the anchor rational lies inside the 13dp tightened band. *)
Theorem t_c3_floor31_in_band13 :
  (andb (band13_lo * pow18 <=? floor31) (floor31 <? band13_hi * pow18)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c4: the 13dp band nests inside the SHARED 12dp band, both edges. *)
Theorem t_c4_band13_subset_band12 :
  (andb (band12_lo * pow13 <=? band13_lo * pow12) (band13_hi * pow12 <=? band12_hi * pow13)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c5: strict-chain constant 7.1032 < 13dp band lower edge (strict). *)
Theorem t_c5_71032_lt_band13_lo :
  (71032 * pow13 <? band13_lo * 10000) = true.
Proof. vm_compute. reflexivity. Qed.

(* c6: the tightened band width is exactly one 13dp quantum (10^-13). *)
Theorem t_c6_band13_width_one_quantum :
  (Z.eqb (band13_hi - band13_lo) 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* c7: 13dp truncation derivation: floor31 / 10^18 = band13_lo (31 - 18 = 13 digits). *)
Theorem t_c7_floor13_derivation :
  (Z.eqb (floor31 / pow18) band13_lo) = true.
Proof. vm_compute. reflexivity. Qed.

(* c8: the dropped remainder is a proper 18-digit tail. *)
Theorem t_c8_floor13_remainder :
  (floor31 mod pow18 <? pow18) = true.
Proof. vm_compute. reflexivity. Qed.

(* c9: the anchor rational lies inside the SHARED 12dp band (anchor consistency). *)
Theorem t_c9_floor31_in_band12 :
  (andb (band12_lo * pow19 <=? floor31) (floor31 <? band12_hi * pow19)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c10: strict-chain mu-side frame: 7.10186 < mu and 7.1032 < mu. *)
Theorem t_c10_strict_frame_mu_fragment :
  (andb (710186 * pow31 <? floor31 * 100000) (71032 * pow31 <? floor31 * 10000)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c11: the tightened lower edge extends the 12dp lower edge by one zero digit
   (the 13th fractional digit of mu is 0). *)
Theorem t_c11_band13_lo_extends_band12_lo :
  (Z.eqb band13_lo (band12_lo * 10)) = true.
Proof. vm_compute. reflexivity. Qed.

(* c12: 7.1032 sits below the band floor by exactly 5.334137e-6, i.e.
   band13_lo * 10^4 - 71032 * 10^13 = 5334137 * 10^5 at the common 10^17 scale. *)
Theorem t_c12_71032_below_floor_distance :
  (Z.eqb (band13_lo * 10000 - 71032 * pow13) 533413700000) = true.
Proof. vm_compute. reflexivity. Qed.

(* Assumption closure: every theorem must print "Closed under the global context". *)
Print Assumptions t_c1_band13_lo_le_floor31.
Print Assumptions t_c2_floor31_lt_band13_hi.
Print Assumptions t_c3_floor31_in_band13.
Print Assumptions t_c4_band13_subset_band12.
Print Assumptions t_c5_71032_lt_band13_lo.
Print Assumptions t_c6_band13_width_one_quantum.
Print Assumptions t_c7_floor13_derivation.
Print Assumptions t_c8_floor13_remainder.
Print Assumptions t_c9_floor31_in_band12.
Print Assumptions t_c10_strict_frame_mu_fragment.
Print Assumptions t_c11_band13_lo_extends_band12_lo.
Print Assumptions t_c12_71032_below_floor_distance.
