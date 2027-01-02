(* Mission. The least-q ladder extension to rungs 23/24 (ticket ZT2;
   registered as pi_norm_q3m_rungs2324). The q3m ladder closed form is the
   least q with 3^14 * q^20 >= 2^(36k-28), the limb-3 floor of the extended
   interval k (planb5_hesc18_assembly.v:476-478). The git-landed precedent
   module pi_norm_q3m_rungs1718 occupies rungs 15..18 (q3m_17 = 285818934,
   q3m_18 = 995279336, pi_norm_q3m_rungs1718.v:93-131). Parallel-wave
   modules pi_norm_q3m_rungs1920 (rungs 19/20) and pi_norm_q3m_rungs2122
   (rungs 21/22, heavy-route without .vo) are NOT depended upon by this
   module; instead, this module anchors directly on the git-landed precedent
   pi_norm_q3m_rungs1718 (re-pinning q3m_17 and q3m_18 with agreement bites
   against pi_norm_q3m_rungs1718.q3m_17 and pi_norm_q3m_rungs1718.q3m_18),
   independently RE-PINS rungs 21 and 22 via its own bisect machine
   (q3m_21 = 42024926628, q3m_22 = 146339294193) per the ZT2 ADJUST
   specification, and MINTS the next two rungs 23 and 24
   (q3m_23 = 509583019966, q3m_24 = 1774471140309) with per-instance floor
   and strict-minimality faces, the strict monotone growth chain over rungs
   21..24 with milli-ratio pins, the 3-rung bridge relation from precedent
   top q3m_18 to q3m_21, and the region-exit relation to the precedent-
   occupied face: every rung in 21..24 lies strictly above the git-landed
   precedent top rung q3m_18, so the extension window of this module sits
   disjointly above the precedent-occupied region and no claim of this
   module reaches below the rung-17 anchor boundary. *)
(* Dependencies. Rocq Stdlib (Arith, Bool, List, ZArith) plus read-only
   Requires from the certified closure base: LW0LeibWindow (the leiblw_Id
   Set-carried statement face), planb5_hesc18_assembly (the upstream q3m/bhi
   tables), the batch-1 precedent module pi_norm_phase582_arith (read-only,
   the boundary-adjacent rung family), the batch-2 precedent module
   pi_norm_q3m_ext (read-only under a plain Require, git-landed R1290), and
   the batch-3 precedent module pi_norm_q3m_rungs1718 (read-only under a
   plain Require, git-landed R1353, for the 17/18 re-pin agreement bites and
   the region-exit face; sandbox closure assembled from /tmp/pr1_reverify
   plus the certified batch-2/3 family .vo closure from W3-WT2/sbx, with
   all 135 dependency .vo verified at the Rocq 9.3 vo magic
   43 6f 71 21 00 01 60 bc before use; parallel-wave rungs1920 and
   rungs2122 are deliberately not Required). *)
(* References. Ticket ZT2 spec and ADJUST clauses (mint rungs 23/24 of the
   closed form 3^14*q^20 >= 2^(36k-28), pinned values + monotone face,
   independent of parallel waves 1920/2122, all vm_compute pinned; ADJUST
   clause (a): replace unary nat large-literal comparison in nc_table_copy
   with Z-scope comparison via Z.of_nat to eliminate multi-GB unary Peano
   expansion and abstract-large-number warnings; ADJUST clause (b):
   independently re-pin rungs 21/22 with own bisect machine since
   rungs2122 has no .vo while anchoring on git-landed rungs1718).
   Precedent module pi_norm_q3m_rungs1718.v, sbx copy lines 67-83 (the
   closed form and bisect machine this module re-lands verbatim in shape),
   lines 93-96 (rung definitions), lines 99-132 (exact and value faces this
   module re-pins 17/18 of), lines 141-148 (re-pin agreement bite shape),
   lines 158-192 (table faces), lines 205-212 (region-exit face shape this
   module re-lands on the git-landed precedent top q3m_18), lines 226-249
   (monotone growth face shape this module re-lands on rungs 21..24 plus
   the 18->21 bridge), lines 263-277 (NC face shape, adapted to Z-scope
   comparison in nc_table_copy_23 and nc_table_copy_24 per ADJUST clause
   (a)); pi_norm_q3m_ext.v sbx copy lines 96-145 (the 12..16 rung pins of
   the batch-2 precedent); pi_norm_phase582_arith.v sbx copy lines 62-122
   (closed form and 11..14 sentinel pins of the batch-1 precedent);
   planb5_hesc18_assembly.v lines 467-486 (upstream bhi/q3m tables, 12
   entries, top 558241), lines 528-530 (top entry pin); SHARED-PI-NORM
   sections 3-4 (face discipline, E-a anchor). *)
(* Constructivity. Zero assumption commands, zero escape hatches, zero
   real-number library imports; every statement face is Set-carried through
   leiblw_Id over boolean faces; all definitions and main faces close
   Defined (transparent). [PROVED] tags mark machine-checked arithmetic;
   [CONJECTURE] tags mark origin/mechanism talk, which carries no proof and
   claims none; no normality claim anywhere (E-a anchor). *)
(* Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q
   -Q <this sandbox> "" pi_norm_q3m_rungs2324.v  (Rocq 9.3 shim, wrapped
   with taskpolicy -c utility nice -n 10). The compile-red twin
   pi_norm_q3m_rungs2324_negred.v (one-point tamper of the rung-23 value
   pin) must fail with rc = 1 and must not produce a .vo. *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Bool List ZArith.
Import ListNotations.
Require Import LW0LeibWindow.
Require Import planb5_hesc18_assembly.
Require pi_norm_phase582_arith.
Require pi_norm_q3m_ext.
Require pi_norm_q3m_rungs1718.
Open Scope Z_scope.

(* ===== Section 1. The closed form and the bisect machine (precedent shape). ===== *)

(* [PROVED] GRADE: T. The limb-3 floor face at rung k: qfloor_ok k q holds
   iff 3^14 * q^20 >= 2^(36k-28) (qlim k). The integer ceil bound N_k and
   the fuel-driven bisect give an executable candidate for the least such q;
   per-instance exactness is NOT taken from any general invariant theorem -
   it is certified below by the floor face at the value plus the strict
   minimality face one step below, for each rung 17, 18, 21, 22, 23, 24
   individually. *)

Definition qlim (k : Z) : Z := 2 ^ (36 * k - 28).
Definition qfloor_ok (k q : Z) : bool := Z.leb (qlim k) (3 ^ 14 * q ^ 20).
Definition qceil_N (k : Z) : Z := (qlim k + 3 ^ 14 - 1) / 3 ^ 14.

Fixpoint bisect_q (fuel : nat) (lo hi k : Z) : Z :=
  match fuel with
  | O => lo
  | S f =>
      if Z.leb lo hi then
        if qfloor_ok k ((lo + hi) / 2)
        then bisect_q f lo ((lo + hi) / 2) k
        else bisect_q f ((lo + hi) / 2 + 1) hi k
      else lo
  end.

Definition qhi_bound (k : Z) : Z := 2 ^ ((36 * k - 28) / 20 + 1) + 1.
Definition q3m_of (k : Z) : Z := bisect_q 64 1 (qhi_bound k) k.

(* ===== Section 2. Anchor 17/18, re-pin 21/22, mint 23/24, region-exit. ===== *)

(* [PROVED] GRADE: T. Anchor rungs 17 and 18 reproduce the git-landed
   precedent top pi_norm_q3m_rungs1718; rungs 21 and 22 independently
   re-pin the intermediate pair (parallel-wave rungs2122 has no .vo, per
   ADJUST clause (b)); rungs 23 and 24 are the newly minted extension.
   Each rung carries the feasibility floor face at the value and the
   strict minimality face one step below; each value is pinned against its
   binary Z decimal literal. *)

Definition q3m_17 : Z := q3m_of 17.
Definition q3m_18 : Z := q3m_of 18.
Definition q3m_21 : Z := q3m_of 21.
Definition q3m_22 : Z := q3m_of 22.
Definition q3m_23 : Z := q3m_of 23.
Definition q3m_24 : Z := q3m_of 24.

(* GRADE: T *)
Example q3m_17_exact_ok :
  leiblw_Id (qfloor_ok 17 q3m_17 && Z.ltb (3 ^ 14 * (q3m_17 - 1) ^ 20) (qlim 17)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_exact_ok :
  leiblw_Id (qfloor_ok 18 q3m_18 && Z.ltb (3 ^ 14 * (q3m_18 - 1) ^ 20) (qlim 18)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_21_exact_ok :
  leiblw_Id (qfloor_ok 21 q3m_21 && Z.ltb (3 ^ 14 * (q3m_21 - 1) ^ 20) (qlim 21)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_22_exact_ok :
  leiblw_Id (qfloor_ok 22 q3m_22 && Z.ltb (3 ^ 14 * (q3m_22 - 1) ^ 20) (qlim 22)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_23_exact_ok :
  leiblw_Id (qfloor_ok 23 q3m_23 && Z.ltb (3 ^ 14 * (q3m_23 - 1) ^ 20) (qlim 23)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_24_exact_ok :
  leiblw_Id (qfloor_ok 24 q3m_24 && Z.ltb (3 ^ 14 * (q3m_24 - 1) ^ 20) (qlim 24)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_17_value_ok : leiblw_Id (Z.eqb q3m_17 285818934) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_value_ok : leiblw_Id (Z.eqb q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_21_value_ok : leiblw_Id (Z.eqb q3m_21 42024926628) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_22_value_ok : leiblw_Id (Z.eqb q3m_22 146339294193) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_23_value_ok : leiblw_Id (Z.eqb q3m_23 509583019966) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_24_value_ok : leiblw_Id (Z.eqb q3m_24 1774471140309) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Precedent agreement bites: the independently computed
   anchor rungs 17 and 18 bite the git-landed precedent module's pinned
   constants (pi_norm_q3m_rungs1718.v:127-131, its q3m_17 = 285818934 and
   q3m_18 = 995279336 value faces). The anchor is thus certified twice
   over: own-machine derivation plus agreement with the git-landed
   precedent. *)

(* GRADE: T *)
Example repin17_bite_ok :
  leiblw_Id (Z.eqb q3m_17 pi_norm_q3m_rungs1718.q3m_17) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example repin18_bite_ok :
  leiblw_Id (Z.eqb q3m_18 pi_norm_q3m_rungs1718.q3m_18) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. The upstream table cannot supply the extension: the
   planb5 q3m table has exactly 12 entries with default 0, so the readout
   at k = 21..24 is 0 (the mechanical no-claim-beyond-band-12 face, read at
   planb5_hesc18_assembly.v:479-486), while the top entry k = 12 pins
   558241 and the tiling adjacency q3m(12) = bhi(11) + 1 holds. The four
   consecutive rung values 21..24 bite the binary-Z decimal-literal
   transcription as a single face. *)

(* GRADE: T *)
Example table_top_12_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat)) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_21_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 21%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_22_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 22%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_23_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 23%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_24_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 24%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Definition q3m_rungs_derived : list Z := map q3m_of [21; 22; 23; 24].
Definition q3m_rungs_literal : list Z :=
  [42024926628; 146339294193; 509583019966; 1774471140309].

(* GRADE: T *)
Example q3m_rungs_table_ok :
  leiblw_Id (zlist_eqb q3m_rungs_derived q3m_rungs_literal) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example adjacency_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat))
                   (Z.of_nat (planb5_forced_bhi 11%nat) + 1)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Region-exit relation to the precedent-occupied face:
   the git-landed precedent module pi_norm_q3m_rungs1718 mints rungs up to
   its top rung 18 (q3m_18 = 995279336); every rung in this module's window
   (21, 22, 23, 24) lies strictly above that top rung, so the extension
   window of this module sits disjointly above the precedent-occupied
   region, and no claim of this module reaches below the rung-17 anchor
   boundary (nor claims occupation of the parallel-wave 19/20/21/22 slots).
   [CONJECTURE] the reading "the minted rungs continue the same least-q
   route into the region above the precedent top" is origin talk recorded
   WITHOUT any mechanism claim; the module lands the arithmetic ordering
   face only. *)

(* GRADE: T *)
Example above_precedent_top_ok :
  leiblw_Id (Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_21 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_22 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_23 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_24) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example precedent_top_value_ok :
  leiblw_Id (Z.eqb pi_norm_q3m_rungs1718.q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 3. The monotone growth face over rungs 21..24 and 18->21 bridge. ===== *)

(* [PROVED] GRADE: T. The rung-to-rung growth factor of the real floor
   x_k = (2^(36k-28) / 3^14)^(1/20) is exactly 2^(9/5), pinned inside
   (3.48, 3.49) via fifth powers, and its 3-rung bridge cube (2^(9/5))^3 =
   2^(27/5) is pinned inside (42.224, 42.225) via fifth powers; the strict
   chain 17 < 18 < 21 < 22 < 23 < 24 and the integer milli-band
   [3.47, 3.495] with the milli-ratio readouts 3482 are pinned on the exact
   consecutive rung values 21..23, together with the 3-rung bridge band
   [42.20, 42.25] and milli-ratio readout 42224 from q3m_18 to q3m_21.
   [CONJECTURE] any mechanism reading of the 3.48 constant for a band
   family is origin talk, NOT asserted here; this module lands arithmetic
   facts only. *)

(* GRADE: T *)
Example gamma_band_ok :
  leiblw_Id ((348 ^ 5 <? 512 * 100 ^ 5) && (512 * 100 ^ 5 <? 349 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_21_gamma_ok :
  leiblw_Id ((42224 ^ 5 <? 2 ^ 27 * 1000 ^ 5) && (2 ^ 27 * 1000 ^ 5 <? 42225 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Definition ratio_milli (k : Z) : Z := 1000 * q3m_of (k + 1) / q3m_of k.

(* GRADE: T *)
Example strict_chain_ok :
  leiblw_Id (Z.ltb q3m_17 q3m_18 && Z.ltb q3m_18 q3m_21 &&
             Z.ltb q3m_21 q3m_22 && Z.ltb q3m_22 q3m_23 &&
             Z.ltb q3m_23 q3m_24) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example rung_band_ok :
  leiblw_Id ((3470 * q3m_21 <=? 1000 * q3m_22) && (1000 * q3m_22 <=? 3495 * q3m_21) &&
             (3470 * q3m_22 <=? 1000 * q3m_23) && (1000 * q3m_23 <=? 3495 * q3m_22) &&
             (3470 * q3m_23 <=? 1000 * q3m_24) && (1000 * q3m_24 <=? 3495 * q3m_23)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example milli_pins_ok :
  leiblw_Id (Z.eqb (ratio_milli 21) 3482 && (Z.eqb (ratio_milli 22) 3482 &&
             Z.eqb (ratio_milli 23) 3482)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_21_milli_ok :
  leiblw_Id ((42200 * q3m_18 <=? 1000 * q3m_21) &&
             (1000 * q3m_21 <=? 42250 * q3m_18) &&
             Z.eqb (1000 * q3m_21 / q3m_18) 42224) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 4. Negative controls (designed-red faces, proven false here). ===== *)

(* [PROVED] GRADE: T. NC1/NC2 (below-floor at the new rungs): one step
   below q3m_23 and one step below q3m_24 both fail the limb-3 floor - that
   IS the leastness just certified. NC3 (value tamper): the off-by-one
   literal 509583019965 is not the rung-23 value. NC4/NC5 (table copy
   tamper, Z-scope per ADJUST clause (a)): the extension values 509583019966
   and 1774471140309 cannot be supplied by reading the upstream table at
   k = 23 or k = 24 (which returns 0); the comparison is carried out on
   binary Z via Z.of_nat rather than unary Peano nat literals, avoiding
   unary expansion and abstract-large-number warnings while testing exact
   inequality against the minted decimal values. Each face is PROVEN false
   in this module; the compile-red twin pi_norm_q3m_rungs2324_negred.v
   asserts the NC3 tamper on q3m_23_value_ok as true and must fail with
   rc = 1. *)

(* GRADE: T *)
Example nc_below_floor_23 : leiblw_Id (qfloor_ok 23 509583019965) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_below_floor_24 : leiblw_Id (qfloor_ok 24 1774471140308) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_value_tamper_23 : leiblw_Id (Z.eqb q3m_23 509583019965) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_23 :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 23%nat)) 509583019966) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_24 :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 24%nat)) 1774471140309) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 5. Tail audit: Print Assumptions per main face. ===== *)

Print Assumptions q3m_17_exact_ok.
Print Assumptions q3m_18_exact_ok.
Print Assumptions q3m_21_exact_ok.
Print Assumptions q3m_22_exact_ok.
Print Assumptions q3m_23_exact_ok.
Print Assumptions q3m_24_exact_ok.
Print Assumptions q3m_17_value_ok.
Print Assumptions q3m_18_value_ok.
Print Assumptions q3m_21_value_ok.
Print Assumptions q3m_22_value_ok.
Print Assumptions q3m_23_value_ok.
Print Assumptions q3m_24_value_ok.
Print Assumptions repin17_bite_ok.
Print Assumptions repin18_bite_ok.
Print Assumptions table_top_12_ok.
Print Assumptions table_exhaust_21_ok.
Print Assumptions table_exhaust_22_ok.
Print Assumptions table_exhaust_23_ok.
Print Assumptions table_exhaust_24_ok.
Print Assumptions q3m_rungs_table_ok.
Print Assumptions adjacency_ok.
Print Assumptions above_precedent_top_ok.
Print Assumptions precedent_top_value_ok.
Print Assumptions gamma_band_ok.
Print Assumptions bridge_18_21_gamma_ok.
Print Assumptions strict_chain_ok.
Print Assumptions rung_band_ok.
Print Assumptions milli_pins_ok.
Print Assumptions bridge_18_21_milli_ok.
Print Assumptions nc_below_floor_23.
Print Assumptions nc_below_floor_24.
Print Assumptions nc_value_tamper_23.
Print Assumptions nc_table_copy_23.
Print Assumptions nc_table_copy_24.
