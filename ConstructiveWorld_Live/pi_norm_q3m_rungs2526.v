(* Mission. The least-q ladder extension to rungs 25/26 (ticket UT2;
   registered as pi_norm_q3m_rungs2526). The q3m ladder closed form is the
   least q with 3^14 * q^20 >= 2^(36k-28), the limb-3 floor of the extended
   interval k (planb5_hesc18_assembly.v:476-478). The git-landed main
   precedents at b4e11282 are pi_norm_phase582_arith (#R1285, rungs 11..14),
   pi_norm_q3m_ext (#R1290, rungs 12..16), and pi_norm_q3m_rungs1718 (#R1353,
   rungs 15..18: q3m_17 = 285818934, q3m_18 = 995279336,
   pi_norm_q3m_rungs1718.v:93-131). Boundary ledger of unmerged parallel-wave
   modules (none of which is Required here): local unpushed
   pi_norm_q3m_rungs1920 (rungs 19/20, unary nat stalled rocqchk 837s), local
   unpushed pi_norm_q3m_rungs2122 (rungs 21/22, HEAVY-ROUTE SIGKILL rc=137
   without .vo), and W6 ZT2 pi_norm_q3m_rungs2324 pushed to remote unmerged
   branch supply/prbatch-mac-b2=e3f7e338 (#R1369-271d1aa7, GREEN coqc 3.01s /
   rocqchk 44.35s Axioms none / PA 34/34, occupying rungs 21..24:
   q3m_21 = 42024926628, q3m_22 = 146339294193, q3m_23 = 509583019966,
   q3m_24 = 1774471140309). Anchoring directly on git-landed
   pi_norm_q3m_rungs1718 (re-pinning q3m_17 and q3m_18 with agreement bites
   against pi_norm_q3m_rungs1718.q3m_17 and pi_norm_q3m_rungs1718.q3m_18),
   this module independently RE-PINS rungs 23 and 24 via its own bisect
   machine (q3m_23 = 509583019966, q3m_24 = 1774471140309) and MINTS the next
   two rungs 25 and 26 (q3m_25 = 6179067402992, q3m_26 = 21516762433276) with
   per-instance floor and strict-minimality faces, the strict monotone growth
   chain over rungs 23..26 with milli-ratio pins, the 5-rung bridge relation
   from git-landed precedent top q3m_18 to q3m_23, and the dual region-exit
   relation: every newly minted rung (25, 26) sits strictly above W6
   rungs2324 top q3m_24 = 1774471140309 (ADJUST clause (a)), and every rung
   in this module's window (23..26) sits strictly above git-landed precedent
   top q3m_18 = 995279336, so the extension window sits disjointly above both
   boundaries and no claim reaches below the rung-17 anchor boundary. *)
(* Dependencies. Rocq Stdlib (Arith, Bool, List, ZArith) plus read-only
   Requires ONLY from the git-landed main closure: LW0LeibWindow (the
   leiblw_Id Set-carried statement face), planb5_hesc18_assembly (the
   upstream q3m/bhi tables), the batch-1 precedent module
   pi_norm_phase582_arith (read-only, git-landed R1285), the batch-2
   precedent module pi_norm_q3m_ext (read-only under a plain Require,
   git-landed R1290), and the batch-3 precedent module pi_norm_q3m_rungs1718
   (read-only under a plain Require, git-landed R1353, for the 17/18 re-pin
   agreement bites and the precedent region-exit face; sandbox closure
   assembled from /tmp/pr1_reverify plus the certified batch-2/3 family .vo
   closure from w3-WT2/sbx, with all 135 dependency .vo verified at the Rocq
   9.3 vo magic 43 6f 71 21 00 01 60 bc before use; unmerged parallel-wave
   modules rungs1920, rungs2122, and rungs2324 are deliberately NOT
   Required). *)
(* References. Ticket UT2 spec and ADJUST clauses (mint rungs 25/26 of the
   closed form 3^14*q^20 >= 2^(36k-28), pinned values + monotone face +
   milli-ratio pins, independent of parallel waves 1920/2122/2324, all
   vm_compute pinned; ADJUST clause (a): boundary ledger records W6
   pi_norm_q3m_rungs2324 at e3f7e338#R1369 occupying rungs 21..24 and
   region-exit stands strictly above q3m_24 = 1774471140309; ADJUST clause
   (b): forbid Require of unmerged rungs1920/rungs2122/rungs2324, Require
   only main-landed closure, independently re-pin rungs 23/24 via own bisect
   machine, mint rungs 25/26 + monotone chain + milli-ratio pins; ADJUST
   clause (c): nc_table_copy_25 and nc_table_copy_26 use binary Z-domain
   comparison via Z.of_nat with zero unary %nat large literals).
   Precedent module pi_norm_q3m_rungs1718.v, sbx copy lines 67-83 (closed
   form and bisect machine re-landed verbatim in shape), lines 93-96 (rung
   definitions), lines 99-132 (exact and value faces this module re-pins
   17/18 of), lines 141-148 (re-pin agreement bite shape), lines 158-192
   (table faces), lines 205-212 (region-exit face shape), lines 226-249
   (monotone growth face shape); pi_norm_q3m_ext.v sbx copy lines 96-145
   (12..16 rung pins); pi_norm_phase582_arith.v sbx copy lines 62-122 (closed
   form and 11..14 sentinel pins); planb5_hesc18_assembly.v lines 467-486
   (upstream bhi/q3m tables, 12 entries, top 558241), lines 528-530 (top
   entry pin); W6 ZT2 pi_norm_q3m_rungs2324.v (e3f7e338#R1369, rungs 21..24,
   Z-scope NC pattern and independent anchoring); SHARED-PI-NORM sections 3-4
   (face discipline, E-a anchor). *)
(* Constructivity. Zero assumption commands, zero escape hatches, zero
   real-number library imports; every statement face is Set-carried through
   leiblw_Id over boolean faces; all definitions and main faces close
   Defined (transparent). [PROVED] tags mark machine-checked arithmetic;
   [CONJECTURE] tags mark origin/mechanism talk, which carries no proof and
   claims none; no normality claim anywhere (E-a anchor). *)
(* Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q
   -Q <this sandbox> "" pi_norm_q3m_rungs2526.v  (Rocq 9.3 shim, wrapped
   with taskpolicy -c utility nice -n 10). The compile-red twin
   pi_norm_q3m_rungs2526_negred.v (one-point tamper of the rung-25 value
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
   minimality face one step below, for each rung 17, 18, 23, 24, 25, 26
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

(* ===== Section 2. Anchor 17/18, re-pin 23/24, mint 25/26, region-exit. ===== *)

(* [PROVED] GRADE: T. Anchor rungs 17 and 18 reproduce the git-landed
   precedent top pi_norm_q3m_rungs1718; rungs 23 and 24 independently
   re-pin the W6 ZT2 boundary pair (e3f7e338#R1369, unmerged to main and
   therefore not Required, per ADJUST clause (b)); rungs 25 and 26 are the
   newly minted extension. Each rung carries the feasibility floor face at
   the value and the strict minimality face one step below; each value is
   pinned against its binary Z decimal literal. *)

Definition q3m_17 : Z := q3m_of 17.
Definition q3m_18 : Z := q3m_of 18.
Definition q3m_23 : Z := q3m_of 23.
Definition q3m_24 : Z := q3m_of 24.
Definition q3m_25 : Z := q3m_of 25.
Definition q3m_26 : Z := q3m_of 26.

(* GRADE: T *)
Example q3m_17_exact_ok :
  leiblw_Id (qfloor_ok 17 q3m_17 && Z.ltb (3 ^ 14 * (q3m_17 - 1) ^ 20) (qlim 17)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_exact_ok :
  leiblw_Id (qfloor_ok 18 q3m_18 && Z.ltb (3 ^ 14 * (q3m_18 - 1) ^ 20) (qlim 18)) true.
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
Example q3m_25_exact_ok :
  leiblw_Id (qfloor_ok 25 q3m_25 && Z.ltb (3 ^ 14 * (q3m_25 - 1) ^ 20) (qlim 25)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_26_exact_ok :
  leiblw_Id (qfloor_ok 26 q3m_26 && Z.ltb (3 ^ 14 * (q3m_26 - 1) ^ 20) (qlim 26)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_17_value_ok : leiblw_Id (Z.eqb q3m_17 285818934) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_value_ok : leiblw_Id (Z.eqb q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_23_value_ok : leiblw_Id (Z.eqb q3m_23 509583019966) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_24_value_ok : leiblw_Id (Z.eqb q3m_24 1774471140309) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_25_value_ok : leiblw_Id (Z.eqb q3m_25 6179067402992) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_26_value_ok : leiblw_Id (Z.eqb q3m_26 21516762433276) true.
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
   at k = 23..26 is 0 (the mechanical no-claim-beyond-band-12 face, read at
   planb5_hesc18_assembly.v:479-486), while the top entry k = 12 pins
   558241 and the tiling adjacency q3m(12) = bhi(11) + 1 holds. The four
   consecutive rung values 23..26 bite the binary-Z decimal-literal
   transcription as a single face. *)

(* GRADE: T *)
Example table_top_12_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat)) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_23_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 23%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_24_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 24%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_25_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 25%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_26_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 26%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Definition q3m_rungs_derived : list Z := map q3m_of [23; 24; 25; 26].
Definition q3m_rungs_literal : list Z :=
  [509583019966; 1774471140309; 6179067402992; 21516762433276].

(* GRADE: T *)
Example q3m_rungs_table_ok :
  leiblw_Id (zlist_eqb q3m_rungs_derived q3m_rungs_literal) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example adjacency_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat))
                   (Z.of_nat (planb5_forced_bhi 11%nat) + 1)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Region-exit relation to both the W6 parallel-wave
   boundary (ADJUST clause (a)) and the git-landed main precedent: W6 ZT2
   pi_norm_q3m_rungs2324 (remote unmerged branch
   supply/prbatch-mac-b2=e3f7e338#R1369) occupies rungs 21..24 up to its top
   rung q3m_24 = 1774471140309; both newly minted rungs (25, 26) lie
   strictly above 1774471140309 (and above this module's independently
   re-pinned q3m_24). Moreover, the git-landed precedent module
   pi_norm_q3m_rungs1718 mints rungs up to its top rung 18
   (q3m_18 = 995279336); every rung in this module's window (23, 24, 25, 26)
   lies strictly above that git-landed top rung, so the extension window
   sits disjointly above both the W6 rungs2324 boundary and the git-landed
   precedent region, and no claim reaches below the rung-17 anchor boundary
   (nor claims occupation of the parallel-wave 19/20/21/22/23/24 slots).
   [CONJECTURE] the reading "the minted rungs continue the same least-q
   route into the region above the W6 rungs2324 and git-landed precedent
   tops" is origin talk recorded WITHOUT any mechanism claim; the module
   lands the arithmetic ordering face only. *)

(* GRADE: T *)
Example above_w6_2324_top_ok :
  leiblw_Id (Z.ltb 1774471140309 q3m_25 &&
             Z.ltb 1774471140309 q3m_26 &&
             Z.ltb q3m_24 q3m_25 &&
             Z.ltb q3m_24 q3m_26) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example above_precedent_top_ok :
  leiblw_Id (Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_23 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_24 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_25 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_26) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example precedent_top_value_ok :
  leiblw_Id (Z.eqb pi_norm_q3m_rungs1718.q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 3. The monotone growth face over rungs 23..26 and 18->23 bridge. ===== *)

(* [PROVED] GRADE: T. The rung-to-rung growth factor of the real floor
   x_k = (2^(36k-28) / 3^14)^(1/20) is exactly 2^(9/5), pinned inside
   (3.48, 3.49) via fifth powers, and its 5-rung bridge fifth power
   (2^(9/5))^5 = 2^9 = 512 satisfies (512 * 1000)^5 = 2^45 * 1000^5, pinned
   inside (511.999, 512.001) via fifth powers; the strict chain
   17 < 18 < 23 < 24 < 25 < 26 and the integer milli-band [3.47, 3.495]
   with the milli-ratio readouts 3482 are pinned on the exact consecutive
   rung values 23..26, together with the 5-rung bridge band [511.990,
   512.010] and milli-ratio readout 511999 from q3m_18 to q3m_23.
   [CONJECTURE] any mechanism reading of the 3.48 constant for a band
   family is origin talk, NOT asserted here; this module lands arithmetic
   facts only. *)

(* GRADE: T *)
Example gamma_band_ok :
  leiblw_Id ((348 ^ 5 <? 512 * 100 ^ 5) && (512 * 100 ^ 5 <? 349 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_23_gamma_ok :
  leiblw_Id ((511999 ^ 5 <? 2 ^ 45 * 1000 ^ 5) && (2 ^ 45 * 1000 ^ 5 <? 512001 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Definition ratio_milli (k : Z) : Z := 1000 * q3m_of (k + 1) / q3m_of k.

(* GRADE: T *)
Example strict_chain_ok :
  leiblw_Id (Z.ltb q3m_17 q3m_18 && Z.ltb q3m_18 q3m_23 &&
             Z.ltb q3m_23 q3m_24 && Z.ltb q3m_24 q3m_25 &&
             Z.ltb q3m_25 q3m_26) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example rung_band_ok :
  leiblw_Id ((3470 * q3m_23 <=? 1000 * q3m_24) && (1000 * q3m_24 <=? 3495 * q3m_23) &&
             (3470 * q3m_24 <=? 1000 * q3m_25) && (1000 * q3m_25 <=? 3495 * q3m_24) &&
             (3470 * q3m_25 <=? 1000 * q3m_26) && (1000 * q3m_26 <=? 3495 * q3m_25)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example milli_pins_ok :
  leiblw_Id (Z.eqb (ratio_milli 23) 3482 && (Z.eqb (ratio_milli 24) 3482 &&
             Z.eqb (ratio_milli 25) 3482)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_23_milli_ok :
  leiblw_Id ((511990 * q3m_18 <=? 1000 * q3m_23) &&
             (1000 * q3m_23 <=? 512010 * q3m_18) &&
             Z.eqb (1000 * q3m_23 / q3m_18) 511999) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 4. Negative controls (designed-red faces, proven false here). ===== *)

(* [PROVED] GRADE: T. NC1/NC2 (below-floor at the new rungs): one step
   below q3m_25 and one step below q3m_26 both fail the limb-3 floor - that
   IS the leastness just certified. NC3 (value tamper): the off-by-one
   literal 6179067402991 is not the rung-25 value. NC4/NC5 (table copy
   tamper, Z-domain binary comparison per ADJUST clause (c)): the extension
   values 6179067402992 and 21516762433276 cannot be supplied by reading the
   upstream table at k = 25 or k = 26 (which returns 0); the comparison is
   carried out strictly on binary Z via Z.of_nat rather than unary Peano
   %nat large literals, preventing unary expansion and abstract-large-number
   warnings while testing exact inequality against the minted decimal
   values. Each face is PROVEN false in this module; the compile-red twin
   pi_norm_q3m_rungs2526_negred.v asserts the NC3 tamper on q3m_25_value_ok
   as true and must fail with rc = 1. *)

(* GRADE: T *)
Example nc_below_floor_25 : leiblw_Id (qfloor_ok 25 6179067402991) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_below_floor_26 : leiblw_Id (qfloor_ok 26 21516762433275) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_value_tamper_25 : leiblw_Id (Z.eqb q3m_25 6179067402991) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_25 :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 25%nat)) 6179067402992) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_26 :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 26%nat)) 21516762433276) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 5. Tail audit: Print Assumptions per main face. ===== *)

Print Assumptions q3m_17_exact_ok.
Print Assumptions q3m_18_exact_ok.
Print Assumptions q3m_23_exact_ok.
Print Assumptions q3m_24_exact_ok.
Print Assumptions q3m_25_exact_ok.
Print Assumptions q3m_26_exact_ok.
Print Assumptions q3m_17_value_ok.
Print Assumptions q3m_18_value_ok.
Print Assumptions q3m_23_value_ok.
Print Assumptions q3m_24_value_ok.
Print Assumptions q3m_25_value_ok.
Print Assumptions q3m_26_value_ok.
Print Assumptions repin17_bite_ok.
Print Assumptions repin18_bite_ok.
Print Assumptions table_top_12_ok.
Print Assumptions table_exhaust_23_ok.
Print Assumptions table_exhaust_24_ok.
Print Assumptions table_exhaust_25_ok.
Print Assumptions table_exhaust_26_ok.
Print Assumptions q3m_rungs_table_ok.
Print Assumptions adjacency_ok.
Print Assumptions above_w6_2324_top_ok.
Print Assumptions above_precedent_top_ok.
Print Assumptions precedent_top_value_ok.
Print Assumptions gamma_band_ok.
Print Assumptions bridge_18_23_gamma_ok.
Print Assumptions strict_chain_ok.
Print Assumptions rung_band_ok.
Print Assumptions milli_pins_ok.
Print Assumptions bridge_18_23_milli_ok.
Print Assumptions nc_below_floor_25.
Print Assumptions nc_below_floor_26.
Print Assumptions nc_value_tamper_25.
Print Assumptions nc_table_copy_25.
Print Assumptions nc_table_copy_26.
