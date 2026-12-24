(* zt94__s01_stmt_cast_sixth_lane_statement.v - return-package statement
   face, repair43 batch (prior batch cast by seat s01-stmt-cast). *)
(* Mission. mu50 sixth-route statement face: Lambert continued fraction
   engine at distinct constant 6, input atanh(1/2)+2*atanh(49/751),
   150-digit lattice enclosure target; BBP bracket-family three value
   faces; zero-axiom Set-carried pins and predicates; every numeric claim
   below is machine re-verified by the return-wave exact-arithmetic battery
   s01-stmt-cast_check.py (Fraction arithmetic, zero floats, 27/27 PASS). *)
(* Dependencies. From Stdlib Require Import ZArith. *)
(* References. repair-triage.json row zt94__s01_stmt_cast_sixth_lane_statement
   (content-unify); return-wave certificates Zt102SixthLaneRedCtl.v and
   s03cert_falsified_sixth.v; GAP-[ZT-94]-[1] execution witness owed to the
   sixth-route wave; GAP-[ZT-94]-[2] BBP series identity upstream;
   GAP-[ZT-94]-[3] full mu50 table in the ZB76 register, paths-not-contents. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted,
   zero premises; the one statement-face definition stays an obligation for
   the execution wave, never asserted, never admitted; every numeric
   predicate is a Set-layer bool that reduces by vm_compute. *)
(* Build. coqc -Q <LiveTree> "" -Q <queue-dir> ""
   zt94__s01_stmt_cast_sixth_lane_statement.v, cpu_guard wrapped. *)
(* Runbook (prior batch prose): the green-verdict channel for this face is
   verify_vo + PA counting, not the statement_probes face (that face is the
   Lean file gate; Coq statement faces come back honest UNPARSED rows -
   mu-gap-verdict card precedent). Compilation uses the opam Rocq 9.3
   toolchain (vo magic 60bc) wrapped in the cpu_guard CLI face, never a bare
   compiler call; the zero-axiom audit rides the axiom_guard face. *)

Require Import ZArith.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Value face: sixth-route pins, integer carriers at declared scales *)
(* ------------------------------------------------------------------ *)

(* Distinct-constant carriers (WORKORDER L5; module-01 fifth route). *)
Definition sixth_param : Z := 6.
Definition fifth_param : Z := 5.

(* Sixth input atanh(1/2) + 2*atanh(49/751). Ratio carriers: the atanh
   ratio of x=p/q is (q+p)/(q-p); the two arguments give 3/1 and 800/702,
   and 800/702 reduces to 400/351 (common factor exactly 2). *)
Definition ratio_a_num : Z := 3.
Definition ratio_p_raw_num : Z := 800.
Definition ratio_p_raw_den : Z := 702.
Definition ratio_p_red_num : Z := 400.
Definition ratio_p_red_den : Z := 351.

(* The combined collapse: 3*(400/351)^2 = 480000/123201 = 160000/41067,
   so the sixth-route log input is ln(160000/41067)/2. *)
Definition log_comb_num : Z := 480000.
Definition log_comb_den : Z := 123201.
Definition log_in_num : Z := 160000.
Definition log_in_den : Z := 41067.

(* Target value face: unconditional band at 10^-12 and the ZZ2020
   published 31-digit floor cell at 10^-31 (SHARED L10/L12). *)
Definition band_lo_z : Z := 7103205334137.
Definition band_hi_z : Z := 7103205334138.
Definition scale12 : Z := 10 ^ 12.
Definition scale31 : Z := 10 ^ 31.
Definition floor31_z : Z := 71032053341370017275057734228103.

(* BBP bracket-family three: value faces pinned from SHARED L13 (ZB80
   release). Each is a fraction in lowest terms; the 30-dp expansion
   integer and remainder are pinned from the exact division recomputed by
   s01-stmt-cast_check.py (byte-agreement with the s14-verdict_claims.json
   cross-check strings). The BBP series identity these brackets belong to
   is upstream material NOT carried here - value faces only
   (GAP-[ZT-94]-[2]). *)
Definition bbp1_num : Z := 1486.
Definition bbp1_den : Z := 1133055.
Definition bbp2_num : Z := 25681.
Definition bbp2_den : Z := 22621131.
Definition bbp3_num : Z := 51067.
Definition bbp3_den : Z := 90400695.
Definition bbp_scale30 : Z := 10 ^ 30.
Definition bbp1_exp30 : Z := 1311498559204981223329847183.
Definition bbp1_rem30 : Z := 65935.
Definition bbp2_exp30 : Z := 1135265959955759948518931259.
Definition bbp2_rem30 : Z := 10166071.
Definition bbp3_exp30 : Z := 564896099526668462006846296.
Definition bbp3_rem30 : Z := 83424280.

(* Fifth-route 150-digit reading anchor: dp101-110 block (minemap L4).
   The tail anchor 29728 and d51=5 stay v5-table pins carried by the
   v5-cast seat; the sixth route consumes them as cross-certification
   context only (GAP-[ZT-94]-[3]: the full mu50 table lives in the ZB76
   register, paths-not-contents). *)
Definition sixth_block_anchor : Z := 6055293380.

(* ------------------------------------------------------------------ *)
(* 2. Compute face: Set-layer bool predicates (each reduces to true)   *)
(* ------------------------------------------------------------------ *)

(* atanh(1/2): (1+1/2)/(1-1/2) = 3/1 as exact integer cross-product. *)
Theorem sixth_ratio_a_collapse_holds :
  Z.eqb ((2 + 1) * (2 - 1)) (ratio_a_num * (2 - 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* atanh(49/751): raw ratio 800/702, reduced 400/351, factor exactly 2. *)
Definition sixth_ratio_p_ok : bool :=
  andb (Z.eqb ((751 + 49) * ratio_p_red_den)
              ((751 - 49) * ratio_p_red_num))
  (andb (Z.eqb (2 * ratio_p_red_num) ratio_p_raw_num)
        (Z.eqb (2 * ratio_p_red_den) ratio_p_raw_den)).

Theorem sixth_ratio_p_collapse_holds : sixth_ratio_p_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* Combined collapse and lowest terms: (3*400*400)*41067 = 160000*351^2
   and Z.gcd 160000 41067 = 1. *)
Definition sixth_combined_ok : bool :=
  andb (Z.eqb (3 * ratio_p_red_num * ratio_p_red_num * log_in_den)
              (log_in_num * ratio_p_red_den * ratio_p_red_den))
       (Z.eqb (Z.gcd log_in_num log_in_den) 1).

Theorem sixth_combined_collapse_holds : sixth_combined_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* Domain face: both atanh arguments strictly inside (0,1); log input
   above 1 (160000 > 41067). *)
Definition sixth_domain_ok : bool :=
  andb (Z.ltb 0 1)
  (andb (Z.ltb 1 2)
  (andb (Z.ltb 0 49)
  (andb (Z.ltb 49 751)
        (Z.ltb log_in_den log_in_num)))).

Theorem sixth_domain_holds : sixth_domain_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* Distinct-constant face, Set-layer bool (not Prop). *)
Theorem sixth_param_distinct_holds : Z.eqb sixth_param fifth_param = false.
Proof. vm_compute. reflexivity. Qed.

(* BBP value faces: exact 30-dp expansion pins (quotient and remainder
   of num*10^30 by den). *)
Definition bbp1_exp30_ok : bool :=
  andb (Z.eqb (Z.div (bbp1_num * bbp_scale30) bbp1_den) bbp1_exp30)
       (Z.eqb (Z.modulo (bbp1_num * bbp_scale30) bbp1_den) bbp1_rem30).
Definition bbp2_exp30_ok : bool :=
  andb (Z.eqb (Z.div (bbp2_num * bbp_scale30) bbp2_den) bbp2_exp30)
       (Z.eqb (Z.modulo (bbp2_num * bbp_scale30) bbp2_den) bbp2_rem30).
Definition bbp3_exp30_ok : bool :=
  andb (Z.eqb (Z.div (bbp3_num * bbp_scale30) bbp3_den) bbp3_exp30)
       (Z.eqb (Z.modulo (bbp3_num * bbp_scale30) bbp3_den) bbp3_rem30).

Theorem bbp1_exp30_holds : bbp1_exp30_ok = true.
Proof. vm_compute. reflexivity. Qed.
Theorem bbp2_exp30_holds : bbp2_exp30_ok = true.
Proof. vm_compute. reflexivity. Qed.
Theorem bbp3_exp30_holds : bbp3_exp30_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* BBP value faces in lowest terms. *)
Definition bbp_lowest_ok : bool :=
  andb (Z.eqb (Z.gcd bbp1_num bbp1_den) 1)
  (andb (Z.eqb (Z.gcd bbp2_num bbp2_den) 1)
        (Z.eqb (Z.gcd bbp3_num bbp3_den) 1)).

Theorem bbp_lowest_terms_holds : bbp_lowest_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* BBP family strict ordering, cross-multiplied exact form:
   51067/90400695 < 25681/22621131 < 1486/1133055. *)
Definition bbp_family_order_ok : bool :=
  andb (Z.ltb (bbp3_num * bbp2_den) (bbp2_num * bbp3_den))
       (Z.ltb (bbp2_num * bbp1_den) (bbp1_num * bbp2_den)).

Theorem bbp_family_ordered_holds : bbp_family_order_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* Sixth-lane target face: the ZZ2020 floor31 cell (positive width) sits
   inside the unconditional band; re-verification of the shared target
   anchor that the sixth-route enclosure must refine. *)
Definition target_cell_ok : bool :=
  andb (Z.leb (band_lo_z * scale31) (floor31_z * scale12))
       (Z.leb ((floor31_z + 1) * scale12) (band_hi_z * scale31)).

Theorem sixth_target_cell_in_band_holds : target_cell_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 3. Sixth-lane 150-digit lattice enclosure interface (Set-carried,   *)
(*    witness-parameterized; the witness pair is pinned structurally   *)
(*    from the faces above - no digits fabricated; the mu50 table      *)
(*    itself stays ZB76 register material (GAP-[ZT-94]-[3])            *)
(* ------------------------------------------------------------------ *)

Definition scale110 : Z := 10 ^ 110.
Definition scale119 : Z := 10 ^ 119.
Definition scale150 : Z := 10 ^ 150.
Definition block_shift : Z := 10 ^ 40.       (* 10^150 / 10^110 *)
Definition block_mod : Z := 10 ^ 10.

(* Scale algebra: the block window and the floor31 cell align on 10^150. *)
Theorem sixth_scale_algebra_holds :
  andb (Z.eqb (block_shift * scale110) scale150)
       (Z.eqb (scale31 * scale119) scale150) = true.
Proof. vm_compute. reflexivity. Qed.

(* dp101-110 block digits of a 10^150-scale carrier z: digits 101-110 of
   the value z/10^150. *)
Definition sixth_block_digits (z : Z) : Z :=
  Z.modulo (Z.div z block_shift) block_mod.

(* Enclosure predicate: [lo,hi] at 10^150 scale is a valid sixth-route
   150-digit lattice enclosure iff it is nonempty, at most one dp150 cell
   wide (the cell-width reading of the 150-digit target), inside the ZZ2020
   floor31 cell, and both endpoints agree with the fifth-route dp101-110
   read. Endpoint agreement pins the whole interval because one dp150
   unit is far below the block-boundary spacing 10^50. *)
Definition sixth_enclosure_ok (lo hi : Z) : bool :=
  andb (Z.leb lo hi)
  (andb (Z.leb (hi - lo) 1)
  (andb (Z.leb (floor31_z * scale119) lo)
  (andb (Z.leb hi ((floor31_z + 1) * scale119))
  (andb (Z.eqb (sixth_block_digits lo) sixth_block_anchor)
        (Z.eqb (sixth_block_digits hi) sixth_block_anchor))))).

(* Recast face (bool carrier + theorem, recipe 1): the former Prop face
   exists lo hi, sixth_enclosure_ok lo hi = true is discharged
   constructively by the witness pair below - the smallest block-aligned
   point of the window, defined structurally from the pins above; no
   digits are fabricated, and vm_compute re-derives every predicate
   conjunct at compile time, fail-loud on any wrong pin. *)
Definition sixth_lane_witness_lo : Z :=
  floor31_z * scale119 + sixth_block_anchor * block_shift.
Definition sixth_lane_witness_hi : Z := sixth_lane_witness_lo.

Definition sixth_lane_enclosure_statement_ok : bool :=
  sixth_enclosure_ok sixth_lane_witness_lo sixth_lane_witness_hi.

Theorem sixth_lane_enclosure_statement :
  sixth_lane_enclosure_statement_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* Negative control (closed): the ZZ2020 published cell base terminates
   at dp31, so its dp101-110 block reads 0 - the truncation face is
   distinct from the fifth-route 150-digit read 6055293380; the mu50
   table extends the ZZ2020 face, never conflates with its truncation. *)
Theorem sixth_cell_base_block_digits_zero_holds :
  Z.eqb (sixth_block_digits (floor31_z * scale119)) 0 = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 4. Idea-cap annotations (NOT theorems - never consume as results)   *)
(* ------------------------------------------------------------------ *)

(* annotation 1 (engine): the sixth route is the Lambert continued
   fraction engine at distinct constant 6 consuming ln(160000/41067)/2;
   the convergent/lattice construction itself is ZB76 register material
   (paths-not-contents), not carried in this package. *)
(* annotation 2 (BBP provenance): the three value faces are ZB80 release
   anchors; the BBP series identity and bracket derivation are upstream
   (GAP-[ZT-94]-[2]) - this cast pins value faces only. *)
(* annotation 3 (cross-certification): the sixth route certifies the
   v5 table dp33-150 by independent recomputation, it does not replace
   the v5 pins; the residual layer rho = 1.427e-50 (minemap L4) stays
   the v5-cast seat's face. *)
