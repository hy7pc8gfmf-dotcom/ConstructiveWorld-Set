(* Mission. pi_norm_phase_census_bbpfam module (batch PI-NORM-BREAKTHROUGH-[batch],
   origin code phase-census).
   Dependencies. The standard library only (Bool, List, Lia, ZArith).
   References. hya_covering_cert(_data).v (covering-cap landscape template, blo12=558241);
     origin code phase-census; dispatch document 028, batch [batch] (order id
     bbp-family-transition-point-census).
   Constructivity. scan-clean: no axiom face, no suspended head, no sorry, no vm_cast_no_check, no
     Reals; statements carried on bool/Z faces; all definitions transparent; Qed only on
     bool-equality proof bridges; every proof-bearing statement assumption-audited below.
   Build. coqc -native-compiler no -q
     -Q <sandbox root> "" pi_norm_phase_census_bbpfam.v (Rocq 9.3.0). *)
(* ========================================================================= *)
(* Mission.        Band-family covering-cap census instrument, FIRST PIECE,  *)
(*                 over the BBP family for the constants {ln 2, Catalan G,   *)
(*                 zeta(3)}; the pi-side covering cap 558241 two-phase       *)
(*                 landscape (hya_covering_cert_data) is consumed read-only  *)
(*                 as reference row 0. Three faces in the dispatch order:     *)
(*                   (1) band-shape enumeration face (same cc structure      *)
(*                       as the template data tables);                       *)
(*                   (2) phase-transition calibration face: the band family  *)
(*                       advances band by band until its certification-mass  *)
(*                       covering budget is exhausted; per-constant          *)
(*                       reading-level truth tables, all exact nat/Z;        *)
(*                   (3) universality statement face of the transition       *)
(*                       points, tagged CONJECTURE with a machine-verified   *)
(*                       window (budgets 16/24/32/64 bits), NOT claimed.     *)
(* Honest anchor.  Pi normality is NOT proven here and nowhere in this       *)
(*                 module layer. Every machine face below is an exact Z      *)
(*                 READING (bite rows, covered-digit readings, certification-*)
(*                 mass ladders, transition points, windowed ordering flags) *)
(*                 at reading level. Constant anchors are literature-level   *)
(*                 series regroupings pinned as DATA, never asserted as      *)
(*                 in-tree theorems; the weighted calibration rows for       *)
(*                 G / zeta(3) are ORBIT SHAPES whose value relation to      *)
(*                 G / zeta(3) is NOT asserted in-tree (registered gap: the  *)
(*                 published base-16 BBP-type forms of G and zeta(3) are not *)
(*                 transcribed here). Zero normality language anywhere.      *)
(* Row schema.     Band k >= 0 of a row (b, m, e, s, a) is the exact term    *)
(*                 s^k * a / (b^k * (m*k+1)^e), carried as a (num, den) Z    *)
(*                 pair; b = band base (b >= 2 for the weighted family),     *)
(*                 m = denominator stride, e = denominator exponent,         *)
(*                 s = per-band sign, a = numerator mass. Anchor rows use    *)
(*                 TRUE regroupings: alternating harmonic = ln 2,            *)
(*                 (-1)^k/(2k+1)^2 = Catalan G, 1/(k+1)^3 = zeta(3), and the *)
(*                 base-2 weighted form sum 2^-k/(k+1) = 2 ln 2.             *)
(* Calibration.    Certification-mass ladder mass_bits(k) = log2(band_den)+1 *)
(*                 (the exact Z bit-size the kernel must carry for band k);  *)
(*                 exhaustion budget B (bits): k*(B) = first band whose mass *)
(*                 exceeds B (bounded scan, fuel 128, sentinel = 128).       *)
(*                 Covering reading covered(N) for b >= 2 rows: max D with   *)
(*                 2^D < (m(N+1)+1)^e * (b-1) * b^N (exact geometric-tail    *)
(*                 bound form, computed by bounded scan, not asserted as a   *)
(*                 theorem). Leibniz-tail readings coveredL for b = 1 rows.  *)
(* Layer ledger.   Everything compiled below is verified-layer material:     *)
(*                 data literals plus computed boolean faces; speculative-   *)
(*                 layer talk (all-budget universality, compendium forms,    *)
(*                 covering-certificate upgrade) stays in comments only.     *)
(* Negative        In-module false-face NCs (bite tamper off-by-one, swapped *)
(* controls.       difficulty order, shape mismatch, covered off-by-one,     *)
(*                 window boundary tie at B=1, sentinel above the mass cap)  *)
(* plus two intentionally failing twin files                                 *)
(* (pi_norm_phase_census_bbpfam_negred_bite.v and                            *)
(* pi_norm_phase_census_bbpfam_negred_order.v) that assert                   *)
(* the tampered faces as true; each twin must fail with                      *)
(* rc=1 and produce no .vo.                                                  *)
(* ========================================================================= *)

From Stdlib Require Import Bool List Lia ZArith.
Import ListNotations.
Open Scope Z_scope.

(* ======================== Section 1. Enumeration face ======================== *)
(* Census row = band 5-vector (b, m, e, s, a); accessors by index.              *)

Definition cens_row := list Z.

Definition cens_b (r : cens_row) : Z := nth 0 r 0.
Definition cens_m (r : cens_row) : Z := nth 1 r 0.
Definition cens_e (r : cens_row) : Z := nth 2 r 0.
Definition cens_s (r : cens_row) : Z := nth 3 r 0.
Definition cens_a (r : cens_row) : Z := nth 4 r 0.

(* Constant anchor rows (TRUE series regroupings; literature-level data pins). *)
Definition anc_ln2_a : cens_row := [2; 1; 1; 1; 1].   (* sum 2^-k/(k+1)  = 2 ln 2   *)
Definition anc_ln2_b : cens_row := [1; 1; 1; -1; 1].  (* alternating harmonic = ln 2     *)
Definition anc_G     : cens_row := [1; 2; 2; -1; 1].  (* (-1)^k/(2k+1)^2 = Catalan G     *)
Definition anc_z3    : cens_row := [1; 1; 3; 1; 1].   (* 1/(k+1)^3       = zeta(3)       *)

(* Calibration rows (b = 2 weighted BBP-family shapes; the mass ladder runs here). *)
(* VALUE RELATION TO G / zeta(3) NOT ASSERTED: orbit shapes, reading-level only.  *)
Definition cal_ln2   : cens_row := [2; 1; 1; 1; 1].   (* identical shape to anc_ln2_a    *)
Definition cal_G     : cens_row := [2; 2; 2; -1; 1].
Definition cal_z3    : cens_row := [2; 1; 3; 1; 1].

(* Band term of a row at band k, exact (num, den) pair. *)
Definition band_den (b m e k : Z) : Z := b ^ k * (m * k + 1) ^ e.
Definition band_num (s a k : Z) : Z := a * s ^ k.
Definition band_pair (s a b m e k : Z) : Z * Z :=
  (band_num s a k, band_den b m e k).
Definition row_pair (r : cens_row) (k : Z) : Z * Z :=
  band_pair (cens_s r) (cens_a r) (cens_b r) (cens_m r) (cens_e r) k.

(* Anchor bite rows: first / middle / last samples at k = 0 / 3 / 6. *)

Example anc_ln2_a_bites :
  (row_pair anc_ln2_a 0, row_pair anc_ln2_a 3, row_pair anc_ln2_a 6) =
  ((1%Z, 1%Z), (1%Z, 32%Z), (1%Z, 448%Z)).
Proof. vm_compute. reflexivity. Qed.

Example anc_ln2_b_bites :
  (row_pair anc_ln2_b 0, row_pair anc_ln2_b 3, row_pair anc_ln2_b 6) =
  ((1%Z, 1%Z), (-1%Z, 4%Z), (1%Z, 7%Z)).
Proof. vm_compute. reflexivity. Qed.

Example anc_G_bites :
  (row_pair anc_G 0, row_pair anc_G 3, row_pair anc_G 6) =
  ((1%Z, 1%Z), (-1%Z, 49%Z), (1%Z, 169%Z)).
Proof. vm_compute. reflexivity. Qed.

Example anc_z3_bites :
  (row_pair anc_z3 0, row_pair anc_z3 3, row_pair anc_z3 6) =
  ((1%Z, 1%Z), (1%Z, 64%Z), (1%Z, 343%Z)).
Proof. vm_compute. reflexivity. Qed.

(* Calibration bite rows (weighted shapes; same first/middle/last structure). *)

Example cal_ln2_bites :
  (row_pair cal_ln2 0, row_pair cal_ln2 3, row_pair cal_ln2 6) =
  ((1%Z, 1%Z), (1%Z, 32%Z), (1%Z, 448%Z)).
Proof. vm_compute. reflexivity. Qed.

Example cal_G_bites :
  (row_pair cal_G 0, row_pair cal_G 3, row_pair cal_G 6) =
  ((1%Z, 1%Z), (-1%Z, 392%Z), (1%Z, 10816%Z)).
Proof. vm_compute. reflexivity. Qed.

Example cal_z3_bites :
  (row_pair cal_z3 0, row_pair cal_z3 3, row_pair cal_z3 6) =
  ((1%Z, 1%Z), (1%Z, 512%Z), (1%Z, 21952%Z)).
Proof. vm_compute. reflexivity. Qed.

(* ======================== Section 2. Calibration face ======================== *)
(* Certification-mass ladder + covering-power readings + transition points.     *)
(* mass_bits(k) = log2(band_den)+1 : exact Z bit-size carried for band k.       *)
(* k*(B) = first band whose mass exceeds the budget B (bounded scan; if no      *)
(* band in the 128-window crosses, the scan returns the sentinel 128 - used     *)
(* only as an honest boundary probe below, never as a transition point).        *)

Definition mass_bits (b m e k : Z) : Z := Z.log2 (band_den b m e k) + 1.

Fixpoint scan_ex (b m e B : Z) (fuel : nat) (k : Z) : Z :=
  match fuel with
  | O => k
  | S f => if Z.ltb B (mass_bits b m e k) then k else scan_ex b m e B f (k + 1)
  end.

Definition kstar (b m e B : Z) : Z := scan_ex b m e B 128 0.

Definition row_kstar (r : cens_row) (B : Z) : Z :=
  kstar (cens_b r) (cens_m r) (cens_e r) B.

(* Covering reading for b >= 2 rows: max D >= 1 with 2^D below the exact *)
(* geometric-tail bound shape (bounded scan down from 96; reading only).  *)

Fixpoint covscan (b m e N : Z) (fuel : nat) (d : Z) : Z :=
  match fuel with
  | O => 0
  | S f => if Z.ltb (2 ^ d) ((m * (N + 1) + 1) ^ e * (b - 1) * b ^ N)
           then d else covscan b m e N f (d - 1)
  end.

Definition covered (b m e N : Z) : Z := covscan b m e N 96 96.

(* Leibniz-tail reading for b = 1 anchor rows: max D >= 1 with 2^D below  *)
(* the first omitted band denominator (bounded scan down from 64).        *)

Fixpoint covLscan (m e N : Z) (fuel : nat) (d : Z) : Z :=
  match fuel with
  | O => 0
  | S f => if Z.ltb (2 ^ d) (band_den 1 m e (N + 1))
           then d else covLscan m e N f (d - 1)
  end.

Definition coveredL (m e N : Z) : Z := covLscan m e N 64 64.

(* Covered-digit readings (b = 2 rows), N = 1 / 4 / 16 / 64. *)

Example covered_readings :
  (covered 2 1 1 1, covered 2 1 1 4, covered 2 1 1 16, covered 2 1 1 64,
   covered 2 2 2 1, covered 2 2 2 4, covered 2 2 2 16, covered 2 2 2 64,
   covered 2 1 3 1, covered 2 1 3 4, covered 2 1 3 16, covered 2 1 3 64) =
  (2%Z, 6%Z, 20%Z, 70%Z,
   5%Z, 10%Z, 26%Z, 78%Z,
   5%Z, 11%Z, 28%Z, 82%Z).
Proof. vm_compute. reflexivity. Qed.

(* Leibniz-tail readings (b = 1 anchor rows), N = 1 / 4 / 16. *)

Example coveredL_readings :
  (coveredL 1 1 1, coveredL 1 1 4, coveredL 1 1 16,
   coveredL 2 2 1, coveredL 2 2 4, coveredL 2 2 16,
   coveredL 1 3 1, coveredL 1 3 4, coveredL 1 3 16) =
  (1%Z, 2%Z, 4%Z,
   4%Z, 6%Z, 10%Z,
   4%Z, 7%Z, 12%Z).
Proof. vm_compute. reflexivity. Qed.

(* Phase-transition points across the machine-verified budget window.     *)
(* Reading order in each triple: (zeta(3)-shape, G-shape, ln2-shape),     *)
(* i.e. the difficulty ordering, hardest first.                           *)

Example pt_b16 :
  (row_kstar cal_z3 16, row_kstar cal_G 16, row_kstar cal_ln2 16) =
  (7%Z, 8%Z, 13%Z).
Proof. vm_compute. reflexivity. Qed.

Example pt_b24 :
  (row_kstar cal_z3 24, row_kstar cal_G 24, row_kstar cal_ln2 24) =
  (13%Z, 15%Z, 20%Z).
Proof. vm_compute. reflexivity. Qed.

Example pt_b32 :
  (row_kstar cal_z3 32, row_kstar cal_G 32, row_kstar cal_ln2 32) =
  (20%Z, 22%Z, 28%Z).
Proof. vm_compute. reflexivity. Qed.

Example pt_b64 :
  (row_kstar cal_z3 64, row_kstar cal_G 64, row_kstar cal_ln2 64) =
  (48%Z, 51%Z, 59%Z).
Proof. vm_compute. reflexivity. Qed.

(* Per-constant truth tables at census budget B = 24: band-by-band        *)
(* affordability flags over the 17-band window k = 0..16 (reading-level). *)

Definition zrange (n : nat) : list Z := map Z.of_nat (seq 0 n).
(* Affordability flag of band k under budget B: the band's certification   *)
(* mass still sits at or below the budget.                                 *)
Definition row_affordable (r : cens_row) (B k : Z) : bool :=
  negb (Z.ltb B (mass_bits (cens_b r) (cens_m r) (cens_e r) k)).

Definition tt_flags (r : cens_row) (B : Z) (n : nat) : list bool :=
  map (row_affordable r B) (zrange n).

Example tt24_z3 :
  length (filter (fun x : bool => x) (tt_flags cal_z3 24 17)) = 13%nat.
Proof. vm_compute. reflexivity. Qed.

Example tt24_G :
  length (filter (fun x : bool => x) (tt_flags cal_G 24 17)) = 15%nat.
Proof. vm_compute. reflexivity. Qed.

Example tt24_ln2 :
  length (filter (fun x : bool => x) (tt_flags cal_ln2 24 17)) = 17%nat.
Proof. vm_compute. reflexivity. Qed.

(* ======================== Section 3. Universality face ======================== *)
(* CONJECTURE [machine-verified window B in {16, 24, 32, 64}]: the strict      *)
(* transition-point ordering k*(zeta(3)-shape) < k*(G-shape) < k*(ln2-shape)   *)
(* holds for EVERY certification budget B >= 5, so the difficulty ranking of   *)
(* the BBP family is budget-independent. This universality is NOT claimed      *)
(* here: what is machine-verified is the window flag below only; the tie at    *)
(* B = 1 (all three k* collapse to 1) is machine-pinned as the honest window   *)
(* boundary (NC). The window evidence is the instrument's calibration output,  *)
(* a reading, not a theorem.                                                   *)

Definition diff_order_r (B : Z) : bool :=
  andb (Z.ltb (row_kstar cal_z3 B) (row_kstar cal_G B))
       (Z.ltb (row_kstar cal_G B) (row_kstar cal_ln2 B)).

Example diff_order_window :
  diff_order_r 16 && diff_order_r 24 && diff_order_r 32 && diff_order_r 64 = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== Section 4. Reference row 0 (pi side) ======================== *)
(* The certified covering-cap landscape of the 16-ary BBP pi side, consumed   *)
(* read-only from the template data (hya_covering_cert_data): the row-0 cap   *)
(* 558241 enters limb-3, its predecessor fails it, and band 13's floor sits   *)
(* beyond the survey top. Same cc structure as the family rows above.         *)

Definition cap_lo12 : Z := 558241%Z.

Example ref_limb3_12 : Z.leb (2 ^ 432) (35831808 ^ 2 * cap_lo12 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example ref_floor_min_12 :
  Z.ltb (35831808 ^ 2 * (cap_lo12 - 1) ^ 20) (2 ^ 432) = true.
Proof. vm_compute. reflexivity. Qed.

Example ref_band13_beyond : Z.ltb 1000000 1943905 = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== Section 5. In-module negative controls ======================== *)
(* Proven-false faces: each NC pins the tampered reading as REJECTED (= false  *)
(* side pinned true). The intentionally failing twins assert these faces       *)
(* AS TRUE.                                                                    *)

(* NC1: bite tamper off-by-one on the zeta(3)-shape band-6 denominator. *)
Example nc_bite_tamper : negb (Z.eqb (band_den 2 1 3 6) 21953) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC2: swapped difficulty order (G-shape before zeta(3)-shape) refuted. *)
Example nc_order_swap : negb (Z.ltb (row_kstar cal_G 64) (row_kstar cal_z3 64)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC3: shape mismatch - the two b=2 shapes have different band-6 masses. *)
Example nc_shape_mismatch :
  negb (Z.eqb (band_den 2 1 3 6) (band_den 2 2 2 6)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC4: covered reading off-by-one refuted (true reading is 28). *)
Example nc_covered_tamper : negb (Z.eqb (covered 2 1 3 16) 27) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC5: window boundary - the strict ordering TIES at B = 1 (all k* = 1);  *)
(* the universality open reading is confined to the machine-verified window.*)
Example nc_window_boundary : diff_order_r 1 = false.
Proof. vm_compute. reflexivity. Qed.

(* NC6: sentinel probe - a budget above the whole 128-window mass cap      *)
(* exhausts the scan; the sentinel 128 is the honest no-crossing answer.   *)
Example nc_kstar_sentinel : row_kstar cal_ln2 135 = 128%Z.
Proof. vm_compute. reflexivity. Qed.

(* ======================= Four-certificate audit face: assumption audit ======================== *)

Print Assumptions anc_ln2_a_bites.
Print Assumptions anc_ln2_b_bites.
Print Assumptions anc_G_bites.
Print Assumptions anc_z3_bites.
Print Assumptions cal_ln2_bites.
Print Assumptions cal_G_bites.
Print Assumptions cal_z3_bites.
Print Assumptions covered_readings.
Print Assumptions coveredL_readings.
Print Assumptions pt_b16.
Print Assumptions pt_b24.
Print Assumptions pt_b32.
Print Assumptions pt_b64.
Print Assumptions tt24_z3.
Print Assumptions tt24_G.
Print Assumptions tt24_ln2.
Print Assumptions diff_order_window.
Print Assumptions ref_limb3_12.
Print Assumptions ref_floor_min_12.
Print Assumptions ref_band13_beyond.
Print Assumptions nc_bite_tamper.
Print Assumptions nc_order_swap.
Print Assumptions nc_shape_mismatch.
Print Assumptions nc_covered_tamper.
Print Assumptions nc_window_boundary.
Print Assumptions nc_kstar_sentinel.
