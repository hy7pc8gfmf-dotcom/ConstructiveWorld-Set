(* ======================================================================== *)
(* hya_bracket_n3.v - the N3 in-domain closure face for the RED32-046 batch. *)
(* Mission. Execute the bracket narrowing move N3 (upper edge 15 to         *)
(* 14.5 = 29/2) that RED32-042 left registered UNDECIDED on argmax-only     *)
(* evidence (n=384, hya_sigma17_bracket.v:378-383). Three fail-loud moves:  *)
(* every certified t17_table row is machine-pinned below 14.5 and below     *)
(* 14.4 = 72/5 (three identical fires per row and face); the Coq depth      *)
(* recast recomputes zbl(my_A n)/n at depths 1..3 below both edges; the     *)
(* tight sup face gives bl/n <= 1843/128, equality exactly at the argmax    *)
(* row (5529/384 = 14.3984375). Verdict CLOSED_IN_DOMAIN at 14.5, the       *)
(* 14.4 narrowing machine-supported in-domain, the BEYOND-domain limit      *)
(* UNDECIDED (section 10); nothing here proves normality of pi.             *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List); hya_sigma17_spectrum      *)
(* (my_A); hya_sigma17_bracket (t17_table, the b17 series, lo_hit,          *)
(* hi_alive, hi14_5_above, zbl, flag_count), both via their registered      *)
(* LIVE .vo, byte-identical to the certified pin                            *)
(* d5b306c851bb1020f99a923bd1fb07ab.                                        *)
(* Constructivity. Zero axioms, zero admits, zero classical imports, zero   *)
(* Reals, zero Sections, zero assumption carriers; exact Z cross-           *)
(* multiplication, zero float; unproven beyond-domain content lives in      *)
(* comments only, under its liberation-state tag.                           *)
(* Build. coqc -q -native-compiler no -bytecode-compiler yes -Q             *)
(* D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""       *)
(* hya_bracket_n3.v                                                         *)
(* References. SHARED-BRIEF-PI-NORM (absent on disk at cleaning time, no    *)
(* md5 pin), sections 3-4; hya_sigma17_bracket.v:71-95,141,339-346,         *)
(* 374-383,445-456; RED32-042 verdict 4.1 and 4.4-4; RED32-044 verdict      *)
(* 4.2-4; RED32-026 s2 report.md:145/:152/:163 (512 probe, prose-carried);  *)
(* hya_sigma17_spectrum.v:259-273 (the :265 prose line).                    *)
(* ======================================================================== *)

From Stdlib Require Import ZArith Lia List.
Require Import hya_sigma17_spectrum.
Require Import hya_sigma17_bracket.

(* -- *)
(* 1. The N3 narrowing faces (consuming the certified 042 surface)          *)
(* -- *)

(* the further narrowing face: reading strictly below 14.4 = 72/5, i.e.    *)
(* 5*bl < 72*n.  NEW this batch: the 042 bracket pinned N3 at 14.5 only.    *)
Definition n3_hi14_4_above (n bl : Z) : bool := (bl * 5%Z <? n * 72%Z)%Z.

(* the 14.39 upper-drop refutation face: reading strictly below 14.39 =    *)
(* 1439/100 would empty the open-question bracket (its lower edge is 14.39);  *)
(* used only by the negative controls in section 9.                        *)
Definition n3_hi14_39_above (n bl : Z) : bool := (bl * 100%Z <? n * 1439%Z)%Z.

(* the tight reading sup face edges: 1843/128 = 5529/384 in lowest terms,  *)
(* the exact argmax reading 14.3984375.                                    *)
Definition n3_sup_num : Z := 1843%Z.
Definition n3_sup_den : Z := 128%Z.

(* reading <= sup edge (closed form): bl*128 <= n*1843                     *)
Definition n3_sup_le (n bl : Z) : bool := (bl * n3_sup_den <=? n * n3_sup_num)%Z.

(* reading < sup edge (strict form): bl*128 < n*1843.  Designed to fail at *)
(* the argmax row (equality), consumed by the negative controls.           *)
Definition n3_sup_strict (n bl : Z) : bool := (bl * n3_sup_den <? n * n3_sup_num)%Z.

(* the narrowed reading window [1439/100, 72/5): lower edge closed, upper  *)
(* edge strict.  window_hit = NOT(reading < 14.39) AND reading < 14.4.     *)
Definition n3_window_hit (n bl : Z) : bool :=
  andb (Z.leb (n * 1439%Z) (bl * 100%Z)) (n3_hi14_4_above n bl).

(* [unconditional] the sup edge denominators are positive (cross-          *)
(* multiplication precondition)                                            *)
Theorem n3_sup_den_pos :
  (0 < n3_sup_num)%Z /\ (0 < n3_sup_den)%Z.
Proof. split; vm_compute; reflexivity. Qed.

(* [unconditional] the sup edge equals the argmax reading exactly:         *)
(* 5529/384 = 1843/128 (5529 = 3*1843, 384 = 3*128)                        *)
Theorem n3_sup_eq_argmax : (5529%Z * n3_sup_den =? 384%Z * n3_sup_num)%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 2. The table-universal consumption machinery (over the certified b17      *)
(*    series; same fold shapes as hya_sigma17_bracket.v:269-291)            *)
(* -- *)

Fixpoint n3_all (f : Z -> Z -> bool) (rows : list t17_row) : bool :=
  match rows with
  | nil => true
  | (n, bl, _) :: r => andb (f n bl) (n3_all f r)
  end.

Fixpoint n3_flags (f : Z -> Z -> bool) (rows : list t17_row) : list bool :=
  match rows with
  | nil => nil
  | (n, bl, _) :: r => f n bl :: n3_flags f r
  end.

(* -- *)
(* 3. Tier-by-tier consumption at the N3 edge 14.5 (seven rows, three       *)
(*    identical fires per row: the argmax-only 042 evidence upgraded to     *)
(*    table-universal)                                                      *)
(* -- *)

Theorem n3_row0_below_14_5_fire1 : hi14_5_above (b17_n 0) (b17_bl 0) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row0_below_14_5_fire2 : hi14_5_above (b17_n 0) (b17_bl 0) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row0_below_14_5_fire3 : hi14_5_above (b17_n 0) (b17_bl 0) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row1_below_14_5_fire1 : hi14_5_above (b17_n 1) (b17_bl 1) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row1_below_14_5_fire2 : hi14_5_above (b17_n 1) (b17_bl 1) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row1_below_14_5_fire3 : hi14_5_above (b17_n 1) (b17_bl 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row2_below_14_5_fire1 : hi14_5_above (b17_n 2) (b17_bl 2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row2_below_14_5_fire2 : hi14_5_above (b17_n 2) (b17_bl 2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row2_below_14_5_fire3 : hi14_5_above (b17_n 2) (b17_bl 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row3_below_14_5_fire1 : hi14_5_above (b17_n 3) (b17_bl 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row3_below_14_5_fire2 : hi14_5_above (b17_n 3) (b17_bl 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row3_below_14_5_fire3 : hi14_5_above (b17_n 3) (b17_bl 3) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row4_below_14_5_fire1 : hi14_5_above (b17_n 4) (b17_bl 4) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row4_below_14_5_fire2 : hi14_5_above (b17_n 4) (b17_bl 4) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row4_below_14_5_fire3 : hi14_5_above (b17_n 4) (b17_bl 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row5_below_14_5_fire1 : hi14_5_above (b17_n 5) (b17_bl 5) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row5_below_14_5_fire2 : hi14_5_above (b17_n 5) (b17_bl 5) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row5_below_14_5_fire3 : hi14_5_above (b17_n 5) (b17_bl 5) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row6_below_14_5_fire1 : hi14_5_above (b17_n 6) (b17_bl 6) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row6_below_14_5_fire2 : hi14_5_above (b17_n 6) (b17_bl 6) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row6_below_14_5_fire3 : hi14_5_above (b17_n 6) (b17_bl 6) = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] the aggregate: every   *)
(* certified row sits strictly below 14.5 (three fires)                    *)
Theorem n3_all_14_5_fire1 : n3_all hi14_5_above t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_all_14_5_fire2 : n3_all hi14_5_above t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_all_14_5_fire3 : n3_all hi14_5_above t17_table = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 4. The further narrowing: tier-by-tier consumption at 14.4 = 72/5         *)
(*    (NEW this batch; the 042 ledger stopped at 14.5)                      *)
(* -- *)

Theorem n3_row0_below_14_4_fire1 : n3_hi14_4_above (b17_n 0) (b17_bl 0) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row0_below_14_4_fire2 : n3_hi14_4_above (b17_n 0) (b17_bl 0) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row0_below_14_4_fire3 : n3_hi14_4_above (b17_n 0) (b17_bl 0) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row1_below_14_4_fire1 : n3_hi14_4_above (b17_n 1) (b17_bl 1) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row1_below_14_4_fire2 : n3_hi14_4_above (b17_n 1) (b17_bl 1) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row1_below_14_4_fire3 : n3_hi14_4_above (b17_n 1) (b17_bl 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row2_below_14_4_fire1 : n3_hi14_4_above (b17_n 2) (b17_bl 2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row2_below_14_4_fire2 : n3_hi14_4_above (b17_n 2) (b17_bl 2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row2_below_14_4_fire3 : n3_hi14_4_above (b17_n 2) (b17_bl 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row3_below_14_4_fire1 : n3_hi14_4_above (b17_n 3) (b17_bl 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row3_below_14_4_fire2 : n3_hi14_4_above (b17_n 3) (b17_bl 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row3_below_14_4_fire3 : n3_hi14_4_above (b17_n 3) (b17_bl 3) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row4_below_14_4_fire1 : n3_hi14_4_above (b17_n 4) (b17_bl 4) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row4_below_14_4_fire2 : n3_hi14_4_above (b17_n 4) (b17_bl 4) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row4_below_14_4_fire3 : n3_hi14_4_above (b17_n 4) (b17_bl 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_row5_below_14_4_fire1 : n3_hi14_4_above (b17_n 5) (b17_bl 5) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row5_below_14_4_fire2 : n3_hi14_4_above (b17_n 5) (b17_bl 5) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row5_below_14_4_fire3 : n3_hi14_4_above (b17_n 5) (b17_bl 5) = true.
Proof. vm_compute. reflexivity. Qed.

(* the argmax row: 5529*5 = 27645 < 27648 = 384*72, the tightest margin of *)
(* the whole table (slack 3); the 14.4 narrowing survives all seven rows   *)
Theorem n3_row6_below_14_4_fire1 : n3_hi14_4_above (b17_n 6) (b17_bl 6) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row6_below_14_4_fire2 : n3_hi14_4_above (b17_n 6) (b17_bl 6) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_row6_below_14_4_fire3 : n3_hi14_4_above (b17_n 6) (b17_bl 6) = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] the aggregate: every   *)
(* certified row sits strictly below 14.4 (three fires) = the further      *)
(* narrowing is machine-supported in-domain                                *)
Theorem n3_all_14_4_fire1 : n3_all n3_hi14_4_above t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_all_14_4_fire2 : n3_all n3_hi14_4_above t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_all_14_4_fire3 : n3_all n3_hi14_4_above t17_table = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 5. The tight reading sup face 1843/128 (equality exactly at the argmax)  *)
(* -- *)

(* [unconditional·arithmetic over transcribed rows] every certified row    *)
(* satisfies bl/n <= 1843/128 (three fires)                                *)
Theorem n3_all_sup_le_fire1 : n3_all n3_sup_le t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_all_sup_le_fire2 : n3_all n3_sup_le t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_all_sup_le_fire3 : n3_all n3_sup_le t17_table = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] the strict-below flag  *)
(* pattern: six rows strictly below the sup edge, the argmax row AT it     *)
Theorem n3_sup_flags_fire1 :
  n3_flags n3_sup_strict t17_table =
  true :: true :: true :: true :: true :: true :: false :: nil.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_sup_flags_fire2 :
  n3_flags n3_sup_strict t17_table =
  true :: true :: true :: true :: true :: true :: false :: nil.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_sup_flags_fire3 :
  n3_flags n3_sup_strict t17_table =
  true :: true :: true :: true :: true :: true :: false :: nil.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] exactly six strict     *)
(* passes: the sup edge is tight (three fires)                             *)
Theorem n3_sup_strict_count_fire1 :
  flag_count (n3_flags n3_sup_strict t17_table) = 6%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_sup_strict_count_fire2 :
  flag_count (n3_flags n3_sup_strict t17_table) = 6%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_sup_strict_count_fire3 :
  flag_count (n3_flags n3_sup_strict t17_table) = 6%nat.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 6. The narrowed reading window face [1439/100, 72/5)                      *)
(* -- *)

(* [unconditional·arithmetic over transcribed rows] the window flag        *)
(* pattern: five rows below the lower edge (honest misses, not cleaned),   *)
(* the two argmax-tier rows inside the window                              *)
Theorem n3_window_flags_fire1 :
  n3_flags n3_window_hit t17_table =
  false :: false :: false :: false :: false :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_window_flags_fire2 :
  n3_flags n3_window_hit t17_table =
  false :: false :: false :: false :: false :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_window_flags_fire3 :
  n3_flags n3_window_hit t17_table =
  false :: false :: false :: false :: false :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] exactly two rows in    *)
(* the narrowed window (three fires); zero certified rows in [72/5, 15]    *)
Theorem n3_window_count_fire1 :
  flag_count (n3_flags n3_window_hit t17_table) = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_window_count_fire2 :
  flag_count (n3_flags n3_window_hit t17_table) = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_window_count_fire3 :
  flag_count (n3_flags n3_window_hit t17_table) = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 7. The Coq depth recast (the upper-edge narrowing holds at every          *)
(*    Coq-reachable depth too; the mirror image of the 042 lower-edge       *)
(*    rejection coq_lo_miss_d1..d3)                                         *)
(* -- *)

Theorem n3_coq_14_5_d1_fire1 :
  hi14_5_above 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_5_d1_fire2 :
  hi14_5_above 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_5_d1_fire3 :
  hi14_5_above 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_coq_14_5_d2_fire1 :
  hi14_5_above 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_5_d2_fire2 :
  hi14_5_above 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_5_d2_fire3 :
  hi14_5_above 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_coq_14_5_d3_fire1 :
  hi14_5_above 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_5_d3_fire2 :
  hi14_5_above 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_5_d3_fire3 :
  hi14_5_above 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_coq_14_4_d1_fire1 :
  n3_hi14_4_above 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_4_d1_fire2 :
  n3_hi14_4_above 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_4_d1_fire3 :
  n3_hi14_4_above 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_coq_14_4_d2_fire1 :
  n3_hi14_4_above 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_4_d2_fire2 :
  n3_hi14_4_above 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_4_d2_fire3 :
  n3_hi14_4_above 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem n3_coq_14_4_d3_fire1 :
  n3_hi14_4_above 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_4_d3_fire2 :
  n3_hi14_4_above 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_coq_14_4_d3_fire3 :
  n3_hi14_4_above 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 8. The in-domain verdict conjunction (the N3 closure face, three fires)  *)
(* -- *)

(* the six Coq-depth pins as one consume-once definition                   *)
Definition n3_coq_depths_ok : bool :=
  andb (hi14_5_above 1%Z (zbl (my_A 1 0)))
  (andb (hi14_5_above 2%Z (zbl (my_A 2 0)))
  (andb (hi14_5_above 3%Z (zbl (my_A 3 0)))
  (andb (n3_hi14_4_above 1%Z (zbl (my_A 1 0)))
  (andb (n3_hi14_4_above 2%Z (zbl (my_A 2 0)))
        (n3_hi14_4_above 3%Z (zbl (my_A 3 0))))))).

(* [unconditional] THE N3 IN-DOMAIN CLOSURE VERDICT: every certified       *)
(* reading row sits below 14.5, every certified row sits below 14.4, and   *)
(* every Coq-recomputed depth sits below both edges.  In-domain, the N3    *)
(* narrowing is CLOSED (not merely not-rejected); the beyond-domain limit  *)
(* statement stays [OPEN] tagged (section 10).                       *)
Theorem n3_in_domain_verdict_fire1 :
  andb (n3_all hi14_5_above t17_table)
  (andb (n3_all n3_hi14_4_above t17_table) n3_coq_depths_ok) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_in_domain_verdict_fire2 :
  andb (n3_all hi14_5_above t17_table)
  (andb (n3_all n3_hi14_4_above t17_table) n3_coq_depths_ok) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem n3_in_domain_verdict_fire3 :
  andb (n3_all hi14_5_above t17_table)
  (andb (n3_all n3_hi14_4_above t17_table) n3_coq_depths_ok) = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 9. Negative controls (designed red; each refutes a canonical wrong       *)
(*    claim; machine-zero-float)                                            *)
(* -- *)

(* [unconditional·negative control] refutes the claim: every certified row *)
(* sits below 14.39 (the aggregate upper drop to the lower edge is dead at *)
(* the argmax row; it would also empty the open-question bracket)             *)
Theorem n3_nc0_all_below_14_39_refuted :
  n3_all n3_hi14_39_above t17_table = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: the argmax reading  *)
(* sits below 14.39 (552900 < 552576 is false)                             *)
Theorem n3_nc1_argmax_below_14_39_refuted :
  n3_hi14_39_above 384%Z 5529%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: the argmax reading  *)
(* is strictly below its own sup edge (707712 < 707712 is false: the sup   *)
(* face is tight, equality holds)                                          *)
Theorem n3_nc2_sup_strict_at_argmax_refuted :
  n3_sup_strict 384%Z 5529%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: the upper edge can  *)
(* drop to 14.3984 = 143984/10000 (55290000 < 55289856 is false: the       *)
(* argmax reading 14.3984375 sits above it)                                *)
Theorem n3_nc3_edge_14_3984_refuted :
  (5529%Z * 10000%Z <? 384%Z * 143984%Z)%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: the 14.5 face dies  *)
(* at Coq depth 2 (28 <= 26 is false: the depth-2 reading 26/2 = 13 sits   *)
(* far below the edge)                                                     *)
Theorem n3_nc4_coq_14_5_dead_d2_refuted :
  (14%Z * 2%Z <=? zbl (my_A 2 0))%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 10. Reading ledger and open-question layer (comments only, never theorems)  *)
(* -- *)

(* N3 CLOSURE VERDICT (this batch, machine-adjudicated):                    *)
(*   IN-DOMAIN: CLOSED.  The 042 registration (argmax row only,            *)
(*   UNDECIDED) is upgraded to table-universal: all seven certified rows   *)
(*   sit strictly below 14.5 (n3_all_14_5 x3 fires) AND strictly below     *)
(*   14.4 = 72/5 (n3_all_14_4 x3 fires; the further one-notch narrowing),  *)
(*   and all Coq-recomputed depths 1..3 sit below both edges (n3_coq_*     *)
(*   and n3_in_domain_verdict x3 fires).  The tight reading sup is         *)
(*   1843/128 with equality exactly at the argmax row (n3_sup_* faces).    *)
(*   The narrowed certified-reading window is [1439/100, 72/5) with the    *)
(*   lower edge witnessed by exactly the two argmax-tier rows (n=300,      *)
(*   n=384) and zero certified rows in [72/5, 15].                         *)
(*                                                                         *)
(* BEYOND-DOMAIN: UNDECIDED, maintained honestly.  [OPEN] the        *)
(* pi-side flat-class limit sigma_inf^pi lies below 14.5 (a fortiori in    *)
(* (1439/100, 72/5)): never stated as a theorem here.  Obstacles, named:   *)
(*   (i) no byte-exact reading rows exist beyond n=384.  The 026 E-b probe *)
(*       reading `14.4023@512` is prose-carried only                        *)
(*       (wave-red32-026/s2/report.md:145/:152/:163;                        *)
(*       hya_sigma17_spectrum.v:265 rounds it to 14.40@512); the cited      *)
(*       probe file work/probe_pi_timing_stdout.txt carries depth rows      *)
(*       3..100 only and no 512 row, so no exact bl integer at n=512 is    *)
(*       on disk and the reading is NOT machine-consumable at the exact-   *)
(*       arithmetic level.  At prose level 14.4023 sits above 14.4, so the *)
(*       14.4 narrowing must NOT be promoted beyond the certified domain.  *)
(*  (ii) the limit is a limsup over all n: not a finite arithmetic object; *)
(*       the in-domain rising trend carries no universal bound (the 042    *)
(*       N4 rejection shows the lower edge is already invisible at Coq     *)
(*       depths 1..3, and no monotonicity theorem exists on any shelf).    *)
(* (iii) the lower edge 1439/100 stays reading-level: witnessed only by    *)
(*       rows n=300 and n=384 (the 042 N1 raise to 14.4 stays REJECTED),   *)
(*       so the open interval claim cannot narrow on the lower side        *)
(*       in-domain either.                                                 *)
(*                                                                         *)
(* [OPEN·literature-intuition] sigma_inf^pi in (1439/100, 15)        *)
(* (inherited from hya_sigma17_bracket.v:440 and the 026 ledger): the      *)
(* machine content of this module is the in-domain arithmetic shadow       *)
(* only; the open question itself is untouched by every theorem above.        *)
(*                                                                         *)
(* E-a anchor: nothing here proves normality of pi; the bracket face is    *)
(* reading-level arithmetic over certified transcriptions and Coq-computed *)
(* coefficients; GAP-1 (the hlat2 analytic supply) stays the unique        *)
(* unconditional-upgrade gap in the wider series; zero Coq.Reals, zero      *)
(* classical logic.                                                        *)
(* -- *)

(* -- *)
(* 11. Assumption census (the abl9 pattern)                                 *)
(* -- *)

Print Assumptions n3_hi14_4_above.
Print Assumptions n3_hi14_39_above.
Print Assumptions n3_sup_num.
Print Assumptions n3_sup_den.
Print Assumptions n3_sup_le.
Print Assumptions n3_sup_strict.
Print Assumptions n3_window_hit.
Print Assumptions n3_sup_den_pos.
Print Assumptions n3_sup_eq_argmax.
Print Assumptions n3_all.
Print Assumptions n3_flags.
Print Assumptions n3_row0_below_14_5_fire1.
Print Assumptions n3_row0_below_14_5_fire2.
Print Assumptions n3_row0_below_14_5_fire3.
Print Assumptions n3_row1_below_14_5_fire1.
Print Assumptions n3_row1_below_14_5_fire2.
Print Assumptions n3_row1_below_14_5_fire3.
Print Assumptions n3_row2_below_14_5_fire1.
Print Assumptions n3_row2_below_14_5_fire2.
Print Assumptions n3_row2_below_14_5_fire3.
Print Assumptions n3_row3_below_14_5_fire1.
Print Assumptions n3_row3_below_14_5_fire2.
Print Assumptions n3_row3_below_14_5_fire3.
Print Assumptions n3_row4_below_14_5_fire1.
Print Assumptions n3_row4_below_14_5_fire2.
Print Assumptions n3_row4_below_14_5_fire3.
Print Assumptions n3_row5_below_14_5_fire1.
Print Assumptions n3_row5_below_14_5_fire2.
Print Assumptions n3_row5_below_14_5_fire3.
Print Assumptions n3_row6_below_14_5_fire1.
Print Assumptions n3_row6_below_14_5_fire2.
Print Assumptions n3_row6_below_14_5_fire3.
Print Assumptions n3_all_14_5_fire1.
Print Assumptions n3_all_14_5_fire2.
Print Assumptions n3_all_14_5_fire3.
Print Assumptions n3_row0_below_14_4_fire1.
Print Assumptions n3_row0_below_14_4_fire2.
Print Assumptions n3_row0_below_14_4_fire3.
Print Assumptions n3_row1_below_14_4_fire1.
Print Assumptions n3_row1_below_14_4_fire2.
Print Assumptions n3_row1_below_14_4_fire3.
Print Assumptions n3_row2_below_14_4_fire1.
Print Assumptions n3_row2_below_14_4_fire2.
Print Assumptions n3_row2_below_14_4_fire3.
Print Assumptions n3_row3_below_14_4_fire1.
Print Assumptions n3_row3_below_14_4_fire2.
Print Assumptions n3_row3_below_14_4_fire3.
Print Assumptions n3_row4_below_14_4_fire1.
Print Assumptions n3_row4_below_14_4_fire2.
Print Assumptions n3_row4_below_14_4_fire3.
Print Assumptions n3_row5_below_14_4_fire1.
Print Assumptions n3_row5_below_14_4_fire2.
Print Assumptions n3_row5_below_14_4_fire3.
Print Assumptions n3_row6_below_14_4_fire1.
Print Assumptions n3_row6_below_14_4_fire2.
Print Assumptions n3_row6_below_14_4_fire3.
Print Assumptions n3_all_14_4_fire1.
Print Assumptions n3_all_14_4_fire2.
Print Assumptions n3_all_14_4_fire3.
Print Assumptions n3_all_sup_le_fire1.
Print Assumptions n3_all_sup_le_fire2.
Print Assumptions n3_all_sup_le_fire3.
Print Assumptions n3_sup_flags_fire1.
Print Assumptions n3_sup_flags_fire2.
Print Assumptions n3_sup_flags_fire3.
Print Assumptions n3_sup_strict_count_fire1.
Print Assumptions n3_sup_strict_count_fire2.
Print Assumptions n3_sup_strict_count_fire3.
Print Assumptions n3_window_flags_fire1.
Print Assumptions n3_window_flags_fire2.
Print Assumptions n3_window_flags_fire3.
Print Assumptions n3_window_count_fire1.
Print Assumptions n3_window_count_fire2.
Print Assumptions n3_window_count_fire3.
Print Assumptions n3_coq_14_5_d1_fire1.
Print Assumptions n3_coq_14_5_d1_fire2.
Print Assumptions n3_coq_14_5_d1_fire3.
Print Assumptions n3_coq_14_5_d2_fire1.
Print Assumptions n3_coq_14_5_d2_fire2.
Print Assumptions n3_coq_14_5_d2_fire3.
Print Assumptions n3_coq_14_5_d3_fire1.
Print Assumptions n3_coq_14_5_d3_fire2.
Print Assumptions n3_coq_14_5_d3_fire3.
Print Assumptions n3_coq_14_4_d1_fire1.
Print Assumptions n3_coq_14_4_d1_fire2.
Print Assumptions n3_coq_14_4_d1_fire3.
Print Assumptions n3_coq_14_4_d2_fire1.
Print Assumptions n3_coq_14_4_d2_fire2.
Print Assumptions n3_coq_14_4_d2_fire3.
Print Assumptions n3_coq_14_4_d3_fire1.
Print Assumptions n3_coq_14_4_d3_fire2.
Print Assumptions n3_coq_14_4_d3_fire3.
Print Assumptions n3_coq_depths_ok.
Print Assumptions n3_in_domain_verdict_fire1.
Print Assumptions n3_in_domain_verdict_fire2.
Print Assumptions n3_in_domain_verdict_fire3.
Print Assumptions n3_nc0_all_below_14_39_refuted.
Print Assumptions n3_nc1_argmax_below_14_39_refuted.
Print Assumptions n3_nc2_sup_strict_at_argmax_refuted.
Print Assumptions n3_nc3_edge_14_3984_refuted.
Print Assumptions n3_nc4_coq_14_5_dead_d2_refuted.
