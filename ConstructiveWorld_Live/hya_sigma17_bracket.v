(* ========================================================================= *)
(* Mission.        The tie-class limit bracket face for the RED32-042       *)
(*   bracket seat: a machine-checked Z-layer rational bracket around the    *)
(*   OPEN-tagged pi-side flat-class limit sigma_inf^pi in (1439/100, 15);   *)
(*   the open question itself is never stated as a theorem here.  Every     *)
(*   theorem below is exact Z arithmetic over (a) the transcribed slot-17   *)
(*   reading table t17 (the n, bl and Im columns of fireA/B/C.full.stdout,  *)
(*   three-fire byte-identical md5 044b20290cbe15d4650f429b8960b34b x3),    *)
(*   consumed row by row through the b17 series, and (b) the Coq-computed   *)
(*   coefficients my_A 1 0, my_A 2 0, my_A 3 0 consumed from                *)
(*   hya_sigma17_spectrum.  Four narrowing moves adjudicated fail-loud;     *)
(*   four negative controls refute the canonical wrong claims.              *)
(* Dependencies.   Rocq Stdlib (ZArith, Lia, List) + hya_sigma17_spectrum   *)
(*   (my_A / my_A_num + exact depth anchors; via its registered .vo, not    *)
(*   re-transcribed here).                                                  *)
(* References.     SHARED-BRIEF-PI-NORM.md s3/s4 (E-a anchor, liberation-   *)
(*   state labels); hya_sigma17_spectrum.v:259-273 (the reading ledger,     *)
(*   the open-question line :267); hya_sigma17_face.v:590-649 (the hlat2    *)
(*   conditional-face pattern NOT repeated here, zero Section premises);    *)
(*   wave-red32-026/verdict.md s4 (14-notch ledger, open-question item      *)
(*   4.3.2); wave-red32-026/s2/report.md:65/:145/:152 (bl readouts,         *)
(*   argmax row, open-question entry); fireA.full.stdout (PI FLAT rows      *)
(*   transcribed into t17_table verbatim).                                  *)
(* Constructivity. Zero assumption entries, zero classical imports, zero    *)
(*   Reals, no Section premises or carrier: every theorem unconditional;    *)
(*   open-question layer in comments only, [OPEN] labeled; E-a anchor.      *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes       *)
(*   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""  *)
(*   hya_sigma17_bracket.v                                                  *)
(* ========================================================================= *)























From Stdlib Require Import ZArith Lia List.
Require Import hya_sigma17_spectrum.

(* -- *)
(* 1. The slot-17 reading table t17 and the b17 series consumption           *)
(* -- *)

(* one row: (n, bl, Im_num).  bl = bitlength of |A_{n,0}|, Im_num = the     *)
(* B-candidate numerator.  Transcribed verbatim from the PI FLAT rows of    *)
(* wave-red32-026/s2/work/fireA.full.stdout (columns n, A_num, den, bl,     *)
(* r4, sign, Im_num); three-fire byte-identical, md5                        *)
(* 044b20290cbe15d4650f429b8960b34b x3 (fresh re-verified by this seat).    *)
(* The huge |A_num| literals (169 bits at n=12, 5529 bits at n=384) stay    *)
(* in the certified stdout and are cited, not duplicated: the bracket       *)
(* arithmetic consumes only the n, bl and Im columns.                       *)
Definition t17_row := (Z * Z * Z)%type.

Definition t17_table : list t17_row :=
  (1%Z, 12%Z, 0%Z) :: (3%Z, 40%Z, 0%Z) :: (12%Z, 169%Z, 0%Z) ::
  (100%Z, 1436%Z, 0%Z) :: (200%Z, 2877%Z, 0%Z) :: (300%Z, 4318%Z, 0%Z) ::
  (384%Z, 5529%Z, 0%Z) :: nil.

(* the b17 series: the per-row consumption face over t17_table (index 0     *)
(* based).  b17_n/b17_bl feed the bracket comparisons; b17_im carries the   *)
(* B-candidate column (the identically-zero reading, see section 9).        *)
Definition b17_n (i : nat) : Z :=
  match nth_error t17_table i with
  | Some (n, _, _) => n
  | None => 0%Z
  end.

Definition b17_bl (i : nat) : Z :=
  match nth_error t17_table i with
  | Some (_, bl, _) => bl
  | None => 0%Z
  end.

Definition b17_im (i : nat) : Z :=
  match nth_error t17_table i with
  | Some (_, _, im) => im
  | None => 0%Z
  end.

(* [unconditional] table shape: seven rows, one per sampled reading depth   *)
Theorem t17_table_len : length t17_table = 7%nat.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] the argmax row (the battery argmax bl/n at n=384)        *)
Theorem argmax_row6 : nth_error t17_table 6 = Some (384%Z, 5529%Z, 0%Z).
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 2. The Z-layer rational bracket edges and comparison faces                *)
(* -- *)

(* lower edge 1439/100 = 14.39, upper edge 15.  All comparison faces use    *)
(* exact Z cross-multiplication with positive denominators: zero floats.    *)
Definition bracket_lo_num : Z := 1439%Z.
Definition bracket_lo_den : Z := 100%Z.
Definition bracket_hi_num : Z := 15%Z.
Definition bracket_hi_den : Z := 1%Z.

(* [unconditional] the edge denominators are positive (the cross-          *)
(* multiplication face precondition)                                        *)
Theorem bracket_den_pos :
  (0 < bracket_lo_den)%Z /\ (0 < bracket_hi_den)%Z.
Proof. split; vm_compute; reflexivity. Qed.

(* lo_hit n bl = true means bl/n > 1439/100 (the reading witnesses the      *)
(* lower edge); hi_alive n bl = true means bl/n < 15 (the reading stays     *)
(* under the upper edge).                                                   *)
Definition lo_hit (n bl : Z) : bool :=
  (n * bracket_lo_num <? bl * bracket_lo_den)%Z.

Definition hi_alive (n bl : Z) : bool :=
  (bl * bracket_hi_den <=? n * bracket_hi_num)%Z.

(* per-row combined battery pin: the row's lo verdict equals the wanted     *)
(* flag AND the row stays under the upper edge                              *)
Definition row_edges_ok (n bl : Z) (lo_want : bool) : bool :=
  andb (Bool.eqb (lo_hit n bl) lo_want) (hi_alive n bl).

(* -- *)
(* 3. Coq-computed bitlengths at depths 1..3 (consumption of my_A)           *)
(* -- *)

(* zero-float Z bitlength face: bl = log2|.| + 1                            *)
Definition zbl (x : Z) : Z := (Z.log2 (Z.abs x) + 1)%Z.

(* [unconditional·computed] the three Coq-reachable depths anchor the       *)
(* transcribed bl column: 12 at n=1, 26 at n=2, 40 at n=3                   *)
Theorem coq_bl_d1 : zbl (my_A 1 0) = 12%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem coq_bl_d2 : zbl (my_A 2 0) = 26%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem coq_bl_d3 : zbl (my_A 3 0) = 40%Z.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·computed] the raw log2 anchors (audit trail for zbl)      *)
Theorem bracket_a1_log2 : Z.log2 (Z.abs (my_A 1 0)) = 11%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem bracket_a2_log2 : Z.log2 (Z.abs (my_A 2 0)) = 25%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem bracket_a3_log2 : Z.log2 (Z.abs (my_A 3 0)) = 39%Z.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 4. Transcription-consistency anchors (transcribed table vs Coq-computed)  *)
(* -- *)

(* [unconditional] the bl entries at rows 0 and 1 equal the Coq-computed    *)
(* bitlengths at depths 1 and 3: the transcription and the independent      *)
(* generator consumption agree                                              *)
Theorem transcribe_anchor_row0 : b17_bl 0 = zbl (my_A 1 0).
Proof. vm_compute. reflexivity. Qed.

Theorem transcribe_anchor_row1 : b17_bl 1 = zbl (my_A 3 0).
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 5. Coq-depth bracket faces (the lower edge is NOT witnessed in the       *)
(*    Coq-reachable domain: fail-loud registration)                         *)
(* -- *)

(* [unconditional·computed] the computed ratios 12/1, 26/2, 40/3 all sit   *)
(* below 1439/100: the Coq-reachable depths do NOT witness the lower        *)
(* edge; the rising trend to 14.39+ is battery-domain data only (n=12+      *)
(* rows need the convolution battery and are not reproducible by the raw    *)
(* 5-nested Coq generator)                                                  *)
Theorem coq_lo_miss_d1 : lo_hit 1%Z (zbl (my_A 1 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem coq_lo_miss_d2 : lo_hit 2%Z (zbl (my_A 2 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem coq_lo_miss_d3 : lo_hit 3%Z (zbl (my_A 3 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·computed] the same depths stay under the upper edge       *)
Theorem coq_hi_alive_d1 : hi_alive 1%Z (zbl (my_A 1 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem coq_hi_alive_d2 : hi_alive 2%Z (zbl (my_A 2 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem coq_hi_alive_d3 : hi_alive 3%Z (zbl (my_A 3 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 6. The per-row battery: tier by tier, three identical fires               *)
(* -- *)

(* wanted lo flags in table order (rows n=1,3,12,100,200,300,384): the      *)
(* first five readings sit below 1439/100, the last two (n=300, n=384)      *)
(* witness it; every row stays under 15.  Each row fires three identical    *)
(* shots (fire1/fire2/fire3), mirroring the battery three-fire protocol.    *)
(* [unconditional·arithmetic over transcribed rows]                         *)

Theorem row0_ok_fire1 : row_edges_ok (b17_n 0) (b17_bl 0) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row0_ok_fire2 : row_edges_ok (b17_n 0) (b17_bl 0) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row0_ok_fire3 : row_edges_ok (b17_n 0) (b17_bl 0) false = true.
Proof. vm_compute. reflexivity. Qed.

Theorem row1_ok_fire1 : row_edges_ok (b17_n 1) (b17_bl 1) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row1_ok_fire2 : row_edges_ok (b17_n 1) (b17_bl 1) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row1_ok_fire3 : row_edges_ok (b17_n 1) (b17_bl 1) false = true.
Proof. vm_compute. reflexivity. Qed.

Theorem row2_ok_fire1 : row_edges_ok (b17_n 2) (b17_bl 2) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row2_ok_fire2 : row_edges_ok (b17_n 2) (b17_bl 2) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row2_ok_fire3 : row_edges_ok (b17_n 2) (b17_bl 2) false = true.
Proof. vm_compute. reflexivity. Qed.

Theorem row3_ok_fire1 : row_edges_ok (b17_n 3) (b17_bl 3) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row3_ok_fire2 : row_edges_ok (b17_n 3) (b17_bl 3) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row3_ok_fire3 : row_edges_ok (b17_n 3) (b17_bl 3) false = true.
Proof. vm_compute. reflexivity. Qed.

Theorem row4_ok_fire1 : row_edges_ok (b17_n 4) (b17_bl 4) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row4_ok_fire2 : row_edges_ok (b17_n 4) (b17_bl 4) false = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row4_ok_fire3 : row_edges_ok (b17_n 4) (b17_bl 4) false = true.
Proof. vm_compute. reflexivity. Qed.

Theorem row5_ok_fire1 : row_edges_ok (b17_n 5) (b17_bl 5) true = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row5_ok_fire2 : row_edges_ok (b17_n 5) (b17_bl 5) true = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row5_ok_fire3 : row_edges_ok (b17_n 5) (b17_bl 5) true = true.
Proof. vm_compute. reflexivity. Qed.

Theorem row6_ok_fire1 : row_edges_ok (b17_n 6) (b17_bl 6) true = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row6_ok_fire2 : row_edges_ok (b17_n 6) (b17_bl 6) true = true.
Proof. vm_compute. reflexivity. Qed.
Theorem row6_ok_fire3 : row_edges_ok (b17_n 6) (b17_bl 6) true = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 7. The aggregate battery (three fires each)                              *)
(* -- *)

Fixpoint hi_alive_all (rows : list t17_row) : bool :=
  match rows with
  | nil => true
  | (n, bl, _) :: r => andb (hi_alive n bl) (hi_alive_all r)
  end.

Fixpoint lo_flags (rows : list t17_row) : list bool :=
  match rows with
  | nil => nil
  | (n, bl, _) :: r => lo_hit n bl :: lo_flags r
  end.

Fixpoint im_col_zero (rows : list t17_row) : bool :=
  match rows with
  | nil => true
  | (_, _, im) :: r => andb (Z.eqb im 0%Z) (im_col_zero r)
  end.

Fixpoint flag_count (flags : list bool) : nat :=
  match flags with
  | nil => 0%nat
  | b :: r => (if b then 1%nat else 0%nat) + flag_count r
  end.

(* [unconditional·arithmetic over transcribed rows] every row stays under  *)
(* the upper edge 15                                                        *)
Theorem t17_hi_alive_all_fire1 : hi_alive_all t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_hi_alive_all_fire2 : hi_alive_all t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_hi_alive_all_fire3 : hi_alive_all t17_table = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] the exact lo flag      *)
(* pattern: five misses then two hits                                       *)
Theorem t17_lo_flags_pattern_fire1 :
  lo_flags t17_table = false :: false :: false :: false :: false :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_lo_flags_pattern_fire2 :
  lo_flags t17_table = false :: false :: false :: false :: false :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_lo_flags_pattern_fire3 :
  lo_flags t17_table = false :: false :: false :: false :: false :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] exactly two lower-     *)
(* edge hits in the table                                                   *)
Theorem t17_lo_count_fire1 : flag_count (lo_flags t17_table) = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_lo_count_fire2 : flag_count (lo_flags t17_table) = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_lo_count_fire3 : flag_count (lo_flags t17_table) = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] the Im (B-candidate)   *)
(* column is identically zero across the table (the transcribed face of     *)
(* the B-side zero reading; Coq-computed anchors at depths 2, 3 in          *)
(* section 9)                                                               *)
Theorem t17_im_col_zero_fire1 : im_col_zero t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_im_col_zero_fire2 : im_col_zero t17_table = true.
Proof. vm_compute. reflexivity. Qed.
Theorem t17_im_col_zero_fire3 : im_col_zero t17_table = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 8. The narrowing ledger (fail-loud, tier by tier, three fires each)      *)
(* -- *)

(* narrowing face N1: raise the lower edge 14.39 to 14.4 = 72/5             *)
Definition narrow_lo_14_4 (n bl : Z) : bool := (n * 72%Z <? bl * 5%Z)%Z.

(* narrowing face N2: drop the upper edge 15 to 14                          *)
Definition hi14_hit (n bl : Z) : bool := (n * 14%Z <? bl)%Z.

(* narrowing face N3: drop the upper edge 15 to 14.5 = 29/2 (in-domain      *)
(* comparison only; see the ledger comment in section 10)                   *)
Definition hi14_5_above (n bl : Z) : bool := (bl * 2%Z <? n * 29%Z)%Z.

(* [unconditional·arithmetic over transcribed rows] N1 machine-REJECTED:   *)
(* both argmax-tier rows (n=300, n=384) sit below 14.4, so the in-domain    *)
(* readings cannot support a raised lower edge                              *)
Theorem narrow_lo_reject_300_fire1 : narrow_lo_14_4 300%Z 4318%Z = false.
Proof. vm_compute. reflexivity. Qed.
Theorem narrow_lo_reject_300_fire2 : narrow_lo_14_4 300%Z 4318%Z = false.
Proof. vm_compute. reflexivity. Qed.
Theorem narrow_lo_reject_300_fire3 : narrow_lo_14_4 300%Z 4318%Z = false.
Proof. vm_compute. reflexivity. Qed.

Theorem narrow_lo_reject_384_fire1 : narrow_lo_14_4 384%Z 5529%Z = false.
Proof. vm_compute. reflexivity. Qed.
Theorem narrow_lo_reject_384_fire2 : narrow_lo_14_4 384%Z 5529%Z = false.
Proof. vm_compute. reflexivity. Qed.
Theorem narrow_lo_reject_384_fire3 : narrow_lo_14_4 384%Z 5529%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] N2 machine-REJECTED:   *)
(* the argmax reading exceeds 14, so the upper edge cannot drop to 14       *)
Theorem upper14_refuted_fire1 : hi14_hit 384%Z 5529%Z = true.
Proof. vm_compute. reflexivity. Qed.
Theorem upper14_refuted_fire2 : hi14_hit 384%Z 5529%Z = true.
Proof. vm_compute. reflexivity. Qed.
Theorem upper14_refuted_fire3 : hi14_hit 384%Z 5529%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·arithmetic over transcribed rows] N3 in-domain reading:  *)
(* the argmax reading sits below 14.5; the narrowing to 14.5 is therefore   *)
(* NOT rejected in-domain but equally NOT supported beyond the battery      *)
(* domain: registered UNDECIDED (open-question-tagged, no support theorem)     *)
Theorem upper14_5_in_domain_below_fire1 : hi14_5_above 384%Z 5529%Z = true.
Proof. vm_compute. reflexivity. Qed.
Theorem upper14_5_in_domain_below_fire2 : hi14_5_above 384%Z 5529%Z = true.
Proof. vm_compute. reflexivity. Qed.
Theorem upper14_5_in_domain_below_fire3 : hi14_5_above 384%Z 5529%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 9. Negative controls (designed red; each refutes a canonical wrong       *)
(*    claim; machine-zero-float)                                            *)
(* -- *)

(* [unconditional·negative control] refutes the claim: raise the lower     *)
(* edge to 14.4 at the argmax row: 552960 <= 552900 is false                *)
Theorem nc1_lo_raise_1440_refuted :
  (384 * 1440%Z <=? 5529 * 100%Z)%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: drop the upper      *)
(* edge to 14 (5529 <= 5376 is false)                                       *)
(* 5529 <= 5376 is false                                                    *)
Theorem nc2_hi_drop_14_refuted : (5529%Z <=? 384 * 14%Z)%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: slot 14 dies at     *)
(* depth 2                                                                  *)
(* 2^28 < |A_{2,0}| is false (the slot-14 kill lives at n=12, depth > 8,    *)
(* battery reading only; claiming it at a Coq depth is machine-false)       *)
Theorem nc3_slot14_d2_kill_refuted :
  (2 ^ 28%Z <? Z.abs (my_A 2 0))%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] refutes the claim: the argmax reading  *)
(* sits below the lower edge (552900 < 552576 is false)                     *)
Theorem nc4_argmax_below_lo_refuted :
  (5529 * 100%Z <? 384 * 1439%Z)%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 10. B-candidate (Im) zero anchors: Coq-computed + open-question ledger      *)
(* -- *)

(* [unconditional·computed] the B-candidate numerator is exactly zero at   *)
(* depths 2 and 3 (Coq-computed; matches the battery anchors               *)
(* Im20=0/1 Im30=0/1 in fireA.full.stdout and the transcribed Im column)   *)
Theorem b17_im_a2_zero : snd (my_A_num 2 0) = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem b17_im_a3_zero : snd (my_A_num 3 0) = 0%Z.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 11. Reading ledger and open-question layer (comments only, never theorems)  *)
(* -- *)

(* READING (transcription, battery domain [0,384], three-fire byte-        *)
(* identical md5 044b20290cbe15d4650f429b8960b34b x3): the flat-class      *)
(* ratios bl(|A_{n,0}|)/n rise 12/1 -> 40/3 -> 169/12 -> 1436/100 ->       *)
(* 2877/200 -> 4318/300 -> 5529/384, i.e. 14.3984375 at the argmax row     *)
(* n=384; E-b probe reading 14.4023@512 (wave-red32-026 s2 report          *)
(* :145/:152, out-of-domain extension).                                    *)
(*                                                                         *)
(* [OPEN·literature-intuition] the pi-side flat-class limit          *)
(* sigma_inf^pi = limsup_n bl(|A_{n,0}|)/n lies in the open rational       *)
(* bracket (1439/100, 15).  This file machine-checks the READING           *)
(* ARITHMETIC around the bracket, never the limit statement itself.        *)
(*                                                                         *)
(* Narrowing adjudication (fail-loud, machine-adjudicated moves marked):   *)
(*   N1 raise lower edge 14.39 -> 14.4: machine-REJECTED in-domain         *)
(*      (narrow_lo_reject_300/384; nc1).                                   *)
(*   N2 drop upper edge 15 -> 14: machine-REJECTED                         *)
(*      (upper14_refuted; nc2).                                            *)
(*   N3 drop upper edge 15 -> 14.5: NOT rejected in-domain (the argmax     *)
(*      reading 14.3984375 < 14.5) but UNSUPPORTED beyond the battery      *)
(*      domain: registered UNDECIDED, [OPEN] tagged, zero support    *)
(*      theorem cast.                                                      *)
(*   N4 witness the lower edge at Coq depths 1..3: machine-REJECTED        *)
(*      (coq_lo_miss_d1..d3): the computed ratios sit below 1439/100;      *)
(*      the rise to 14.39+ is battery-domain reading only.                 *)
(*                                                                         *)
(* [OPEN·B-side] the Im (B-candidate) sequence is identically zero   *)
(* in the battery domain (transcribed column all-zero, Coq anchors at      *)
(* depths 2, 3); the concrete B face carries no depth witness.  Zero       *)
(* universal claim cast.                                                   *)
(*                                                                         *)
(* E-a anchor: nothing here proves normality of pi; the bracket face is    *)
(* conditional-face engineering on readings; the slot-17 supply problem    *)
(* stays GAP-1 (hlat2 grind open); zero Coq.Reals, zero classical logic.   *)
(* -- *)

(* -- *)
(* 12. Assumption census (house abl9 pattern)                               *)
(* -- *)

Print Assumptions t17_table_len.
Print Assumptions argmax_row6.
Print Assumptions bracket_den_pos.
Print Assumptions coq_bl_d1.
Print Assumptions coq_bl_d2.
Print Assumptions coq_bl_d3.
Print Assumptions bracket_a1_log2.
Print Assumptions bracket_a2_log2.
Print Assumptions bracket_a3_log2.
Print Assumptions transcribe_anchor_row0.
Print Assumptions transcribe_anchor_row1.
Print Assumptions coq_lo_miss_d1.
Print Assumptions coq_lo_miss_d2.
Print Assumptions coq_lo_miss_d3.
Print Assumptions coq_hi_alive_d1.
Print Assumptions coq_hi_alive_d2.
Print Assumptions coq_hi_alive_d3.
Print Assumptions row0_ok_fire1.
Print Assumptions row0_ok_fire2.
Print Assumptions row0_ok_fire3.
Print Assumptions row1_ok_fire1.
Print Assumptions row1_ok_fire2.
Print Assumptions row1_ok_fire3.
Print Assumptions row2_ok_fire1.
Print Assumptions row2_ok_fire2.
Print Assumptions row2_ok_fire3.
Print Assumptions row3_ok_fire1.
Print Assumptions row3_ok_fire2.
Print Assumptions row3_ok_fire3.
Print Assumptions row4_ok_fire1.
Print Assumptions row4_ok_fire2.
Print Assumptions row4_ok_fire3.
Print Assumptions row5_ok_fire1.
Print Assumptions row5_ok_fire2.
Print Assumptions row5_ok_fire3.
Print Assumptions row6_ok_fire1.
Print Assumptions row6_ok_fire2.
Print Assumptions row6_ok_fire3.
Print Assumptions t17_hi_alive_all_fire1.
Print Assumptions t17_hi_alive_all_fire2.
Print Assumptions t17_hi_alive_all_fire3.
Print Assumptions t17_lo_flags_pattern_fire1.
Print Assumptions t17_lo_flags_pattern_fire2.
Print Assumptions t17_lo_flags_pattern_fire3.
Print Assumptions t17_lo_count_fire1.
Print Assumptions t17_lo_count_fire2.
Print Assumptions t17_lo_count_fire3.
Print Assumptions t17_im_col_zero_fire1.
Print Assumptions t17_im_col_zero_fire2.
Print Assumptions t17_im_col_zero_fire3.
Print Assumptions narrow_lo_reject_300_fire1.
Print Assumptions narrow_lo_reject_300_fire2.
Print Assumptions narrow_lo_reject_300_fire3.
Print Assumptions narrow_lo_reject_384_fire1.
Print Assumptions narrow_lo_reject_384_fire2.
Print Assumptions narrow_lo_reject_384_fire3.
Print Assumptions upper14_refuted_fire1.
Print Assumptions upper14_refuted_fire2.
Print Assumptions upper14_refuted_fire3.
Print Assumptions upper14_5_in_domain_below_fire1.
Print Assumptions upper14_5_in_domain_below_fire2.
Print Assumptions upper14_5_in_domain_below_fire3.
Print Assumptions nc1_lo_raise_1440_refuted.
Print Assumptions nc2_hi_drop_14_refuted.
Print Assumptions nc3_slot14_d2_kill_refuted.
Print Assumptions nc4_argmax_below_lo_refuted.
Print Assumptions b17_im_a2_zero.
Print Assumptions b17_im_a3_zero.
