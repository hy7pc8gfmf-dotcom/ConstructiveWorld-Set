(* zt98__s04_b4_mubai_splice_chain.v - return-package statement face, push61 batch. *)
(* Mission. Carry the transcribed statement face as landed; content untouched. *)
(* Dependencies. From Stdlib Require Import ZArith. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" zt98__s04_b4_mubai_splice_chain.v *)
(* s04_b4_mubai_splice_chain.v - mu_bai splice: strict chain FINAL FORM, wave zt98 prior batch.
 *
 * seat    : s04-b4-mubai-splice
 * ticket  : SHARED-zt98-prior batch.md section 2 row s04-b4-mubai-splice
 *           "mu_bai splice execution (register 07/ZB63 consumption, strict chain final form)"
 * anchors : SHARED-zt98-prior batch.md section 0 lines 9-11 (mu band, 13dp band, CHK7 row),
 *           strict chain row sourced "ZB63 s03" (sibling SHARED-zt97 L9),
 *           floor31(1+sigma/tau) = ZZ2020 published digits (sibling SHARED-zt97 L12),
 *           ZZ2020 published 31-digit truncation (cards/mu-gap-verdict-prior batch.md L24)
 * form    : FINAL FORM of the global strict chain
 *             7.10186 < mu_bai < 7.1032 < band_lo < 1+sigma/tau < band_hi
 *           The mu_bai operand is UNPINNED on this side (register 07/ZB63 payload
 *           absent; GAP-[ZT-98]-[b4-1]) - so the mu_bai links are carried as a
 *           UNIVERSAL statement over the admissible window: for EVERY numerator m
 *           with 7.10186 < m/10^5 < 7.1032, the full chain with mu_bai := m/10^5
 *           holds. The pinned tail (7.1032 < band_lo < floor31-window < band_hi) is
 *           pure Z computation a*d <? c*b: no division, no float, no axiom, no
 *           premise beyond the admissibility bounds themselves.
 * note    : identifier law (zt97 s03 precedent): coqc rejects '-' in filenames,
 *           so the compileable face uses the underscore name; the hyphenated seat
 *           name stays on all non-Coq artifacts.
 *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

(* powers of ten, literal *)
Definition POW31 : Z := 10000000000000000000000000000000.  (* 10^31 *)
Definition POW19 : Z := 10000000000000000000.              (* 10^19 *)
Definition POW13 : Z := 10000000000000.                    (* 10^13 *)
Definition POW12 : Z := 1000000000000.                     (* 10^12 *)
Definition POW5  : Z := 100000.                            (* 10^5  *)
Definition POW4  : Z := 10000.                             (* 10^4  *)

(* anchor numerators, byte-located *)
Definition MU_LOW  : Z := 710186.         (* 7.10186 = MU_LOW/POW5, chain head *)
Definition MU_MID  : Z := 71032.          (* 7.1032  = MU_MID/POW4, conditional bound *)
Definition BAND_LO : Z := 7103205334137.  (* band_lo = BAND_LO/POW12 = floor31//10^19 *)
Definition BAND_HI : Z := 7103205334138.  (* band_hi = BAND_HI/POW12 *)
Definition N31     : Z := 71032053341370017275057734228103. (* floor31(1+sigma/tau), ZZ2020 published *)
Definition CEIL31  : Z := 71032053341370017275057734228104. (* N31 + 1 *)
Definition B13_LO  : Z := 71032053341370. (* 13dp band lo = B13_LO/POW13 *)
Definition B13_HI  : Z := 71032053341371. (* 13dp band hi = B13_HI/POW13 *)

(* exact strict-order checker for positive-denominator rationals *)
Definition lt_frac (a b c d : Z) : bool := (a * d) <? (c * b).

(* the pinned tail: 7.1032 < band_lo < floor31/10^31, (floor31+1)/10^31 < band_hi,
   plus the 13dp-band links plugging the tightened band face into the same chain.
   Defect note (caught by the Coq-vs-Fraction dual path, zt97 s03 KILL precedent
   class): band13_lo EQUALS band12_lo exactly (python leg c5), so a strict
   band12_lo < band13_lo link is false by construction; the true 13dp links are
   the cross-product containments band13_lo <= floor31/10^31 and
   (floor31+1)/10^31 < band13_hi, mixed-denominator exact in the Z layer. *)
Definition tail_ok : bool :=
  andb (lt_frac MU_MID POW4 BAND_LO POW12)
  (andb (lt_frac BAND_LO POW12 N31 POW31)
  (andb (lt_frac CEIL31 POW31 BAND_HI POW12)
  (andb ((B13_LO * POW31) <=? (N31 * POW13))
        ((CEIL31 * POW13) <? (B13_HI * POW31))))).

(* the chain with the mu_bai operand instantiated as m/10^5 *)
Definition chain_with (m : Z) : bool :=
  andb (lt_frac MU_LOW POW5 m POW5)
       (andb (lt_frac m POW5 MU_MID POW4) tail_ok).

(* segment 1: the admissible window is nonempty *)
Theorem seg_window_nonempty : lt_frac MU_LOW POW5 MU_MID POW4 = true.
Proof. vm_compute. reflexivity. Qed.

(* segment 3 (pinned): 7.1032 < band_lo *)
Theorem seg_71032_lt_band_lo : lt_frac MU_MID POW4 BAND_LO POW12 = true.
Proof. vm_compute. reflexivity. Qed.

(* segment 4 (pinned at floor31-band level): band_lo < N31/10^31 *)
Theorem seg_band_lo_lt_floor31 : lt_frac BAND_LO POW12 N31 POW31 = true.
Proof. vm_compute. reflexivity. Qed.

(* segment 5 (pinned at floor31-band level): (N31+1)/10^31 < band_hi *)
Theorem seg_ceil31_lt_band_hi : lt_frac CEIL31 POW31 BAND_HI POW12 = true.
Proof. vm_compute. reflexivity. Qed.

(* band definition face: band_lo = floor31 // 10^19, floor and ceil legs *)
Theorem seg_band_def_floor : ((BAND_LO * POW19) <=? N31) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem seg_band_def_ceil : (N31 <? ((BAND_LO + 1) * POW19)) = true.
Proof. vm_compute. reflexivity. Qed.

(* 13dp band lo equals the 12dp band lo as rationals: cross products equal *)
Theorem seg_band13_lo_identity : B13_LO * POW12 = BAND_LO * POW13.
Proof. vm_compute. reflexivity. Qed.

(* floor31 window sits inside the 13dp band *)
Theorem seg_floor31_in_band13 :
  (andb ((B13_LO * POW31) <=? (N31 * POW13))
        ((CEIL31 * POW13) <? (B13_HI * POW31))) = true.
Proof. vm_compute. reflexivity. Qed.

(* THE FINAL FORM: for every admissible mu_bai numerator m (7.10186 < m/10^5 < 7.1032,
   stated in the exact Z cross-product shape of the links themselves), the full
   six-operand chain with mu_bai := m/10^5 holds. The two hypotheses ARE links 1-2
   for that instantiation; the rest is computation. *)
Theorem strict_chain_final_form :
  forall m : Z,
    ((MU_LOW * POW5) <? (m * POW5)) = true ->
    ((m * POW4) <? (MU_MID * POW5)) = true ->
    chain_with m = true.
Proof.
  intros m Hlo Hhi.
  unfold chain_with, lt_frac.
  rewrite Hlo, Hhi.
  vm_compute.
  reflexivity.
Qed.

(* the same final form read as: the admissible window is nonempty and disjoint
   from the pinned tail, so the boundary-marked links hold for every witness.
   Constants are unfolded so both hypotheses and goals become literal-linear. *)
Theorem splice_face_for_all_admissible :
  forall m : Z,
    MU_LOW < m -> m < MU_MID * 10 ->
    chain_with m = true.
Proof.
  intros m Hlo Hhi.
  unfold MU_LOW, MU_MID in Hlo, Hhi.
  unfold chain_with, lt_frac, MU_LOW, MU_MID, POW4, POW5.
  apply andb_true_intro; split.
  - apply Z.ltb_lt. lia.
  - apply andb_true_intro; split.
    + apply Z.ltb_lt. lia.
    + vm_compute. reflexivity.
Qed.

(* zero-axiom evidence, one line per theorem, printed into the compile log *)
Print Assumptions seg_window_nonempty.
Print Assumptions seg_71032_lt_band_lo.
Print Assumptions seg_band_lo_lt_floor31.
Print Assumptions seg_ceil31_lt_band_hi.
Print Assumptions seg_band_def_floor.
Print Assumptions seg_band_def_ceil.
Print Assumptions seg_band13_lo_identity.
Print Assumptions seg_floor31_in_band13.
Print Assumptions strict_chain_final_form.
Print Assumptions splice_face_for_all_admissible.
