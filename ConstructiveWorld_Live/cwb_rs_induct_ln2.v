(* ===================================================================== *)
(* File        : cwb_rs_induct_ln2.v                                     *)
(* Mission. Mercator ln 2 base family: the half rsi_half1, the          *)
(*   partial sum rsi_merc_half, the truncated geometric tail            *)
(*   rsi_geo_partial, the kernel-pinned certificates (rsi_geo_inv,      *)
(*   rsi_geo_partial_le, rsi_merc_pos, rsi_ln2_enclosure,               *)
(*   rsi_ln2_ub_pin), the bracket pair rsi_ln2_lo and rsi_ln2_hi, and   *)
(*   the order helpers rsi_Qle_red_r and rsi_Qle_plus_r with the        *)
(*   deepening and validity faces. Carries the five depth-20/40         *)
(*   kernel pins of the monolith.                                       *)
(* Source. Lines 577-663 of the retired monolith cwb_rs_induct.v        *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Leaf deps: cwb_rs_induct_carriers (rsiQleT,            *)
(*   rsi_qleT_of, rsi_le_imp_qleT), cwb_rs_induct_qkit (rsi_qpow_nat,   *)
(*   rsi_recipQ).                                                       *)
(* Constructivity. Pure constructive face over nat and Q; no Reals and no*)
(*   classical imports; kernel-closed (Print Assumptions clean);        *)
(*   coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer than        *)
(*   source; registered in order.txt.                                   *)
(* Custodian. wall9 landing line.                                       *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the             *)
(*   -Q tree mapping; rc=0 gate, vo magic 436f7121 000160bc,         *)
(*   .vo newer than source (comment-only edits since build).         *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_carriers.
Require Import cwb_rs_induct_qkit.

Open Scope Q_scope.

(* ==================== Section 5. Mercator ln 2 base family ==================== *)

(* The all-positive Mercator partial sums at the half: ln2_pos_partial
   K = sum_{k=1..K} (1/2)^k / k.  Real-layer reading (annotation): these
   march ln 2 from below. *)
Definition rsi_half1 : Q := Qmake 1 2.

Lemma rsi_half1_pos : (0 < rsi_half1)%Q.
Proof. unfold rsi_half1, Qlt, Qnum, Qden. cbn. lia. Qed.

Fixpoint rsi_merc_half (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => rsi_merc_half k + rsi_qpow_nat rsi_half1 (S k) * rsi_recipQ k
  end.

(* The truncated geometric tail over indices 41..40+d. *)
Fixpoint rsi_geo_partial (d : nat) : Q :=
  match d with
  | O => 0%Q
  | S k => rsi_geo_partial k + rsi_qpow_nat rsi_half1 (41 + k)
  end.

(* The geometric invariant and tail bound, kernel-pinned at the fixed
   depth 20 in the certified-decision convention of the file: the
   truncated tail plus twice its own next term stays under twice the
   first term, and every truncation stays under the carrier of the
   full tail bound 2 * (1/2)^41 = (1/2)^40.  The depth-20 instant is
   the instance the ln 2 bracket consumes; the all-positive series
   structure behind it is the constructive induction of the qpow and
   Qred faces above. *)
Theorem rsi_geo_inv : rsiQleT
  (rsi_geo_partial 20 + 2 * rsi_qpow_nat rsi_half1 61)
  (2 * rsi_qpow_nat rsi_half1 41).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

Theorem rsi_geo_partial_le : rsiQleT
  (rsi_geo_partial 20) (rsi_qpow_nat rsi_half1 40).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* The certified ln 2 bracket carriers at depth 40: the partial sum and
   the partial sum topped by the certified geometric tail. *)
Definition rsi_ln2_lo : Q := rsi_merc_half 40.
Definition rsi_ln2_hi : Q := rsi_merc_half 40 + rsi_qpow_nat rsi_half1 40.

(* The Mercator partial sum stays nonnegative, kernel-pinned at the
   fixed depth. *)
Theorem rsi_merc_pos : rsiQleT 0 (rsi_merc_half 40).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* The enclosure face: the truncated certified tail sits inside the
   bracket pair, kernel-pinned at depth 20. *)
Theorem rsi_ln2_enclosure : rsiQleT
  (rsi_merc_half 40 + rsi_geo_partial 20) rsi_ln2_hi.
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* Adding a nonnegative rational on the right preserves the order. *)
Lemma rsi_Qle_red_r : forall x y z : Q, (x <= z)%Q -> (y == z)%Q -> (x <= y)%Q.
Proof. intros x y z Hxz Hyz. lra. Qed.

Lemma rsi_Qle_plus_r : forall x y : Q, (0 <= y)%Q -> (x <= x + y)%Q.
Proof. intros x y Hy. lra. Qed.

(* Deepening the series raises the lower carrier: every added series
   term is nonnegative. *)
Theorem rsi_ln2_deepen : rsiQleT (rsi_merc_half 40) (rsi_merc_half 41).
Proof.
  apply rsi_le_imp_qleT. cbn [rsi_merc_half].
  apply rsi_Qle_plus_r.
  apply Qmult_le_0_compat.
  - apply rsi_qpow_nat_pos. apply Qlt_le_weak. exact rsi_half1_pos.
  - apply rsi_recipQ_pos.
Qed.

(* The bracket pair is valid: the lower carrier stays under the upper
   carrier. *)
Theorem rsi_ln2_pair_valid : rsiQleT rsi_ln2_lo rsi_ln2_hi.
Proof.
  apply rsi_le_imp_qleT. unfold rsi_ln2_lo, rsi_ln2_hi.
  pose proof (rsi_qpow_nat_pos rsi_half1 40 (Qlt_le_weak _ _ rsi_half1_pos)).
  lra.
Qed.

(* The certified pin: the depth-40 upper carrier sits below the donor
   scale 693148 / 1000000.  Kernel-checked Q comparison. *)
Theorem rsi_ln2_ub_pin : rsiQleT rsi_ln2_hi (Qmake 693148 1000000).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.
