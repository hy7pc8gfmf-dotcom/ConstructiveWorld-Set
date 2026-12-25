(* ===================================================================== *)
(* File.         qwall_cp89_bandscan_close.v                            *)
(* Mission.    Aggregation head leaf: the four per-band point faces     *)
(*               (qw_band_point_1..4), the full-band face qw_band_point *)
(*               over [121, 3000] and the assumption audit line of the  *)
(*               monolith. Downstream consumers import this leaf.       *)
(* Source.     Lines 212-264 of the retired monolith                    *)
(*               qwall_cp89_bandscan.v (264 lines, 22 statements),      *)
(*               split into six leaves; statement faces migrate         *)
(*               verbatim with no marker changes (all five statements   *)
(*               keep their monolith visibility).                       *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;     *)
(*               qwall_cp89_pins (leaf order only, no name used);       *)
(*               cp89_lcm_kit_leaf_lcm (lcm_upto); leaf deps            *)
(*               qwall_cp89_bandscan_kit and the four chunk leaves      *)
(*               (their forallb faces feed the point faces).            *)
(* Constructivity. Pure constructive; nat and N; no Reals and no        *)
(*   classical principles; kernel-closed (Print Assumptions clean);     *)
(*   registered in order.txt (custodian: wall9 landing line).           *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the -Q tree        *)
(*   mapping; rc=0 gate, vo magic 436f7121 000160bc, .vo newer than     *)
(*   source (comment-only edits since build).                           *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import List.

Require Import qwall_cp89_pins.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import qwall_cp89_bandscan_kit.
Require Import qwall_cp89_bandscan_chunk1.
Require Import qwall_cp89_bandscan_chunk2.
Require Import qwall_cp89_bandscan_chunk3.
Require Import qwall_cp89_bandscan_chunk4.

Local Open Scope nat_scope.

Local Lemma qw_band_point_1 : forall n : nat,
  121 <= n -> n < 841 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 121 720)) qw_band_chunk1_true n).
  apply in_seq. lia.
Qed.

Local Lemma qw_band_point_2 : forall n : nat,
  841 <= n -> n < 1561 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 841 720)) qw_band_chunk2_true n).
  apply in_seq. lia.
Qed.

Local Lemma qw_band_point_3 : forall n : nat,
  1561 <= n -> n < 2281 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 1561 720)) qw_band_chunk3_true n).
  apply in_seq. lia.
Qed.

Local Lemma qw_band_point_4 : forall n : nat,
  2281 <= n -> n < 3001 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  apply (proj1 (forallb_forall _ (seq 2281 720)) qw_band_chunk4_true n).
  apply in_seq. lia.
Qed.

Lemma qw_band_point : forall n : nat,
  121 <= n -> n <= 3000 ->
  N.leb (lcm_upto (N.of_nat (4 * n))) (N.pow 65 (N.of_nat n)) = true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.le_gt_cases n 840) as [Hc | Hc].
  - exact (qw_band_point_1 n Hlo ltac:(lia)).
  - destruct (Nat.le_gt_cases n 1560) as [Hc2 | Hc2].
    + exact (qw_band_point_2 n ltac:(lia) ltac:(lia)).
    + destruct (Nat.le_gt_cases n 2280) as [Hc3 | Hc3].
      * exact (qw_band_point_3 n ltac:(lia) ltac:(lia)).
      * exact (qw_band_point_4 n ltac:(lia) ltac:(lia)).
Qed.

(* ==================== the assumption audit ==================== *)

Print Assumptions qw_band_point.
