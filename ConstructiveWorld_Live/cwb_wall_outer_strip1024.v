(* ===================================================================== *)
(* File        : cwb_wall_outer_strip1024.v                              *)
(* Mission. thin assembly leaf over the four green band shards (q0       *)
(*   [0,256), q1 [256,512), q2 [512,768), q3 [768,1024)): the full       *)
(*   1024-row table, its length, the per-shard outer_check_all stitches  *)
(*   (base's outer_check_all_app), and the final full-range lower pin    *)
(*   outer_strip_lb_pin in blueprint-v2 form, closed by the base leaf's  *)
(*   table glue outer_strip_lb_pin_of_table over a band-indexed row      *)
(*   selector. No row-level tables and no heavy kernel computation live  *)
(*   here: every row fact is reused from the shards.                     *)
(* Statements. outer_strips_table, outer_length_app, the 16 chunk length *)
(*   lemmas, the 4 shard length lemmas, outer_strips_table_length, the   *)
(*   12 offset lemmas, outer_strips_0/1/2/3_full_q,                      *)
(*   outer_strips_rowOf(_default), outer_nth_error_self,                 *)
(*   outer_Zto_nat_lt, outer_row_pass_q0/q1/q2/q3_range,                 *)
(*   outer_strips_pass_all, outer_capB_log2_bridge, outer_strip_lb_pin.  *)
(* Dependencies. cwb_wall_outer_strip_base +                             *)
(*   cwb_wall_outer_strip_q0/q1/q2/q3 + cwb_rs_induct (direct, for       *)
(*   rsi_QofZ / rsi_prime_lnub visibility) + Stdlib. No legacy bridge    *)
(*   module.                                                             *)
(* Constructivity. pure constructive Prop face; kernel-closed (Print     *)
(*   Assumptions clean).                                                 *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import ZArith QArith.QArith.

Require Import cwb_wall_outer_strip_base.
Require Import cwb_rs_induct_close.
Require Import cwb_wall_outer_strip_q0.
Require Import cwb_wall_outer_strip_q1.
Require Import cwb_wall_outer_strip_q2.
Require Import cwb_wall_outer_strip_q3.

(* ==================== Section 1. The full 1024-row table ==================== *)

Definition outer_strips_table : list outer_row :=
  outer_strips_tab_0 ++ outer_strips_tab_1 ++
  outer_strips_tab_2 ++ outer_strips_tab_3.

(* ==================== Section 2. Length facts ==================== *)

Lemma outer_length_app : forall (A : Type) (l1 l2 : list A),
  length (l1 ++ l2) = (length l1 + length l2)%nat.
Proof.
  intros A l1. induction l1 as [| x rest IH]; intros l2; cbn [app length].
  - lia.
  - rewrite IH. lia.
Qed.

Lemma outer_strips_tab_0_a_len : length outer_strips_tab_0_a = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_0_b_len : length outer_strips_tab_0_b = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_0_c_len : length outer_strips_tab_0_c = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_0_d_len : length outer_strips_tab_0_d = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_1_a_len : length outer_strips_tab_1_a = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_1_b_len : length outer_strips_tab_1_b = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_1_c_len : length outer_strips_tab_1_c = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_1_d_len : length outer_strips_tab_1_d = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_2_a_len : length outer_strips_tab_2_a = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_2_b_len : length outer_strips_tab_2_b = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_2_c_len : length outer_strips_tab_2_c = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_2_d_len : length outer_strips_tab_2_d = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_3_a_len : length outer_strips_tab_3_a = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_3_b_len : length outer_strips_tab_3_b = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_3_c_len : length outer_strips_tab_3_c = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_3_d_len : length outer_strips_tab_3_d = 64%nat.
Proof. reflexivity. Qed.

Lemma outer_strips_tab_0_len : length outer_strips_tab_0 = 256%nat.
Proof.
  unfold outer_strips_tab_0.
  rewrite outer_length_app, outer_length_app, outer_length_app.
  rewrite outer_strips_tab_0_a_len, outer_strips_tab_0_b_len,
          outer_strips_tab_0_c_len, outer_strips_tab_0_d_len.
  reflexivity.
Qed.

Lemma outer_strips_tab_1_len : length outer_strips_tab_1 = 256%nat.
Proof.
  unfold outer_strips_tab_1.
  rewrite outer_length_app, outer_length_app, outer_length_app.
  rewrite outer_strips_tab_1_a_len, outer_strips_tab_1_b_len,
          outer_strips_tab_1_c_len, outer_strips_tab_1_d_len.
  reflexivity.
Qed.

Lemma outer_strips_tab_2_len : length outer_strips_tab_2 = 256%nat.
Proof.
  unfold outer_strips_tab_2.
  rewrite outer_length_app, outer_length_app, outer_length_app.
  rewrite outer_strips_tab_2_a_len, outer_strips_tab_2_b_len,
          outer_strips_tab_2_c_len, outer_strips_tab_2_d_len.
  reflexivity.
Qed.

Lemma outer_strips_tab_3_len : length outer_strips_tab_3 = 256%nat.
Proof.
  unfold outer_strips_tab_3.
  rewrite outer_length_app, outer_length_app, outer_length_app.
  rewrite outer_strips_tab_3_a_len, outer_strips_tab_3_b_len,
          outer_strips_tab_3_c_len, outer_strips_tab_3_d_len.
  reflexivity.
Qed.

Lemma outer_strips_table_length : length outer_strips_table = 1024%nat.
Proof.
  unfold outer_strips_table.
  rewrite outer_length_app, outer_length_app, outer_length_app.
  rewrite outer_strips_tab_0_len, outer_strips_tab_1_len,
          outer_strips_tab_2_len, outer_strips_tab_3_len.
  reflexivity.
Qed.

(* ==================== Section 3. Per-shard full-table cheap verdicts ==================== *)

(* The shard tables are right-associated app chains (a ++ (b ++ (c ++ d))),
   so the chunk offsets accumulate as sums of Z.of_nat length terms. *)

Lemma outer_strips_0_off_a : (0 + Z.of_nat (length outer_strips_tab_0_a))%Z = 64%Z.
Proof. rewrite outer_strips_tab_0_a_len. reflexivity. Qed.

Lemma outer_strips_0_off_b : (0 + Z.of_nat (length outer_strips_tab_0_a)
                              + Z.of_nat (length outer_strips_tab_0_b))%Z = 128%Z.
Proof.
  rewrite outer_strips_tab_0_a_len, outer_strips_tab_0_b_len.
  reflexivity.
Qed.

Lemma outer_strips_0_off_c : (0 + Z.of_nat (length outer_strips_tab_0_a)
                              + Z.of_nat (length outer_strips_tab_0_b)
                              + Z.of_nat (length outer_strips_tab_0_c))%Z = 192%Z.
Proof.
  rewrite outer_strips_tab_0_a_len, outer_strips_tab_0_b_len, outer_strips_tab_0_c_len.
  reflexivity.
Qed.

Lemma outer_strips_0_full_q : outer_check_all outer_row_check_q0 0%Z outer_strips_tab_0 = true.
Proof.
  unfold outer_strips_tab_0.
  rewrite (outer_check_all_app outer_row_check_q0 outer_strips_tab_0_a).
  rewrite (outer_check_all_app outer_row_check_q0 outer_strips_tab_0_b).
  rewrite (outer_check_all_app outer_row_check_q0 outer_strips_tab_0_c).
  rewrite outer_strips_0_off_c, outer_strips_0_off_b, outer_strips_0_off_a.
  rewrite outer_strips_0_chunk_a_q, outer_strips_0_chunk_b_q,
          outer_strips_0_chunk_c_q, outer_strips_0_chunk_d_q.
  reflexivity.
Qed.

Lemma outer_strips_1_off_a : (256 + Z.of_nat (length outer_strips_tab_1_a))%Z = 320%Z.
Proof. rewrite outer_strips_tab_1_a_len. reflexivity. Qed.

Lemma outer_strips_1_off_b : (256 + Z.of_nat (length outer_strips_tab_1_a)
                              + Z.of_nat (length outer_strips_tab_1_b))%Z = 384%Z.
Proof.
  rewrite outer_strips_tab_1_a_len, outer_strips_tab_1_b_len.
  reflexivity.
Qed.

Lemma outer_strips_1_off_c : (256 + Z.of_nat (length outer_strips_tab_1_a)
                              + Z.of_nat (length outer_strips_tab_1_b)
                              + Z.of_nat (length outer_strips_tab_1_c))%Z = 448%Z.
Proof.
  rewrite outer_strips_tab_1_a_len, outer_strips_tab_1_b_len, outer_strips_tab_1_c_len.
  reflexivity.
Qed.

Lemma outer_strips_1_full_q : outer_check_all outer_row_check_q1 256%Z outer_strips_tab_1 = true.
Proof.
  unfold outer_strips_tab_1.
  rewrite (outer_check_all_app outer_row_check_q1 outer_strips_tab_1_a).
  rewrite (outer_check_all_app outer_row_check_q1 outer_strips_tab_1_b).
  rewrite (outer_check_all_app outer_row_check_q1 outer_strips_tab_1_c).
  rewrite outer_strips_1_off_c, outer_strips_1_off_b, outer_strips_1_off_a.
  rewrite outer_strips_1_chunk_a_q, outer_strips_1_chunk_b_q,
          outer_strips_1_chunk_c_q, outer_strips_1_chunk_d_q.
  reflexivity.
Qed.

Lemma outer_strips_2_off_a : (512 + Z.of_nat (length outer_strips_tab_2_a))%Z = 576%Z.
Proof. rewrite outer_strips_tab_2_a_len. reflexivity. Qed.

Lemma outer_strips_2_off_b : (512 + Z.of_nat (length outer_strips_tab_2_a)
                              + Z.of_nat (length outer_strips_tab_2_b))%Z = 640%Z.
Proof.
  rewrite outer_strips_tab_2_a_len, outer_strips_tab_2_b_len.
  reflexivity.
Qed.

Lemma outer_strips_2_off_c : (512 + Z.of_nat (length outer_strips_tab_2_a)
                              + Z.of_nat (length outer_strips_tab_2_b)
                              + Z.of_nat (length outer_strips_tab_2_c))%Z = 704%Z.
Proof.
  rewrite outer_strips_tab_2_a_len, outer_strips_tab_2_b_len, outer_strips_tab_2_c_len.
  reflexivity.
Qed.

Lemma outer_strips_2_full_q : outer_check_all outer_row_check_q2 512%Z outer_strips_tab_2 = true.
Proof.
  unfold outer_strips_tab_2.
  rewrite (outer_check_all_app outer_row_check_q2 outer_strips_tab_2_a).
  rewrite (outer_check_all_app outer_row_check_q2 outer_strips_tab_2_b).
  rewrite (outer_check_all_app outer_row_check_q2 outer_strips_tab_2_c).
  rewrite outer_strips_2_off_c, outer_strips_2_off_b, outer_strips_2_off_a.
  rewrite outer_strips_2_chunk_a_q, outer_strips_2_chunk_b_q,
          outer_strips_2_chunk_c_q, outer_strips_2_chunk_d_q.
  reflexivity.
Qed.

Lemma outer_strips_3_off_a : (768 + Z.of_nat (length outer_strips_tab_3_a))%Z = 832%Z.
Proof. rewrite outer_strips_tab_3_a_len. reflexivity. Qed.

Lemma outer_strips_3_off_b : (768 + Z.of_nat (length outer_strips_tab_3_a)
                              + Z.of_nat (length outer_strips_tab_3_b))%Z = 896%Z.
Proof.
  rewrite outer_strips_tab_3_a_len, outer_strips_tab_3_b_len.
  reflexivity.
Qed.

Lemma outer_strips_3_off_c : (768 + Z.of_nat (length outer_strips_tab_3_a)
                              + Z.of_nat (length outer_strips_tab_3_b)
                              + Z.of_nat (length outer_strips_tab_3_c))%Z = 960%Z.
Proof.
  rewrite outer_strips_tab_3_a_len, outer_strips_tab_3_b_len, outer_strips_tab_3_c_len.
  reflexivity.
Qed.

Lemma outer_strips_3_full_q : outer_check_all outer_row_check_q3 768%Z outer_strips_tab_3 = true.
Proof.
  unfold outer_strips_tab_3.
  rewrite (outer_check_all_app outer_row_check_q3 outer_strips_tab_3_a).
  rewrite (outer_check_all_app outer_row_check_q3 outer_strips_tab_3_b).
  rewrite (outer_check_all_app outer_row_check_q3 outer_strips_tab_3_c).
  rewrite outer_strips_3_off_c, outer_strips_3_off_b, outer_strips_3_off_a.
  rewrite outer_strips_3_chunk_a_q, outer_strips_3_chunk_b_q,
          outer_strips_3_chunk_c_q, outer_strips_3_chunk_d_q.
  reflexivity.
Qed.

(* ==================== Section 4. The band-indexed row selector ==================== *)

Definition outer_strips_rowOf_default : outer_row := MkOuterRow 0%Z outer_D 0%Q.

Definition outer_strips_rowOf (r : Z) : outer_row :=
  if Z_le_gt_dec 960%Z r
  then nth (Z.to_nat (r - 960)%Z) outer_strips_tab_3_d outer_strips_rowOf_default
  else if Z_le_gt_dec 896%Z r
       then nth (Z.to_nat (r - 896)%Z) outer_strips_tab_3_c outer_strips_rowOf_default
       else if Z_le_gt_dec 832%Z r
            then nth (Z.to_nat (r - 832)%Z) outer_strips_tab_3_b outer_strips_rowOf_default
            else if Z_le_gt_dec 768%Z r
                 then nth (Z.to_nat (r - 768)%Z) outer_strips_tab_3_a outer_strips_rowOf_default
                 else if Z_le_gt_dec 704%Z r
                      then nth (Z.to_nat (r - 704)%Z) outer_strips_tab_2_d outer_strips_rowOf_default
                      else if Z_le_gt_dec 640%Z r
                           then nth (Z.to_nat (r - 640)%Z) outer_strips_tab_2_c outer_strips_rowOf_default
                           else if Z_le_gt_dec 576%Z r
                                then nth (Z.to_nat (r - 576)%Z) outer_strips_tab_2_b outer_strips_rowOf_default
                                else if Z_le_gt_dec 512%Z r
                                     then nth (Z.to_nat (r - 512)%Z) outer_strips_tab_2_a outer_strips_rowOf_default
                                     else if Z_le_gt_dec 448%Z r
                                          then nth (Z.to_nat (r - 448)%Z) outer_strips_tab_1_d outer_strips_rowOf_default
                                          else if Z_le_gt_dec 384%Z r
                                               then nth (Z.to_nat (r - 384)%Z) outer_strips_tab_1_c outer_strips_rowOf_default
                                               else if Z_le_gt_dec 320%Z r
                                                    then nth (Z.to_nat (r - 320)%Z) outer_strips_tab_1_b outer_strips_rowOf_default
                                                    else if Z_le_gt_dec 256%Z r
                                                         then nth (Z.to_nat (r - 256)%Z) outer_strips_tab_1_a outer_strips_rowOf_default
                                                         else if Z_le_gt_dec 192%Z r
                                                              then nth (Z.to_nat (r - 192)%Z) outer_strips_tab_0_d outer_strips_rowOf_default
                                                              else if Z_le_gt_dec 128%Z r
                                                                   then nth (Z.to_nat (r - 128)%Z) outer_strips_tab_0_c outer_strips_rowOf_default
                                                                   else if Z_le_gt_dec 64%Z r
                                                                        then nth (Z.to_nat (r - 64)%Z) outer_strips_tab_0_b outer_strips_rowOf_default
                                                                        else nth (Z.to_nat r) outer_strips_tab_0_a outer_strips_rowOf_default.

Lemma outer_nth_error_self : forall (n : nat) (tbl : list outer_row) (d : outer_row),
  (n < length tbl)%nat -> nth_error tbl n = Some (nth n tbl d).
Proof.
  induction n as [| n IH]; intros tbl d Hlt; destruct tbl as [| x rest];
    cbn [length nth_error nth] in *.
  - lia.
  - reflexivity.
  - lia.
  - apply IH. lia.
Qed.

Lemma outer_Zto_nat_lt : forall a b : Z, (0 <= b)%Z -> (0 <= a)%Z -> (a < b)%Z ->
  (Z.to_nat a < Z.to_nat b)%nat.
Proof.
  intros a b Hb0 Ha0 Hlt.
  destruct (Z_le_gt_dec b a) as [Hba | Hba'].
  - exfalso. lia.
  - apply (proj2 (Nat2Z.inj_lt (Z.to_nat a) (Z.to_nat b))).
    rewrite (Z2Nat.id a Ha0), (Z2Nat.id b Hb0). exact Hlt.
Qed.

(* Index alignment in boolean-bundle form: outer_check_all_nth is an
   Id verdict over the andb pair, so the band glue reads the row index
   back out through eq_of_id, Bool.andb_true_iff and Z.eqb_eq. *)
Lemma outer_row_r_nth_align : forall (rowok : outer_row -> bool)
                                     (tbl : list outer_row) (idx : Z)
                                     (k : nat) (row : outer_row),
  outer_check_all rowok idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_row_r row = (idx + Z.of_nat k)%Z.
Proof.
  intros rowok tbl idx k row Hchk Hnth.
  destruct ((proj1 (Bool.andb_true_iff _ _))
              (eq_of_id (outer_check_all_nth rowok tbl idx k row Hchk Hnth)))
    as [Heqb _].
  exact (proj1 (Z.eqb_eq _ _) Heqb).
Qed.

(* ==================== Section 5. Per-band pass supply ==================== *)

Lemma outer_strips_pass_all : forall r : Z, (0 <= r < 1024)%Z ->
  outer_row_pass r (outer_row_Nr (outer_strips_rowOf r)) (outer_row_t (outer_strips_rowOf r)) = true.
Proof.
  intros r Hr. unfold outer_strips_rowOf.
  destruct (Z_le_gt_dec 960%Z r) as [H960 | H960].
  assert (Hself : nth_error outer_strips_tab_3_d (Z.to_nat (r - 960)%Z) = Some (nth (Z.to_nat (r - 960)%Z) outer_strips_tab_3_d outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_3_d_len; apply (outer_Zto_nat_lt (r - 960)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q3 960%Z outer_strips_tab_3_d (Z.to_nat (r - 960)%Z)
              (nth (Z.to_nat (r - 960)%Z) outer_strips_tab_3_d outer_strips_rowOf_default)
              outer_strips_3_chunk_d_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 960)%Z) outer_strips_tab_3_d outer_strips_rowOf_default)
                = (960%Z + Z.of_nat (Z.to_nat (r - 960)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q3 outer_strips_tab_3_d); [exact outer_strips_3_chunk_d_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (960 + Z.of_nat (Z.to_nat (r - 960)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 896%Z r) as [H896 | H896].
  assert (Hself : nth_error outer_strips_tab_3_c (Z.to_nat (r - 896)%Z) = Some (nth (Z.to_nat (r - 896)%Z) outer_strips_tab_3_c outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_3_c_len; apply (outer_Zto_nat_lt (r - 896)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q3 896%Z outer_strips_tab_3_c (Z.to_nat (r - 896)%Z)
              (nth (Z.to_nat (r - 896)%Z) outer_strips_tab_3_c outer_strips_rowOf_default)
              outer_strips_3_chunk_c_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 896)%Z) outer_strips_tab_3_c outer_strips_rowOf_default)
                = (896%Z + Z.of_nat (Z.to_nat (r - 896)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q3 outer_strips_tab_3_c); [exact outer_strips_3_chunk_c_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (896 + Z.of_nat (Z.to_nat (r - 896)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 832%Z r) as [H832 | H832].
  assert (Hself : nth_error outer_strips_tab_3_b (Z.to_nat (r - 832)%Z) = Some (nth (Z.to_nat (r - 832)%Z) outer_strips_tab_3_b outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_3_b_len; apply (outer_Zto_nat_lt (r - 832)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q3 832%Z outer_strips_tab_3_b (Z.to_nat (r - 832)%Z)
              (nth (Z.to_nat (r - 832)%Z) outer_strips_tab_3_b outer_strips_rowOf_default)
              outer_strips_3_chunk_b_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 832)%Z) outer_strips_tab_3_b outer_strips_rowOf_default)
                = (832%Z + Z.of_nat (Z.to_nat (r - 832)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q3 outer_strips_tab_3_b); [exact outer_strips_3_chunk_b_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (832 + Z.of_nat (Z.to_nat (r - 832)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 768%Z r) as [H768 | H768].
  assert (Hself : nth_error outer_strips_tab_3_a (Z.to_nat (r - 768)%Z) = Some (nth (Z.to_nat (r - 768)%Z) outer_strips_tab_3_a outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_3_a_len; apply (outer_Zto_nat_lt (r - 768)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q3 768%Z outer_strips_tab_3_a (Z.to_nat (r - 768)%Z)
              (nth (Z.to_nat (r - 768)%Z) outer_strips_tab_3_a outer_strips_rowOf_default)
              outer_strips_3_chunk_a_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 768)%Z) outer_strips_tab_3_a outer_strips_rowOf_default)
                = (768%Z + Z.of_nat (Z.to_nat (r - 768)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q3 outer_strips_tab_3_a); [exact outer_strips_3_chunk_a_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (768 + Z.of_nat (Z.to_nat (r - 768)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 704%Z r) as [H704 | H704].
  assert (Hself : nth_error outer_strips_tab_2_d (Z.to_nat (r - 704)%Z) = Some (nth (Z.to_nat (r - 704)%Z) outer_strips_tab_2_d outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_2_d_len; apply (outer_Zto_nat_lt (r - 704)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q2 704%Z outer_strips_tab_2_d (Z.to_nat (r - 704)%Z)
              (nth (Z.to_nat (r - 704)%Z) outer_strips_tab_2_d outer_strips_rowOf_default)
              outer_strips_2_chunk_d_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 704)%Z) outer_strips_tab_2_d outer_strips_rowOf_default)
                = (704%Z + Z.of_nat (Z.to_nat (r - 704)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q2 outer_strips_tab_2_d); [exact outer_strips_2_chunk_d_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (704 + Z.of_nat (Z.to_nat (r - 704)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 640%Z r) as [H640 | H640].
  assert (Hself : nth_error outer_strips_tab_2_c (Z.to_nat (r - 640)%Z) = Some (nth (Z.to_nat (r - 640)%Z) outer_strips_tab_2_c outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_2_c_len; apply (outer_Zto_nat_lt (r - 640)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q2 640%Z outer_strips_tab_2_c (Z.to_nat (r - 640)%Z)
              (nth (Z.to_nat (r - 640)%Z) outer_strips_tab_2_c outer_strips_rowOf_default)
              outer_strips_2_chunk_c_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 640)%Z) outer_strips_tab_2_c outer_strips_rowOf_default)
                = (640%Z + Z.of_nat (Z.to_nat (r - 640)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q2 outer_strips_tab_2_c); [exact outer_strips_2_chunk_c_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (640 + Z.of_nat (Z.to_nat (r - 640)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 576%Z r) as [H576 | H576].
  assert (Hself : nth_error outer_strips_tab_2_b (Z.to_nat (r - 576)%Z) = Some (nth (Z.to_nat (r - 576)%Z) outer_strips_tab_2_b outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_2_b_len; apply (outer_Zto_nat_lt (r - 576)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q2 576%Z outer_strips_tab_2_b (Z.to_nat (r - 576)%Z)
              (nth (Z.to_nat (r - 576)%Z) outer_strips_tab_2_b outer_strips_rowOf_default)
              outer_strips_2_chunk_b_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 576)%Z) outer_strips_tab_2_b outer_strips_rowOf_default)
                = (576%Z + Z.of_nat (Z.to_nat (r - 576)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q2 outer_strips_tab_2_b); [exact outer_strips_2_chunk_b_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (576 + Z.of_nat (Z.to_nat (r - 576)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 512%Z r) as [H512 | H512].
  assert (Hself : nth_error outer_strips_tab_2_a (Z.to_nat (r - 512)%Z) = Some (nth (Z.to_nat (r - 512)%Z) outer_strips_tab_2_a outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_2_a_len; apply (outer_Zto_nat_lt (r - 512)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q2 512%Z outer_strips_tab_2_a (Z.to_nat (r - 512)%Z)
              (nth (Z.to_nat (r - 512)%Z) outer_strips_tab_2_a outer_strips_rowOf_default)
              outer_strips_2_chunk_a_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 512)%Z) outer_strips_tab_2_a outer_strips_rowOf_default)
                = (512%Z + Z.of_nat (Z.to_nat (r - 512)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q2 outer_strips_tab_2_a); [exact outer_strips_2_chunk_a_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (512 + Z.of_nat (Z.to_nat (r - 512)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 448%Z r) as [H448 | H448].
  assert (Hself : nth_error outer_strips_tab_1_d (Z.to_nat (r - 448)%Z) = Some (nth (Z.to_nat (r - 448)%Z) outer_strips_tab_1_d outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_1_d_len; apply (outer_Zto_nat_lt (r - 448)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q1 448%Z outer_strips_tab_1_d (Z.to_nat (r - 448)%Z)
              (nth (Z.to_nat (r - 448)%Z) outer_strips_tab_1_d outer_strips_rowOf_default)
              outer_strips_1_chunk_d_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 448)%Z) outer_strips_tab_1_d outer_strips_rowOf_default)
                = (448%Z + Z.of_nat (Z.to_nat (r - 448)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q1 outer_strips_tab_1_d); [exact outer_strips_1_chunk_d_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (448 + Z.of_nat (Z.to_nat (r - 448)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 384%Z r) as [H384 | H384].
  assert (Hself : nth_error outer_strips_tab_1_c (Z.to_nat (r - 384)%Z) = Some (nth (Z.to_nat (r - 384)%Z) outer_strips_tab_1_c outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_1_c_len; apply (outer_Zto_nat_lt (r - 384)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q1 384%Z outer_strips_tab_1_c (Z.to_nat (r - 384)%Z)
              (nth (Z.to_nat (r - 384)%Z) outer_strips_tab_1_c outer_strips_rowOf_default)
              outer_strips_1_chunk_c_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 384)%Z) outer_strips_tab_1_c outer_strips_rowOf_default)
                = (384%Z + Z.of_nat (Z.to_nat (r - 384)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q1 outer_strips_tab_1_c); [exact outer_strips_1_chunk_c_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (384 + Z.of_nat (Z.to_nat (r - 384)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 320%Z r) as [H320 | H320].
  assert (Hself : nth_error outer_strips_tab_1_b (Z.to_nat (r - 320)%Z) = Some (nth (Z.to_nat (r - 320)%Z) outer_strips_tab_1_b outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_1_b_len; apply (outer_Zto_nat_lt (r - 320)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q1 320%Z outer_strips_tab_1_b (Z.to_nat (r - 320)%Z)
              (nth (Z.to_nat (r - 320)%Z) outer_strips_tab_1_b outer_strips_rowOf_default)
              outer_strips_1_chunk_b_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 320)%Z) outer_strips_tab_1_b outer_strips_rowOf_default)
                = (320%Z + Z.of_nat (Z.to_nat (r - 320)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q1 outer_strips_tab_1_b); [exact outer_strips_1_chunk_b_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (320 + Z.of_nat (Z.to_nat (r - 320)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 256%Z r) as [H256 | H256].
  assert (Hself : nth_error outer_strips_tab_1_a (Z.to_nat (r - 256)%Z) = Some (nth (Z.to_nat (r - 256)%Z) outer_strips_tab_1_a outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_1_a_len; apply (outer_Zto_nat_lt (r - 256)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q1 256%Z outer_strips_tab_1_a (Z.to_nat (r - 256)%Z)
              (nth (Z.to_nat (r - 256)%Z) outer_strips_tab_1_a outer_strips_rowOf_default)
              outer_strips_1_chunk_a_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 256)%Z) outer_strips_tab_1_a outer_strips_rowOf_default)
                = (256%Z + Z.of_nat (Z.to_nat (r - 256)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q1 outer_strips_tab_1_a); [exact outer_strips_1_chunk_a_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (256 + Z.of_nat (Z.to_nat (r - 256)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 192%Z r) as [H192 | H192].
  assert (Hself : nth_error outer_strips_tab_0_d (Z.to_nat (r - 192)%Z) = Some (nth (Z.to_nat (r - 192)%Z) outer_strips_tab_0_d outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_0_d_len; apply (outer_Zto_nat_lt (r - 192)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q0 192%Z outer_strips_tab_0_d (Z.to_nat (r - 192)%Z)
              (nth (Z.to_nat (r - 192)%Z) outer_strips_tab_0_d outer_strips_rowOf_default)
              outer_strips_0_chunk_d_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 192)%Z) outer_strips_tab_0_d outer_strips_rowOf_default)
                = (192%Z + Z.of_nat (Z.to_nat (r - 192)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q0 outer_strips_tab_0_d); [exact outer_strips_0_chunk_d_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (192 + Z.of_nat (Z.to_nat (r - 192)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 128%Z r) as [H128 | H128].
  assert (Hself : nth_error outer_strips_tab_0_c (Z.to_nat (r - 128)%Z) = Some (nth (Z.to_nat (r - 128)%Z) outer_strips_tab_0_c outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_0_c_len; apply (outer_Zto_nat_lt (r - 128)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q0 128%Z outer_strips_tab_0_c (Z.to_nat (r - 128)%Z)
              (nth (Z.to_nat (r - 128)%Z) outer_strips_tab_0_c outer_strips_rowOf_default)
              outer_strips_0_chunk_c_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 128)%Z) outer_strips_tab_0_c outer_strips_rowOf_default)
                = (128%Z + Z.of_nat (Z.to_nat (r - 128)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q0 outer_strips_tab_0_c); [exact outer_strips_0_chunk_c_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (128 + Z.of_nat (Z.to_nat (r - 128)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  destruct (Z_le_gt_dec 64%Z r) as [H64 | H64].
  assert (Hself : nth_error outer_strips_tab_0_b (Z.to_nat (r - 64)%Z) = Some (nth (Z.to_nat (r - 64)%Z) outer_strips_tab_0_b outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_0_b_len; apply (outer_Zto_nat_lt (r - 64)%Z 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q0 64%Z outer_strips_tab_0_b (Z.to_nat (r - 64)%Z)
              (nth (Z.to_nat (r - 64)%Z) outer_strips_tab_0_b outer_strips_rowOf_default)
              outer_strips_0_chunk_b_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat (r - 64)%Z) outer_strips_tab_0_b outer_strips_rowOf_default)
                = (64%Z + Z.of_nat (Z.to_nat (r - 64)))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q0 outer_strips_tab_0_b); [exact outer_strips_0_chunk_b_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (64 + Z.of_nat (Z.to_nat (r - 64)))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
  assert (Hself : nth_error outer_strips_tab_0_a (Z.to_nat r) = Some (nth (Z.to_nat r) outer_strips_tab_0_a outer_strips_rowOf_default))
    by (apply outer_nth_error_self; rewrite outer_strips_tab_0_a_len; apply (outer_Zto_nat_lt r 64%Z); lia).
  pose proof (outer_row_pass_of_nth_q0 0%Z outer_strips_tab_0_a (Z.to_nat r)
              (nth (Z.to_nat r) outer_strips_tab_0_a outer_strips_rowOf_default)
              outer_strips_0_chunk_a_q Hself)
    as Hok.
  assert (Hrid : outer_row_r (nth (Z.to_nat r) outer_strips_tab_0_a outer_strips_rowOf_default)
                = (0%Z + Z.of_nat (Z.to_nat r))%Z)
    by (apply (outer_row_r_nth_align outer_row_check_q0 outer_strips_tab_0_a); [exact outer_strips_0_chunk_a_q | exact Hself]).
  rewrite Hrid in Hok.
  assert (Hsum : (0 + Z.of_nat (Z.to_nat r))%Z = r)
    by (rewrite Z2Nat.id by lia; lia).
  rewrite Hsum in Hok.
  exact Hok.
Qed.

(* ==================== Section 6. The final full-range pin ==================== *)

Lemma outer_capB_log2_bridge : forall p : Z, (2 <= p)%Z ->
  (outer_capB outer_B p - 1)%Z = Z.log2 (Z.pow p 1024%Z).
Proof.
  intros p Hp2. unfold outer_capB, outer_B.
  assert (H1024 : Z.of_N 1024%N = 1024%Z)
    by (apply (proj1 (Z.eqb_eq _ _)); exact (eq_of_id outer_Z_of_nat_1024)).
  rewrite H1024.
  lia.
Qed.

Theorem outer_strip_lb_pin : forall p : Z, (2 <= p)%Z ->
  (rsi_QofZ (outer_capB outer_B p - 1) * outer_c_lo <= 1024 * rsi_prime_lnub p)%Q.
Proof.
  intros p Hp2. rewrite outer_capB_log2_bridge by assumption.
  exact (id_qle (outer_strip_lb_pin_of_table outer_strips_rowOf outer_strips_pass_all p Hp2)).
Qed.

(* ==================== Section 7. Assumption audit ==================== *)

Print Assumptions outer_length_app.
Print Assumptions outer_strips_tab_0_a_len.
Print Assumptions outer_strips_tab_0_b_len.
Print Assumptions outer_strips_tab_0_c_len.
Print Assumptions outer_strips_tab_0_d_len.
Print Assumptions outer_strips_tab_1_a_len.
Print Assumptions outer_strips_tab_1_b_len.
Print Assumptions outer_strips_tab_1_c_len.
Print Assumptions outer_strips_tab_1_d_len.
Print Assumptions outer_strips_tab_2_a_len.
Print Assumptions outer_strips_tab_2_b_len.
Print Assumptions outer_strips_tab_2_c_len.
Print Assumptions outer_strips_tab_2_d_len.
Print Assumptions outer_strips_tab_3_a_len.
Print Assumptions outer_strips_tab_3_b_len.
Print Assumptions outer_strips_tab_3_c_len.
Print Assumptions outer_strips_tab_3_d_len.
Print Assumptions outer_strips_tab_0_len.
Print Assumptions outer_strips_tab_1_len.
Print Assumptions outer_strips_tab_2_len.
Print Assumptions outer_strips_tab_3_len.
Print Assumptions outer_strips_table_length.
Print Assumptions outer_strips_0_off_a.
Print Assumptions outer_strips_0_off_b.
Print Assumptions outer_strips_0_off_c.
Print Assumptions outer_strips_1_off_a.
Print Assumptions outer_strips_1_off_b.
Print Assumptions outer_strips_1_off_c.
Print Assumptions outer_strips_2_off_a.
Print Assumptions outer_strips_2_off_b.
Print Assumptions outer_strips_2_off_c.
Print Assumptions outer_strips_3_off_a.
Print Assumptions outer_strips_3_off_b.
Print Assumptions outer_strips_3_off_c.
Print Assumptions outer_strips_0_full_q.
Print Assumptions outer_strips_1_full_q.
Print Assumptions outer_strips_2_full_q.
Print Assumptions outer_strips_3_full_q.
Print Assumptions outer_nth_error_self.
Print Assumptions outer_Zto_nat_lt.
Print Assumptions outer_strips_pass_all.
Print Assumptions outer_capB_log2_bridge.
Print Assumptions outer_strip_lb_pin.
