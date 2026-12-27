(* ===================================================================== *)
(* File        : cwb_wall_hstep_strip_chunks.v                           *)
(* Mission. Combined per-strip checker hstep_strip_check, the list       *)
(*   checker hstep_check_all with app and nth_error access               *)
(*   lemmas, per-chunk length lemmas, the eight vm_compute chunk         *)
(*   certificates, the joined 512-entry table, and the full-table        *)
(*   validity theorem hstep_strips_ok.                                   *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_wall_hstep_strip_sqcert                               *)
(*   (hstep_pow512_check); cwb_wall_hstep_strip_b20p                     *)
(*   (hstep_b20p_check); cwb_wall_hstep_strip_tables                     *)
(*   (hstep_strip_tbl_0..7); cwb_rs_induct_close (zzBoolT).              *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q; no  *)
(*   Reals or classical imports; kernel-closed (Print                    *)
(*   Assumptions clean) with complete kernel-checked proofs;             *)
(*   transparent Defined throughout.                                     *)
(* Build. coqc 9.3.0 with -q -native-compiler no -bytecode-compiler      *)
(*   yes and -Q mapping ConstructiveWorld_Live to the empty root;        *)
(*   gate rc=0, header magic 436f7121 000160bc, Print Assumptions        *)
(*   Closed in the build log.                                            *)
(* ===================================================================== *)


From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import cwb_wall_hstep_strip_sqcert.
Require Import cwb_wall_hstep_strip_b20p.
Require Import cwb_wall_hstep_strip_tables.
Require Import cwb_rs_induct_close.


(* ---- combined per-strip checker & chunked 512-entry certificate ---- *)

Definition hstep_strip_check (r N D : Z) : bool :=
  andb (Z.ltb 0%Z D)
    (andb (Z.leb D N)
      (andb (Z.leb (2 * (N - D))%Z (N + D)%Z)
        (andb (hstep_pow512_check r N D)
              (hstep_b20p_check r N D)))).

Fixpoint hstep_check_all (idx : Z) (tbl : list (Z * Z)) : bool :=
  match tbl with
  | nil => true
  | (N, D) :: rest =>
      andb (hstep_strip_check idx N D) (hstep_check_all (idx + 1)%Z rest)
  end.

Lemma hstep_check_all_app : forall (l1 l2 : list (Z * Z)) (idx : Z),
  hstep_check_all idx (l1 ++ l2) =
  andb (hstep_check_all idx l1)
       (hstep_check_all (idx + Z.of_nat (length l1))%Z l2).
Proof.
  induction l1 as [| [N D] rest IH]; intros l2 idx.
  - cbn [app length hstep_check_all].
    change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r. reflexivity.
  - cbn [app length hstep_check_all].
    rewrite IH, Bool.andb_assoc.
    f_equal. f_equal.
    rewrite Nat2Z.inj_succ. lia.
Defined.

Lemma hstep_check_all_nth : forall (tbl : list (Z * Z)) (idx : Z) (k : nat) (N D : Z),
  hstep_check_all idx tbl = true ->
  nth_error tbl k = Some (N, D) ->
  hstep_strip_check (idx + Z.of_nat k)%Z N D = true.
Proof.
  induction tbl as [| [N0 D0] rest IH]; intros idx k N D Hchk Hnth.
  - destruct k; discriminate.
  - cbn [hstep_check_all] in Hchk.
    apply Bool.andb_true_iff in Hchk. destruct Hchk as [Hhd Htl].
    destruct k as [| k'].
    + cbn [nth_error] in Hnth. injection Hnth as HN HD. subst N0 D0.
      change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r. exact Hhd.
    + cbn [nth_error] in Hnth.
      pose proof (IH (idx + 1)%Z k' N D Htl Hnth) as Hres.
      replace (idx + Z.of_nat (S k'))%Z with ((idx + 1) + Z.of_nat k')%Z
        by (rewrite Nat2Z.inj_succ; lia).
      exact Hres.
Defined.

Lemma hstep_strip_tbl_len_0 : length hstep_strip_tbl_0 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_1 : length hstep_strip_tbl_1 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_2 : length hstep_strip_tbl_2 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_3 : length hstep_strip_tbl_3 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_4 : length hstep_strip_tbl_4 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_5 : length hstep_strip_tbl_5 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_6 : length hstep_strip_tbl_6 = 64%nat. Proof. reflexivity. Defined.
Lemma hstep_strip_tbl_len_7 : length hstep_strip_tbl_7 = 64%nat. Proof. reflexivity. Defined.

Lemma hstep_strips_chunk_0 : hstep_check_all 0%Z hstep_strip_tbl_0 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_1 : hstep_check_all 64%Z hstep_strip_tbl_1 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_2 : hstep_check_all 128%Z hstep_strip_tbl_2 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_3 : hstep_check_all 192%Z hstep_strip_tbl_3 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_4 : hstep_check_all 256%Z hstep_strip_tbl_4 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_5 : hstep_check_all 320%Z hstep_strip_tbl_5 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_6 : hstep_check_all 384%Z hstep_strip_tbl_6 = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_strips_chunk_7 : hstep_check_all 448%Z hstep_strip_tbl_7 = true.
Proof. vm_compute. reflexivity. Defined.

Definition hstep_strip_table : list (Z * Z) :=
  hstep_strip_tbl_0 ++ hstep_strip_tbl_1 ++ hstep_strip_tbl_2 ++ hstep_strip_tbl_3
  ++ hstep_strip_tbl_4 ++ hstep_strip_tbl_5 ++ hstep_strip_tbl_6 ++ hstep_strip_tbl_7.

Lemma hstep_strip_table_len : length hstep_strip_table = 512%nat.
Proof.
  unfold hstep_strip_table.
  rewrite !length_app.
  rewrite hstep_strip_tbl_len_0, hstep_strip_tbl_len_1,
          hstep_strip_tbl_len_2, hstep_strip_tbl_len_3,
          hstep_strip_tbl_len_4, hstep_strip_tbl_len_5,
          hstep_strip_tbl_len_6, hstep_strip_tbl_len_7.
  reflexivity.
Defined.

Lemma hstep_strips_ok_bool : hstep_check_all 0%Z hstep_strip_table = true.
Proof.
  unfold hstep_strip_table.
  rewrite !hstep_check_all_app.
  rewrite hstep_strip_tbl_len_0, hstep_strip_tbl_len_1,
          hstep_strip_tbl_len_2, hstep_strip_tbl_len_3,
          hstep_strip_tbl_len_4, hstep_strip_tbl_len_5,
          hstep_strip_tbl_len_6.
  change (0 + Z.of_nat 64)%Z with 64%Z.
  change (64 + Z.of_nat 64)%Z with 128%Z.
  change (128 + Z.of_nat 64)%Z with 192%Z.
  change (192 + Z.of_nat 64)%Z with 256%Z.
  change (256 + Z.of_nat 64)%Z with 320%Z.
  change (320 + Z.of_nat 64)%Z with 384%Z.
  change (384 + Z.of_nat 64)%Z with 448%Z.
  rewrite hstep_strips_chunk_0, hstep_strips_chunk_1,
          hstep_strips_chunk_2, hstep_strips_chunk_3,
          hstep_strips_chunk_4, hstep_strips_chunk_5,
          hstep_strips_chunk_6, hstep_strips_chunk_7.
  reflexivity.
Defined.

Theorem hstep_strips_ok : zzBoolT (hstep_check_all 0%Z hstep_strip_table).
Proof.
  unfold zzBoolT. rewrite hstep_strips_ok_bool. exact rsiId_refl.
Defined.

(* Leaf audit: kernel-closed check for the statements carried by this leaf. *)

Print Assumptions hstep_check_all_app.
Print Assumptions hstep_check_all_nth.
Print Assumptions hstep_strips_chunk_0.
Print Assumptions hstep_strips_chunk_1.
Print Assumptions hstep_strips_chunk_2.
Print Assumptions hstep_strips_chunk_3.
Print Assumptions hstep_strips_chunk_4.
Print Assumptions hstep_strips_chunk_5.
Print Assumptions hstep_strips_chunk_6.
Print Assumptions hstep_strips_chunk_7.
Print Assumptions hstep_strip_table_len.
Print Assumptions hstep_strips_ok_bool.
Print Assumptions hstep_strips_ok.
