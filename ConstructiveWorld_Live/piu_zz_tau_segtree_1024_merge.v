(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_merge *)
(* Mission. The 95 interior nodes (levels L1..L6 and the root) of the merge tree over *)
(* the 96 leaf certificates of the zzPhi_1024 factorisation. With S x w := *)
(* piu_zz_zprod_seg 1024 x w, the product of the integers p with x < p <= x + w *)
(* passing the membership test zz_in_Pn 1024 p (empty product 1), L1_j pins *)
(* S (512 + 32 j) 32 and each higher node is the product of its two children *)
(* (L(k+1)_j of Lk_2j and Lk_2j+1, k < 5; L6_0 of L5_0 and L5_1; the root of *)
(* L6_0 and L5_2): the root pins S 512 1536, the product of all 96 leaves. *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg); piu_zz_tau_segaddsplit *)
(* (piu_zz_zprod_seg_addsplit: the identity S x (a + b) = S x a * S (x + a) b, carried *)
(* as Bid Z); piu_zz_padic_clearing (Bid, Bid_intro, Bid_elim); piu_zz_poincare_engine; *)
(* piu_zz_tau_segtree_1024_leaf_a..h; Stdlib ZArith/Arith/Lia. *)
(* References. piu_zz_zprod_seg (piu_zz_tau_enclosure_base) and the leaf certificates *)
(* piu_zz_segleaf_1024_0..95 (leaf_a..leaf_h). *)
(* Constructivity. Every statement face is the Set-carried identity Bid Z a b, the *)
(* single-constructor mirror of stdlib equality in piu_zz_padic_clearing (zero Prop *)
(* components): every conclusion is extractable. All 95 certificates close Defined, *)
(* transparently. Proof bodies run constructive Prop derivation only (change, rewrite *)
(* via Bid_elim, nat lia) inside Bid_intro, erased on extraction; vm_compute is *)
(* confined to concrete numeral pins; zero axioms, zero classical logic. *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" *)
(* piu_zz_tau_segtree_1024_merge.v (single shot). *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import ZArith Arith Lia.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import piu_zz_tau_segaddsplit.
Require Import piu_zz_tau_segtree_1024_leaf_a.
Require Import piu_zz_tau_segtree_1024_leaf_b.
Require Import piu_zz_tau_segtree_1024_leaf_c.
Require Import piu_zz_tau_segtree_1024_leaf_d.
Require Import piu_zz_tau_segtree_1024_leaf_e.
Require Import piu_zz_tau_segtree_1024_leaf_f.
Require Import piu_zz_tau_segtree_1024_leaf_g.
Require Import piu_zz_tau_segtree_1024_leaf_h.

(* Level L1: the 48 nodes of width 32, each the product of two adjacent leaves. *)

Definition piu_zz_lit_segnode_L1_0 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_0 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 32%nat)
        piu_zz_lit_segnode_L1_0.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 16%nat 16%nat)).
  rewrite piu_zz_segleaf_1024_0.
  rewrite piu_zz_segleaf_1024_1.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_1 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_1 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 32%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_1.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 32%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 32%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 32%nat)%nat 16%nat 16%nat)).
  rewrite piu_zz_segleaf_1024_2.
  rewrite piu_zz_segleaf_1024_3.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_2 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_2 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_2.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 64%nat)%nat 16%nat 16%nat)).
  rewrite piu_zz_segleaf_1024_4.
  rewrite piu_zz_segleaf_1024_5.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_3 : Z := 240993413%Z.
Lemma piu_zz_segnode_1024_L1_3 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_3.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 96%nat)%nat 16%nat 16%nat)).
  rewrite piu_zz_segleaf_1024_6.
  rewrite piu_zz_segleaf_1024_7.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_4 : Z := 75853100704016767%Z.
Lemma piu_zz_segnode_1024_L1_4 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_4.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 128%nat)%nat 16%nat 16%nat)).
  rewrite piu_zz_segleaf_1024_8.
  rewrite piu_zz_segleaf_1024_9.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_5 : Z := 455621%Z.
Lemma piu_zz_segnode_1024_L1_5 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_5.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 160%nat)%nat 16%nat 16%nat)).
  rewrite piu_zz_segleaf_1024_10.
  rewrite piu_zz_segleaf_1024_11.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_6 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_6 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_6.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 192%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_12).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_13).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_7 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_7 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_7.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 224%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_14).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_15).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_8 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_8 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_8.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 256%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_16).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_17).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_9 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_9 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_9.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 288%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_18).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_19).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_10 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_10 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_10.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 320%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_20).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_21).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_11 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_11 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_11.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 352%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_22).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_23).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_12 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_12 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_12.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 384%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_24).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_25).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_13 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_13 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 416%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_13.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 416%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 416%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 416%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_26).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_27).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_14 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_14 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_14.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 448%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_28).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_29).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_15 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_15 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 480%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_15.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 480%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 480%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 480%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_30).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_31).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_16 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_16 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_16.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 512%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_32).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_33).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_17 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_17 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_17.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 544%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_34).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_35).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_18 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_18 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_18.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 576%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_36).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_37).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_19 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_19 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 608%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_19.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 608%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 608%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 608%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_38).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_39).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_20 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_20 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_20.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 640%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_40).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_41).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_21 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_21 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 672%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_21.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 672%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 672%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 672%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_42).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_43).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_22 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_22 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_22.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 704%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_44).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_45).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_23 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_23 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 736%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_23.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 736%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 736%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 736%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_46).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_47).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_24 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_24 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_24.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 768%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_48).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_49).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_25 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_25 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 800%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_25.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 800%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 800%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 800%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_50).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_51).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_26 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_26 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_26.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 832%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_52).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_53).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_27 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_27 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 864%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_27.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 864%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 864%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 864%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_54).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_55).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_28 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_28 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_28.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 896%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_56).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_57).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_29 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_29 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 928%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_29.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 928%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 928%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 928%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_58).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_59).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_30 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_30 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_30.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 960%nat)%nat 16%nat 16%nat)).
  replace ((512%nat + 960%nat)%nat + 16%nat)%nat with (512%nat + 976%nat)%nat by lia.
  rewrite piu_zz_segleaf_1024_60.
  rewrite piu_zz_segleaf_1024_61.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_31 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L1_31 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 992%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_31.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 992%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 992%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 992%nat)%nat 16%nat 16%nat)).
  replace ((512%nat + 992%nat)%nat + 16%nat)%nat with (512%nat + 1008%nat)%nat by lia.
  rewrite piu_zz_segleaf_1024_62.
  rewrite piu_zz_segleaf_1024_63.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_32 : Z := 9067841309452963%Z.
Lemma piu_zz_segnode_1024_L1_32 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_32.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1024%nat)%nat 16%nat 16%nat)).
  replace ((512%nat + 1024%nat)%nat + 16%nat)%nat with (512%nat + 1040%nat)%nat by lia.
  rewrite piu_zz_segleaf_1024_64.
  rewrite piu_zz_segleaf_1024_65.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_33 : Z := 6271106063059%Z.
Lemma piu_zz_segnode_1024_L1_33 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_33.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1056%nat)%nat 16%nat 16%nat)).
  replace ((512%nat + 1056%nat)%nat + 16%nat)%nat with (512%nat + 1072%nat)%nat by lia.
  rewrite piu_zz_segleaf_1024_66.
  rewrite piu_zz_segleaf_1024_67.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_34 : Z := 28511169808817619496687%Z.
Lemma piu_zz_segnode_1024_L1_34 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_34.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1088%nat)%nat 16%nat 16%nat)).
  replace ((512%nat + 1088%nat)%nat + 16%nat)%nat with (512%nat + 1104%nat)%nat by lia.
  rewrite piu_zz_segleaf_1024_68.
  rewrite piu_zz_segleaf_1024_69.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_35 : Z := 4510902467%Z.
Lemma piu_zz_segnode_1024_L1_35 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_35.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1120%nat)%nat 16%nat 16%nat)).
  replace ((512%nat + 1120%nat)%nat + 16%nat)%nat with (512%nat + 1136%nat)%nat by lia.
  rewrite piu_zz_segleaf_1024_70.
  rewrite piu_zz_segleaf_1024_71.
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_36 : Z := 4710303539%Z.
Lemma piu_zz_segnode_1024_L1_36 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_36.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1152%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_72).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_73).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_37 : Z := 14611117446036341%Z.
Lemma piu_zz_segnode_1024_L1_37 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1184%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_37.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1184%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1184%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1184%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_74).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_75).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_38 : Z := 16253166874388357%Z.
Lemma piu_zz_segnode_1024_L1_38 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_38.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1216%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_76).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_77).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_39 : Z := 10129165428713%Z.
Lemma piu_zz_segnode_1024_L1_39 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_39.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1248%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_78).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_79).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_40 : Z := 5945916853%Z.
Lemma piu_zz_segnode_1024_L1_40 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_40.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1280%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_80).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_81).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_41 : Z := 3381857%Z.
Lemma piu_zz_segnode_1024_L1_41 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_41.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1312%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_82).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_83).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_42 : Z := 42943091729407914043%Z.
Lemma piu_zz_segnode_1024_L1_42 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_42.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1344%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_84).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_85).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_43 : Z := 13100254651999%Z.
Lemma piu_zz_segnode_1024_L1_43 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1376%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_43.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1376%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1376%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1376%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_86).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_87).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_44 : Z := 14193295224877%Z.
Lemma piu_zz_segnode_1024_L1_44 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_44.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1408%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_88).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_89).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_45 : Z := 3904567%Z.
Lemma piu_zz_segnode_1024_L1_45 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_45.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1440%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_90).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_91).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_46 : Z := 63677945760295669009%Z.
Lemma piu_zz_segnode_1024_L1_46 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_46.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1472%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_92).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_93).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L1_47 : Z := 16914490471129%Z.
Lemma piu_zz_segnode_1024_L1_47 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1504%nat)%nat 32%nat)
        piu_zz_lit_segnode_L1_47.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1504%nat)%nat 32%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1504%nat)%nat (16%nat + 16%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat (512%nat + 1504%nat)%nat 16%nat 16%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_94).
  rewrite (Bid_elim Z _ _ piu_zz_segleaf_1024_95).
  vm_compute. reflexivity.
Defined.

(* Level L2: the 24 nodes of width 64, each the product of two level-L1 nodes. *)

Definition piu_zz_lit_segnode_L2_0 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_0 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 64%nat)
        piu_zz_lit_segnode_L2_0.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 32%nat 32%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_0).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_1).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_1 : Z := 240993413%Z.
Lemma piu_zz_segnode_1024_L2_1 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_1.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 64%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 64%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 96%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_2).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_3).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_2 : Z := 34560265595864823397307%Z.
Lemma piu_zz_segnode_1024_L2_2 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_2.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 128%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 128%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 160%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_4).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_5).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_3 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_3 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_3.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 192%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 192%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 224%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_6).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_7).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_4 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_4 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_4.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 256%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 256%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 288%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_8).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_9).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_5 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_5 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_5.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 320%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 320%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 352%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_10).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_11).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_6 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_6 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_6.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 384%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 384%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 416%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_12).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_13).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_7 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_7 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_7.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 448%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 448%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 480%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_14).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_15).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_8 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_8 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_8.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 512%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 512%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 544%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_16).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_17).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_9 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_9 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_9.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 576%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 576%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 608%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_18).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_19).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_10 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_10 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_10.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 640%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 640%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 672%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_20).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_21).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_11 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_11 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_11.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 704%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 704%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 736%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_22).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_23).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_12 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_12 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_12.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 768%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 768%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 800%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_24).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_25).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_13 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_13 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_13.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 832%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 832%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 864%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_26).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_27).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_14 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_14 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_14.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 896%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 896%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 928%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_28).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_29).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_15 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L2_15 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_15.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 960%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 960%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 992%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_30).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_31).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_16 : Z := 56865394614567338119872393817%Z.
Lemma piu_zz_segnode_1024_L2_16 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_16.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1024%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1024%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1056%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_32).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_33).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_17 : Z := 128611106227651318140672686626829%Z.
Lemma piu_zz_segnode_1024_L2_17 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_17.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1088%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1088%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1120%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_34).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_35).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_18 : Z := 68822798214809618534910799%Z.
Lemma piu_zz_segnode_1024_L2_18 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_18.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1152%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1152%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1184%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_36).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_37).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_19 : Z := 164631016011157872351560694541%Z.
Lemma piu_zz_segnode_1024_L2_19 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_19.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1216%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1216%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1248%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_38).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_39).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_20 : Z := 20108240530736021%Z.
Lemma piu_zz_segnode_1024_L2_20 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_20.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1280%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1280%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1312%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_40).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_41).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_21 : Z := 562565437199395808055697470121957%Z.
Lemma piu_zz_segnode_1024_L2_21 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_21.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1344%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1344%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1376%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_42).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_43).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_22 : Z := 55418672156312313259%Z.
Lemma piu_zz_segnode_1024_L2_22 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_22.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1408%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1408%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1440%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_44).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_45).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L2_23 : Z := 1077080006783590398598378654541161%Z.
Lemma piu_zz_segnode_1024_L2_23 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat 64%nat)
        piu_zz_lit_segnode_L2_23.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat 64%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat (32%nat + 32%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1472%nat)%nat)%nat 32%nat 32%nat)).
  replace (((512%nat + 1472%nat)%nat)%nat + 32%nat)%nat with ((512%nat + 1504%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_46).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L1_47).
  vm_compute. reflexivity.
Defined.

(* Level L3: the 12 nodes of width 128, each the product of two level-L2 nodes. *)

Definition piu_zz_lit_segnode_L3_0 : Z := 240993413%Z.
Lemma piu_zz_segnode_1024_L3_0 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 128%nat)
        piu_zz_lit_segnode_L3_0.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 64%nat 64%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_0).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_1).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_1 : Z := 34560265595864823397307%Z.
Lemma piu_zz_segnode_1024_L3_1 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_1.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 128%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 128%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 192%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_2).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_3).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_2 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L3_2 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_2.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 256%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 256%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 320%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_4).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_5).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_3 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L3_3 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_3.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 384%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 384%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 448%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_6).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_7).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_4 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L3_4 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_4.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 512%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 512%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 576%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_8).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_9).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_5 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L3_5 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_5.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 640%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 640%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 704%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_10).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_11).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_6 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L3_6 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_6.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 768%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 768%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 832%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_12).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_13).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_7 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L3_7 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_7.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 896%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 896%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 960%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_14).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_15).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_8 : Z := 7313521307451431107668513506938524668302370407828675205916293%Z.
Lemma piu_zz_segnode_1024_L3_8 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_8.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1024%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 1024%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 1088%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_16).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_17).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_9 : Z := 11330367194835009743332861277376710630880235351921248259%Z.
Lemma piu_zz_segnode_1024_L3_9 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_9.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1152%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 1152%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 1216%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_18).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_19).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_10 : Z := 11312201125484120454710612868165762297973842913097%Z.
Lemma piu_zz_segnode_1024_L3_10 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_10.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1280%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 1280%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 1344%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_20).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_21).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L3_11 : Z := 59690343782058438707635233794272350736328901141553699%Z.
Lemma piu_zz_segnode_1024_L3_11 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 128%nat)
        piu_zz_lit_segnode_L3_11.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 128%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat (64%nat + 64%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1408%nat)%nat)%nat 64%nat 64%nat)).
  replace (((512%nat + 1408%nat)%nat)%nat + 64%nat)%nat with ((512%nat + 1472%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_22).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L2_23).
  vm_compute. reflexivity.
Defined.

(* Level L4: the 6 nodes of width 256, each the product of two level-L3 nodes. *)

Definition piu_zz_lit_segnode_L4_0 : Z := 8328796360133942477159268938791%Z.
Lemma piu_zz_segnode_1024_L4_0 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 256%nat)
        piu_zz_lit_segnode_L4_0.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 256%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat (128%nat + 128%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 128%nat 128%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_0).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_1).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L4_1 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L4_1 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 256%nat)
        piu_zz_lit_segnode_L4_1.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 256%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat (128%nat + 128%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 256%nat)%nat)%nat 128%nat 128%nat)).
  replace (((512%nat + 256%nat)%nat)%nat + 128%nat)%nat with ((512%nat + 384%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_2).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_3).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L4_2 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L4_2 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 256%nat)
        piu_zz_lit_segnode_L4_2.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 256%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat (128%nat + 128%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 512%nat)%nat)%nat 128%nat 128%nat)).
  replace (((512%nat + 512%nat)%nat)%nat + 128%nat)%nat with ((512%nat + 640%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_4).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_5).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L4_3 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L4_3 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 256%nat)
        piu_zz_lit_segnode_L4_3.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat 256%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat)%nat (128%nat + 128%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 768%nat)%nat)%nat 128%nat 128%nat)).
  replace (((512%nat + 768%nat)%nat)%nat + 128%nat)%nat with ((512%nat + 896%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_6).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_7).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L4_4 : Z := 82864881900674544320472838784478716268775813748807512270236385037584401324739127272741465754824602449200694425983887%Z.
Lemma piu_zz_segnode_1024_L4_4 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 256%nat)
        piu_zz_lit_segnode_L4_4.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 256%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat (128%nat + 128%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1024%nat)%nat)%nat 128%nat 128%nat)).
  replace (((512%nat + 1024%nat)%nat)%nat + 128%nat)%nat with ((512%nat + 1152%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_8).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_9).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L4_5 : Z := 675229174111935541537857772615646169832571226346907235345531792532681660457577245330290185990815895803%Z.
Lemma piu_zz_segnode_1024_L4_5 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 256%nat)
        piu_zz_lit_segnode_L4_5.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat 256%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat)%nat (128%nat + 128%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1280%nat)%nat)%nat 128%nat 128%nat)).
  replace (((512%nat + 1280%nat)%nat)%nat + 128%nat)%nat with ((512%nat + 1408%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_10).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L3_11).
  vm_compute. reflexivity.
Defined.

(* Level L5: the 3 nodes of width 512, each the product of two level-L4 nodes. *)

Definition piu_zz_lit_segnode_L5_0 : Z := 8328796360133942477159268938791%Z.
Lemma piu_zz_segnode_1024_L5_0 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 512%nat)
        piu_zz_lit_segnode_L5_0.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 512%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat (256%nat + 256%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 256%nat 256%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L4_0).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L4_1).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L5_1 : Z := 1%Z.
Lemma piu_zz_segnode_1024_L5_1 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 512%nat)
        piu_zz_lit_segnode_L5_1.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat 512%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat)%nat (256%nat + 256%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 512%nat)%nat)%nat 256%nat 256%nat)).
  replace (((512%nat + 512%nat)%nat)%nat + 256%nat)%nat with ((512%nat + 768%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L4_2).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L4_3).
  vm_compute. reflexivity.
Defined.

Definition piu_zz_lit_segnode_L5_2 : Z := 55952785768675548034361900412474715052995675344307026774161847000580527642131154391315105228623328659734182119927787832095832935246092242086318822758131301712820890655029940504800548928719936786135693259988877548926261%Z.
Lemma piu_zz_segnode_1024_L5_2 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 512%nat)
        piu_zz_lit_segnode_L5_2.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat 512%nat)
    with (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat)%nat (256%nat + 256%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat ((512%nat + 1024%nat)%nat)%nat 256%nat 256%nat)).
  replace (((512%nat + 1024%nat)%nat)%nat + 256%nat)%nat with ((512%nat + 1280%nat)%nat)%nat by lia.
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L4_4).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L4_5).
  vm_compute. reflexivity.
Defined.

(* Level L6: the single node of width 1024, product of L5_0 and L5_1. *)

Definition piu_zz_lit_segnode_L6_0 : Z := 8328796360133942477159268938791%Z.
Lemma piu_zz_segnode_1024_L6_0 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 1024%nat)
        piu_zz_lit_segnode_L6_0.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 1024%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat ((512%nat + 512%nat)%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 512%nat 512%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L5_0).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L5_1).
  vm_compute. reflexivity.
Defined.

(* Root: the node of width 1536 at 512, product of L6_0 and L5_2. *)

Definition piu_zz_lit_segroot_1024 : Z := 466019358449499161219416843802933941126124938819010411389576778901548717596419299037600247417718190415659730905352862267026183003996370196407919017272806068866538344582596949009120661077582192368800955531281827217310314763808351876369227770981490451%Z.
Lemma piu_zz_segroot_1024 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 1536%nat)
        piu_zz_lit_segroot_1024.
Proof.
  apply Bid_intro.
  change (piu_zz_zprod_seg 1024%nat 512%nat 1536%nat)
    with (piu_zz_zprod_seg 1024%nat 512%nat (1024%nat + 512%nat)%nat).
  rewrite (Bid_elim Z _ _
             (piu_zz_zprod_seg_addsplit 1024%nat 512%nat 1024%nat 512%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L6_0).
  rewrite (Bid_elim Z _ _ piu_zz_segnode_1024_L5_2).
  vm_compute. reflexivity.
Defined.

(* Assumption audit: one line per merge certificate of this module. *)
Print Assumptions piu_zz_segnode_1024_L1_0.
Print Assumptions piu_zz_segnode_1024_L1_1.
Print Assumptions piu_zz_segnode_1024_L1_2.
Print Assumptions piu_zz_segnode_1024_L1_3.
Print Assumptions piu_zz_segnode_1024_L1_4.
Print Assumptions piu_zz_segnode_1024_L1_5.
Print Assumptions piu_zz_segnode_1024_L1_6.
Print Assumptions piu_zz_segnode_1024_L1_7.
Print Assumptions piu_zz_segnode_1024_L1_8.
Print Assumptions piu_zz_segnode_1024_L1_9.
Print Assumptions piu_zz_segnode_1024_L1_10.
Print Assumptions piu_zz_segnode_1024_L1_11.
Print Assumptions piu_zz_segnode_1024_L1_12.
Print Assumptions piu_zz_segnode_1024_L1_13.
Print Assumptions piu_zz_segnode_1024_L1_14.
Print Assumptions piu_zz_segnode_1024_L1_15.
Print Assumptions piu_zz_segnode_1024_L1_16.
Print Assumptions piu_zz_segnode_1024_L1_17.
Print Assumptions piu_zz_segnode_1024_L1_18.
Print Assumptions piu_zz_segnode_1024_L1_19.
Print Assumptions piu_zz_segnode_1024_L1_20.
Print Assumptions piu_zz_segnode_1024_L1_21.
Print Assumptions piu_zz_segnode_1024_L1_22.
Print Assumptions piu_zz_segnode_1024_L1_23.
Print Assumptions piu_zz_segnode_1024_L1_24.
Print Assumptions piu_zz_segnode_1024_L1_25.
Print Assumptions piu_zz_segnode_1024_L1_26.
Print Assumptions piu_zz_segnode_1024_L1_27.
Print Assumptions piu_zz_segnode_1024_L1_28.
Print Assumptions piu_zz_segnode_1024_L1_29.
Print Assumptions piu_zz_segnode_1024_L1_30.
Print Assumptions piu_zz_segnode_1024_L1_31.
Print Assumptions piu_zz_segnode_1024_L1_32.
Print Assumptions piu_zz_segnode_1024_L1_33.
Print Assumptions piu_zz_segnode_1024_L1_34.
Print Assumptions piu_zz_segnode_1024_L1_35.
Print Assumptions piu_zz_segnode_1024_L1_36.
Print Assumptions piu_zz_segnode_1024_L1_37.
Print Assumptions piu_zz_segnode_1024_L1_38.
Print Assumptions piu_zz_segnode_1024_L1_39.
Print Assumptions piu_zz_segnode_1024_L1_40.
Print Assumptions piu_zz_segnode_1024_L1_41.
Print Assumptions piu_zz_segnode_1024_L1_42.
Print Assumptions piu_zz_segnode_1024_L1_43.
Print Assumptions piu_zz_segnode_1024_L1_44.
Print Assumptions piu_zz_segnode_1024_L1_45.
Print Assumptions piu_zz_segnode_1024_L1_46.
Print Assumptions piu_zz_segnode_1024_L1_47.
Print Assumptions piu_zz_segnode_1024_L2_0.
Print Assumptions piu_zz_segnode_1024_L2_1.
Print Assumptions piu_zz_segnode_1024_L2_2.
Print Assumptions piu_zz_segnode_1024_L2_3.
Print Assumptions piu_zz_segnode_1024_L2_4.
Print Assumptions piu_zz_segnode_1024_L2_5.
Print Assumptions piu_zz_segnode_1024_L2_6.
Print Assumptions piu_zz_segnode_1024_L2_7.
Print Assumptions piu_zz_segnode_1024_L2_8.
Print Assumptions piu_zz_segnode_1024_L2_9.
Print Assumptions piu_zz_segnode_1024_L2_10.
Print Assumptions piu_zz_segnode_1024_L2_11.
Print Assumptions piu_zz_segnode_1024_L2_12.
Print Assumptions piu_zz_segnode_1024_L2_13.
Print Assumptions piu_zz_segnode_1024_L2_14.
Print Assumptions piu_zz_segnode_1024_L2_15.
Print Assumptions piu_zz_segnode_1024_L2_16.
Print Assumptions piu_zz_segnode_1024_L2_17.
Print Assumptions piu_zz_segnode_1024_L2_18.
Print Assumptions piu_zz_segnode_1024_L2_19.
Print Assumptions piu_zz_segnode_1024_L2_20.
Print Assumptions piu_zz_segnode_1024_L2_21.
Print Assumptions piu_zz_segnode_1024_L2_22.
Print Assumptions piu_zz_segnode_1024_L2_23.
Print Assumptions piu_zz_segnode_1024_L3_0.
Print Assumptions piu_zz_segnode_1024_L3_1.
Print Assumptions piu_zz_segnode_1024_L3_2.
Print Assumptions piu_zz_segnode_1024_L3_3.
Print Assumptions piu_zz_segnode_1024_L3_4.
Print Assumptions piu_zz_segnode_1024_L3_5.
Print Assumptions piu_zz_segnode_1024_L3_6.
Print Assumptions piu_zz_segnode_1024_L3_7.
Print Assumptions piu_zz_segnode_1024_L3_8.
Print Assumptions piu_zz_segnode_1024_L3_9.
Print Assumptions piu_zz_segnode_1024_L3_10.
Print Assumptions piu_zz_segnode_1024_L3_11.
Print Assumptions piu_zz_segnode_1024_L4_0.
Print Assumptions piu_zz_segnode_1024_L4_1.
Print Assumptions piu_zz_segnode_1024_L4_2.
Print Assumptions piu_zz_segnode_1024_L4_3.
Print Assumptions piu_zz_segnode_1024_L4_4.
Print Assumptions piu_zz_segnode_1024_L4_5.
Print Assumptions piu_zz_segnode_1024_L5_0.
Print Assumptions piu_zz_segnode_1024_L5_1.
Print Assumptions piu_zz_segnode_1024_L5_2.
Print Assumptions piu_zz_segnode_1024_L6_0.
Print Assumptions piu_zz_segroot_1024.
