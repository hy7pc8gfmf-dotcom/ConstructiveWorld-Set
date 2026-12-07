(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_c                                *)
(* Mission. Literal product certificates for leaves 24..35 of the 96-leaf   *)
(*            balanced-tree factorization of the n = 1024 discrete prime    *)
(*            product Phi_1024: each 16-term segment piu_zz_zprod_seg 1024  *)
(*            (512 + 16*j) 16 (j = 24..35) equals its integer literal       *)
(*            piu_zz_lit_segA* (= 1%Z), carried in the Set identity Bid.    *)
(* Dependencies. piu_zz_padic_clearing (Bid, BidRefl, zz_in_Pn);            *)
(*            piu_zz_tau_enclosure_base (piu_zz_zprod_seg);                 *)
(*            Stdlib ZArith, Arith.                                         *)
(* References. Zeilberger and Zudilin (arXiv:1912.06345, Lemmas 1-3) for    *)
(*            the discrete prime set P_n and product Phi_n; consumed by     *)
(*            the balanced segment-tree merge over the 96 leaves.           *)
(* Constructivity. All twelve leaf certificates carry Set-sorted identity   *)
(*            statements (Bid Z) with zero Prop predicates and zero         *)
(*            embedded Prop components. Every certificate closes Defined    *)
(*            via vm_compute on its concrete numeric pin and BidRefl;       *)
(*            transparent throughout, assumption-free, zero classical logic.*)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            piu_zz_tau_segtree_1024_leaf_c.v                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_padic_clearing piu_zz_tau_enclosure_base.

(* ========================================================================= *)
(* Section 1: Segment-product leaf certificates (leaves 24..35 of 96)       *)
(* ========================================================================= *)

Definition piu_zz_lit_segA24 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_24 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat) 16%nat) piu_zz_lit_segA24.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA25 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_25 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 384%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA25.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA26 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_26 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 416%nat) 16%nat) piu_zz_lit_segA26.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA27 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_27 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 416%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA27.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA28 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_28 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat) 16%nat) piu_zz_lit_segA28.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA29 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_29 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 448%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA29.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA30 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_30 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 480%nat) 16%nat) piu_zz_lit_segA30.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA31 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_31 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 480%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA31.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA32 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_32 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat) 16%nat) piu_zz_lit_segA32.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA33 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_33 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 512%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA33.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA34 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_34 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat) 16%nat) piu_zz_lit_segA34.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

Definition piu_zz_lit_segA35 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_35 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 544%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA35.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ========================================================================= *)
(* Section 2: Assumption audit                                              *)
(* ========================================================================= *)

Print Assumptions piu_zz_segleaf_1024_24.
Print Assumptions piu_zz_segleaf_1024_25.
Print Assumptions piu_zz_segleaf_1024_26.
Print Assumptions piu_zz_segleaf_1024_27.
Print Assumptions piu_zz_segleaf_1024_28.
Print Assumptions piu_zz_segleaf_1024_29.
Print Assumptions piu_zz_segleaf_1024_30.
Print Assumptions piu_zz_segleaf_1024_31.
Print Assumptions piu_zz_segleaf_1024_32.
Print Assumptions piu_zz_segleaf_1024_33.
Print Assumptions piu_zz_segleaf_1024_34.
Print Assumptions piu_zz_segleaf_1024_35.
