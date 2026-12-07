(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_h                                 *)
(* Mission.   Literal evaluation certificates for leaves 84..95 of the       *)
(*            96-leaf balanced segment-tree factorization of the discrete    *)
(*            prime-window product Phi_{1024}: each 16-wide integer product  *)
(*            segment [piu_zz_zprod_seg 1024 (512 + 16*j) 16] is certified   *)
(*            equal to its integer literal [piu_zz_lit_segA*] in [Bid Z].    *)
(* Dependencies. piu_zz_padic_clearing ([Bid], [BidRefl]);                   *)
(*            piu_zz_tau_enclosure_base ([piu_zz_zprod_seg]);                *)
(*            Stdlib [ZArith], [Arith].                                      *)
(* References. Zeilberger-Zudilin arXiv:1912.06345 (discrete prime-window    *)
(*            product Phi_n); balanced segment-tree leaf partition of        *)
(*            [piu_zz_zprod_seg 1024 512 1536] into 96 segments of width 16. *)
(* Constructivity. Every statement has Set-carried conclusion face [Bid Z],  *)
(*            a pure Set-sorted identity type with zero Prop components;     *)
(*            zero Prop statements, zero axioms, zero classical logic, zero  *)
(*            admits. All literal definitions and certificate lemmas close   *)
(*            transparently with [Defined], directly inhabiting [BidRefl Z]  *)
(*            by concrete [vm_compute] reduction on closed integer terms.    *)
(* Build.     rocq c -native-compiler no -q -Q <module root> ""              *)
(*            piu_zz_tau_segtree_1024_leaf_h.v (single shot).                *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_padic_clearing.
Require Import piu_zz_tau_enclosure_base.

(* ============================================================ *)
(* Section 1: Segment product literals and leaf certificates    *)
(*            (leaves 84..95, offsets 512 + 1344 .. 512 + 1520) *)
(* ============================================================ *)

Definition piu_zz_lit_segA84 : Z := 6500765177%Z.
Lemma piu_zz_segleaf_1024_84 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat)%nat 16%nat) piu_zz_lit_segA84.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA84). Defined.

Definition piu_zz_lit_segA85 : Z := 6605851859%Z.
Lemma piu_zz_segleaf_1024_85 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1344%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA85.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA85). Defined.

Definition piu_zz_lit_segA86 : Z := 3590989%Z.
Lemma piu_zz_segleaf_1024_86 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1376%nat)%nat 16%nat) piu_zz_lit_segA86.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA86). Defined.

Definition piu_zz_lit_segA87 : Z := 3648091%Z.
Lemma piu_zz_segleaf_1024_87 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1376%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA87.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA87). Defined.

Definition piu_zz_lit_segA88 : Z := 3732623%Z.
Lemma piu_zz_segleaf_1024_88 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat)%nat 16%nat) piu_zz_lit_segA88.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA88). Defined.

Definition piu_zz_lit_segA89 : Z := 3802499%Z.
Lemma piu_zz_segleaf_1024_89 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1408%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA89.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA89). Defined.

Definition piu_zz_lit_segA90 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_90 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat)%nat 16%nat) piu_zz_lit_segA90.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA90). Defined.

Definition piu_zz_lit_segA91 : Z := 3904567%Z.
Lemma piu_zz_segleaf_1024_91 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1440%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA91.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA91). Defined.

Definition piu_zz_lit_segA92 : Z := 15808695152273%Z.
Lemma piu_zz_segleaf_1024_92 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat)%nat 16%nat) piu_zz_lit_segA92.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA92). Defined.

Definition piu_zz_lit_segA93 : Z := 4028033%Z.
Lemma piu_zz_segleaf_1024_93 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1472%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA93.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA93). Defined.

Definition piu_zz_lit_segA94 : Z := 8295483311%Z.
Lemma piu_zz_segleaf_1024_94 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1504%nat)%nat 16%nat) piu_zz_lit_segA94.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA94). Defined.

Definition piu_zz_lit_segA95 : Z := 2039%Z.
Lemma piu_zz_segleaf_1024_95 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1504%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA95.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA95). Defined.

(* ============================================================ *)
(* Section 2: Assumption audit                                  *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_84.
Print Assumptions piu_zz_segleaf_1024_85.
Print Assumptions piu_zz_segleaf_1024_86.
Print Assumptions piu_zz_segleaf_1024_87.
Print Assumptions piu_zz_segleaf_1024_88.
Print Assumptions piu_zz_segleaf_1024_89.
Print Assumptions piu_zz_segleaf_1024_90.
Print Assumptions piu_zz_segleaf_1024_91.
Print Assumptions piu_zz_segleaf_1024_92.
Print Assumptions piu_zz_segleaf_1024_93.
Print Assumptions piu_zz_segleaf_1024_94.
Print Assumptions piu_zz_segleaf_1024_95.
