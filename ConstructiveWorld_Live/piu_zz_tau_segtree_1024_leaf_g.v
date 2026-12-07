(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_g                                *)
(* Mission.  Concrete integer literal certificates for leaves 72..83 of the *)
(*           96-leaf balanced segment-product factorization of Phi_1024:    *)
(*           for each j in 72..83, the 16-wide segment product              *)
(*           piu_zz_zprod_seg 1024 (512 + 16*j) 16 equals the explicit      *)
(*           integer literal piu_zz_lit_segA<j> as a Set-carried identity.  *)
(* Dependencies. piu_zz_padic_clearing (Bid, BidRefl),                      *)
(*           piu_zz_tau_enclosure_base (piu_zz_zprod_seg);                  *)
(*           Stdlib ZArith, Arith.                                          *)
(* References. Zeilberger and Zudilin, arXiv:1912.06345 (discrete prime     *)
(*           product factorizations for pi irrationality measures);         *)
(*           consumed by the 95-node balanced merge tree for Phi_1024.      *)
(* Constructivity. Every statement is Set-carried via Bid Z (a Prop-free    *)
(*           Set-sorted Martin-Lof identity type with constructor BidRefl); *)
(*           zero Prop statements, zero Prop carrier components, zero       *)
(*           axioms, zero admits, zero classical logic. All definitions and *)
(*           certificates are transparent (Defined); vm_compute is confined *)
(*           strictly to concrete ground integer evaluations.               *)
(* Build.    rocq c -native-compiler no -q -Q <library root> ""             *)
(*           piu_zz_tau_segtree_1024_leaf_g.v (single shot, this directory  *)
(*           as workdir).                                                   *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Arith.Arith.
Require Import piu_zz_padic_clearing.
Require Import piu_zz_tau_enclosure_base.

(* ============================================================ *)
(* Section 1: Segment-product leaf certificates 72..83          *)
(* ============================================================ *)

Definition piu_zz_lit_segA72 : Z := 2782223%Z.
Lemma piu_zz_segleaf_1024_72 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat) 16%nat) piu_zz_lit_segA72.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA73 : Z := 1693%Z.
Lemma piu_zz_segleaf_1024_73 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1152%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA73.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA74 : Z := 4927393927%Z.
Lemma piu_zz_segleaf_1024_74 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1184%nat) 16%nat) piu_zz_lit_segA74.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA75 : Z := 2965283%Z.
Lemma piu_zz_segleaf_1024_75 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1184%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA75.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA76 : Z := 3017153%Z.
Lemma piu_zz_segleaf_1024_76 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat) 16%nat) piu_zz_lit_segA76.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA77 : Z := 5386921669%Z.
Lemma piu_zz_segleaf_1024_77 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1216%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA77.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA78 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_78 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat) 16%nat) piu_zz_lit_segA78.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA79 : Z := 10129165428713%Z.
Lemma piu_zz_segleaf_1024_79 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1248%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA79.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA80 : Z := 1801%Z.
Lemma piu_zz_segleaf_1024_80 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat) 16%nat) piu_zz_lit_segA80.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA81 : Z := 3301453%Z.
Lemma piu_zz_segleaf_1024_81 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1280%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA81.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA82 : Z := 1831%Z.
Lemma piu_zz_segleaf_1024_82 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat) 16%nat) piu_zz_lit_segA82.
Proof. vm_compute. apply BidRefl. Defined.

Definition piu_zz_lit_segA83 : Z := 1847%Z.
Lemma piu_zz_segleaf_1024_83 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1312%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA83.
Proof. vm_compute. apply BidRefl. Defined.

(* ============================================================ *)
(* Section 2: Assumption audit                                  *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_72.
Print Assumptions piu_zz_segleaf_1024_73.
Print Assumptions piu_zz_segleaf_1024_74.
Print Assumptions piu_zz_segleaf_1024_75.
Print Assumptions piu_zz_segleaf_1024_76.
Print Assumptions piu_zz_segleaf_1024_77.
Print Assumptions piu_zz_segleaf_1024_78.
Print Assumptions piu_zz_segleaf_1024_79.
Print Assumptions piu_zz_segleaf_1024_80.
Print Assumptions piu_zz_segleaf_1024_81.
Print Assumptions piu_zz_segleaf_1024_82.
Print Assumptions piu_zz_segleaf_1024_83.
