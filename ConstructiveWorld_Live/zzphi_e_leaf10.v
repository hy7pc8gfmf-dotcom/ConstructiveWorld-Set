(* ========================================================================= *)
(* Module   : zzphi_e_leaf10                                                 *)
(* Mission. Leaf 10 of 96 of the balanced-tree factorisation of zzPhi_1024:  *)
(*   the 16-wide segment product of the 1024 face starting at index          *)
(*   (512 + 160) equals the literal 455621, stated as a Set-carried          *)
(*   Bid Z (piu_zz_zprod_seg 1024 512+160 16) piu_zz_lit_segA10 identity,    *)
(*   with piu_zz_lit_segA10 = 455621.                                        *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing (Bid carrier); Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_10 in piu_zz_tau_segtree_1024_leaf_a.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   zzphi_e_leaf10.v                                                        *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: literal certificate value. *)
Definition piu_zz_lit_segA10 : Z := 455621%Z.

(* Section 2: Set-carried segment product certificate. *)
Lemma piu_zz_segleaf_1024_10 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat) 16%nat) piu_zz_lit_segA10.
Proof. vm_compute. apply BidRefl. Defined.
