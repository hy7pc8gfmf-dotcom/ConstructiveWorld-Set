(* ========================================================================= *)
(* Module   : zzphi_e_leaf48                                                 *)
(* Mission. Leaf 48 of 96 in the balanced-tree factorisation of zzPhi_1024:  *)
(*   the 16-wide segment product piu_zz_zprod_seg 1024 (512 + 768) 16 equals *)
(*   the literal piu_zz_lit_segA48 = 1 in Z, stated as a Set-level identity. *)
(* Dependencies. S01_BaseRing, piu_zz_tau_enclosure_bank4,                   *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing;                          *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of piu_zz_segleaf_1024_48 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_e.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q D:/ComplexAnalysis/attn/_local_set_vo_93 "" zzphi_e_leaf48.v *)
(* ========================================================================= *)
Require Import S01_BaseRing piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: segment literal and its Set-carried identity certificate. *)
Definition piu_zz_lit_segA48 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_48 : Id (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat) 16%nat) piu_zz_lit_segA48.
Proof. vm_compute. constructor. Defined.
