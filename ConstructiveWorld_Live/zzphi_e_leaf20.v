(* ========================================================================= *)
(* Module   : zzphi_e_leaf20                                                 *)
(* Mission. Leaf 20 of 96 of the balanced-tree factorisation of zzPhi_1024:  *)
(*   the 16-wide segment product of the 1024 face starting at index          *)
(*   (512 + 320) equals the literal 1 in Z. Formally, piu_zz_zprod_seg       *)
(*   1024 (512 + 320) 16 equals piu_zz_lit_segA20, carried as a Set-level    *)
(*   identity Id over Z.                                                     *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set identity carrier); Stdlib      *)
(*   QArith, ZArith, Arith, PArith, Lia, List.                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_20 in piu_zz_tau_segtree_1024_leaf_b.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf20.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

Definition piu_zz_lit_segA20 : Z := 1%Z.

(* Section 1: machine normalisation closes the identity. *)
Lemma piu_zz_segleaf_1024_20 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat) 16%nat) piu_zz_lit_segA20.
Proof. vm_compute. exact id_refl. Defined.
