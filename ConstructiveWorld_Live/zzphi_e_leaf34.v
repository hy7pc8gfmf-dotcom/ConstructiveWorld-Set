(* ========================================================================= *)
(* Module   : zzphi_e_leaf34                                                 *)
(* Mission. The 16-wide segment product of the balanced-tree factorisation   *)
(*   of zzPhi_1024, taken over the 1024 face starting at index 512 + 544,    *)
(*   equals 1: piu_zz_zprod_seg 1024%nat (512%nat + 544%nat) 16%nat =        *)
(*   piu_zz_lit_segA34, stated as the decidable Set-level Z equality         *)
(*   Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat) 16%nat)        *)
(*        piu_zz_lit_segA34) true.                                           *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Id carrier); Stdlib QArith,        *)
(*   ZArith, Arith, PArith, Lia, List.                                       *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_34 in piu_zz_tau_segtree_1024_leaf_c.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf34.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA34 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_34 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat) 16%nat)
             piu_zz_lit_segA34) true.
Proof. vm_compute. reflexivity. Defined.
