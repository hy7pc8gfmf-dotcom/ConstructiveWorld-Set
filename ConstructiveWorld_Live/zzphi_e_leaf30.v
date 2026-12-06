(* ========================================================================= *)
(* Module   : zzphi_e_leaf30                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 480%nat) 16%nat = 1%Z: the  *)
(*   16-wide segment product of the 1024 face starting at index 512 + 480,   *)
(*   one literal certificate of the balanced-tree factorisation of           *)
(*   zzPhi_1024, carried as a Set-level Z identity via Id.                   *)
(* Dependencies. S01_BaseRing (Id carrier), piu_zz_tau_enclosure_bank4,      *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Inline certificate piu_zz_segleaf_1024_30 in                  *)
(*   piu_zz_tau_segtree_1024_leaf_c; certificate shape follows               *)
(*   piu_zz_tau_enclosure_literals.                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf30.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA30 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_30 :
    Id (piu_zz_zprod_seg 1024%nat (512%nat + 480%nat) 16%nat)
       piu_zz_lit_segA30.
Proof. vm_compute. exact id_refl. Defined.
