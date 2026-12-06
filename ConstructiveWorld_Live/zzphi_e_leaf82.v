(* ========================================================================= *)
(* Module   : zzphi_e_leaf82                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat) 16%nat equals     *)
(*   piu_zz_lit_segA82 (= 1831%Z): the 16-wide segment product of the        *)
(*   1024 face of the zzPhi_1024 balanced-tree factorisation, starting at    *)
(*   index (512%nat + 1312%nat), carried as a Set-level Id equality on Z.    *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Id carrier); Stdlib QArith,        *)
(*   ZArith, Arith, PArith, Lia, List.                                       *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_82 in piu_zz_tau_segtree_1024_leaf_g.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   zzphi_e_leaf82.v                                                        *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA82 : Z := 1831%Z.
Lemma piu_zz_segleaf_1024_82 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat) 16%nat)
     piu_zz_lit_segA82.
Proof. vm_compute. exact id_refl. Defined.
