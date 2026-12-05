(* ========================================================================= *)
(* Module   : zzphi_e_leaf42                                                 *)
(* Mission. The 16-wide segment product of the 1024-leaf face of the         *)
(*   balanced-tree factorisation of zzPhi, taken at start index 512 + 672,   *)
(*   equals the stored literal piu_zz_lit_segA42 = 1; stated as a boolean    *)
(*   equality on Z held by the Set-level identity type Id.                   *)
(* Dependencies. S01_BaseRing (Set identity type Id); piu_zz_tau_enclosure_  *)
(*   bank4, piu_zz_poincare_engine, piu_zz_padic_clearing;                   *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of piu_zz_segleaf_1024_42 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_d.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf42.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA42 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_42 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 672%nat) 16%nat)
            piu_zz_lit_segA42) true.
Proof. vm_compute. reflexivity. Defined.
