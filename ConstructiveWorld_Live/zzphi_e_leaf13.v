(* ========================================================================= *)
(* Module   : zzphi_e_leaf13                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat ((512%nat + 192%nat)%nat + 16%nat)     *)
(*   16%nat = piu_zz_lit_segA13 (= 1%Z), the 16-wide segment product of the  *)
(*   1024 face starting at index ((512%nat + 192%nat)%nat + 16%nat); this is *)
(*   leaf 13 of 96 of the balanced-tree factorisation of zzPhi_1024, carried *)
(*   as the Set-level identity Id (piu_zz_zprod_seg ...) piu_zz_lit_segA13.  *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin piu_zz_segleaf_1024_13 in                      *)
(*   piu_zz_tau_segtree_1024_leaf_b.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf13.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1: leaf 13 segment certificate, Set-carried by Id on Z. *)
Definition piu_zz_lit_segA13 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_13
  : Id (piu_zz_zprod_seg 1024%nat ((512%nat + 192%nat)%nat + 16%nat) 16%nat)
       piu_zz_lit_segA13.
Proof. vm_compute. exact id_refl. Defined.
