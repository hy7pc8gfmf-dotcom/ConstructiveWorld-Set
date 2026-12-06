(* ========================================================================= *)
(* Module   : zzphi_e_leaf09                                                 *)
(* Mission. piu_zz_zprod_seg 1024 656 16 = 435599 : Z, the 16-wide segment   *)
(*   product of the 1024 face of zzPhi_1024 starting at index 656; leaf 09   *)
(*   certificate of the 96-leaf balanced factorisation.                      *)
(* Dependencies. S01_BaseRing (Set-level identity Id);                       *)
(*   piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg); piu_zz_poincare_engine;  *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_09 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_a.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf09.v *)
(* ========================================================================= *)
Require Import S01_BaseRing piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: literal certificate and its Set-carried identity statement. *)
Definition piu_zz_lit_segA9 : Z := 435599%Z.

Lemma piu_zz_segleaf_1024_9 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 128%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA9.
Proof. vm_compute. exact id_refl. Defined.
