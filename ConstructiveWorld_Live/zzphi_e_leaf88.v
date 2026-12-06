(* ========================================================================= *)
(* Module   : zzphi_e_leaf88                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024 (512 + 1408)   *)
(*   16 of the balanced-tree factorisation of zzPhi_1024 equals the literal  *)
(*   3732623, stated as a Set-level Id equality on Z.                        *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Inline certificate piu_zz_segleaf_1024_88 in                  *)
(*   piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf88.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

Definition piu_zz_lit_segA88 : Z := 3732623%Z.

(* Section 1 : Set-carried segment certificate, closed by vm_compute. *)
Lemma piu_zz_segleaf_1024_88 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat) 16%nat) piu_zz_lit_segA88.
Proof. vm_compute. apply id_refl. Defined.
