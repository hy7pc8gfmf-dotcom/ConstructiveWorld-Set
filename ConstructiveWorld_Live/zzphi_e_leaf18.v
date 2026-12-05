(* ========================================================================= *)
(* Module   : zzphi_e_leaf18                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 288%nat) 16%nat equals      *)
(*   piu_zz_lit_segA18 (= 1%Z): the 16-wide segment product of the           *)
(*   balanced-tree factorisation of zzPhi_1024, leaf 18 of 96, stated as a   *)
(*   Set-level Id equality on Z.                                             *)
(* Dependencies. S01_BaseRing, piu_zz_tau_enclosure_bank4,                   *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_18 in piu_zz_tau_segtree_1024_leaf_b.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf18.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Literal value certified by this leaf. *)
Definition piu_zz_lit_segA18 : Z := 1%Z.

(* Section 2. Set-carried certificate: the segment product normalises to the literal. *)
Lemma piu_zz_segleaf_1024_18 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat) 16%nat) piu_zz_lit_segA18.
Proof. vm_compute. exact id_refl. Defined.
