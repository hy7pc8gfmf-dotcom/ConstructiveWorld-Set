(* ========================================================================= *)
(* Module   : zzphi_e_leaf28                                                 *)
(* Mission. piu_zz_zprod_seg 1024 (512 + 448) 16 equals 1: the 16-wide       *)
(*   segment product of the 1024 face starting at index (512 + 448), stated  *)
(*   as a Set-level identity on Z.                                           *)
(* Dependencies. Set modules piu_zz_tau_enclosure_bank4,                     *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing, and the Set identity     *)
(*   carrier S01_BaseRing; Stdlib QArith, ZArith, Arith, PArith, Lia, List.  *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_28 in piu_zz_tau_segtree_1024_leaf_c.v; the         *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q D:/ComplexAnalysis/attn/_local_set_vo_93 "" -Q D:/ComplexAnalysis/attn/_mainwash_n9_sbx/seat_zzphi_e_leaf28 "" zzphi_e_leaf28.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* ------------------------------ Section 1 ------------------------------- *)
(* The machine-computed 16-wide segment product of the 1024 face starting   *)
(* at index (512 + 448) matches the stored literal.                         *)

Definition piu_zz_lit_segA28 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_28 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat) 16%nat) piu_zz_lit_segA28.
Proof. vm_compute. constructor. Defined.
