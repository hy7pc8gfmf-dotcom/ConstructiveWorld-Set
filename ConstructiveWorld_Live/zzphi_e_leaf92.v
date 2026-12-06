(* ========================================================================= *)
(* Module   : zzphi_e_leaf92                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024 (512 + 1472)   *)
(*   16, taken over the 1024 face of the balanced-tree factorisation of      *)
(*   zzPhi_1024, equals the literal 15808695152273; the statement is         *)
(*   carried as a Set-level Id certificate on Z.                             *)
(* Dependencies. S01_BaseRing (Set carrier Id); piu_zz_tau_enclosure_bank4,  *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_92 in piu_zz_tau_segtree_1024_leaf_h.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf92.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA92 : Z := 15808695152273%Z.

Lemma piu_zz_segleaf_1024_92 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat) 16%nat) piu_zz_lit_segA92.
Proof.
  vm_compute. exact id_refl.
Defined.
