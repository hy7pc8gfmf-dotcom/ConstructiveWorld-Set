(* ========================================================================= *)
(* Module   : zzphi_e_leaf74                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of the balanced     *)
(*   tree factorisation of zzPhi_1024, taken from index 512 + 1184, equals   *)
(*   4927393927: piu_zz_zprod_seg 1024 (512 + 1184) 16 = piu_zz_lit_segA74,  *)
(*   stated at the Set level as Bid Z between the two sides.                 *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_74 in the inline        *)
(*   leaf family of the 1024 segment tree; shape follows                     *)
(*   piu_zz_tau_enclosure_literals.                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf74.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: literal target of the leaf segment *)
Definition piu_zz_lit_segA74 : Z := 4927393927%Z.

(* Section 2: Set-carried identity between the segment product and the literal *)
Lemma piu_zz_segleaf_1024_74 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1184%nat) 16%nat) piu_zz_lit_segA74.
Proof. vm_compute. constructor. Defined.
