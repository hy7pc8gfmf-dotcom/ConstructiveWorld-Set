(* ========================================================================= *)
(* Module   : zzphi_e_leaf66                                                 *)
(* Mission. piu_zz_zprod_seg 1024 (512 + 1056) 16 equals 3926804047 : the    *)
(*   16-wide segment product of the 1024 face starting at index 1568, the    *)
(*   66th literal leaf of the balanced-tree factorisation of zzPhi_1024.     *)
(* Dependencies. S01_BaseRing; piu_zz_tau_enclosure_bank4,                   *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Literal certificates of the piu_zz_tau_enclosure bank;        *)
(*   statement twin of piu_zz_segleaf_1024_66 in the segment tree family.    *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf66.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA66 : Z := 3926804047%Z.

Lemma piu_zz_segleaf_1024_66 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat) 16%nat) piu_zz_lit_segA66) true.
Proof. vm_compute. reflexivity. Defined.
