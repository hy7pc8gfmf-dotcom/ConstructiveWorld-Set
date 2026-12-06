(* ========================================================================= *)
(* Module   : zzphi_e_leaf27                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024%nat            *)
(*   ((512%nat + 416%nat)%nat + 16%nat) 16%nat of the 1024 face equals       *)
(*   piu_zz_lit_segA27 = 1%Z, stated as a Set-level identity via Id.         *)
(* Dependencies. S01_BaseRing (Id carrier), piu_zz_tau_enclosure_bank4,      *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_27 in piu_zz_tau_segtree_1024_leaf_c.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf27.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Literal certificate for segment A27 of the 1024 face. *)

Definition piu_zz_lit_segA27 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_27 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 416%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA27.
Proof. vm_compute. constructor. Defined.
