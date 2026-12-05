(* ========================================================================= *)
(* Module   : zzphi_e_leaf31                                                 *)
(* Mission. Literal segment certificate for leaf 31 of 96 in the balanced-   *)
(*   tree factorisation of zzPhi_1024: the 16-wide segment product           *)
(*   piu_zz_zprod_seg 1024 ((512 + 480) + 16) 16 of the 1024 face starting   *)
(*   at index ((512 + 480) + 16) equals piu_zz_lit_segA31, which holds       *)
(*   1%Z; the Z equality is carried at the level of Set through Id.          *)
(* Dependencies. S01_BaseRing (Set carrier Id), piu_zz_tau_enclosure_bank4,  *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing;                          *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_31 in piu_zz_tau_segtree_1024_leaf_c.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf31.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: literal segment certificate. *)

Definition piu_zz_lit_segA31 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_31 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 480%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA31.
Proof. vm_compute. apply id_refl. Defined.
