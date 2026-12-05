(* ========================================================================= *)
(* Module   : zzphi_e_leaf46                                                 *)
(* Mission. Literal certificate for leaf 46 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 736) equals the stored integer literal    *)
(*   piu_zz_lit_segA46 (= 1), carried at the Set level as an Id over Z.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_46 in piu_zz_tau_segtree_1024_leaf_d.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live "" zzphi_e_leaf46.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1. Segment certificate: the 16-wide product meets its literal. *)

Definition piu_zz_lit_segA46 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_46 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 736%nat) 16%nat) piu_zz_lit_segA46.
Proof.
  exact (id_refl (A := Z)
                 (x := piu_zz_zprod_seg 1024%nat (512%nat + 736%nat) 16%nat)).
Defined.
