(* ========================================================================= *)
(* Module   : zzphi_e_leaf79                                                 *)
(* Mission. Literal certificate for leaf 79 of the balanced-tree             *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 1248) + 16 equals 10129165428713,         *)
(*   stated as a Set-level equality.                                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set carrier Id); Stdlib QArith,    *)
(*   ZArith, Arith, PArith, Lia, List.                                       *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_79 in piu_zz_tau_segtree_1024_leaf_g.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   zzphi_e_leaf79.v                                                        *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1. Literal constant and its 16-wide segment certificate. *)

Definition piu_zz_lit_segA79 : Z := 10129165428713%Z.

Lemma piu_zz_segleaf_1024_79 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1248%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA79.
Proof. vm_compute. exact S01_BaseRing.id_refl. Defined.
