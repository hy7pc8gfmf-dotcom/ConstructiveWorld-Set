(* ========================================================================= *)
(* Module   : zzphi_e_leaf15                                                 *)
(* Mission. Literal certificate for leaf 15 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 224) + 16 equals the literal 1, carried   *)
(*   as a Set-level Id equality on Z.                                        *)
(* Dependencies. S01_BaseRing (Set carrier Id), piu_zz_tau_enclosure_bank4,  *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of piu_zz_segleaf_1024_15 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_b.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf15.v *)
(* ========================================================================= *)

Require Import S01_BaseRing piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1 : certificate literal *)
Definition piu_zz_lit_segA15 : Z := 1%Z.

(* Section 2 : Set-carried segment certificate *)
Lemma piu_zz_segleaf_1024_15 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 224%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA15.
Proof. vm_compute. constructor. Defined.
