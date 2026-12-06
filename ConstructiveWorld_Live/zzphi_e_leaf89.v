(* ========================================================================= *)
(* Module   : zzphi_e_leaf89                                                 *)
(* Mission. Literal certificate for segment leaf 89 of 96 in the balanced    *)
(*   tree factorisation of zzPhi_1024: the 16-wide segment product           *)
(*   piu_zz_zprod_seg 1024 ((512 + 1408) + 16) 16 equals 3802499, carried    *)
(*   as a Set-level Id equality on Z through piu_zz_lit_segA89.              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_89 in piu_zz_tau_segtree_1024_leaf_h.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf89.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 0. Set-level carrier for the certificate equality. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 1. Segment leaf certificate: the 16-wide product equals 3802499. *)
Definition piu_zz_lit_segA89 : Z := 3802499%Z.

Definition piu_zz_segleaf_1024_89
  : Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1408%nat)%nat + 16%nat) 16%nat)
       piu_zz_lit_segA89.
Proof. vm_compute. apply Id_refl. Defined.
