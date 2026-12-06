(* ========================================================================= *)
(* Module   : zzphi_e_leaf64                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat) 16%nat = 2390107  *)
(*   (via the literal piu_zz_lit_segA64) : the 16-wide segment product of    *)
(*   the 1024 face starting at index (512%nat + 1024%nat), leaf 64 of 96 in  *)
(*   the balanced-tree factorisation of zzPhi_1024, carried in the Set-level *)
(*   identity type Id.                                                       *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_64 in piu_zz_tau_segtree_1024_leaf_f.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf64.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier, literal, and certificate. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA64 : Z := 2390107%Z.

Definition piu_zz_segleaf_1024_64 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat) 16%nat) piu_zz_lit_segA64.
Proof. vm_compute. exact (Id_refl _). Defined.
