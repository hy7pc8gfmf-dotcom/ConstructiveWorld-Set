(* ========================================================================= *)
(* Module   : zzphi_e_leaf54                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   (512 + 864) equals 1: piu_zz_zprod_seg 1024%nat (512%nat + 864%nat)     *)
(*   16%nat = piu_zz_lit_segA54, the literal 1 of Z. This is leaf 54 of 96   *)
(*   in the balanced-tree factorisation of zzPhi_1024, stated as a           *)
(*   Set-level Z equality through the constructive identity carrier Id.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_54 *)
(*   in piu_zz_tau_segtree_1024_leaf_e.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf54.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA54 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_54 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 864%nat) 16%nat) piu_zz_lit_segA54.
Proof. vm_compute. reflexivity. Defined.
