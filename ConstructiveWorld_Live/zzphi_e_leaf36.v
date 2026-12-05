(* ========================================================================= *)
(* Module   : zzphi_e_leaf36                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of the balanced     *)
(*   tree factorisation of zzPhi_1024, taken from index 512 + 576, equals    *)
(*   1; the statement is carried in Set as Bid Z                             *)
(*   (piu_zz_zprod_seg 1024 (512 + 576) 16) piu_zz_lit_segA36.               *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_36 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_d.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf36.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA36 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_36 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat) 16%nat) piu_zz_lit_segA36.
Proof. vm_compute. exact (BidRefl Z piu_zz_lit_segA36). Defined.
