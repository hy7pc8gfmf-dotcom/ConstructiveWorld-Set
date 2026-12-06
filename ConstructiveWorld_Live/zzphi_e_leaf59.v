(* ========================================================================= *)
(* Module   : zzphi_e_leaf59                                                 *)
(* Mission. Literal certificate for leaf 59 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 928) + 16 equals 1, carried as a          *)
(*   Set-level equality over Z.                                              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_59 in piu_zz_tau_segtree_1024_leaf_e.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf59.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA59 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_59 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 928%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA59.
Proof. vm_compute. constructor. Defined.
