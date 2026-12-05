(* ========================================================================= *)
(* Module   : zzphi_e_leaf16                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 256%nat) 16%nat =           *)
(*   piu_zz_lit_segA16 (= 1%Z): the 16-wide segment product of the 1024      *)
(*   face starting at index (512%nat + 256%nat), stated as a Set-level Z     *)
(*   equality.                                                               *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia,       *)
(*   List.                                                                   *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_16 in piu_zz_tau_segtree_1024_leaf_b.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf16.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA16 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_16 : piu_zz_zprod_seg 1024%nat (512%nat + 256%nat) 16%nat = piu_zz_lit_segA16.
Proof. vm_compute. reflexivity. Defined.
