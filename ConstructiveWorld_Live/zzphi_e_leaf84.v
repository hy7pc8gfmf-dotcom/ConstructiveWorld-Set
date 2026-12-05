(* ========================================================================= *)
(* Module   : zzphi_e_leaf84                                                 *)
(* Mission. The 16-wide segment product over the 1024 entry face of the      *)
(*   balanced-tree factorisation of zzPhi_1024, taken at segment start index *)
(*   512 + 1344, equals 6500765177:                                          *)
(*   Id (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat) 16%nat)              *)
(*     piu_zz_lit_segA84, with piu_zz_lit_segA84 = 6500765177%Z.             *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin piu_zz_segleaf_1024_84 in                      *)
(*   piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   zzphi_e_leaf84.v                                                        *)
(* ========================================================================= *)

(* Section 1: upstream segment product, Set equality carrier, literal value. *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

Definition piu_zz_lit_segA84 : Z := 6500765177%Z.

(* Section 2: Set-carried certificate for the 16-wide segment product. *)
Lemma piu_zz_segleaf_1024_84 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat) 16%nat) piu_zz_lit_segA84.
Proof. vm_compute. reflexivity. Defined.
