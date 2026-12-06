(* ========================================================================= *)
(* Module   : zzphi_e_leaf35                                                 *)
(* Mission. piu_zz_zprod_seg 1024 ((512 + 544) + 16) 16 equals 1 in Z: the   *)
(*   16-wide segment product of the 1024 face at start index 1072, leaf 35   *)
(*   of 96 in the balanced-tree factorisation of zzPhi_1024, carried as a    *)
(*   Set-level Id identity over Z.                                           *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of piu_zz_segleaf_1024_35 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_c.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf35.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Set carrier for identity of Z-valued certificate values. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2. Literal certificate: segment product at start index 1072. *)
Definition piu_zz_lit_segA35 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_35 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 544%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA35.
Proof. vm_compute. exact (Id_refl 1%Z). Defined.
