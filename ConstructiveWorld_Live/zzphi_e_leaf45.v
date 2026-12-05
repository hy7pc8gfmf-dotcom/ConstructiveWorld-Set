(* ========================================================================= *)
(* Module   : zzphi_e_leaf45                                                 *)
(* Mission. Literal certificate for leaf 45 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product over the       *)
(*   1024 face at start index ((512 + 704) + 16) equals 1, carried at the    *)
(*   Set level as Id on Z between piu_zz_zprod_seg and the literal.          *)
(* Dependencies. S01_BaseRing (Set identity carrier Id),                     *)
(*   piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,                     *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Twin statement of piu_zz_segleaf_1024_45 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_d.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf45.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1: literal and Set-carried segment certificate *)
Definition piu_zz_lit_segA45 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_45 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 704%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA45.
Proof. vm_compute. constructor. Defined.
