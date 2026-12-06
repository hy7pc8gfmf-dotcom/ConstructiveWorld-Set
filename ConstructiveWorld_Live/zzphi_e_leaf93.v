(* ========================================================================= *)
(* Module   : zzphi_e_leaf93                                                 *)
(* Mission. Literal certificate for leaf 93 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index ((512 + 1472) + 16) equals 4028033, formally     *)
(*   piu_zz_zprod_seg 1024 ((512 + 1472) + 16) 16 = piu_zz_lit_segA93,       *)
(*   carried as a Set-level Id equality on Z.                                *)
(* Dependencies. S01_BaseRing; piu_zz_tau_enclosure_bank4,                   *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of piu_zz_segleaf_1024_93 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf93.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA93 : Z := 4028033%Z.

Lemma piu_zz_segleaf_1024_93 :
    Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1472%nat)%nat + 16%nat) 16%nat)
       piu_zz_lit_segA93.
Proof. vm_compute. exact id_refl. Defined.
