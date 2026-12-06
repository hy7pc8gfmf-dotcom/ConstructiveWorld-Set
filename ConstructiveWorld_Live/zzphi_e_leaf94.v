(* ========================================================================= *)
(* Module   : zzphi_e_leaf94                                                 *)
(* Mission. The 16-wide segment product piu_zz_zprod_seg 1024%nat            *)
(*   (512%nat + 1504%nat) 16%nat of the 1024 face starting at index          *)
(*   512 + 1504 equals piu_zz_lit_segA94 = 8295483311%Z, carried as a        *)
(*   Set-level Id equality on Z.                                             *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_94 *)
(*   in piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf94.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

Definition piu_zz_lit_segA94 : Z := 8295483311%Z.
Lemma piu_zz_segleaf_1024_94 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1504%nat) 16%nat) piu_zz_lit_segA94.
Proof. vm_compute. exact id_refl. Defined.
