(* ========================================================================= *)
(* Module   : zzphi_e_leaf22                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   512 + 352 equals 1:                                                     *)
(*   piu_zz_zprod_seg 1024%nat (512%nat + 352%nat) 16%nat                    *)
(*     = piu_zz_lit_segA22 (= 1%Z), carried as a Set-level Id equality on Z. *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set-level Id carrier);             *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_22 *)
(*   in piu_zz_tau_segtree_1024_leaf_b.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf22.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

Definition piu_zz_lit_segA22 : Z := 1%Z.

(* Set-level certificate: the segment product normalises to the literal. *)
Theorem piu_zz_segleaf_1024_22 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat) 16%nat) piu_zz_lit_segA22.
Proof.
  vm_compute. exact id_refl.
Defined.
