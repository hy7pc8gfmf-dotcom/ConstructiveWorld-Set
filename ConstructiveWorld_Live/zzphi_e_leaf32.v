(* ========================================================================= *)
(* Module   : zzphi_e_leaf32                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   (512 + 512) equals 1, as a Set-level equality carried by Id on Z:       *)
(*   piu_zz_zprod_seg 1024 (512 + 512) 16 = piu_zz_lit_segA32 (= 1%Z).       *)
(*   This is leaf 32 of the 96-leaf balanced factorisation of zzPhi_1024.    *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set-level Id carrier); Stdlib      *)
(*   QArith, ZArith, Arith, PArith, Lia, List.                               *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_32 *)
(*   in piu_zz_tau_segtree_1024_leaf_c.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf32.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1: literal target constant. *)
Definition piu_zz_lit_segA32 : Z := 1%Z.

(* Section 2: Set-carried certificate; the segment product meets the literal. *)
Definition piu_zz_segleaf_1024_32
  : Id (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat) 16%nat) piu_zz_lit_segA32
  := id_refl.
