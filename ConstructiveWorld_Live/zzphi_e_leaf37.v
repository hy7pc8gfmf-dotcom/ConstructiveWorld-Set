(* ========================================================================== *)
(* Module   : zzphi_e_leaf37                                                 *)
(* Mission. Segment certificate 37 of 96 in the balanced-tree factorisation  *)
(*   of zzPhi_1024: the 16-wide Z product of the segment of the 1024 face    *)
(*   starting at index ((512 + 576) + 16) equals 1. The equality is carried  *)
(*   as a Set-level identity Id on Z between the computed product and the    *)
(*   literal piu_zz_lit_segA37.                                              *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set-level identity carrier);       *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Leaf table of 96 segment literals over the zzPhi_1024 face;   *)
(*   certificate shape follows the frozen enclosure literal series.          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf37.v *)
(* ========================================================================== *)
Require Import S01_BaseRing piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA37 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_37 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 576%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA37.
Proof. vm_compute. exact id_refl. Defined.
