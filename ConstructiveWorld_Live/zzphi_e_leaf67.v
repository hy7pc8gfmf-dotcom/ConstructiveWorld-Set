(* ========================================================================= *)
(* Module   : zzphi_e_leaf67                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat ((512%nat + 1056%nat)%nat + 16%nat)   *)
(*   16%nat equals 1597 as a Set-level identity on Z, carried by Id: the    *)
(*   16-wide segment product of the 1024 face of the balanced-tree          *)
(*   factorisation of zzPhi_1024, starting at index ((512 + 1056) + 16).    *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,        *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,     *)
(*   PArith, Lia, List.                                                     *)
(* References. Statement twin of piu_zz_segleaf_1024_67 in                  *)
(*   piu_zz_tau_segtree_1024_leaf_f.v; literal style follows                *)
(*   piu_zz_tau_enclosure_literals.v.                                       *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   zzphi_e_leaf67.v                                                       *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing S01_BaseRing.

Definition piu_zz_lit_segA67 : Z := 1597%Z.

Definition piu_zz_segleaf_1024_67 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1056%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA67 := id_refl.
