(* ========================================================================= *)
(* Module   : zzphi_e_leaf11                                                 *)
(* Mission. piu_zz_zprod_seg 1024 ((512 + 160) + 16) 16 equals 1%Z, the      *)
(*   16-wide segment product of the 1024 face starting at index             *)
(*   (512 + 160) + 16; the equality is carried in Set as the boolean        *)
(*   identity Id (Z.eqb (piu_zz_zprod_seg 1024 ((512 + 160) + 16) 16)       *)
(*   piu_zz_lit_segA11) true.                                               *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,        *)
(*   piu_zz_padic_clearing, S01_BaseRing (Set identity Id); Stdlib QArith,  *)
(*   ZArith, Arith, PArith, Lia, List.                                      *)
(* References. Statement twin of piu_zz_segleaf_1024_11 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_a.v; certificate shape follows            *)
(*   piu_zz_tau_enclosure_literals.v.                                       *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf11.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

Definition piu_zz_lit_segA11 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_11 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat ((512%nat + 160%nat)%nat + 16%nat) 16%nat)
            piu_zz_lit_segA11) true.
Proof. vm_compute. reflexivity. Defined.
