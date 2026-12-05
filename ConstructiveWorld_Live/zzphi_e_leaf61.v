(* ========================================================================= *)
(* Module   : zzphi_e_leaf61                                                 *)
(* Mission. piu_zz_zprod_seg 1024 ((512 + 960) + 16) 16 = piu_zz_lit_segA61  *)
(*   (= 1%Z): the 16-wide segment product of the zzPhi_1024 face starting    *)
(*   at index (512 + 960) + 16, stated as a Set-level Id equality on Z.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of piu_zz_segleaf_1024_61 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_f.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   zzphi_e_leaf61.v                                                        *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA61 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_61 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 960%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA61.
Proof.
  vm_compute.
  exact id_refl.
Defined.
