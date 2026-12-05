(* ========================================================================= *)
(* Module   : zzphi_e_leaf47                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of zzPhi, taken at  *)
(*   index 1264, equals the literal piu_zz_lit_segA47 = 1%Z; the claim is    *)
(*   carried at type Z by the Set-level identity Id.                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing (Id carrier); Stdlib QArith,        *)
(*   ZArith, Arith, PArith, Lia, List.                                       *)
(* References. Statement twin of piu_zz_segleaf_1024_47 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_d.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <vo pool root> ""                 *)
(*   -Q <rolling vo root> "" zzphi_e_leaf47.v                                *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1: Set-carried segment certificate. *)
Definition piu_zz_lit_segA47 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_47 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 736%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA47.
Proof. vm_compute. constructor. Defined.
