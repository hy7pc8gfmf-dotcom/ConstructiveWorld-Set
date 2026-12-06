(* ========================================================================= *)
(* Module   : zzphi_e_leaf43                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat ((512%nat + 672%nat)%nat + 16%nat)     *)
(*   16%nat and piu_zz_lit_segA43 are equal elements of Z, stated as a       *)
(*   Set-level identity: the 16-wide segment product of the 1024 face        *)
(*   starting at index (512 + 672) + 16 is certified by the literal          *)
(*   piu_zz_lit_segA43 = 1%Z through the identity type Id.                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; S01_BaseRing for the Set-level identity type     *)
(*   Id; Stdlib QArith, ZArith, Arith, PArith, Lia, List.                    *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_43 in piu_zz_tau_segtree_1024_leaf_d.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q                                  *)
(*   D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""      *)
(*   zzphi_e_leaf43.v                                                        *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA43 : Z := 1%Z.

Definition piu_zz_segleaf_1024_43 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 672%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA43.
Proof. vm_compute. apply id_refl. Defined.
