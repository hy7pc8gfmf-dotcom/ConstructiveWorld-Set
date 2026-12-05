(* ========================================================================= *)
(* Module   : zzphi_e_leaf87                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat ((512%nat + 1376%nat)%nat + 16%nat)    *)
(*   16%nat equals piu_zz_lit_segA87 = 3648091%Z, the 16-wide segment        *)
(*   product of the 1024 face of zzPhi_1024 starting at that index; the      *)
(*   statement is a Set-level identity on Z.                                 *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,      *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of piu_zz_segleaf_1024_87 in                   *)
(*   piu_zz_tau_segtree_1024_leaf_h.v; certificate shape follows             *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf87.v *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1: literal segment certificate. *)
Definition piu_zz_lit_segA87 : Z := 3648091%Z.

(* Section 2: Set-carried identity, machine-checked by vm normalisation. *)
Lemma piu_zz_segleaf_1024_87 :
  Id (piu_zz_zprod_seg 1024%nat ((512%nat + 1376%nat)%nat + 16%nat) 16%nat)
     piu_zz_lit_segA87.
Proof. vm_compute. constructor. Defined.
