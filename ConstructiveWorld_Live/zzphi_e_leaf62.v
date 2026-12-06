(* ========================================================================= *)
(* Module   : zzphi_e_leaf62                                                 *)
(* Mission. The 16-wide segment product of the zzPhi_1024 balanced-tree      *)
(*   factorisation, taken on the 1024 face from index (512 + 992), equals    *)
(*   the literal piu_zz_lit_segA62 = 1 as a Z value; the equality is         *)
(*   carried as a Set-level Id certificate over Z.                           *)
(* Dependencies. S01_BaseRing (Set carrier Id), piu_zz_tau_enclosure_bank4,  *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_62 in piu_zz_tau_segtree_1024_leaf_f.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <rolling vo> ""     *)
(*   -Q <seat dir> "" zzphi_e_leaf62.v                                       *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA62 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_62 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 992%nat) 16%nat) piu_zz_lit_segA62.
Proof. vm_compute. exact id_refl. Defined.
