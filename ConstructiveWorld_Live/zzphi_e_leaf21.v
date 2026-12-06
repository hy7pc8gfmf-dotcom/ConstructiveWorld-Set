(* ========================================================================= *)
(* Module   : zzphi_e_leaf21                                                 *)
(* Mission. Certificate for leaf 21 of 96 of the balanced-tree               *)
(*   factorisation of zzPhi_1024: the 16-wide segment product starting at    *)
(*   index 848 equals 1, stated as a Set-level Id equality on Z:             *)
(*   piu_zz_zprod_seg 1024 ((512 + 320) + 16) 16 = piu_zz_lit_segA21 (= 1).  *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith ZArith Arith         *)
(*   PArith Lia List.                                                        *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_21 in piu_zz_tau_segtree_1024_leaf_b.v; certificate *)
(*   shape follows piu_zz_tau_enclosure_literals.v.                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf21.v *)
(* ========================================================================= *)

Require S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: literal and segment certificate for leaf 21. *)
Definition piu_zz_lit_segA21 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_21 :
  S01_BaseRing.Id
    (piu_zz_zprod_seg 1024%nat ((512%nat + 320%nat)%nat + 16%nat) 16%nat)
    piu_zz_lit_segA21.
Proof. vm_compute. exact S01_BaseRing.id_refl. Defined.
