(* ========================================================================= *)
(* Module   : zzphi_e_leaf68                                                 *)
(* Mission. piu_zz_zprod_seg 1024 (512 + 1088) 16 equals the literal         *)
(*   6677249744819, the 16-wide segment product of the balanced-tree         *)
(*   factorisation of zzPhi_1024, stated as a Set-level Id on Z.             *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing (these supply piu_zz_zprod_seg); S01_BaseRing     *)
(*   for the Set-level identity carrier; Stdlib QArith, ZArith, Arith,       *)
(*   PArith, Lia, List.                                                      *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_68 in piu_zz_tau_segtree_1024_leaf_f.v.             *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require S01_BaseRing.

(* Section 1: segment literal and its Set-level identity certificate. *)

Definition piu_zz_lit_segA68 : Z := 6677249744819%Z.

Lemma piu_zz_segleaf_1024_68 :
  S01_BaseRing.Id
    (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat) 16%nat)
    piu_zz_lit_segA68.
Proof. vm_compute. exact S01_BaseRing.id_refl. Defined.
