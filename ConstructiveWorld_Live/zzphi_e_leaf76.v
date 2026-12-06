(* ========================================================================= *)
(* Module   : zzphi_e_leaf76                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat) 16%nat equals     *)
(*   piu_zz_lit_segA76 (= 3017153%Z); this is the 16-wide segment product    *)
(*   of the 1024 face starting at index 1728, carried as a Set-level Z       *)
(*   identity via the Id inductive.                                          *)
(* Dependencies. S01_BaseRing (Set-level Id carrier),                       *)
(*   piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,                    *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate piu_zz_segleaf_1024_76 *)
(*   in piu_zz_tau_segtree_1024_leaf_g.v; certificate shape follows          *)
(*   piu_zz_tau_enclosure_literals.v.                                        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf76.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1: segment product certificate at index 1728 *)

Definition piu_zz_lit_segA76 : Z := 3017153%Z.

Lemma piu_zz_segleaf_1024_76 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat) 16%nat) piu_zz_lit_segA76.
Proof. vm_compute. exact id_refl. Defined.
