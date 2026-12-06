(* ========================================================================= *)
(* Module   : zzphi_e_leaf14                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 224%nat) 16%nat =           *)
(*   piu_zz_lit_segA14 (= 1%Z): the 16-wide segment product of the 1024 face *)
(*   of the balanced-tree factorisation of zzPhi_1024, taken at start index  *)
(*   736, carried as a Set-level Id certificate on Z.                        *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_14 in piu_zz_tau_segtree_1024_leaf_b.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root or vo pool> ""     *)
(*   -Q <rolling vo> "" zzphi_e_leaf14.v                                     *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 0: local Set carrier for equality data, following the repo-wide
   singleton Id pattern. *)
Inductive Id {A : Set} (x : A) : A -> Set :=
  Id_refl : Id x x.

(* Section 1: certificate value of leaf 14. *)
Definition piu_zz_lit_segA14 : Z := 1%Z.

(* Section 2: machine check of the segment product against the certificate. *)
Lemma piu_zz_segleaf_1024_14 :
  Id (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat) 16%nat) piu_zz_lit_segA14.
Proof. vm_compute. constructor. Defined.
