(* ========================================================================= *)
(* Module   : zzphi_e_leaf50                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   1312 (512 + 800) equals the literal 1; stated as a boolean Z equality   *)
(*   carried in Set.                                                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_50 in piu_zz_tau_segtree_1024_leaf_e.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf50.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level equality carrier and the segment literal. *)

Inductive Id {A : Set} (x : A) : A -> Set := id_refl : Id x x.

Definition piu_zz_lit_segA50 : Z := 1%Z.

(* Section 2: the certificate. The 16-wide segment product over the 1024
   face at offset (512 + 800) normalises to the literal 1, so the boolean
   equality Z.eqb holds and the Set carrier Id is inhabited. *)

Lemma piu_zz_segleaf_1024_50 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 800%nat) 16%nat)
             piu_zz_lit_segA50) true.
Proof. vm_compute. exact (id_refl true). Defined.
