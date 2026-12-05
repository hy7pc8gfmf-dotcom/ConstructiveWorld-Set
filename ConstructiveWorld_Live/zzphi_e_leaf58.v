(* ========================================================================= *)
(* Module   : zzphi_e_leaf58                                                 *)
(* Mission. The 16-wide segment product of the 1024 factorisation face       *)
(*   starting at index (512%nat + 928%nat) equals 1%Z. The certificate is    *)
(*   carried at the Set level: Id (Z.eqb (piu_zz_zprod_seg 1024%nat          *)
(*   (512%nat + 928%nat) 16%nat) piu_zz_lit_segA58) true, where the literal  *)
(*   piu_zz_lit_segA58 is 1%Z and Id is the Set-level identity type.         *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing (piu_zz_zprod_seg is fixed in                     *)
(*   piu_zz_tau_enclosure_base); Stdlib QArith, ZArith, Arith, PArith,       *)
(*   Lia, List.                                                              *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_58 in piu_zz_tau_segtree_1024_leaf_e.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: Set-level identity carrier; upstream deps export none. *)
Inductive Id {A : Set} (x : A) : A -> Set := Id_refl : Id x x.

(* Section 2: literal certificate value for leaf 58. *)
Definition piu_zz_lit_segA58 : Z := 1%Z.

(* Section 3: Set-carried statement; Z.eqb agreement replaces Prop eq. *)
Lemma piu_zz_segleaf_1024_58 :
  Id (Z.eqb (piu_zz_zprod_seg 1024%nat (512%nat + 928%nat) 16%nat)
            piu_zz_lit_segA58) true.
Proof. vm_compute. exact (Id_refl _). Defined.
