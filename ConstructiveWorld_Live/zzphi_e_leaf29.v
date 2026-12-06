(* ========================================================================= *)
(* Module   : zzphi_e_leaf29                                                 *)
(* Mission. Literal certificate for leaf 29 of 96 in the balanced-tree       *)
(*   factorisation of zzPhi_1024: the 16-wide segment product of the 1024    *)
(*   face starting at index (512 + 448) + 16 equals 1, stated as the         *)
(*   Set-level Z equality Bid Z (piu_zz_zprod_seg 1024 ((512 + 448) + 16)    *)
(*   16) piu_zz_lit_segA29, where piu_zz_lit_segA29 = 1%Z.                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing (Set carrier Bid, constructor BidRefl);           *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_29 in piu_zz_tau_segtree_1024_leaf_c.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   zzphi_e_leaf29.v                                                        *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA29 : Z := 1%Z.

(* Section 1: leaf 29 segment product, carried in Set via Bid. *)
Lemma piu_zz_segleaf_1024_29
  : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 448%nat)%nat + 16%nat) 16%nat)
      piu_zz_lit_segA29.
Proof.
  exact (BidRefl Z 1%Z).
Defined.
