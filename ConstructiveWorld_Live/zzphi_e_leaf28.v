(* ========================================================================= *)
(* Module   : zzphi_e_leaf28                                                *)
(* Mission. Literal integer certificate for one 16-wide leaf of the       *)
(*            balanced-tree factorisation of the 1024-wide index face: the  *)
(*            segment product piu_zz_zprod_seg 1024 (512 + 448) 16         *)
(*            multiplies the integers in the block [960, 976) that satisfy  *)
(*            the boolean membership test zz_in_Pn 1024; no candidate in   *)
(*            this block passes that test, so the product equals the pinned *)
(*            unit piu_zz_lit_segA28 : Z := 1.                              *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg via the      *)
(*            bank3..base chain), piu_zz_poincare_engine, piu_zz_padic_    *)
(*            clearing (Bid, BidRefl); Stdlib QArith/ZArith/Arith/PArith/   *)
(*            Lia/List.                                                     *)
(* References. Statement twin of the inline certificate                    *)
(*            piu_zz_segleaf_1024_28 in piu_zz_tau_segtree_1024_leaf_c;    *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.     *)
(* Constructivity. Both faces of the identity are closed values of the Set *)
(*            carrier Z, stated as Bid Z x y (Set-sorted identity carrier:  *)
(*            zero Prop statement faces, zero embedded Prop components) and *)
(*            closed Defined by vm_compute normalisation plus the carrier   *)
(*            constructor BidRefl on the pinned numeral; the definition is  *)
(*            transparent. Zero axioms, zero hypotheses, zero classical    *)
(*            logic, zero admits; extraction-safe throughout.              *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>   *)
(*            "" zzphi_e_leaf28.v (single shot).                            *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* 16-wide segment [960, 976) of the 1024 face: the pinned literal unit. *)
Definition piu_zz_lit_segA28 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_28 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat) 16%nat) piu_zz_lit_segA28.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* Assumption audit. *)
Print Assumptions piu_zz_segleaf_1024_28.
