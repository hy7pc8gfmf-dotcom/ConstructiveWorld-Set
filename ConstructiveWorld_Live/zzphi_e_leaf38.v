(* ========================================================================= *)
(* Module   : zzphi_e_leaf38                                                *)
(* Mission. Literal certificate for leaf 38 of the 96-leaf balanced-tree   *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024: the 16-wide segment product                       *)
(*            piu_zz_zprod_seg 1024 (512 + 608) 16 equals its integer       *)
(*            literal piu_zz_lit_segA38 (= 1%Z), carried as a Set-sorted    *)
(*            identity (Bid Z) rather than a Prop equality.                 *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (home of piu_zz_zprod_seg),     *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid, BidRefl); *)
(*            Stdlib ZArith, Arith.                                         *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_38 in piu_zz_tau_segtree_1024_leaf_d.v.   *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z)     *)
(*            with zero Prop statements and zero embedded Prop components;  *)
(*            the proof body is vm_compute normalisation on the concrete    *)
(*            numeric pin, closed by BidRefl and declared Defined           *)
(*            (transparent), assumption-free, zero classical logic,         *)
(*            extraction-clean.                                             *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf38.v                                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ==================================================================== *)
(* Section 1: the leaf 38 segment-product certificate                    *)
(* ==================================================================== *)

Definition piu_zz_lit_segA38 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_38 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 608%nat) 16%nat) piu_zz_lit_segA38.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ==================================================================== *)
(* Section 2: assumption audit                                           *)
(* ==================================================================== *)

Print Assumptions piu_zz_segleaf_1024_38.
