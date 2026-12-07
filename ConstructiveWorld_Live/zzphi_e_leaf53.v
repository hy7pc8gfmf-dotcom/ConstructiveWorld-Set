(* ========================================================================= *)
(* Module   : zzphi_e_leaf53                                                *)
(* Mission. Literal certificate for leaf 53 of the 96-leaf balanced-tree   *)
(*            factorization of the n = 1024 discrete prime product         *)
(*            zzPhi_1024: the 16-wide segment product starting at offset   *)
(*            (512 + 832) + 16, i.e. piu_zz_zprod_seg 1024 ((512 + 832)    *)
(*            + 16) 16, equals its integer literal piu_zz_lit_segA53       *)
(*            (= 1%Z); the statement is carried as a Set-sorted identity   *)
(*            (Bid Z) rather than a Prop equality.                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports the base bank, home   *)
(*            of piu_zz_zprod_seg :1351), piu_zz_poincare_engine (part of  *)
(*            the dependency closure of the base bank; no constant of it   *)
(*            is named here), piu_zz_padic_clearing (Bid and BidRefl, both  *)
(*            :46); Stdlib ZArith, Arith.                                   *)
(* References. The same certificate is stated and proved inline as         *)
(*            piu_zz_segleaf_1024_53 in piu_zz_tau_segtree_1024_leaf_e.v    *)
(*            (:57); carrier shape follows the same-form pieces             *)
(*            zzphi_e_leaf00.v and zzphi_e_leaf30.v.                        *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set) with zero Prop statements and   *)
(*            zero embedded Prop components; the proof body is vm_compute   *)
(*            normalisation on the concrete numeric pin, closed by BidRefl  *)
(*            and declared Defined (transparent); every closure in this     *)
(*            piece is transparent; assumption-free, zero classical logic,  *)
(*            extraction-clean.                                             *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf53.v                                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 53 segment-product certificate                       *)
(* ============================================================ *)

Definition piu_zz_lit_segA53 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_53 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 832%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA53.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_53.
