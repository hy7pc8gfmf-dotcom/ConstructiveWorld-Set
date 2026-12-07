(* ========================================================================= *)
(* Module   : zzphi_e_leaf52                                                 *)
(* Mission. Literal certificate for leaf 52 of the 96-leaf balanced-tree     *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024: the 16-wide segment product with lower endpoint    *)
(*            512 + 832 = 1344, i.e. piu_zz_zprod_seg 1024 (512 + 832) 16,  *)
(*            equals its integer literal piu_zz_lit_segA52 (= 1%Z); the      *)
(*            statement is carried as a Set-sorted identity (Bid Z) rather   *)
(*            than a Prop equality.                                          *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (re-exports the base bank,      *)
(*            home of piu_zz_zprod_seg :1351 in piu_zz_tau_enclosure_base), *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid and        *)
(*            BidRefl, both :46); Stdlib ZArith, Arith.                      *)
(* References. Statement twin of the certificate                          *)
(*            piu_zz_segleaf_1024_52 in piu_zz_tau_segtree_1024_leaf_e.v     *)
(*            (:53); carrier shape follows the single-leaf certificate      *)
(*            modules zzphi_e_leaf00.v and zzphi_e_leaf30.v.                 *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set) with zero Prop statements and   *)
(*            zero embedded Prop components; the proof body is vm_compute    *)
(*            normalisation on the concrete numeric pin, closed by BidRefl   *)
(*            and declared Defined (transparent); every closure in this     *)
(*            piece is transparent (each proof ends in Defined);            *)
(*            assumption-free, zero classical logic, extraction-clean.      *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                 *)
(*            zzphi_e_leaf52.v                                               *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 52 segment-product certificate                       *)
(* ============================================================ *)

(* The lower endpoint is 512 + 832 = 1344. By definition the segment product
   multiplies, over k = 1345..1360, the integer k when the boolean membership
   test zz_in_Pn 1024 k holds and the unit otherwise. For 1345 <= p <= 1360
   one has 1024 mod p = 1024, so the last test inside zz_in_Pn reads
   3 * 1024 < 2 * p, i.e. 3072 < 2 * p, which fails; hence every factor is
   the unit and the segment product is 1. *)
Definition piu_zz_lit_segA52 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_52 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat) 16%nat) piu_zz_lit_segA52.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_52.
