(* ========================================================================= *)
(* Module   : zzphi_e_leaf51                                                 *)
(* Mission. Literal certificate for leaf 51 of the 96-leaf balanced-tree     *)
(*            factorization of the n = 1024 discrete prime product           *)
(*            zzPhi_1024: the 16-wide segment product with lower endpoint    *)
(*            (512 + 800) + 16 = 1312, i.e. piu_zz_zprod_seg 1024            *)
(*            ((512 + 800) + 16) 16, equals its integer literal              *)
(*            piu_zz_lit_segA51 (= 1%Z); the statement is carried as a       *)
(*            Set-sorted identity (Bid Z) rather than a Prop equality.       *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports the base bank, home     *)
(*            of piu_zz_zprod_seg :1351), piu_zz_poincare_engine,            *)
(*            piu_zz_padic_clearing (Bid, BidRefl :46); Stdlib ZArith,       *)
(*            Arith.                                                         *)
(* References. Statement twin of the inline certificate                      *)
(*            piu_zz_segleaf_1024_51 in piu_zz_tau_segtree_1024_leaf_e.v     *)
(*            (:49); carrier shape follows the sibling modules               *)
(*            zzphi_e_leaf00.v and zzphi_e_leaf30.v (Bid-carried segment     *)
(*            certificates).                                                 *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,      *)
(*            an Inductive family into Set) with zero Prop statements and    *)
(*            zero embedded Prop components; the proof body is vm_compute    *)
(*            normalisation on the concrete numeric pin, closed by BidRefl   *)
(*            and declared Defined (transparent); every closure in this      *)
(*            piece is transparent; assumption-free, zero classical logic,   *)
(*            extraction-clean.                                              *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                 *)
(*            zzphi_e_leaf51.v                                               *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 51 segment-product certificate           *)
(* ============================================================ *)

(* The lower endpoint is (512 + 800) + 16 = 1312. By definition the segment
   product multiplies, over k = 1313..1328, the integer k when the boolean
   membership test zz_in_Pn 1024 k holds and the unit otherwise. For
   1313 <= p <= 1328 one has 1024 mod p = 1024, so the last test inside
   zz_in_Pn reads 3 * 1024 < 2 * p, i.e. 3072 < 2 * p, which fails; hence
   every factor is the unit and the segment product is 1. *)
Definition piu_zz_lit_segA51 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_51 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 800%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA51.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                  *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_51.
