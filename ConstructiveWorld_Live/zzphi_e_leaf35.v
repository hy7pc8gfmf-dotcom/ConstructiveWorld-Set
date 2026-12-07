(* ========================================================================= *)
(* Module   : zzphi_e_leaf35                                                *)
(* Mission. Literal certificate for leaf 35 of the 96-leaf balanced-tree    *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024: the 16-wide segment product starting at index     *)
(*            (512 + 544) + 16, i.e. piu_zz_zprod_seg 1024                  *)
(*            ((512 + 544) + 16) 16, equals its integer literal             *)
(*            piu_zz_lit_segA35 (= 1%Z); the statement is carried as a      *)
(*            Set-sorted identity (Bid Z) rather than a Prop equality.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports the base bank, home    *)
(*            of piu_zz_zprod_seg :1351), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (Bid, BidRefl :46; zz_in_Pn :365);      *)
(*            Stdlib ZArith, Arith.                                         *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_35 in piu_zz_tau_segtree_1024_leaf_c.v    *)
(*            (:86); carrier shape follows the sibling                      *)
(*            zzphi_e_leaf00.v (Bid-carried segment certificate).           *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set) with zero Prop statements and   *)
(*            zero embedded Prop components; the proof body is vm_compute   *)
(*            normalisation on the concrete numeric pin, closed by BidRefl  *)
(*            and declared Defined (transparent); every closure in this     *)
(*            piece is transparent; assumption-free, zero classical logic   *)
(*            and extraction-clean.                                         *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf35.v                                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 35 segment-product certificate                       *)
(* ============================================================ *)

(* The lower endpoint is (512 + 544) + 16 = 1072. By definition the segment
   product multiplies, over k = 1073..1088, the integer k when the boolean
   membership test zz_in_Pn 1024 k holds and the unit otherwise. For
   1073 <= p <= 1088 one has 1024 mod p = 1024 and 3 * 1024 >= 2 * p, so the
   last test inside zz_in_Pn fails at every such p: every factor is the unit
   and the segment product is 1. *)
Definition piu_zz_lit_segA35 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_35 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 544%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA35.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_35.
