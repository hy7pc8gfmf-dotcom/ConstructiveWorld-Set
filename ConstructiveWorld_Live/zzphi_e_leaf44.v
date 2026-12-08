(* ========================================================================= *)
(* Module   : zzphi_e_leaf44                                                *)
(* Mission. Literal certificate for leaf 44 of the 96-leaf balanced-tree    *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024: with S x w := piu_zz_zprod_seg 1024 x w the       *)
(*            product of the integers p with x < p <= x + w passing the     *)
(*            membership test zz_in_Pn 1024 p (empty product 1), the leaf   *)
(*            product S (512 + 704) 16 equals its integer literal           *)
(*            piu_zz_lit_segA44 (= 1%Z); the statement is carried as a      *)
(*            Set-sorted identity (Bid Z) rather than a Prop equality.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports the base bank, home    *)
(*            of piu_zz_zprod_seg :1351), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (Bid :46, an inductive family Bid A a   *)
(*            : A -> Set with sole constructor BidRefl : Bid A a a);        *)
(*            Stdlib ZArith, Arith.                                         *)
(* References. Statement twin of the certificate piu_zz_segleaf_1024_44 in  *)
(*            piu_zz_tau_segtree_1024_leaf_d.v (:56); carrier shape follows *)
(*            the siblings zzphi_e_leaf00.v and zzphi_e_leaf30.v.           *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set) with zero Prop statements and   *)
(*            zero embedded Prop components; the proof body is vm_compute   *)
(*            normalisation on the concrete numeric pin, closed by BidRefl  *)
(*            and declared Defined (transparent); every closure in this     *)
(*            piece is transparent and there is no Qed; assumption-free,    *)
(*            zero classical logic, extraction-clean.                       *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf44.v                                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 44 segment-product certificate                       *)
(* ============================================================ *)

(* The lower endpoint is 512 + 704 = 1216. By definition the segment
   product multiplies, over k = 1217..1232, the integer k when the boolean
   membership test zz_in_Pn 1024 k holds and the unit otherwise. For
   1217 <= p <= 1232 one has 1024 mod p = 1024, so the last test inside
   zz_in_Pn reads 3 * 1024 < 2 * p, i.e. 3072 < 2 * p, which fails; hence
   every factor is the unit and the segment product is 1. *)
Definition piu_zz_lit_segA44 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_44 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat) 16%nat) piu_zz_lit_segA44.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_44.
