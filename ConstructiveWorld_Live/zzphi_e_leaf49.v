(* ========================================================================= *)
(* Module   : zzphi_e_leaf49                                                *)
(* Mission. Literal certificate for leaf 49 of the 96-leaf balanced-tree    *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024. By definition piu_zz_zprod_seg n lo len is the    *)
(*            product over j = 1..len of the index lo + j if it passes the  *)
(*            membership test zz_in_Pn n, and of 1 otherwise; this piece    *)
(*            pins the 16-factor product at n = 1024, offset ((512 + 768)   *)
(*            + 16) = 1296, to the integer literal piu_zz_lit_segA49        *)
(*            (= 1%Z). Every index 1297..1312 fails the test, because       *)
(*            p > 1024 gives 1024 mod p = 1024 and the clause               *)
(*            3 * (n mod p) < 2 * p would then force p > 1536.              *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (re-exports the Fixpoint        *)
(*            piu_zz_zprod_seg of piu_zz_tau_enclosure_base :1351),         *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (zz_in_Pn :365, *)
(*            Bid and BidRefl :46); Stdlib ZArith, Arith.                   *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_49 in piu_zz_tau_segtree_1024_leaf_e.v    *)
(*            (:41); carrier shape follows the sibling zzphi_e_leaf30.v.    *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set with single constructor          *)
(*            BidRefl : Bid A a a): zero Prop statement faces, zero embedded *)
(*            Prop components. The proof body is vm_compute normalisation   *)
(*            on the concrete numeric pin, closed by the constructor BidRefl *)
(*            itself (no Prop equality is used) and declared Defined; every *)
(*            closure is transparent (Defined only), assumption-free, zero  *)
(*            classical logic, extraction-clean.                            *)
(* Build. rocq c -native-compiler no -q -Q <library> "" zzphi_e_leaf49.v    *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 49 segment-product certificate                       *)
(* ============================================================ *)

Definition piu_zz_lit_segA49 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_49 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 768%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA49.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_49.
