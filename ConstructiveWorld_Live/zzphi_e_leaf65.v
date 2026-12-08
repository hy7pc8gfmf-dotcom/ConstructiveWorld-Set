(* ========================================================================= *)
(* Module   : zzphi_e_leaf65                                                *)
(* Mission. Literal certificate for leaf 65 of the 96-leaf balanced-tree   *)
(*            factorization of zzPhi_1024: the 16-wide segment product      *)
(*            starting at index (512 + 1024) + 16, i.e.                     *)
(*            piu_zz_zprod_seg 1024 ((512 + 1024) + 16) 16, equals its      *)
(*            integer literal piu_zz_lit_segA65 (= 3793906009%Z); carried  *)
(*            as a Set-sorted identity (Bid Z), not a Prop equality.        *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (re-exports the base bank,      *)
(*            home of piu_zz_zprod_seg : piu_zz_tau_enclosure_base.v:1351), *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid, BidRefl   *)
(*            both :46); Stdlib ZArith, Arith.                              *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_65 in piu_zz_tau_segtree_1024_leaf_f.v    *)
(*            (:56); carrier shape follows the washed sibling               *)
(*            zzphi_e_leaf30.v (Bid-carried segment certificate).           *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set): zero Prop statements, zero     *)
(*            embedded Prop components. The proof body is vm_compute        *)
(*            normalisation on the concrete numeric pin 3793906009%Z,       *)
(*            closed by the constructor BidRefl and declared Defined        *)
(*            (transparent); zero Qed in this piece (no Qed-only Prop       *)
(*            proof bridge is used); assumption-free, no classical logic,   *)
(*            extraction-clean.                                             *)
(* Build. rocq c -native-compiler no -q -Q <library root> "" zzphi_e_leaf65.v *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ===================================================================== *)
(* Section 1: the leaf 65 segment-product certificate                    *)
(* ===================================================================== *)

Definition piu_zz_lit_segA65 : Z := 3793906009%Z.

Lemma piu_zz_segleaf_1024_65 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1024%nat)%nat + 16%nat) 16%nat)
       piu_zz_lit_segA65.
Proof. vm_compute. exact (BidRefl Z 3793906009%Z). Defined.

(* ===================================================================== *)
(* Section 2: assumption audit                                           *)
(* ===================================================================== *)

Print Assumptions piu_zz_segleaf_1024_65.
