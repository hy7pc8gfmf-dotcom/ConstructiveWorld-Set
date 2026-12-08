(* ========================================================================= *)
(* Module   : zzphi_e_leaf71                                                *)
(* Mission. Literal certificate for leaf 71 of the 96-leaf balanced-tree   *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024: the 16-wide segment product starting at index     *)
(*            (512 + 1120) + 16, i.e. piu_zz_zprod_seg 1024                 *)
(*            ((512 + 1120) + 16) 16, equals its integer literal            *)
(*            piu_zz_lit_segA71 (= 2755591%Z); the statement is carried as  *)
(*            a Set-sorted identity (Bid Z) rather than a Prop equality.    *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (transitively re-exports the    *)
(*            base bank, home of the Fixpoint piu_zz_zprod_seg :1351 in     *)
(*            piu_zz_tau_enclosure_base), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (Bid and BidRefl both :46); Stdlib      *)
(*            ZArith, Arith.                                                *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_71 in piu_zz_tau_segtree_1024_leaf_f.v    *)
(*            (:84); carrier shape follows the washed sibling               *)
(*            zzphi_e_leaf30.v (Bid-carried segment certificate).           *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z,     *)
(*            an Inductive family into Set) with zero Prop statements and   *)
(*            zero embedded Prop components; the proof body is vm_compute   *)
(*            normalisation on the concrete numeric pin, closed by BidRefl  *)
(*            and declared Defined (transparent); zero Qed anywhere in this *)
(*            piece; assumption-free, zero classical logic, extraction-     *)
(*            clean.                                                        *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf71.v (cpu_guard_v3-wrapped fastcheck).            *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 71 segment-product certificate                       *)
(* ============================================================ *)

Definition piu_zz_lit_segA71 : Z := 2755591%Z.

Lemma piu_zz_segleaf_1024_71 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1120%nat)%nat + 16%nat) 16%nat)
       piu_zz_lit_segA71.
Proof. vm_compute. exact (BidRefl Z 2755591%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_71.
