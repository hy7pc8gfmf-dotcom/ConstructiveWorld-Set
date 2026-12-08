(* ========================================================================= *)
(* Module   : zzphi_e_leaf18                                                *)
(* Mission. Literal certificate for leaf 18 of 96 of the balanced-tree      *)
(*            factorisation of the integer zzPhi_1024: the 16-wide segment  *)
(*            product of the 1024 face starting at index (512 + 288)        *)
(*            equals its pinned integer literal piu_zz_lit_segA18 (= 1),    *)
(*            stated as a Set-sorted identity (Bid Z) rather than a Prop    *)
(*            equality, so the certificate face is extraction-safe.         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (export chain reaches           *)
(*            piu_zz_tau_enclosure_base, home of the Fixpoint               *)
(*            piu_zz_zprod_seg :1351), piu_zz_poincare_engine,              *)
(*            piu_zz_padic_clearing (Bid, BidRefl :46); Stdlib ZArith,      *)
(*            Arith.                                                        *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_18 in piu_zz_tau_segtree_1024_leaf_b.v;   *)
(*            carrier shape follows the landed sibling certificates         *)
(*            zzphi_e_leaf00 / zzphi_e_leaf12 in this library.              *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z)     *)
(*            with zero Prop statements and zero embedded Prop components;  *)
(*            the proof body is vm_compute normalisation on the concrete    *)
(*            numeric pin, closed by BidRefl, with the certificate lemma    *)
(*            declared Defined (transparent); zero axioms, zero classical   *)
(*            logic, zero admits, extraction-clean. No Qed in this file,    *)
(*            hence no Constructivity exception is declared.                *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf18.v (single shot).                               *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine
  piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 18 segment-product certificate                        *)
(* ============================================================ *)

Definition piu_zz_lit_segA18 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_18 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat) 16%nat)
       piu_zz_lit_segA18.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                               *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_18.
