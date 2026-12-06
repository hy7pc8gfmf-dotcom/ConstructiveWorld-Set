(* ========================================================================= *)
(* Module   : zzphi_e_leaf17                                                *)
(* Mission. Literal certificate for leaf 17 of the 96-leaf balanced-tree   *)
(*            factorization of the n = 1024 discrete prime product          *)
(*            zzPhi_1024: the 16-wide segment product starting at index     *)
(*            (512 + 256) + 16 of the 1024 face, namely                     *)
(*            piu_zz_zprod_seg 1024 ((512 + 256) + 16) 16, equals its       *)
(*            integer literal piu_zz_lit_segA17 (= 1%Z), carried as a      *)
(*            Set-sorted identity (Bid Z) rather than a Prop equality.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports the base bank, home   *)
(*            of piu_zz_zprod_seg :1351), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (Bid, BidRefl :46); Stdlib ZArith,      *)
(*            Arith.                                                        *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_17 in piu_zz_tau_segtree_1024_leaf_b.v;   *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.v.    *)
(* Constructivity. The conclusion face is a Set-sorted identity (Bid Z)     *)
(*            with zero Prop statements and zero embedded Prop components;  *)
(*            the proof body is vm_compute normalisation on the concrete    *)
(*            numeric pin, closed by BidRefl and declared Defined           *)
(*            (transparent), assumption-free, zero classical logic,         *)
(*            extraction-clean.                                             *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf17.v                                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine piu_zz_padic_clearing.

(* ============================================================ *)
(* Section 1: the leaf 17 segment-product certificate                       *)
(* ============================================================ *)

Definition piu_zz_lit_segA17 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_17 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 256%nat)%nat + 16%nat) 16%nat)
    piu_zz_lit_segA17.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* ============================================================ *)
(* Section 2: assumption audit                                              *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_17.
