(* ========================================================================= *)
(* Module   : zzphi_e_leaf75                                                 *)
(* Mission. The 16-wide segment product of the 1024 face starting at index   *)
(*   (512 + 1184) + 16 equals the explicit integer literal 2965283:          *)
(*   piu_zz_zprod_seg 1024%nat ((512%nat + 1184%nat)%nat + 16%nat) 16%nat    *)
(*   = 2965283%Z, stated as a Set-carried identity Bid Z for leaf 75 of      *)
(*   the 96-leaf balanced segment-product factorization of Phi_1024.         *)
(* Dependencies. piu_zz_padic_clearing (Bid, BidRefl),                       *)
(*   piu_zz_tau_enclosure_base (piu_zz_zprod_seg);                           *)
(*   Stdlib ZArith, Arith.                                                   *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_75 in piu_zz_tau_segtree_1024_leaf_g;               *)
(*   Zeilberger and Zudilin, arXiv:1912.06345.                               *)
(* Constructivity. The identity is carried by Bid Z, a Prop-free Set-sorted  *)
(*   identity type with constructor BidRefl; the proof is vm_compute         *)
(*   normalisation closed by BidRefl, so the certificate value is checked    *)
(*   by the kernel at compile time. Zero axioms, zero admits, zero           *)
(*   classical logic, zero Prop carriers; the certificate ends Defined.      *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                 *)
(*   zzphi_e_leaf75.v                                                        *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Arith.Arith.
Require Import piu_zz_padic_clearing.
Require Import piu_zz_tau_enclosure_base.

(* ============================== *)
(* Section 1: leaf 75 certificate *)
(* ============================== *)

Definition piu_zz_lit_segA75 : Z := 2965283%Z.

Lemma piu_zz_segleaf_1024_75 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 1184%nat)%nat + 16%nat) 16%nat)
    piu_zz_lit_segA75.
Proof. vm_compute. apply BidRefl. Defined.

Print Assumptions piu_zz_segleaf_1024_75.
