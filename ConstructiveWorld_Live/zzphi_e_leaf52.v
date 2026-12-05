(* ========================================================================= *)
(* Module   : zzphi_e_leaf52                                                 *)
(* Mission. piu_zz_zprod_seg 1024%nat (512%nat + 832%nat) 16%nat equals      *)
(*   piu_zz_lit_segA52 = 1%Z: the 16-wide segment product of the 1024 face   *)
(*   starting at index (512%nat + 832%nat) = 1344, certified at Set level    *)
(*   through the Bid carrier of piu_zz_padic_clearing.                       *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,         *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia, List. *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_52 in piu_zz_tau_segtree_1024_leaf_e.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. The conclusion lives in Set; the proof is vm_compute      *)
(*   normalisation closed by Bid_intro and reflexivity, ending Defined;      *)
(*   zero axioms, zero admits, no classical extensions.                      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf52.v *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1. Certificate literal. *)
Definition piu_zz_lit_segA52 : Z := 1%Z.

(* Section 2. Segment product certificate, stated on the Set-level Bid carrier. *)
Lemma piu_zz_segleaf_1024_52 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat) 16%nat) piu_zz_lit_segA52.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.
