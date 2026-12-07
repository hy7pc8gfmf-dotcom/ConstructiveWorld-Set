(* ========================================================================= *)
(* Module   : zzphi_e_leaf21                                                *)
(* Mission. Literal certificate for leaf 21 of 96, the balanced-tree        *)
(*            factorization of Phi_1024: the 16-wide segment product        *)
(*            piu_zz_zprod_seg 1024 ((512 + 320) + 16) 16 equals its        *)
(*            integer literal piu_zz_lit_segA21 (= 1%Z), carried as a       *)
(*            Set-sorted identity (Bid Z), extractable with no Prop face.   *)
(* Dependencies. piu_zz_padic_clearing (Bid, BidRefl);                      *)
(*            piu_zz_tau_enclosure_bank4 (exports piu_zz_zprod_seg through  *)
(*            bank3/bank2 down to piu_zz_tau_enclosure_base);               *)
(*            piu_zz_poincare_engine; Stdlib ZArith, Arith.                 *)
(* References. Statement twin of piu_zz_segleaf_1024_21 in                  *)
(*            piu_zz_tau_segtree_1024_leaf_b; certificate shape follows     *)
(*            piu_zz_tau_segtree_1024_leaf_c (Set-carrier family form).     *)
(* Constructivity. The single conclusion face is Set-sorted (Bid Z); zero   *)
(*            Prop statements, zero embedded Prop components, zero axioms,  *)
(*            zero admits, zero classical logic. vm_compute is confined to  *)
(*            the concrete numeric pin; both faces close Defined (fully     *)
(*            transparent), so no Qed-only bridge occurs in this piece.     *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                *)
(*            zzphi_e_leaf21.v (single shot, this directory as workdir).    *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_tau_enclosure_bank4.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Segment-product literal for leaf 21 (start index (512 + 320) + 16 = 848). *)
Definition piu_zz_lit_segA21 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_21 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 320%nat)%nat + 16%nat) 16%nat)
       piu_zz_lit_segA21.
Proof. vm_compute. exact (BidRefl Z 1%Z). Defined.

(* Assumption audit *)
Print Assumptions piu_zz_segleaf_1024_21.
