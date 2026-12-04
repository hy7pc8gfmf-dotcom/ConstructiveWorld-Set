(* ========================================================================= *)
(* Module   : zzphi_e_leaf10                                                *)
(* Mission. Literal certificate for one 16-wide block of the balanced-tree  *)
(*          factorisation of the 1024 segment face: the product             *)
(*          piu_zz_zprod_seg 1024%nat (512%nat + 160%nat) 16%nat -- the     *)
(*          block product over indices 673..688, each integer accepted by   *)
(*          the membership test zz_in_Pn 1024 -- equals 455621, pinned as   *)
(*          the constant piu_zz_lit_segA10 : Z.  The identity is stated as  *)
(*          a Set-carried [Bid Z] value, so the certified product is        *)
(*          directly extractable.                                           *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports piu_zz_tau_enclosure_  *)
(*          base: piu_zz_zprod_seg :1351); piu_zz_padic_clearing (the Set   *)
(*          identity mirror Bid :46, Bid_intro :55, zz_in_Pn :365);         *)
(*          piu_zz_poincare_engine; Stdlib ZArith.                          *)
(* References. piu_zz_tau_hb_wave3a (identical certificate shape over the   *)
(*          16-wide blocks 1985..2048, vm_compute closure, Defined);        *)
(*          piu_zz_tau_segtree_1024_leaf_a (twin leaf certificates).        *)
(* Constructivity. The single statement face is a decidable identity        *)
(*          between concrete Z carriers in the [Bid Z] form; no statement   *)
(*          carries a Prop predicate and no Set carrier embeds a Prop       *)
(*          component.  The proof body is vm_compute normalisation of the   *)
(*          pinned numerals closed by reflexivity; it closes Defined so     *)
(*          the carrier stays transparent and extractable; no pure-Prop     *)
(*          bridge occurs in this piece, so no opaque closing is needed.    *)
(*          Zero axioms, zero classical logic, zero shortcuts; the tail     *)
(*          audits the piece.                                               *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>     *)
(*          "" zzphi_e_leaf10.v  (single shot, that directory as workdir).  *)
(* ========================================================================= *)

Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import ZArith.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA10 : Z := 455621%Z.

Lemma piu_zz_segleaf_1024_10 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat) 16%nat)
       piu_zz_lit_segA10.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* Assumption audit: every theorem of this piece. *)
Print Assumptions piu_zz_lit_segA10.
Print Assumptions piu_zz_segleaf_1024_10.
