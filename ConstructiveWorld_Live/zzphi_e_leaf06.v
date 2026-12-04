(* ========================================================================= *)
(* Module   : zzphi_e_leaf06                                                *)
(* Mission. Literal certificate for leaf 06 of 96, the balanced-tree        *)
(*           factorisation of the 1024 face of zzPhi_1024: the 16-wide      *)
(*           segment product piu_zz_zprod_seg 1024%nat (512%nat + 96%nat)   *)
(*           16%nat over the index window 608..623 equals its pinned        *)
(*           literal 381923%Z. The identity is carried as the Set-valued    *)
(*           equality Bid Z, not Prop eq, so the certificate face stays     *)
(*           extractable.                                                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (transitively exports           *)
(*           piu_zz_tau_enclosure_base: piu_zz_zprod_seg :1351),            *)
(*           piu_zz_padic_clearing (Bid :46, Bid_intro :55),                *)
(*           piu_zz_poincare_engine; Stdlib ZArith, Arith.                  *)
(* References. Statement twin of the inline certificate                     *)
(*           piu_zz_segleaf_1024_06 in piu_zz_tau_segtree_1024_leaf_a;      *)
(*           carrier shape follows the sibling leaf certificates            *)
(*           piu_zz_tau_segtree_1024_leaf_e (piu_zz_segleaf_1024_48..59).   *)
(* Constructivity. The statement face is Set-carried (Bid Z, the Set-valued *)
(*           identity of piu_zz_padic_clearing); zero Prop statement faces, *)
(*           zero axioms, zero classical logic. The proof body applies the  *)
(*           Prop bridge Bid_intro (opaque in its home module, mirroring    *)
(*           the stdlib identity form) and closes by vm_compute            *)
(*           normalisation of the fully concrete pin under reflexivity;     *)
(*           the lemma closes Defined so the Set witness stays transparent  *)
(*           and extractable; this file itself contains no Qed.             *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live root>    *)
(*           "" zzphi_e_leaf06.v, single shot.                              *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.
Require Import piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.

(* ============================================================ *)
(* Section L0: the literal certificate (index window 608..623)               *)
(* ============================================================ *)

Definition piu_zz_lit_segA6 : Z := 381923%Z.

Lemma piu_zz_segleaf_1024_6 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat) 16%nat) piu_zz_lit_segA6.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section A: assumption audit (the theorem of this piece)                   *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_6.
