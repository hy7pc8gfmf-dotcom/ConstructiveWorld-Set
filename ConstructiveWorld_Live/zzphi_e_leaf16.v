(* ========================================================================= *)
(* Module   : zzphi_e_leaf16                                                *)
(* Mission.  Literal certificate for leaf 16 of 96 of the balanced-tree     *)
(*            factorisation of zzPhi_1024: the 16-wide segment product      *)
(*            piu_zz_zprod_seg 1024 (512 + 256) 16, taken over the segment  *)
(*            of the 1024 face starting at index 768, equals the literal    *)
(*            piu_zz_lit_segA16 = 1, carried as a Set-level identity.       *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg, reached      *)
(*            through the bank export chain rooted at                       *)
(*            piu_zz_tau_enclosure_base); piu_zz_padic_clearing             *)
(*            (Bid/Bid_intro); piu_zz_poincare_engine; Stdlib ZArith.       *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_16 in piu_zz_tau_segtree_1024_leaf_b;     *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.      *)
(* Constructivity. The conclusion is Set-carried: Bid is a                  *)
(*            single-constructor Set inductive whose only constructor is    *)
(*            argument-free (the decidable Set mirror of eq at Z, landed in *)
(*            piu_zz_padic_clearing); no order predicate and no sigT        *)
(*            carrier occurs, so no Prop component enters a carrier         *)
(*            position. The proof body is a vm_compute normalisation over   *)
(*            the concrete numeric pin, discharged by reflexivity behind    *)
(*            Bid_intro, and ends Defined so the certificate stays          *)
(*            transparent and extractable. No Qed appears in this piece,    *)
(*            hence no opaque Prop bridge to justify; zero axioms, zero     *)
(*            admits.                                                       *)
(* Build.    rocq c -native-compiler no -q -Q <Live root> ""                *)
(*            zzphi_e_leaf16.v (this directory as workdir).                 *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4 piu_zz_poincare_engine
  piu_zz_padic_clearing.
From Stdlib Require Import ZArith.

(* ============================================================ *)
(* Section L: the leaf-16 literal pin (the 16-wide segment of    *)
(*  the 1024 face starting at index 512 + 256 = 768).            *)
(* ============================================================ *)

Definition piu_zz_lit_segA16 : Z := 1%Z.

Definition piu_zz_segleaf_1024_16 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 16%nat)
       piu_zz_lit_segA16.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section A: assumption audit                                   *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_16.
