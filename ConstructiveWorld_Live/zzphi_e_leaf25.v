(* ========================================================================= *)
(* Module   : zzphi_e_leaf25                                                *)
(* Mission. Literal certificate for leaf 25 of 96 of the balanced-tree      *)
(*            factorisation of zzPhi_1024: the 16-wide segment product      *)
(*            piu_zz_zprod_seg 1024 ((512 + 384) + 16) 16 is pinned equal   *)
(*            to its literal value piu_zz_lit_segA25 = 1, the identity      *)
(*            carried as a Set-level Bid over Z.                            *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (transitively exports           *)
(*            piu_zz_tau_enclosure_base, piu_zz_zprod_seg :1351);           *)
(*            piu_zz_padic_clearing (Bid/Bid_intro);                        *)
(*            piu_zz_poincare_engine; Stdlib ZArith.                        *)
(* References. Statement twin of the inline certificate                     *)
(*            piu_zz_segleaf_1024_25 in piu_zz_tau_segtree_1024_leaf_c;     *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.      *)
(* Constructivity. The single conclusion is Set-carried: Bid is a           *)
(*            one-constructor Set inductive whose only constructor is       *)
(*            argument-free (the decidable Set mirror of eq at Z), so no    *)
(*            Prop component enters any carrier position. The proof body    *)
(*            is a constructive Prop derivation only: a vm_compute          *)
(*            normalisation over the concrete numeric pin, discharged by    *)
(*            reflexivity behind Bid_intro, ending Defined so the           *)
(*            certificate stays transparent and extractable. No Qed         *)
(*            occurs here, hence no opaque Prop bridge to justify; zero     *)
(*            axioms, zero admits, vm_compute confined to the concrete      *)
(*            numeric pin.                                                  *)
(* Build.    coqc -native-compiler no -q -Q <Live root> ""                  *)
(*            zzphi_e_leaf25.v (this directory as workdir).                 *)
(* ========================================================================= *)
From Stdlib Require Import ZArith.
Require Import piu_zz_padic_clearing piu_zz_poincare_engine.
Require Import piu_zz_tau_enclosure_bank4.

Definition piu_zz_lit_segA25 : Z := 1%Z.

Definition piu_zz_segleaf_1024_25 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 384%nat)%nat + 16%nat)%nat 16%nat)
       piu_zz_lit_segA25.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Assumption audit (the single certificate of this piece)       *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_25.
