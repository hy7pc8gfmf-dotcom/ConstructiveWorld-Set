(* ========================================================================= *)
(* Module   : zzphi_e_leaf22                                                *)
(* Mission. Literal certificate for leaf 22 of 96 in the balanced-tree      *)
(*           factorisation of zzPhi_1024: the 16-wide segment product       *)
(*           piu_zz_zprod_seg 1024 (512 + 352) 16 equals the literal        *)
(*           piu_zz_lit_segA22 = 1, carried as a Set-level Z identity.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports piu_zz_zprod_seg       *)
(*           transitively via bank3/bank2/piu_zz_tau_enclosure_base),       *)
(*           piu_zz_poincare_engine, piu_zz_padic_clearing (Bid,            *)
(*           Bid_intro); Stdlib ZArith.                                     *)
(* References. Statement twin of piu_zz_segleaf_1024_22 in                  *)
(*           piu_zz_tau_segtree_1024_leaf_b (the sibling piece of the       *)
(*           same 96-leaf chain); certificate shape follows                 *)
(*           piu_zz_tau_enclosure_literals.                                 *)
(* Constructivity. Both conclusion faces are Set-carried: the identity      *)
(*           pin uses Bid, a single-constructor Set inductive whose only    *)
(*           constructor is argument-free (the decidable Set mirror of eq   *)
(*           at Z, landed in piu_zz_padic_clearing); no Prop statement      *)
(*           occurs, no order predicate and no sigT carrier occurs, so no   *)
(*           Prop component enters any carrier position.  Each piece ends   *)
(*           Defined so the certificate stays transparent and               *)
(*           extractable; the only Prop proof bridge consumed               *)
(*           (Bid_intro, opaque in its home module) mirrors the stdlib      *)
(*           eq_refl identity form.  The proof is vm_compute                *)
(*           normalisation over the concrete numeric pin                    *)
(*           (1024, 512 + 352, 16), discharged by reflexivity; zero         *)
(*           axioms, zero admits.                                           *)
(* Build. rocq c -native-compiler no -q -Q <module root> "" on this file,   *)
(*           single shot, this directory as workdir.                        *)
(* ========================================================================= *)
From Stdlib Require Import ZArith.
Require Import piu_zz_padic_clearing piu_zz_tau_enclosure_bank4
  piu_zz_poincare_engine.

(* The leaf literal and its 16-wide segment product identity. *)

Definition piu_zz_lit_segA22 : Z := 1%Z.

Definition piu_zz_segleaf_1024_22 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat)%nat 16%nat)
       piu_zz_lit_segA22.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* Assumption audit. *)
Print Assumptions piu_zz_lit_segA22.
Print Assumptions piu_zz_segleaf_1024_22.
