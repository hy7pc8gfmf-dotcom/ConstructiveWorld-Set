(* ========================================================================= *)
(* Module   : zzphi_e_leaf07                                                *)
(* Mission. Literal certificate for leaf 07 of the 96-piece balanced-tree  *)
(*            factorisation of the n = 1024 auxiliary product: the 16-wide  *)
(*            window product starting at index 624 = 512 + 96 + 16,         *)
(*            piu_zz_zprod_seg 1024 624 16, equals the literal pin          *)
(*            piu_zz_lit_segA7 := 631%Z (631 is prime and is the only      *)
(*            factor of the segment that survives the boolean primality    *)
(*            window zz_in_Pn 1024, all other factors collapse to 1%Z).     *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Export chain down to the      *)
(*            fixpoint piu_zz_zprod_seg), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (boolean zz_in_Pn); Stdlib              *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                          *)
(* References. Statement twin of the inline certificate                    *)
(*            piu_zz_segleaf_1024_07 in piu_zz_tau_segtree_1024_leaf_a.v;   *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.v and *)
(*            the landed sibling piu_zz_tau_hb_wave1.v.                     *)
(* Constructivity. Both conclusion faces are equalities between closed     *)
(*            Z-valued Set terms; eq over Z is the only Prop occurrence    *)
(*            and is proof-irrelevant for extraction, so both conclusions  *)
(*            are Set-carrier extractable. The only in-carrier predicate,  *)
(*            zz_in_Pn, is boolean-valued (Set-carried decidable form):    *)
(*            no Prop component sits inside the Set carrier. The literal   *)
(*            Definition piu_zz_lit_segA7 stays transparent; Qed closes    *)
(*            only the pure Prop equality bridge, discharged by vm_compute *)
(*            on the concrete numeric pin followed by reflexivity. Zero    *)
(*            axioms, zero admits, zero classical logic.                   *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                 *)
(*            zzphi_e_leaf07.v                                             *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA7 : Z := 631%Z.

Lemma piu_zz_segleaf_1024_7 : piu_zz_zprod_seg 1024%nat ((512%nat + 96%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA7.
Proof.
  vm_compute. reflexivity.
Qed.

Print Assumptions piu_zz_segleaf_1024_7.
