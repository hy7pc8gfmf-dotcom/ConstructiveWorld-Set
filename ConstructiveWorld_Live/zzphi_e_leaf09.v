(* ========================================================================= *)
(* Module   : zzphi_e_leaf09                                                *)
(* Mission. Literal certificate for leaf 09 of the 96-piece balanced-tree  *)
(*            factorisation of the n = 1024 auxiliary product: the 16-wide  *)
(*            window product starting at index 656 = 512 + 128 + 16,        *)
(*            piu_zz_zprod_seg 1024 656 16, equals the literal pin          *)
(*            piu_zz_lit_segA9 := 435599%Z (in this segment the boolean    *)
(*            window zz_in_Pn 1024 admits exactly the twin primes 659 and  *)
(*            661, and 659 * 661 = 435599; all other factors are 1%Z).      *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Export chain down to the      *)
(*            fixpoint piu_zz_zprod_seg), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (boolean zz_in_Pn); Stdlib              *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                          *)
(* References. Statement twin of the inline certificate                    *)
(*            piu_zz_segleaf_1024_09 in piu_zz_tau_segtree_1024_leaf_a.v;   *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.v and *)
(*            the landed sibling zzphi_e_leaf07.v.                          *)
(* Constructivity. Both conclusion faces are equalities between closed     *)
(*            Z-valued Set terms; eq over Z is the only Prop occurrence    *)
(*            and is proof-irrelevant for extraction, so the conclusion is *)
(*            Set-carrier extractable. The only in-carrier predicate,      *)
(*            zz_in_Pn, is boolean-valued (a Set-carried decidable form):  *)
(*            no Prop component sits inside the Set carrier. The literal   *)
(*            Definition piu_zz_lit_segA9 stays transparent; Qed closes    *)
(*            only the pure Prop equality bridge, discharged by vm_compute *)
(*            on the concrete numeric pin followed by reflexivity. Zero    *)
(*            axioms, zero admits, zero classical logic.                   *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                 *)
(*            zzphi_e_leaf09.v                                             *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA9 : Z := 435599%Z.

Lemma piu_zz_segleaf_1024_9 : piu_zz_zprod_seg 1024%nat ((512%nat + 128%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA9.
Proof.
  vm_compute. reflexivity.
Qed.

Print Assumptions piu_zz_segleaf_1024_9.
