(* ========================================================================= *)
(* Module   : zzphi_e_leaf23                                                *)
(* Mission. Literal integer certificate for one 16-wide leaf of the       *)
(*            balanced-tree factorisation of the 1024-wide index face: the  *)
(*            segment product piu_zz_zprod_seg 1024 ((512 + 352) + 16) 16   *)
(*            multiplies the integers in the block [880, 896) that satisfy  *)
(*            the boolean membership test zz_in_Pn 1024; here the block     *)
(*            selection is empty, so the product equals the pinned unit     *)
(*            piu_zz_lit_segA23 : Z := 1.                                   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (piu_zz_zprod_seg via the      *)
(*            bank3..base chain; zz_in_Pn of piu_zz_padic_clearing),        *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib         *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                          *)
(* References. Statement twin of the inline certificate                    *)
(*            piu_zz_segleaf_1024_23 in piu_zz_tau_segtree_1024_leaf_b;    *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.     *)
(* Constructivity. Both sides of the equality are closed values of the    *)
(*            Set carrier Z: zz_in_Pn is boolean-valued, so the segment     *)
(*            product reduces to a concrete integer and the statement face  *)
(*            is a decidable equality between computable Z carriers, fully  *)
(*            extraction-safe. The single proof is vm_compute               *)
(*            normalisation closed by reflexivity on the pinned numerals;   *)
(*            Qed appears only on this pure Prop computation bridge. Zero   *)
(*            axioms, zero hypotheses, zero classical logic, zero admits.   *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>   *)
(*            "" zzphi_e_leaf23.v (single shot).                            *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA23 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_23 : piu_zz_zprod_seg 1024%nat ((512%nat + 352%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA23.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions piu_zz_segleaf_1024_23.
