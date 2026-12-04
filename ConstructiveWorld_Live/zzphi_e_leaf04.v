(* ========================================================================= *)
(* Module   : zzphi_e_leaf04                                                *)
(* Mission. Literal certificate for leaf 04 of 96 of the balanced-tree     *)
(*            factorisation of the 1024 face: the 16-wide segment product   *)
(*            piu_zz_zprod_seg 1024 (512 + 64) 16 equals the pinned        *)
(*            integer piu_zz_lit_segA4 = 1, the segment value being the    *)
(*            product of the integers p in the half-open block starting at *)
(*            index 512 + 64 that pass the discretised membership test     *)
(*            zz_in_Pn 1024 p (empty products are 1). The identity is      *)
(*            carried as a decidable equality between concrete Z values.   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (transitively re-exports       *)
(*            piu_zz_tau_enclosure_base, home of piu_zz_zprod_seg, built   *)
(*            on piu_zz_padic_clearing zz_in_Pn), piu_zz_poincare_engine,  *)
(*            piu_zz_padic_clearing; Stdlib QArith/ZArith/Arith/PArith/    *)
(*            Lia/List.                                                   *)
(* References. Statement twin of the inline certificate                   *)
(*            piu_zz_segleaf_1024_4 in piu_zz_tau_segtree_1024_leaf_a;     *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.    *)
(* Constructivity. The statement face is a decidable equality between     *)
(*            concrete Z carriers (Set-carried, extraction-safe); the     *)
(*            proof body is vm_compute normalisation closed by reflexivity *)
(*            on the pinned numerals; Qed appears only on this pure Prop  *)
(*            computation bridge; zero axioms, zero classical logic,      *)
(*            zero admits; the definition face stays transparent.         *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>   *)
(*            "" zzphi_e_leaf04.v (single shot).                          *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA4 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_4 : piu_zz_zprod_seg 1024%nat (512%nat + 64%nat) 16%nat = piu_zz_lit_segA4.
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit *)
Print Assumptions piu_zz_segleaf_1024_4.
