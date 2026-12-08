(* ========================================================================= *)
(* Module   : zzphi_e_leaf08                                                *)
(* Mission. Literal certificate for leaf 08 of 96, the balanced-tree      *)
(*            factorisation of the 1024 face: the integer identity          *)
(*            piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat =        *)
(*            174135158033%Z, i.e. the 16-wide block product of the 1024    *)
(*            face starting at index 512 + 128, where each factor is an    *)
(*            integer passing the discretised membership test zz_in_Pn     *)
(*            (empty blocks read 1); carried as a decidable equality       *)
(*            between concrete Z carriers.                                 *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (whose Export chain reaches    *)
(*            piu_zz_tau_enclosure_base :1351 piu_zz_zprod_seg, built on   *)
(*            the piu_zz_padic_clearing membership test),                  *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib        *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                         *)
(* References. Statement twin of piu_zz_segleaf_1024_8 in                  *)
(*            piu_zz_tau_segtree_1024_leaf_a :60 (same pinned numeral);    *)
(*            certificate shape follows piu_zz_tau_enclosure_literals.     *)
(* Constructivity. Both statement faces are decidable equalities between  *)
(*            concrete Z carriers (Set-carried, extraction-safe); the      *)
(*            proof body is vm_compute normalisation closed by reflexivity *)
(*            on pinned numerals; Qed appears only on this pure Prop       *)
(*            computation bridge; zero axioms, zero classical logic,       *)
(*            zero admits, zero hypotheses.                                *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" zzphi_e_leaf08.v (single shot).                           *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA8 : Z := 174135158033%Z.
Lemma piu_zz_segleaf_1024_8 : piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat = piu_zz_lit_segA8.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Assumption audit (the one theorem of this piece)             *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_8.
