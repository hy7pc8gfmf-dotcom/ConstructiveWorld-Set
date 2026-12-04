(* ========================================================================= *)
(* Module   : zzphi_e_leaf05                                               *)
(* Mission. Literal certificate for leaf 05 of 96 of the balanced-tree    *)
(*            factorisation of the integer zzPhi_1024: the 16-wide segment *)
(*            product of the 1024 face starting at index                   *)
(*            (512 + 64) + 16 equals 1, stated as a decidable equality     *)
(*            between concrete Z carriers, with the pinned literal         *)
(*            piu_zz_lit_segA5 := 1 (empty segment product convention).    *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Require Export chain reaches *)
(*            piu_zz_tau_enclosure_base, home of the Fixpoint              *)
(*            piu_zz_zprod_seg built on piu_zz_padic_clearing zz_in_Pn),   *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib        *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                         *)
(* References. Statement twin of the inline certificate                   *)
(*            piu_zz_segleaf_1024_5 of piu_zz_tau_segtree_1024_leaf_a,     *)
(*            the twelve-block face module feeding the balanced merge.     *)
(* Constructivity. The statement face is a decidable equality between     *)
(*            concrete Z carriers (Set-carried, extraction-safe); the      *)
(*            proof body is vm_compute normalisation closed by reflexivity *)
(*            on pinned numerals; Qed appears only on this pure Prop       *)
(*            computation bridge; the literal constant is Defined and      *)
(*            transparent; zero axioms, zero classical logic, zero admits. *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>   *)
(*            "" zzphi_e_leaf05.v (single shot).                           *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA5 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_5 :
  piu_zz_zprod_seg 1024%nat ((512%nat + 64%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA5.
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit *)
Print Assumptions piu_zz_segleaf_1024_5.
