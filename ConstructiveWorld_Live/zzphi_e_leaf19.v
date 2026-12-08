(* ========================================================================= *)
(* Module   : zzphi_e_leaf19                                                *)
(* Mission. Literal certificate for leaf 19 of 96 of the balanced-tree    *)
(*            factorisation of the zzPhi_1024 face: the 16-wide segment    *)
(*            product piu_zz_zprod_seg 1024 ((512 + 288) + 16) 16 equals   *)
(*            the pinned literal piu_zz_lit_segA19 = 1: the block 816..831 *)
(*            contains no prime of the discretised set P_1024, since       *)
(*            n mod p = 1024 - p there and the window test                 *)
(*            p <= 2 * (n mod p) reads 3p > 2048, false on every index.    *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Require Export chain bank3 -> *)
(*            bank2 -> bank1 -> piu_zz_tau_enclosure_base, which exports   *)
(*            piu_zz_zprod_seg); piu_zz_poincare_engine,                   *)
(*            piu_zz_padic_clearing (zz_in_Pn); Stdlib QArith/ZArith/     *)
(*            Arith/PArith/Lia/List.                                      *)
(* References. Statement twin of piu_zz_segleaf_1024_19 in                 *)
(*            piu_zz_tau_segtree_1024_leaf_b; certificate shape follows    *)
(*            piu_zz_tau_enclosure_literals.                               *)
(* Constructivity. The statement face is a decidable equality between two  *)
(*            concrete Z carriers (Set-carried, extraction-safe); the      *)
(*            proof is vm_compute normalisation closed by reflexivity on   *)
(*            the pinned numerals, so the certificate value is machine-    *)
(*            checked at compile time. Qed appears only on this pure Prop  *)
(*            computation bridge; zero axioms, zero classical logic,       *)
(*            zero admits; the definition stays Defined (transparent).     *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>   *)
(*            "" zzphi_e_leaf19.v (single shot).                           *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_tau_enclosure_bank4.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA19 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_19 : piu_zz_zprod_seg 1024%nat ((512%nat + 288%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA19.
Proof. vm_compute. reflexivity. Qed.

(* Computation spot check: the pinned segment product normalises to 1. *)
Eval vm_compute in (piu_zz_zprod_seg 1024%nat ((512%nat + 288%nat)%nat + 16%nat) 16%nat).

(* Assumption audit: one line per theorem of this module. *)
Print Assumptions piu_zz_segleaf_1024_19.
