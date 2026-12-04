(* ========================================================================= *)
(* Module   : zzphi_e_leaf03                                                *)
(* Mission. Literal certificate for leaf 3 of 96 of the balanced-tree     *)
(*            factorisation of the zzPhi_1024 face: the 16-wide segment    *)
(*            product piu_zz_zprod_seg 1024 ((512 + 32) + 16) 16 equals    *)
(*            the pinned literal piu_zz_lit_segA3 = 1: the block 1529..1544 *)
(*            contains no prime of the discretised set P_1024, since the   *)
(*            window test 3*1024 < 2*p first fires at p = 1537.            *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Require Export chain bank3 -> *)
(*            bank2 -> bank1 -> piu_zz_tau_enclosure_base, which exports   *)
(*            piu_zz_zprod_seg); piu_zz_poincare_engine,                   *)
(*            piu_zz_padic_clearing (zz_in_Pn); Stdlib QArith/ZArith/     *)
(*            Arith/PArith/Lia/List.                                      *)
(* References. Statement twin of piu_zz_segleaf_1024_3 in                  *)
(*            piu_zz_tau_segtree_1024_leaf_a; certificate shape follows    *)
(*            piu_zz_tau_enclosure_literals.                               *)
(* Constructivity. The statement face is a decidable equality between two  *)
(*            concrete Z carriers (Set-carried, extraction-safe); the      *)
(*            proof is vm_compute normalisation closed by reflexivity on   *)
(*            the pinned numerals, so the certificate value is machine-    *)
(*            checked at compile time. Qed appears only on this pure Prop  *)
(*            computation bridge; zero axioms, zero classical logic,       *)
(*            zero admits; the definition stays Defined (transparent).     *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>   *)
(*            "" zzphi_e_leaf03.v (single shot).                           *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_tau_enclosure_bank4.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Definition piu_zz_lit_segA3 : Z := 1%Z.

Lemma piu_zz_segleaf_1024_3 : piu_zz_zprod_seg 1024%nat ((512%nat + 32%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA3.
Proof. vm_compute. reflexivity. Qed.

(* Computation spot check: the pinned segment product normalises to 1. *)
Eval vm_compute in (piu_zz_zprod_seg 1024%nat ((512%nat + 32%nat)%nat + 16%nat) 16%nat).

(* Assumption audit: one line per theorem of this module. *)
Print Assumptions piu_zz_segleaf_1024_3.
