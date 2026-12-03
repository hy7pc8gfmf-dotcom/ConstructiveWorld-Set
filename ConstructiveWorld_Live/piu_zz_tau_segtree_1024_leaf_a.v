(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_a                                *)
(* Mission. Literal certificates for the first twelve 16-wide leaves of    *)
(*            the balanced-tree factorisation of the 1024 face: for         *)
(*            j = 0..11 each block states the integer identity              *)
(*            piu_zz_zprod_seg 1024 (512 + 16*j) 16 = piu_zz_lit_segAj,     *)
(*            where the right side is the product of the integers p in the  *)
(*            block satisfying the discretised membership test             *)
(*            zz_in_Pn 1024 p (empty products are 1).                      *)
(* Dependencies. piu_zz_tau_enclosure_base (piu_zz_zprod_seg, built on     *)
(*            piu_zz_padic_clearing zz_in_Pn); Stdlib QArith/ZArith/Arith/  *)
(*            Lia/List.                                                    *)
(* References. Certificate shape mirrors piu_zz_tau_enclosure_literals;    *)
(*            the twelve blocks feed the balanced merge modules via        *)
(*            piu_zz_zprod_merge of piu_zz_tau_enclosure_base.             *)
(* Constructivity. Every statement face is a decidable equality between    *)
(*            concrete Z carriers (Set-carried, extraction-safe); every    *)
(*            proof is vm_compute normalisation closed by reflexivity on   *)
(*            the pinned numerals; zero axioms, zero classical logic,      *)
(*            zero admits; Qed appears only on these pure Prop             *)
(*            computation bridges.                                         *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" piu_zz_tau_segtree_1024_leaf_a.v (single shot).           *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith Lia List.
Require Import piu_zz_tau_enclosure_base.

Definition piu_zz_lit_segA0 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_0 : piu_zz_zprod_seg 1024%nat 512%nat 16%nat = piu_zz_lit_segA0.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA1 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_1 : piu_zz_zprod_seg 1024%nat (512%nat + 16%nat) 16%nat = piu_zz_lit_segA1.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA2 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_2 : piu_zz_zprod_seg 1024%nat (512%nat + 32%nat) 16%nat = piu_zz_lit_segA2.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA3 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_3 : piu_zz_zprod_seg 1024%nat ((512%nat + 32%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA3.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA4 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_4 : piu_zz_zprod_seg 1024%nat (512%nat + 64%nat) 16%nat = piu_zz_lit_segA4.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA5 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_5 : piu_zz_zprod_seg 1024%nat ((512%nat + 64%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA5.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA6 : Z := 381923%Z.
Lemma piu_zz_segleaf_1024_6 : piu_zz_zprod_seg 1024%nat (512%nat + 96%nat) 16%nat = piu_zz_lit_segA6.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA7 : Z := 631%Z.
Lemma piu_zz_segleaf_1024_7 : piu_zz_zprod_seg 1024%nat ((512%nat + 96%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA7.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA8 : Z := 174135158033%Z.
Lemma piu_zz_segleaf_1024_8 : piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat = piu_zz_lit_segA8.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA9 : Z := 435599%Z.
Lemma piu_zz_segleaf_1024_9 : piu_zz_zprod_seg 1024%nat ((512%nat + 128%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA9.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA10 : Z := 455621%Z.
Lemma piu_zz_segleaf_1024_10 : piu_zz_zprod_seg 1024%nat (512%nat + 160%nat) 16%nat = piu_zz_lit_segA10.
Proof. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA11 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_11 : piu_zz_zprod_seg 1024%nat ((512%nat + 160%nat)%nat + 16%nat) 16%nat = piu_zz_lit_segA11.
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit: one line per certificate of this module. *)
Print Assumptions piu_zz_segleaf_1024_0.
Print Assumptions piu_zz_segleaf_1024_1.
Print Assumptions piu_zz_segleaf_1024_2.
Print Assumptions piu_zz_segleaf_1024_3.
Print Assumptions piu_zz_segleaf_1024_4.
Print Assumptions piu_zz_segleaf_1024_5.
Print Assumptions piu_zz_segleaf_1024_6.
Print Assumptions piu_zz_segleaf_1024_7.
Print Assumptions piu_zz_segleaf_1024_8.
Print Assumptions piu_zz_segleaf_1024_9.
Print Assumptions piu_zz_segleaf_1024_10.
Print Assumptions piu_zz_segleaf_1024_11.

(* Computation spot checks. *)
Eval vm_compute in (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat) 16%nat).
Eval vm_compute in (piu_zz_zprod_seg 1024%nat ((512%nat + 128%nat)%nat + 16%nat) 16%nat).
