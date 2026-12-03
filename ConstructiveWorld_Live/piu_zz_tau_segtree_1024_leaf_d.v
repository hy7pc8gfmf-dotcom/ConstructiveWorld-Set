(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_d                                *)
(* Mission. Literal certificates for leaves 36..47 of the balanced-tree     *)
(*            factorisation of the 1024 face: each 16-wide segment product  *)
(*            piu_zz_zprod_seg 1024 (512 + 16*j) 16 equals its literal      *)
(*            piu_zz_lit_segA*; all twelve pins evaluate to 1, i.e. the     *)
(*            twelve windows of the face carry no member of P_1024.         *)
(* Dependencies. piu_zz_tau_enclosure_base (piu_zz_zprod_seg);              *)
(*            piu_zz_padic_clearing (Bid, Bid_intro, zz_in_Pn); Stdlib      *)
(*            Arith/ZArith.                                                 *)
(* References. Consumed by piu_zz_tau_segtree_1024_merge (the 95-node       *)
(*            balanced merge of the face); certificate shape follows the    *)
(*            literal chain of piu_zz_tau_enclosure_base.                   *)
(* Constructivity. Every statement is Set-carried as a Bid Z identity pin   *)
(*            (single-constructor Set carrier); the statement face holds    *)
(*            no Prop statement, no axiom, no admission, no classical logic.    *)
(*            The twelve Qed proofs are pure-Prop bridges over these Set    *)
(*            statements, each a vm_compute normalisation of a concrete     *)
(*            numeric pin; Qed there hides no premise. All definitions   *)
(*            stay transparent.                                             *)
(* Build.    rocq c -native-compiler no -q -Q <Live root> ""                *)
(*            piu_zz_tau_segtree_1024_leaf_d.v (this directory as workdir). *)
(* ========================================================================= *)

From Stdlib Require Import Arith ZArith.
Require Import piu_zz_padic_clearing piu_zz_tau_enclosure_base.

Definition piu_zz_lit_segA36 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_36 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat) 16%nat) piu_zz_lit_segA36.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA37 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_37 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 576%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA37.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA38 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_38 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 608%nat) 16%nat) piu_zz_lit_segA38.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA39 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_39 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 608%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA39.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA40 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_40 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat) 16%nat) piu_zz_lit_segA40.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA41 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_41 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 640%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA41.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA42 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_42 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 672%nat) 16%nat) piu_zz_lit_segA42.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA43 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_43 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 672%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA43.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA44 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_44 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat) 16%nat) piu_zz_lit_segA44.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA45 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_45 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 704%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA45.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA46 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_46 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 736%nat) 16%nat) piu_zz_lit_segA46.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_segA47 : Z := 1%Z.
Lemma piu_zz_segleaf_1024_47 : Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 736%nat)%nat + 16%nat) 16%nat) piu_zz_lit_segA47.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

(* Assumption audit: every theorem of this piece closes under the global   *)
(* context.                                                                *)

Print Assumptions piu_zz_segleaf_1024_36.
Print Assumptions piu_zz_segleaf_1024_37.
Print Assumptions piu_zz_segleaf_1024_38.
Print Assumptions piu_zz_segleaf_1024_39.
Print Assumptions piu_zz_segleaf_1024_40.
Print Assumptions piu_zz_segleaf_1024_41.
Print Assumptions piu_zz_segleaf_1024_42.
Print Assumptions piu_zz_segleaf_1024_43.
Print Assumptions piu_zz_segleaf_1024_44.
Print Assumptions piu_zz_segleaf_1024_45.
Print Assumptions piu_zz_segleaf_1024_46.
Print Assumptions piu_zz_segleaf_1024_47.
