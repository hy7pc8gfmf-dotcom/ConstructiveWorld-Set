(* ========================================================================= *)
(* Module   : piu_zz_tau_segtree_1024_leaf_b                                *)
(* Mission.  Literal certificates for leaves 12..23 of the balanced-tree    *)
(*            factorisation of zzPhi_1024: the 16-wide segment products     *)
(*            piu_zz_zprod_seg 1024 (512 + 16*j) 16 for j = 12..23, each    *)
(*            pinned equal to its literal piu_zz_lit_segA2k = 1.            *)
(* Dependencies. piu_zz_tau_enclosure_base (piu_zz_zprod_seg);              *)
(*            piu_zz_padic_clearing (Bid/Bid_intro/Bid_elim); Stdlib        *)
(*            ZArith.                                                       *)
(* References. Consumed by piu_zz_tau_segtree_1024_merge (the 95-node       *)
(*            balanced merge); certificate shape follows                    *)
(*            piu_zz_tau_enclosure_literals and the same-name               *)
(*            ConstructiveWorld-Main baseline module.                       *)
(* Constructivity. All twelve conclusions are Set-carried: the identity     *)
(*            pins use Bid, a single-constructor Set inductive whose only   *)
(*            constructor is argument-free (the decidable Set mirror of eq  *)
(*            at Z, landed in piu_zz_padic_clearing); no order predicate    *)
(*            and no sigT carrier occurs, so no Prop component enters any   *)
(*            carrier position. Each proof is a vm_compute normalisation    *)
(*            over the concrete numeric pin, discharged by reflexivity      *)
(*            behind Bid_intro, and ends Defined so every certificate stays *)
(*            transparent and extractable. No Qed appears in this piece,    *)
(*            hence no opaque Prop bridge to justify; zero axioms, zero     *)
(*            admits, vm_compute confined to the concrete numeric pins.     *)
(* Build.    coqc -native-compiler no -q -Q <Live root> ""                  *)
(*            piu_zz_tau_segtree_1024_leaf_b.v (this directory as workdir). *)
(* ========================================================================= *)
From Stdlib Require Import ZArith.
Require Import piu_zz_padic_clearing piu_zz_tau_enclosure_base.

(* ============================================================ *)
(* Section L: the twelve literal pins (leaves 12..23), one per   *)
(* 16-wide segment start of the 1024 face.                       *)
(* ============================================================ *)

Definition piu_zz_lit_segA12 : Z := 1%Z.

Definition piu_zz_segleaf_1024_12 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat)%nat 16%nat) piu_zz_lit_segA12.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA13 : Z := 1%Z.

Definition piu_zz_segleaf_1024_13 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 192%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA13.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA14 : Z := 1%Z.

Definition piu_zz_segleaf_1024_14 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat)%nat 16%nat) piu_zz_lit_segA14.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA15 : Z := 1%Z.

Definition piu_zz_segleaf_1024_15 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 224%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA15.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA16 : Z := 1%Z.

Definition piu_zz_segleaf_1024_16 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat)%nat 16%nat) piu_zz_lit_segA16.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA17 : Z := 1%Z.

Definition piu_zz_segleaf_1024_17 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 256%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA17.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA18 : Z := 1%Z.

Definition piu_zz_segleaf_1024_18 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat)%nat 16%nat) piu_zz_lit_segA18.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA19 : Z := 1%Z.

Definition piu_zz_segleaf_1024_19 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 288%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA19.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA20 : Z := 1%Z.

Definition piu_zz_segleaf_1024_20 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat)%nat 16%nat) piu_zz_lit_segA20.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA21 : Z := 1%Z.

Definition piu_zz_segleaf_1024_21 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 320%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA21.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA22 : Z := 1%Z.

Definition piu_zz_segleaf_1024_22 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat)%nat 16%nat) piu_zz_lit_segA22.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

Definition piu_zz_lit_segA23 : Z := 1%Z.

Definition piu_zz_segleaf_1024_23 :
  Bid Z (piu_zz_zprod_seg 1024%nat ((512%nat + 352%nat)%nat + 16%nat)%nat 16%nat) piu_zz_lit_segA23.
Proof. apply Bid_intro. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section A: assumption audit (the twelve certificates)         *)
(* ============================================================ *)

Print Assumptions piu_zz_segleaf_1024_12.
Print Assumptions piu_zz_segleaf_1024_13.
Print Assumptions piu_zz_segleaf_1024_14.
Print Assumptions piu_zz_segleaf_1024_15.
Print Assumptions piu_zz_segleaf_1024_16.
Print Assumptions piu_zz_segleaf_1024_17.
Print Assumptions piu_zz_segleaf_1024_18.
Print Assumptions piu_zz_segleaf_1024_19.
Print Assumptions piu_zz_segleaf_1024_20.
Print Assumptions piu_zz_segleaf_1024_21.
Print Assumptions piu_zz_segleaf_1024_22.
Print Assumptions piu_zz_segleaf_1024_23.
