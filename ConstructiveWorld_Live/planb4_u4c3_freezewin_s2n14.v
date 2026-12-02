(* ===================================================================== *)
(* Module  : planb4_u4c3_freezewin_s2n14                                 *)
(* Mission. The three per-point pins at the single window point n = 14:  *)
(*   the assembled Laurent-readout channels [planb4_g1_A]/[planb4_g1_B]  *)
(*   meet the frozen calibration tables [planb3_g1_A]/[planb3_g1_B] at   *)
(*   n = 14, and the antipodal Laurent coefficient lists [planb4_g1_     *)
(*   poleA 14]/[planb4_g1_poleB 14] agree entrywise via [zz_lqeqb] (the  *)
(*   5 vs -5 numerator swap). Each pin is one concrete machine step and  *)
(*   a failing pin names its n; the singleton-window restatements feed   *)
(*   the downstream tie dispatch. Every statement face is Set-borne on   *)
(*   the Set-level identity inductive [zzId] (zzm1_gauss.v:43).          *)
(* Dependencies. zzm1_gauss ([zzId]); planb3_g1_calib (frozen tables);   *)
(*   zzm1b_linform_bridge ([zz_lqeqb]); planb4_g1_laur_extract           *)
(*   ([planb4_g1_poleA]/[planb4_g1_poleB]); planb4_g1_rs_assembly        *)
(*   ([planb4_g1_A]/[planb4_g1_B]); Stdlib QArith/ZArith/Arith/Bool/Lia. *)
(* References. ZZ2020 Prop 1; planb3_g1_calib A/B tables n = 1..40;      *)
(*   pointwise discipline planb4_g1_rs_assembly.v:226-236; carrier bite  *)
(*   form zzm1b_linform_bridge.v:164.                                    *)
(* Constructivity. All conclusions ride zzId (: Set); the source premise *)
(*   (14 <= n <= 14)%nat moves to its decidable Nat.leb conjunction on   *)
(*   the same carrier, so no statement face holds a Prop. Prop work is   *)
(*   confined to proof bodies (bridge zzId_true_inv, Nat.leb_le, lia).   *)
(*   vm_compute only at the concrete n = 14 pins. Statements end Defined *)
(*   (transparent, extractable); the lone Qed is zzId_true_inv, a pure   *)
(*   Prop proof bridge (conclusion b = true carries no Set content).     *)
(*   Zero axioms, zero admits, zero postulates.                          *)
(* Build. coqc -native-compiler no -q -Q <live root> ""                  *)
(*   planb4_u4c3_freezewin_s2n14.v (Rocq 9.3.0).                         *)
(* ===================================================================== *)
From Stdlib Require Import QArith.
From Stdlib Require Import List.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
Require Import zzm1_gauss.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.


(* Section 0. Concrete n = 14 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_14 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 14%nat) (planb4_g1_denw 14%nat)
                          ((3 * 14 + 1)%nat) in
  map (fun j => nth ((3 * 14 - j)%nat) L 0%Q) (seq 0 ((3 * 14 + 1)%nat)).

Definition planb4_u4c3_poleB_14 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 14%nat) (planb4_g1_denw 14%nat)
                          ((3 * 14 + 1)%nat) in
  map (fun j => nth ((3 * 14 - j)%nat) L 0%Q) (seq 0 ((3 * 14 + 1)%nat)).

Lemma planb4_u4c3_poleA_14_spec :
  planb4_u4c3_poleA_14 = planb4_g1_poleA 14%nat.
Proof. unfold planb4_u4c3_poleA_14, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_14_spec :
  planb4_u4c3_poleB_14 = planb4_g1_poleB 14%nat.
Proof. unfold planb4_u4c3_poleB_14, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section 1: the bridge from the Set identity carrier to the    *)
(* boolean equality (pure Prop proof bridge, used only inside    *)
(* proof bodies below).                                          *)
(* ============================================================ *)

Lemma zzId_true_inv : forall b : bool, zzId b true -> b = true.
Proof. intros b p. destruct p. reflexivity. Qed.

(* ============================================================ *)
(* Section 2: the three per-point pins at n = 14.                *)
(* ============================================================ *)

Lemma planb4_u4c3_A_pt_14 :
  zzId (Z.eqb (planb4_g1_A 14%nat) (planb3_g1_A 14%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_14_spec, <- planb4_u4c3_poleB_14_spec.
  vm_compute. reflexivity. Defined.

Lemma planb4_u4c3_B_pt_14 :
  zzId (Z.eqb (planb4_g1_B 14%nat) (planb3_g1_B 14%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_14_spec, <- planb4_u4c3_poleB_14_spec.
  vm_compute. reflexivity. Defined.

Lemma planb4_u4c3_sym_pt_14 :
  zzId (zz_lqeqb (planb4_g1_poleA 14%nat) (planb4_g1_poleB 14%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_14_spec, <- planb4_u4c3_poleB_14_spec.
  vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3: the singleton-window restatements. The one-point   *)
(* window is carried by its decidable Nat.leb conjunction on the *)
(* same Set carrier; a failing pin names its n.                  *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n14 : forall n : nat,
  zzId (andb (Nat.leb 14 n) (Nat.leb n 14)) true ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hwin.
  pose proof (zzId_true_inv _ Hwin) as Hb.
  apply andb_true_iff in Hb. destruct Hb as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2.
  assert (Hn : n = 14%nat) by lia.
  subst n. exact planb4_u4c3_A_pt_14.
Defined.

Lemma planb4_u4c3_B_rng_s2n14 : forall n : nat,
  zzId (andb (Nat.leb 14 n) (Nat.leb n 14)) true ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hwin.
  pose proof (zzId_true_inv _ Hwin) as Hb.
  apply andb_true_iff in Hb. destruct Hb as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2.
  assert (Hn : n = 14%nat) by lia.
  subst n. exact planb4_u4c3_B_pt_14.
Defined.

Lemma planb4_u4c3_sym_rng_s2n14 : forall n : nat,
  zzId (andb (Nat.leb 14 n) (Nat.leb n 14)) true ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hwin.
  pose proof (zzId_true_inv _ Hwin) as Hb.
  apply andb_true_iff in Hb. destruct Hb as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2.
  assert (Hn : n = 14%nat) by lia.
  subst n. exact planb4_u4c3_sym_pt_14.
Defined.

(* ============================================================ *)
(* Section 4: assumption audit.                                  *)
(* ============================================================ *)

Print Assumptions zzId_true_inv.
Print Assumptions planb4_u4c3_A_pt_14.
Print Assumptions planb4_u4c3_B_pt_14.
Print Assumptions planb4_u4c3_sym_pt_14.
Print Assumptions planb4_u4c3_A_rng_s2n14.
Print Assumptions planb4_u4c3_B_rng_s2n14.
Print Assumptions planb4_u4c3_sym_rng_s2n14.
