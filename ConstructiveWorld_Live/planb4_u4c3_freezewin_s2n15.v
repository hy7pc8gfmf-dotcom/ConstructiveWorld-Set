(* ===================================================================== *)
(* Module   : planb4_u4c3_freezewin_s2n15                                *)
(* Mission. The three per-point machine bites at the single index        *)
(*   n = 15: [planb4_g1_A]/[planb4_g1_B] reproduce the frozen calibration*)
(*   arms [planb3_g1_A]/[planb3_g1_B], and the antipodal Laurent pole    *)
(*   readouts [planb4_g1_poleA]/[planb4_g1_poleB] agree entrywise via    *)
(*   [zz_lqeqb] (the 5 vs -5 numerator swap); each bite is one concrete  *)
(*   vm_compute pin naming its index on failure, and the three singleton-*)
(*   window restatements over n = 15..15 feed the k = 40 census assembly *)
(*   planb4_u4c3_freezewin_40.  Conclusions ride the Set identity [zzId].*)
(* Dependencies. Stdlib QArith/ZArith/Bool/List/Lia; S01_BaseRing        *)
(*   ([NatLe] :88, [NatLe_drop_le] :168); zzm1_gauss ([zzId] :43);       *)
(*   planb3_g1_calib (frozen tables); zzm1b_linform_bridge ([zz_lqeqb]); *)
(*   planb4_g1_laur_extract (poleA/poleB); planb4_g1_rs_assembly (A/B);  *)
(*   planb4_u4c3_freezewin_cert (the census carriers).                   *)
(* References. ZZ2020 Prop 1; the planb3_g1_calib A/B tables n = 1..40;  *)
(*   the pointwise discipline of planb4_g1_rs_assembly.v:226-236.        *)
(* Constructivity. All six statement faces are Set-carried: conclusions  *)
(*   are [zzId b true] leaves on the decidable comparators [Z.eqb] and   *)
(*   [zz_lqeqb], window bounds are [NatLe]; no Prop statement face, no   *)
(*   axiom, no postulates; window restatements read the order out with   *)
(*   [NatLe_drop_le] (proof position), collapse the window by [lia] and  *)
(*   transport to the point pin; proofs close transparent [Defined];     *)
(*   vm_compute stays on the concrete n = 15 pins; constructive Prop     *)
(*   derivations occur inside proof bodies only.                         *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> ""              *)
(*   planb4_u4c3_freezewin_s2n15.v (Rocq 9.3.0, single lane).            *)
(* ===================================================================== *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Bool.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
Require Import zzm1_gauss.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import planb4_u4c3_freezewin_cert.


(* Section 0. Concrete n = 15 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_15 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 15%nat) (planb4_g1_denw 15%nat)
                          ((3 * 15 + 1)%nat) in
  map (fun j => nth ((3 * 15 - j)%nat) L 0%Q) (seq 0 ((3 * 15 + 1)%nat)).

Definition planb4_u4c3_poleB_15 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 15%nat) (planb4_g1_denw 15%nat)
                          ((3 * 15 + 1)%nat) in
  map (fun j => nth ((3 * 15 - j)%nat) L 0%Q) (seq 0 ((3 * 15 + 1)%nat)).

Lemma planb4_u4c3_poleA_15_spec :
  planb4_u4c3_poleA_15 = planb4_g1_poleA 15%nat.
Proof. unfold planb4_u4c3_poleA_15, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_15_spec :
  planb4_u4c3_poleB_15 = planb4_g1_poleB 15%nat.
Proof. unfold planb4_u4c3_poleB_15, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section 1. The three pointwise bites at n = 15 (each an       *)
(* independent vm_compute check; fail-loud by naming its index). *)
(* ============================================================ *)

Example planb4_u4c3_A_pt_15 :
  zzId (Z.eqb (planb4_g1_A 15%nat) (planb3_g1_A 15%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_15_spec, <- planb4_u4c3_poleB_15_spec.
  vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_15 :
  zzId (Z.eqb (planb4_g1_B 15%nat) (planb3_g1_B 15%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_15_spec, <- planb4_u4c3_poleB_15_spec.
  vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_15 :
  zzId (zz_lqeqb (planb4_g1_poleA 15%nat) (planb4_g1_poleB 15%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_15_spec, <- planb4_u4c3_poleB_15_spec.
  vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 2. The singleton-window restatements (n = 15..15):    *)
(*   the tie-dispatch form consumed by the k = 40 census         *)
(*   assembly.  The window bounds sit on the Set order carrier   *)
(*   NatLe; the proof reads the order face out of the carrier,   *)
(*   collapses the singleton window by lia, and transports to    *)
(*   the Section 1 pin -- the statement face stays Set-carried.  *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n15 : forall n : nat,
  NatLe 15 n -> NatLe n 15 ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  apply (NatLe_drop_le 15 n) in Hlo.
  apply (NatLe_drop_le n 15) in Hhi.
  assert (Hn : n = 15%nat) by lia.
  rewrite Hn. exact planb4_u4c3_A_pt_15.
Defined.

Lemma planb4_u4c3_B_rng_s2n15 : forall n : nat,
  NatLe 15 n -> NatLe n 15 ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  apply (NatLe_drop_le 15 n) in Hlo.
  apply (NatLe_drop_le n 15) in Hhi.
  assert (Hn : n = 15%nat) by lia.
  rewrite Hn. exact planb4_u4c3_B_pt_15.
Defined.

Lemma planb4_u4c3_sym_rng_s2n15 : forall n : nat,
  NatLe 15 n -> NatLe n 15 ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  apply (NatLe_drop_le 15 n) in Hlo.
  apply (NatLe_drop_le n 15) in Hhi.
  assert (Hn : n = 15%nat) by lia.
  rewrite Hn. exact planb4_u4c3_sym_pt_15.
Defined.

(* ============================================================ *)
(* Section 3. Assumption audit (one line per theorem).           *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_15.
Print Assumptions planb4_u4c3_B_pt_15.
Print Assumptions planb4_u4c3_sym_pt_15.
Print Assumptions planb4_u4c3_A_rng_s2n15.
Print Assumptions planb4_u4c3_B_rng_s2n15.
Print Assumptions planb4_u4c3_sym_rng_s2n15.
