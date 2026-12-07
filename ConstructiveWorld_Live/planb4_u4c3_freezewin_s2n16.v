(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s2n16                                    *)
(* Mission. The three per-point machine bites at the single index n = 16    *)
(*           feeding the k = 40 census assembly: the assembled pipeline     *)
(*           channels [planb4_g1_A]/[planb4_g1_B] meet the frozen           *)
(*           calibration arms [planb3_g1_A]/[planb3_g1_B] at n = 16, and    *)
(*           the antipodal Laurent readouts [planb4_g1_poleA]/              *)
(*           [planb4_g1_poleB] agree entrywise at n = 16 via the            *)
(*           [zz_lqeqb] list comparator; each point is an independent       *)
(*           vm_compute bite, each singleton-window restatement over        *)
(*           n = 16..16 reuses its point bite through [Nat.eqb].            *)
(* Dependencies. planb3_g1_calib (the frozen comparison target of record);  *)
(*           zzm1_gauss ([zzId]); zzm1b_linform_bridge ([zz_lqeqb]);        *)
(*           planb4_g1_laur_extract ([planb4_g1_poleA/B]);                  *)
(*           planb4_g1_rs_assembly (the general-n A/B lift);                *)
(*           planb4_u4c3_freezewin_cert (the frozen-window census           *)
(*           carriers); Stdlib QArith/ZArith/Bool/List/PeanoNat.            *)
(* References. ZZ2020 Prop 1; the planb3_g1_calib A/B tables n = 1..40;     *)
(*           the pointwise discipline of planb4_g1_rs_assembly Section 7.   *)
(* Constructivity. Statement faces fully Set-carried: conclusions are       *)
(*           [zzId (decider ..) true] over the boolean deciders            *)
(*           [Z.eqb]/[zz_lqeqb]/[Nat.eqb]; zero Prop statement atoms, no    *)
(*           sigT nesting, zero axioms, admission-free; vm_compute          *)
(*           confined to the three concrete point bites at n = 16; the      *)
(*           window restatements reuse them via [Nat.eqb_eq] (constructive  *)
(*           Prop bookkeeping inside proof bodies only); every carrier      *)
(*           ends transparent [Defined].                                    *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> ""                *)
(*           planb4_u4c3_freezewin_s2n16.v (Rocq 9.3, single lane).         *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Bool.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
Require Import planb3_g1_calib.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import planb4_u4c3_freezewin_cert.


(* Section 0. Concrete n = 16 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_16 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 16%nat) (planb4_g1_denw 16%nat)
                          ((3 * 16 + 1)%nat) in
  map (fun j => nth ((3 * 16 - j)%nat) L 0%Q) (seq 0 ((3 * 16 + 1)%nat)).

Definition planb4_u4c3_poleB_16 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 16%nat) (planb4_g1_denw 16%nat)
                          ((3 * 16 + 1)%nat) in
  map (fun j => nth ((3 * 16 - j)%nat) L 0%Q) (seq 0 ((3 * 16 + 1)%nat)).

Lemma planb4_u4c3_poleA_16_spec :
  planb4_u4c3_poleA_16 = planb4_g1_poleA 16%nat.
Proof. unfold planb4_u4c3_poleA_16, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_16_spec :
  planb4_u4c3_poleB_16 = planb4_g1_poleB 16%nat.
Proof. unfold planb4_u4c3_poleB_16, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section 1. The three point bites at n = 16, Set-carried:       *)
(* each conclusion is the zzId face of a boolean decider value.   *)
(* ============================================================ *)

Example planb4_u4c3_A_pt_16 :
  zzId (Z.eqb (planb4_g1_A 16%nat) (planb3_g1_A 16%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_16_spec, <- planb4_u4c3_poleB_16_spec.
  vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_16 :
  zzId (Z.eqb (planb4_g1_B 16%nat) (planb3_g1_B 16%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_16_spec, <- planb4_u4c3_poleB_16_spec.
  vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_16 :
  zzId (zz_lqeqb (planb4_g1_poleA 16%nat) (planb4_g1_poleB 16%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_16_spec, <- planb4_u4c3_poleB_16_spec.
  vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 2. The singleton-window restatements over n = 16..16:  *)
(* the window premise is the Set carrier zzId (Nat.eqb n 16) true *)
(* (decidable equality face, same mathematical content as the     *)
(* two-sided point window), discharged onto the point bites via   *)
(* Nat.eqb_eq inside the proof body.                              *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n16 : forall n : nat,
  zzId (Nat.eqb n 16%nat) true ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hn.
  assert (Hb : Nat.eqb n 16%nat = true) by (destruct Hn; reflexivity).
  apply Nat.eqb_eq in Hb. rewrite Hb. exact planb4_u4c3_A_pt_16.
Defined.

Lemma planb4_u4c3_B_rng_s2n16 : forall n : nat,
  zzId (Nat.eqb n 16%nat) true ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hn.
  assert (Hb : Nat.eqb n 16%nat = true) by (destruct Hn; reflexivity).
  apply Nat.eqb_eq in Hb. rewrite Hb. exact planb4_u4c3_B_pt_16.
Defined.

Lemma planb4_u4c3_sym_rng_s2n16 : forall n : nat,
  zzId (Nat.eqb n 16%nat) true ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hn.
  assert (Hb : Nat.eqb n 16%nat = true) by (destruct Hn; reflexivity).
  apply Nat.eqb_eq in Hb. rewrite Hb. exact planb4_u4c3_sym_pt_16.
Defined.

(* ============================================================ *)
(* Section 3. Assumption audit: one line per carrier.             *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_16.
Print Assumptions planb4_u4c3_B_pt_16.
Print Assumptions planb4_u4c3_sym_pt_16.
Print Assumptions planb4_u4c3_A_rng_s2n16.
Print Assumptions planb4_u4c3_B_rng_s2n16.
Print Assumptions planb4_u4c3_sym_rng_s2n16.
