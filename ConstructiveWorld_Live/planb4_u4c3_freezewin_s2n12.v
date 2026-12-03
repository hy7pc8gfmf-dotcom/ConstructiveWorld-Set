(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s2n12                                   *)
(* Mission. The three per-point machine bites at the single frozen level    *)
(*            n = 12: the assembled [planb4_g1_A]/[planb4_g1_B] meet the    *)
(*            frozen [planb3_g1_A]/[planb3_g1_B] calibration arms and the   *)
(*            antipodal Laurent readouts agree entrywise via [zz_lqeqb],    *)
(*            each carried on the Set-level boolean identity [zzId] as one  *)
(*            concrete vm_compute pin (a failing pin names its level); the  *)
(*            singleton window restatements take their bounds on the Set    *)
(*            order carrier [NatLe] so every conclusion face extracts.      *)
(* Dependencies. S01_BaseRing ([NatLe] :88, [NatLe_drop_le] :168);          *)
(*            zzm1_gauss ([zzId] :43); planb3_g1_calib;                     *)
(*            zzm1b_linform_bridge ([zz_lqeqb]); planb4_g1_laur_extract     *)
(*            ([planb4_g1_poleA]/[planb4_g1_poleB]); planb4_g1_rs_assembly  *)
(*            ([planb4_g1_A]/[planb4_g1_B]); planb4_u4c3_freezewin_cert     *)
(*            (the census carriers).                                        *)
(* References. ZZ2020 Prop 1; planb3_g1_calib A/B tables n = 1..40; the     *)
(*            pointwise discipline of rs_assembly.v:226-236.                *)
(* Constructivity. Every statement face is Set-carried: conclusions are     *)
(*            [zzId b true] leaves on the decidable comparators [Z.eqb]     *)
(*            and [zz_lqeqb], bounds are [NatLe]; no Prop statement;        *)
(*            axiom-free; each point pin takes one                   *)
(*            vm_compute step on a concrete level; window restatements     *)
(*            transport through the point pins with [lia] on the read-out  *)
(*            order; all proofs end                                        *)
(*            Defined so the carriers extract; constructive Prop            *)
(*            derivations occur inside proof bodies only.                   *)
(* Build. coqc -native-compiler no -q -Q <live tree> ""                     *)
(*            planb4_u4c3_freezewin_s2n12.v (Rocq 9.3.0, single lane).      *)
(* ========================================================================= *)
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


(* Section 0. Concrete n = 12 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_12 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 12%nat) (planb4_g1_denw 12%nat)
                          ((3 * 12 + 1)%nat) in
  map (fun j => nth ((3 * 12 - j)%nat) L 0%Q) (seq 0 ((3 * 12 + 1)%nat)).

Definition planb4_u4c3_poleB_12 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 12%nat) (planb4_g1_denw 12%nat)
                          ((3 * 12 + 1)%nat) in
  map (fun j => nth ((3 * 12 - j)%nat) L 0%Q) (seq 0 ((3 * 12 + 1)%nat)).

Lemma planb4_u4c3_poleA_12_spec :
  planb4_u4c3_poleA_12 = planb4_g1_poleA 12%nat.
Proof. unfold planb4_u4c3_poleA_12, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_12_spec :
  planb4_u4c3_poleB_12 = planb4_g1_poleB 12%nat.
Proof. unfold planb4_u4c3_poleB_12, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section 1: the three point pins at n = 12 (one concrete        *)
(* vm_compute step each, on the Set identity carrier zzId)       *)
(* ============================================================ *)

Lemma planb4_u4c3_A_pt_12 :
  zzId (Z.eqb (planb4_g1_A 12%nat) (planb3_g1_A 12%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_12_spec, <- planb4_u4c3_poleB_12_spec.
  vm_compute. reflexivity. Defined.

Lemma planb4_u4c3_B_pt_12 :
  zzId (Z.eqb (planb4_g1_B 12%nat) (planb3_g1_B 12%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_12_spec, <- planb4_u4c3_poleB_12_spec.
  vm_compute. reflexivity. Defined.

Lemma planb4_u4c3_sym_pt_12 :
  zzId (zz_lqeqb (planb4_g1_poleA 12%nat) (planb4_g1_poleB 12%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_12_spec, <- planb4_u4c3_poleB_12_spec.
  vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 2: the singleton window restatements -- the range      *)
(* bounds sit on the Set order carrier NatLe, so the whole       *)
(* statement face is Set-carried; the proof reads the order out  *)
(* of the carrier, discharges the collapsed window by lia, and   *)
(* transports to the Section 1 pin.                              *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n12 : forall n : nat,
  NatLe 12 n -> NatLe n 12 ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  apply (NatLe_drop_le 12 n) in Hlo.
  apply (NatLe_drop_le n 12) in Hhi.
  assert (Hn : n = 12%nat) by lia.
  rewrite Hn. exact planb4_u4c3_A_pt_12.
Defined.

Lemma planb4_u4c3_B_rng_s2n12 : forall n : nat,
  NatLe 12 n -> NatLe n 12 ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  apply (NatLe_drop_le 12 n) in Hlo.
  apply (NatLe_drop_le n 12) in Hhi.
  assert (Hn : n = 12%nat) by lia.
  rewrite Hn. exact planb4_u4c3_B_pt_12.
Defined.

Lemma planb4_u4c3_sym_rng_s2n12 : forall n : nat,
  NatLe 12 n -> NatLe n 12 ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  apply (NatLe_drop_le 12 n) in Hlo.
  apply (NatLe_drop_le n 12) in Hhi.
  assert (Hn : n = 12%nat) by lia.
  rewrite Hn. exact planb4_u4c3_sym_pt_12.
Defined.

(* ============================================================ *)
(* Section 3: assumption audit (all six statements of this piece) *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_12.
Print Assumptions planb4_u4c3_B_pt_12.
Print Assumptions planb4_u4c3_sym_pt_12.
Print Assumptions planb4_u4c3_A_rng_s2n12.
Print Assumptions planb4_u4c3_B_rng_s2n12.
Print Assumptions planb4_u4c3_sym_rng_s2n12.
