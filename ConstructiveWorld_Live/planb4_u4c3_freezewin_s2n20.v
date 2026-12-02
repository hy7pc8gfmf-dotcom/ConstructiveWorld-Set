(* ===================================================================== *)
(*  planb4_u4c3_freezewin_s2n20.v - per-point channel bites at n = 20.   *)
(*  Mission. The assembled A and B channel readouts match the planb3     *)
(*            calibration tables at n = 20 (Z.eqb pins) and the          *)
(*            antipodal Laurent pole lists agree through zz_lqeqb; each  *)
(*            pin is one independent computation (a failing bite names   *)
(*            its point); the three singleton-window lemmas restate the  *)
(*            pins under the two-sided n = 20 window feeding the k = 40  *)
(*            census assembly.                                           *)
(*  Dependencies. zzm1_gauss (zzId Set identity, zzId_from_eq);          *)
(*            zzm1b_linform_bridge (zz_lqeqb); planb3_g1_calib           *)
(*            (planb3_g1_A/B); planb4_g1_laur_extract                    *)
(*            (planb4_g1_poleA/B); planb4_g1_rs_assembly                 *)
(*            (planb4_g1_A/B); S01_BaseRing (NatLe, NatLe_drop);         *)
(*            stdlib QArith/ZArith/Bool/List/Lia.                        *)
(*  References. ZZ2020 Prop 1; planb3_g1_calib A/B tables n = 1..40;     *)
(*            the sibling per-point recasts s2n10/s2n11 in this tree;    *)
(*            the S01_BaseRing NatLe lift/drop bridge family.            *)
(*  Constructivity. Every statement face is Set-carried: conclusions on  *)
(*            zzId over bool (zzId mirrors the singleton shape of stdlib *)
(*            eq; no Qlt-in-sigT embedding occurs); window hypotheses on *)
(*            NatLe (the Nat.leb pin, decidable); constructive Prop      *)
(*            reasoning stays inside proof bodies (NatLe_drop, lia); all *)
(*            closures are Defined and transparent, no Qed used (no Qed  *)
(*            exemption to declare); one vm_compute per pin on concrete  *)
(*            numerals; zero axioms, zero admits, zero open hypotheses.  *)
(*  Build. coqc -native-compiler no -q -Q <dependency tree root> ""      *)
(*            planb4_u4c3_freezewin_s2n20.v (this directory as workdir). *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Bool List Lia.
From Stdlib Require Import List.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import S01_BaseRing.


(* Section 0. Concrete n = 20 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_20 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 20%nat) (planb4_g1_denw 20%nat)
                          ((3 * 20 + 1)%nat) in
  map (fun j => nth ((3 * 20 - j)%nat) L 0%Q) (seq 0 ((3 * 20 + 1)%nat)).

Definition planb4_u4c3_poleB_20 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 20%nat) (planb4_g1_denw 20%nat)
                          ((3 * 20 + 1)%nat) in
  map (fun j => nth ((3 * 20 - j)%nat) L 0%Q) (seq 0 ((3 * 20 + 1)%nat)).

Lemma planb4_u4c3_poleA_20_spec :
  planb4_u4c3_poleA_20 = planb4_g1_poleA 20%nat.
Proof. unfold planb4_u4c3_poleA_20, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_20_spec :
  planb4_u4c3_poleB_20 = planb4_g1_poleB 20%nat.
Proof. unfold planb4_u4c3_poleB_20, planb4_g1_poleB. reflexivity. Defined.

(* Section P: the three point bites at n = 20 on the zzId carrier over bool. *)

Example planb4_u4c3_A_pt_20 :
  zzId (Z.eqb (planb4_g1_A 20%nat) (planb3_g1_A 20%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_20_spec, <- planb4_u4c3_poleB_20_spec.
  apply zzId_from_eq. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_20 :
  zzId (Z.eqb (planb4_g1_B 20%nat) (planb3_g1_B 20%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_20_spec, <- planb4_u4c3_poleB_20_spec.
  apply zzId_from_eq. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_20 :
  zzId (zz_lqeqb (planb4_g1_poleA 20%nat) (planb4_g1_poleB 20%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_20_spec, <- planb4_u4c3_poleB_20_spec.
  apply zzId_from_eq. vm_compute. reflexivity. Defined.

(* Section W: the singleton-window lemmas, hypotheses on the Set-carried  *)
(* NatLe window (the Prop interval of the source face becomes two Nat.leb *)
(* pins; constructive Prop steps stay inside the proof bodies).           *)

Lemma planb4_u4c3_A_rng_s2n20 : forall n : nat,
  NatLe 20%nat n -> NatLe n 20%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 20%nat) by lia.
  subst n. exact planb4_u4c3_A_pt_20.
Defined.

Lemma planb4_u4c3_B_rng_s2n20 : forall n : nat,
  NatLe 20%nat n -> NatLe n 20%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 20%nat) by lia.
  subst n. exact planb4_u4c3_B_pt_20.
Defined.

Lemma planb4_u4c3_sym_rng_s2n20 : forall n : nat,
  NatLe 20%nat n -> NatLe n 20%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 20%nat) by lia.
  subst n. exact planb4_u4c3_sym_pt_20.
Defined.

(* Assumption audit: one Print Assumptions per certificate. *)

Print Assumptions planb4_u4c3_A_pt_20.
Print Assumptions planb4_u4c3_B_pt_20.
Print Assumptions planb4_u4c3_sym_pt_20.
Print Assumptions planb4_u4c3_A_rng_s2n20.
Print Assumptions planb4_u4c3_B_rng_s2n20.
Print Assumptions planb4_u4c3_sym_rng_s2n20.
