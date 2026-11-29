(* ===================================================================== *)
(*  planb4_u4c3_freezewin_s2n10.v - per-point channel bites at n = 10.   *)
(*  Mission. The assembled A and B channel readouts match the planb3     *)
(*            calibration tables at n = 10 (Z.eqb pins) and the          *)
(*            antipodal Laurent pole lists agree through zz_lqeqb; each  *)
(*            pin is one independent computation (a failing bite names   *)
(*            its point); the three singleton-window lemmas restate the  *)
(*            pins under the two-sided n = 10 window feeding the k = 40  *)
(*            census assembly.                                           *)
(*  Dependencies. zzm1_gauss (zzId Set identity, zzId_from_eq);          *)
(*            zzm1b_linform_bridge (zz_lqeqb); planb3_g1_calib           *)
(*            (planb3_g1_A/B); planb4_g1_laur_extract                    *)
(*            (planb4_g1_poleA/B); planb4_g1_rs_assembly                 *)
(*            (planb4_g1_A/B); S01_BaseRing (NatLe, NatLe_drop);         *)
(*            stdlib QArith/ZArith/Bool/List/Lia.                        *)
(*  References. the s2n10 source bites (main tree, lines 32-60, recast   *)
(*            here on Set carriers); planb4_calib_chain_step_n10 (the    *)
(*            zzId carrier discipline at n = 10); the S01_BaseRing       *)
(*            NatLe lift/drop bridge family.                             *)
(*  Constructivity. Every statement face is Set-carried: conclusions on  *)
(*            zzId over bool (zzId mirrors the singleton shape of stdlib *)
(*            eq; no Qlt-in-sigT embedding occurs); window hypotheses on *)
(*            NatLe (the Nat.leb pin, decidable); constructive Prop      *)
(*            reasoning stays inside proof bodies (NatLe_drop, lia); all *)
(*            closures are Defined and transparent, no Qed used (no Qed  *)
(*            exemption to declare); one vm_compute per pin on concrete  *)
(*            numerals; zero axioms, zero admits, zero open hypotheses.  *)
(*  Build. coqc -native-compiler no -q -Q <dependency tree root> ""      *)
(*            planb4_u4c3_freezewin_s2n10.v (this directory as workdir). *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Bool List Lia.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import S01_BaseRing.

(* Section P: the three point bites at n = 10 on the zzId carrier over bool. *)

Example planb4_u4c3_A_pt_10 :
  zzId (Z.eqb (planb4_g1_A 10%nat) (planb3_g1_A 10%nat)) true.
Proof. apply zzId_from_eq. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_10 :
  zzId (Z.eqb (planb4_g1_B 10%nat) (planb3_g1_B 10%nat)) true.
Proof. apply zzId_from_eq. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_10 :
  zzId (zz_lqeqb (planb4_g1_poleA 10%nat) (planb4_g1_poleB 10%nat)) true.
Proof. apply zzId_from_eq. vm_compute. reflexivity. Defined.

(* Section W: the singleton-window lemmas, hypotheses on the Set-carried  *)
(* NatLe window (the Prop interval of the source face becomes two Nat.leb *)
(* pins; constructive Prop steps stay inside the proof bodies).           *)

Lemma planb4_u4c3_A_rng_s2n10 : forall n : nat,
  NatLe 10%nat n -> NatLe n 10%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 10%nat) by lia.
  subst n. exact planb4_u4c3_A_pt_10.
Defined.

Lemma planb4_u4c3_B_rng_s2n10 : forall n : nat,
  NatLe 10%nat n -> NatLe n 10%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 10%nat) by lia.
  subst n. exact planb4_u4c3_B_pt_10.
Defined.

Lemma planb4_u4c3_sym_rng_s2n10 : forall n : nat,
  NatLe 10%nat n -> NatLe n 10%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 10%nat) by lia.
  subst n. exact planb4_u4c3_sym_pt_10.
Defined.

(* Assumption audit: one Print Assumptions per certificate. *)

Print Assumptions planb4_u4c3_A_pt_10.
Print Assumptions planb4_u4c3_B_pt_10.
Print Assumptions planb4_u4c3_sym_pt_10.
Print Assumptions planb4_u4c3_A_rng_s2n10.
Print Assumptions planb4_u4c3_B_rng_s2n10.
Print Assumptions planb4_u4c3_sym_rng_s2n10.
