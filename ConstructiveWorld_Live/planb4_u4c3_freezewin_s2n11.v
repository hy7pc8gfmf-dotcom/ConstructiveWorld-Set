(* ===================================================================== *)
(*  planb4_u4c3_freezewin_s2n11.v - the three per-point channel bites    *)
(*  at the frozen window point n = 11, carried on Set faces.             *)
(*  Mission.  The assembled A and B channel readouts agree with the      *)
(*            planb3 calibration tables at n = 11 (Z.eqb pins) and the   *)
(*            antipodal Laurent pole lists agree through zz_lqeqb; each  *)
(*            pin is one independent computation, and the three          *)
(*            singleton-window lemmas restate each pin under the         *)
(*            two-sided n = 11 window feeding the k = 40 census.         *)
(*  Dependencies. zzm1_gauss (zzId Set identity, zzId_from_eq bridge);   *)
(*            zzm1b_linform_bridge (zz_lqeqb); planb3_g1_calib           *)
(*            (planb3_g1_A/B); planb4_g1_laur_extract                   *)
(*            (planb4_g1_poleA/B); planb4_g1_rs_assembly                *)
(*            (planb4_g1_A/B); S01_BaseRing (NatLe, NatLe_drop);        *)
(*            stdlib QArith/ZArith/Bool/List/Lia.                       *)
(*  References. planb4_u4c3_freezewin_s2n11 source bites (main tree,    *)
(*            lines 32-60, recast here on Set carriers);                *)
(*            planb4_calib_chain_step_n11; S01_BaseRing NatLe family.   *)
(*  Constructivity. Every statement face is Set-carried: conclusions on *)
(*            zzId over bool (zzId mirrors the singleton shape of       *)
(*            stdlib eq; no Qlt-in-sigT embedding occurs), window       *)
(*            hypotheses on NatLe (the decidable Nat.leb pin);          *)
(*            constructive Prop reasoning stays inside proof bodies     *)
(*            (NatLe_drop, lia).  All closures are Defined; no Qed      *)
(*            used, so no Qed exemption declared.  One vm_compute per   *)
(*            pin on concrete numerals; zero axioms, zero admits.       *)
(*  Build. coqc -native-compiler no -q -Q <dependency tree root> ""     *)
(*            planb4_u4c3_freezewin_s2n11.v (single shot, this          *)
(*            directory as workdir).                                    *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Bool List Lia.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.
Require Import S01_BaseRing.

(* Section P: the three point bites at n = 11 on the zzId carrier over bool. *)

Example planb4_u4c3_A_pt_11 :
  zzId (Z.eqb (planb4_g1_A 11%nat) (planb3_g1_A 11%nat)) true.
Proof. apply zzId_from_eq. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_11 :
  zzId (Z.eqb (planb4_g1_B 11%nat) (planb3_g1_B 11%nat)) true.
Proof. apply zzId_from_eq. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_11 :
  zzId (zz_lqeqb (planb4_g1_poleA 11%nat) (planb4_g1_poleB 11%nat)) true.
Proof. apply zzId_from_eq. vm_compute. reflexivity. Defined.

(* Section W: the singleton-window lemmas, hypotheses on the Set-carried  *)
(* NatLe window (the Prop interval of the source face becomes two Nat.leb *)
(* pins; constructive Prop steps stay inside the proof bodies).           *)

Lemma planb4_u4c3_A_rng_s2n11 : forall n : nat,
  NatLe 11%nat n -> NatLe n 11%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 11%nat) by lia.
  subst n. exact planb4_u4c3_A_pt_11.
Defined.

Lemma planb4_u4c3_B_rng_s2n11 : forall n : nat,
  NatLe 11%nat n -> NatLe n 11%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 11%nat) by lia.
  subst n. exact planb4_u4c3_B_pt_11.
Defined.

Lemma planb4_u4c3_sym_rng_s2n11 : forall n : nat,
  NatLe 11%nat n -> NatLe n 11%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  assert (Hn : n = 11%nat) by lia.
  subst n. exact planb4_u4c3_sym_pt_11.
Defined.

(* Assumption audit: one Print Assumptions per certificate. *)

Print Assumptions planb4_u4c3_A_pt_11.
Print Assumptions planb4_u4c3_B_pt_11.
Print Assumptions planb4_u4c3_sym_pt_11.
Print Assumptions planb4_u4c3_A_rng_s2n11.
Print Assumptions planb4_u4c3_B_rng_s2n11.
Print Assumptions planb4_u4c3_sym_rng_s2n11.
