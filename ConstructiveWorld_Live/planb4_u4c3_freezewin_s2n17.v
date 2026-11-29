(* ===================================================================== *)
(* Module   : planb4_u4c3_freezewin_s2n17                                *)
(* Mission. the three machine bites at the single point n = 17: the      *)
(*   assembled [planb4_g1_A]/[planb4_g1_B] channels equal the frozen     *)
(*   [planb3_g1_A]/[planb3_g1_B] table arms, and the antipodal Laurent   *)
(*   readouts [planb4_g1_poleA]/[planb4_g1_poleB] agree entrywise via    *)
(*   [zz_lqeqb]; each point bite is one concrete computation (a failing  *)
(*   bite names its n); singleton-range forms re-close the same faces    *)
(*   over the one-point window {17} and feed the k = 40 census assembly. *)
(* Dependencies. planb3_g1_calib (frozen table arms); zzm1b_linform_     *)
(*   bridge ([zz_lqeqb]); planb4_g1_laur_extract (pole readouts);        *)
(*   planb4_g1_rs_assembly (assembled A/B channels); zzm1_gauss ([zzId]  *)
(*   Set-level identity carrier); Stdlib QArith/ZArith/Arith/Bool/List/  *)
(*   Lia.                                                                *)
(* References. ZZ2020 Prop 1; the planb3_g1_calib A/B tables n = 1..40;  *)
(*   the pointwise bite discipline of planb4_g1_rs_assembly.             *)
(* Constructivity. statement faces fully Set-borne: identity carrier     *)
(*   [zzId], predicate positions the decidable booleans [Z.eqb]/[Nat.leb]*)
(*   /[zz_lqeqb] ([Qeq_bool]); no Prop component, no [Qlt] position, no  *)
(*   sigT embedded. The carrier specializations [planb4_u4c3_poleA_17]/  *)
(*   [planb4_u4c3_poleB_17] bind each Laurent series division once with  *)
(*   [let] (the pipeline readout map re-evaluates it once per entry; the *)
(*   equality bridges back are pure conversion, zero computation).       *)
(*   Constructive Prop derivation only inside proof bodies ([Nat.leb_le] *)
(*   + [lia] on the window, [inversion] on [zzId false true]); every     *)
(*   close transparent [Defined], no [Qed]; [vm_compute] confined to the *)
(*   three concrete n = 17 pins, zero axioms/admissions/classical logic. *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                *)
(*   planb4_u4c3_freezewin_s2n17.v (this directory as workdir, Rocq 9.3).*)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool List Lia.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.

(* ============================================================ *)
(* Section 0. Concrete n = 17 carrier specializations.            *)
(*   The pipeline pole readouts map a per-entry [nth] over the    *)
(*   Laurent series division, re-evaluating the whole division    *)
(*   once per entry; these specializations bind the division      *)
(*   once per channel with [let], and the spec lemmas return      *)
(*   them to the pipeline faces by pure conversion only.          *)
(* ============================================================ *)

Definition planb4_u4c3_poleA_17 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 17%nat) (planb4_g1_denw 17%nat)
                          ((3 * 17 + 1)%nat) in
  map (fun j => nth ((3 * 17 - j)%nat) L 0%Q) (seq 0 ((3 * 17 + 1)%nat)).

Definition planb4_u4c3_poleB_17 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 17%nat) (planb4_g1_denw 17%nat)
                          ((3 * 17 + 1)%nat) in
  map (fun j => nth ((3 * 17 - j)%nat) L 0%Q) (seq 0 ((3 * 17 + 1)%nat)).

Lemma planb4_u4c3_poleA_17_spec :
  planb4_u4c3_poleA_17 = planb4_g1_poleA 17%nat.
Proof. unfold planb4_u4c3_poleA_17, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_17_spec :
  planb4_u4c3_poleB_17 = planb4_g1_poleB 17%nat.
Proof. unfold planb4_u4c3_poleB_17, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section 1. The three point bites at n = 17 (concrete pins).    *)
(* ============================================================ *)

Lemma planb4_u4c3_A_pt_17 :
  zzId (Z.eqb (planb4_g1_A 17%nat) (planb3_g1_A 17%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_17_spec, <- planb4_u4c3_poleB_17_spec.
  vm_compute. reflexivity.
Defined.

Lemma planb4_u4c3_B_pt_17 :
  zzId (Z.eqb (planb4_g1_B 17%nat) (planb3_g1_B 17%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_17_spec, <- planb4_u4c3_poleB_17_spec.
  vm_compute. reflexivity.
Defined.

Lemma planb4_u4c3_sym_pt_17 :
  zzId (zz_lqeqb (planb4_g1_poleA 17%nat) (planb4_g1_poleB 17%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_17_spec, <- planb4_u4c3_poleB_17_spec.
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Section 2. The singleton-range forms over the window {17}.     *)
(*   The decidable window hypotheses reflect to n = 17 inside     *)
(*   the proof bodies; a false window index is impossible and is  *)
(*   discharged by inversion on the [zzId false true] index.      *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n17 : forall n : nat,
  zzId (Nat.leb 17%nat n) true -> zzId (Nat.leb n 17%nat) true ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.leb 17%nat n) eqn:Elo; destruct (Nat.leb n 17%nat) eqn:Ehi.
  - apply Nat.leb_le in Elo. apply Nat.leb_le in Ehi.
    replace n with 17%nat by lia. exact planb4_u4c3_A_pt_17.
  - inversion Hhi.
  - inversion Hlo.
  - inversion Hlo.
Defined.

Lemma planb4_u4c3_B_rng_s2n17 : forall n : nat,
  zzId (Nat.leb 17%nat n) true -> zzId (Nat.leb n 17%nat) true ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.leb 17%nat n) eqn:Elo; destruct (Nat.leb n 17%nat) eqn:Ehi.
  - apply Nat.leb_le in Elo. apply Nat.leb_le in Ehi.
    replace n with 17%nat by lia. exact planb4_u4c3_B_pt_17.
  - inversion Hhi.
  - inversion Hlo.
  - inversion Hlo.
Defined.

Lemma planb4_u4c3_sym_rng_s2n17 : forall n : nat,
  zzId (Nat.leb 17%nat n) true -> zzId (Nat.leb n 17%nat) true ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.leb 17%nat n) eqn:Elo; destruct (Nat.leb n 17%nat) eqn:Ehi.
  - apply Nat.leb_le in Elo. apply Nat.leb_le in Ehi.
    replace n with 17%nat by lia. exact planb4_u4c3_sym_pt_17.
  - inversion Hhi.
  - inversion Hlo.
  - inversion Hlo.
Defined.

(* ============================================================ *)
(* Section 3. Assumption audit (one line per theorem).            *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_17.
Print Assumptions planb4_u4c3_B_pt_17.
Print Assumptions planb4_u4c3_sym_pt_17.
Print Assumptions planb4_u4c3_A_rng_s2n17.
Print Assumptions planb4_u4c3_B_rng_s2n17.
Print Assumptions planb4_u4c3_sym_rng_s2n17.
