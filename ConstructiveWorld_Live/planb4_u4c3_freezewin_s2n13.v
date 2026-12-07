(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s2n13                                   *)
(* Mission. Pointwise verification bites at the single index n = 13: the    *)
(*           assembled integer coefficients [planb4_g1_A]/[planb4_g1_B]     *)
(*           meet the calibration tables [planb3_g1_A]/[planb3_g1_B]        *)
(*           (boolean [Z.eqb] pins) and the antipodal Laurent pole readouts *)
(*           [planb4_g1_poleA]/[planb4_g1_poleB] agree entrywise via the    *)
(*           rational list equality test [zz_lqeqb], each an independent    *)
(*           vm_compute step so a failing pin names its index; three        *)
(*           singleton range lemmas wrap each pin over 13 <= n <= 13.       *)
(* Dependencies. planb4_g1_rs_assembly (planb4_g1_A :99, planb4_g1_B :102); *)
(*           planb4_g1_laur_extract (planb4_g1_poleA :101, poleB :108);     *)
(*           planb3_g1_calib (planb3_g1_A :36, planb3_g1_B :83);            *)
(*           zzm1b_linform_bridge (zz_lqeqb :93); Stdlib ZArith/Lia.        *)
(* References. ZZ2020 Prop 1; planb3_g1_calib A/B calibration tables        *)
(*           over n = 1..40.                                                *)
(* Constructivity. Every predicate position is a decidable Set form: the    *)
(*           conclusions compare Set-carried data (nat -> Z tables,         *)
(*           nat -> list Q pole readouts) through the boolean tests         *)
(*           [Z.eqb]/[zz_lqeqb], so no Prop component hides inside a Set    *)
(*           carrier.  Qed appears only on Prop proofs of boolean           *)
(*           equalities over those Set carriers (no computational           *)
(*           definition needs transparency here); vm_compute is confined    *)
(*           to the concrete pins at n = 13; the range wrappers decide the  *)
(*           degenerate window by [Nat.eq_dec] plus Lia.  Zero axioms,      *)
(*           zero admits, zero classical logic.                             *)
(* Build. coqc -native-compiler no -q -Q <Set tree root> ""                *)
(*           planb4_u4c3_freezewin_s2n13.v (workdir = this module's dir).   *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.

Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.


(* Section 0. Concrete n = 13 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_13 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 13%nat) (planb4_g1_denw 13%nat)
                          ((3 * 13 + 1)%nat) in
  map (fun j => nth ((3 * 13 - j)%nat) L 0%Q) (seq 0 ((3 * 13 + 1)%nat)).

Definition planb4_u4c3_poleB_13 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 13%nat) (planb4_g1_denw 13%nat)
                          ((3 * 13 + 1)%nat) in
  map (fun j => nth ((3 * 13 - j)%nat) L 0%Q) (seq 0 ((3 * 13 + 1)%nat)).

Lemma planb4_u4c3_poleA_13_spec :
  planb4_u4c3_poleA_13 = planb4_g1_poleA 13%nat.
Proof. unfold planb4_u4c3_poleA_13, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_13_spec :
  planb4_u4c3_poleB_13 = planb4_g1_poleB 13%nat.
Proof. unfold planb4_u4c3_poleB_13, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section P1: the three point pins at n = 13 (independent      *)
(* vm_compute steps over concrete numerals)                     *)
(* ============================================================ *)

Lemma planb4_u4c3_A_pt_13 : Z.eqb (planb4_g1_A 13%nat) (planb3_g1_A 13%nat) = true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_13_spec, <- planb4_u4c3_poleB_13_spec.
  vm_compute. reflexivity. Qed.

Lemma planb4_u4c3_B_pt_13 : Z.eqb (planb4_g1_B 13%nat) (planb3_g1_B 13%nat) = true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_13_spec, <- planb4_u4c3_poleB_13_spec.
  vm_compute. reflexivity. Qed.

Lemma planb4_u4c3_sym_pt_13 :
  zz_lqeqb (planb4_g1_poleA 13%nat) (planb4_g1_poleB 13%nat) = true.
Proof.
  rewrite <- planb4_u4c3_poleA_13_spec, <- planb4_u4c3_poleB_13_spec.
  vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Section P2: singleton range wrappers over the degenerate     *)
(* window 13 <= n <= 13                                         *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n13 : forall n : nat, (13 <= n <= 13)%nat ->
  Z.eqb (planb4_g1_A n) (planb3_g1_A n) = true.
Proof.
  intros n Hn. destruct (Nat.eq_dec n 13%nat) as [Heq | Hne].
  { subst. exact planb4_u4c3_A_pt_13. }
  { lia. }
Qed.

Lemma planb4_u4c3_B_rng_s2n13 : forall n : nat, (13 <= n <= 13)%nat ->
  Z.eqb (planb4_g1_B n) (planb3_g1_B n) = true.
Proof.
  intros n Hn. destruct (Nat.eq_dec n 13%nat) as [Heq | Hne].
  { subst. exact planb4_u4c3_B_pt_13. }
  { lia. }
Qed.

Lemma planb4_u4c3_sym_rng_s2n13 : forall n : nat, (13 <= n <= 13)%nat ->
  zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n) = true.
Proof.
  intros n Hn. destruct (Nat.eq_dec n 13%nat) as [Heq | Hne].
  { subst. exact planb4_u4c3_sym_pt_13. }
  { lia. }
Qed.

(* ============================================================ *)
(* Section P3: assumption audit (one line per theorem)          *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_13.
Print Assumptions planb4_u4c3_B_pt_13.
Print Assumptions planb4_u4c3_sym_pt_13.
Print Assumptions planb4_u4c3_A_rng_s2n13.
Print Assumptions planb4_u4c3_B_rng_s2n13.
Print Assumptions planb4_u4c3_sym_rng_s2n13.
