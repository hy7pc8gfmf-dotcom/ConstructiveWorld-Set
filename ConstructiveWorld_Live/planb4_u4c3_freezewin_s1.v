(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s1                                      *)
(* Mission. Pointwise frozen-window bites for n = 1..8: for each n, the     *)
(*           assembled integer arms [planb4_g1_A]/[planb4_g1_B] equal the   *)
(*           frozen calibration arms [planb3_g1_A]/[planb3_g1_B] (Z.eqb     *)
(*           pins), and the antipodal Laurent pole lists [planb4_g1_poleA]  *)
(*           and [planb4_g1_poleB] agree entrywise through the list         *)
(*           comparator [zz_lqeqb]; one pin per channel per n, plus one     *)
(*           range lemma per channel over 1 <= n <= 8. Every statement      *)
(*           face is Set-carried (the [zzId] identity on a decidable        *)
(*           boolean comparison), so every conclusion extracts.             *)
(* Dependencies. zzm1_gauss (the [zzId] Set carrier);                       *)
(*               zzm1b_linform_bridge ([zz_lqeqb]);                         *)
(*               planb3_g1_calib ([planb3_g1_A]/[planb3_g1_B]);             *)
(*               planb4_g1_laur_extract ([planb4_g1_poleA]/[poleB]);        *)
(*               planb4_g1_rs_assembly ([planb4_g1_A]/[planb4_g1_B]);       *)
(*               Stdlib ZArith/Arith/Lia.                                   *)
(* References. ZZ2020 Prop 1; the frozen calibration A/B tables n = 1..40.  *)
(* Constructivity. All 27 conclusions live in Set ([zzId b true]); the only *)
(*           Prop is the decidable range premise of the three range      *)
(*           lemmas (bites themselves are premise-free). Proofs are      *)
(*           constructive: the 24 point pins close by vm_compute on         *)
(*           concrete numerals, the range lemmas by case analysis on n      *)
(*           with a lia tail on the nat bounds; every proof ends Defined    *)
(*           (fully transparent; no opaque proof terminator occurs, since   *)
(*           no pure-Prop bridge lemma exists); zero axioms, zero admits,   *)
(*           no classical extensions.                                       *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*           planb4_u4c3_freezewin_s1.v                                     *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Arith.Arith Lia.
Require Import zzm1_gauss.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.

(* Section 1: pointwise pins, n = 1..8. A-channel: assembled vs frozen arm. *)

Example planb4_u4c3_A_pt_1 : zzId (Z.eqb (planb4_g1_A 1%nat) (planb3_g1_A 1%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_2 : zzId (Z.eqb (planb4_g1_A 2%nat) (planb3_g1_A 2%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_3 : zzId (Z.eqb (planb4_g1_A 3%nat) (planb3_g1_A 3%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_4 : zzId (Z.eqb (planb4_g1_A 4%nat) (planb3_g1_A 4%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_5 : zzId (Z.eqb (planb4_g1_A 5%nat) (planb3_g1_A 5%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_6 : zzId (Z.eqb (planb4_g1_A 6%nat) (planb3_g1_A 6%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_7 : zzId (Z.eqb (planb4_g1_A 7%nat) (planb3_g1_A 7%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_8 : zzId (Z.eqb (planb4_g1_A 8%nat) (planb3_g1_A 8%nat)) true.
Proof. vm_compute. reflexivity. Defined.

(* B-channel: assembled vs frozen arm. *)

Example planb4_u4c3_B_pt_1 : zzId (Z.eqb (planb4_g1_B 1%nat) (planb3_g1_B 1%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_2 : zzId (Z.eqb (planb4_g1_B 2%nat) (planb3_g1_B 2%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_3 : zzId (Z.eqb (planb4_g1_B 3%nat) (planb3_g1_B 3%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_4 : zzId (Z.eqb (planb4_g1_B 4%nat) (planb3_g1_B 4%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_5 : zzId (Z.eqb (planb4_g1_B 5%nat) (planb3_g1_B 5%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_6 : zzId (Z.eqb (planb4_g1_B 6%nat) (planb3_g1_B 6%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_7 : zzId (Z.eqb (planb4_g1_B 7%nat) (planb3_g1_B 7%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_8 : zzId (Z.eqb (planb4_g1_B 8%nat) (planb3_g1_B 8%nat)) true.
Proof. vm_compute. reflexivity. Defined.

(* Laurent pole symmetry: antipodal readouts agree entrywise. *)

Example planb4_u4c3_sym_pt_1 : zzId (zz_lqeqb (planb4_g1_poleA 1%nat) (planb4_g1_poleB 1%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_2 : zzId (zz_lqeqb (planb4_g1_poleA 2%nat) (planb4_g1_poleB 2%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_3 : zzId (zz_lqeqb (planb4_g1_poleA 3%nat) (planb4_g1_poleB 3%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_4 : zzId (zz_lqeqb (planb4_g1_poleA 4%nat) (planb4_g1_poleB 4%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_5 : zzId (zz_lqeqb (planb4_g1_poleA 5%nat) (planb4_g1_poleB 5%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_6 : zzId (zz_lqeqb (planb4_g1_poleA 6%nat) (planb4_g1_poleB 6%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_7 : zzId (zz_lqeqb (planb4_g1_poleA 7%nat) (planb4_g1_poleB 7%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_8 : zzId (zz_lqeqb (planb4_g1_poleA 8%nat) (planb4_g1_poleB 8%nat)) true.
Proof. vm_compute. reflexivity. Defined.

(* Section 2: range lemmas over 1 <= n <= 8, by explicit case analysis. *)

Lemma planb4_u4c3_A_rng_s1 : forall n : nat, (1 <= n <= 8)%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof. intros n Hn.
  destruct (Nat.eq_dec n 1%nat).
  { subst. apply planb4_u4c3_A_pt_1. }
  destruct (Nat.eq_dec n 2%nat).
  { subst. apply planb4_u4c3_A_pt_2. }
  destruct (Nat.eq_dec n 3%nat).
  { subst. apply planb4_u4c3_A_pt_3. }
  destruct (Nat.eq_dec n 4%nat).
  { subst. apply planb4_u4c3_A_pt_4. }
  destruct (Nat.eq_dec n 5%nat).
  { subst. apply planb4_u4c3_A_pt_5. }
  destruct (Nat.eq_dec n 6%nat).
  { subst. apply planb4_u4c3_A_pt_6. }
  destruct (Nat.eq_dec n 7%nat).
  { subst. apply planb4_u4c3_A_pt_7. }
  destruct (Nat.eq_dec n 8%nat).
  { subst. apply planb4_u4c3_A_pt_8. }
  exfalso. lia.
Defined.

Lemma planb4_u4c3_B_rng_s1 : forall n : nat, (1 <= n <= 8)%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof. intros n Hn.
  destruct (Nat.eq_dec n 1%nat).
  { subst. apply planb4_u4c3_B_pt_1. }
  destruct (Nat.eq_dec n 2%nat).
  { subst. apply planb4_u4c3_B_pt_2. }
  destruct (Nat.eq_dec n 3%nat).
  { subst. apply planb4_u4c3_B_pt_3. }
  destruct (Nat.eq_dec n 4%nat).
  { subst. apply planb4_u4c3_B_pt_4. }
  destruct (Nat.eq_dec n 5%nat).
  { subst. apply planb4_u4c3_B_pt_5. }
  destruct (Nat.eq_dec n 6%nat).
  { subst. apply planb4_u4c3_B_pt_6. }
  destruct (Nat.eq_dec n 7%nat).
  { subst. apply planb4_u4c3_B_pt_7. }
  destruct (Nat.eq_dec n 8%nat).
  { subst. apply planb4_u4c3_B_pt_8. }
  exfalso. lia.
Defined.

Lemma planb4_u4c3_sym_rng_s1 : forall n : nat, (1 <= n <= 8)%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof. intros n Hn.
  destruct (Nat.eq_dec n 1%nat).
  { subst. apply planb4_u4c3_sym_pt_1. }
  destruct (Nat.eq_dec n 2%nat).
  { subst. apply planb4_u4c3_sym_pt_2. }
  destruct (Nat.eq_dec n 3%nat).
  { subst. apply planb4_u4c3_sym_pt_3. }
  destruct (Nat.eq_dec n 4%nat).
  { subst. apply planb4_u4c3_sym_pt_4. }
  destruct (Nat.eq_dec n 5%nat).
  { subst. apply planb4_u4c3_sym_pt_5. }
  destruct (Nat.eq_dec n 6%nat).
  { subst. apply planb4_u4c3_sym_pt_6. }
  destruct (Nat.eq_dec n 7%nat).
  { subst. apply planb4_u4c3_sym_pt_7. }
  destruct (Nat.eq_dec n 8%nat).
  { subst. apply planb4_u4c3_sym_pt_8. }
  exfalso. lia.
Defined.

(* Section 3: assumption audit. *)

Print Assumptions planb4_u4c3_A_pt_1.
Print Assumptions planb4_u4c3_A_pt_2.
Print Assumptions planb4_u4c3_A_pt_3.
Print Assumptions planb4_u4c3_A_pt_4.
Print Assumptions planb4_u4c3_A_pt_5.
Print Assumptions planb4_u4c3_A_pt_6.
Print Assumptions planb4_u4c3_A_pt_7.
Print Assumptions planb4_u4c3_A_pt_8.
Print Assumptions planb4_u4c3_B_pt_1.
Print Assumptions planb4_u4c3_B_pt_2.
Print Assumptions planb4_u4c3_B_pt_3.
Print Assumptions planb4_u4c3_B_pt_4.
Print Assumptions planb4_u4c3_B_pt_5.
Print Assumptions planb4_u4c3_B_pt_6.
Print Assumptions planb4_u4c3_B_pt_7.
Print Assumptions planb4_u4c3_B_pt_8.
Print Assumptions planb4_u4c3_sym_pt_1.
Print Assumptions planb4_u4c3_sym_pt_2.
Print Assumptions planb4_u4c3_sym_pt_3.
Print Assumptions planb4_u4c3_sym_pt_4.
Print Assumptions planb4_u4c3_sym_pt_5.
Print Assumptions planb4_u4c3_sym_pt_6.
Print Assumptions planb4_u4c3_sym_pt_7.
Print Assumptions planb4_u4c3_sym_pt_8.
Print Assumptions planb4_u4c3_A_rng_s1.
Print Assumptions planb4_u4c3_B_rng_s1.
Print Assumptions planb4_u4c3_sym_rng_s1.
