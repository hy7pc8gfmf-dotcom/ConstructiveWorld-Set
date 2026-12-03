(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s2n9                                    *)
(* Mission. Pointwise frozen-window bites at the single level n = 9: the    *)
(*           assembled integer arm [planb4_g1_A] equals the frozen          *)
(*           calibration arm [planb3_g1_A], likewise the B arm, and the     *)
(*           antipodal Laurent pole lists [planb4_g1_poleA]/[poleB] agree   *)
(*           entrywise through the list comparator [zz_lqeqb]; one pin per  *)
(*           channel at n = 9 plus one singleton-range lemma per channel    *)
(*           over 9 <= n <= 9. Every conclusion face is Set-carried (the    *)
(*           [zzId] identity on a decidable boolean comparison), so every   *)
(*           conclusion extracts.                                           *)
(* Dependencies. zzm1_gauss (the [zzId] Set carrier);                       *)
(*               zzm1b_linform_bridge ([zz_lqeqb]);                         *)
(*               planb3_g1_calib ([planb3_g1_A]/[planb3_g1_B]);             *)
(*               planb4_g1_laur_extract ([planb4_g1_poleA]/[poleB]);        *)
(*               planb4_g1_rs_assembly ([planb4_g1_A]/[planb4_g1_B]);       *)
(*               Stdlib ZArith/Arith/Lia.                                   *)
(* References. ZZ2020 Prop 1; the frozen calibration A/B tables n = 1..40.  *)
(* Constructivity. All 6 conclusions live in Set ([zzId b true]); the only  *)
(*           Prop is the decidable singleton range premise of the three     *)
(*           range lemmas (the point pins are premise-free). Proofs are     *)
(*           constructive: the point pins close by vm_compute on concrete   *)
(*           numerals, the range lemmas by case analysis on n with a lia    *)
(*           tail on the nat bounds; every proof ends Defined (fully        *)
(*           transparent; no opaque proof terminator occurs); zero axioms,  *)
(*           zero admits, no classical extensions.                          *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*           planb4_u4c3_freezewin_s2n9.v                                   *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Arith.Arith Lia.
Require Import zzm1_gauss.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.

(* Section 1: pointwise pins at n = 9; one per channel. *)

Example planb4_u4c3_A_pt_9 : zzId (Z.eqb (planb4_g1_A 9%nat) (planb3_g1_A 9%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_9 : zzId (Z.eqb (planb4_g1_B 9%nat) (planb3_g1_B 9%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_9 : zzId (zz_lqeqb (planb4_g1_poleA 9%nat) (planb4_g1_poleB 9%nat)) true.
Proof. vm_compute. reflexivity. Defined.

(* Section 2: singleton-range lemmas over 9 <= n <= 9, by case analysis. *)

Lemma planb4_u4c3_A_rng_s2n9 : forall n : nat, (9 <= n <= 9)%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof. intros n Hn. destruct (Nat.eq_dec n 9%nat).
  { subst. apply planb4_u4c3_A_pt_9. }
  exfalso. lia.
Defined.

Lemma planb4_u4c3_B_rng_s2n9 : forall n : nat, (9 <= n <= 9)%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof. intros n Hn. destruct (Nat.eq_dec n 9%nat).
  { subst. apply planb4_u4c3_B_pt_9. }
  exfalso. lia.
Defined.

Lemma planb4_u4c3_sym_rng_s2n9 : forall n : nat, (9 <= n <= 9)%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof. intros n Hn. destruct (Nat.eq_dec n 9%nat).
  { subst. apply planb4_u4c3_sym_pt_9. }
  exfalso. lia.
Defined.

(* Section 3: assumption audit. *)

Print Assumptions planb4_u4c3_A_pt_9.
Print Assumptions planb4_u4c3_B_pt_9.
Print Assumptions planb4_u4c3_sym_pt_9.
Print Assumptions planb4_u4c3_A_rng_s2n9.
Print Assumptions planb4_u4c3_B_rng_s2n9.
Print Assumptions planb4_u4c3_sym_rng_s2n9.
