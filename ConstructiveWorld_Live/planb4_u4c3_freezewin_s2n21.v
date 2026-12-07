(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s2n21                                   *)
(* Mission. the three pointwise bites at the single natural n = 21: the     *)
(*            assembled integer sequences [planb4_g1_A]/[planb4_g1_B] agree *)
(*            with the frozen reference tables [planb3_g1_A]/[planb3_g1_B], *)
(*            and the antipodal Laurent coefficient lists                   *)
(*            [planb4_g1_poleA]/[planb4_g1_poleB] agree through the list    *)
(*            decider [zz_lqeqb].  Each bite is an independent vm_compute   *)
(*            pin at the concrete n = 21 (a failing bite names its n); the  *)
(*            singleton-window forms (n in [21,21]) carry the same facts    *)
(*            into the n = 1..40 census fold.                               *)
(* Dependencies. planb3_g1_calib (frozen tables); planb4_g1_rs_assembly    *)
(*            (assembled sequences); planb4_g1_laur_extract (Laurent        *)
(*            readouts); zzm1_gauss (the Set carrier [zzId]/[zzId_bool]);   *)
(*            zzm1b_linform_bridge ([zz_lqeqb]); Stdlib QArith/ZArith.      *)
(* References. ZZ2020 Prop 1; the planb3_g1_calib A/B tables n = 1..40;     *)
(*            the pointwise bite discipline of planb4_g1_rs_assembly; the   *)
(*            Id + bool-decider carrier shape of zzm1_gauss.                *)
(* Constructivity. every conclusion face is Set-carried: [zzId] applied to  *)
(*            a boolean decider ([Z.eqb], [zz_lqeqb]); [zzId] is a proof-   *)
(*            free Set inductive (constructor [zzIdR] only), so no sigT     *)
(*            and no embedded Prop component.  The sole premise is the      *)
(*            decidable nat window (21 <= n <= 21); the level is recovered  *)
(*            inside the proof bodies by constructive order antisymmetry    *)
(*            [Nat.le_antisymm].  Every face closes Defined (transparent),  *)
(*            no Qed anywhere; vm_compute confined to the concrete n = 21   *)
(*            pins; zero axioms, zero admits.                               *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" planb4_u4c3_      *)
(*            freezewin_s2n21.v, this directory as the working directory.   *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import List.
Require Import planb3_g1_calib.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.


(* Section 0. Concrete n = 21 carrier specializations.
   Binds each Laurent series division once with [let] so [vm_compute]
   evaluates the division once per channel instead of once per entry;
   the spec lemmas return to the pipeline faces by pure conversion. *)

Definition planb4_u4c3_poleA_21 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 21%nat) (planb4_g1_denw 21%nat)
                          ((3 * 21 + 1)%nat) in
  map (fun j => nth ((3 * 21 - j)%nat) L 0%Q) (seq 0 ((3 * 21 + 1)%nat)).

Definition planb4_u4c3_poleB_21 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 21%nat) (planb4_g1_denw 21%nat)
                          ((3 * 21 + 1)%nat) in
  map (fun j => nth ((3 * 21 - j)%nat) L 0%Q) (seq 0 ((3 * 21 + 1)%nat)).

Lemma planb4_u4c3_poleA_21_spec :
  planb4_u4c3_poleA_21 = planb4_g1_poleA 21%nat.
Proof. unfold planb4_u4c3_poleA_21, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_21_spec :
  planb4_u4c3_poleB_21 = planb4_g1_poleB 21%nat.
Proof. unfold planb4_u4c3_poleB_21, planb4_g1_poleB. reflexivity. Defined.

(* ------------------------------------------------------------ *)
(* Section P. the three point bites at the concrete n = 21      *)
(* ------------------------------------------------------------ *)

Lemma planb4_u4c3_A_pt_21 :
  zzId (Z.eqb (planb4_g1_A 21%nat) (planb3_g1_A 21%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_21_spec, <- planb4_u4c3_poleB_21_spec.
  apply zzId_bool. vm_compute. reflexivity. Defined.

Lemma planb4_u4c3_B_pt_21 :
  zzId (Z.eqb (planb4_g1_B 21%nat) (planb3_g1_B 21%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_21_spec, <- planb4_u4c3_poleB_21_spec.
  apply zzId_bool. vm_compute. reflexivity. Defined.

Lemma planb4_u4c3_sym_pt_21 :
  zzId (zz_lqeqb (planb4_g1_poleA 21%nat) (planb4_g1_poleB 21%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_21_spec, <- planb4_u4c3_poleB_21_spec.
  apply zzId_bool. vm_compute. reflexivity. Defined.

(* ------------------------------------------------------------ *)
(* Section R. the singleton-window forms (n in [21,21])         *)
(* ------------------------------------------------------------ *)

Lemma planb4_u4c3_A_rng_s2n21 : forall n : nat, (21 <= n <= 21)%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n [Hlo Hhi].
  assert (He : n = 21%nat) by (apply Nat.le_antisymm; assumption).
  subst n. apply planb4_u4c3_A_pt_21.
Defined.

Lemma planb4_u4c3_B_rng_s2n21 : forall n : nat, (21 <= n <= 21)%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n [Hlo Hhi].
  assert (He : n = 21%nat) by (apply Nat.le_antisymm; assumption).
  subst n. apply planb4_u4c3_B_pt_21.
Defined.

Lemma planb4_u4c3_sym_rng_s2n21 : forall n : nat, (21 <= n <= 21)%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n [Hlo Hhi].
  assert (He : n = 21%nat) by (apply Nat.le_antisymm; assumption).
  subst n. apply planb4_u4c3_sym_pt_21.
Defined.

(* ------------------------------------------------------------ *)
(* Section A. assumption audit (one line per lemma)             *)
(* ------------------------------------------------------------ *)

Print Assumptions planb4_u4c3_A_pt_21.
Print Assumptions planb4_u4c3_B_pt_21.
Print Assumptions planb4_u4c3_sym_pt_21.
Print Assumptions planb4_u4c3_A_rng_s2n21.
Print Assumptions planb4_u4c3_B_rng_s2n21.
Print Assumptions planb4_u4c3_sym_rng_s2n21.
