(* Module   : planb4_u4c3_freezewin_s2b                                     *)
(* Mission. Pointwise agreement pins for n = 12..16: the assembled        *)
(*            Laurent pipeline arms [planb4_g1_A]/[planb4_g1_B] equal the  *)
(*            frozen calibration tables [planb3_g1_A]/[planb3_g1_B] at     *)
(*            each n of 12..16, and the antipodal Laurent readouts         *)
(*            [planb4_g1_poleA]/[planb4_g1_poleB] agree entrywise on the   *)
(*            same range; one pin per channel per n, plus one range        *)
(*            lemma per channel over 12 <= n <= 16.                        *)
(* Dependencies. planb3_g1_calib (the frozen tables), planb4_g1_rs_assembly *)
(*            ([planb4_g1_A]/[B]), planb4_g1_laur_extract ([poleA]/[poleB]), *)
(*            zzm1b_linform_bridge ([zz_lqeqb]), zzm1_gauss ([zzId]),        *)
(*            S01_BaseRing ([NatLe]/[NatLe_drop]); Stdlib                    *)
(*            QArith/ZArith/Arith/Lia.                                       *)
(* References. ZZ2020 Prop 1; the frozen A/B tables n = 1..40 of           *)
(*            planb3_g1_calib; the pole readouts of                        *)
(*            planb4_g1_laur_extract :101-108.                             *)
(* Constructivity. Statement face carries zero Prop statements: every      *)
(*            conclusion is a [zzId] boolean identity (Set,                *)
(*            zzm1_gauss :43) over a decidable comparison ([Z.eqb],        *)
(*            [Qeq_bool], [zz_lqeqb]), and every range premise is a     *)
(*            [NatLe] boolean identity (Set, S01_BaseRing :88); no Prop    *)
(*            component sits inside any Set carrier (no sigT face, no      *)
(*            Qlt-embedded form); constructive Prop steps ([Nat.eq_dec]    *)
(*            case analysis, [lia] after the [NatLe_drop] read-out) live   *)
(*            in proof bodies only; all closures end [Defined] (transparent, no Qed); [vm_compute] is confined to the       *)

(*            fifteen concrete pins n = 12..16; zero axioms, zero admits,  *)
(*            zero postulates.                                             *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""                *)
(*            planb4_u4c3_freezewin_s2b.v (Rocq 9.3.0, single lane).       *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import List.
Require Import planb3_g1_calib.
Require Import planb4_g1_rs_assembly.
Require Import planb4_g1_laur_extract.
Require Import zzm1b_linform_bridge.
Require Import zzm1_gauss.
Require Import S01_BaseRing.


(* ============================================================ *)
(* Let-hoisted carrier specializations: the Laurent division is  *)
(* bound once per channel per n (the pipeline readout map        *)
(* re-evaluates it once per entry otherwise); spec lemmas return *)
(* to the pipeline faces by pure conversion, so each vm_compute  *)
(* pin evaluates one shared chain instead of 52 division runs.   *)
(* ============================================================ *)
Definition planb4_u4c3_pa_12 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 12%nat) (planb4_g1_denw 12%nat)
                   ((3 * 12 + 1)%nat) in
  map (fun j => nth ((3 * 12 - j)%nat) L 0%Q) (seq 0 ((3 * 12 + 1)%nat)).
Definition planb4_u4c3_pb_12 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 12%nat) (planb4_g1_denw 12%nat)
                   ((3 * 12 + 1)%nat) in
  map (fun j => nth ((3 * 12 - j)%nat) L 0%Q) (seq 0 ((3 * 12 + 1)%nat)).
Lemma planb4_u4c3_pa_12_spec : planb4_u4c3_pa_12 = planb4_g1_poleA 12%nat.
Proof. unfold planb4_u4c3_pa_12, planb4_g1_poleA. vm_compute. reflexivity. Defined.
Lemma planb4_u4c3_pb_12_spec : planb4_u4c3_pb_12 = planb4_g1_poleB 12%nat.
Proof. unfold planb4_u4c3_pb_12, planb4_g1_poleB. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_r_12 : Q :=
  zz_linform_r (planb4_g1_pq 12%nat) planb4_u4c3_pa_12 planb4_u4c3_pb_12 (3 * 12)%nat.
Lemma planb4_u4c3_r_12_spec : planb4_u4c3_r_12 = planb4_g1_r 12%nat.
Proof. unfold planb4_u4c3_r_12, planb4_g1_r. rewrite planb4_u4c3_pa_12_spec, planb4_u4c3_pb_12_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_s_12 : Q :=
  zz_linform_s planb4_u4c3_pa_12 planb4_u4c3_pb_12.
Lemma planb4_u4c3_s_12_spec : planb4_u4c3_s_12 = planb4_g1_s 12%nat.
Proof. unfold planb4_u4c3_s_12, planb4_g1_s. rewrite planb4_u4c3_pa_12_spec, planb4_u4c3_pb_12_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_a_12 : Z := Qnum (Qred (planb4_g1_norm 12%nat * planb4_u4c3_r_12)).
Lemma planb4_u4c3_a_12_spec : planb4_u4c3_a_12 = planb4_g1_A 12%nat.
Proof. unfold planb4_u4c3_a_12, planb4_g1_A, planb4_g1_aq. rewrite planb4_u4c3_r_12_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_b_12 : Z := Qnum (Qred (planb4_g1_norm 12%nat * planb4_u4c3_s_12)).
Lemma planb4_u4c3_b_12_spec : planb4_u4c3_b_12 = planb4_g1_B 12%nat.
Proof. unfold planb4_u4c3_b_12, planb4_g1_B, planb4_g1_bq. rewrite planb4_u4c3_s_12_spec. vm_compute. reflexivity. Defined.

Definition planb4_u4c3_pa_13 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 13%nat) (planb4_g1_denw 13%nat)
                   ((3 * 13 + 1)%nat) in
  map (fun j => nth ((3 * 13 - j)%nat) L 0%Q) (seq 0 ((3 * 13 + 1)%nat)).
Definition planb4_u4c3_pb_13 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 13%nat) (planb4_g1_denw 13%nat)
                   ((3 * 13 + 1)%nat) in
  map (fun j => nth ((3 * 13 - j)%nat) L 0%Q) (seq 0 ((3 * 13 + 1)%nat)).
Lemma planb4_u4c3_pa_13_spec : planb4_u4c3_pa_13 = planb4_g1_poleA 13%nat.
Proof. unfold planb4_u4c3_pa_13, planb4_g1_poleA. vm_compute. reflexivity. Defined.
Lemma planb4_u4c3_pb_13_spec : planb4_u4c3_pb_13 = planb4_g1_poleB 13%nat.
Proof. unfold planb4_u4c3_pb_13, planb4_g1_poleB. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_r_13 : Q :=
  zz_linform_r (planb4_g1_pq 13%nat) planb4_u4c3_pa_13 planb4_u4c3_pb_13 (3 * 13)%nat.
Lemma planb4_u4c3_r_13_spec : planb4_u4c3_r_13 = planb4_g1_r 13%nat.
Proof. unfold planb4_u4c3_r_13, planb4_g1_r. rewrite planb4_u4c3_pa_13_spec, planb4_u4c3_pb_13_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_s_13 : Q :=
  zz_linform_s planb4_u4c3_pa_13 planb4_u4c3_pb_13.
Lemma planb4_u4c3_s_13_spec : planb4_u4c3_s_13 = planb4_g1_s 13%nat.
Proof. unfold planb4_u4c3_s_13, planb4_g1_s. rewrite planb4_u4c3_pa_13_spec, planb4_u4c3_pb_13_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_a_13 : Z := Qnum (Qred (planb4_g1_norm 13%nat * planb4_u4c3_r_13)).
Lemma planb4_u4c3_a_13_spec : planb4_u4c3_a_13 = planb4_g1_A 13%nat.
Proof. unfold planb4_u4c3_a_13, planb4_g1_A, planb4_g1_aq. rewrite planb4_u4c3_r_13_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_b_13 : Z := Qnum (Qred (planb4_g1_norm 13%nat * planb4_u4c3_s_13)).
Lemma planb4_u4c3_b_13_spec : planb4_u4c3_b_13 = planb4_g1_B 13%nat.
Proof. unfold planb4_u4c3_b_13, planb4_g1_B, planb4_g1_bq. rewrite planb4_u4c3_s_13_spec. vm_compute. reflexivity. Defined.

Definition planb4_u4c3_pa_14 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 14%nat) (planb4_g1_denw 14%nat)
                   ((3 * 14 + 1)%nat) in
  map (fun j => nth ((3 * 14 - j)%nat) L 0%Q) (seq 0 ((3 * 14 + 1)%nat)).
Definition planb4_u4c3_pb_14 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 14%nat) (planb4_g1_denw 14%nat)
                   ((3 * 14 + 1)%nat) in
  map (fun j => nth ((3 * 14 - j)%nat) L 0%Q) (seq 0 ((3 * 14 + 1)%nat)).
Lemma planb4_u4c3_pa_14_spec : planb4_u4c3_pa_14 = planb4_g1_poleA 14%nat.
Proof. unfold planb4_u4c3_pa_14, planb4_g1_poleA. vm_compute. reflexivity. Defined.
Lemma planb4_u4c3_pb_14_spec : planb4_u4c3_pb_14 = planb4_g1_poleB 14%nat.
Proof. unfold planb4_u4c3_pb_14, planb4_g1_poleB. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_r_14 : Q :=
  zz_linform_r (planb4_g1_pq 14%nat) planb4_u4c3_pa_14 planb4_u4c3_pb_14 (3 * 14)%nat.
Lemma planb4_u4c3_r_14_spec : planb4_u4c3_r_14 = planb4_g1_r 14%nat.
Proof. unfold planb4_u4c3_r_14, planb4_g1_r. rewrite planb4_u4c3_pa_14_spec, planb4_u4c3_pb_14_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_s_14 : Q :=
  zz_linform_s planb4_u4c3_pa_14 planb4_u4c3_pb_14.
Lemma planb4_u4c3_s_14_spec : planb4_u4c3_s_14 = planb4_g1_s 14%nat.
Proof. unfold planb4_u4c3_s_14, planb4_g1_s. rewrite planb4_u4c3_pa_14_spec, planb4_u4c3_pb_14_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_a_14 : Z := Qnum (Qred (planb4_g1_norm 14%nat * planb4_u4c3_r_14)).
Lemma planb4_u4c3_a_14_spec : planb4_u4c3_a_14 = planb4_g1_A 14%nat.
Proof. unfold planb4_u4c3_a_14, planb4_g1_A, planb4_g1_aq. rewrite planb4_u4c3_r_14_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_b_14 : Z := Qnum (Qred (planb4_g1_norm 14%nat * planb4_u4c3_s_14)).
Lemma planb4_u4c3_b_14_spec : planb4_u4c3_b_14 = planb4_g1_B 14%nat.
Proof. unfold planb4_u4c3_b_14, planb4_g1_B, planb4_g1_bq. rewrite planb4_u4c3_s_14_spec. vm_compute. reflexivity. Defined.

Definition planb4_u4c3_pa_15 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 15%nat) (planb4_g1_denw 15%nat)
                   ((3 * 15 + 1)%nat) in
  map (fun j => nth ((3 * 15 - j)%nat) L 0%Q) (seq 0 ((3 * 15 + 1)%nat)).
Definition planb4_u4c3_pb_15 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 15%nat) (planb4_g1_denw 15%nat)
                   ((3 * 15 + 1)%nat) in
  map (fun j => nth ((3 * 15 - j)%nat) L 0%Q) (seq 0 ((3 * 15 + 1)%nat)).
Lemma planb4_u4c3_pa_15_spec : planb4_u4c3_pa_15 = planb4_g1_poleA 15%nat.
Proof. unfold planb4_u4c3_pa_15, planb4_g1_poleA. vm_compute. reflexivity. Defined.
Lemma planb4_u4c3_pb_15_spec : planb4_u4c3_pb_15 = planb4_g1_poleB 15%nat.
Proof. unfold planb4_u4c3_pb_15, planb4_g1_poleB. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_r_15 : Q :=
  zz_linform_r (planb4_g1_pq 15%nat) planb4_u4c3_pa_15 planb4_u4c3_pb_15 (3 * 15)%nat.
Lemma planb4_u4c3_r_15_spec : planb4_u4c3_r_15 = planb4_g1_r 15%nat.
Proof. unfold planb4_u4c3_r_15, planb4_g1_r. rewrite planb4_u4c3_pa_15_spec, planb4_u4c3_pb_15_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_s_15 : Q :=
  zz_linform_s planb4_u4c3_pa_15 planb4_u4c3_pb_15.
Lemma planb4_u4c3_s_15_spec : planb4_u4c3_s_15 = planb4_g1_s 15%nat.
Proof. unfold planb4_u4c3_s_15, planb4_g1_s. rewrite planb4_u4c3_pa_15_spec, planb4_u4c3_pb_15_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_a_15 : Z := Qnum (Qred (planb4_g1_norm 15%nat * planb4_u4c3_r_15)).
Lemma planb4_u4c3_a_15_spec : planb4_u4c3_a_15 = planb4_g1_A 15%nat.
Proof. unfold planb4_u4c3_a_15, planb4_g1_A, planb4_g1_aq. rewrite planb4_u4c3_r_15_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_b_15 : Z := Qnum (Qred (planb4_g1_norm 15%nat * planb4_u4c3_s_15)).
Lemma planb4_u4c3_b_15_spec : planb4_u4c3_b_15 = planb4_g1_B 15%nat.
Proof. unfold planb4_u4c3_b_15, planb4_g1_B, planb4_g1_bq. rewrite planb4_u4c3_s_15_spec. vm_compute. reflexivity. Defined.

Definition planb4_u4c3_pa_16 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 16%nat) (planb4_g1_denw 16%nat)
                   ((3 * 16 + 1)%nat) in
  map (fun j => nth ((3 * 16 - j)%nat) L 0%Q) (seq 0 ((3 * 16 + 1)%nat)).
Definition planb4_u4c3_pb_16 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 16%nat) (planb4_g1_denw 16%nat)
                   ((3 * 16 + 1)%nat) in
  map (fun j => nth ((3 * 16 - j)%nat) L 0%Q) (seq 0 ((3 * 16 + 1)%nat)).
Lemma planb4_u4c3_pa_16_spec : planb4_u4c3_pa_16 = planb4_g1_poleA 16%nat.
Proof. unfold planb4_u4c3_pa_16, planb4_g1_poleA. vm_compute. reflexivity. Defined.
Lemma planb4_u4c3_pb_16_spec : planb4_u4c3_pb_16 = planb4_g1_poleB 16%nat.
Proof. unfold planb4_u4c3_pb_16, planb4_g1_poleB. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_r_16 : Q :=
  zz_linform_r (planb4_g1_pq 16%nat) planb4_u4c3_pa_16 planb4_u4c3_pb_16 (3 * 16)%nat.
Lemma planb4_u4c3_r_16_spec : planb4_u4c3_r_16 = planb4_g1_r 16%nat.
Proof. unfold planb4_u4c3_r_16, planb4_g1_r. rewrite planb4_u4c3_pa_16_spec, planb4_u4c3_pb_16_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_s_16 : Q :=
  zz_linform_s planb4_u4c3_pa_16 planb4_u4c3_pb_16.
Lemma planb4_u4c3_s_16_spec : planb4_u4c3_s_16 = planb4_g1_s 16%nat.
Proof. unfold planb4_u4c3_s_16, planb4_g1_s. rewrite planb4_u4c3_pa_16_spec, planb4_u4c3_pb_16_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_a_16 : Z := Qnum (Qred (planb4_g1_norm 16%nat * planb4_u4c3_r_16)).
Lemma planb4_u4c3_a_16_spec : planb4_u4c3_a_16 = planb4_g1_A 16%nat.
Proof. unfold planb4_u4c3_a_16, planb4_g1_A, planb4_g1_aq. rewrite planb4_u4c3_r_16_spec. vm_compute. reflexivity. Defined.
Definition planb4_u4c3_b_16 : Z := Qnum (Qred (planb4_g1_norm 16%nat * planb4_u4c3_s_16)).
Lemma planb4_u4c3_b_16_spec : planb4_u4c3_b_16 = planb4_g1_B 16%nat.
Proof. unfold planb4_u4c3_b_16, planb4_g1_B, planb4_g1_bq. rewrite planb4_u4c3_s_16_spec. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 1. Pointwise pins: A/B table agreement, pole symmetry.  *)

Example planb4_u4c3_A_pt_12 : zzId (Z.eqb (planb4_g1_A 12%nat) (planb3_g1_A 12%nat)) true.
Proof. rewrite <- planb4_u4c3_a_12_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_B_pt_12 : zzId (Z.eqb (planb4_g1_B 12%nat) (planb3_g1_B 12%nat)) true.
Proof. rewrite <- planb4_u4c3_b_12_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_sym_pt_12 : zzId (zz_lqeqb (planb4_g1_poleA 12%nat) (planb4_g1_poleB 12%nat)) true.
Proof. rewrite <- planb4_u4c3_pa_12_spec, <- planb4_u4c3_pb_12_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_A_pt_13 : zzId (Z.eqb (planb4_g1_A 13%nat) (planb3_g1_A 13%nat)) true.
Proof. rewrite <- planb4_u4c3_a_13_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_B_pt_13 : zzId (Z.eqb (planb4_g1_B 13%nat) (planb3_g1_B 13%nat)) true.
Proof. rewrite <- planb4_u4c3_b_13_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_sym_pt_13 : zzId (zz_lqeqb (planb4_g1_poleA 13%nat) (planb4_g1_poleB 13%nat)) true.
Proof. rewrite <- planb4_u4c3_pa_13_spec, <- planb4_u4c3_pb_13_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_A_pt_14 : zzId (Z.eqb (planb4_g1_A 14%nat) (planb3_g1_A 14%nat)) true.
Proof. rewrite <- planb4_u4c3_a_14_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_B_pt_14 : zzId (Z.eqb (planb4_g1_B 14%nat) (planb3_g1_B 14%nat)) true.
Proof. rewrite <- planb4_u4c3_b_14_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_sym_pt_14 : zzId (zz_lqeqb (planb4_g1_poleA 14%nat) (planb4_g1_poleB 14%nat)) true.
Proof. rewrite <- planb4_u4c3_pa_14_spec, <- planb4_u4c3_pb_14_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_A_pt_15 : zzId (Z.eqb (planb4_g1_A 15%nat) (planb3_g1_A 15%nat)) true.
Proof. rewrite <- planb4_u4c3_a_15_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_B_pt_15 : zzId (Z.eqb (planb4_g1_B 15%nat) (planb3_g1_B 15%nat)) true.
Proof. rewrite <- planb4_u4c3_b_15_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_sym_pt_15 : zzId (zz_lqeqb (planb4_g1_poleA 15%nat) (planb4_g1_poleB 15%nat)) true.
Proof. rewrite <- planb4_u4c3_pa_15_spec, <- planb4_u4c3_pb_15_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_A_pt_16 : zzId (Z.eqb (planb4_g1_A 16%nat) (planb3_g1_A 16%nat)) true.
Proof. rewrite <- planb4_u4c3_a_16_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_B_pt_16 : zzId (Z.eqb (planb4_g1_B 16%nat) (planb3_g1_B 16%nat)) true.
Proof. rewrite <- planb4_u4c3_b_16_spec. vm_compute. apply zzIdR. Defined.
Example planb4_u4c3_sym_pt_16 : zzId (zz_lqeqb (planb4_g1_poleA 16%nat) (planb4_g1_poleB 16%nat)) true.
Proof. rewrite <- planb4_u4c3_pa_16_spec, <- planb4_u4c3_pb_16_spec. vm_compute. apply zzIdR. Defined.

(* Section 2. Range lemmas over 12 <= n <= 16: case analysis over    *)
(* the decidable nat equality, the boundary tail by lia.             *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2b : forall n : nat,
  NatLe 12%nat n -> NatLe n 16%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof. intros n Hlo Hhi.
  destruct (Nat.eq_dec n 12%nat) as [E12|Hne12].
  { subst n. apply planb4_u4c3_A_pt_12. }
  destruct (Nat.eq_dec n 13%nat) as [E13|Hne13].
  { subst n. apply planb4_u4c3_A_pt_13. }
  destruct (Nat.eq_dec n 14%nat) as [E14|Hne14].
  { subst n. apply planb4_u4c3_A_pt_14. }
  destruct (Nat.eq_dec n 15%nat) as [E15|Hne15].
  { subst n. apply planb4_u4c3_A_pt_15. }
  destruct (Nat.eq_dec n 16%nat) as [E16|Hne16].
  { subst n. apply planb4_u4c3_A_pt_16. }
  exfalso.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  lia.
Defined.

Lemma planb4_u4c3_B_rng_s2b : forall n : nat,
  NatLe 12%nat n -> NatLe n 16%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof. intros n Hlo Hhi.
  destruct (Nat.eq_dec n 12%nat) as [E12|Hne12].
  { subst n. apply planb4_u4c3_B_pt_12. }
  destruct (Nat.eq_dec n 13%nat) as [E13|Hne13].
  { subst n. apply planb4_u4c3_B_pt_13. }
  destruct (Nat.eq_dec n 14%nat) as [E14|Hne14].
  { subst n. apply planb4_u4c3_B_pt_14. }
  destruct (Nat.eq_dec n 15%nat) as [E15|Hne15].
  { subst n. apply planb4_u4c3_B_pt_15. }
  destruct (Nat.eq_dec n 16%nat) as [E16|Hne16].
  { subst n. apply planb4_u4c3_B_pt_16. }
  exfalso.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  lia.
Defined.

Lemma planb4_u4c3_sym_rng_s2b : forall n : nat,
  NatLe 12%nat n -> NatLe n 16%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof. intros n Hlo Hhi.
  destruct (Nat.eq_dec n 12%nat) as [E12|Hne12].
  { subst n. apply planb4_u4c3_sym_pt_12. }
  destruct (Nat.eq_dec n 13%nat) as [E13|Hne13].
  { subst n. apply planb4_u4c3_sym_pt_13. }
  destruct (Nat.eq_dec n 14%nat) as [E14|Hne14].
  { subst n. apply planb4_u4c3_sym_pt_14. }
  destruct (Nat.eq_dec n 15%nat) as [E15|Hne15].
  { subst n. apply planb4_u4c3_sym_pt_15. }
  destruct (Nat.eq_dec n 16%nat) as [E16|Hne16].
  { subst n. apply planb4_u4c3_sym_pt_16. }
  exfalso.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  lia.
Defined.

(* ============================================================ *)
(* Section 3. Assumption audit.                                      *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_12.
Print Assumptions planb4_u4c3_A_pt_13.
Print Assumptions planb4_u4c3_A_pt_14.
Print Assumptions planb4_u4c3_A_pt_15.
Print Assumptions planb4_u4c3_A_pt_16.
Print Assumptions planb4_u4c3_B_pt_12.
Print Assumptions planb4_u4c3_B_pt_13.
Print Assumptions planb4_u4c3_B_pt_14.
Print Assumptions planb4_u4c3_B_pt_15.
Print Assumptions planb4_u4c3_B_pt_16.
Print Assumptions planb4_u4c3_sym_pt_12.
Print Assumptions planb4_u4c3_sym_pt_13.
Print Assumptions planb4_u4c3_sym_pt_14.
Print Assumptions planb4_u4c3_sym_pt_15.
Print Assumptions planb4_u4c3_sym_pt_16.
Print Assumptions planb4_u4c3_A_rng_s2b.
Print Assumptions planb4_u4c3_B_rng_s2b.
Print Assumptions planb4_u4c3_sym_rng_s2b.
