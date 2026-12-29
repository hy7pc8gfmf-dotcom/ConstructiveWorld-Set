(* Mission. danchor_leaf_L1 module (Zeng-side pi-normality return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: S01_BaseRing S02_CauchyComplete
   planb1_hcage_zerotouch_prescription planb3_g1_calib planb4_g1_ab_def
   planb4_g1_calibwin_b1 planb4_g1_calibwin_b2 planb4_g1_calibwin_b3
   planb4_g1_calibwin_b4 planb4_g1_calibwin_b5 planb4_g1_calibwin_b6
   zzm1_gauss.
   References. pi-normality return packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-danchor delivery directory of the Zeng-side pi-normality return batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* danchor_leaf_L1.v  (axiom-free twin leaf, route-2 aux casting,            *)
(* SETCI-RSI-RED32-004, danchor series).                                     *)
(* Source face: planb4_sl4_delta_anchor.v lines 28-106 verbatim (head band)  *)
(* plus lines 108-204 verbatim (Section 3 header and the fast band           *)
(* planb4_sl4_delta_nz_1..nz_5). Origin md5 70f6f6808c3ee89774b58d883ad2f1b0 *)
(* (byte-identical to the LIVE original; LIVE file untouched).               *)
(* This leaf is a NEW file with a NEW module name in the twin domain. The    *)
(* five nz proofs use the cong transport into the frozen table channel       *)
(* planb4_sl4_delta_fz; the sink band    *)
(* nz_6..12 is NOT restated here. *)
(* Print Assumptions tail audits the 13 faces this leaf carries. Zero axioms, zero admits;  *)
(* proofs close Defined; no Qed (source discipline conserved).               *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.
Require Import planb4_g1_calibwin_b1.
Require Import planb4_g1_calibwin_b2.
Require Import planb4_g1_calibwin_b3.
Require Import planb4_g1_calibwin_b4.
Require Import planb4_g1_calibwin_b5.
Require Import planb4_g1_calibwin_b6.
Require Import zzm1_gauss.
Require S01_BaseRing.
Require Import S02_CauchyComplete.

Local Open Scope nat_scope.

(* ============================================================ *)
(* Section 1. The delta determinant on the total carrier and its *)
(* frozen-channel mirror.                                        *)
(* ============================================================ *)

Definition planb4_sl4_delta (n : nat) : Z :=
  (planb4_g1_A n * planb4_g1_B (S n)
   - planb4_g1_A (S n) * planb4_g1_B n)%Z.

Definition planb4_sl4_delta_fz (n : nat) : Z :=
  (planb3_g1_A n * planb3_g1_B (S n)
   - planb3_g1_A (S n) * planb3_g1_B n)%Z.

(* ============================================================ *)
(* Section 2. Generic proof bridges (Set premise, Id conclusion; *)
(* the kernel substitutes them without evaluating any bite).     *)
(* ============================================================ *)

(* Prop equation to the Set identity. *)
Definition planb4_sl4_eq_id {A : Set} {x y : A} (H : x = y) : S01_BaseRing.Id x y :=
  eq_rect x (fun z => S01_BaseRing.Id x z) S01_BaseRing.id_refl y H.

(* Conditional J elimination for the zzId carrier, to the Prop equation. *)
Definition planb4_sl4_zzid_eq {A : Set} {x y : A} (H : zzId x y) : x = y :=
  match H as H0 in zzId _ b return (x = b) with
  | zzIdR => eq_refl
  end.

(* Bite bridge for the zzId-eqb bite faces (n = 13..24, 31..40). *)
Definition planb4_sl4_bite_id : forall x y : Z,
    zzId (Z.eqb x y) true -> S01_BaseRing.Id x y :=
  fun x y H => planb4_sl4_eq_id (proj1 (Z.eqb_eq x y) (planb4_sl4_zzid_eq H)).

(* inject_Z injectivity at the Z level; conditional, stated in Prop. *)
Lemma planb4_sl4_injZ_eq : forall x y : Z, inject_Z x == inject_Z y -> x = y.
Proof. intros x y H. unfold Qeq in H. cbn [inject_Z Qnum Qden] in H. lia. Defined.

(* Bite bridge for the QeqT inject_Z bite faces (n = 25..30). *)
Definition planb4_sl4_qeqt_id : forall x y : Z,
    QeqT (inject_Z x) (inject_Z y) -> S01_BaseRing.Id x y :=
  fun x y H => planb4_sl4_eq_id (planb4_sl4_injZ_eq x y (qeqT_imp_qeq (inject_Z x) (inject_Z y) H)).

(* Determinant congruence: transport each of the four channel    *)
(* positions independently onto any target Z values.             *)
Lemma planb4_sl4_delta_cong : forall (k : nat) (a1 b1 a2 b2 : Z),
    S01_BaseRing.Id (Qnum (planb4_abqA k)) a1 ->
    S01_BaseRing.Id (Qnum (planb4_abqB (S k))) b1 ->
    S01_BaseRing.Id (Qnum (planb4_abqA (S k))) a2 ->
    S01_BaseRing.Id (Qnum (planb4_abqB k)) b2 ->
    S01_BaseRing.Id (planb4_sl4_delta k) (a1 * b1 - a2 * b2)%Z.
Proof.
  intros k a1 b1 a2 b2 HA HB HAS HBS.
  change (planb4_g1_A k) with (Qnum (planb4_abqA k)).
  change (planb4_g1_B (S k)) with (Qnum (planb4_abqB (S k))).
  change (planb4_g1_A (S k)) with (Qnum (planb4_abqA (S k))).
  change (planb4_g1_B k) with (Qnum (planb4_abqB k)).
  change (planb4_sl4_delta k)
    with ((Qnum (planb4_abqA k) * Qnum (planb4_abqB (S k))
           - Qnum (planb4_abqA (S k)) * Qnum (planb4_abqB k))%Z).
  apply (S01_BaseRing.id_cong2 (fun a b : Z => (a - b)%Z)).
  - apply (S01_BaseRing.id_cong2 (fun a b : Z => (a * b)%Z)); assumption.
  - apply (S01_BaseRing.id_cong2 (fun a b : Z => (a * b)%Z)); assumption.
Defined.
(* ============================================================ *)
(* Section 3. Table-domain nonzero anchors, n = 1..39.           *)
(* ============================================================ *)
Theorem planb4_sl4_delta_nz_1 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 1) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 1
                 (planb3_g1_A 1)
                 (planb3_g1_B 2)
                 (planb3_g1_A 2)
                 (planb3_g1_B 1)
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_1))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_2))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_2))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_1))
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 1) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_2 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 2) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 2
                 (planb3_g1_A 2)
                 (planb3_g1_B 3)
                 (planb3_g1_A 3)
                 (planb3_g1_B 2)
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_2))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_3))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_3))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_2))
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 2) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_3 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 3) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 3
                 (planb3_g1_A 3)
                 (planb3_g1_B 4)
                 (planb3_g1_A 4)
                 (planb3_g1_B 3)
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_3))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_4))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_4))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_3))
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 3) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_4 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 4) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 4
                 (planb3_g1_A 4)
                 (planb3_g1_B 5)
                 (planb3_g1_A 5)
                 (planb3_g1_B 4)
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_4))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_5))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_5))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_4))
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 4) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_5 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 5) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 5
                 (planb3_g1_A 5)
                 (planb3_g1_B 6)
                 (planb3_g1_A 6)
                 (planb3_g1_B 5)
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_5))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_6))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_6))
                 (planb4_sl4_eq_id (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_5))
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 5) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.
(* ============================================================ *)
(* Leaf tail. Assumption audit (one line per face in this leaf). *)
(* ============================================================ *)
Print Assumptions planb4_sl4_delta.
Print Assumptions planb4_sl4_delta_fz.
Print Assumptions planb4_sl4_eq_id.
Print Assumptions planb4_sl4_zzid_eq.
Print Assumptions planb4_sl4_bite_id.
Print Assumptions planb4_sl4_injZ_eq.
Print Assumptions planb4_sl4_qeqt_id.
Print Assumptions planb4_sl4_delta_cong.
Print Assumptions planb4_sl4_delta_nz_1.
Print Assumptions planb4_sl4_delta_nz_2.
Print Assumptions planb4_sl4_delta_nz_3.
Print Assumptions planb4_sl4_delta_nz_4.
Print Assumptions planb4_sl4_delta_nz_5.
