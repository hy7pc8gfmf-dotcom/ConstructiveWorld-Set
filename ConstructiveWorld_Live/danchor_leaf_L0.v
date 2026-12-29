(* Mission. danchor_leaf_L0 module (Zeng-side pi-normality batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: S01_BaseRing S02_CauchyComplete
     planb1_hcage_zerotouch_prescription planb3_g1_calib planb4_g1_ab_def
     planb4_g1_calibwin_b1 planb4_g1_calibwin_b2 planb4_g1_calibwin_b3 planb4_g1_calibwin_b4
     planb4_g1_calibwin_b5 planb4_g1_calibwin_b6 zzm1_gauss.
   References. pi-norm formalization packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-danchor pack archive of that batch in the Zeng-side
     transfer root (archive name carries its delivery date).
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* danchor_leaf_L0.v  (newly authored twin leaf, SETCI-RSI-RED32-004         *)
(* danchor batch).                                                           *)
(* Source face: planb4_sl4_delta_anchor.v lines 28-106 verbatim (head band:  *)
(* Require block, planb4_sl4_delta/planb4_sl4_delta_fz, five generic         *)
(* bridges, planb4_sl4_delta_cong). Origin md5 70f6f6808c3ee89774b58d883ad2f *)
(* 1b0 (byte-identical to the LIVE original; LIVE file untouched).           *)
(* This leaf is a NEW file with a NEW module name in the twin domain; it     *)
(* restates no nz theorem. Print Assumptions tail audits the 8 faces here.   *)
(* Zero axioms, zero admits; proofs close Defined; no Qed (source            *)
(* discipline conserved).                                                    *)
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
(* the kernel substitutes them without evaluating their bodies). *)
(* ============================================================ *)

(* Prop equation to the Set identity. *)
Definition planb4_sl4_eq_id {A : Set} {x y : A} (H : x = y) : S01_BaseRing.Id x y :=
  eq_rect x (fun z => S01_BaseRing.Id x z) S01_BaseRing.id_refl y H.

(* J elimination for the zzId carrier, to the Prop equation. *)
Definition planb4_sl4_zzid_eq {A : Set} {x y : A} (H : zzId x y) : x = y :=
  match H as H0 in zzId _ b return (x = b) with
  | zzIdR => eq_refl
  end.

(* Equality bridge for the zzId-eqb faces (n = 13..24, 31..40). *)
Definition planb4_sl4_bite_id : forall x y : Z,
    zzId (Z.eqb x y) true -> S01_BaseRing.Id x y :=
  fun x y H => planb4_sl4_eq_id (proj1 (Z.eqb_eq x y) (planb4_sl4_zzid_eq H)).

(* inject_Z injectivity at the Z level. *)
Lemma planb4_sl4_injZ_eq : forall x y : Z, inject_Z x == inject_Z y -> x = y.
Proof. intros x y H. unfold Qeq in H. cbn [inject_Z Qnum Qden] in H. lia. Defined.

(* Equality bridge for the QeqT inject_Z faces (n = 25..30). *)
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
