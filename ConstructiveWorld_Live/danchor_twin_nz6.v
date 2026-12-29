(* Mission. danchor_twin_nz6 module (Zeng-side pi-normality return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: S01_BaseRing
     S02_CauchyComplete planb1_hcage_zerotouch_prescription planb3_g1_calib
     planb4_g1_ab_def planb4_g1_calibwin_b1..b6 zzm1_gauss.
   References. pi-normality return packs of batch SETCI-RSI-MINT2-PI-ZENG.
   Constructivity. admission-free and postulate-free; statements carried on
     Set-compatible faces; no conditional carriers in this module.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission. The SL4 dodge determinant on the ab_def total carrier is named   *)
(*            as planb4_sl4_delta (Z-carried); this twin leaf discharges the *)
(*            table-domain nonzero anchor n = 6 (plain Z arithmetic closes  *)
(*            the goal, and the ab_def Qred chains are never evaluated); the *)
(*            frozen-channel mirror planb4_sl4_delta_fz, the generic        *)
(*            transport bridges of Section 2, and the determinant           *)
(*            congruence are defined alongside; no vacuity face is claimed  *)
(*            in this module.                                               *)
(* Dependencies. planb1_hcage_zerotouch_prescription; planb3_g1_calib;       *)
(*            planb4_g1_ab_def; planb4_g1_calibwin_b1..b6; zzm1_gauss        *)
(*            (zzId); S01_BaseRing (Id, required without Import);            *)
(*            S02_CauchyComplete (QeqT); Stdlib QArith/ZArith/Arith/Lia.     *)
(* References. statement inventory: nine named faces; precedent modules      *)
(*            S01_BaseRing, zzm1_gauss, NsepBudgetVerify (head and tail      *)
(*            audit form).                                                   *)
(* Constructivity. The anchor theorem, the equation-to-Id bridges, and the   *)
(*            congruence lemma conclude on the Set-carried S01_BaseRing.Id   *)
(*            face over the decidable Z.eqb comparator; zzid_eq and injZ_eq  *)
(*            state Prop equalities consumed only inside downstream          *)
(*            definition and proof bodies. Zero axioms, zero admits. The     *)
(*            Section 2 bridges move equalities between the Prop and Id      *)
(*            faces; kernel substitution only. Proofs close Defined; no Qed. *)
(* Build. cpu_guard-wrapped r237_fastcheck; gate4, CJK scan, and magic       *)
(*            probe on the same file.                                        *)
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
(* Section 1. The dodge determinant on the total carrier and its *)
(* frozen-channel mirror.                                        *)
(* ============================================================ *)

Definition planb4_sl4_delta (n : nat) : Z :=
  (planb4_g1_A n * planb4_g1_B (S n)
   - planb4_g1_A (S n) * planb4_g1_B n)%Z.

Definition planb4_sl4_delta_fz (n : nat) : Z :=
  (planb3_g1_A n * planb3_g1_B (S n)
   - planb3_g1_A (S n) * planb3_g1_B n)%Z.

(* ============================================================ *)
(* Section 2. Generic proof bridges between the Prop equation   *)
(* and the Set-carried Id face; the kernel substitutes them.    *)
(* ============================================================ *)

(* Prop equation to the Set identity. *)
Definition planb4_sl4_eq_id {A : Set} {x y : A} (H : x = y) : S01_BaseRing.Id x y :=
  eq_rect x (fun z => S01_BaseRing.Id x z) S01_BaseRing.id_refl y H.

(* J elimination for the zzId carrier, to the Prop equation. *)
Definition planb4_sl4_zzid_eq {A : Set} {x y : A} (H : zzId x y) : x = y :=
  match H as H0 in zzId _ b return (x = b) with
  | zzIdR => eq_refl
  end.

(* Boolean-equality bridge: zzId (Z.eqb x y) true transports to S01_BaseRing.Id x y. *)
Definition planb4_sl4_bite_id : forall x y : Z,
    zzId (Z.eqb x y) true -> S01_BaseRing.Id x y :=
  fun x y H => planb4_sl4_eq_id (proj1 (Z.eqb_eq x y) (planb4_sl4_zzid_eq H)).

(* inject_Z injectivity at the Z level. *)
Lemma planb4_sl4_injZ_eq : forall x y : Z, inject_Z x == inject_Z y -> x = y.
Proof. intros x y H. unfold Qeq in H. cbn [inject_Z Qnum Qden] in H. lia. Defined.

(* Rational-equality bridge: QeqT (inject_Z x) (inject_Z y) transports to S01_BaseRing.Id x y. *)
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

(* Twin leaf for the n = 6 anchor: head, nz_6 statement, and Print
   Assumptions tail carried verbatim from the source pack; the proof
   closes by tactic vm_compute on the determinant equation, then lia. *)

Theorem planb4_sl4_delta_nz_6 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 6) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 6) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Print Assumptions planb4_sl4_delta.
Print Assumptions planb4_sl4_delta_fz.
Print Assumptions planb4_sl4_eq_id.
Print Assumptions planb4_sl4_zzid_eq.
Print Assumptions planb4_sl4_bite_id.
Print Assumptions planb4_sl4_injZ_eq.
Print Assumptions planb4_sl4_qeqt_id.
Print Assumptions planb4_sl4_delta_cong.
Print Assumptions planb4_sl4_delta_nz_6.
