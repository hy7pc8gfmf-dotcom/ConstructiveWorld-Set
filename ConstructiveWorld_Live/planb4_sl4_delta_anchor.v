(* ========================================================================= *)
(* Mission. The SL4 dodge determinant on the ab_def total carrier is named   *)
(*            as planb4_sl4_delta (Z-carried); the table-domain nonzero      *)
(*            anchors n = 1..39 are discharged by transport into the frozen  *)
(*            calibration channels (plain Z arithmetic closes each pin and   *)
(*            the ab_def Qred chains are never evaluated); the window-slot   *)
(*            twins and the domain-exit index lemma land alongside, and the  *)
(*            frozen-carrier vacuity face is a born definition, honestly     *)
(*            unproven, not claimed.                                         *)
(* Dependencies. planb1_hcage_zerotouch_prescription; planb3_g1_calib;       *)
(*            planb4_g1_ab_def; planb4_g1_calibwin_b1..b6; zzm1_gauss        *)
(*            (zzId); S01_BaseRing (Id/NatLe, required without Import);      *)
(*            S02_CauchyComplete (QeqT); Stdlib QArith/ZArith/Arith/Lia.     *)
(* References. Main-side source face (44-name statement inventory            *)
(*            conserved); landed precedents S01_BaseRing, zzm1_gauss,        *)
(*            NsepBudgetVerify (head and tail audit form).                   *)
(* Constructivity. All statement faces Set-carried on S01_BaseRing.Id over   *)
(*            the decidable Z.eqb comparator; NatLe premises on the twin     *)
(*            and vacuity faces. Zero axioms, zero admits, zero Prop         *)
(*            statements. Six named generic bridges carry Prop conclusions   *)
(*            after a Set premise, consumed inside proof bodies only; the    *)
(*            kernel substitutes them without evaluating bites. All proofs   *)
(*            close Defined; no Qed.                                        *)
(* Build. cpu_guard-wrapped r237_fastcheck here; gate4, CJK scan, and        *)
(*            magic probe on the same sandbox file.                          *)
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
(* Section 2. Generic proof bridges (Set premise, Id conclusion; *)
(* the kernel substitutes them without evaluating any bite).     *)
(* ============================================================ *)

(* Prop equation to the Set identity. *)
Definition planb4_sl4_eq_id {A : Set} {x y : A} (H : x = y) : S01_BaseRing.Id x y :=
  eq_rect x (fun z => S01_BaseRing.Id x z) S01_BaseRing.id_refl y H.

(* J elimination for the zzId carrier, to the Prop equation. *)
Definition planb4_sl4_zzid_eq {A : Set} {x y : A} (H : zzId x y) : x = y :=
  match H as H0 in zzId _ b return (x = b) with
  | zzIdR => eq_refl
  end.

(* Bite bridge for the zzId-eqb bite faces (n = 13..24, 31..40). *)
Definition planb4_sl4_bite_id : forall x y : Z,
    zzId (Z.eqb x y) true -> S01_BaseRing.Id x y :=
  fun x y H => planb4_sl4_eq_id (proj1 (Z.eqb_eq x y) (planb4_sl4_zzid_eq H)).

(* inject_Z injectivity at the Z level. *)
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

Theorem planb4_sl4_delta_nz_6 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 6) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 6) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_7 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 7) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 7) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_8 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 8) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 8) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_9 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 9) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 9) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_10 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 10) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 10) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_11 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 11) 0) false.
Proof.
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta 11) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_12 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 12) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 12
                 (Qnum (planb4_abqA 12))
                 (planb3_g1_B 13)
                 (planb3_g1_A 13)
                 (Qnum (planb4_abqB 12))
                 S01_BaseRing.id_refl
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_13)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_13)
                 S01_BaseRing.id_refl
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (Qnum (planb4_abqA 12) * planb3_g1_B 13 - planb3_g1_A 13 * Qnum (planb4_abqB 12)) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_13 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 13) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 13
                 (planb3_g1_A 13)
                 (planb3_g1_B 14)
                 (planb3_g1_A 14)
                 (planb3_g1_B 13)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_13)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_14)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_14)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_13)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 13) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_14 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 14) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 14
                 (planb3_g1_A 14)
                 (planb3_g1_B 15)
                 (planb3_g1_A 15)
                 (planb3_g1_B 14)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_14)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_15)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_15)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_14)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 14) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_15 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 15) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 15
                 (planb3_g1_A 15)
                 (planb3_g1_B 16)
                 (planb3_g1_A 16)
                 (planb3_g1_B 15)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_15)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_16)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_16)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_15)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 15) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_16 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 16) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 16
                 (planb3_g1_A 16)
                 (planb3_g1_B 17)
                 (planb3_g1_A 17)
                 (planb3_g1_B 16)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_16)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_17)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_17)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_16)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 16) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_17 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 17) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 17
                 (planb3_g1_A 17)
                 (planb3_g1_B 18)
                 (planb3_g1_A 18)
                 (planb3_g1_B 17)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_17)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_18)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_18)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_17)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 17) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_18 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 18) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 18
                 (planb3_g1_A 18)
                 (planb3_g1_B 19)
                 (planb3_g1_A 19)
                 (planb3_g1_B 18)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_18)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_19)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_19)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_18)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 18) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_19 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 19) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 19
                 (planb3_g1_A 19)
                 (planb3_g1_B 20)
                 (planb3_g1_A 20)
                 (planb3_g1_B 19)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_19)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_20)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_20)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_19)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 19) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_20 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 20) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 20
                 (planb3_g1_A 20)
                 (planb3_g1_B 21)
                 (planb3_g1_A 21)
                 (planb3_g1_B 20)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_20)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_21)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_21)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_20)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 20) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_21 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 21) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 21
                 (planb3_g1_A 21)
                 (planb3_g1_B 22)
                 (planb3_g1_A 22)
                 (planb3_g1_B 21)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_21)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_22)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_22)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_21)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 21) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_22 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 22) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 22
                 (planb3_g1_A 22)
                 (planb3_g1_B 23)
                 (planb3_g1_A 23)
                 (planb3_g1_B 22)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_22)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_23)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_23)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_22)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 22) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_23 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 23) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 23
                 (planb3_g1_A 23)
                 (planb3_g1_B 24)
                 (planb3_g1_A 24)
                 (planb3_g1_B 23)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_23)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_24)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_24)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_23)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 23) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_24 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 24) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 24
                 (planb3_g1_A 24)
                 (planb3_g1_B 25)
                 (planb3_g1_A 25)
                 (planb3_g1_B 24)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_24)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_25)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_25)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_24)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 24) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_25 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 25) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 25
                 (planb3_g1_A 25)
                 (planb3_g1_B 26)
                 (planb3_g1_A 26)
                 (planb3_g1_B 25)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_25)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_26)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_26)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_25)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 25) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_26 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 26) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 26
                 (planb3_g1_A 26)
                 (planb3_g1_B 27)
                 (planb3_g1_A 27)
                 (planb3_g1_B 26)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_26)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_27)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_27)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_26)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 26) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_27 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 27) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 27
                 (planb3_g1_A 27)
                 (planb3_g1_B 28)
                 (planb3_g1_A 28)
                 (planb3_g1_B 27)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_27)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_28)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_28)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_27)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 27) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_28 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 28) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 28
                 (planb3_g1_A 28)
                 (planb3_g1_B 29)
                 (planb3_g1_A 29)
                 (planb3_g1_B 28)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_28)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_29)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_29)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_28)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 28) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_29 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 29) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 29
                 (planb3_g1_A 29)
                 (planb3_g1_B 30)
                 (planb3_g1_A 30)
                 (planb3_g1_B 29)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_29)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_30)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_30)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_29)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 29) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_30 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 30) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 30
                 (planb3_g1_A 30)
                 (planb3_g1_B 31)
                 (planb3_g1_A 31)
                 (planb3_g1_B 30)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Acal_30)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_31)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_31)
                 (planb4_sl4_qeqt_id _ _ planb4_ab_Bcal_30)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 30) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_31 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 31) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 31
                 (planb3_g1_A 31)
                 (planb3_g1_B 32)
                 (planb3_g1_A 32)
                 (planb3_g1_B 31)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_31)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_32)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_32)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_31)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 31) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_32 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 32) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 32
                 (planb3_g1_A 32)
                 (planb3_g1_B 33)
                 (planb3_g1_A 33)
                 (planb3_g1_B 32)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_32)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_33)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_33)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_32)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 32) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_33 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 33) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 33
                 (planb3_g1_A 33)
                 (planb3_g1_B 34)
                 (planb3_g1_A 34)
                 (planb3_g1_B 33)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_33)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_34)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_34)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_33)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 33) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_34 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 34) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 34
                 (planb3_g1_A 34)
                 (planb3_g1_B 35)
                 (planb3_g1_A 35)
                 (planb3_g1_B 34)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_34)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_35)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_35)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_34)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 34) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_35 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 35) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 35
                 (planb3_g1_A 35)
                 (planb3_g1_B 36)
                 (planb3_g1_A 36)
                 (planb3_g1_B 35)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_35)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_36)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_36)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_35)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 35) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_36 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 36) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 36
                 (planb3_g1_A 36)
                 (planb3_g1_B 37)
                 (planb3_g1_A 37)
                 (planb3_g1_B 36)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_36)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_37)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_37)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_36)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 36) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_37 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 37) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 37
                 (planb3_g1_A 37)
                 (planb3_g1_B 38)
                 (planb3_g1_A 38)
                 (planb3_g1_B 37)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_37)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_38)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_38)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_37)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 37) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_38 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 38) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 38
                 (planb3_g1_A 38)
                 (planb3_g1_B 39)
                 (planb3_g1_A 39)
                 (planb3_g1_B 38)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_38)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_39)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_39)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_38)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 38) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.

Theorem planb4_sl4_delta_nz_39 : S01_BaseRing.Id (Z.eqb (planb4_sl4_delta 39) 0) false.
Proof.
  apply (S01_BaseRing.id_trans
           (S01_BaseRing.id_cong (fun t => Z.eqb t 0)
              (planb4_sl4_delta_cong 39
                 (planb3_g1_A 39)
                 (planb3_g1_B 40)
                 (planb3_g1_A 40)
                 (planb3_g1_B 39)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_39)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_40)
                 (planb4_sl4_bite_id _ _ planb4_ab_Acal_40)
                 (planb4_sl4_bite_id _ _ planb4_ab_Bcal_39)
              ))).
  apply (@planb4_sl4_eq_id bool _ _).
  destruct (Z.eqb (planb4_sl4_delta_fz 39) 0) eqn:E; [ | reflexivity ].
  exfalso. apply Z.eqb_eq in E. vm_compute in E. lia.
Defined.


(* ============================================================ *)
(* Section 4. Window-slot twins and the domain-exit index lemma. *)
(* ============================================================ *)

Definition planb4_sl4_window_slot_frozen (nlo : nat -> nat) : Set :=
  forall q : nat, S01_BaseRing.NatLe 1 q ->
    S01_BaseRing.Id (Z.eqb (planb3_g1_A (nlo q) * planb3_g1_B (S (nlo q))
                            - planb3_g1_A (S (nlo q)) * planb3_g1_B (nlo q)) 0) false.

Definition planb4_sl4_window_slot_abdef (nlo : nat -> nat) : Set :=
  forall q : nat, S01_BaseRing.NatLe 1 q ->
    S01_BaseRing.Id (Z.eqb (planb4_sl4_delta (nlo q)) 0) false.

(* The domain-exit bound: at q >= 2^79 the window index reaches the *)
(* table edge (planb_b_nlo steps div2(log2 q + 2), so 2^79 <= q     *)
(* forces log2 q >= 79 and div2(79 + 2) = 40).                      *)
Theorem planb4_sl4_nlo_ge_40 : forall q : nat,
    S01_BaseRing.NatLe (2 ^ 79) q -> S01_BaseRing.NatLe 40 (planb_b_nlo q).
Proof.
  intros q Hq.
  apply S01_BaseRing.NatLe_lift.
  apply S01_BaseRing.NatLe_drop in Hq.
  assert (H79 : Nat.log2 (2 ^ 79) = 79%nat) by (apply Nat.log2_pow2; lia).
  assert (Hl : (79 <= Nat.log2 q)%nat).
  { rewrite <- H79. apply Nat.log2_le_mono. exact Hq. }
  unfold planb_b_nlo.
  assert (Hd : (40 <= Nat.div2 (Nat.log2 q + 2))%nat).
  { apply (Nat.div2_le_mono 80 (Nat.log2 q + 2)). lia. }
  destruct (2 ^ (2 * Nat.div2 (Nat.log2 q + 2)) <? 2 * q)%nat; lia.
Defined.

(* The frozen-carrier vacuity face at q >= 2^79: the frozen window  *)
(* twin reads zero at the table edge. Born definition, honestly     *)
(* unproven here, not claimed.                                      *)
Definition planb4_sl4_frozen_delta_vacuity : Set :=
  forall q : nat, S01_BaseRing.NatLe (2 ^ 79) q ->
    S01_BaseRing.Id (Z.eqb (planb3_g1_A (planb_b_nlo q) * planb3_g1_B (S (planb_b_nlo q))
                            - planb3_g1_A (S (planb_b_nlo q)) * planb3_g1_B (planb_b_nlo q)) 0) true.

(* ============================================================ *)
(* Section 5. Assumption audit (tail, one line per face).         *)
(* ============================================================ *)
Print Assumptions planb4_sl4_delta.
Print Assumptions planb4_sl4_delta_fz.
Print Assumptions planb4_sl4_delta_nz_1.
Print Assumptions planb4_sl4_delta_nz_2.
Print Assumptions planb4_sl4_delta_nz_3.
Print Assumptions planb4_sl4_delta_nz_4.
Print Assumptions planb4_sl4_delta_nz_5.
Print Assumptions planb4_sl4_delta_nz_6.
Print Assumptions planb4_sl4_delta_nz_7.
Print Assumptions planb4_sl4_delta_nz_8.
Print Assumptions planb4_sl4_delta_nz_9.
Print Assumptions planb4_sl4_delta_nz_10.
Print Assumptions planb4_sl4_delta_nz_11.
Print Assumptions planb4_sl4_delta_nz_12.
Print Assumptions planb4_sl4_delta_nz_13.
Print Assumptions planb4_sl4_delta_nz_14.
Print Assumptions planb4_sl4_delta_nz_15.
Print Assumptions planb4_sl4_delta_nz_16.
Print Assumptions planb4_sl4_delta_nz_17.
Print Assumptions planb4_sl4_delta_nz_18.
Print Assumptions planb4_sl4_delta_nz_19.
Print Assumptions planb4_sl4_delta_nz_20.
Print Assumptions planb4_sl4_delta_nz_21.
Print Assumptions planb4_sl4_delta_nz_22.
Print Assumptions planb4_sl4_delta_nz_23.
Print Assumptions planb4_sl4_delta_nz_24.
Print Assumptions planb4_sl4_delta_nz_25.
Print Assumptions planb4_sl4_delta_nz_26.
Print Assumptions planb4_sl4_delta_nz_27.
Print Assumptions planb4_sl4_delta_nz_28.
Print Assumptions planb4_sl4_delta_nz_29.
Print Assumptions planb4_sl4_delta_nz_30.
Print Assumptions planb4_sl4_delta_nz_31.
Print Assumptions planb4_sl4_delta_nz_32.
Print Assumptions planb4_sl4_delta_nz_33.
Print Assumptions planb4_sl4_delta_nz_34.
Print Assumptions planb4_sl4_delta_nz_35.
Print Assumptions planb4_sl4_delta_nz_36.
Print Assumptions planb4_sl4_delta_nz_37.
Print Assumptions planb4_sl4_delta_nz_38.
Print Assumptions planb4_sl4_delta_nz_39.
Print Assumptions planb4_sl4_window_slot_frozen.
Print Assumptions planb4_sl4_window_slot_abdef.
Print Assumptions planb4_sl4_nlo_ge_40.
Print Assumptions planb4_sl4_frozen_delta_vacuity.
Print Assumptions planb4_sl4_eq_id.
Print Assumptions planb4_sl4_zzid_eq.
Print Assumptions planb4_sl4_bite_id.
Print Assumptions planb4_sl4_injZ_eq.
Print Assumptions planb4_sl4_qeqt_id.
Print Assumptions planb4_sl4_delta_cong.
