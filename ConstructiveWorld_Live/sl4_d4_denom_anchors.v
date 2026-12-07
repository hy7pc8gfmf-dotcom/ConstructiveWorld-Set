(* ===================================================================== *)
(* Module   : sl4_d4_denom_anchors                                       *)
(* Mission. Point anchors of the reduced-denominator bound at the twelve *)
(*            table-domain values n = 1..12: the decidable Set carrier   *)
(*            sl4_ZleT (2^((5n-1)/2)) d_n, where d_n :=                  *)
(*            planb4_sl4_denom_reduced n = |B n| / gcd(|A n|, |B n|) on  *)
(*            the total planb4_g1_A/planb4_g1_B carrier; each anchor     *)
(*            instantiates the threshold face of planb4_sl4_denom_bound  *)
(*            (planb4_sl4_skeleton, Section 4); exactly these twelve     *)
(*            values are claimed.                                        *)
(* Dependencies. planb4_g1_ab_def (carrier, Z.eqb bites n = 1..6),       *)
(*            planb4_g1_calibwin_b1 (QeqT integer-valuedness anchors,    *)
(*            pinned numerators n = 7..12), S02_CauchyComplete           *)
(*            (qeqT_imp_qeq), planb4_sl4_skeleton (sl4_Id/sl4_ZleT,      *)
(*            planb4_sl4_denom_reduced); Stdlib QArith/ZArith/Qcanon/Lia.*)
(* References. planb4_sl4_skeleton Section 4 (the threshold pin          *)
(*            2^((5n-1)/2), criterion (i)).                              *)
(* Constructivity. The twelve anchors are Set-carried leaves             *)
(*            (sl4_ZleT a b = sl4_Id (Z.leb a b) true): zero Prop        *)
(*            statements, zero premises, zero axioms, each ending in     *)
(*            Defined.  Every anchor proof rewrites the numerators to    *)
(*            pinned integers first, so its single vm_compute runs on    *)
(*            plain Z literals.  The twelve numerator pins (n = 7..12)   *)
(*            are pure Prop bridges closed by Qed (the only Qed sites;   *)
(*            they carry no extraction weight).  Qcanon opens Qc_scope   *)
(*            and QArith leaves Q_scope open; this file re-grounds the   *)
(*            scope stack on Z_scope, matching the dependency faces.     *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""   *)
(*            sl4_d4_denom_anchors.v (Rocq 9.3.0, single pass).          *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import QArith.Qcanon Lia.
Require Import S02_CauchyComplete.
Require Import planb4_g1_ab_def.
Require Import planb4_g1_calibwin_b1.
Require Import planb4_sl4_skeleton.

(* Scope normalization: Qcanon opens Qc_scope on import and the QArith   *)
(* layer leaves Q_scope open, so bare arithmetic notations would resolve *)
(* away from Z_scope and mix Q faces into Z-only statements.  Re-        *)
(* grounding the scope stack on Z_scope restores the single Z scope      *)
(* every dependency face of this file was authored under.                *)
Close Scope Qc_scope.
Close Scope Q_scope.
Open Scope Z_scope.

(* ============================================================ *)
(* Section 1. Numerator pins n = 7..12 (pure Prop bridges):     *)
(* the canonical-form uniqueness of Q turns each QeqT           *)
(* integer-valuedness anchor of planb4_g1_calibwin_b1 into a    *)
(* Z equation between the assembled numerator and the pin.      *)
(* ============================================================ *)

Lemma sl4_d4_qnumA_7 : Qnum (planb4_abqA 7) = planb4_Anum_7.
Proof.
  assert (Hc2 : Qred (planb4_abqA 7) = planb4_abqA 7).
  { unfold planb4_abqA. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqA 7)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqA_int_7) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : (planb4_Anum_7 * QDen (planb4_abqA 7))%Z
                   = (Qnum (planb4_abqA 7))%Z) by lia.
  assert (Hd : (QDen (planb4_abqA 7) | Qnum (planb4_abqA 7))%Z).
  { exists planb4_Anum_7. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqA 7) |
                 Z.gcd (Qnum (planb4_abqA 7)) (QDen (planb4_abqA 7)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqA 7))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqA 7) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Anum_7 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumB_7 : Qnum (planb4_abqB 7) = planb4_Bnum_7.
Proof.
  assert (Hc2 : Qred (planb4_abqB 7) = planb4_abqB 7).
  { unfold planb4_abqB. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqB 7)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqB_int_7) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : (planb4_Bnum_7 * QDen (planb4_abqB 7))%Z
                   = (Qnum (planb4_abqB 7))%Z) by lia.
  assert (Hd : (QDen (planb4_abqB 7) | Qnum (planb4_abqB 7))%Z).
  { exists planb4_Bnum_7. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqB 7) |
                 Z.gcd (Qnum (planb4_abqB 7)) (QDen (planb4_abqB 7)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqB 7))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqB 7) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Bnum_7 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumA_8 : Qnum (planb4_abqA 8) = planb4_Anum_8.
Proof.
  assert (Hc2 : Qred (planb4_abqA 8) = planb4_abqA 8).
  { unfold planb4_abqA. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqA 8)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqA_int_8) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Anum_8 * QDen (planb4_abqA 8)
                   = Qnum (planb4_abqA 8)).
  { transitivity (Qnum (planb4_abqA 8) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqA 8) | Qnum (planb4_abqA 8))%Z).
  { exists planb4_Anum_8. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqA 8) |
                 Z.gcd (Qnum (planb4_abqA 8)) (QDen (planb4_abqA 8)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqA 8))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqA 8) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Anum_8 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumB_8 : Qnum (planb4_abqB 8) = planb4_Bnum_8.
Proof.
  assert (Hc2 : Qred (planb4_abqB 8) = planb4_abqB 8).
  { unfold planb4_abqB. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqB 8)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqB_int_8) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Bnum_8 * QDen (planb4_abqB 8)
                   = Qnum (planb4_abqB 8)).
  { transitivity (Qnum (planb4_abqB 8) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqB 8) | Qnum (planb4_abqB 8))%Z).
  { exists planb4_Bnum_8. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqB 8) |
                 Z.gcd (Qnum (planb4_abqB 8)) (QDen (planb4_abqB 8)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqB 8))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqB 8) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Bnum_8 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumA_9 : Qnum (planb4_abqA 9) = planb4_Anum_9.
Proof.
  assert (Hc2 : Qred (planb4_abqA 9) = planb4_abqA 9).
  { unfold planb4_abqA. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqA 9)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqA_int_9) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Anum_9 * QDen (planb4_abqA 9)
                   = Qnum (planb4_abqA 9)).
  { transitivity (Qnum (planb4_abqA 9) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqA 9) | Qnum (planb4_abqA 9))%Z).
  { exists planb4_Anum_9. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqA 9) |
                 Z.gcd (Qnum (planb4_abqA 9)) (QDen (planb4_abqA 9)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqA 9))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqA 9) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Anum_9 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumB_9 : Qnum (planb4_abqB 9) = planb4_Bnum_9.
Proof.
  assert (Hc2 : Qred (planb4_abqB 9) = planb4_abqB 9).
  { unfold planb4_abqB. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqB 9)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqB_int_9) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Bnum_9 * QDen (planb4_abqB 9)
                   = Qnum (planb4_abqB 9)).
  { transitivity (Qnum (planb4_abqB 9) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqB 9) | Qnum (planb4_abqB 9))%Z).
  { exists planb4_Bnum_9. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqB 9) |
                 Z.gcd (Qnum (planb4_abqB 9)) (QDen (planb4_abqB 9)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqB 9))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqB 9) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Bnum_9 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumA_10 : Qnum (planb4_abqA 10) = planb4_Anum_10.
Proof.
  assert (Hc2 : Qred (planb4_abqA 10) = planb4_abqA 10).
  { unfold planb4_abqA. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqA 10)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqA_int_10) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Anum_10 * QDen (planb4_abqA 10)
                   = Qnum (planb4_abqA 10)).
  { transitivity (Qnum (planb4_abqA 10) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqA 10) | Qnum (planb4_abqA 10))%Z).
  { exists planb4_Anum_10. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqA 10) |
                 Z.gcd (Qnum (planb4_abqA 10)) (QDen (planb4_abqA 10)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqA 10))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqA 10) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Anum_10 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumB_10 : Qnum (planb4_abqB 10) = planb4_Bnum_10.
Proof.
  assert (Hc2 : Qred (planb4_abqB 10) = planb4_abqB 10).
  { unfold planb4_abqB. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqB 10)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqB_int_10) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Bnum_10 * QDen (planb4_abqB 10)
                   = Qnum (planb4_abqB 10)).
  { transitivity (Qnum (planb4_abqB 10) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqB 10) | Qnum (planb4_abqB 10))%Z).
  { exists planb4_Bnum_10. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqB 10) |
                 Z.gcd (Qnum (planb4_abqB 10)) (QDen (planb4_abqB 10)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqB 10))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqB 10) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Bnum_10 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumA_11 : Qnum (planb4_abqA 11) = planb4_Anum_11.
Proof.
  assert (Hc2 : Qred (planb4_abqA 11) = planb4_abqA 11).
  { unfold planb4_abqA. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqA 11)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqA_int_11) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Anum_11 * QDen (planb4_abqA 11)
                   = Qnum (planb4_abqA 11)).
  { transitivity (Qnum (planb4_abqA 11) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqA 11) | Qnum (planb4_abqA 11))%Z).
  { exists planb4_Anum_11. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqA 11) |
                 Z.gcd (Qnum (planb4_abqA 11)) (QDen (planb4_abqA 11)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqA 11))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqA 11) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Anum_11 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumB_11 : Qnum (planb4_abqB 11) = planb4_Bnum_11.
Proof.
  assert (Hc2 : Qred (planb4_abqB 11) = planb4_abqB 11).
  { unfold planb4_abqB. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqB 11)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqB_int_11) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Bnum_11 * QDen (planb4_abqB 11)
                   = Qnum (planb4_abqB 11)).
  { transitivity (Qnum (planb4_abqB 11) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqB 11) | Qnum (planb4_abqB 11))%Z).
  { exists planb4_Bnum_11. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqB 11) |
                 Z.gcd (Qnum (planb4_abqB 11)) (QDen (planb4_abqB 11)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqB 11))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqB 11) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Bnum_11 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumA_12 : Qnum (planb4_abqA 12) = planb4_Anum_12.
Proof.
  assert (Hc2 : Qred (planb4_abqA 12) = planb4_abqA 12).
  { unfold planb4_abqA. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqA 12)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqA_int_12) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Anum_12 * QDen (planb4_abqA 12)
                   = Qnum (planb4_abqA 12)).
  { transitivity (Qnum (planb4_abqA 12) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqA 12) | Qnum (planb4_abqA 12))%Z).
  { exists planb4_Anum_12. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqA 12) |
                 Z.gcd (Qnum (planb4_abqA 12)) (QDen (planb4_abqA 12)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqA 12))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqA 12) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Anum_12 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

Lemma sl4_d4_qnumB_12 : Qnum (planb4_abqB 12) = planb4_Bnum_12.
Proof.
  assert (Hc2 : Qred (planb4_abqB 12) = planb4_abqB 12).
  { unfold planb4_abqB. apply Qred_involutive. }
  pose proof (proj1 (Qred_iff (planb4_abqB 12)) Hc2) as Hgcd.
  pose proof (qeqT_imp_qeq _ _ planb4_abqB_int_12) as Hq.
  unfold inject_Z, Qeq in Hq.
  cbn [Qnum Qden] in Hq.
  assert (Hcross : planb4_Bnum_12 * QDen (planb4_abqB 12)
                   = Qnum (planb4_abqB 12)).
  { transitivity (Qnum (planb4_abqB 12) * 1%Z).
    - exact Hq.
    - apply Z.mul_1_r. }
  assert (Hd : (QDen (planb4_abqB 12) | Qnum (planb4_abqB 12))%Z).
  { exists planb4_Bnum_12. symmetry. exact Hcross. }
  assert (Hdg : (QDen (planb4_abqB 12) |
                 Z.gcd (Qnum (planb4_abqB 12)) (QDen (planb4_abqB 12)))%Z).
  { apply Z.gcd_greatest. exact Hd. apply Z.divide_refl. }
  rewrite Hgcd in Hdg.
  pose proof (Pos2Z.is_pos (Qden (planb4_abqB 12))) as Hdpos.
  assert (Hd1 : QDen (planb4_abqB 12) = 1%Z).
  { apply Z.divide_1_r_nonneg. lia. exact Hdg. }
  rewrite Hd1 in Hcross.
  transitivity (planb4_Bnum_12 * 1%Z).
  - exact (eq_sym Hcross).
  - apply Z.mul_1_r.
Qed.

(* ============================================================ *)
(* Section 2. The twelve point anchors, each a Set-carried      *)
(* sl4_ZleT leaf.  d_n is Z.div at every anchor (the gcd        *)
(* divides the numerator there), so the machine value is the    *)
(* true reduced denominator.  n = 1..6 discharge through the    *)
(* Z.eqb table bites of planb4_g1_ab_def; n = 7..12 through     *)
(* the Section 1 pins.                                          *)
(* ============================================================ *)

Example planb4_sl4_d4_denom_anchor_1 :
  sl4_ZleT (2 ^ ((Z.of_nat 1 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 1).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_1).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_1).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_2 :
  sl4_ZleT (2 ^ ((Z.of_nat 2 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 2).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_2).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_2).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_3 :
  sl4_ZleT (2 ^ ((Z.of_nat 3 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 3).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_3).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_3).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_4 :
  sl4_ZleT (2 ^ ((Z.of_nat 4 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 4).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_4).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_4).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_5 :
  sl4_ZleT (2 ^ ((Z.of_nat 5 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 5).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_5).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_5).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_6 :
  sl4_ZleT (2 ^ ((Z.of_nat 6 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 6).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_6).
  rewrite (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_6).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_7 :
  sl4_ZleT (2 ^ ((Z.of_nat 7 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 7).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumB_7), (sl4_d4_qnumA_7).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_8 :
  sl4_ZleT (2 ^ ((Z.of_nat 8 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 8).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumB_8), (sl4_d4_qnumA_8).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_9 :
  sl4_ZleT (2 ^ ((Z.of_nat 9 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 9).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumB_9), (sl4_d4_qnumA_9).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_10 :
  sl4_ZleT (2 ^ ((Z.of_nat 10 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 10).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumB_10), (sl4_d4_qnumA_10).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_11 :
  sl4_ZleT (2 ^ ((Z.of_nat 11 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 11).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumB_11), (sl4_d4_qnumA_11).
  vm_compute. reflexivity.
Defined.

Example planb4_sl4_d4_denom_anchor_12 :
  sl4_ZleT (2 ^ ((Z.of_nat 12 * 5 - 1) / 2)) (planb4_sl4_denom_reduced 12).
Proof.
  unfold planb4_sl4_denom_reduced, planb4_g1_A, planb4_g1_B.
  rewrite (sl4_d4_qnumB_12), (sl4_d4_qnumA_12).
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Section 3. Assumption audit (every item must print Closed).  *)
(* ============================================================ *)

Print Assumptions planb4_sl4_d4_denom_anchor_1.
Print Assumptions planb4_sl4_d4_denom_anchor_2.
Print Assumptions planb4_sl4_d4_denom_anchor_3.
Print Assumptions planb4_sl4_d4_denom_anchor_4.
Print Assumptions planb4_sl4_d4_denom_anchor_5.
Print Assumptions planb4_sl4_d4_denom_anchor_6.
Print Assumptions planb4_sl4_d4_denom_anchor_7.
Print Assumptions planb4_sl4_d4_denom_anchor_8.
Print Assumptions planb4_sl4_d4_denom_anchor_9.
Print Assumptions planb4_sl4_d4_denom_anchor_10.
Print Assumptions planb4_sl4_d4_denom_anchor_11.
Print Assumptions planb4_sl4_d4_denom_anchor_12.
Print Assumptions sl4_d4_qnumA_7.
Print Assumptions sl4_d4_qnumB_7.
Print Assumptions sl4_d4_qnumA_8.
Print Assumptions sl4_d4_qnumB_8.
Print Assumptions sl4_d4_qnumA_9.
Print Assumptions sl4_d4_qnumB_9.
Print Assumptions sl4_d4_qnumA_10.
Print Assumptions sl4_d4_qnumB_10.
Print Assumptions sl4_d4_qnumA_11.
Print Assumptions sl4_d4_qnumB_11.
Print Assumptions sl4_d4_qnumA_12.
Print Assumptions sl4_d4_qnumB_12.

(* ============== end of the reduced-denominator anchors ============= *)
