(* ========================================================================= *)
(* Module   : hexit_bridge_l6_indep_check (cast under the ask-pinned name)   *)
(* Mission. Independent verification bridge for the Hexit obligation at the *)
(*           canonical pi projection carrier lw0m_xL. Three legs, born      *)
(*           proofs only. (a) Comparator migration faces for GAP-[M1]-[4]:  *)
(*           the Qle_bool/QleT' strict-cross and one-sided QeqT transport,  *)
(*           plus the free migration from the anchor-parameter exit face    *)
(*           planb3_g2_hexit_face to the slot-shaped face. (b) The analytic *)
(*           band 8/3 <= lw0m_xL k <= 52/15 and the strict kill             *)
(*           |lw0m_xL k - 3| < 2 = l2_dv (-3, 1); hence both                *)
(*           planb4_l4_hexit_slot and its anchor-one rebound imply          *)
(*           Id false true: the machine pin of the refutation coordinate    *)
(*           (3, 1), the pilot leg of GAP-[M1]-[1]. (c) Numeric anchor      *)
(*           bites at k = 0, 1, 3, 10; every vm_compute block computes one  *)
(*           equation over one pre-bound anchor constant, a single binding  *)
(*           per computed value. Not attempted here, declared open: the     *)
(*           rebind specification with the anchor moved off 1 riding the    *)
(*           pi bracket, the x = 1-anchor feasible-set analysis, the        *)
(*           general-N bracket face GAP-[M1]-[2], the full-rationality wall *)
(*           GAP-[PI-NORM]-[13a] (GAP-[M1]-[3]). This file verifies the     *)
(*           refutation and the migration and nothing more.                 *)
(* Dependencies. Stdlib QArith/Qabs/ZArith/Arith/Lia/Lqa; S01_BaseRing      *)
(*           (Id); S02_CauchyComplete (QleT', Qle_bool, QltT, QeqT);        *)
(*           S10_KVQuantTrig (lp_odd, sc_lp_odd_chain, sc_lp_odd_le_s2,     *)
(*           sc_lp_four_pos); LW0MLicBridge (lw0m_xL); piu_mu_criterion     *)
(*           (piu_mu_ZleT, piu_mu_NleT, piu_mu_QeqT); planb3_g1_g2_design   *)
(*           (planb3_dv, planb3_dv_anchor, planb3_g2_hexit_face,            *)
(*           planb3_g2_anchor_one); planb4_l2_dv_cast (l2_dv);              *)
(*           piu_zz_e_carrier (piu_zz_ec_sigma pin); planb4_l4_fourslots    *)
(*           (planb4_l4_hexit_slot); planb1_hcage_zerotouch_prescription    *)
(*           (sigma 18, span 20, slot 11, kappa, c0 pins, read-only).       *)
(* References. planb4_l4_fourslots.v:80-84 (slot face verbatim), :118-129   *)
(*           (exit mirror precedent); piu_zz_e_carrier.v:669-672 (EC Hexit  *)
(*           premise), :730 (unique consumption point), :483-560 (rate      *)
(*           faces); LW0MLicBridge.v:64 (lw0m_xL), :73 (tail bound);        *)
(*           S10_KVQuantTrig.v:2703-2709 (lp_odd, lp_four), :2750 (monotone *)
(*           chain), :2864 (13/15 upper bound); zt21_hexit_narrowed.v:71-98 *)
(*           (narrowed faces twin), :265-279 (point bite precedent);        *)
(*           planb3_g1_g2_design.v:139-143 (anchor exit face), :147-152     *)
(*           (anchor one); planb1_hcage_zerotouch_prescription.v:47-53      *)
(*           (sigma 18 pin block). Batch SETCI-RSI-M1-HCOEFHEXIT-001.       *)
(* Constructivity. Every statement face Set-carried (QleT', QltT, QeqT,     *)
(*           sigT, Id, nat); bite examples ride bool equations per the      *)
(*           zt21/uncond_close precedent; zero axioms, zero admits, zero    *)
(*           Parameter, zero Print blocks; Set-informative constructions    *)
(*           end Defined, Prop-sorted conversions and bite examples end     *)
(*           Qed; no Reals imports; no statement-level Prop declarations.   *)
(* Build. cpu_guard.sh -- coqc -native-compiler no -q -Q                    *)
(*           ConstructiveWorld_Live "" <this file>, cwd = the               *)
(*           ConstructiveWorld-Set root (Rocq 9.3.0).                       *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S10_KVQuantTrig.
Require Import LW0MLicBridge.
Require Import piu_mu_criterion.
Require Import planb3_g1_g2_design.
Require Import planb4_l2_dv_cast.
Require Import piu_zz_e_carrier.
Require Import planb4_l4_fourslots.
Require Import planb1_hcage_zerotouch_prescription.

(* ================================================================== *)
(* Section 1. Comparator migration faces (GAP-[M1]-[4]).              *)
(* ================================================================== *)

(* The cast: the consumption carrier is the planb3 residual map.      *)
Lemma hexit_l2dv_cast_eq : forall a b : Z, l2_dv a b = planb3_dv a b.
Proof. reflexivity. Qed.

(* A strict flip turns the boolean behind QleT' off: y < x gives      *)
(* Qle_bool x y = false (Qcompare three-way case analysis).           *)
Lemma hexit_qle_bool_gt : forall x y : Q, QltT y x -> Qle_bool x y = false.
Proof.
  intros x y Hy.
  pose proof (QltT_to_Qlt _ _ Hy) as Hlt.
  unfold Qle_bool.
  destruct (Qcompare x y) eqn:E; try reflexivity.
  - exfalso.
    apply (Qlt_irrefl y).
    assert (Heq : x == y) by (apply Qeq_alt; exact E).
    rewrite Heq in Hlt.
    exact Hlt.
  - exfalso.
    apply (Qlt_irrefl y).
    assert (Hxy : x < y) by (apply Qlt_alt; exact E).
    eapply Qlt_trans.
    + exact Hlt.
    + exact Hxy.
Qed.

(* The strict-cross kill shape: a strict lower witness and a QleT'    *)
(* demand at the same pair cannot both be inhabited.                  *)
Lemma hexit_qleT'_lt_dead : forall x y : Q,
  QltT y x -> QleT' x y -> S01_BaseRing.Id false true.
Proof.
  intros x y Hlt Hq.
  unfold QleT' in Hq.
  rewrite (hexit_qle_bool_gt x y Hlt) in Hq.
  exact Hq.
Defined.

(* One-sided rational transport for QleT': x == u moves the demand    *)
(* from x to u (left argument only; the right argument is untouched). *)
Lemma hexit_qleT'_wd_x : forall (x u y : Q), QeqT x u -> QleT' x y -> QleT' u y.
Proof.
  intros x u y Hx Hq.
  apply Qle_to_QleT'.
  rewrite <- (qeqT_imp_qeq _ _ Hx).
  exact (QleT'_to_Qle _ _ Hq).
Defined.

(* ================================================================== *)
(* Section 2. The lw0m_xL band (the pilot leg of GAP-[M1]-[1]).       *)
(* ================================================================== *)

(* lp_odd 0 = 1 - 1/3 = 2/3 (literal arithmetic).                     *)
Lemma hexit_lp_odd0 : QeqT (lp_odd 0%nat) (2 # 3)%Q.
Proof.
  apply qeq_imp_qeqT.
  unfold lp_odd, lp_pair, lp_a.
  unfold Qeq. simpl. lia.
Qed.

(* Lower edge: 8/3 <= lw0m_xL k, by monotonicity of lp_odd from 0.    *)
Lemma hexit_xL_ge_8_3 : forall k : nat, QleT' ((8 # 3)%Q) (lw0m_xL k).
Proof.
  intros k.
  apply Qle_to_QleT'.
  unfold lw0m_xL.
  replace ((8 # 3)%Q) with (((2 # 3)%Q * lp_four)%Q) by reflexivity.
  rewrite (Qmult_comm lp_four (lp_odd k)).
  apply Qmult_le_compat_r.
  - pose proof (QleT'_to_Qle _ _ (sc_lp_odd_chain 0%nat k ltac:(lia))) as Hch.
    exact Hch.
  - apply Qlt_le_weak. apply QltT_to_Qlt. apply sc_lp_four_pos.
Defined.

(* Upper edge: lw0m_xL k <= 52/15, by the 13/15 in-tree upper bound.  *)
Lemma hexit_xL_le_52_15 : forall k : nat, QleT' (lw0m_xL k) ((52 # 15)%Q).
Proof.
  intros k.
  apply Qle_to_QleT'.
  unfold lw0m_xL.
  assert (Hm : Qle ((lp_odd k) * lp_four)%Q (((13 # 15)%Q * lp_four)%Q)).
  { apply Qmult_le_compat_r.
    - apply QleT'_to_Qle. apply sc_lp_odd_le_s2.
    - apply Qlt_le_weak. apply QltT_to_Qlt. apply sc_lp_four_pos. }
  rewrite (Qmult_comm (lp_odd k) lp_four) in Hm.
  replace (((13 # 15)%Q * lp_four)%Q) with ((52 # 15)%Q) in Hm by reflexivity.
  exact Hm.
Defined.

(* The band: |lw0m_xL k - 3| <= 7/15 for every k (the interval        *)
(* [8/3, 52/15] sits inside [3 - 7/15, 3 + 7/15]).                    *)
Lemma hexit_lw0m_band_315 : forall k : nat,
  QleT' (Qabs ((lw0m_xL k - 3)%Q)) ((7 # 15)%Q).
Proof.
  intros k.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ (hexit_xL_ge_8_3 k)) as Hlo.
  pose proof (QleT'_to_Qle _ _ (hexit_xL_le_52_15 k)) as Hhi.
  assert (Ht7 : ((lw0m_xL k - 3) <= (7 # 15))%Q) by lra.
  destruct (Qlt_le_dec 0 ((lw0m_xL k - 3)%Q)) as [Hp | Hn].
  - apply Qlt_le_weak in Hp.
    rewrite (Qabs_pos _ Hp).
    exact Ht7.
  - assert (Hneg0 : (0 <= -(lw0m_xL k - 3))%Q) by lra.
    rewrite <- (Qabs_opp (lw0m_xL k - 3)%Q).
    rewrite (Qabs_pos _ Hneg0).
    lra.
Defined.

(* The strict kill shape in the slot's own terms: the slot bound      *)
(* value at the right side is strictly below the carrier value at     *)
(* the left side, for every k, at the consumption coordinate (3, 1).  *)
Lemma hexit_abs_rhs_lt_carr : forall k : nat,
  QltT (Qabs ((inject_Z 1 * lw0m_xL k - inject_Z 3)%Q)) (l2_dv (- 3)%Z 1%Z).
Proof.
  intros k.
  assert (Hconv : ((inject_Z 1 * lw0m_xL k - inject_Z 3)
                   == (lw0m_xL k - 3))%Q).
  { unfold inject_Z. rewrite Qmult_1_l. reflexivity. }
  apply Qlt_to_QltT.
  rewrite (Qabs_wd (inject_Z 1 * lw0m_xL k - inject_Z 3)%Q
                   (lw0m_xL k - 3)%Q Hconv).
  unfold l2_dv, planb3_dv.
  replace (Qabs ((inject_Z (- 3) + inject_Z 1)%Q)) with ((2 # 1)%Q)
    by reflexivity.
  pose proof (QleT'_to_Qle _ _ (hexit_lw0m_band_315 k)) as Hb.
  lra.
Defined.

(* ================================================================== *)
(* Section 3. The kill: the slot and the narrowed consumer face at    *)
(*            the reduced point q = 3 are uninhabited at lw0m_xL.     *)
(* ================================================================== *)

(* The demand at the unique consumption coordinate (p0, q0) = (3, 1): *)
(* the EC consumption piu_zz_e_carrier.v:730 destructs Hexit exactly  *)
(* at the reduced pair; q = 3 is reduced with numerator 3, height 1.  *)
Definition hexit_q3_demand : Set :=
  sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
    S02_CauchyComplete.QleT' (l2_dv (- 3)%Z 1%Z)
      (Qabs ((inject_Z 1 * lw0m_xL k - inject_Z 3)%Q))).

(* The narrowed consumer face twin (zt21_hexit_narrowed.v:90-92       *)
(* shape) over an abstract carrier, at canonical comparators.         *)
Definition hexit_reduced_demand (xL : nat -> Q) (q : Q) : Set :=
  sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
    S02_CauchyComplete.QleT'
      (l2_dv (- Qnum (Qred q))%Z
        (Z.of_nat (Pos.to_nat (Qden (Qred q)))))
      (Qabs ((inject_Z (Z.of_nat (Pos.to_nat (Qden (Qred q)))) * xL k
               - inject_Z (Qnum (Qred q)))%Q))).

(* The demand above is the narrowed face at q = 3 by conversion.      *)
Lemma hexit_q3_demand_is_reduced :
  hexit_reduced_demand lw0m_xL (3 # 1)%Q = hexit_q3_demand.
Proof. reflexivity. Qed.

Theorem hexit_q3_demand_dead :
  hexit_q3_demand -> S01_BaseRing.Id false true.
Proof.
  intros H. destruct H as [K HK].
  apply (hexit_qleT'_lt_dead _ _ (hexit_abs_rhs_lt_carr K)).
  exact (HK K ltac:(lia)).
Defined.

Theorem hexit_lw0m_slot31_dead :
  planb4_l4_hexit_slot -> S01_BaseRing.Id false true.
Proof.
  intros Hslot.
  destruct (Hslot 3%Z 1%Z ltac:(lia)) as [K HK].
  exact (hexit_q3_demand_dead (existT _ K HK)).
Defined.

(* ================================================================== *)
(* Section 4. The rebind target migration (GAP-[M1]-[1] alternate     *)
(*            form): the anchor-parameter face moves to the slot      *)
(*            shape for free; the anchor-one instance is dead too.    *)
(* ================================================================== *)

Definition hexit_migrated_face (xpi : Q) (xL : nat -> Q) : Set :=
  forall (a b : Z), (1 <= b)%Z ->
    sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      S02_CauchyComplete.QleT' (planb3_dv_anchor xpi (- a)%Z b)
        (Qabs ((inject_Z b * xL k - inject_Z a)%Q))).

(* Free migration: the anchor face premise shapes piu_mu_ZleT 1 b and *)
(* piu_mu_NleT K k transport to the slot premise shapes by their      *)
(* constructors alone; no mathematics.                                *)
Theorem hexit_face_of_anchor_face : forall (xpi : Q) (xL : nat -> Q),
  planb3_g2_hexit_face xpi xL -> hexit_migrated_face xpi xL.
Proof.
  intros xpi xL Hface a b Hb.
  assert (HbT : piu_mu_ZleT 1%Z b) by (apply piu_mu_ZleT_i; exact Hb).
  destruct (Hface a b HbT) as [K HK].
  exists K. intros k Hk.
  assert (HkN : piu_mu_NleT K k) by (apply piu_mu_NleT_i; exact Hk).
  exact (HK k HkN).
Defined.

(* The anchor-one rebound at the canonical carrier is dead as well:   *)
(* at xpi = 1 the anchor residual coincides with the carrier          *)
(* (planb3_g2_anchor_one), so the migration collapses onto the kill.  *)
Theorem hexit_anchor_one_slot31_dead :
  planb3_g2_hexit_face (1 # 1)%Q lw0m_xL -> S01_BaseRing.Id false true.
Proof.
  intros Hface.
  apply (hexit_lw0m_slot31_dead).
  intros a b Hb.
  destruct (hexit_face_of_anchor_face (1 # 1)%Q lw0m_xL Hface a b Hb)
    as [K HK].
  exists K. intros k Hk.
  apply (hexit_qleT'_wd_x
           (planb3_dv_anchor (1 # 1)%Q (- a)%Z b) (l2_dv (- a)%Z b)).
  - exact (planb3_g2_anchor_one (- a)%Z b).
  - exact (HK k Hk).
Defined.

(* ================================================================== *)
(* Section 5. Numeric anchor bites (single binding per block: each    *)
(*            vm_compute reads one pre-bound constant exactly once).  *)
(* ================================================================== *)

Definition hexit_anchor_xL_0 : Q := lw0m_xL 0%nat.
Definition hexit_anchor_xL_1 : Q := lw0m_xL 1%nat.
Definition hexit_anchor_xL_3 : Q := lw0m_xL 3%nat.
Definition hexit_anchor_xL_10 : Q := lw0m_xL 10%nat.

(* The point bite on the canonical comparator (zt21_exit_point_bite   *)
(* shape, zt21_hexit_narrowed.v:265-267, at cast-carrier names).      *)
Definition hexit_bite (xk : Q) (a b : Z) : bool :=
  Qle_bool (l2_dv (- a)%Z b) (Qabs ((inject_Z b * xk - inject_Z a)%Q)).

Example hexit_bite_q3_k0_false : hexit_bite hexit_anchor_xL_0 3%Z 1%Z = false.
Proof. vm_compute. reflexivity. Qed.

Example hexit_bite_q3_k1_false : hexit_bite hexit_anchor_xL_1 3%Z 1%Z = false.
Proof. vm_compute. reflexivity. Qed.

Example hexit_bite_q3_k3_false : hexit_bite hexit_anchor_xL_3 3%Z 1%Z = false.
Proof. vm_compute. reflexivity. Qed.

Example hexit_bite_q3_k10_false : hexit_bite hexit_anchor_xL_10 3%Z 1%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* Value anchor: lw0m_xL 0 = 8/3 (the lower-edge head).               *)
Example hexit_anchor_xL_0_val : Qeq_bool hexit_anchor_xL_0 (8 # 3)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 6. The sigma family pins (ask pin: planb1 sigma = 18; the  *)
(*            carrier canon stays 12; the zt21 reconciliation 17 is   *)
(*            registered at zt21_hexit_narrowed.v:107 and not         *)
(*            re-pinned here).  Conversion-only, no computation.      *)
(* ================================================================== *)

Lemma hexit_sigma_canon12 : S01_BaseRing.Id piu_zz_ec_sigma 12%nat.
Proof. change piu_zz_ec_sigma with 12%nat. apply S01_BaseRing.id_refl. Defined.

Lemma hexit_sigma_ask18 : S01_BaseRing.Id planb_b_sigma 18%nat.
Proof. change planb_b_sigma with 18%nat. apply S01_BaseRing.id_refl. Defined.

Lemma hexit_span_ask20 : S01_BaseRing.Id planb_b_span 20%nat.
Proof. change planb_b_span with 20%nat. apply S01_BaseRing.id_refl. Defined.

Lemma hexit_slot_ask11 : S01_BaseRing.Id planb_b_slot 11%nat.
Proof. change planb_b_slot with 11%nat. apply S01_BaseRing.id_refl. Defined.

Lemma hexit_kappa_unchanged : piu_mu_QeqT planb_b_kappa (35831808 # 1)%Q.
Proof. apply piu_mu_QeqT_i. reflexivity. Defined.

Lemma hexit_c0_unchanged :
  piu_mu_QeqT planb_b_c0 ((1 # 1)%Q / (2 * (35831808 # 1)%Q)%Q)%Q.
Proof. apply piu_mu_QeqT_i. reflexivity. Defined.
