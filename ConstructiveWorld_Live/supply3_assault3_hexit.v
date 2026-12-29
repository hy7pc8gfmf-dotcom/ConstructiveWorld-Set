(* Mission. supply3_assault3_hexit module (Zeng-side pi-normality return pack).
   Dependencies. the standard library; local modules: LW0MLicBridge LW4EPiContrast
     Lw4cPiLicFaceNonempty PiEnvelope S01_BaseRing S02_CauchyComplete
     S10_KVQuantTrig UpReqIrrationalCriterion piu_mu_criterion
     planb3_g1_g2_design.
   References. pi-norm formalization return packs (SETCI-RSI-MINT2-PI-ZENG);
     provenance: the pi-supply return-pack directory.
   Constructivity. admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Module   : supply3_assault3_hexit                                          *)
(* Mission. Supply task 3, target 3: the Hexit slot (GAP-[PI-NORM]-          *)
(*            [4]) plan-3 subproblems S3-1..S3-4, posed for the LIVE tree   *)
(*            (zero LIVE writes).  S3-1: the xL tail-control transport       *)
(*            bridge - the proven lw0m_tail_bounded_pi (LW0MLicBridge.v      *)
(*            :73-87) transported verbatim into the anchor-parametric xL     *)
(*            slot of planb3_g2_hexit_face, plus its two machine faces: the  *)
(*            |b|-scaled tail control on the exit-form RHS terms and the     *)
(*            |b|-scaled vanishing window.  S3-2: the anchor-value       *)
(*            triangle obligation (planb3_g1_g2_design.v:126-133 base face)  *)
(*            closed at concrete non-1 anchors (2 and 1/2) and at a general  *)
(*            anchor, both directions reported: the identity                *)
(*            a*q + b*p = q*(a+b*xpi) + b*(p - q*xpi) is anchor-uniform, so  *)
(*            the face closes at every anchor, and the x=1 instance         *)
(*            transfers back onto the base carrier through the pointwise    *)
(*            coincidence planb3_g2_anchor_one.  S3-3: the rebound spec      *)
(*            faces given as Definitions (half-margin datum, single-sided    *)
(*            candidate), mirroring the planb4_l2_dv_cast.v:21-22/:77-81     *)
(*            honestly-unproven precedent, no claim attached; the machine    *)
(*            companions close conditionally on the stated premises and the  *)
(*            single-sided side premise is discharged at the concrete        *)
(*            anchor 0.  S3-4: the two-clause decomposition of the           *)
(*            post-rebinding Hexit supply: clause 1 (machine, closed here)  *)
(*            reduces the eventual exit bound to an explicit per-(a,b)      *)
(*            witness datum; clause 2 (the witness leg) uses the pi         *)
(*            escape-window instance lw4c_pi_lic_face_witness, whose chain  *)
(*            (LW0LeibSeparation -> Lw0LeibEscapeAt -> Lw4cPiLicGate ->      *)
(*            Lw4cPiLicFaceNonempty) is proved axiom-free;                  *)
(*            (Print Assumptions: Closed); the                              *)
(*            universal witness-datum supply and the universal exit face at *)
(*            the limit anchor stay honestly unproven (the registered gap). *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qabs, ZArith, Arith.Arith,     *)
(*            Lia, Lqa; S02_CauchyComplete (QltT, QleT', QeqT, QltT_to_Qlt,  *)
(*            Qlt_to_QltT, QleT'_to_Qle, Qle_to_QleT', qeqT_imp_qeq,        *)
(*            qeq_imp_qeqT); piu_mu_criterion (piu_mu_QleT/QleT_i,          *)
(*            piu_mu_ZleT, piu_mu_NleT, piu_mu_and2, piu_mu_Qinv_nonneg,    *)
(*            piu_mu_Zlt_Qlt, piu_mu_Zle_Qle); planb3_g1_g2_design          *)
(*            (planb3_dv, planb3_dv_anchor, planb3_g2_hexit_face,           *)
(*            planb3_g2_htri_face, planb3_g2_anchor_one,                    *)
(*            planb3_inj_zabs_qabs, planb3_qabs_inj_nat); LW0MLicBridge     *)
(*            (lw0m_xL, lw0m_e, lw0m_tail_bounded_pi, lw0m_vanish_pi);      *)
(*            UpReqIrrationalCriterion (lic_tail_bounded, lic_vanish,       *)
(*            lic_escape_window); PiEnvelope (pie_mag_pos);                 *)
(*            S10_KVQuantTrig (sc_lp_odd_chain); LW4EPiContrast             *)
(*            (lw4c_pi_lic_face); Lw4cPiLicFaceNonempty                    *)
(*            (lw4c_pi_lic_face_witness).                                   *)
(* References. planb4_l2_dv_cast.v:21-22/:77-81 (honestly-unproven          *)
(*            precedent); planb3_g1_g2_design.v:115-152 (anchor carrier and *)
(*            obligation faces); LW0MLicBridge.v:61-87 (sequence, window,   *)
(*            tail bridge); UpReqIrrationalCriterion.v:229-241 (lic         *)
(*            interfaces) and :277 (the proven criterion body);            *)
(*            Lw4cPiLicFaceNonempty.v:44-70 (the unconditional witness).    *)
(* Constructivity. Every statement face is Set-carried and every comparator  *)
(*            position is a decidable Set form (piu_mu_QleT, piu_mu_ZleT,   *)
(*            piu_mu_NleT, sigT, And, QleT', QltT); Prop (Qle, Qlt, Qeq) is *)
(*            confined to proof bodies; proved members end in Defined;      *)
(*            zero axioms, zero admits, zero variables.  Rational-equality  *)
(*            members are used only through assumption-position            *)
(*            rewriting and explicit Qle bridges (goal-position setoid      *)
(*            rewriting is avoided throughout).                             *)
(* Honest boundary.  No normality claim of any kind (E-a): pi normality is  *)
(*            unproven and the Bailey-Crandall assumption is untouched.     *)
(*            The refutation face of the two-gate final verification is not *)
(*            re-derived here (upstream adjudication record, review :166).  *)
(*            supply3_hexit_halfmargin_datum, supply3_hexit_witness_datum_  *)
(*            face and supply3_hexit_universal_face are specification faces *)
(*            posed here, not claims.                                       *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" -Q work/chain ""  *)
(*            supply3_assault3_hexit.v                                      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qring.
From Stdlib Require Import Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb3_g1_g2_design.
Require Import LW0MLicBridge.
Require Import UpReqIrrationalCriterion.
Require Import PiEnvelope.
Require Import S10_KVQuantTrig.
Require Import LW4EPiContrast.
Require Import Lw4cPiLicFaceNonempty.

(* ================================================================== *)
(* Section 0. Shared helpers.                                          *)
(* ================================================================== *)

(* Rational equality implies the non-strict order (both legs).         *)
Lemma supply3_qeq_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof. intros x y H. unfold Qeq, Qle in *. lia. Qed.

(* Rational equality implies the reversed order leg.                   *)
Lemma supply3_qeq_ge : forall x y : Q, x == y -> (y <= x)%Q.
Proof. intros x y H. unfold Qeq, Qle in *. lia. Qed.

(* Left-multiplier compatibility (via the right-multiplier one).       *)
Lemma supply3_qmult_le_compat_l : forall c x y : Q,
  (0 <= c)%Q -> (x <= y)%Q -> (c * x <= c * y)%Q.
Proof.
  intros c x y Hc Hxy.
  pose proof (Qmult_le_compat_r x y c Hxy Hc) as H.
  exact (Qle_trans (c * x) (x * c) (c * y)
           (supply3_qeq_le (c * x) (x * c) (Qmult_comm c x))
           (Qle_trans (x * c) (y * c) (c * y) H
                      (supply3_qeq_le (y * c) (c * y) (Qmult_comm y c)))).
Defined.

(* Congruence of the Set comparator piu_mu_QleT under rational equality *)
(* on the second argument (assumption-position rewriting only).         *)
Lemma supply3_qlet_qeq_r : forall u v w : Q,
  QeqT v w -> piu_mu_QleT u v -> piu_mu_QleT u w.
Proof.
  intros u v w Hv Hle. pose proof (qeqT_imp_qeq _ _ Hv) as Hq.
  destruct Hle as [H]. rewrite Hq in H. apply piu_mu_QleT_i. exact H.
Defined.

(* Rational equality propagates into the absolute values.              *)
Lemma supply3_qabs_qeq : forall u v : Q, u == v -> Qle (Qabs u) (Qabs v).
Proof.
  intros u v H.
  pose proof (supply3_qeq_le _ _ H) as Hle.
  pose proof (supply3_qeq_ge u v H) as Hge.
  apply (Qabs_case u (fun t => Qle t (Qabs v))).
  - intro Hu. apply (Qle_trans u v); [exact Hle |].
    apply (Qabs_ge v v). apply Qle_refl.
  - intro Hu.
    apply (Qabs_case v (fun t => Qle (- u)%Q t)).
    + intro Hv0. lra.
    + intro Hv0. lra.
Defined.

(* Right multiplication by a positive rational is strict-monotone.     *)
Lemma supply3_qmult_lt_r : forall x y z : Q,
  Qlt x y -> Qlt 0 z -> Qlt (z * x) (z * y).
Proof.
  intros x y z H1 H2.
  assert (H3 : Qlt 0 (z * (y - x))%Q) by (apply Qmult_lt_0_compat; lra).
  assert (E : (z * x == z * y - z * (y - x))%Q) by ring.
  rewrite E. lra.
Defined.

(* Division cancelation at the positive divisor.                       *)
Lemma supply3_qdiv_mul_cancel : forall x y : Q,
  Qlt 0 y -> (x / y)%Q * y == x.
Proof.
  intros x y Hy.
  assert (Hinv : (y * / y == 1)%Q) by (apply Qmult_inv_r; lra).
  assert (Hcomm : (/ y * y == 1)%Q) by (rewrite <- (Qmult_comm y (/ y)); exact Hinv).
  unfold Qdiv. rewrite <- Qmult_assoc. rewrite Hcomm. apply Qmult_1_r.
Defined.

(* Positivity of the multiplicative inverse.                           *)
Lemma supply3_qinv_pos : forall y : Q, Qlt 0 y -> Qlt 0 (/ y).
Proof.
  intros y Hy.
  assert (Hinv : (y * / y == 1)%Q) by (apply Qmult_inv_r; lra).
  destruct (Qlt_le_dec (/ y) 0) as [Hn | Hp].
  - exfalso. pose proof (piu_mu_Qinv_nonneg y Hy) as Hle. destruct Hle as [Hle].
    assert (Hz2 : (/ y == 0)%Q).
    { unfold Qeq, Qle, Qlt in Hle, Hn |- *. cbn in Hle, Hn |- *. lia. }
    rewrite Hz2 in Hinv. rewrite Qmult_0_r in Hinv.
    unfold Qeq in Hinv. cbn in Hinv. lia.
  - destruct (Qeq_dec (/ y) 0) as [Hz3 | Hnz].
    + exfalso. rewrite Hz3 in Hinv. rewrite Qmult_0_r in Hinv.
      unfold Qeq in Hinv. cbn in Hinv. lia.
    + destruct (Qlt_le_dec 0 (/ y)) as [Hfin | Hn2].
      * exact Hfin.
      * exfalso. pose proof (piu_mu_Qinv_nonneg y Hy) as Hle. destruct Hle as [Hle].
        assert (Hz2 : (/ y == 0)%Q).
        { unfold Qeq, Qle, Qlt in Hle, Hn2 |- *. cbn in Hle, Hn2 |- *. lia. }
        apply Hnz. exact Hz2.
Defined.

(* The pi projection sequence is pointwise positive: lw0m_xL k =       *)
(* 4 * lp_odd k, lp_odd 0 == 2/3 and lp_odd monotone (S10).            *)
Lemma supply3_lp_odd_zero : QeqT (lp_odd 0) ((2 # 3)%Q).
Proof. unfold lp_odd, lp_pair, lp_a. vm_compute. reflexivity. Qed.

Lemma supply3_xL_pos : forall k : nat, piu_mu_QleT 0 (lw0m_xL k).
Proof.
  intro k. apply piu_mu_QleT_i. unfold lw0m_xL.
  pose proof (qeqT_imp_qeq _ _ supply3_lp_odd_zero) as H0.
  pose proof (QleT'_to_Qle _ _ (sc_lp_odd_chain 0 k (Nat.le_0_l k))) as Hmono.
  assert (H4 : (0 <= lp_four)%Q) by (unfold lp_four, Qle; cbn; lia).
  assert (Hstep : (lp_four * lp_odd 0 <= lp_four * lp_odd k)%Q).
  { rewrite (Qmult_comm lp_four (lp_odd 0)). rewrite (Qmult_comm lp_four (lp_odd k)).
    apply Qmult_le_compat_r; [exact Hmono | exact H4]. }
  apply (Qle_trans 0%Q (lp_four * lp_odd 0)%Q).
  - rewrite H0. unfold Qle. cbn. lia.
  - exact Hstep.
Defined.

(* The lic window is pointwise positive.                               *)
Lemma supply3_lw0m_e_pos : forall n : nat, (0 <= lw0m_e n)%Q.
Proof.
  intro n. unfold lw0m_e.
  pose proof (QltT_to_Qlt 0%Q (pie_mag n) (pie_mag_pos n)) as Hp.
  apply Qlt_le_weak. apply Qmult_lt_0_compat.
  - unfold Qlt. cbn. lia.
  - exact Hp.
Defined.

(* ================================================================== *)
(* Section 1 (S3-1). The xL tail-control transport bridge.             *)
(* ================================================================== *)

(* Pure transport: the proven tail-control member restated verbatim    *)
(* under the anchor-slot name.  The type is the lic_tail_bounded slot  *)
(* shape at (lw0m_xL, lw0m_e).                                         *)
Definition supply3_lw0m_tail_slot : lic_tail_bounded lw0m_xL lw0m_e :=
  lw0m_tail_bounded_pi.

(* Scaled tail control on the exit-form RHS terms: both one-sided      *)
(* conjuncts ||b*xL k - a| - |b*xL n - a|| <= |b| * lw0m_e n for       *)
(* n <= k (Qabs_triangle_reverse on each side, the identity            *)
(* (b*xL k - a) - (b*xL n - a) == b*(xL k - xL n), and the strict      *)
(* tail bound multiplied by the nonnegative |b|).                      *)
Lemma supply3_hexit_rhs_tail_scaled : forall (a b : Z) (n k : nat),
  (1 <= n)%nat -> (n <= k)%nat ->
  piu_mu_and2
    (piu_mu_QleT
      (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q
        - Qabs (inject_Z b * lw0m_xL n - inject_Z a)%Q)
      (inject_Z (Z.abs b) * lw0m_e n)%Q)
    (piu_mu_QleT
      (Qabs (inject_Z b * lw0m_xL n - inject_Z a)%Q
        - Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)
      (inject_Z (Z.abs b) * lw0m_e n)%Q).
Proof.
  intros a b n k H1n Hnk.
  pose proof (lw0m_tail_bounded_pi n k H1n Hnk) as Ht.
  pose proof (QltT_to_Qlt _ _ Ht) as Ht'.
  assert (Hd : (inject_Z b * lw0m_xL k - inject_Z a
                - (inject_Z b * lw0m_xL n - inject_Z a))%Q
               == inject_Z b * (lw0m_xL k - lw0m_xL n))
    by (unfold inject_Z, Qplus, Qminus, Qmult, Qeq; cbn;
        repeat rewrite Pos.mul_1_r; ring).
  assert (Hdd : Qabs (inject_Z b * (lw0m_xL k - lw0m_xL n))%Q
                == inject_Z (Z.abs b) * Qabs (lw0m_xL k - lw0m_xL n)%Q).
  { pose proof (Qabs_Qmult (inject_Z b) (lw0m_xL k - lw0m_xL n)) as E1.
    pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)) as Ez.
    rewrite <- Ez in E1.
    exact E1. }
  pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)) as Ez2.
  assert (Hnnb : (0 <= inject_Z (Z.abs b))%Q).
  { pose proof (Qabs_nonneg (inject_Z b)%Q) as Habs0.
    pose proof (supply3_qeq_ge (inject_Z (Z.abs b)) (Qabs (inject_Z b)) Ez2) as Hle.
    exact (Qle_trans 0%Q (Qabs (inject_Z b)) (inject_Z (Z.abs b)) Habs0 Hle). }
  assert (Hmul : (Qabs (lw0m_xL k - lw0m_xL n) * inject_Z (Z.abs b)
                  <= lw0m_e n * inject_Z (Z.abs b))%Q).
  { apply Qmult_le_compat_r; [apply Qlt_le_weak; exact Ht' | exact Hnnb]. }
  rewrite (Qmult_comm (lw0m_e n) (inject_Z (Z.abs b))) in Hmul.
  apply piu_mu_and2_i.
  - apply piu_mu_QleT_i.
    pose proof (Qabs_triangle_reverse
      (inject_Z b * lw0m_xL k - inject_Z a)%Q
      (inject_Z b * lw0m_xL n - inject_Z a)%Q) as Hr1.
    rewrite Hd in Hr1. rewrite Hdd in Hr1.
    rewrite (Qmult_comm (inject_Z (Z.abs b)) (Qabs (lw0m_xL k - lw0m_xL n))) in Hr1.
    apply (Qle_trans _ (Qabs (lw0m_xL k - lw0m_xL n) * inject_Z (Z.abs b))%Q).
    + exact Hr1.
    + exact Hmul.
  - apply piu_mu_QleT_i.
    pose proof (Qabs_triangle_reverse
      (inject_Z b * lw0m_xL n - inject_Z a)%Q
      (inject_Z b * lw0m_xL k - inject_Z a)%Q) as Hr2.
    rewrite (Qabs_Qminus
      (inject_Z b * lw0m_xL n - inject_Z a)%Q
      (inject_Z b * lw0m_xL k - inject_Z a)%Q) in Hr2.
    rewrite Hd in Hr2. rewrite Hdd in Hr2.
    rewrite (Qmult_comm (inject_Z (Z.abs b)) (Qabs (lw0m_xL k - lw0m_xL n))) in Hr2.
    apply (Qle_trans _ (Qabs (lw0m_xL k - lw0m_xL n) * inject_Z (Z.abs b))%Q).
    + exact Hr2.
    + exact Hmul.
Defined.

(* Scaled vanishing window: |b| * lw0m_e n is a lic_vanish modulus.    *)
Lemma supply3_hexit_vanish_scaled : forall b : Z, piu_mu_ZleT 1 b ->
  lic_vanish (fun n : nat => (inject_Z (Z.abs b) * lw0m_e n)%Q).
Proof.
  intros b Hb eps Heps.
  destruct Hb as [Hb1].
  pose proof (QltT_to_Qlt 0%Q eps Heps) as Heps'.
  assert (Hzb : Z.abs b = b) by (apply Z.abs_eq; lia).
  assert (Hdpos : Qlt 0 (inject_Z (Z.abs b))).
  { rewrite Hzb. pose proof (piu_mu_Zlt_Qlt b ltac:(lia)) as Hq.
    destruct Hq as [Hq]. exact Hq. }
  assert (Hdeps : Qlt 0 (eps / inject_Z (Z.abs b))%Q).
  { unfold Qdiv. apply Qmult_lt_0_compat.
    - exact Heps'.
    - apply supply3_qinv_pos. exact Hdpos. }
  destruct (lw0m_vanish_pi (eps / inject_Z (Z.abs b))%Q (Qlt_to_QltT _ _ Hdeps))
    as [N HN].
  exists N. intros n Hn.
  pose proof (QltT_to_Qlt _ _ (HN n Hn)) as Hen.
  pose proof (supply3_qmult_lt_r (lw0m_e n) (eps / inject_Z (Z.abs b))%Q
    (inject_Z (Z.abs b)) Hen Hdpos) as H1.
  rewrite (Qmult_comm (inject_Z (Z.abs b)) (eps / inject_Z (Z.abs b))) in H1.
  rewrite (supply3_qdiv_mul_cancel eps (inject_Z (Z.abs b)) Hdpos) in H1.
  apply Qlt_to_QltT. exact H1.
Defined.

(* ================================================================== *)
(* Section 2 (S3-2). The anchor triangle at concrete non-1 anchors.    *)
(* ================================================================== *)

(* Exit-form bridge: planb3_dv_anchor xpi (-a) b coincides with        *)
(* Qabs (b*xpi - a) (the shape the eventual bound uses).               *)
Lemma supply3_anchor_exit_bridge : forall (xpi : Q) (a b : Z),
  QeqT (planb3_dv_anchor xpi (- a)%Z b)
       (Qabs (inject_Z b * xpi - inject_Z a)%Q).
Proof.
  intros xpi a b. destruct xpi as [np dp].
  apply qeq_imp_qeqT.
  unfold planb3_dv_anchor, inject_Z, Qabs, Qeq. cbn.
  replace (b * np * 1 + - a * Z.pos dp)%Z
     with (- a * Z.pos dp + b * np * 1)%Z by ring.
  repeat rewrite Pos.mul_1_r. ring.
Qed.

(* Point-distance symmetry at the anchor carrier:                      *)
(* |p - q*xpi| == |-p + q*xpi|.                                        *)
Lemma supply3_anchor_opp_bridge : forall (xpi : Q) (u : Z) (q : nat),
  QeqT (Qabs (inject_Z u - inject_Z (Z.of_nat q) * xpi)%Q)
       (Qabs (inject_Z (- u) + inject_Z (Z.of_nat q) * xpi)%Q).
Proof.
  intros xpi u q. destruct xpi as [np dp].
  apply qeq_imp_qeqT.
  unfold inject_Z, Qabs, Qeq. cbn.
  replace (- u * Z.pos dp + Z.of_nat q * np * 1)%Z
     with (- (u * Z.pos dp + - (Z.of_nat q * np) * 1))%Z by ring.
  rewrite Z.abs_opp. ring.
Qed.

(* The anchor-uniform triangle identity (S3-2 core).                   *)
Lemma supply3_anchor_htri_identity : forall (xpi : Q) (a b p : Z) (q : nat),
  (inject_Z (a * Z.of_nat q + b * p)
    == (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * xpi)
        + inject_Z b * (inject_Z p - inject_Z (Z.of_nat q) * xpi))%Q).
Proof.
  intros xpi a b p q. destruct xpi as [np dp].
  unfold inject_Z, Qeq. cbn.
  repeat rewrite (Pos.mul_1_r dp).
  repeat rewrite Pos2Z.inj_mul. ring.
Qed.

(* The anchor triangle at a GENERAL anchor: the exact identity above   *)
(* is anchor-uniform, so the triangle obligation closes at every       *)
(* anchor with no premise on xpi and without the 1 <= q premise        *)
(* (strictly stronger than the base face).                             *)
Lemma supply3_anchor_htri_general : forall (xpi : Q) (a b p : Z) (q : nat),
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * planb3_dv_anchor xpi a b
      + inject_Z (Z.abs b) * planb3_dv_anchor xpi (- p)%Z (Z.of_nat q))%Q).
Proof.
  intros xpi a b p q. apply piu_mu_QleT_i.
  pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs (a * Z.of_nat q + b * p)))
    as E1.
  pose proof (supply3_qeq_le _ _ E1) as HL1.
  pose proof (supply3_qabs_qeq _ _ (supply3_anchor_htri_identity xpi a b p q)) as Hmid1.
  pose proof (Qabs_triangle (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * xpi))
              (inject_Z b * (inject_Z p - inject_Z (Z.of_nat q) * xpi))) as Htri.
  pose proof (Qabs_Qmult (inject_Z (Z.of_nat q)) (inject_Z a + inject_Z b * xpi)) as EM1.
  pose proof (Qabs_Qmult (inject_Z b) (inject_Z p - inject_Z (Z.of_nat q) * xpi)) as EM2.
  pose proof (qeqT_imp_qeq _ _ (planb3_qabs_inj_nat q)) as Eq1.
  pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)) as Eb.
  (* |q*A| <= q * |A| *)
  assert (Hm1 : Qle (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * xpi))%Q)
                    (inject_Z (Z.of_nat q) * Qabs (inject_Z a + inject_Z b * xpi)%Q)).
  { pose proof (supply3_qeq_le _ _ EM1) as Ha1.
    pose proof (Qabs_nonneg (inject_Z a + inject_Z b * xpi)%Q) as Ha2.
    pose proof (supply3_qeq_le _ _ Eq1) as Ha3.
    exact (Qle_trans (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * xpi))%Q)
                     (Qabs (inject_Z (Z.of_nat q)) * Qabs (inject_Z a + inject_Z b * xpi)%Q)
                     (inject_Z (Z.of_nat q) * Qabs (inject_Z a + inject_Z b * xpi)%Q)
          Ha1
          (Qmult_le_compat_r (Qabs (inject_Z (Z.of_nat q))) (inject_Z (Z.of_nat q))
             (Qabs (inject_Z a + inject_Z b * xpi)%Q) Ha3 Ha2)). }
  (* |b'*P| <= |b|T * dv_anchor xpi (-p) q *)
  assert (Hanchor : planb3_dv_anchor xpi (- p)%Z (Z.of_nat q)
                    == Qabs (inject_Z (- p)%Z
                             + inject_Z (Z.of_nat q) * xpi)%Q).
  { unfold planb3_dv_anchor. apply Qeq_refl. }
  pose proof (supply3_anchor_opp_bridge xpi p q) as Eopp.
  pose proof (supply3_qeq_le (Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q) (Qabs (inject_Z (- p)%Z + inject_Z (Z.of_nat q) * xpi)%Q) (qeqT_imp_qeq _ _ Eopp)) as Hopp_le.
  pose proof (supply3_qeq_ge (planb3_dv_anchor xpi (- p)%Z (Z.of_nat q)) (Qabs (inject_Z (- p)%Z + inject_Z (Z.of_nat q) * xpi)%Q) Hanchor) as Hann.
  pose proof (Qabs_nonneg (inject_Z b)%Q) as Hb0.
  assert (HbTpos : (0 <= inject_Z (Z.abs b))%Q).
  { pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)) as E.
    pose proof (supply3_qeq_ge (inject_Z (Z.abs b)) (Qabs (inject_Z b)) E) as Hle1.
    exact (Qle_trans 0%Q (Qabs (inject_Z b)) (inject_Z (Z.abs b)) Hb0 Hle1). }
  assert (Hm2 : Qle (Qabs (inject_Z b * (inject_Z p - inject_Z (Z.of_nat q) * xpi))%Q)
                    (inject_Z (Z.abs b) * planb3_dv_anchor xpi (- p)%Z (Z.of_nat q))).
  { pose proof (supply3_qeq_le _ _ EM2) as Hb1.
    pose proof (Qabs_nonneg (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q) as Hb2.
    pose proof (supply3_qeq_ge (inject_Z (Z.abs b)) (Qabs (inject_Z b)) Eb) as Hb4.
    assert (Hleg2 : (Qabs (inject_Z b) * Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q
                     <= inject_Z (Z.abs b) * Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q)%Q)
      by (apply Qmult_le_compat_r; [exact Hb4 | exact Hb2]).
    assert (Hleg3 : (inject_Z (Z.abs b) * Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q
                     <= inject_Z (Z.abs b) * Qabs (inject_Z (- p)%Z + inject_Z (Z.of_nat q) * xpi)%Q)%Q)
      by (apply (supply3_qmult_le_compat_l (inject_Z (Z.abs b))
              (Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q)
              (Qabs (inject_Z (- p)%Z + inject_Z (Z.of_nat q) * xpi)%Q) HbTpos Hopp_le)).
    exact (Qle_trans (Qabs (inject_Z b * (inject_Z p - inject_Z (Z.of_nat q) * xpi))%Q)
                     (Qabs (inject_Z b) * Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q)
                     (inject_Z (Z.abs b) * planb3_dv_anchor xpi (- p)%Z (Z.of_nat q)) Hb1
             (Qle_trans (Qabs (inject_Z b) * Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q)
                        (inject_Z (Z.abs b) * Qabs (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q)
                        (inject_Z (Z.abs b) * planb3_dv_anchor xpi (- p)%Z (Z.of_nat q)) Hleg2 Hleg3)). }
  (* the full chain *)
  apply (Qle_trans _ (Qabs (inject_Z (a * Z.of_nat q + b * p))%Q)).
  - exact HL1.
  - apply (Qle_trans _ (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * xpi)
                             + inject_Z b * (inject_Z p - inject_Z (Z.of_nat q) * xpi))%Q)).
    + exact Hmid1.
    + apply (Qle_trans _ (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * xpi)%Q)
                        + Qabs (inject_Z b * (inject_Z p - inject_Z (Z.of_nat q) * xpi)%Q))%Q).
      * exact Htri.
      * apply Qplus_le_compat; [exact Hm1 | exact Hm2].
Defined.

(* Direction one of the closability report: the base face closes at    *)
(* the concrete non-1 anchors 2 and 1/2 (and at 1 for the transfer).   *)
Lemma supply3_anchor_htri_two : planb3_g2_htri_face (2 # 1)%Q.
Proof. exact (fun a b p q _ => supply3_anchor_htri_general (2 # 1)%Q a b p q). Defined.

Lemma supply3_anchor_htri_half : planb3_g2_htri_face (1 # 2)%Q.
Proof. exact (fun a b p q _ => supply3_anchor_htri_general (1 # 2)%Q a b p q). Defined.

Lemma supply3_anchor_htri_one : planb3_g2_htri_face (1 # 1)%Q.
Proof. exact (fun a b p q _ => supply3_anchor_htri_general (1 # 1)%Q a b p q). Defined.

(* Direction two: the x=1 anchor instance transfers back onto the base *)
(* carrier planb3_dv through the pointwise coincidence                 *)
(* planb3_g2_anchor_one (consistency of the anchor rebinding with the  *)
(* base face).                                                         *)
Lemma supply3_htri_back_transfer : forall (a b p : Z) (q : nat),
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * planb3_dv_anchor (1 # 1)%Q a b
      + inject_Z (Z.abs b) * planb3_dv_anchor (1 # 1)%Q (- p)%Z (Z.of_nat q))%Q) ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * planb3_dv a b
      + inject_Z (Z.abs b) * planb3_dv (- p)%Z (Z.of_nat q))%Q).
Proof.
  intros a b p q H.
  pose proof (qeqT_imp_qeq _ _ (planb3_g2_anchor_one a b)) as E1.
  pose proof (qeqT_imp_qeq _ _ (planb3_g2_anchor_one (- p)%Z (Z.of_nat q))) as E2.
  pose proof (supply3_qeq_le _ _ E1) as HL1.
  pose proof (supply3_qeq_le _ _ E2) as HL2.
  destruct H as [H].
  assert (Hq0 : (0 <= inject_Z (Z.of_nat q))%Q) by (unfold inject_Z, Qle; cbn; lia).
  assert (Hm0 : (0 <= inject_Z (Z.abs b))%Q).
  { pose proof (Qabs_nonneg (inject_Z b)%Q) as Habs0.
    pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)) as E.
    pose proof (supply3_qeq_ge (inject_Z (Z.abs b)) (Qabs (inject_Z b)) E) as Hle1.
    exact (Qle_trans 0%Q (Qabs (inject_Z b)) (inject_Z (Z.abs b)) Habs0 Hle1). }
  assert (Hs1 : (inject_Z (Z.of_nat q) * planb3_dv_anchor (1 # 1)%Q a b
                 <= inject_Z (Z.of_nat q) * planb3_dv a b)%Q)
    by (apply (supply3_qmult_le_compat_l (inject_Z (Z.of_nat q)) (planb3_dv_anchor (1 # 1)%Q a b) (planb3_dv a b) Hq0 HL1)).
  assert (Hs2 : (inject_Z (Z.abs b)
                   * planb3_dv_anchor (1 # 1)%Q (- p)%Z (Z.of_nat q)
                 <= inject_Z (Z.abs b) * planb3_dv (- p)%Z (Z.of_nat q))%Q)
    by (apply (supply3_qmult_le_compat_l (inject_Z (Z.abs b)) (planb3_dv_anchor (1 # 1)%Q (- p)%Z (Z.of_nat q)) (planb3_dv (- p)%Z (Z.of_nat q)) Hm0 HL2)).
  apply piu_mu_QleT_i.
  apply (Qle_trans _ (inject_Z (Z.of_nat q) * planb3_dv_anchor (1 # 1)%Q a b
                      + inject_Z (Z.abs b)
                        * planb3_dv_anchor (1 # 1)%Q (- p)%Z (Z.of_nat q))%Q).
  - exact H.
  - apply (Qle_trans _ (inject_Z (Z.of_nat q) * planb3_dv a b
                        + inject_Z (Z.abs b)
                          * planb3_dv_anchor (1 # 1)%Q (- p)%Z (Z.of_nat q))%Q).
    + apply Qplus_le_compat; [exact Hs1 | apply Qle_refl].
    + apply Qplus_le_compat; [apply Qle_refl | exact Hs2].
Defined.

(* ================================================================== *)
(* Section 3 (S3-3). The rebound spec faces (new Definitions, no       *)
(* claim) and their conditional machine companions.                    *)
(* ================================================================== *)

(* Half-margin datum (candidate premise shape): at some stage n >= 1   *)
(* the anchor residual plus HALF the scaled window fits inside the     *)
(* stage distance.  Specification face, honestly unproven here, no     *)
(* claim (planb4_l2_dv_cast.v:21-22 precedent).                        *)
Definition supply3_hexit_halfmargin_datum (xpi : Q) : Set :=
  forall (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun n : nat =>
      And ((1 <= n)%nat)
          (piu_mu_QleT
            ((Qabs (inject_Z b * xpi - inject_Z a)%Q
              + (1 # 2)%Q * (inject_Z (Z.abs b) * lw0m_e n))%Q)
            (Qabs (inject_Z b * lw0m_xL n - inject_Z a)%Q))).

(* Machine companion: the half-margin datum at stage n closes the      *)
(* half-slacked eventual bound at K := n (linear chain through the     *)
(* conjunct-2 tail control).  The datum itself is NOT supplied here.   *)
Lemma supply3_hexit_halfslack_close : forall (xpi : Q) (a b : Z) (n : nat),
  (1 <= n)%nat ->
  piu_mu_QleT
    ((Qabs (inject_Z b * xpi - inject_Z a)%Q
      + (1 # 2)%Q * (inject_Z (Z.abs b) * lw0m_e n))%Q)
    (Qabs (inject_Z b * lw0m_xL n - inject_Z a)%Q) ->
  sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
    piu_mu_QleT (Qabs (inject_Z b * xpi - inject_Z a)%Q)
                ((Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q
                  + (1 # 2)%Q * (inject_Z (Z.abs b) * lw0m_e n))%Q)).
Proof.
  intros xpi a b n Hn Hd. exists n. intros k Hk.
  destruct Hk as [Hkn]. destruct Hd as [Hd].
  destruct (supply3_hexit_rhs_tail_scaled a b n k Hn Hkn) as [Hc1 Hc2].
  destruct Hc2 as [Hc2].
  assert (HP : (0 <= inject_Z (Z.abs b) * lw0m_e n)%Q).
  { pose proof (Qabs_nonneg (inject_Z b)%Q) as Habs0.
    pose proof (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)) as Ez3.
    pose proof (supply3_qeq_ge (inject_Z (Z.abs b)) (Qabs (inject_Z b)) Ez3) as Hle3.
    assert (Hpb : (0 <= inject_Z (Z.abs b))%Q)
      by exact (Qle_trans 0%Q (Qabs (inject_Z b)) (inject_Z (Z.abs b)) Habs0 Hle3).
    assert (H0z2 : (0 * lw0m_e n == 0)%Q)
      by (unfold Qmult, Qeq; cbn; ring).
    pose proof (supply3_qeq_ge (0 * lw0m_e n) 0%Q H0z2) as Hzero2.
    pose proof (Qmult_le_compat_r 0%Q (inject_Z (Z.abs b)) (lw0m_e n) Hpb (supply3_lw0m_e_pos n)) as Hq0.
    exact (Qle_trans 0%Q (0 * lw0m_e n) (inject_Z (Z.abs b) * lw0m_e n) Hzero2 Hq0). }
  assert (Hlink : ((1 # 2)%Q * (inject_Z (Z.abs b) * lw0m_e n)
                   <= inject_Z (Z.abs b) * lw0m_e n)%Q).
  { pose proof (Qmult_le_compat_r (1 # 2)%Q 1%Q (inject_Z (Z.abs b) * lw0m_e n)
    ltac:(unfold Qle; cbn; lia) HP) as Hl.
    exact (Qle_trans ((1 # 2)%Q * (inject_Z (Z.abs b) * lw0m_e n))
                     (1%Q * (inject_Z (Z.abs b) * lw0m_e n))
                     (inject_Z (Z.abs b) * lw0m_e n) Hl
           (supply3_qeq_le (1%Q * (inject_Z (Z.abs b) * lw0m_e n))
              (inject_Z (Z.abs b) * lw0m_e n)
              (Qmult_1_l (inject_Z (Z.abs b) * lw0m_e n)))). }
  apply piu_mu_QleT_i. lra.
Defined.

(* Single-sided candidate face (new Definition, premise-carrying):     *)
(* under the residual-nonneg premise (a <= b*xpi) and the side premise *)
(* (b*xpi <= b*xL k at every stage) the exit bound closes at K := 0.   *)
(* The face shape is proven below; the PREMISES are the candidate      *)
(* content and are not claimed for the pi-limit anchor.                *)
Definition supply3_hexit_oneside_face (xpi : Q) : Set :=
  forall (a b : Z), piu_mu_ZleT 1 b ->
    piu_mu_QleT (inject_Z a) (inject_Z b * xpi)%Q ->
    (forall k : nat, piu_mu_QleT (inject_Z b * xpi) (inject_Z b * lw0m_xL k)) ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (planb3_dv_anchor xpi (- a)%Z b)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)).

(* Machine core of the single-sided face (all premises discharged).    *)
Lemma supply3_hexit_oneside_core : forall (xpi : Q) (a b : Z),
  piu_mu_ZleT 1 b ->
  piu_mu_QleT (inject_Z a) (inject_Z b * xpi)%Q ->
  (forall k : nat, piu_mu_QleT (inject_Z b * xpi) (inject_Z b * lw0m_xL k)) ->
  sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
    S02_CauchyComplete.QleT' (planb3_dv_anchor xpi (- a)%Z b)
      (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)).
Proof.
  intros xpi a b Hb Ha Hs. exists 0%nat. intros k Hk.
  pose proof (Hs k) as Hsk. destruct Hsk as [Hsk]. destruct Ha as [Ha].
  apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (supply3_anchor_exit_bridge xpi a b)) as Ebr.
  pose proof (supply3_qeq_le _ _ Ebr) as Hbr.
  assert (Hle : (inject_Z a <= inject_Z b * lw0m_xL k)%Q)
    by (apply (Qle_trans (inject_Z a) (inject_Z b * xpi)); assumption).
  assert (Hnn1 : (0 <= inject_Z b * xpi - inject_Z a)%Q) by lra.
  assert (Hnn2 : (0 <= inject_Z b * lw0m_xL k - inject_Z a)%Q) by lra.
  pose proof (supply3_qeq_le _ _ (Qabs_pos (inject_Z b * xpi - inject_Z a)%Q Hnn1)) as Hl1.
  pose proof (Qabs_ge (inject_Z b * lw0m_xL k - inject_Z a)%Q
    (inject_Z b * lw0m_xL k - inject_Z a)%Q (Qle_refl _)) as Hge.
  assert (Hmid : (inject_Z b * xpi - inject_Z a
                  <= inject_Z b * lw0m_xL k - inject_Z a)%Q) by lra.
  exact (Qle_trans (planb3_dv_anchor xpi (- a)%Z b)
                   (Qabs (inject_Z b * xpi - inject_Z a)%Q)
                   (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)
          Hbr
          (Qle_trans (Qabs (inject_Z b * xpi - inject_Z a)%Q)
                     (inject_Z b * xpi - inject_Z a)%Q
                     (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)
            Hl1
            (Qle_trans (inject_Z b * xpi - inject_Z a)%Q
                       (inject_Z b * lw0m_xL k - inject_Z a)%Q
                       (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)
              Hmid Hge))).
Defined.

(* The single-sided face closes (conditionally on its premises) at     *)
(* every anchor.                                                       *)
Lemma supply3_hexit_oneside_face_closed : forall xpi : Q,
  supply3_hexit_oneside_face xpi.
Proof. intro xpi. exact (supply3_hexit_oneside_core xpi). Defined.

(* The side premise is proved outright at the concrete anchor 0 (the   *)
(* sequence is positive and b >= 1): the anchor-0 face instance is     *)
(* discharged down to the residual-nonneg premise alone.               *)
Lemma supply3_hexit_oneside_zero_side : forall (b : Z), piu_mu_ZleT 1 b ->
  forall k : nat, piu_mu_QleT (inject_Z b * (0 # 1)%Q) (inject_Z b * lw0m_xL k).
Proof.
  intros b Hb k. apply piu_mu_QleT_i.
  assert (H0 : (inject_Z b * (0 # 1)%Q == 0)%Q)
    by (unfold inject_Z, Qmult, Qeq; cbn; ring).
  pose proof (supply3_qeq_le (inject_Z b * (0 # 1)%Q) 0%Q H0) as H1.
  pose proof (supply3_xL_pos k) as Hx. destruct Hx as [Hx].
  destruct Hb as [Hb1].
  assert (Hbpos : (0 <= inject_Z b)%Q).
  { pose proof (piu_mu_Zle_Qle 1 b Hb1) as Hq. destruct Hq as [Hq].
    assert (H01 : (0 <= inject_Z 1)%Q) by (unfold Qle; cbn; lia).
    exact (Qle_trans 0%Q (inject_Z 1)%Q (inject_Z b) H01 Hq). }
  exact (supply3_qmult_le_compat_l (inject_Z b) (0 # 1)%Q (lw0m_xL k) Hbpos Hx).
Defined.

Lemma supply3_hexit_oneside_zero : forall (a b : Z), piu_mu_ZleT 1 b ->
  piu_mu_QleT (inject_Z a) (inject_Z b * (0 # 1)%Q) ->
  sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
    S02_CauchyComplete.QleT' (planb3_dv_anchor (0 # 1)%Q (- a)%Z b)
      (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)).
Proof.
  intros a b Hb Ha.
  apply (supply3_hexit_oneside_core (0 # 1)%Q a b Hb Ha).
  exact (supply3_hexit_oneside_zero_side b Hb).
Defined.

(* ================================================================== *)
(* Section 4 (S3-4). The two-clause decomposition and the gap.        *)
(* ================================================================== *)

(* Clause 2, the witness leg: the pi escape-window instance at the     *)
(* lic window.  lw4c_pi_lic_face_witness (Lw4cPiLicFaceNonempty.v:67)  *)
(* is used; its chain is proved axiom-free (Print Assumptions          *)
(* Closed).  The window                                                *)
(* lw4c_pi_win is definitionally lw0m_e (LW4EPiContrast.v:51).         *)
Lemma supply3_escape_window_pi : lic_escape_window lw0m_xL lw0m_e.
Proof.
  intro q. destruct (lw4c_pi_lic_face_witness q) as [n [Hn1 Hlt]].
  exists n. split; assumption.
Defined.

(* Clause 1, the machine side: an explicit per-(a,b) witness datum at  *)
(* stage n (anchor residual plus one full scaled window inside the     *)
(* stage distance) closes the eventual exit bound at K := n, through   *)
(* the S3-1 scaled tail control.                                       *)
Lemma supply3_hexit_at_witness : forall (xpi : Q) (a b : Z) (n : nat),
  (1 <= n)%nat ->
  piu_mu_QleT
    ((Qabs (inject_Z b * xpi - inject_Z a)%Q
      + inject_Z (Z.abs b) * lw0m_e n)%Q)
    (Qabs (inject_Z b * lw0m_xL n - inject_Z a)%Q) ->
  sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
    S02_CauchyComplete.QleT' (planb3_dv_anchor xpi (- a)%Z b)
      (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)).
Proof.
  intros xpi a b n Hn Hw. exists n. intros k Hk.
  destruct Hk as [Hkn]. destruct Hw as [Hw].
  destruct (supply3_hexit_rhs_tail_scaled a b n k Hn Hkn) as [Hc1 Hc2].
  destruct Hc2 as [Hc2].
  apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (supply3_anchor_exit_bridge xpi a b)) as Ebr.
  pose proof (supply3_qeq_le _ _ Ebr) as Hbr.
  assert (Hkey : (Qabs (inject_Z b * xpi - inject_Z a)%Q
                  <= Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)%Q) by lra.
  exact (Qle_trans (planb3_dv_anchor xpi (- a)%Z b)
                   (Qabs (inject_Z b * xpi - inject_Z a)%Q)
                   (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)
          Hbr Hkey).
Defined.

(* The universal witness-datum supply (candidate premise shape at the  *)
(* concrete pi sequence): specification face, honestly unproven, NO    *)
(* claim.  This is the registered gap GAP-[PI-SUPPLY]-[1]: the datum   *)
(* fails in the far-side direction for a below-approaching carrier     *)
(* and the anchor-realization semantics at the limit is the open       *)
(* rebinding design question (planb4_l4_fourslots.v:118-129 mirror is  *)
(* uncompiled on the LIVE tree).  The refutation face belongs to the   *)
(* upstream adjudication record and is not re-derived here.            *)
Definition supply3_hexit_witness_datum_face (xpi : Q) : Set :=
  forall (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun n : nat =>
      And ((1 <= n)%nat)
          (piu_mu_QleT
            ((Qabs (inject_Z b * xpi - inject_Z a)%Q
              + inject_Z (Z.abs b) * lw0m_e n)%Q)
            (Qabs (inject_Z b * lw0m_xL n - inject_Z a)%Q))).

(* The post-rebinding universal exit face at the concrete sequence:    *)
(* specification face, honestly unproven, NO claim (the gap shape      *)
(* itself, isolated).                                                  *)
Definition supply3_hexit_universal_face (xpi : Q) : Set :=
  forall (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (planb3_dv_anchor xpi (- a)%Z b)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a)%Q)).

(* ================================================================== *)
(* Section 5. Assumption audit over every member of this module.       *)
(* ================================================================== *)

Print Assumptions supply3_qeq_le.
Print Assumptions supply3_qeq_ge.
Print Assumptions supply3_qmult_le_compat_l.
Print Assumptions supply3_qlet_qeq_r.
Print Assumptions supply3_qabs_qeq.
Print Assumptions supply3_qmult_lt_r.
Print Assumptions supply3_qdiv_mul_cancel.
Print Assumptions supply3_qinv_pos.
Print Assumptions supply3_lp_odd_zero.
Print Assumptions supply3_xL_pos.
Print Assumptions supply3_lw0m_e_pos.
Print Assumptions supply3_lw0m_tail_slot.
Print Assumptions supply3_hexit_rhs_tail_scaled.
Print Assumptions supply3_hexit_vanish_scaled.
Print Assumptions supply3_anchor_exit_bridge.
Print Assumptions supply3_anchor_opp_bridge.
Print Assumptions supply3_anchor_htri_identity.
Print Assumptions supply3_anchor_htri_general.
Print Assumptions supply3_anchor_htri_two.
Print Assumptions supply3_anchor_htri_half.
Print Assumptions supply3_anchor_htri_one.
Print Assumptions supply3_htri_back_transfer.
Print Assumptions supply3_hexit_halfmargin_datum.
Print Assumptions supply3_hexit_halfslack_close.
Print Assumptions supply3_hexit_oneside_face.
Print Assumptions supply3_hexit_oneside_core.
Print Assumptions supply3_hexit_oneside_face_closed.
Print Assumptions supply3_hexit_oneside_zero_side.
Print Assumptions supply3_hexit_oneside_zero.
Print Assumptions supply3_escape_window_pi.
Print Assumptions supply3_hexit_at_witness.
Print Assumptions supply3_hexit_witness_datum_face.
Print Assumptions supply3_hexit_universal_face.
