(* ========================================================================= *)
(* Module   : lw0leaf_lw02                                                   *)
(* Mission. From a metric band on a rational q (uniform QleT' control of     *)
(*   |projT1 real_pi_geom m - q| by delta + eps over all large m) this       *)
(*   module derives the explicit two-sided rational band 3 - delta < q <     *)
(*   10/3 + delta, the right-edge weakening QleT' q (10/3 + delta), the      *)
(*   positivity corollary 0 < q for delta < 3, and the converse window       *)
(*   bridge that turns a pointwise window plus a tail bound into a metric    *)
(*   band.                                                                   *)
(* Dependencies. lw0leaf_lw01 (Q comparison and Qabs microtools),            *)
(*   S01_BaseRing (NatLe, And), S02_CauchyComplete (QltT, QleT' and their    *)
(*   comparison bridges), S03_QExp (real_metric, real_const),                *)
(*   S10_KVQuantTrig (real_pi_geom with its two-sided bounds), PiEnvelope,   *)
(*   UpReqIrrationalCriterion (lic_metric_proj), UpReqAltSumPos,             *)
(*   LW2TrigBridge, LW0MLicBridge (lw0m_xL, lw0m_e, lw0m_tail_bounded_pi),   *)
(*   LW0PiIrrational; Stdlib QArith.QArith, QArith.Qabs, QArith.Qminmax,     *)
(*   Lia, ZArith.                                                            *)
(* References. Rational-band block of the pi separation piece, source lines  *)
(*   442-676; the unconditional two-sided bounds real_pi_geom_gt_three and   *)
(*   real_pi_geom_lt_ten_thirds of S10_KVQuantTrig.                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" lw0leaf_lw02.v *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
Require Export lw0leaf_lw01.

(* ========================================================================= *)
(* Gap G3: zero-premise re-supply of the rational band around q.             *)
(*   Assume a metric band on q: for every eps > 0 there is an index N with   *)
(*   QleT' (Qabs (projT1 real_pi_geom m - q)) (delta + eps) for all m >= N.  *)
(*   Since the two-sided bounds real_pi_geom_gt_three and                    *)
(*   real_pi_geom_lt_ten_thirds of S10_KVQuantTrig hold unconditionally,     *)
(*   this yields the explicit rational band 3 - delta < q < 10/3 + delta     *)
(*   without any real_eq guard premise.  The Q comparison toolkit of         *)
(*   lw0leaf_lw01 is reused inside the proofs; exit positions carry the      *)
(*   QltT and QleT' faces.                                                   *)
(* ========================================================================= *)

(* Two-sided extraction from a Qabs upper bound: the Qle twin of            *)
(* leibsep_qabs_low.                                                        *)
Lemma leibsep_qabs_le_two : forall d t : Q,
  Qle (Qabs d) t -> And (QleT' d t) (QleT' (- t) d).
Proof.
  intros d t H.
  destruct (Qlt_le_dec d 0) as [Hd | Hd].
  - assert (Habs : Qabs d == (- d)%Q)
      by (apply Qabs_neg; apply Qlt_le_weak; exact Hd).
    rewrite Habs in H. split.
    + exact (Qle_to_QleT' _ _ (Qle_trans d (- d)%Q t
               (Qle_trans d 0 (- d)%Q (Qlt_le_weak d 0 Hd)
                  (Qopp_le_compat d 0 (Qlt_le_weak d 0 Hd))) H)).
    + exact (Qle_to_QleT' _ _ (leibsep_qle_wd2 (Qopp t) (Qopp (Qopp d)) (Qopp t) d
               (Qeq_refl (Qopp t)) (Qopp_involutive d)
               (Qopp_le_compat (- d)%Q t H))).
  - assert (Habs : Qabs d == d) by (apply Qabs_pos; exact Hd).
    rewrite Habs in H. split.
    + exact (Qle_to_QleT' _ _ H).
    + exact (Qle_to_QleT' _ _ (Qle_trans (- t)%Q 0 d
               (Qopp_le_compat 0 t (Qle_trans 0 d t Hd H)) Hd)).
Defined.

(* Main G3 result: a metric band implies the two-sided rational band        *)
(*   3 - delta < q < 10/3 + delta, in slack form on both edges.  The two    *)
(*   pi bounds enter unconditionally; the band premise is assumed inside a  *)
(*   decidable branch.  The witness index is the pointwise maximum of the   *)
(*   four indices involved.                                                 *)
Lemma leibsep_q_band :
  forall (q delta : Q),
    QltT 0 delta ->
    (forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall m : nat, NatLe N m ->
        QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (delta + eps)%Q)) ->
    And (QltT (3 - delta)%Q q) (QltT q (10 / 3 + delta)%Q).
Proof.
  intros q delta Hdel Hband.
  destruct real_pi_geom_gt_three as [eps3 [Heps3 [N3 HN3]]].
  destruct real_pi_geom_lt_ten_thirds as [eps10 [Heps10 [N10 HN10]]].
  assert (He3 : Qlt 0 (eps3 * (1 # 2))%Q).
  { assert (H3 : Qlt 0 eps3) by (apply QltT_to_Qlt; exact Heps3).
    pose proof (leibsep_qlt_of_half eps3 H3) as Hp.
    exact (leibsep_qlt_wd2 0 ((1 # 2) * eps3) 0 (eps3 * (1 # 2))
             (Qeq_refl 0) (Qmult_comm (1 # 2) eps3) Hp). }
  destruct (Hband (eps3 * (1 # 2))%Q) as [Nb1 Hb1].
  { apply Qlt_to_QltT. exact He3. }
  assert (He10 : Qlt 0 (eps10 * (1 # 2))%Q).
  { assert (H10 : Qlt 0 eps10) by (apply QltT_to_Qlt; exact Heps10).
    pose proof (leibsep_qlt_of_half eps10 H10) as Hp.
    exact (leibsep_qlt_wd2 0 ((1 # 2) * eps10) 0 (eps10 * (1 # 2))
             (Qeq_refl 0) (Qmult_comm (1 # 2) eps10) Hp). }
  destruct (Hband (eps10 * (1 # 2))%Q) as [Nb2 Hb2].
  { apply Qlt_to_QltT. exact He10. }
  assert (HMb1 : (Nb1 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans Nb1 (Nat.max Nb1 N3)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_l Nb1 N3)
             (Nat.le_max_l (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  assert (HM3 : (N3 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans N3 (Nat.max Nb1 N3)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_r Nb1 N3)
             (Nat.le_max_l (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  assert (HMb2 : (Nb2 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans Nb2 (Nat.max Nb2 N10)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_l Nb2 N10)
             (Nat.le_max_r (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  assert (HM10 : (N10 <= Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))%nat).
  { apply (Nat.le_trans N10 (Nat.max Nb2 N10)
             (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
             (Nat.le_max_r Nb2 N10)
             (Nat.le_max_r (Nat.max Nb1 N3) (Nat.max Nb2 N10))). }
  pose proof (HN3 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
              (NatLe_lift _ _ HM3)) as Hpi3.
  cbn [projT1 real_const] in Hpi3.
  pose proof (QltT_to_Qlt _ _ Hpi3) as Hpi3'.
  pose proof (QltT_to_Qlt _ _ Heps3) as Heps3'.
  destruct (leibsep_qabs_le_two _ _
             (QleT'_to_Qle _ _
                (Hb1 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
                   (NatLe_lift _ _ HMb1)))) as [Hb1a Hb1b].
  pose proof (HN10 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
              (NatLe_lift _ _ HM10)) as Hpi10.
  cbn [projT1 real_const] in Hpi10.
  pose proof (QltT_to_Qlt _ _ Hpi10) as Hpi10'.
  pose proof (QltT_to_Qlt _ _ Heps10) as Heps10'.
  destruct (leibsep_qabs_le_two _ _
             (QleT'_to_Qle _ _
                (Hb2 (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))
                   (NatLe_lift _ _ HMb2)))) as [Hb2a Hb2b].
  split.
  - apply Qlt_to_QltT.
    apply (leibsep_qlt_of_minus (3 - delta)%Q q).
    pose proof (leibsep_qlt_minus _ _ Hpi3') as HX.
    pose proof (leibsep_qle_minus _ _ (QleT'_to_Qle _ _ Hb1a)) as HY.
    pose proof (leibsep_qlt_of_half eps3 Heps3') as Hh.
    assert (E1 : ((1 # 2) * eps3
                  + (((projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - 3) - eps3)
                     + (delta + eps3 * (1 # 2)
                        - (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))))%Q
                 == (q - (3 - delta))%Q) by ring.
    apply (leibsep_qlt_wd2 0
             ((1 # 2) * eps3
              + (((projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - 3) - eps3)
                 + (delta + eps3 * (1 # 2)
                    - (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))))%Q
             0 (q - (3 - delta))%Q (Qeq_refl 0) E1).
    exact (leibsep_qlt_sum _ _ Hh (leibsep_qlt_sum_weak _ _ HX HY)).
  - apply Qlt_to_QltT.
    apply (leibsep_qlt_of_minus q (10 / 3 + delta)%Q).
    pose proof (leibsep_qlt_minus _ _ Hpi10') as HX.
    assert (Hb2b' : Qle (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)))%Q
                      (delta + eps10 * (1 # 2))%Q).
    { assert (H1 : Qle (- (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))
                     (delta + eps10 * (1 # 2))%Q)
        by exact (leibsep_qle_opp_swap (delta + eps10 * (1 # 2))
                    (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q)%Q (QleT'_to_Qle _ _ Hb2b)).
      assert (E0 : (Qopp (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))%Q
                   == (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)))%Q) by ring.
      exact (leibsep_qle_wd2 (Qopp (projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10)) - q))
               (delta + eps10 * (1 # 2))%Q
               (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))) (delta + eps10 * (1 # 2))%Q
               E0 (Qeq_refl (delta + eps10 * (1 # 2))%Q) H1). }
    pose proof (leibsep_qle_minus _ _ Hb2b') as HY.
    pose proof (leibsep_qlt_of_half eps10 Heps10') as Hh.
    assert (E2 : ((1 # 2) * eps10
                  + (((10 / 3 - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))) - eps10)
                     + (delta + eps10 * (1 # 2)
                        - (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))))))%Q
                 == ((10 / 3 + delta) - q)%Q) by ring.
    apply (leibsep_qlt_wd2 0
             ((1 # 2) * eps10
              + (((10 / 3 - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))) - eps10)
                 + (delta + eps10 * (1 # 2)
                    - (q - projT1 real_pi_geom (Nat.max (Nat.max Nb1 N3) (Nat.max Nb2 N10))))))%Q
             0 ((10 / 3 + delta) - q)%Q (Qeq_refl 0) E2).
    exact (leibsep_qlt_sum _ _ Hh (leibsep_qlt_sum_weak _ _ HX HY)).
Defined.

(* Right-edge weakening (consumed by the G4b block):                        *)
(*   q < 10/3 + delta implies QleT' q (10/3 + delta).                       *)
Lemma leibsep_q_band_upper_QleT' : forall (q delta : Q),
  QltT 0 delta ->
  (forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m : nat, NatLe N m ->
      QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (delta + eps)%Q)) ->
  QleT' q (10 / 3 + delta)%Q.
Proof.
  intros q delta Hdel Hband.
  destruct (leibsep_q_band q delta Hdel Hband) as [_ Hhi].
  apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hhi.
Defined.

(* Left-edge corollary, positivity half:                                    *)
(*   delta < 3 together with a metric band imply 0 < q.                     *)
Lemma leibsep_q_band_pos : forall (q delta : Q),
  QltT delta 3 -> QltT 0 delta ->
  (forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m : nat, NatLe N m ->
      QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (delta + eps)%Q)) ->
  QltT 0 q.
Proof.
  intros q delta Hd3 Hdel Hband.
  destruct (leibsep_q_band q delta Hdel Hband) as [Hlo _].
  apply Qlt_to_QltT.
  pose proof (QltT_to_Qlt _ _ Hlo) as Hlo'.
  pose proof (QltT_to_Qlt _ _ Hd3) as Hd3'.
  exact (Qlt_trans 0 (3 - delta)%Q q (leibsep_qlt_minus _ _ Hd3') Hlo').
Defined.

(* Window bridge: a Q-level pointwise window at N, together with the        *)
(*   unconditional tail control lw0m_tail_bounded_pi, implies a metric      *)
(*   band.  This is the zero-premise supply shape of the band premise of    *)
(*   the main result; inner and outer consumers can feed it directly.       *)
Lemma leibsep_metric_band_of_window : forall (q w : Q) (N : nat),
  (1 <= N)%nat ->
  QltT (Qabs ((lw0m_xL N - q)%Q)) w ->
  forall eps : Q, QltT 0 eps ->
  sigT (fun N2 : nat => forall m : nat, NatLe N2 m ->
    QleT' (Qabs ((projT1 real_pi_geom m - q)%Q)) (w + lw0m_e N + eps)%Q).
Proof.
  intros q w N HN1 Hwin eps Heps.
  destruct (leibsep_metric_pi_transport q eps Heps) as [Nr HNr].
  exists (Nat.max N Nr). intros m Hm.
  assert (HmN : (N <= m)%nat).
  { pose proof (NatLe_drop (Nat.max N Nr) m Hm) as Hmax.
    apply (Nat.le_trans N (Nat.max N Nr) m (Nat.le_max_l N Nr) Hmax). }
  assert (HmNr : (Nr <= m)%nat).
  { pose proof (NatLe_drop (Nat.max N Nr) m Hm) as Hmax.
    apply (Nat.le_trans Nr (Nat.max N Nr) m (Nat.le_max_r N Nr) Hmax). }
  pose proof (HNr m (NatLe_lift _ _ HmNr)) as Htr.
  pose proof (QltT_to_Qlt _ _ Htr) as Htr'.
  pose proof (QltT_to_Qlt _ _ Hwin) as Hwin'.
  assert (Htail : Qlt (Qabs ((lw0m_xL m - lw0m_xL N)%Q)) (lw0m_e N)).
  { apply QltT_to_Qlt. exact (lw0m_tail_bounded_pi N m HN1 HmN). }
  assert (Htri : Qle (Qabs ((lw0m_xL m - q)%Q)) (w + lw0m_e N)%Q).
  { assert (Ht0 : Qle (Qabs (((lw0m_xL N - q) + (lw0m_xL m - lw0m_xL N))%Q))
                      (Qabs ((lw0m_xL N - q)%Q)
                       + Qabs ((lw0m_xL m - lw0m_xL N)%Q)))
      by apply Qabs_triangle.
    assert (HabsEq : Qabs (((lw0m_xL N - q) + (lw0m_xL m - lw0m_xL N))%Q)
                   == Qabs ((lw0m_xL m - q)%Q))
      by (apply Qabs_wd; ring).
    rewrite HabsEq in Ht0.
    pose proof (proj2 (Qplus_le_l (Qabs ((lw0m_xL N - q)%Q)) w
                        (Qabs ((lw0m_xL m - lw0m_xL N)%Q)))
                 (Qlt_le_weak _ _ Hwin')) as H3a.
    pose proof (proj2 (Qplus_lt_r (Qabs ((lw0m_xL m - lw0m_xL N)%Q))
                        (lw0m_e N) w) Htail) as H3b.
    exact (Qlt_le_weak _ _
             (Qle_lt_trans (Qabs ((lw0m_xL m - q)%Q)) _ _
               Ht0 (Qle_lt_trans _ _ _ H3a H3b))). }
  apply (qleT'_trans (Qabs ((projT1 real_pi_geom m - q)%Q))
                     (projT1 (real_metric real_pi_geom (real_const q)) m)
                     (w + lw0m_e N + eps)%Q).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply (lic_metric_proj real_pi_geom q m).
  - apply Qle_to_QleT'.
    destruct (leibsep_qabs_le_two
                (projT1 (real_metric real_pi_geom (real_const q)) m
                 - Qabs ((lw0m_xL m - q)%Q))%Q eps (Qlt_le_weak _ _ Htr')) as [Hd1 Hd2].
    pose proof (leibsep_qle_minus _ _ (QleT'_to_Qle _ _ Hd1)) as Hp.
    assert (E : ((Qabs ((lw0m_xL m - q)%Q) + eps)
                 - projT1 (real_metric real_pi_geom (real_const q)) m)%Q
                == (eps - (projT1 (real_metric real_pi_geom (real_const q)) m
                           - Qabs ((lw0m_xL m - q)%Q)))%Q) by ring.
    apply (Qle_trans _ (Qabs ((lw0m_xL m - q)%Q) + eps)%Q _).
    + apply (leibsep_qle_of_minus _ _). rewrite E. exact Hp.
    + exact (proj2 (Qplus_le_l (Qabs ((lw0m_xL m - q)%Q))
                     (w + lw0m_e N)%Q eps) Htri).
Defined.
