(* ========================================================================= *)
(* Module   : lw0leaf_lw10                                                   *)
(* Mission. Shore landing for the separation of the geometric pi sequence    *)
(*   from rational bounds near 10/3: a positive slack turns a non-strict     *)
(*   bound into a strict window (leibsep_leT'_add_ltT); the gate = false     *)
(*   branch relays the non-strict window into a metric band                  *)
(*   (leibsep_closedband_of_gate_false); the upper leg combines the band,    *)
(*   the vanish budget and the strict gap witness into q <= 10/3             *)
(*   (leibsep_shore_q_le_ten_thirds); the lower leg adds the 3 < pi bound    *)
(*   to force 0 < q (leibsep_shore_q_pos), supported by the standalone       *)
(*   budget algebra (leibsep_shore_W_le), the real-const gap fold            *)
(*   (leibsep_shore_gap_of_wit) and the gap-to-bound step                    *)
(*   (leibsep_shore_gap_upper).                                              *)
(* Dependencies. lw0leaf_lw01 (leibsep_gate_open, leibsep_qlt_wd2),          *)
(*   lw0leaf_lw02 (leibsep_metric_band_of_window), lw0leaf_lw07              *)
(*   (leibsep_abs_ge_self, leibsep_abs_ge_opp), lw0leaf_lw08                 *)
(*   (leibsep_gate_open_false, leibsep_qeq_le); upstream requires of the     *)
(*   source preamble: Stdlib QArith, Lia, ZArith; S01_BaseRing,              *)
(*   S02_CauchyComplete, S03_QExp, S10_KVQuantTrig, PiEnvelope,              *)
(*   UpReqIrrationalCriterion, UpReqAltSumPos, LW2TrigBridge,                *)
(*   LW0MLicBridge, LW0PiIrrational.                                         *)
(* References. The shore assembly cluster of the LW0LeibSeparation           *)
(*   monolith, source lines 3385-3775.                                       *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> ""       *)
(*   lw0leaf_lw10.v                                                          *)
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
Require Export lw0leaf_lw02.
Require Export lw0leaf_lw07.
Require Export lw0leaf_lw08.


(* ---------- Section 1: slack tooth, closed-branch window bridge, shore upper bound ---------- *)

(* Brick A: a non-strict upper bound plus a positive slack gives a strict window. *)
Lemma leibsep_leT'_add_ltT : forall x A s : Q,
  QleT' x A -> QltT 0 s -> QltT x (A + s)%Q.
Proof.
  intros x A s Hle Hs.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans x A (A + s)%Q).
  - exact (QleT'_to_Qle x A Hle).
  - apply (leibsep_qlt_wd2 (0 + A)%Q (s + A)%Q A (A + s)%Q).
    + apply Qplus_0_l.
    + ring.
    + apply (Qplus_lt_l 0 s A).
      apply QltT_to_Qlt. exact Hs.
Defined.

(* Brick B: on the gate = false branch, the non-strict window plus the
   Brick A tooth relays onto the metric band of the window bridge. *)
Lemma leibsep_closedband_of_gate_false :
  forall (q : Q) (N : nat) (c0 s eps : Q),
    (1 <= N)%nat ->
    leibsep_gate_open q N c0 = false ->
    QltT 0 s -> QltT 0 eps ->
    sigT (fun N2 : nat => forall m : nat, NatLe N2 m ->
      QleT' (Qabs ((projT1 real_pi_geom m - q)%Q))
            ((lw0m_e N + 2 * c0 + s + lw0m_e N + eps)%Q)).
Proof.
  intros q N c0 s eps HN1 Hgate Hs Heps.
  pose proof (leibsep_gate_open_false q N c0 Hgate) as Hwin0.
  destruct (leibsep_metric_band_of_window q
             ((lw0m_e N + 2 * c0) + s)%Q N HN1
             (leibsep_leT'_add_ltT _ _ _ Hwin0 Hs) eps Heps) as [N2 HN2].
  exists N2. exact HN2.
Defined.

(* Brick C: shore upper leg: the metric band, a budget W <= eps0 and the
   point bound below (10/3 - eps0) give q <= 10/3; absolute value splitting
   via abs-ge-self plus plus-compatibility, with no inversion on QleT'. *)
Lemma leibsep_shore_upper :
  forall (q W eps0 : Q) (m0 : nat),
    QleT' (Qabs ((projT1 real_pi_geom m0 - q)%Q)) W ->
    QleT' (projT1 real_pi_geom m0) ((10 / 3)%Q - eps0)%Q ->
    QleT' W eps0 ->
    QleT' q (10 / 3)%Q.
Proof.
  intros q W eps0 m0 Hband Hpi HW.
  pose proof (QleT'_to_Qle _ _ Hband) as Hband'.
  pose proof (QleT'_to_Qle _ _ Hpi) as Hpi'.
  pose proof (QleT'_to_Qle _ _ HW) as HW'.
  assert (Hneg : (q - projT1 real_pi_geom m0)%Q
                 == (-(projT1 real_pi_geom m0 - q))%Q) by ring.
  assert (Habsopp : Qabs ((q - projT1 real_pi_geom m0)%Q)
                    == Qabs ((projT1 real_pi_geom m0 - q)%Q)).
  { rewrite Hneg. apply Qabs_opp. }
  assert (Hz : ((10 / 3)%Q - eps0 + eps0)%Q == (10 / 3)%Q) by ring.
  assert (Hsplit : q == (projT1 real_pi_geom m0
                         + (q - projT1 real_pi_geom m0))%Q) by ring.
  assert (Hst1 : (projT1 real_pi_geom m0 + (q - projT1 real_pi_geom m0))%Q
                 <= (projT1 real_pi_geom m0
                     + Qabs ((projT1 real_pi_geom m0 - q)%Q))%Q).
  { apply (Qplus_le_compat (projT1 real_pi_geom m0) (projT1 real_pi_geom m0)
             (q - projT1 real_pi_geom m0)%Q
             (Qabs ((projT1 real_pi_geom m0 - q)%Q))).
    - apply Qle_refl.
    - apply (Qle_trans (q - projT1 real_pi_geom m0)%Q
               (Qabs ((q - projT1 real_pi_geom m0)%Q))
               (Qabs ((projT1 real_pi_geom m0 - q)%Q))).
      + exact (QleT'_to_Qle _ _ (leibsep_abs_ge_self
                                  (q - projT1 real_pi_geom m0)%Q)).
      + rewrite Habsopp. apply Qle_refl. }
  assert (Hst2 : (projT1 real_pi_geom m0
                  + Qabs ((projT1 real_pi_geom m0 - q)%Q))%Q
                 <= (projT1 real_pi_geom m0 + W)%Q).
  { apply (Qplus_le_compat (projT1 real_pi_geom m0) (projT1 real_pi_geom m0)
             (Qabs ((projT1 real_pi_geom m0 - q)%Q)) W).
    - apply Qle_refl.
    - exact Hband'. }
  assert (Hfin : (projT1 real_pi_geom m0 + W)%Q <= (10 / 3)%Q).
  { apply (Qle_trans _ ((10 / 3)%Q - eps0 + eps0)%Q).
    - apply (Qplus_le_compat (projT1 real_pi_geom m0)
               ((10 / 3)%Q - eps0)%Q W eps0).
      + exact Hpi'.
      + exact HW'.
    - rewrite Hz. apply Qle_refl. }
  apply Qle_to_QleT'.
  rewrite Hsplit.
  apply (Qle_trans _
          (projT1 real_pi_geom m0
           + Qabs ((projT1 real_pi_geom m0 - q)%Q))%Q).
  - exact Hst1.
  - apply (Qle_trans _ (projT1 real_pi_geom m0 + W)%Q).
    + exact Hst2.
    + exact Hfin.
Defined.

(* Brick D: real-const projection fold on the strict gap witness
   (from the real_lt witness form to the Q-level gap). *)
Lemma leibsep_shore_gap_of_wit :
  forall (eps0 : Q) (N0 : nat),
    (forall n : nat, NatLe N0 n ->
       QltT eps0 (projT1 (real_const (10 / 3)) n
                  - projT1 real_pi_geom n)%Q) ->
    forall m : nat, (N0 <= m)%nat ->
    QltT eps0 ((10 / 3)%Q - projT1 real_pi_geom m)%Q.
Proof.
  intros eps0 N0 H m Hm.
  pose proof (H m (NatLe_lift N0 m Hm)) as Hq.
  change (projT1 (real_const (10 / 3)) m) with (10 / 3)%Q in Hq.
  exact Hq.
Defined.

Print Assumptions leibsep_leT'_add_ltT.
Print Assumptions leibsep_closedband_of_gate_false.
Print Assumptions leibsep_shore_upper.
Print Assumptions leibsep_shore_gap_of_wit.

(* ---------- Section 2: shore assembly: window budget, gap bridge, shore legs ---------- *)

(* Brick E: window budget: a vanish tail bound e N < eps0/4 forces the
   closed-branch total width W below eps0 (multiplicative Qmake literals
   throughout). *)
Lemma leibsep_shore_W_le : forall eN eps0 : Q,
  QltT eN (eps0 * (1 # 4))%Q ->
  QleT' (eN + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8)) + eN + (eps0 * (1 # 8)))%Q eps0.
Proof.
  intros eN eps0 H4.
  pose proof (QltT_to_Qlt eN (eps0 * (1 # 4))%Q H4) as H4'.
  assert (H2e : Qlt (eN + eN)%Q (eps0 * (1 # 4) + eps0 * (1 # 4))%Q)
    by exact (Qplus_lt_compat eN (eps0 * (1 # 4))%Q eN (eps0 * (1 # 4))%Q H4' H4').
  assert (H2lt : Qlt (2 * eN)%Q (eps0 * (1 # 2))%Q).
  { apply (leibsep_qlt_wd2 (eN + eN)%Q (eps0 * (1 # 4) + eps0 * (1 # 4))%Q
             (2 * eN)%Q (eps0 * (1 # 2))%Q).
    - ring.
    - ring.
    - exact H2e. }
  assert (Hstep : Qlt (2 * eN + eps0 * (1 # 2))%Q (eps0 * (1 # 2) + eps0 * (1 # 2))%Q).
  { apply (Qplus_lt_le_compat (2 * eN)%Q (eps0 * (1 # 2))%Q
             (eps0 * (1 # 2))%Q (eps0 * (1 # 2))%Q H2lt).
    apply Qle_refl. }
  apply Qle_to_QleT'.
  apply (Qle_trans _ (2 * eN + eps0 * (1 # 2))%Q).
  - apply leibsep_qeq_le. ring.
  - apply (Qle_trans _ (eps0 * (1 # 2) + eps0 * (1 # 2))%Q).
    + apply Qlt_le_weak. exact Hstep.
    + apply leibsep_qeq_le. ring.
Defined.

(* Brick F: strict gap witness to the Q-level upper bound of the sequence point. *)
Lemma leibsep_shore_gap_upper : forall eps0 x y : Q,
  QltT eps0 (x - y)%Q -> QleT' y (x - eps0)%Q.
Proof.
  intros eps0 x y H.
  pose proof (QltT_to_Qlt eps0 (x - y)%Q H) as Hq.
  assert (H1 : Qlt (eps0 + y)%Q ((x - y) + y)%Q)
    by exact (proj2 (Qplus_lt_l eps0 (x - y)%Q y) Hq).
  assert (H2 : Qlt (y + eps0)%Q x%Q).
  { apply (leibsep_qlt_wd2 (eps0 + y)%Q ((x - y) + y)%Q (y + eps0)%Q x%Q).
    - ring.
    - ring.
    - exact H1. }
  assert (H3 : Qlt (y + eps0)%Q ((x - eps0) + eps0)%Q).
  { apply (leibsep_qlt_wd2 (y + eps0)%Q x%Q (y + eps0)%Q ((x - eps0) + eps0)%Q).
    - apply Qeq_refl.
    - ring.
    - exact H2. }
  apply Qle_to_QleT'.
  apply Qlt_le_weak.
  exact (proj1 (Qplus_lt_l y (x - eps0)%Q eps0) H3).
Defined.

(* Brick G: shore landing, upper leg: gap witness, vanish budget and the
   closed gate-false window force q <= 10/3. *)
Lemma leibsep_shore_q_le_ten_thirds :
  forall (q eps0 : Q) (N0 Nv : nat),
    QltT 0 eps0 ->
    (forall n : nat, NatLe N0 n ->
       QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
    (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
    leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q = false ->
    QleT' q (10 / 3)%Q.
Proof.
  intros q eps0 N0 Nv Hpos Hgap Hvan Hgate.
  assert (HNw1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hpos8 : QltT 0 (eps0 * (1 # 8))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 8)%Q).
    - apply QltT_to_Qlt. exact Hpos.
    - compute. reflexivity. }
  destruct (leibsep_closedband_of_gate_false q (Nat.max Nv 1) (eps0 * (1 # 8))%Q
             (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q HNw1 Hgate Hpos8 Hpos8) as [N2 HN2].
  pose proof (Hvan (Nat.max Nv 1) (Nat.le_max_l Nv 1)) as HvNw.
  pose proof (leibsep_shore_W_le (lw0m_e (Nat.max Nv 1)) eps0 HvNw) as HW.
  assert (Hm2 : (N2 <= Nat.max N2 (Nat.max N0 1))%nat) by lia.
  assert (Hm0 : (N0 <= Nat.max N2 (Nat.max N0 1))%nat) by lia.
  pose proof (HN2 (Nat.max N2 (Nat.max N0 1))
              (NatLe_lift N2 (Nat.max N2 (Nat.max N0 1)) Hm2)) as Hband.
  pose proof (leibsep_shore_gap_of_wit eps0 N0 Hgap
              (Nat.max N2 (Nat.max N0 1)) Hm0) as Hgapm.
  pose proof (leibsep_shore_gap_upper eps0 (10 / 3)%Q
              (projT1 real_pi_geom (Nat.max N2 (Nat.max N0 1))) Hgapm) as Hpi.
  exact (leibsep_shore_upper q _ eps0 (Nat.max N2 (Nat.max N0 1)) Hband Hpi HW).
Defined.

(* Brick H: shore landing, lower leg: the same budget plus the 3 < pi bound
   forces 0 < q (the gap witness itself pins eps0 < 3). *)
Lemma leibsep_shore_q_pos :
  forall (q eps0 : Q) (N0 Nv : nat),
    QltT 0 eps0 ->
    (forall n : nat, NatLe N0 n ->
       QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
    (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
    leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q = false ->
    QltT 0 q.
Proof.
  intros q eps0 N0 Nv Hpos Hgap Hvan Hgate.
  destruct real_pi_geom_gt_three as [eps1 [Heps1 [N1 HN1]]].
  assert (HNw1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hpos8 : QltT 0 (eps0 * (1 # 8))%Q).
  { apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat eps0 (1 # 8)%Q).
    - apply QltT_to_Qlt. exact Hpos.
    - compute. reflexivity. }
  destruct (leibsep_closedband_of_gate_false q (Nat.max Nv 1) (eps0 * (1 # 8))%Q
             (eps0 * (1 # 8))%Q (eps0 * (1 # 8))%Q HNw1 Hgate Hpos8 Hpos8) as [N2 HN2].
  pose proof (Hvan (Nat.max Nv 1) (Nat.le_max_l Nv 1)) as HvNw.
  pose proof (leibsep_shore_W_le (lw0m_e (Nat.max Nv 1)) eps0 HvNw) as HW.
  assert (Hm2 : (N2 <= Nat.max N2 (Nat.max (Nat.max N0 N1) 1))%nat) by lia.
  assert (Hm0 : (N0 <= Nat.max N2 (Nat.max (Nat.max N0 N1) 1))%nat) by lia.
  assert (Hm1 : (N1 <= Nat.max N2 (Nat.max (Nat.max N0 N1) 1))%nat) by lia.
  pose proof (HN2 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              (NatLe_lift N2 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) Hm2)) as Hband.
  pose proof (leibsep_shore_gap_of_wit eps0 N0 Hgap
              (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) Hm0) as Hgapm.
  pose proof (HN1 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              (NatLe_lift N1 (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) Hm1)) as Hgt.
  change (projT1 (real_const 3) (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))
    with 3%Q in Hgt.
  pose proof (QltT_to_Qlt _ _ Hgapm) as Hgapq.
  pose proof (QltT_to_Qlt _ _ Hgt) as Hgtq.
  assert (Hgt3 : Qlt 3%Q (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
  { assert (Hgt2 : Qlt (3 + eps1)%Q
               (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
    { apply (leibsep_qlt_wd2 (eps1 + 3)%Q
               (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - 3%Q + 3%Q)%Q
               (3 + eps1)%Q
               (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
      - ring.
      - ring.
      - exact (proj2 (Qplus_lt_l eps1 _ 3%Q) Hgtq). }
    apply (Qlt_trans 3%Q (3 + eps1)%Q _).
    - apply (leibsep_qlt_wd2 (0 + 3)%Q (eps1 + 3)%Q 3%Q (3 + eps1)%Q).
      + ring.
      + ring.
      + exact (proj2 (Qplus_lt_l 0%Q eps1 3%Q) (QltT_to_Qlt _ _ Heps1)).
    - exact Hgt2. }
  assert (Hanti : Qlt ((10 / 3)%Q
                  - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
                  ((10 / 3)%Q - 3%Q)%Q).
  { pose proof (Qopp_lt_compat 3%Q
        (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))) Hgt3) as Hopp.
    apply (leibsep_qlt_wd2 (Qopp (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))
                            + (10 / 3)%Q)%Q
               (Qopp 3%Q + (10 / 3)%Q)%Q
               ((10 / 3)%Q
                - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
               ((10 / 3)%Q - 3%Q)%Q).
    - ring.
    - ring.
    - exact (proj2 (Qplus_lt_l _ _ (10 / 3)%Q) Hopp). }
  assert (Hep : Qlt eps0 ((10 / 3)%Q - 3%Q)%Q)
    by exact (Qlt_trans eps0 _ _ Hgapq Hanti).
  assert (Hnum : Qlt ((10 / 3)%Q - 3%Q)%Q 3%Q).
  { apply (leibsep_qlt_wd2 (1 # 3)%Q 3%Q ((10 / 3)%Q - 3%Q)%Q 3%Q).
    - field.
    - apply Qeq_refl.
    - compute. reflexivity. }
  assert (Hep3 : Qlt eps0 3%Q) by exact (Qlt_trans eps0 _ _ Hep Hnum).
  (* band lower side: 3 - eps0 <= pi m0 - W <= q *)
  assert (Hbandq : Qle (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q))
                       (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                        + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8)))%Q)
    by exact (QleT'_to_Qle _ _ Hband).
  assert (HWq : Qle (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                     + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8)))%Q eps0)
    by exact (QleT'_to_Qle _ _ HW).
  assert (T2abs : Qabs ((q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)
                  == Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)).
  { assert (Hneg : (q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
                   == (-(projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q))%Q) by ring.
    rewrite Hneg. apply Qabs_opp. }
  assert (Hlow1 : QleT' (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                         + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q q).
  { assert (E1 : (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q
                 == (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + Qopp (Qabs ((q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)))%Q).
    { rewrite T2abs. reflexivity. }
    assert (E2 : (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + (q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)%Q
                 == q%Q) by ring.
    apply (qleT'_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
            + Qopp (Qabs ((q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)))%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact E1.
    - apply (qleT'_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              + (q - projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q)%Q).
      + apply qleT'_plus_compat.
        * apply qleT'_refl.
        * apply leibsep_abs_ge_opp.
      + apply qeq_leT'. apply qeq_imp_qeqT. exact E2. }
  assert (S4 : QleT' (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                    + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                     + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q).
  { apply qleT'_plus_compat.
    - apply qleT'_refl.
    - apply lw0_opp_le_swap. exact Hband. }
  pose proof (QleT'_to_Qle _ _ S4) as S4q.
  pose proof (QleT'_to_Qle _ _ Hlow1) as Hlow1q.
  assert (S1 : Qle (3%Q + Qopp eps0)%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                  + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q).
  { apply (Qplus_le_compat 3%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
    - apply Qlt_le_weak. exact Hgt3.
    - apply (QleT'_to_Qle _ _ (lw0_opp_le_swap _ _ HW)). }
  assert (S2 : Qle (3%Q - eps0)%Q (3%Q + Qopp eps0)%Q)
    by (apply leibsep_qeq_le; ring).
  assert (S3 : Qle (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                 + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q)
    by exact S4q.
  assert (Salt : Qle (3%Q - eps0)%Q q).
  { apply (Qle_trans _ (3%Q + Qopp eps0)%Q).
    - exact S2.
    - apply (Qle_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
               + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q).
      + exact S1.
      + apply (Qle_trans _ (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (Qabs ((projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)) - q)%Q)))%Q).
        * exact S3.
        * exact Hlow1q. }
  assert (Hpos03 : Qlt 0%Q (3%Q - eps0)%Q).
  { assert (Hlt1 : Qlt (eps0 + Qopp 3%Q)%Q (3%Q + Qopp 3%Q)%Q)
      by exact (proj2 (Qplus_lt_l eps0 3%Q (Qopp 3%Q)) Hep3).
    assert (Hlt2 : Qlt (eps0 - 3%Q)%Q 0%Q).
    { apply (leibsep_qlt_wd2 (eps0 + Qopp 3%Q)%Q (3%Q + Qopp 3%Q)%Q
               (eps0 - 3%Q)%Q 0%Q); [ring | ring | exact Hlt1]. }
    pose proof (Qopp_lt_compat (eps0 - 3%Q)%Q 0%Q Hlt2) as Hneg.
    apply (leibsep_qlt_wd2 (Qopp 0%Q)%Q (Qopp (eps0 - 3%Q)%Q) 0%Q (3%Q - eps0)%Q).
    - ring.
    - ring.
    - exact Hneg. }
  assert (Hf1 : Qlt (3%Q - eps0)%Q
                 (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                  + Qopp eps0)%Q).
  { apply (leibsep_qlt_wd2 (3%Q + Qopp eps0)%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              + Qopp eps0)%Q
             (3%Q - eps0)%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
              + Qopp eps0)%Q).
    - ring.
    - apply Qeq_refl.
    - exact (proj2 (Qplus_lt_l 3%Q
                      (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))
                      (Qopp eps0)) Hgt3). }
  assert (Hf2 : Qle (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp eps0)%Q
                (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1))
                 + Qopp (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8)) + (eps0 * (1 # 8))
                  + lw0m_e (Nat.max Nv 1) + (eps0 * (1 # 8))))%Q).
  { apply (Qplus_le_compat (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q
             (projT1 real_pi_geom (Nat.max N2 (Nat.max (Nat.max N0 N1) 1)))%Q).
    - apply Qle_refl.
    - exact (QleT'_to_Qle _ _ (lw0_opp_le_swap _ _ HW)). }
  apply Qlt_to_QltT.
  exact (Qlt_trans 0%Q (3%Q - eps0)%Q _ Hpos03
          (Qlt_le_trans _ _ _ Hf1
             (Qle_trans _ _ _ Hf2 (Qle_trans _ _ _ S4q Hlow1q)))).
Defined.

Print Assumptions leibsep_shore_W_le.
Print Assumptions leibsep_shore_gap_upper.
Print Assumptions leibsep_shore_q_le_ten_thirds.
Print Assumptions leibsep_shore_q_pos.
