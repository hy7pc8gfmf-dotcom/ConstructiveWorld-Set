(* ========================================================================= *)
(* Module   : piu1901_leibsep_q_kernel_closed                               *)
(* Mission. statement closure of the Leibniz pi separation kernel          *)
(*            certificate constant: QltT 0 q yields c := piu1901_eps2       *)
(*            q eg el * (1/8), eg/el the envelope projections of the two    *)
(*            landed ten-thirds certificate faces, with QltT 0 c, pin       *)
(*            QeqT c (eps2*(1/8)), and real_lt (real_const c)              *)
(*            (real_metric real_pi_geom (real_const q)); the companion      *)
(*            theorem doubles c and adds the uniform tail window. The       *)
(*            eps2 chain (b0, n_sel, BF, BFd, K, eps1, WING, eps2) and the  *)
(*            distance assembly are fixed by the kernel design.            *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, DTPT,          *)
(*            LW0PiIrrational, LW0MLicBridge, S10_KVQuantTrig, PiEnvelope,  *)
(*            UpReqIrrationalCriterion, UpReqAltSumPos, LW2TrigBridge,      *)
(*            Local.LW0LeibSeparation (kernel/gates/transport/caps/         *)
(*            contradiction machine/S973); Stdlib QArith, ZArith, Arith,    *)
(*            Lqa, Extraction.                                              *)
(* References. LW0LeibSeparation.v :5452 (kernel source), :5484-5635        *)
(*            (closed-form chain), :298 (metric transport face).            *)
(* Constructivity. zero axioms, zero admits; statement faces Set-carried    *)
(*            (sigT/And/QeqT/QltT/QleT'/real_lt/NatLe); the guard QltT 0 q  *)
(*            sits honestly in premise position (it feeds the WING          *)
(*            positivity premise); Qlt/Qle inside proof bodies are          *)
(*            reasoning aids only, every export returns to the Set          *)
(*            comparators; all faces close Defined; vm_compute only on      *)
(*            concrete numeric pins.                                        *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" <stem>.v            *)
(* Adaptation note (current round): proof-body tactic fix only - the qeq     *)
(* bridge qeq_imp_qeqT added behind qeq_leT'; statements byte-identical.     *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Arith.Arith Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import DTPT.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
Require Import Local.LW0LeibSeparation.

(* Named definition face of the eps2 chain, all Defined transparent; the
   line-by-line correspondence with the kernel set chain holds by delta
   expansion, which yields the kernel terms. *)
Definition piu1901_b0 (q : Q) : Q := (Z.pos (Qden q) # 1)%Q.

Definition piu1901_nsel (q : Q) : nat :=
  (lw0_n_select (10 * lw0_pi_d0_of (piu1901_b0 q)) 0 + 1)%nat.

Definition piu1901_BF (q : Q) : Q :=
  Qabs (qpoly_eval (lw0_F (lw0_niven_f q (piu1901_b0 q) (piu1901_nsel q))
                          (piu1901_nsel q)) q).

Definition piu1901_BFd (q : Q) : Q :=
  Qabs (qpoly_eval (qpoly_deriv
          (lw0_F (lw0_niven_f q (piu1901_b0 q) (piu1901_nsel q))
                 (piu1901_nsel q))) q).

Definition piu1901_K (q : Q) : Q :=
  (piu1901_BF q * ((11 # 3)%Q * S973 + (1 # 4))
   + piu1901_BFd q * (S973 + (1 # 4)) + (1 # 8))%Q.

Definition piu1901_eps1 (q eg el : Q) : Q :=
  Qmin eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / piu1901_K q))).

Definition piu1901_WING (q : Q) : Q :=
  (q_fact (piu1901_nsel q)
     * (lw0_Wb (piu1901_b0 q) q (piu1901_nsel q) 0 * (2 # 27))%Q)%Q.

Definition piu1901_eps2 (q eg el : Q) : Q :=
  Qmin (piu1901_eps1 q eg el) (piu1901_WING q / (2 * piu1901_K q)%Q).

(* Assembly machine for the separation distance face: given the true gate
   guard (strict e N + 2c0 bound below the point distance), the window
   level (all m >= M: 2c0 < |xL m - q|) and the transport (the metric
   projection of pi_L tracks |xL m - q| within c0/2 on the tail) compose
   to real_lt (real_const c0) (|pi_L - q|) under triangle collapse; the
   c0/2 witness slot follows the transport design slot of the kernel. *)
Lemma piu1901_dist_assemble :
  forall (q c0 : Q) (N : nat),
    QltT 0 c0 ->
    (1 <= N)%nat ->
    QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - q)%Q)) ->
    And (real_lt (real_const c0)
           (real_metric real_pi_geom (real_const q)))
        (sigT (fun M : nat => forall m : nat, NatLe M m ->
           QltT (2 * c0)%Q (Qabs ((lw0m_xL m - q)%Q)))).
Proof.
  intros q c0 N Hc0 HN1 Hguard.
  destruct (leibsep_q_kernel_guarded q N c0 HN1 Hguard) as [M HM].
  assert (Hc0h : Qlt 0 ((1 # 2) * c0)%Q).
  { apply (leibsep_qlt_of_half c0). apply QltT_to_Qlt. exact Hc0. }
  assert (Hc0hT : QltT 0 ((1 # 2) * c0)%Q) by (apply Qlt_to_QltT; exact Hc0h).
  destruct (leibsep_metric_pi_transport q ((1 # 2) * c0)%Q Hc0hT) as [Nr HNr].
  split.
  - exists ((1 # 2) * c0)%Q. split.
    + exact Hc0hT.
    + exists (Nat.max M Nr). intros n Hn.
      assert (HMaxM : NatLe M n).
      { apply NatLe_lift.
        pose proof (NatLe_drop (Nat.max M Nr) n Hn) as Hmax.
        apply (Nat.le_trans M (Nat.max M Nr) n (Nat.le_max_l M Nr) Hmax). }
      assert (HMaxN : NatLe Nr n).
      { apply NatLe_lift.
        pose proof (NatLe_drop (Nat.max M Nr) n Hn) as Hmax.
        apply (Nat.le_trans Nr (Nat.max M Nr) n (Nat.le_max_r M Nr) Hmax). }
      pose proof (QltT_to_Qlt _ _ (HM n HMaxM)) as Hk.
      pose proof (QltT_to_Qlt _ _ (HNr n HMaxN)) as Ht.
      pose proof (leibsep_qabs_low _ _ Ht) as Htlo.
      (* Pure-c0 collapse: the window level 2c0 < |xL n - q| composed with
         the near-exact transport gives |projection - c0| > c0 + c0/2
         (triangle inequality split as a difference of sums). *)
      assert (Hfin : Qlt ((1 # 2) * c0)
                     (projT1 (real_metric real_pi_geom (real_const q)) n
                      - c0)%Q).
      { pose proof (leibsep_qlt_minus _ _ Hk) as HX.
        pose proof (leibsep_qlt_minus _ _ Htlo) as HY0.
        assert (EY : ((projT1 (real_metric real_pi_geom (real_const q)) n
                       - Qabs ((lw0m_xL n - q)%Q))
                      - - ((1 # 2) * c0))%Q
                     == ((projT1 (real_metric real_pi_geom (real_const q)) n
                          - Qabs ((lw0m_xL n - q)%Q)) + (1 # 2) * c0)%Q) by ring.
        assert (ESUM : (Qabs ((lw0m_xL n - q)%Q) - 2 * c0
                        + ((projT1 (real_metric real_pi_geom (real_const q)) n
                           - Qabs ((lw0m_xL n - q)%Q)) + (1 # 2) * c0))%Q
                       == ((projT1 (real_metric real_pi_geom (real_const q)) n
                            - c0) - (1 # 2) * c0)%Q) by ring.
        assert (HS : Qlt 0 ((projT1 (real_metric real_pi_geom (real_const q)) n
                             - c0) - (1 # 2) * c0)%Q).
        { apply (leibsep_qlt_wd2 0
                   (Qabs ((lw0m_xL n - q)%Q) - 2 * c0
                    + ((projT1 (real_metric real_pi_geom (real_const q)) n
                        - Qabs ((lw0m_xL n - q)%Q)) + (1 # 2) * c0))%Q
                   0
                   ((projT1 (real_metric real_pi_geom (real_const q)) n
                     - c0) - (1 # 2) * c0)%Q
                   (Qeq_refl 0) ESUM).
          apply (leibsep_qlt_sum (Qabs ((lw0m_xL n - q)%Q) - 2 * c0)%Q
                   ((projT1 (real_metric real_pi_geom (real_const q)) n
                     - Qabs ((lw0m_xL n - q)%Q)) + (1 # 2) * c0)%Q).
          - exact HX.
          - exact (leibsep_qlt_wd2 0
                     ((projT1 (real_metric real_pi_geom (real_const q)) n
                       - Qabs ((lw0m_xL n - q)%Q))
                      - - ((1 # 2) * c0))%Q
                     0
                     ((projT1 (real_metric real_pi_geom (real_const q)) n
                       - Qabs ((lw0m_xL n - q)%Q)) + (1 # 2) * c0)%Q
                     (Qeq_refl 0) EY HY0). }
        exact (proj2 (Qlt_minus_iff ((1 # 2) * c0)
                        ((projT1 (real_metric real_pi_geom (real_const q)) n
                          - c0)%Q)) HS). }
      apply Qlt_to_QltT. exact Hfin.
  - exists M. exact HM.
Defined.

(* Closed core of the kernel certificate constant: the three-way gate with
   two true branches assembles under the uniform eps2 precision slot, and
   the two false branches are removed by the caps chain together with the
   contradiction machine. The domain guard QltT 0 q feeds the WING
   positivity premise of the eps2 chain. *)
Lemma piu1901_kernel_closed_core :
  forall q : Q,
    QltT 0 q ->
    sigT (fun c0 : Q =>
      And (QltT 0 c0)
        (And (QeqT c0 (piu1901_eps2 q (projT1 real_pi_geom_lt_ten_thirds)
                                       (projT1 real_pi_leibniz_lt_ten_thirds)
                        * (1 # 8))%Q)
          (And (real_lt (real_const c0)
                  (real_metric real_pi_geom (real_const q)))
               (sigT (fun N : nat => forall m : nat, NatLe N m ->
                  QltT (2 * c0)%Q (Qabs ((lw0m_xL m - q)%Q))))))).
Proof.
  intros q Hqpos.
  destruct real_pi_geom_lt_ten_thirds as [eg [Hegp [N0g HN0g]]].
  destruct real_pi_leibniz_lt_ten_thirds as [el [Help [N0l HN0l]]].
  destruct real_pi_leibniz_gt_three as [e3 [He3p [N3 HN3]]].
  pose proof (QltT_to_Qlt 0 eg Hegp) as Hegp'.
  pose proof (QltT_to_Qlt 0 el Help) as Help'.
  pose proof (QltT_to_Qlt 0 e3 He3p) as He3p'.
  pose proof (QltT_to_Qlt _ _ Hqpos) as Hqpos'.
  set (b0 := (Z.pos (Qden q) # 1)%Q).
  set (n_sel := (lw0_n_select (10 * lw0_pi_d0_of b0) 0 + 1)%nat).
  set (BF := Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q)).
  set (BFd := Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q)).
  set (K := (BF * ((11 # 3)%Q * S973 + (1 # 4)) + BFd * (S973 + (1 # 4)) + (1 # 8))%Q).
  assert (Hb0 : QltT 0 b0).
  { apply Qlt_to_QltT. unfold b0, Qlt. cbn. reflexivity. }
  assert (HBF0 : Qle 0 BF) by (apply Qabs_nonneg).
  assert (HBFd0 : Qle 0 BFd) by (apply Qabs_nonneg).
  assert (Hns2 : (2 <= n_sel)%nat) by (unfold n_sel, lw0_n_select; lia).
  assert (HK1 : Qle (1 # 8) K).
  { unfold K. assert (Hc1 : Qle 0 ((11 # 3)%Q * S973 + (1 # 4))%Q).
    { assert (Hp : Qlt 0 ((11 # 3)%Q * S973 + (1 # 4))%Q)
        by (unfold S973; vm_compute; reflexivity).
      apply Qlt_le_weak. exact Hp. }
    assert (Hc2 : Qle 0 (S973 + (1 # 4))%Q).
    { assert (Hp : Qlt 0 (S973 + (1 # 4))%Q) by (unfold S973; vm_compute; reflexivity).
      apply Qlt_le_weak. exact Hp. }
    unfold S973.
    assert (Hp1 : Qle 0 (BF * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q).
    { apply Qmult_le_0_compat; assumption. }
    assert (Hp2 : Qle 0 (BFd * (S973 + (1 # 4))%Q)%Q).
    { apply Qmult_le_0_compat; [exact HBFd0 | exact Hc2]. }
    apply (Qle_trans (1 # 8)
             ((1 # 8)%Q + (BF * ((11 # 3)%Q * S973 + (1 # 4))
                           + BFd * (S973 + (1 # 4)))%Q)%Q K).
    - apply QleT'_to_Qle.
      apply (qleT'_plus_nonneg_rT (1 # 8)%Q
               (BF * ((11 # 3)%Q * S973 + (1 # 4)) + BFd * (S973 + (1 # 4)))%Q).
      apply Qle_to_QleT'.
      apply (Qplus_le_compat 0%Q (BF * ((11 # 3)%Q * S973 + (1 # 4))%Q)%Q 0%Q
               (BFd * (S973 + (1 # 4))%Q)%Q).
      + exact Hp1.
      + exact Hp2.
    - unfold K. apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (HKpos : Qlt 0 K).
  { apply (Qlt_le_trans 0 (1 # 8) K).
    - vm_compute. reflexivity.
    - exact HK1. }
  assert (HK0 : Qle 0 K) by (apply Qlt_le_weak; exact HKpos).
  assert (Hinv : Qle 0 ((1 # 2)%Q / K)).
  { apply Qlt_le_weak. apply (Qmult_lt_0_compat (1 # 2) (/ K)).
    - vm_compute. reflexivity.
    - apply Qinv_lt_0_compat. exact HKpos. }
  pose (eps1 := Qmin eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
  assert (Hep1lt : Qlt 0 eps1).
  { apply (Q.min_glb_lt _ _ 0); [exact Hegp' |].
    apply (Q.min_glb_lt _ _ 0); [exact Help' |].
    apply (Q.min_glb_lt _ _ 0).
    - vm_compute. reflexivity.
    - apply (Qmult_lt_0_compat (1 # 2) (/ K)).
      + vm_compute. reflexivity.
      + apply Qinv_lt_0_compat. exact HKpos. }
  assert (Hep1eg : Qle eps1 eg).
  { apply (Q.min_glb_l eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
    apply Qle_refl. }
  assert (Hep1el : Qle eps1 el).
  { apply (Qle_trans _ (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) _).
    - apply (Q.min_glb_r eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
      apply Qle_refl.
    - apply (Q.min_glb_l el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))
                    (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
      apply Qle_refl. }
  assert (Hep1e3 : Qle eps1 (1 # 3)%Q).
  { apply (Qle_trans _ (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) _).
    - apply (Q.min_glb_r eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
      apply Qle_refl.
    - apply (Qle_trans _ (Qmin (1 # 3)%Q ((1 # 2)%Q / K)) _).
      + apply (Q.min_glb_r el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))
                      (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
        apply Qle_refl.
      + apply (Q.min_glb_l (1 # 3)%Q ((1 # 2)%Q / K)
                    (Qmin (1 # 3)%Q ((1 # 2)%Q / K))).
        apply Qle_refl. }
  assert (Hep1inv : Qle eps1 ((1 # 2)%Q / K)).
  { apply (Qle_trans _ (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) _).
    - apply (Q.min_glb_r eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))) eps1).
      apply Qle_refl.
    - apply (Qle_trans _ (Qmin (1 # 3)%Q ((1 # 2)%Q / K)) _).
      + apply (Q.min_glb_r el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))
                      (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K)))).
        apply Qle_refl.
      + apply (Q.min_glb_r (1 # 3)%Q ((1 # 2)%Q / K)
                    (Qmin (1 # 3)%Q ((1 # 2)%Q / K))).
        apply Qle_refl. }
  set (WING := (q_fact n_sel * (lw0_Wb b0 q n_sel 0 * (2 # 27))%Q)%Q).
  assert (HWb0 : QltT 0 (lw0_Wb b0 q n_sel 0)) by (apply lw0_Wb_pos; assumption).
  pose proof (QltT_to_Qlt _ _ HWb0) as HWb0'.
  assert (HX : Qlt 0 WING).
  { unfold WING. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. apply q_fact_pos.
    - apply Qmult_lt_0_compat.
      + exact HWb0'.
      + vm_compute. reflexivity. }
  assert (Hinv2 : Qlt 0 (WING / (2 * K)%Q)).
  { apply (Qmult_lt_0_compat WING (/ (2 * K)%Q)).
    - exact HX.
    - apply Qinv_lt_0_compat. apply (Qlt_le_trans 0 (1 # 8) (2 * K)).
      + vm_compute. reflexivity.
      + lra. }
  pose (eps2 := Qmin eps1 (WING / (2 * K)%Q)).
  assert (Hep2lt : Qlt 0 eps2).
  { apply (Q.min_glb_lt _ _ 0); [exact Hep1lt | exact Hinv2]. }
  assert (Hep2le1 : Qle eps2 eps1).
  { apply (Q.min_glb_l eps1 (WING / (2 * K)%Q) eps2). apply Qle_refl. }
  assert (Hep2leW : Qle eps2 (WING / (2 * K)%Q)).
  { apply (Q.min_glb_r eps1 (WING / (2 * K)%Q) eps2). apply Qle_refl. }
  assert (Hep2e3 : QleT' eps2 (1 # 3)%Q).
  { apply Qle_to_QleT'. apply (Qle_trans eps2 eps1 (1 # 3)); [exact Hep2le1 | exact Hep1e3]. }
  assert (HEp2 : QltT 0 eps2) by (apply Qlt_to_QltT; exact Hep2lt).
  assert (Heps2id : piu1901_eps2 q eg el == eps2) by reflexivity.
  assert (Hep2q8 : Qlt 0 (eps2 * (1 # 8))%Q).
  { apply (Qmult_lt_0_compat eps2 (1 # 8));
      [exact Hep2lt | vm_compute; reflexivity]. }
  assert (Hc0T : QltT 0 (eps2 * (1 # 8))%Q) by (apply Qlt_to_QltT; exact Hep2q8).
  assert (HN0g2 : forall n : nat, NatLe N0g n ->
             QltT eps2 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)).
  { intros n Hn. apply Qlt_to_QltT. apply (Qle_lt_trans eps2 eg _).
    - apply (Qle_trans eps2 eps1 eg Hep2le1 Hep1eg).
    - apply QltT_to_Qlt. exact (HN0g n Hn). }
  assert (Hep1q4 : QltT 0 (eps1 * (1 # 4))%Q) by (apply Qlt_to_QltT; lra).
  destruct (lw0m_vanish_pi (eps1 * (1 # 4))%Q Hep1q4) as [Nv1 HNv1].
  set (N1 := Nat.max 1 (Nat.max Nv1 (Nat.max N3 N0l))).
  assert (HN1b : (Nat.max N3 N0l <= N1)%nat)
    by (apply (Nat.le_trans (Nat.max N3 N0l) (Nat.max Nv1 (Nat.max N3 N0l)) N1);
        [apply Nat.le_max_r | apply Nat.le_max_r]).
  assert (HNN3 : (N3 <= N1)%nat)
    by (apply (Nat.le_trans N3 (Nat.max N3 N0l) N1); [apply Nat.le_max_l | exact HN1b]).
  assert (HNN0l : (N0l <= N1)%nat)
    by (apply (Nat.le_trans N0l (Nat.max N3 N0l) N1); [apply Nat.le_max_r | exact HN1b]).
  assert (HNv1N : QltT (lw0m_e N1) (eps1 * (1 # 4))%Q).
  { apply (HNv1 N1). apply (Nat.max_lub_l Nv1 (Nat.max N3 N0l)). apply Nat.le_max_r. }
  pose proof (QltT_to_Qlt _ _ HNv1N) as HNv1N'.
  assert (HN1 : (1 <= N1)%nat) by apply Nat.le_max_l.
  destruct (leibsep_gate_open q N1 (eps1 * (1 # 8))%Q) eqn:E1.
  - (* Gate one, true branch: assemble at the eps2-shrunk precision slot
       right behind the guard. *)
    assert (Hface1 : QltT (lw0m_e N1 + 2 * (eps1 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL N1 - q)%Q)))
      by (apply leibsep_gate_open_true; exact E1).
    assert (Hguard2 : QltT (lw0m_e N1 + 2 * (eps2 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL N1 - q)%Q))).
    { apply Qlt_to_QltT.
      pose proof (QltT_to_Qlt _ _ Hface1) as Hf1.
      lra. }
    destruct (piu1901_dist_assemble q (eps2 * (1 # 8))%Q N1 Hc0T HN1 Hguard2)
      as [Hdist Hwin].
    exists (eps2 * (1 # 8))%Q.
    split; [exact Hc0T |].
    split.
    + apply qeq_imp_qeqT. rewrite Heps2id. reflexivity.
    + split; [exact Hdist | exact Hwin].
  - (* Gate one, false branch: shoreline location chain plus eps2 shrink,
       then gate two splits again. *)
    assert (Hwin : QleT' (Qabs ((lw0m_xL N1 - q)%Q))
                         (lw0m_e N1 + 2 * (eps1 * (1 # 8))%Q))
      by (apply leibsep_gate_open_false; exact E1).
    pose proof (QleT'_to_Qle _ _ Hwin) as Hwin'.
    assert (Hx3 : QltT e3 ((lw0m_xL N1 - 3)%Q)).
    { pose proof (HN3 N1 (NatLe_lift _ _ HNN3)) as H0. exact H0. }
    pose proof (QltT_to_Qlt _ _ Hx3) as Hx3'.
    assert (HxL : QltT el ((10 # 3)%Q - lw0m_xL N1)%Q).
    { pose proof (HN0l N1 (NatLe_lift _ _ HNN0l)) as H0. exact H0. }
    pose proof (QltT_to_Qlt _ _ HxL) as HxL'.
    pose proof (leibsep_qabs_le_two (lw0m_xL N1 - q)
                  (lw0m_e N1 + 2 * (eps1 * (1 # 8)))%Q Hwin') as Htwo.
    destruct Htwo as [Hshore1T Hshore2T].
    pose proof (QleT'_to_Qle _ _ Hshore1T) as Hshore1.
    pose proof (QleT'_to_Qle _ _ Hshore2T) as Hshore2.
    assert (Hq0 : Qlt 0 q) by lra.
    assert (HQ103 : Qle q (10 # 3)%Q) by lra.
    assert (HQ103T : QleT' q (10 # 3)%Q) by (apply Qle_to_QleT'; exact HQ103).
    pose proof (leibsep_Wb01_diff_lower b0 q n_sel (lw0_QltT_le b0 Hb0) Hqpos
                  HQ103T Hns2) as HWbd.
    assert (Hep2q4 : QltT 0 (eps2 * (1 # 4))%Q) by (apply Qlt_to_QltT; lra).
    destruct (lw0m_vanish_pi (eps2 * (1 # 4))%Q Hep2q4) as [Nv2 HNv2].
    set (N2 := Nat.max Nv2 1).
    assert (HN21 : (1 <= N2)%nat) by apply Nat.le_max_r.
    destruct (leibsep_gate_open q N2 (eps2 * (1 # 8))%Q) eqn:E2.
    + (* Gate two, true branch: the same assembly at the shrunk precision
         slot. *)
      assert (Hguard2 : QltT (lw0m_e N2 + 2 * (eps2 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL N2 - q)%Q)))
        by (apply leibsep_gate_open_true; exact E2).
      destruct (piu1901_dist_assemble q (eps2 * (1 # 8))%Q N2 Hc0T HN21 Hguard2)
        as [Hdist Hwin2].
      exists (eps2 * (1 # 8))%Q.
      split; [exact Hc0T |].
      split.
      * apply qeq_imp_qeqT. rewrite Heps2id. reflexivity.
      * split; [exact Hdist | exact Hwin2].
    + (* Gate two, false branch: the caps chain gives the upper bound and
         the contradiction machine removes it. *)
      destruct (caps_scaled q eps2 N0g Nv2 HEp2 Hep2e3 HN0g2 HNv2 E2)
        as [s [t [M0 [Hs [Ht [Hs0 [Ht0 [Hscap Htcap]]]]]]]].
      assert (HCle : QleT'
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q) * t
                + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q) * s
                + eps2 * (1 # 8))%Q
               (eps2 * (BF * ((11 # 3)%Q * S973 + (1 # 4))
                         + BFd * (S973 + (1 # 4)) + (1 # 8)))%Q)
        by exact (lw1131_C_le_eps0K q eps2 s t BF BFd n_sel Hs0 Ht0
                    (qleT'_refl BF) (qleT'_refl BFd) Hscap Htcap).
      assert (Hcan : ((1 # 2)%Q / K) * K == (1 # 2)%Q)
        by (apply lw1190_div_mul_cancel; intro Hz; apply (Qlt_not_eq 0 K HKpos);
            apply Qeq_sym; exact Hz).
      assert (HK1' : QleT' (eps2 * K) (1 # 2)%Q).
      { apply Qle_to_QleT'.
        pose proof (lw95_mul_le_compat eps2 ((1 # 2)%Q / K) K K
                      (Qlt_le_weak 0 eps2 Hep2lt)
                      (Qle_trans eps2 eps1 ((1 # 2)%Q / K) Hep2le1 Hep1inv)
                      HK0 (Qle_refl K)) as Hmul.
        rewrite <- Hcan. exact Hmul. }
      assert (HtwoK : Qlt 0 (2 * K)%Q) by lra.
      assert (Hcan2 : (WING / (2 * K)%Q) * K == WING * (1 # 2)%Q)
        by (unfold Qdiv; field; intro Hz; apply (Qlt_not_eq 0 K HKpos);
            apply Qeq_sym; exact Hz).
      assert (HWle : Qle WING (q_fact n_sel * (lw0_Wb b0 q n_sel 0 - lw0_Wb b0 q n_sel 1))).
      { pose proof (QleT'_to_Qle _ _ HWbd) as HWbd'.
        unfold WING.
        rewrite (Qmult_comm (q_fact n_sel)).
        rewrite (Qmult_comm (q_fact n_sel)).
        apply (Qmult_le_compat_r (lw0_Wb b0 q n_sel 0 * (2 # 27))%Q _ (q_fact n_sel)).
        - exact HWbd'.
        - apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos. }
      assert (HP2 : QltT
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q) * t
                + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q) * s
                + eps2 * (1 # 8))%Q
               (q_fact n_sel * (lw0_Wb b0 q n_sel 0 - lw0_Wb b0 q n_sel 1))).
      { apply Qlt_to_QltT. apply (Qle_lt_trans _ (eps2 * K) _).
        - exact (QleT'_to_Qle _ _ HCle).
        - pose proof (lw95_mul_le_compat eps2 (WING / (2 * K)%Q) K K
                        (Qlt_le_weak 0 eps2 Hep2lt) Hep2leW HK0 (Qle_refl K)) as Hmul2.
          rewrite Hcan2 in Hmul2.
          assert (Hhalf : Qlt (WING * (1 # 2))%Q WING) by lra.
          apply (Qlt_le_trans _ WING _).
          + apply (Qle_lt_trans _ (WING * (1 # 2))%Q _).
            * exact Hmul2.
            * exact Hhalf.
          + exact HWle. }
      assert (HP1 : QleT'
               (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0 n_sel) n_sel) q) * t
                + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0 n_sel) n_sel)) q) * s
                + eps2 * (1 # 8))%Q
               (1 # 2)%Q).
      { apply (qleT'_trans _ (eps2 * K)%Q).
        - exact HCle.
        - exact HK1'. }
      assert (Hq103c : QleT' q (10 / 3)%Q)
        by exact (leibsep_shore_q_le_ten_thirds q eps2 N0g Nv2 HEp2 HN0g2 HNv2 E2).
      assert (Hjq01 : (1 <= 1)%nat) by lia.
      assert (Hcontra : Id false true).
      { exact (leibsep_false_branch_contra q 0 1 s t M0 (eps2 * (1 # 8))%Q
                 Hqpos Hq103c Hc0T Hjq01 Hs Ht HP1 HP2). }
      discriminate Hcontra || inversion Hcontra.
Defined.

(* Main theorem: the pi counterpart of the master statement shape - the
   separation constant is pinned by the eps2 chain through the gate-slot
   precision (1/8) (QeqT at term level by reflexivity), and the distance
   face real_const c < |pi_L - q| is unconditional inside the domain
   guard. *)
Theorem leibsep_q_kernel_closed :
  forall q : Q,
    QltT 0 q ->
    sigT (fun c : Q =>
      And (QltT 0 c)
        (And (QeqT c (piu1901_eps2 q (projT1 real_pi_geom_lt_ten_thirds)
                                       (projT1 real_pi_leibniz_lt_ten_thirds)
                        * (1 # 8))%Q)
             (real_lt (real_const c)
                (real_metric real_pi_geom (real_const q))))).
Proof.
  intros q Hqpos.
  destruct (piu1901_kernel_closed_core q Hqpos) as [c0 [Hc0 [Hpin [Hdist Hwin]]]].
  exists c0. split; [exact Hc0 |].
  split; [exact Hpin | exact Hdist].
Defined.

(* Companion theorem: the tail window face of 2*(eps2 chain*(1/8)) - the
   separation constant and the uniform window are explicit together, so
   the unified-window side can compose n0(q) := max (N term)
   (pie_modulus (c term/10)). *)
Theorem leibsep_q_kernel_closed_window :
  forall q : Q,
    QltT 0 q ->
    sigT (fun c : Q =>
      And (QltT 0 c)
        (And (QeqT c (2 * (piu1901_eps2 q (projT1 real_pi_geom_lt_ten_thirds)
                                               (projT1 real_pi_leibniz_lt_ten_thirds)
                                * (1 # 8)))%Q)
             (sigT (fun N : nat => forall m : nat, NatLe N m ->
                QltT c (Qabs ((lw0m_xL m - q)%Q)))))).
Proof.
  intros q Hqpos.
  destruct (piu1901_kernel_closed_core q Hqpos) as [c0 [Hc0 [Hpin [Hdist Hwin]]]].
  exists (2 * c0)%Q.
  split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat 2 c0);
      [vm_compute; reflexivity | apply QltT_to_Qlt; exact Hc0].
  - split.
    + apply qeq_imp_qeqT.
      pose proof (qeqT_imp_qeq _ _ Hpin) as Heq.
      rewrite Heq. apply Qeq_refl.
    + exact Hwin.
Defined.

(* Assumption audit: one line per proof face of this piece. *)

Print Assumptions piu1901_dist_assemble.
Print Assumptions piu1901_kernel_closed_core.
Print Assumptions leibsep_q_kernel_closed.
Print Assumptions leibsep_q_kernel_closed_window.
