(* ========================================================================= *)
(* Module   : lw0leaf_lw15                                                   *)
(* Mission. Final assembly of the constructive separation of pi from every   *)
(*   rational. The q-kernel theorem: for every rational q there are a        *)
(*   positive c and an index N with QltT c (Qabs (lw0m_xL m - q)) past N,    *)
(*   carried in Set (sigT, And, QltT, NatLe); hence for rationals a b with   *)
(*   QltT 0 (Qabs b), pi = real_pi_geom separates from a / b by an explicit  *)
(*   positive witness (leibsep_pi_rational_unconditional).                   *)
(* Dependencies. Sibling leaves lw0leaf_lw01 (leibsep_gate_open, its two     *)
(*   legs, leibsep_q_kernel_guarded, leibsep_pi_sep_alpha_guarded),          *)
(*   lw0leaf_lw02 (leibsep_qabs_le_two), lw0leaf_lw08 (leibsep_gate_open_false), *)
(*   lw0leaf_lw11 (leibsep_q_kernel_gate_carrier), lw0leaf_lw12 (S973,       *)
(*   leibsep_Wb01_diff_lower, lw95_mul_le_compat), lw0leaf_lw14 (caps_scaled,*)
(*   lw1131_C_le_eps0K); upstream S01_BaseRing, S02_CauchyComplete,          *)
(*   S03_QExp, S10_KVQuantTrig, PiEnvelope, UpReqIrrationalCriterion,        *)
(*   UpReqAltSumPos, LW2TrigBridge, LW0MLicBridge, LW0PiIrrational; Stdlib   *)
(*   QArith, Qabs, Qminmax, Lia, ZArith, Lqa.                                *)
(* References. The frozen pi facts real_pi_geom_lt_ten_thirds,               *)
(*   real_pi_leibniz_lt_ten_thirds and real_pi_leibniz_gt_three              *)
(*   (S10_KVQuantTrig); ConstructiveWorld_Live/Local/LW0LeibSeparation.v,    *)
(*   source lines 5432-5723.                                                 *)
(* Constructivity. All conclusions live in Set (sigT, And, QltT, real_lt);   *)
(*   the two assembled theorems end Defined, the two pure Q-comparison       *)
(*   helpers keep their logical faces and end Qed; proofs are constructive,  *)
(*   zero axioms, zero admits, no classical extensions.                      *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" -Q <leaf dir> "" *)
(*   lw0leaf_lw15.v                                                          *)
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
From Stdlib Require Import Lqa.
Require Export lw0leaf_lw01.
Require Export lw0leaf_lw02.
Require Export lw0leaf_lw08.
Require Export lw0leaf_lw11.
Require Export lw0leaf_lw12.
Require Export lw0leaf_lw14.


(* ============================================================ *)
(* Section 1. Final assembly: the unconditional q-kernel and the   *)
(*   rational separation theorem for pi.                           *)
(* ============================================================ *)

Lemma lw1190_div_mul_cancel : forall a b : Q, ~ b == 0 -> (a / b) * b == a.
Proof.
  intros a b Hb. unfold Qdiv. field. exact Hb.
Qed.

Lemma lw1190_qmin_glb_le : forall a b c : Q, Qle c a -> Qle c b -> Qle c (Qmin a b).
Proof.
  intros a b c H1 H2.
  destruct (Q.min_spec a b) as [[_ Heq] | [_ Heq]]; rewrite Heq.
  - exact H1.
  - exact H2.
Qed.

Theorem leibsep_q_kernel :
  forall q : Q,
    sigT (fun c : Q => And (QltT 0 c)
      (sigT (fun N : nat => forall m : nat, NatLe N m ->
        QltT c (Qabs ((lw0m_xL m - q)%Q))))).
Proof.
  intros q.
  destruct real_pi_geom_lt_ten_thirds as [eg [Hegp [N0g HN0g]]].
  destruct real_pi_leibniz_lt_ten_thirds as [el [Help [N0l HN0l]]].
  destruct real_pi_leibniz_gt_three as [e3 [He3p [N3 HN3]]].
  pose proof (QltT_to_Qlt 0 eg Hegp) as Hegp'.
  pose proof (QltT_to_Qlt 0 el Help) as Help'.
  pose proof (QltT_to_Qlt 0 e3 He3p) as He3p'.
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
  - (* Gate true leg: the guarded kernel applies directly at eps1. *)
    assert (Hc0 : QltT 0 (2 * (eps1 * (1 # 8)))%Q) by (apply Qlt_to_QltT; lra).
    assert (Hguard : QltT (lw0m_e N1 + 2 * (eps1 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL N1 - q)%Q)))
      by (apply leibsep_gate_open_true; exact E1).
    destruct (leibsep_q_kernel_guarded q N1 (eps1 * (1 # 8))%Q HN1 Hguard) as [M HM].
    exists (2 * (eps1 * (1 # 8)))%Q. split; [exact Hc0 |].
    exists M. exact HM.
  - (* Gate false leg: band location, W band shrink, second gate split, carrier. *)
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
    assert (HQ0t : QltT 0 q) by (apply Qlt_to_QltT; exact Hq0).
    assert (HQ103T : QleT' q (10 # 3)%Q) by (apply Qle_to_QleT'; exact HQ103).
    pose proof (leibsep_Wb01_diff_lower b0 q n_sel (lw0_QltT_le b0 Hb0) HQ0t HQ103T Hns2) as HWbd.
    assert (HWb0 : QltT 0 (lw0_Wb b0 q n_sel 0)) by (apply lw0_Wb_pos; assumption).
    pose proof (QltT_to_Qlt _ _ HWb0) as HWb0'.
    pose (WING := (q_fact n_sel * (lw0_Wb b0 q n_sel 0 * (2 # 27))%Q)%Q).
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
    assert (HN0g2 : forall n : nat, NatLe N0g n ->
               QltT eps2 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)).
    { intros n Hn. apply Qlt_to_QltT. apply (Qle_lt_trans eps2 eg _).
      - apply (Qle_trans eps2 eps1 eg Hep2le1 Hep1eg).
      - apply QltT_to_Qlt. exact (HN0g n Hn). }
    assert (Hep2q4 : QltT 0 (eps2 * (1 # 4))%Q) by (apply Qlt_to_QltT; lra).
    destruct (lw0m_vanish_pi (eps2 * (1 # 4))%Q Hep2q4) as [Nv2 HNv2].
    set (N2 := Nat.max Nv2 1).
    assert (HN21 : (1 <= N2)%nat) by apply Nat.le_max_r.
    destruct (leibsep_gate_open q N2 (eps2 * (1 # 8))%Q) eqn:E2.
    + (* Second gate true leg: the guarded kernel at the shrunk eps2. *)
      assert (Hc0 : QltT 0 (2 * (eps2 * (1 # 8)))%Q) by (apply Qlt_to_QltT; lra).
      assert (Hguard : QltT (lw0m_e N2 + 2 * (eps2 * (1 # 8))%Q)
                            (Qabs ((lw0m_xL N2 - q)%Q)))
        by (apply leibsep_gate_open_true; exact E2).
      destruct (leibsep_q_kernel_guarded q N2 (eps2 * (1 # 8))%Q HN21 Hguard) as [M HM].
      exists (2 * (eps2 * (1 # 8)))%Q. split; [exact Hc0 |].
      exists M. exact HM.
    + (* Second gate false leg: the caps chain, then the gate carrier lemma. *)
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
      exact (leibsep_q_kernel_gate_carrier q eps2 N0g Nv2 s t M0 HEp2 HN0g2 HNv2 Hs Ht HP1 HP2).
Defined.

Theorem leibsep_pi_rational_unconditional :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b Hb.
  destruct (leibsep_q_kernel (a / b)%Q) as [c [Hc0 [N HN]]].
  pose proof (QltT_to_Qlt _ _ Hc0) as Hc0'.
  assert (Hc8 : QltT 0 (c * (1 # 8))%Q) by (apply Qlt_to_QltT; lra).
  destruct (lw0m_vanish_pi (c * (1 # 8))%Q Hc8) as [N0 HN0].
  set (N1 := Nat.max N (Nat.max N0 1)).
  assert (HN01 : (1 <= N1)%nat)
    by (apply (Nat.le_trans 1 (Nat.max N0 1) N1); [apply Nat.le_max_r | apply Nat.le_max_r]).
  assert (HN0N1 : QltT (lw0m_e N1) (c * (1 # 8))%Q).
  { apply (HN0 N1). apply (Nat.max_lub_l N0 1). apply Nat.le_max_r. }
  pose proof (QltT_to_Qlt _ _ HN0N1) as HN0N1'.
  pose proof (QltT_to_Qlt _ _ (HN N1 (NatLe_lift _ _ (Nat.le_max_l N (Nat.max N0 1))))) as HkN1.
  apply (leibsep_pi_sep_alpha_guarded a b N1 (c * (1 # 4))%Q Hb HN01).
  + apply Qlt_to_QltT. lra.
  + apply Qlt_to_QltT. lra.
Defined.

Print Assumptions leibsep_q_kernel.
Print Assumptions leibsep_pi_rational_unconditional.

