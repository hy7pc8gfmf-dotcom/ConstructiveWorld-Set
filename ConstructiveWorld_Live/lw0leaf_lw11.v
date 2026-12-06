(* ============================================================================================ *)
(* Module : lw0leaf_lw11                                                                        *)
(* Mission. Shore-branch contraction kit for the q-kernel gate of the pi separation piece:      *)
(* leibsep_ratio_slot upgrades |q| <= lw0_q_of_nat d0 to QleT' (2*|q|^2) ((2j+1)*(2j+2)) for    *)
(* every j >= d0; leibsep_nsel_bound keeps the select index lw0_n_select b k + j at least 2;    *)
(* leibsep_false_branch_contra folds the half balance of leibsep_w0n_half, the endpoint caps s  *)
(* and t, and the correction budget eps into Id false true; and leibsep_q_kernel_gate_carrier   *)
(* splits on leibsep_gate_open: the true branch yields a witness c with QltT 0 c and a          *)
(* threshold N beyond which QltT c (Qabs (lw0m_xL m - q)) holds, while the false branch lands   *)
(* on the shore bounds and closes through the two slot premises.                                *)
(* Dependencies. Sibling leaves lw0leaf_lw01, lw0leaf_lw07, lw0leaf_lw09, lw0leaf_lw10 (Q       *)
(* microtools, gate lemmas, shore bounds, half balance); S01_BaseRing, S02_CauchyComplete       *)
(* (QltT, QleT' bridges), S03_QExp, S10_KVQuantTrig (real_pi_geom), PiEnvelope,                 *)
(* UpReqIrrationalCriterion, UpReqAltSumPos, LW2TrigBridge, LW0MLicBridge (lw0m_xL, lw0m_e),    *)
(* LW0PiIrrational (lw0_F, lw0_Wb, lw0_niven_f, lw0_n_select, q_fact); Stdlib QArith.QArith,    *)
(* QArith.Qabs, QArith.Qminmax, Lia, ZArith.                                                    *)
(* References. Local/LW0LeibSeparation.v source lines 3776-4026, the shore branch of the        *)
(* q-kernel gate; the ten-thirds shore bound q <= 10/3.                                         *)
(* Constructivity. All conclusions live in Set (QleT', QltT, sigT, Id); proofs are              *)
(* constructive, every declared statement is closed under the global context, and coqchk        *)
(* reports an empty assumptions section.                                                        *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> "" lw0leaf_lw11.v           *)
(* ============================================================================================ *)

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
Require Export lw0leaf_lw07.
Require Export lw0leaf_lw09.
Require Export lw0leaf_lw10.

(* Ratio upper bound lemma for the Hratio premise of the P slots. *)

(* |q| <= lw0_q_of_nat d0 entails 2*|q|^2 <= (2j+1)*(2j+2) once j >= d0:    *)
(* the direct usable form of the Hratio premise of the P1/P2 slots          *)
(* (M := d0).  The nat-side inequality runs an explicit four-argument       *)
(* Nat.mul_le_mono chain (2*d0^2 <= 2*j^2 <= (2*j)*j <= (2*j+1)*(2*j+2),    *)
(* linear branch closed by lia), with no 1 <= d0 premise needed.            *)
Lemma leibsep_ratio_slot : forall (q : Q) (d0 : nat),
  QleT' (Qabs q) (lw0_q_of_nat d0) ->
  forall j : nat, (d0 <= j)%nat ->
  QleT' (2 * q_pow (Qabs q) 2)%Q
        (lw0_q_of_nat (Datatypes.S (2 * j))
         * lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * j))))%Q.
Proof.
  intros q d0 Habs j Hj.
  assert (Htwo : QleT' 0 2%Q).
  { apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. }
  assert (Hmono : QleT' (q_pow (Qabs q) 2) (q_pow (lw0_q_of_nat d0) 2)).
  { apply q_pow_mono.
    - apply Qle_to_QleT'. apply Qabs_nonneg.
    - exact Habs. }
  assert (Hsq2 : q_pow (lw0_q_of_nat d0) 2 == lw0_q_of_nat d0 * lw0_q_of_nat d0).
  { cbn [q_pow]. ring. }
  assert (Hstep1 : QleT' (2 * q_pow (Qabs q) 2) (2 * q_pow (lw0_q_of_nat d0) 2)).
  { apply qleT'_mult_compat_l; [exact Htwo | exact Hmono]. }
  assert (Hstep2 : (2 * q_pow (lw0_q_of_nat d0) 2)%Q
                   == lw0_q_of_nat (2 * (d0 * d0))%nat).
  { rewrite Hsq2. change (2%Q) with (lw0_q_of_nat 2).
    rewrite (lw0_pitS_qof_mul 2 (d0 * d0)).
    rewrite (lw0_pitS_qof_mul d0 d0).
    reflexivity. }
  assert (Hstep3 : QleT' (lw0_q_of_nat (2 * (d0 * d0))%nat)
                         (lw0_q_of_nat (Datatypes.S (2 * j)
                                        * Datatypes.S (Datatypes.S (2 * j)))%nat)).
  { apply lw0_q_of_nat_le_mono.
    apply Nat.le_trans with (m := ((2 * j) * j)%nat).
    - apply Nat.le_trans with (m := (2 * (j * j))%nat).
      + apply Nat.mul_le_mono_l. exact (Nat.mul_le_mono d0 j d0 j Hj Hj).
      + rewrite (Nat.mul_assoc 2 j j). apply Nat.le_refl.
    - apply (Nat.mul_le_mono (2 * j) (Datatypes.S (2 * j)) j
               (Datatypes.S (Datatypes.S (2 * j)))); lia. }
  apply (qleT'_trans _ (lw0_q_of_nat (2 * (d0 * d0))%nat) _).
  - apply (qleT'_trans _ (2 * q_pow (lw0_q_of_nat d0) 2)%Q _).
    + exact Hstep1.
    + apply qeq_leT'. apply qeq_imp_qeqT. exact Hstep2.
  - apply (qleT'_trans _ (lw0_q_of_nat (Datatypes.S (2 * j)
                                        * Datatypes.S (Datatypes.S (2 * j)))%nat) _).
    + exact Hstep3.
    + apply qeq_leT'. apply qeq_imp_qeqT. apply lw0_pitS_qof_mul.
Defined.

(* Select lower bound lemma. *)

(* Unfolding lw0_n_select gives 22 + 2 * Nat.max k b, so the index stays    *)
(* at least 2 under any offset j: the direct usable form of the K2 premise  *)
(* (2 <= n).                                                                *)
Lemma leibsep_nsel_bound : forall (b k j : nat),
  (2 <= lw0_n_select b k + j)%nat.
Proof.
  intros b k j. unfold lw0_n_select. lia.
Qed.


(* K2 assembly form with explicitly named premises, two slots. *)

(* False-branch form of the beta squeeze contradiction engine: the two      *)
(* bounds on q (QltT 0 q and q <= 10/3) together with the P1/P2 slot        *)
(* conclusions (s/t/M0) are external interface premises.  The half-amount   *)
(* upper bound Hup combines leibsep_w0n_half (j >= 1, with b pinned to the  *)
(* denominator of q) with the correction-term budget (slot A); Hlow         *)
(* (slot B) is an explicitly named premise.  Each slot is discharged       *)
(* piecewise by its own quantitative supply (slot A by the lw0_F bound     *)
(* budget, slot B by the K1/G4b assembly).  The statement face aligns      *)
(* word for word with the Hup/Hlow shape of leibsep_beta_contra            *)
(* (lw0_F takes two arguments: the polynomial and the truncation order).   *)
Lemma leibsep_false_branch_contra :
  forall (q : Q) (k j : nat) (s t : Q) (M0 : nat) (eps : Q),
  QltT 0 q ->
  QleT' q (10 / 3)%Q ->
  QltT 0 eps ->
  (1 <= j)%nat ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                             (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                           (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j)) q) * t
         + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                  (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))) q) * s
         + eps)%Q
        (1 # 2)%Q ->
  QltT (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                            (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                          (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j)) q) * t
        + Qabs (qpoly_eval (qpoly_deriv
                 (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                   (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))
                 (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j))) q) * s
        + eps)%Q
       (q_fact (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j)
        * (lw0_Wb (Zpos (Qden q) # 1)%Q q
             (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j) 0%nat
           - lw0_Wb (Zpos (Qden q) # 1)%Q q
             (lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) k + j) 1%nat))%Q ->
  Id false true.
Proof.
  intros q k j s t M0 eps Hq Hq103 Heps Hj Hs Ht HCA HCB.
  pose (b := (Zpos (Qden q) # 1)%Q).
  pose (n0 := (lw0_n_select (10 * lw0_pi_d0_of b) k + j)%nat).
  pose (C := (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b n0) n0) q) * t
             + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b n0) n0)) q) * s
             + eps)%Q).
  assert (Hbh : QltT 0 b) by apply lw0_pi_b_den_pos.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Hbabs : b == Qabs b).
  { symmetry. apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hbh. }
  assert (Hbd0 : QleT' b (lw0_q_of_nat (lw0_pi_d0_of b))).
  { apply (qleT'_trans _ (Qabs b) _).
    - apply qeq_leT'. apply qeq_imp_qeqT. exact Hbabs.
    - apply lw0_pi_d0_absorb.
      exact (qeq_ltT b (Qabs b) (qeq_imp_qeqT b (Qabs b) Hbabs) Hbh). }
  assert (Hn : (2 <= n0)%nat).
  { unfold n0. unfold lw0_n_select. lia. }
  assert (Hv : QltT (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q).
  { exact (leibsep_w0n_half b q (lw0_pi_d0_of b) k j Hbh Hq0 Hq103 Hbd0 Hj). }
  assert (Hup : QltT (q_fact n0 * lw0_Wb b q n0 0 + C)%Q 1%Q).
  { apply Qlt_to_QltT.
    assert (Hvlt : Qlt (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q)
      by (apply QltT_to_Qlt; exact Hv).
    assert (HvC : Qlt (q_fact n0 * lw0_Wb b q n0 0 + C)%Q ((1 # 2) + C)%Q).
    { exact (proj2 (Qplus_lt_l (q_fact n0 * lw0_Wb b q n0 0) (1 # 2)%Q C) Hvlt). }
    assert (HleC : Qle ((1 # 2) + C)%Q 1%Q).
    { apply QleT'_to_Qle.
      apply (qleT'_trans _ ((1 # 2) + (1 # 2))%Q _).
      - apply qleT'_plus_compat; [apply qleT'_refl | exact HCA].
      - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
    exact (Qlt_le_trans _ _ _ HvC HleC). }
  exact (leibsep_beta_contra q n0 s t M0 eps Hbh Hq Hq103 Hn Hs Ht Heps Hup HCB).
Defined.

Print Assumptions leibsep_ratio_slot.
Print Assumptions leibsep_nsel_bound.
Print Assumptions leibsep_false_branch_contra.

(* two-positivity sum for Qlt (auxiliary bookkeeping lemma) *)
Lemma qlt0_plus : forall a b : Q, Qlt 0 a -> Qlt 0 b -> Qlt 0 (a + b)%Q.
Proof.
  intros a b Ha Hb.
  apply (Qlt_trans 0 b (a + b)%Q Hb).
  exact (leibsep_qlt_wd2 (0 + b)%Q (a + b)%Q b (a + b)%Q
           (Qplus_0_l b) (Qeq_refl (a + b)%Q)
           (proj2 (Qplus_lt_l 0 a b) Ha)).
Qed.

Lemma leibsep_q_kernel_gate_carrier :
  forall (q : Q) (eps0 : Q) (N0 Nv : nat) (s t : Q) (M0 : nat),
  QltT 0 eps0 ->
  (forall n : nat, NatLe N0 n ->
     QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q) ->
  (forall n : nat, (Nv <= n)%nat -> QltT (lw0m_e n) (eps0 * (1 # 4))%Q) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s) ->
  (forall m : nat, (M0 <= m)%nat ->
     QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t) ->
     QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat)) q) * t
          + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))) q) * s
          + eps0 * (1 # 8))%Q (1 # 2)%Q ->
     QltT (Qabs (qpoly_eval (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat)) q) * t
          + Qabs (qpoly_eval (qpoly_deriv
                  (lw0_F (lw0_niven_f q (Zpos (Qden q) # 1)%Q
                    ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))
                  ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat))) q) * s
          + eps0 * (1 # 8))%Q
         (q_fact ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat)
        * (lw0_Wb (Zpos (Qden q) # 1)%Q q ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat) 0%nat
         - lw0_Wb (Zpos (Qden q) # 1)%Q q ((lw0_n_select (10 * lw0_pi_d0_of ((Zpos (Qden q) # 1)%Q)) 0 + 1)%nat) 1%nat))%Q ->
  sigT (fun c : Q => And (QltT 0 c)
    (sigT (fun N : nat => forall m : nat, NatLe N m ->
      QltT c (Qabs ((lw0m_xL m - q)%Q))))).
Proof.
  intros q eps0 N0 Nv s t M0 Heps0 HN0 HNv Hs Ht HP1 HP2.
  assert (HN1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hc8lt : Qlt 0 (eps0 * (1 # 8)))
    by (apply (Qmult_lt_0_compat eps0 (1 # 8));
        [ apply QltT_to_Qlt; exact Heps0 | vm_compute; reflexivity ]).
  assert (Hc8ltT : QltT 0 (eps0 * (1 # 8))%Q) by (apply Qlt_to_QltT; exact Hc8lt).
  assert (Hj01 : (1 <= 1)%nat) by lia.
  destruct (leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q) eqn:Egate.
  - (* gate true: guarded kernel with witness c := 2*c0 *)
    assert (Hcpos : QltT 0 (2 * (eps0 * (1 # 8)))%Q).
    { apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat 2 (eps0 * (1 # 8)));
        [ vm_compute; reflexivity | exact Hc8lt ]. }
    assert (Hguard : QltT (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL (Nat.max Nv 1) - q)%Q)))
      by (apply leibsep_gate_open_true; exact Egate).
    destruct (leibsep_q_kernel_guarded q (Nat.max Nv 1) (eps0 * (1 # 8))%Q HN1 Hguard)
      as [M HM].
    exists (2 * (eps0 * (1 # 8)))%Q. split.
    + exact Hcpos.
    + exists M. exact HM.
  - (* gate false: shore double-landing + P1/P2 slots + w0n_half + slot A/B *)
    assert (Hq103 : QleT' q (10 / 3)%Q)
      by exact (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0 HNv Egate).
    assert (Hq : QltT 0 q)
      by exact (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0 HNv Egate).
    assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
    pose (b := (Zpos (Qden q) # 1)%Q).
    pose (n0 := ((lw0_n_select (10 * lw0_pi_d0_of b) 0 + 1)%nat)).
    assert (Hbh : QltT 0 b) by apply lw0_pi_b_den_pos.
    assert (Hbabs : b == Qabs b).
    { symmetry. apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hbh. }
    assert (Hbd0 : QleT' b (lw0_q_of_nat (lw0_pi_d0_of b))).
    { apply (qleT'_trans b (Qabs b) (lw0_q_of_nat (lw0_pi_d0_of b))).
      - apply qeq_leT'. apply qeq_imp_qeqT. exact Hbabs.
      - apply lw0_pi_d0_absorb.
        exact (qeq_ltT b (Qabs b) (qeq_imp_qeqT b (Qabs b) Hbabs) Hbh). }
    assert (Hv : QltT (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q)
      by exact (leibsep_w0n_half b q (lw0_pi_d0_of b) 0 1 Hbh Hq0 Hq103 Hbd0 Hj01).
    (* upper composite C: the endpoint caps s and t enter as premises *)
    pose (C := (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b n0) n0) q) * t
              + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b n0) n0)) q) * s
              + (eps0 * (1 # 8))%Q)%Q).
    assert (HCA : QleT' C (1 # 2)%Q)
      by exact HP1.
    assert (Hvlt : Qlt (q_fact n0 * lw0_Wb b q n0 0)%Q (1 # 2)%Q)
      by (apply QltT_to_Qlt; exact Hv).
    assert (HvC : Qlt (q_fact n0 * lw0_Wb b q n0 0 + C)%Q ((1 # 2) + C)%Q)
      by exact (proj2 (Qplus_lt_l (q_fact n0 * lw0_Wb b q n0 0) (1 # 2)%Q C) Hvlt).
    assert (HleC : Qle ((1 # 2) + C)%Q 1%Q).
    { apply QleT'_to_Qle.
      apply (qleT'_trans ((1 # 2) + C)%Q ((1 # 2) + (1 # 2))%Q 1%Q).
      - apply qleT'_plus_compat; [apply qleT'_refl | exact HCA].
      - apply qeq_leT'. apply qeq_imp_qeqT. ring. }
    assert (Hup : QltT (q_fact n0 * lw0_Wb b q n0 0 + C)%Q 1%Q)
      by (apply Qlt_to_QltT; exact (Qlt_le_trans _ _ _ HvC HleC)).
    assert (HCB : QltT C (q_fact n0 * (lw0_Wb b q n0 0%nat - lw0_Wb b q n0 1%nat))%Q)
      by exact HP2.
    assert (Hcontra : Id false true).
    { exact (leibsep_false_branch_contra q 0 1 s t M0
             (eps0 * (1 # 8))%Q Hq Hq103 Hc8ltT Hj01 Hs Ht HCA HCB). }
    discriminate Hcontra || inversion Hcontra.
Defined.


Print Assumptions qlt0_plus.
Print Assumptions leibsep_q_kernel_gate_carrier.
