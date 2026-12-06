(* ============================================================================================== *)
(* Module   : lw0leaf_lw03                                                                        *)
(* Mission. For the W band weight lw0_Wb with a slack quality band q <= 10/3 + d: the             *)
(* cross-multiplied rate core, the ratio bound lw0_Wb b q n (Datatypes.S j) <= lw0_Wb b q n j *   *)
(* rho(d) with explicit rate rho(d) = (10/3 + d)^2 * (5/84), the strict first pair under rho(d) < *)
(* 1, strict decrease of the whole W band sequence in step index j; plus two supporting facts     *)
(* leibsep_qnat_mul (multiplicativity of lw0_q_of_nat) and leibsep_Wb_poly_nat                    *)
(* (cross-multiplication inequality on nat).                                                      *)
(* Dependencies. lw0leaf_lw01 (leibsep_qlt_5, leibsep_qlt_84, and nat positivity facts            *)
(* leibsep_nat_pos2, leibsep_nat_pos3, leibsep_nat_pos23, leibsep_nat_pos24); LW0PiIrrational     *)
(* (lw0_Wb, lw0_q_of_nat, lw0_Wb_pos, lw0_Wb_nonneg, lw0_Wb_ratio_eq, lw0_frac_le,                *)
(* lw0_mul_lt_one, lw0_qcompat4, lw0_qcompat_l, lw0_qcompat_r, lw0_QltT_le, lw0_q_of_nat_le_mono, *)
(* lw0_q_of_nat_nonneg, lw0_q_of_nat_lt0T); S02_CauchyComplete (QltT, QleT', qleT'_trans,         *)
(* qeq_leT', Qle_to_QleT', QltT_to_Qlt, QleT'_to_Qle, qmult_ltT_0_compat); Stdlib QArith, Lia,    *)
(* ZArith.                                                                                        *)
(* References. Niven-style W band estimates; baseline bounds lw0_Wb_ratio_bound, lw0_Wb_lt01 and  *)
(* lw0_Wb_seq_dec_strict of LW0PiIrrational are stated there for q <= 10/3 and relaxed here to q  *)
(* <= 10/3 + d, rate constant 25/27 replaced by rho(d); at d = 0, rho = 125/189 < 25/27.          *)
(* Constructivity. All inequality conclusions live in Set-level QleT'/QltT faces and end Defined; *)
(* the two pure-Prop Qeq and nat bridges end Qed; assumption-free, no abandoned proofs, no        *)
(* classical extensions.                                                                          *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" lw0leaf_lw03.v                      *)
(* ============================================================================================== *)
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

(* ============================================================ *)
(* Section 6: the slack family of the W band with q <= 10/3 + d.            *)
(*   The baseline bounds lw0_Wb_ratio_bound, lw0_Wb_lt01 and                *)
(*   lw0_Wb_seq_dec_strict assume q <= 10/3; this family relaxes the        *)
(*   band to q <= 10/3 + d and replaces the rate constant 25/27 by the      *)
(*   explicit closed form rho(d) = (10/3 + d)^2 * (5/84); at d = 0 the      *)
(*   rate rho = 125/189 < 25/27 is sharper.  The cross-multiplication       *)
(*   fact on nat polynomials, 84 * (n+2j+2) * (n+2j+3) <=                   *)
(*   5 * (2j+2) * (2j+3) * (2n+2j+3) * (2n+2j+4) for n >= 2, with          *)
(*   equality at (n, j) = (2, 0), is closed by nia and lifted to Q by       *)
(*   the monotonicity of lw0_q_of_nat.  The alternating sequence            *)
(*   assembly itself lives in the general piece lw0_altseq_cauchy and       *)
(*   is not repeated here.                                                  *)
(* ============================================================ *)

Lemma leibsep_qnat_mul : forall a b : nat,
  lw0_q_of_nat (a * b)%nat == lw0_q_of_nat a * lw0_q_of_nat b.
Proof.
  intros a b. unfold lw0_q_of_nat, Qmult, Qeq.
  rewrite Nat2Z.inj_mul. reflexivity.
Qed.

Lemma leibsep_Wb_poly_nat : forall (n j : nat), (2 <= n)%nat ->
  (84 * (n + 2*j+2) * (n+2*j+3) <=
   5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4))%nat.
Proof.
  intros n j Hn. destruct n as [|[|u]];
    [ destruct (Nat.nle_succ_0 1 Hn)
    | destruct (Nat.nle_succ_0 0 (proj2 (Nat.succ_le_mono 1 0) Hn)) | ].
  nia.
Qed.

(* Rate core: q^2 * X * 84 <= Y * Qd^2 * 5, obtained by composing          *)
(* q <= Qd with the nat polynomial fact on the two lifted factors.         *)
Lemma leibsep_Wb_cross : forall (q Qd : Q) (n j : nat),
  QltT 0 q -> QleT' q Qd -> (2 <= n)%nat ->
  QleT' (q * q * lw0_q_of_nat (n + 2*j+2) * lw0_q_of_nat (n + 2*j+3) * (84 # 1))
        (lw0_q_of_nat (2*j+2) * lw0_q_of_nat (2*j+3) * lw0_q_of_nat (2*n+2*j+3)
         * lw0_q_of_nat (2*n+2*j+4) * (Qd * Qd) * (5 # 1))%Q.
Proof.
  intros q Qd n j Hq Hband Hn.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (Hqq : QleT' (q * q) (Qd * Qd)).
  { apply (lw0_qcompat4 q Qd q Qd); assumption. }
  assert (Hpoly : QleT' (lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))
                        (lw0_q_of_nat
                          (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4))))
    by (apply lw0_q_of_nat_le_mono; apply (leibsep_Wb_poly_nat n j Hn)).
  assert (Hnn1 : QleT' 0 (q * q)).
  { apply Qle_to_QleT'. apply Qlt_le_weak.
    apply Qmult_lt_0_compat; apply QltT_to_Qlt; exact Hq. }
  assert (Hnn2 : QleT' 0 (lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3))))
    by (apply lw0_q_of_nat_nonneg).
  pose proof (lw0_qcompat4 (q * q) (Qd * Qd)
               (lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))
               (lw0_q_of_nat
                 (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4)))
               Hnn1 Hqq Hnn2 Hpoly) as Hcomb.
  assert (EnL : (q * q * lw0_q_of_nat (n + 2*j+2) * lw0_q_of_nat (n + 2*j+3)
                 * (84 # 1))%Q ==
                ((q * q) * lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))%Q).
  { rewrite !leibsep_qnat_mul.
    assert (Eq84 : lw0_q_of_nat 84 == (84 # 1)) by reflexivity.
    rewrite Eq84. ring. }
  assert (EnR : ((Qd * Qd)
                 * lw0_q_of_nat (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4)))%Q ==
                (lw0_q_of_nat (2*j+2) * lw0_q_of_nat (2*j+3) * lw0_q_of_nat (2*n+2*j+3)
                 * lw0_q_of_nat (2*n+2*j+4) * (Qd * Qd) * (5 # 1))%Q).
  { rewrite !leibsep_qnat_mul.
    assert (Eq5 : lw0_q_of_nat 5 == (5 # 1)) by reflexivity.
    rewrite Eq5. ring. }
  apply (qleT'_trans
          (q * q * lw0_q_of_nat (n + 2*j+2) * lw0_q_of_nat (n + 2*j+3) * (84 # 1))
          ((q * q) * lw0_q_of_nat (84 * (n + 2*j+2) * (n+2*j+3)))).
  - apply qeq_leT'. apply qeq_imp_qeqT. exact EnL.
  - apply (qleT'_trans _
            ((Qd * Qd)
             * lw0_q_of_nat (5 * (2*j+2) * (2*j+3) * (2*n+2*j+3) * (2*n+2*j+4)))).
    + exact Hcomb.
    + apply qeq_leT'. apply qeq_imp_qeqT. exact EnR.
Defined.

(* Part 1: the slack ratio bound, a slack variant of the baseline          *)
(* lw0_Wb_ratio_bound.                                                     *)
Lemma leibsep_Wb_ratio_bound_slack : forall (b q d : Q) (n j : nat),
  QleT' 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QleT' (lw0_Wb b q n (Datatypes.S j))
        (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))%Q.
Proof.
  intros b q d n j Hb0 Hq Hband Hn.
  assert (Hq0 : QleT' 0 q) by (apply lw0_QltT_le; exact Hq).
  assert (HQd : QleT' 0 (10 / 3 + d)%Q)
    by (apply (qleT'_trans (0 # 1) q); assumption).
  assert (HQd2 : QleT' 0 ((10 / 3 + d) * (10 / 3 + d))%Q).
  { apply (qleT'_trans (0 # 1) (0 * (10 / 3 + d))%Q).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r); [exact HQd | exact HQd]. }
  assert (HRho0 : QleT' 0 (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))).
  { apply (qleT'_trans (0 # 1) (0 * Qinv (84 # 1))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r (0 # 1) ((10 / 3 + d) * (10 / 3 + d) * (5 # 1))
               (Qinv (84 # 1))).
      + apply (qleT'_trans (0 # 1) (0 * (5 # 1))).
        * apply qeq_leT'. apply qeq_imp_qeqT. ring.
        * apply (lw0_qcompat_r (0 # 1) ((10 / 3 + d) * (10 / 3 + d)) (5 # 1)).
          -- exact HQd2.
          -- apply Qle_to_QleT'. apply Qlt_le_weak. exact leibsep_qlt_5.
      + apply Qle_to_QleT'. apply Qlt_le_weak. apply Qinv_lt_0_compat.
        exact leibsep_qlt_84. }
  assert (Hden : QltT 0 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                         lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. apply qmult_ltT_0_compat.
      + apply qmult_ltT_0_compat; apply lw0_q_of_nat_lt0T;
          [ apply leibsep_nat_pos2 | apply leibsep_nat_pos3 ].
      + apply lw0_q_of_nat_lt0T. apply leibsep_nat_pos23.
    - apply QltT_to_Qlt. apply lw0_q_of_nat_lt0T. apply leibsep_nat_pos24. }
  assert (Hnnqq : QleT' 0 (q * q)).
  { apply Qle_to_QleT'. apply Qlt_le_weak.
    apply Qmult_lt_0_compat; apply QltT_to_Qlt; exact Hq. }
  assert (Hnum0 : QleT' 0 ((q * q * lw0_q_of_nat (n + 2*j + 2))
                           * lw0_q_of_nat (n + 2*j + 3))).
  { apply (qleT'_trans (0 # 1) (0 * lw0_q_of_nat (n + 2*j + 3))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r).
      + apply (qleT'_trans (0 # 1) (0 * lw0_q_of_nat (n + 2*j + 2))).
        * apply qeq_leT'. apply qeq_imp_qeqT. ring.
        * apply (lw0_qcompat_r); [exact Hnnqq | apply lw0_q_of_nat_nonneg].
      + apply lw0_q_of_nat_nonneg. }
  assert (Hratio0 : QleT' 0 (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
                       / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                          lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))).
  { apply (qleT'_trans (0 # 1)
            (0 * Qinv (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                       lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (lw0_qcompat_r).
      + exact Hnum0.
      + apply Qle_to_QleT'. apply Qlt_le_weak. apply Qinv_lt_0_compat.
        apply QltT_to_Qlt. exact Hden. }
  apply (qleT'_trans (lw0_Wb b q n (Datatypes.S j))
          (lw0_Wb b q n j *
           (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
            / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
               lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply (lw0_Wb_ratio_eq b q n j).
  - apply (qleT'_trans
            (lw0_Wb b q n j *
             (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
              / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                 lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))))
            (lw0_Wb b q n j *
             (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))).
    + apply (lw0_qcompat_l
              (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
               / (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                  lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4)))
              (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))
              (lw0_Wb b q n j)).
      * apply (lw0_frac_le
                 (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3))
                 (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                  lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4))
                 (((10 / 3 + d) * (10 / 3 + d)) * (5 # 1)) (84 # 1)).
        -- exact Hden.
        -- apply Qlt_to_QltT. exact leibsep_qlt_84.
        -- apply (qleT'_trans
                   (q * q * lw0_q_of_nat (n + 2*j + 2) * lw0_q_of_nat (n + 2*j + 3)
                    * (84 # 1))
                   (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                    lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) *
                    ((10 / 3 + d) * (10 / 3 + d)) * (5 # 1))
                   (lw0_q_of_nat (2*j + 2) * lw0_q_of_nat (2*j + 3) *
                    lw0_q_of_nat (2*n + 2*j + 3) * lw0_q_of_nat (2*n + 2*j + 4) *
                    (((10 / 3 + d) * (10 / 3 + d)) * (5 # 1)))).
           ++ apply (leibsep_Wb_cross q (10 / 3 + d)%Q n j Hq Hband Hn).
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * exact (lw0_Wb_nonneg b q n j Hb0 Hq0).
      * exact Hratio0.
    + apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
Defined.

(* Part 2: the strict first pair, a slack variant of lw0_Wb_lt01 with      *)
(* the explicit premise rho < 1.                                           *)
Lemma leibsep_Wb_lt01_slack : forall (b q d : Q) (n : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT (lw0_Wb b q n 1) (lw0_Wb b q n 0).
Proof.
  intros b q d n Hb0 Hq Hband Hn Hrho1.
  apply Qlt_to_QltT.
  assert (Hb : QleT' (lw0_Wb b q n 1)
                     (lw0_Wb b q n 0 * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))))
    by (apply leibsep_Wb_ratio_bound_slack;
        [apply lw0_QltT_le; exact Hb0 | exact Hq | exact Hband | exact Hn]).
  assert (HW0pos : Qlt 0 (lw0_Wb b q n 0))
    by (apply QltT_to_Qlt; apply lw0_Wb_pos; assumption).
  assert (Hlt : Qlt (lw0_Wb b q n 0 * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
                    (lw0_Wb b q n 0))
    by (apply lw0_mul_lt_one; [exact HW0pos | apply QltT_to_Qlt; exact Hrho1]).
  apply (Qle_lt_trans (lw0_Wb b q n 1)
          (lw0_Wb b q n 0 * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
          (lw0_Wb b q n 0)).
  - apply QleT'_to_Qle. exact Hb.
  - exact Hlt.
Defined.

(* Part 3: strict decrease along the sequence, a slack variant of          *)
(* lw0_Wb_seq_dec_strict.                                                  *)
Lemma leibsep_Wb_seq_dec_strict_slack : forall (b q d : Q) (n j : nat),
  QltT 0 b -> QltT 0 q -> QleT' q (10 / 3 + d)%Q -> (2 <= n)%nat ->
  QltT (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)) 1 ->
  QltT (lw0_Wb b q n (Datatypes.S j)) (lw0_Wb b q n j).
Proof.
  intros b q d n j Hb0 Hq Hband Hn Hrho1.
  apply Qlt_to_QltT.
  assert (Hb : QleT' (lw0_Wb b q n (Datatypes.S j))
                     (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1))))
    by (apply leibsep_Wb_ratio_bound_slack;
        [apply lw0_QltT_le; exact Hb0 | exact Hq | exact Hband | exact Hn]).
  assert (HWjpos : Qlt 0 (lw0_Wb b q n j))
    by (apply QltT_to_Qlt; apply lw0_Wb_pos; assumption).
  assert (Hlt : Qlt (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
                    (lw0_Wb b q n j))
    by (apply lw0_mul_lt_one; [exact HWjpos | apply QltT_to_Qlt; exact Hrho1]).
  apply (Qle_lt_trans (lw0_Wb b q n (Datatypes.S j))
          (lw0_Wb b q n j * (((10 / 3 + d) * (10 / 3 + d) * (5 # 1)) / (84 # 1)))
          (lw0_Wb b q n j)).
  - apply QleT'_to_Qle. exact Hb.
  - exact Hlt.
Defined.
