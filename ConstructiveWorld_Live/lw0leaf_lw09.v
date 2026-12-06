(* ========================================================================= *)
(* Module   : lw0leaf_lw09                                                   *)
(* Mission. For rational b and q with 0 < b, 0 <= q, q <= 10/3, b <= d:      *)
(*   the band value lw0_Wb b q n 0 contracts by the factor 1/5 when the      *)
(*   order advances one step beyond 20*d (leibsep_w0n_step); j such steps    *)
(*   give the decay (1/5)^j (leibsep_w0n_pow); past the selection index      *)
(*   lw0_n_select (10*d) k the band value falls below 1/2                    *)
(*   (leibsep_w0n_half); conclusions are carried by QltT and QleT' on Q.     *)
(*   A cross-multiplication transfer for positive denominators               *)
(*   (leibsep_w0n_xfer) backs the contraction step.                          *)
(* Dependencies. Stdlib QArith, Qabs, Qminmax, Lia, ZArith, ArithRing;       *)
(*   S01_BaseRing; S02_CauchyComplete; S03_QExp; S10_KVQuantTrig;            *)
(*   PiEnvelope; UpReqIrrationalCriterion; UpReqAltSumPos; LW2TrigBridge;    *)
(*   LW0MLicBridge; LW0PiIrrational; lw0leaf_lw08.                           *)
(* References. The Wigner-type band lw0_Wb of LW0PiIrrational; with          *)
(*   q * q <= 100/9 = (10/3)^2 and 20*d <= n the weighted factorial head     *)
(*   stays below one fifth of the previous band value.                       *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   lw0leaf_lw09.v                                                          *)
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
From Stdlib Require Import ArithRing.
Require Export lw0leaf_lw08.


(* Section 1 overview: the half-band widget family. leibsep_w0n_xfer         *)
(* moves a QleT' bound across positive denominators by cross-multiplying     *)
(* and cancelling; leibsep_w0n_step contracts the band value by 1/5 per      *)
(* step beyond 20*d; leibsep_w0n_pow iterates the contraction;               *)
(* leibsep_w0n_half lands the band below 1/2 past the selection index.       *)

(* Cross-multiplication transfer: multiply both sides by the positive        *)
(* denominator and cancel it (cancellation goes through the dedicated        *)
(* lemma; every product identity is closed by ring at the outermost level).  *)
Lemma leibsep_w0n_xfer : forall A B C D : Q,
  QltT 0 C -> QltT 0 D ->
  QleT' (A * D) (B * C) ->
  QleT' (A * / C) (B * / D).
Proof.
  intros A B C D HC HD H.
  assert (Hpos : QltT 0 (C * D)).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - exact (QltT_to_Qlt _ _ HC).
    - exact (QltT_to_Qlt _ _ HD). }
  assert (Hbr1 : ((A * / C) * (C * D))%Q == A * D).
  { transitivity ((A * (C * / C)) * D)%Q.
    - ring.
    - rewrite (Qmult_inv_r C (lw0_pitS_qne0_of_pos C HC)). ring. }
  assert (Hbr3 : ((B * / D) * (C * D))%Q == B * C).
  { transitivity ((B * (D * / D)) * C)%Q.
    - ring.
    - rewrite (Qmult_inv_r D (lw0_pitS_qne0_of_pos D HD)). ring. }
  apply (lw0_pitS_qmult_reg_r (A * / C) (B * / D) (C * D) Hpos).
  apply Qle_to_QleT'.
  apply (Qle_trans ((A * / C) * (C * D))%Q (A * D)%Q ((B * / D) * (C * D))%Q).
  - apply leibsep_qeq_le. exact Hbr1.
  - apply (Qle_trans (A * D)%Q (B * C)%Q ((B * / D) * (C * D))%Q).
    + exact (QleT'_to_Qle _ _ H).
    + apply leibsep_qeq_le. exact (Qeq_sym _ _ Hbr3).
Defined.

Lemma leibsep_w0n_step : forall (b q : Q) (d n : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3)%Q -> QleT' b (lw0_q_of_nat d) ->
  (20 * d <= n)%nat ->
  QleT' (q_fact (Datatypes.S n) * lw0_Wb b q (Datatypes.S n) 0)%Q
        ((1 # 5) * (q_fact n * lw0_Wb b q n 0))%Q.
Proof.
  intros b q d n Hb Hq0 Hq103 Hbd Hn.
  unfold lw0_Wb.
  replace (2 * Datatypes.S n + 2 * 0 + 2)%nat
    with (Datatypes.S (Datatypes.S (2 * n + 2)))%nat by lia.
  replace (Datatypes.S n + 2 * 0 + 1)%nat
    with (Datatypes.S (Datatypes.S n))%nat by lia.
  replace (2 * n + 2 * 0 + 2)%nat with (2 * n + 2)%nat by lia.
  replace (n + 2 * 0 + 1)%nat with (Datatypes.S n)%nat by lia.
  replace (2 * 0 + 1)%nat with 1%nat by lia.
  assert (E1009 : ((10 / 3) * (10 / 3))%Q == (100 # 9)%Q) by reflexivity.
  assert (En2 : (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)
                == lw0_q_of_nat (Datatypes.S (Datatypes.S n))) by reflexivity.
  assert (Ed : (Z.of_nat d # 1) == lw0_q_of_nat d) by reflexivity.
  assert (En4 : (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                == lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * n + 2)))) by reflexivity.
  assert (En3 : (Z.of_nat (Datatypes.S (2 * n + 2)) # 1)
                == lw0_q_of_nat (Datatypes.S (2 * n + 2))) by reflexivity.
  assert (Enat : (9 * Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2)
                   = 18 * (2 * n + 3) * Datatypes.S (Datatypes.S n))%nat) by ring.
  assert (Hqp2 : QleT' (q * q) (100 # 9)).
  { apply (qleT'_trans (q * q) (q_pow q 2) (100 # 9)).
    - apply (qeq_leT' (q * q) (q_pow q 2)).
      apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ q 1)),
              (qeqT_imp_qeq _ _ (q_pow_succ q 0)). cbn [q_pow]. ring.
    - apply (qleT'_trans (q_pow q 2) (q_pow (10 / 3) 2) (100 # 9)).
      + exact (q_pow_mono q (10 / 3) 2 Hq0 Hq103).
      + apply (qeq_leT' (q_pow (10 / 3) 2) (100 # 9)).
        apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (10 / 3) 1)),
                (qeqT_imp_qeq _ _ (q_pow_succ (10 / 3) 0)). cbn [q_pow].
        transitivity ((10 / 3) * (10 / 3))%Q.
        * ring.
        * exact E1009. }
  assert (HXY : QleT' (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))
                      ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9))).
  { apply (qleT'_trans
            (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))
            ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (q * q))
            ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply Qle_to_QleT'.
      apply (lw0_q_mult_le_l (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)).
      + apply (Qlt_le_weak 0). apply QltT_to_Qlt.
        exact (lw0_q_of_nat_lt0T_S (Datatypes.S n)).
      + exact (QleT'_to_Qle _ _ Hqp2). }
  assert (Hl1 : QleT' (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
                      ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))).
  { apply (qleT'_trans
            (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
            (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * b)
            ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * b)
              (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (Z.of_nat d # 1))
              ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))).
      + apply Qle_to_QleT'.
        apply (lw0_q_mult_le_l (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))).
        * apply Qmult_le_0_compat.
          -- apply Qmult_le_0_compat.
             ++ exact (QleT'_to_Qle _ _ Hq0).
             ++ exact (QleT'_to_Qle _ _ Hq0).
          -- apply (Qlt_le_weak 0). apply QltT_to_Qlt.
             exact (lw0_q_of_nat_lt0T_S (Datatypes.S n)).
        * exact (QleT'_to_Qle _ _ Hbd).
      + apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  assert (Hl2 : QleT' ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
                      ((Z.of_nat d # 1)
                       * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l (Z.of_nat d # 1)).
    - exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg d)).
    - exact (QleT'_to_Qle _ _ HXY). }
  assert (E500 : 500%Q == lw0_q_of_nat 500) by reflexivity.
  assert (Hbr500 : ((Z.of_nat d # 1)
                    * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)) * 45)%Q
                   == lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n))).
  { rewrite En2, Ed.
    transitivity ((500%Q * lw0_q_of_nat d)
                  * lw0_q_of_nat (Datatypes.S (Datatypes.S n)))%Q.
    - ring.
    - rewrite E500.
      rewrite <- (lw0_pitS_qof_mul 500 d).
      rewrite <- (lw0_pitS_qof_mul (500 * d) (Datatypes.S (Datatypes.S n))).
      reflexivity. }
  assert (E9 : 9%Q == lw0_q_of_nat 9) by reflexivity.
  assert (Hbr45 : (((1 # 5) * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                              * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) * 45)%Q
                  == lw0_q_of_nat (9 * Datatypes.S (Datatypes.S (2 * n + 2))
                                   * Datatypes.S (2 * n + 2)))).
  { rewrite En4, En3.
    transitivity (9%Q * (lw0_q_of_nat (Datatypes.S (Datatypes.S (2 * n + 2)))
                         * lw0_q_of_nat (Datatypes.S (2 * n + 2))))%Q.
    - ring.
    - rewrite E9.
      rewrite <- (lw0_pitS_qof_mul (Datatypes.S (Datatypes.S (2 * n + 2)))
                   (Datatypes.S (2 * n + 2))).
      rewrite <- (lw0_pitS_qof_mul 9
                   (Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2))).
      replace (9 * (Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2)))%nat
        with (9 * Datatypes.S (Datatypes.S (2 * n + 2)) * Datatypes.S (2 * n + 2))%nat
        by ring.
      reflexivity. }
  assert (Hl3 : QleT' ((Z.of_nat d # 1)
                       * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))
                      ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                                   * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
  { apply (lw0_pitS_qmult_reg_r
             ((Z.of_nat d # 1)
              * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))
             ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                         * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) 45%Q).
    - apply Qlt_to_QltT. unfold Qlt. reflexivity.
    - apply Qle_to_QleT'.
      apply (Qle_trans
              (((Z.of_nat d # 1)
                * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9))) * 45)%Q
              (lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n)))
              (((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                             * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) * 45)%Q).
      + apply leibsep_qeq_le. exact Hbr500.
      + apply (Qle_trans
                (lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n)))
                (lw0_q_of_nat (9 * Datatypes.S (Datatypes.S (2 * n + 2))
                               * Datatypes.S (2 * n + 2)))
                (((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                             * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))) * 45)%Q).
        * assert (Hmono : QleT' (lw0_q_of_nat (500 * d * Datatypes.S (Datatypes.S n)))
                                (lw0_q_of_nat (9 * Datatypes.S (Datatypes.S (2 * n + 2))
                                               * Datatypes.S (2 * n + 2)))).
          { apply lw0_q_of_nat_le_mono.
            rewrite Enat.
            apply (Nat.le_trans _ (25 * n * Datatypes.S (Datatypes.S n)) _).
            -- apply Nat.mul_le_mono_r. lia.
            -- apply Nat.mul_le_mono_r. lia. }
          exact (QleT'_to_Qle _ _ Hmono).
        * apply leibsep_qeq_le. exact (Qeq_sym _ _ Hbr45). }
  assert (Hheart : QleT' (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
                         ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                                     * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
  { apply (qleT'_trans
            (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
            ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
            ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                        * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
    - exact Hl1.
    - apply (qleT'_trans
              ((Z.of_nat d # 1) * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))
              ((Z.of_nat d # 1)
               * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * (100 # 9)))
              ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                          * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))).
      + exact Hl2.
      + exact Hl3. }
  assert (HheartS : QleT'
    (q_fact (Datatypes.S n)
     * (q_fact (Datatypes.S n) * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)))))
    (q_fact (Datatypes.S n)
     * (q_fact (Datatypes.S n)
         * ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                       * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1)))))).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l (q_fact (Datatypes.S n))).
    - apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
    - apply (lw0_q_mult_le_l (q_fact (Datatypes.S n))).
      + apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
      + exact (QleT'_to_Qle _ _ Hheart). }
  assert (Hcommon : Qle 0
    (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2)))))).
  { apply Qmult_le_0_compat.
    - apply QleT'_to_Qle. apply q_pow_nonneg. exact (lw0_QltT_le b Hb).
    - apply Qmult_le_0_compat.
      + apply QleT'_to_Qle. apply q_pow_nonneg. exact Hq0.
      + apply Qmult_le_0_compat.
        * apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
        * apply Qmult_le_0_compat.
          -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
          -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos. }
  assert (HheartC : QleT'
    (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
     * (q_fact (Datatypes.S n)
         * (q_fact (Datatypes.S n)
             * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))))))
    (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
     * (q_fact (Datatypes.S n)
         * (q_fact (Datatypes.S n)
             * ((1 # 5) * (Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                           * ((Z.of_nat (Datatypes.S (2 * n + 2)) # 1))))))).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l
            (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2)))))).
    - exact Hcommon.
    - exact (QleT'_to_Qle _ _ HheartS). }
  assert (Hprem : QleT'
    ((q_fact (Datatypes.S n)
      * ((b * q_pow b n)
         * (q * (q * q_pow q (2 * n + 2))
             * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n)))))
     * (q_fact n * q_fact 1 * q_fact (2 * n + 2)))
    ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))
     * (q_fact (Datatypes.S n) * q_fact 1
               * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))).
  { apply (qleT'_trans
            ((q_fact (Datatypes.S n)
              * ((b * q_pow b n)
                 * (q * (q * q_pow q (2 * n + 2))
                     * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)
                        * q_fact (Datatypes.S n)))))
             * (q_fact n * q_fact 1 * q_fact (2 * n + 2)))
            (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
             * (q_fact (Datatypes.S n)
                 * (q_fact (Datatypes.S n)
                     * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))))))
            ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))
             * (q_fact (Datatypes.S n) * q_fact 1
                       * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))).
    - apply qeq_leT'. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans
              (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
               * (q_fact (Datatypes.S n)
                   * (q_fact (Datatypes.S n)
                       * (b * (q * q * (Z.of_nat (Datatypes.S (Datatypes.S n)) # 1))))))
              (q_pow b n * (q_pow q (2 * n + 2) * (q_fact n * (q_fact 1 * q_fact (2 * n + 2))))
               * (q_fact (Datatypes.S n)
                   * (q_fact (Datatypes.S n)
                       * ((1 # 5) * ((Z.of_nat (Datatypes.S (Datatypes.S (2 * n + 2))) # 1)
                                     * (Z.of_nat (Datatypes.S (2 * n + 2)) # 1))))))
              ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))
               * (q_fact (Datatypes.S n) * q_fact 1
                         * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))).
      + exact HheartC.
      + apply qeq_leT'. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (2 * n + 2)))),
                (qeqT_imp_qeq _ _ (q_fact_succ (2 * n + 2))).
        ring. }
  assert (Hdso : Qlt 0 (q_fact (Datatypes.S n) * q_fact 1
                         * q_fact (Datatypes.S (Datatypes.S (2 * n + 2))))).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat.
      + apply QltT_to_Qlt. apply q_fact_pos.
      + apply QltT_to_Qlt. apply q_fact_pos.
    - apply QltT_to_Qlt. apply q_fact_pos. }
  assert (Hdno : Qlt 0 (q_fact n * q_fact 1 * q_fact (2 * n + 2))).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat.
      + apply QltT_to_Qlt. apply q_fact_pos.
      + apply QltT_to_Qlt. apply q_fact_pos.
    - apply QltT_to_Qlt. apply q_fact_pos. }
  apply (qleT'_trans
          (q_fact (Datatypes.S n)
           * (q_pow b (Datatypes.S n)
              * q_pow q (Datatypes.S (Datatypes.S (2 * n + 2)))
              * q_fact (Datatypes.S (Datatypes.S n))
              / (q_fact (Datatypes.S n) * q_fact 1
                 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2))))))
          ((q_fact (Datatypes.S n)
            * ((b * q_pow b n)
               * (q * (q * q_pow q (2 * n + 2))
                   * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)
                      * q_fact (Datatypes.S n)))))
           / (q_fact (Datatypes.S n) * q_fact 1
              * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
          ((1 # 5) * (q_fact n
                      * (q_pow b n * q_pow q (2 * n + 2) * q_fact (Datatypes.S n)
                         / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))))).
  - apply qeq_leT'. apply qeq_imp_qeqT.
    unfold Qdiv.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ b n)),
            (qeqT_imp_qeq _ _ (q_pow_succ q (Datatypes.S (2 * n + 2)))),
            (qeqT_imp_qeq _ _ (q_pow_succ q (2 * n + 2))),
            (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S n))).
    ring.
  - apply (qleT'_trans
            ((q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n))))) / (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
            ((q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n))))) * / (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
            ((1 # 5) * (q_fact n * (q_pow b n * q_pow q (2 * n + 2) * q_fact (Datatypes.S n) / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))))).
    + apply qeq_leT'. apply qeq_imp_qeqT.
      unfold Qdiv.
      ring.
    + apply (qleT'_trans
              ((q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n))))) * / (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2)))))
              (((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n))))) * / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))
              ((1 # 5) * (q_fact n * (q_pow b n * q_pow q (2 * n + 2) * q_fact (Datatypes.S n) / (q_fact n * q_fact 1 * q_fact (2 * n + 2)))))).
      * exact (leibsep_w0n_xfer
                 (q_fact (Datatypes.S n) * ((b * q_pow b n) * (q * (q * q_pow q (2 * n + 2)) * ((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1) * q_fact (Datatypes.S n)))))
                 ((1 # 5) * (q_fact n * (q_pow b n * (q_pow q (2 * n + 2) * q_fact (Datatypes.S n)))))
                 (q_fact (Datatypes.S n) * q_fact 1 * q_fact (Datatypes.S (Datatypes.S (2 * n + 2))))
                 (q_fact n * q_fact 1 * q_fact (2 * n + 2))
                 (Qlt_to_QltT _ _ Hdso) (Qlt_to_QltT _ _ Hdno) Hprem).
      * apply qeq_leT'. apply qeq_imp_qeqT. unfold Qdiv. ring.
Defined.

Lemma leibsep_w0n_pow : forall (b q : Q) (d n j : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3)%Q -> QleT' b (lw0_q_of_nat d) ->
  (20 * d <= n)%nat ->
  QleT' (q_fact (n + j) * lw0_Wb b q (n + j) 0)%Q
        (q_pow (1 # 5) j * (q_fact n * lw0_Wb b q n 0))%Q.
Proof.
  intros b q d n j Hb Hq0 Hq103 Hbd Hn.
  induction j as [| j IH].
  - replace (n + 0)%nat with n%nat by lia.
    apply (qeq_leT' (q_fact n * lw0_Wb b q n 0)
                    (q_pow (1 # 5) 0 * (q_fact n * lw0_Wb b q n 0))).
    apply qeq_imp_qeqT. cbn [q_pow]. ring.
  - replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j))%nat by lia.
    apply (qleT'_trans
            (q_fact (Datatypes.S (n + j)) * lw0_Wb b q (Datatypes.S (n + j)) 0)
            ((1 # 5) * (q_fact (n + j) * lw0_Wb b q (n + j) 0))
            (q_pow (1 # 5) (Datatypes.S j) * (q_fact n * lw0_Wb b q n 0))).
    + apply (leibsep_w0n_step b q d (n + j) Hb Hq0 Hq103 Hbd ltac:(lia)).
    + apply (qleT'_trans
              ((1 # 5) * (q_fact (n + j) * lw0_Wb b q (n + j) 0))
              ((1 # 5) * (q_pow (1 # 5) j * (q_fact n * lw0_Wb b q n 0)))
              (q_pow (1 # 5) (Datatypes.S j) * (q_fact n * lw0_Wb b q n 0))).
      * apply Qle_to_QleT'.
        apply (lw0_q_mult_le_l (1 # 5)%Q).
        -- unfold Qle. cbn [Qnum Qden]. lia.
        -- exact (QleT'_to_Qle _ _ IH).
      * apply qeq_leT'. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 # 5) j)). ring.
Defined.

Lemma leibsep_w0n_half : forall (b q : Q) (d k j : nat),
  QltT 0 b -> QleT' 0 q -> QleT' q (10 / 3)%Q -> QleT' b (lw0_q_of_nat d) ->
  (1 <= j)%nat ->
  QltT (q_fact (lw0_n_select (10 * d) k + j)
        * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)%Q (1 # 2)%Q.
Proof.
  intros b q d k j Hb Hq0 Hq103 Hbd Hj.
  assert (Hn0 : (20 * d <= lw0_n_select (10 * d) k)%nat).
  { unfold lw0_n_select. pose proof (Nat.le_max_r k (10 * d)). lia. }
  assert (Hlt1 : QltT (q_fact (lw0_n_select (10 * d) k)
                       * lw0_Wb b q (lw0_n_select (10 * d) k) 0) 1).
  { exact (lw0_pi_w0n_lt1 b q d k Hb Hq0 Hq103 Hbd). }
  assert (Hle1 : QleT' (q_fact (lw0_n_select (10 * d) k)
                        * lw0_Wb b q (lw0_n_select (10 * d) k) 0) 1).
  { apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt. exact Hlt1. }
  assert (Hpow : QleT' (q_fact (lw0_n_select (10 * d) k + j)
                        * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
                       (q_pow (1 # 5) j
                        * (q_fact (lw0_n_select (10 * d) k)
                           * lw0_Wb b q (lw0_n_select (10 * d) k) 0))).
  { exact (leibsep_w0n_pow b q d (lw0_n_select (10 * d) k) j Hb Hq0 Hq103 Hbd Hn0). }
  assert (Hscal : QleT' (q_pow (1 # 5) j
                         * (q_fact (lw0_n_select (10 * d) k)
                            * lw0_Wb b q (lw0_n_select (10 * d) k) 0))
                        (q_pow (1 # 5) j * 1%Q)).
  { apply Qle_to_QleT'.
    apply (lw0_q_mult_le_l (q_pow (1 # 5) j)).
    - apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
    - exact (QleT'_to_Qle _ _ Hle1). }
  assert (Htail : QleT' (q_pow (1 # 5) j) (1 # 5)).
  { destruct j as [| m].
    - exfalso. lia.
    - apply (qleT'_trans (q_pow (1 # 5) (Datatypes.S m))
                         ((1 # 5) * q_pow (1 # 5) m)
                         (1 # 5)%Q).
      + apply (qeq_leT' (q_pow (1 # 5) (Datatypes.S m))
                        ((1 # 5) * q_pow (1 # 5) m)).
        apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 # 5) m)). reflexivity.
      + apply (qleT'_trans ((1 # 5) * q_pow (1 # 5) m) ((1 # 5) * 1%Q) (1 # 5)%Q).
        * apply Qle_to_QleT'.
          apply (lw0_q_mult_le_l (1 # 5)%Q).
          -- unfold Qle. cbn [Qnum Qden]. lia.
          -- apply (Qle_trans (q_pow (1 # 5) m) (q_pow 1 m) 1).
             ++ apply QleT'_to_Qle. apply (q_pow_mono (1 # 5) 1 m).
                ** apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
                ** apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
             ++ rewrite (qeqT_imp_qeq _ _ (q_pow_one m)). apply Qle_refl.
        * apply qeq_leT'. apply qeq_imp_qeqT. ring. }
  apply (lw0_leT'_ltT_trans
          (q_fact (lw0_n_select (10 * d) k + j)
           * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
          (q_pow (1 # 5) j) (1 # 2)).
  - apply (qleT'_trans
            (q_fact (lw0_n_select (10 * d) k + j)
             * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
            (q_pow (1 # 5) j * 1%Q)
            (q_pow (1 # 5) j)).
    + apply (qleT'_trans
              (q_fact (lw0_n_select (10 * d) k + j)
               * lw0_Wb b q (lw0_n_select (10 * d) k + j) 0)
              (q_pow (1 # 5) j
               * (q_fact (lw0_n_select (10 * d) k)
                  * lw0_Wb b q (lw0_n_select (10 * d) k) 0))
              (q_pow (1 # 5) j * 1%Q)).
      * exact Hpow.
      * exact Hscal.
    + apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - apply (lw0_leT'_ltT_trans (q_pow (1 # 5) j) (1 # 5) (1 # 2) Htail).
    apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

(* ===== Closure audit: every lemma above is Closed under the global context ===== *)
Print Assumptions leibsep_w0n_step.
Print Assumptions leibsep_w0n_pow.
Print Assumptions leibsep_w0n_half.
