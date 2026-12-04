(* ========================================================================= *)
(* Module   : u5c_zeta2_a2_tail11                                            *)
(* Mission.   Convergent tail bounds for the Beukers zeta(2) series partial  *)
(*            sums zb2_Isum n M = sum_{j<=M} zb2_term n j at rate 1/11:      *)
(*            (1) factor bound (n+j+1)(j+3) <= (j+1)(2n+j+2) (2<=n, 3<=j)    *)
(*            and threshold composition N*(j+3) <= (j+1)*D (n^2 <= j+1);     *)
(*            (2) quadratic-decay step term(n,j+1)*(j+3) <= term(n,j)*(j+1)  *)
(*            and monotonicity of E(j) = term(n,j)*(j+1)(j+2);               *)
(*            (3) potential bound Isum(n,M)+(M+1)*term(n,M) <= Isum(n,J)+    *)
(*            (J+1)*term(n,J) and convergent tail bound for all M >= J;      *)
(*            (4) budget check C1+1/11 <= 1/4 and universal tail bound       *)
(*            Isum(m+1,M) <= (1/4)*(1/11)^m (8<=m, all M) from pointwise cap *)
(*            on j <= m^2+2m and telescoping step on Wsum.                   *)
(* Dependencies. Stdlib QArith/Qfield/ZArith/Arith/Lia/Setoid; S01_BaseRing, *)
(*            S02_CauchyComplete (QeqT/QltT/QleT'), S03_QExp (q_pow),        *)
(*            abl_z2_itg_carrier (zb2_term/zb2_Isum/zb2_term_pos),           *)
(*            u5c_zeta2_gapA, u5c_zeta2_a1_sign11.                           *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and        *)
(*            zeta(3), Bull. London Math. Soc. 11 (1979), series estimates.  *)
(* Constructivity. Purely constructive: every statement returns Set (QleT')  *)
(*            with Q-order/equality premises in decidable Set form           *)
(*            (QleT'/QeqT) and raw nat-order guards; zero Prop statements or *)
(*            Prop fields in Set carriers; constructive internal proofs      *)
(*            closing transparently with Defined; zero external assumptions. *)
(* Build.     rocq c -native-compiler no -q -Q <library root> ""             *)
(*            u5c_zeta2_a2_tail11.v                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import QArith.Qfield.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import abl_z2_itg_carrier.
Require Import u5c_zeta2_gapA u5c_zeta2_a1_sign11.

Open Scope Q_scope.

(* ========================================================================= *)
(* Section 1: Factor inequality A2' and threshold composition                *)
(* ========================================================================= *)

(* Factor A2': (n+j+1)(j+3) <= (j+1)(2n+j+2).
   The difference equals (n - 1)(j - 1) - 2, which is nonnegative for
   2 <= n and 3 <= j (with equality at (n, j) = (2, 3)). *)
Lemma zb2_ib_A2_le : forall n j : nat,
  (2 <= n)%nat -> (3 <= j)%nat ->
  QleT' ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
        ((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1)).
Proof.
  intros n j Hn Hj. apply Qle_to_QleT'. unfold Qle.
  cbn [Qnum Qden Qmult Pos.mul].
  assert (HN : (2 <= (n - 1) * (j - 1))%nat).
  { replace 2%nat with (1 * 2)%nat by lia.
    apply Nat.mul_le_mono; lia. }
  lia.
Defined.

(* Composition inside the threshold window n^2 <= S j:
   N * (j + 3) <= (j + 1) * ((S j) * D^2), where N = (n + j + 1)^3 and
   D = 2n + j + 2.  Obtained by multiplying A2' with factor B from
   u5c_zeta2_gapA; the condition 2 <= n implies n^2 >= 4, hence 3 <= j. *)
Lemma zb2_ib_ND_le : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
         * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
        ((Z.of_nat (j + 1) # 1)
         * ((Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1))).
Proof.
  intros n j Hn Hj Hsq. apply Qle_to_QleT'.
  assert (Hj3 : (3 <= j)%nat).
  { assert (Hnn : (2 * 2 <= n * n)%nat) by (apply Nat.mul_le_mono; lia).
    lia. }
  pose proof (zb2_ib_A2_le n j Hn Hj3) as HA.
  pose proof (zb2_ga_B_le n j Hsq) as HB.
  replace (j + 1)%nat with (Datatypes.S j)%nat in HB by lia.
  assert (Ha0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (j + 3))). }
  assert (Hc0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))). }
  assert (E1 : ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
             == ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
    by ring.
  rewrite E1.
  apply (Qle_trans
           (((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
            * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
           (((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
            * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))).
  - exact (QleT'_to_Qle _ _ (zb2_ga_mult_le _ _ _ _ Ha0 Hc0 HA HB)).
  - assert (E : ((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
             == (Z.of_nat (j + 1) # 1)
                * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)))
      by ring.
    rewrite E. apply Qle_refl.
Defined.

(* ========================================================================= *)
(* Section 2: Quadratic-decay cross step and monotonicity of E(j)            *)
(* ========================================================================= *)

(* Quadratic-decay step: inside the threshold window,
   term(n, S j) * (j + 3) <= term(n, j) * (j + 1).
   The exact ratio law rescales the left side by (S j) * D^2 > 0, the
   composed bound gives N * (j + 3) <= (j + 1) * ((S j) * D^2), and the
   positive factor (S j) * D^2 cancels. *)
Theorem zb2_ib_term_step_sq : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
        (zb2_term n j * (Z.of_nat (j + 1) # 1)).
Proof.
  intros n j Hn Hj Hsq.
  assert (Hj1 : (1 <= Datatypes.S j)%nat) by lia.
  assert (Hd2 : (1 <= 2 * n + j + 2)%nat) by lia.
  pose proof (QltT_to_Qlt _ _ (zb2_ga_natpos_lt (Datatypes.S j) Hj1)) as Hj1p.
  pose proof (QltT_to_Qlt _ _ (zb2_ga_natpos_lt (2 * n + j + 2) Hd2)) as Hd2p.
  assert (HD : 0 < (Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat; assumption.
    - exact Hd2p. }
  pose proof (qeqT_imp_qeq _ _ (zb2_ga_term_ratio n j)) as Hr.
  replace (n + Datatypes.S j + n + 1)%nat with (2 * n + j + 2)%nat in Hr by lia.
  replace (n + Datatypes.S j)%nat with (n + j + 1)%nat in Hr by lia.
  pose proof (zb2_ib_ND_le n j Hn Hj Hsq) as HN.
  apply (zb2_ga_cancel_r _ _
           ((Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1))).
  - apply Qlt_to_QltT. exact HD.
  - apply Qle_to_QleT'.
    assert (E1 : (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
                 * ((Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1))
              == (zb2_term n (Datatypes.S j)
                  * ((Z.of_nat (Datatypes.S j) # 1)
                     * (Z.of_nat (2 * n + j + 2) # 1)
                     * (Z.of_nat (2 * n + j + 2) # 1)))
                 * (Z.of_nat (j + 3) # 1))
      by ring.
    assert (E2 : (zb2_term n j
                  * ((Z.of_nat (n + j + 1) # 1)
                     * (Z.of_nat (n + j + 1) # 1)
                     * (Z.of_nat (n + j + 1) # 1)))
                 * (Z.of_nat (j + 3) # 1)
              == zb2_term n j
                 * ((Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (j + 3) # 1)))
      by ring.
    apply (Qle_trans _ (zb2_term n j
          * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
             * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1)))).
    + rewrite E1. rewrite Hr. rewrite E2. apply Qle_refl.
    + assert (HE : (zb2_term n j * (Z.of_nat (j + 1) # 1))
                   * ((Z.of_nat (Datatypes.S j) # 1)
                      * (Z.of_nat (2 * n + j + 2) # 1)
                      * (Z.of_nat (2 * n + j + 2) # 1))
                == zb2_term n j
                   * ((Z.of_nat (j + 1) # 1)
                      * ((Z.of_nat (Datatypes.S j) # 1)
                         * (Z.of_nat (2 * n + j + 2) # 1)
                         * (Z.of_nat (2 * n + j + 2) # 1))))
        by ring.
      rewrite HE.
      assert (HN0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1)
                             * (Z.of_nat (n + j + 1) # 1)
                             * (Z.of_nat (n + j + 1) # 1)
                             * (Z.of_nat (j + 3) # 1))).
      { apply Qle_to_QleT'. apply Qmult_le_0_compat.
        - apply Qmult_le_0_compat.
          + apply Qmult_le_0_compat.
            * exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
            * exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
          + exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
        - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (j + 3))). }
      exact (QleT'_to_Qle _ _
               (zb2_ga_mult_le (zb2_term n j) (zb2_term n j)
                  ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                   * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                  ((Z.of_nat (j + 1) # 1)
                   * ((Z.of_nat (Datatypes.S j) # 1)
                      * (Z.of_nat (2 * n + j + 2) # 1)
                      * (Z.of_nat (2 * n + j + 2) # 1)))
                  (qltT_leT' _ _ (zb2_term_pos n j)) HN0
                  (Qle_to_QleT' _ _ (Qle_refl (zb2_term n j))) HN)).
Defined.

(* Monotonicity of the weighted quantity E(j) = term(n, j) * (j + 1) * (j + 2):
   inside the threshold window, E(S j) <= E(j), obtained by multiplying the
   quadratic-decay step by (j + 2) >= 0. *)
Lemma zb2_ib_term_E_mono : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 2) # 1)
         * (Z.of_nat (j + 3) # 1))
        (zb2_term n j * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1)).
Proof.
  intros n j Hn Hj Hsq.
  pose proof (zb2_ib_term_step_sq n j Hn Hj Hsq) as Hstep.
  replace (j + 1)%nat with (Datatypes.S j)%nat in Hstep by lia.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ Hstep) as Hs.
  pose proof (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (j + 2))) as Hj2ge.
  assert (E1 : (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 2) # 1)
                * (Z.of_nat (j + 3) # 1))
             == (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
                * (Z.of_nat (j + 2) # 1))
    by ring.
  rewrite E1. exact (Qmult_le_compat_r _ _ _ Hs Hj2ge).
Defined.

(* ========================================================================= *)
(* Section 3: Potential induction and convergent tail bound                  *)
(* ========================================================================= *)

(* Potential monotonicity: inside the threshold window, the quantity
   Isum(n, M) + (M + 1) * term(n, M) is nonincreasing in M >= J.
   By induction on M, the step absorbs term(n, S M) + (M + 2) * term(n, S M)
   = (M + 3) * term(n, S M) <= (M + 1) * term(n, M). *)
Lemma zb2_ib_pot_bound : forall n J M : nat,
  (J <= M)%nat -> (2 <= J)%nat -> (2 <= n)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb2_Isum n M + (Z.of_nat (Datatypes.S M) # 1) * zb2_term n M)
        (zb2_Isum n J + (Z.of_nat (Datatypes.S J) # 1) * zb2_term n J).
Proof.
  intros n J M HJM HJ2 Hn Hsq. apply Qle_to_QleT'. revert HJM.
  induction M as [| M IH]; intro HJM.
  - exfalso. lia.
  - destruct (Nat.eq_dec J (Datatypes.S M)) as [Heq | Hne].
    + subst J. apply Qle_refl.
    + assert (HJM' : (J <= M)%nat) by lia.
      assert (HM2 : (2 <= M)%nat) by lia.
      assert (HsqM : (n * n <= Datatypes.S M)%nat) by lia.
      pose proof (IH HJM') as IHq.
      pose proof (zb2_ib_term_step_sq n M Hn HM2 HsqM) as Hstep.
      replace (M + 1)%nat with (Datatypes.S M)%nat in Hstep by lia.
      assert (Hs2 : Qle ((Z.of_nat (M + 3) # 1) * zb2_term n (Datatypes.S M))
                        ((Z.of_nat (Datatypes.S M) # 1) * zb2_term n M)).
      { pose proof (QleT'_to_Qle _ _ Hstep) as Hs0.
        assert (Ea : (Z.of_nat (M + 3) # 1) * zb2_term n (Datatypes.S M)
                   == zb2_term n (Datatypes.S M) * (Z.of_nat (M + 3) # 1)) by ring.
        assert (Eb : (Z.of_nat (Datatypes.S M) # 1) * zb2_term n M
                   == zb2_term n M * (Z.of_nat (Datatypes.S M) # 1)) by ring.
        rewrite Ea, Eb. exact Hs0. }
      assert (Hq3 : (Z.of_nat (M + 3) # 1) == 3 + (Z.of_nat M # 1)).
      { replace (M + 3)%nat with
          (Datatypes.S (Datatypes.S (Datatypes.S M)))%nat by lia.
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S (Datatypes.S M)))).
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S M))).
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc M)). ring. }
      cbn [zb2_Isum].
      assert (E : zb2_Isum n M + zb2_term n (Datatypes.S M)
                  + (Z.of_nat (Datatypes.S (Datatypes.S M)) # 1)
                    * zb2_term n (Datatypes.S M)
               == zb2_Isum n M
                  + (Z.of_nat (M + 3) # 1) * zb2_term n (Datatypes.S M)).
      { rewrite Hq3.
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (Datatypes.S M))).
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc M)). ring. }
      rewrite E.
      apply (Qle_trans _ (zb2_Isum n M
                          + (Z.of_nat (Datatypes.S M) # 1) * zb2_term n M)).
      * apply (Qplus_le_compat _ _ _ _ (Qle_refl _) Hs2).
      * exact IHq.
Defined.

(* Convergent tail bound: starting inside the threshold window, every partial
   sum with M >= J satisfies Isum(n, M) <= Isum(n, J) + (J + 1) * term(n, J),
   combining nonnegativity of (M + 1) * term(n, M) with potential monotonicity. *)
Theorem zb2_ib_Isum_tail_conv : forall n J M : nat,
  (J <= M)%nat -> (2 <= J)%nat -> (2 <= n)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb2_Isum n M)
        (zb2_Isum n J + (Z.of_nat (Datatypes.S J) # 1) * zb2_term n J).
Proof.
  intros n J M HJM HJ2 Hn Hsq.
  pose proof (zb2_ib_pot_bound n J M HJM HJ2 Hn Hsq) as Hpot.
  apply Qle_to_QleT'.
  apply (Qle_trans (zb2_Isum n M)
                   (zb2_Isum n M + (Z.of_nat (Datatypes.S M) # 1) * zb2_term n M)).
  - apply (Qle_trans (zb2_Isum n M) (zb2_Isum n M + 0)).
    + rewrite Qplus_0_r. apply Qle_refl.
    + apply (Qplus_le_compat _ _ _ _ (Qle_refl _)).
      apply Qmult_le_0_compat.
      * apply QleT'_to_Qle. apply zb2_ga_natpos_ge.
      * apply (Qlt_le_weak 0). apply QltT_to_Qlt. apply zb2_term_pos.
  - exact (QleT'_to_Qle _ _ Hpot).
Defined.

(* ========================================================================= *)
(* Section 4: Combined budget and universal partial-sum bound at rate 1/11   *)
(* ========================================================================= *)

(* Combined budget check: with prefix constant C1 = 1/11 and tail constant
   1/11 <= 3/20, the total constant satisfies C1 + 1/11 = 2/11 <= 1/4. *)
Lemma zb2_ib_C2_delivered : QleT' (zb2_ia_C1 + (1 # 11)) (1 # 4).
Proof.
  apply Qle_to_QleT'.
  apply (zb2_ia_C1C2_cond (1 # 11)).
  - unfold Qle. cbn [Qnum Qden]. lia.
  - unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* Universal partial-sum bound at n = S m, J = m^2 + 2m (so S J = (S m)^2):
   for every M and 8 <= m, assuming the pointwise cap on j <= J and the
   telescoping step on Wsum, Isum(S m, M) <= (1/4) * (1/11)^m.
   For M >= J the convergent tail bound plus the j = J pointwise cap yield
   (1/11 + 1/11) * (1/11)^m = (2/11) * (1/11)^m <= (1/4) * (1/11)^m;
   for M < J monotonicity in M yields (1/11) * (1/11)^m <= (1/4) * (1/11)^m. *)
Theorem zb2_ib_sep2_closed : forall m M : nat, (8 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb2_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 11) * q_pow (1 # 11) m)) ->
  (forall J' : nat, zb2_ia_Wsum (Datatypes.S J') == zb2_ia_Wsum J' + zb2_ia_W J') ->
  QleT' (zb2_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 11) m).
Proof.
  intros m M Hm Hpw Hws.
  pose proof (zb2_ia_init_bound m Hm Hpw Hws) as Hinit.
  assert (Hq0 : Qle 0 (q_pow (1 # 11) m)).
  { apply QleT'_to_Qle. apply q_pow_nonneg. apply Qle_to_QleT'.
    unfold Qle. cbn [Qnum Qden]. lia. }
  destruct (le_lt_dec (m * m + 2 * m) M) as [HMJ | Hlt].
  - assert (HJ2 : (2 <= m * m + 2 * m)%nat) by lia.
    assert (Hn2 : (2 <= Datatypes.S m)%nat) by lia.
    assert (Hsq : (Datatypes.S m * Datatypes.S m
                   <= Datatypes.S (m * m + 2 * m))%nat) by nia.
    pose proof (zb2_ib_Isum_tail_conv (Datatypes.S m) (m * m + 2 * m) M
                  HMJ HJ2 Hn2 Hsq) as Htail.
    pose proof (Hpw (m * m + 2 * m)%nat (Nat.le_refl _)) as HpwJ.
    pose proof (QleT'_to_Qle _ _ HpwJ) as Hpwq.
    pose proof (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (Datatypes.S (m * m + 2 * m)))) as HJge.
    pose proof (QltT_to_Qlt _ _ (zb2_term_pos (Datatypes.S m) (m * m + 2 * m))) as Htp.
    assert (Htp0 : 0 <= zb2_term (Datatypes.S m) (m * m + 2 * m))
      by (apply (Qlt_le_weak 0); exact Htp).
    assert (Hone : Qle 1 (Z.of_nat (m * m + 2 * m + 2) # 1))
      by (unfold Qle; cbn [Qnum Qden]; lia).
    assert (Hscale : Qle ((Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                          * zb2_term (Datatypes.S m) (m * m + 2 * m))
                         (zb2_term (Datatypes.S m) (m * m + 2 * m)
                          * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                          * (Z.of_nat (m * m + 2 * m + 2) # 1))).
    { assert (Ha0 : Qle (1 * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1))
                        ((Z.of_nat (m * m + 2 * m + 2) # 1)
                         * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1))).
      { apply (Qmult_le_compat_r 1 (Z.of_nat (m * m + 2 * m + 2) # 1)
                 (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1) Hone HJge). }
      rewrite Qmult_1_l in Ha0.
      pose proof (Qmult_le_compat_r _ _ _ Ha0 Htp0) as Hb.
      assert (E : ((Z.of_nat (m * m + 2 * m + 2) # 1)
                   * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1))
                  * zb2_term (Datatypes.S m) (m * m + 2 * m)
               == zb2_term (Datatypes.S m) (m * m + 2 * m)
                  * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                  * (Z.of_nat (m * m + 2 * m + 2) # 1)) by ring.
      rewrite E in Hb. exact Hb. }
    apply Qle_to_QleT'.
    apply (Qle_trans (zb2_Isum (Datatypes.S m) M)
                     (zb2_Isum (Datatypes.S m) (m * m + 2 * m)
                      + (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                        * zb2_term (Datatypes.S m) (m * m + 2 * m))).
    + exact (QleT'_to_Qle _ _ Htail).
    + apply (Qle_trans _ (zb2_Isum (Datatypes.S m) (m * m + 2 * m)
                          + (1 # 11) * q_pow (1 # 11) m)).
      * apply (Qplus_le_compat _ _ _ _ (Qle_refl _)).
        apply (Qle_trans _ (zb2_term (Datatypes.S m) (m * m + 2 * m)
                            * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                            * (Z.of_nat (m * m + 2 * m + 2) # 1))).
        -- exact Hscale.
        -- exact Hpwq.
      * apply (Qle_trans _ ((1 # 11) * q_pow (1 # 11) m
                            + (1 # 11) * q_pow (1 # 11) m)).
        -- apply (Qplus_le_compat _ _ _ _).
           ++ exact (QleT'_to_Qle _ _ Hinit).
           ++ apply Qle_refl.
        -- assert (Eq : ((1 # 11) * q_pow (1 # 11) m
                         + (1 # 11) * q_pow (1 # 11) m)
                     == ((2 # 11) * q_pow (1 # 11) m)) by ring.
           rewrite Eq.
           apply (Qmult_le_compat_r (2 # 11) (1 # 4) (q_pow (1 # 11) m)).
           ++ unfold Qle. cbn [Qnum Qden]. lia.
           ++ exact Hq0.
  - assert (HM : (M <= m * m + 2 * m)%nat) by lia.
    pose proof (QleT'_to_Qle _ _
                  (zb2_ia_Isum_mono_M (Datatypes.S m) M (m * m + 2 * m) HM)) as Hmono.
    apply Qle_to_QleT'.
    apply (Qle_trans (zb2_Isum (Datatypes.S m) M)
                     (zb2_Isum (Datatypes.S m) (m * m + 2 * m))).
    + exact Hmono.
    + apply (Qle_trans _ ((1 # 11) * q_pow (1 # 11) m)).
      * exact (QleT'_to_Qle _ _ Hinit).
      * apply (Qmult_le_compat_r (1 # 11) (1 # 4) (q_pow (1 # 11) m)).
        -- unfold Qle. cbn [Qnum Qden]. lia.
        -- exact Hq0.
Defined.

(* Fully Set-carried restatement of the universal partial-sum bound: the
   telescoping-step premise rides the decidable QeqT face instead of the
   Qeq reflection, so every premise of this form is a Set carrier and the
   statement extracts with no Prop residue. *)
Theorem zb2_ib_sep2_closedT : forall m M : nat, (8 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb2_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 11) * q_pow (1 # 11) m)) ->
  (forall J' : nat, QeqT (zb2_ia_Wsum (Datatypes.S J'))
                         (zb2_ia_Wsum J' + zb2_ia_W J')) ->
  QleT' (zb2_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 11) m).
Proof.
  intros m M Hm Hpw Hws.
  assert (HwsP : forall J' : nat,
           zb2_ia_Wsum (Datatypes.S J') == zb2_ia_Wsum J' + zb2_ia_W J').
  { intro J'. exact (qeqT_imp_qeq (zb2_ia_Wsum (Datatypes.S J'))
                                  (zb2_ia_Wsum J' + zb2_ia_W J') (Hws J')). }
  exact (zb2_ib_sep2_closed m M Hm Hpw HwsP).
Defined.

(* ========================================================================= *)
(* Section 5: Assumption audit                                               *)
(* ========================================================================= *)

Print Assumptions zb2_ib_A2_le.
Print Assumptions zb2_ib_ND_le.
Print Assumptions zb2_ib_term_step_sq.
Print Assumptions zb2_ib_term_E_mono.
Print Assumptions zb2_ib_pot_bound.
Print Assumptions zb2_ib_Isum_tail_conv.
Print Assumptions zb2_ib_C2_delivered.
Print Assumptions zb2_ib_sep2_closed.
Print Assumptions zb2_ib_sep2_closedT.
