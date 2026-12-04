(* ========================================================================= *)
(* Module   : u5c_zeta2_a2_tail                                              *)
(* Mission. Tail bounds for the partial sums zb2_Isum n M of the Beukers     *)
(*      zeta(2) series on the window n^2 <= S j, closing the decay bound     *)
(*      zb2_Isum (S m) M <= (1/4)*(1/10)^m for every M (m >= 8). Steps:      *)
(*      A2 factor (n+j+1)(j+3) <= (j+1)(2n+j+2) (2 <= n, 3 <= j); product    *)
(*      composition with B into N*(j+3) <= (j+1)*((S j)*D^2); crossing step  *)
(*      term(n,S j)*(j+3) <= term(n,j)*(j+1); potential monotonicity of      *)
(*      term(n,j)*(j+1)(j+2); tail machine Isum(n,M) <= Isum(n,J) +          *)
(*      (J+1)*term(n,J) (M >= J); all-M close with prefix/tail shares 1/10.  *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Setoid/Qfield;               *)
(*      S02_CauchyComplete (QleT'/QeqT/QltT bridges), S03_QExp (q_pow,       *)
(*      q_pow_nonneg), abl_z2_itg_carrier (zb2_term, zb2_Isum,               *)
(*      zb2_term_pos), u5c_zeta2_gapA (zb2_ga_term_ratio, zb2_ga_B_le,       *)
(*      zb2_ga_natpos_lt, zb2_ga_natpos_ge, zb2_ga_cancel_r, zb2_ga_mult_le, *)
(*      zb2_ga_qsucc), u5c_zeta2_a1_sign (zb2_ia_init_bound,                 *)
(*      zb2_ia_Isum_mono_M, zb2_ia_C1C2_cond, zb2_ia_W, zb2_ia_Wsum,         *)
(*      zb2_ia_C1).                                                          *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and        *)
(*      zeta(3), Bull. London Math. Soc. 11 (1979): telescoping estimate.    *)
(* Constructivity. All statement faces are Set-carried (conclusions in       *)
(*      QleT', closing premises in QleT'/QeqT, nat order hypotheses). Every  *)
(*      proof ends in Defined (no Qed; no pure-Prop statements); internal    *)
(*      constructive Prop steps stay inside proof bodies. Zero axioms, zero  *)
(*      admits, zero classical logic; nat/Z lia-nia and Q ring only; no Lra, *)
(*      no Reals, no sigT embedding of Qlt, no vm_compute.                   *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                 *)
(*      u5c_zeta2_a2_tail.v (single shot, all Required modules from root).   *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import QArith.Qfield.
Require Import S02_CauchyComplete S03_QExp.
Require Import abl_z2_itg_carrier.
Require Import u5c_zeta2_gapA u5c_zeta2_a1_sign.

Open Scope Q_scope.

(* ===================================================================== *)
(* Section 1: the A2 factor and its product-order composition            *)
(* ===================================================================== *)

(* A2 factor: (n+j+1)(j+3) <= (j+1)(2n+j+2). The difference is
   (n-1)(j-1)-2, so the factor holds for 2 <= n and 3 <= j, with
   equality at (n,j) = (2,3); for n = 1 or j = 2 the difference can be
   negative, hence the two size hypotheses carried in the statement. *)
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

(* Composition on the threshold window: with N = (n+j+1)^3 and
   D = 2n+j+2, one has N*(j+3) <= (j+1)*((S j)*D^2). It is obtained by
   multiplying the A2 factor (n+j+1)(j+3) <= (j+1)*D with the B factor
   (n+j+1)^2 <= (j+1)*D in product order; the j = 2 tier is excluded by
   the threshold (2 <= n forces n^2 >= 4, hence j >= 3 on the window). *)
Lemma zb2_ib_ND_le : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
         * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
        ((Z.of_nat (j + 1) # 1)
         * ((Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1))).
Proof.
  intros n j Hn Hj Hsq.
  assert (Hj3 : (3 <= j)%nat).
  { assert (Hnn : (2 * 2 <= n * n)%nat) by (apply Nat.mul_le_mono; lia).
    lia. }
  pose proof (zb2_ib_A2_le n j Hn Hj3) as HA.
  pose proof (zb2_ga_B_le n j Hsq) as HB.
  replace (j + 1)%nat with (Datatypes.S j)%nat in HB by lia.
  pose proof (zb2_ga_natpos_ge (n + j + 1)) as Hn1.
  pose proof (zb2_ga_natpos_ge (j + 3)) as Hj3q.
  assert (Ha0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
  { apply Qle_to_QleT'.
    apply Qmult_le_0_compat; apply QleT'_to_Qle;
      [ exact Hn1 | exact Hj3q ]. }
  assert (Hc0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))).
  { apply Qle_to_QleT'.
    apply Qmult_le_0_compat; apply QleT'_to_Qle; exact Hn1. }
  pose proof (zb2_ga_mult_le _ _ _ _ Ha0 Hc0 HA HB) as Hprod.
  assert (E1 : ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
             == ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
    by ring.
  assert (E2 : ((Z.of_nat (j + 1) # 1)
                * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)))
             == ((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)))
    by ring.
  pose proof (qeq_leT' _ _ (qeq_imp_qeqT _ _ E1)) as P1.
  pose proof (qeq_leT' _ _
    (qeq_imp_qeqT _ _ (Qeq_sym _ _ (qeqT_imp_qeq _ _ (qeq_imp_qeqT _ _ E2))))) as P2.
  exact (qleT'_trans _ _ _ P1 (qleT'_trans _ _ _ Hprod P2)).
Defined.

(* ===================================================================== *)
(* Section 2: the squared-decay crossing step and potential monotonicity *)
(* ===================================================================== *)

(* Crossing step on the threshold window:
   term(n,S j)*(j+3) <= term(n,j)*(j+1). The ratio law rescales the left
   side to term(n,j)*N*(j+3), the composed factor inequality gives
   N*(j+3) <= (j+1)*((S j)*D^2), and the positive factor (S j)*D^2 is
   cancelled. *)
Theorem zb2_ib_term_step_sq : forall n j : nat,
  (2 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
        (zb2_term n j * (Z.of_nat (j + 1) # 1)).
Proof.
  intros n j Hn Hj Hsq.
  assert (Hj1 : (1 <= Datatypes.S j)%nat) by lia.
  assert (Hd2 : (1 <= 2 * n + j + 2)%nat) by lia.
  pose proof (zb2_ga_natpos_lt (Datatypes.S j) Hj1) as Hj1T.
  pose proof (zb2_ga_natpos_lt (2 * n + j + 2) Hd2) as Hd2T.
  assert (HDq : 0 < (Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat;
        [ apply QltT_to_Qlt; exact Hj1T | apply QltT_to_Qlt; exact Hd2T ].
    - apply QltT_to_Qlt. exact Hd2T. }
  assert (HcT : QltT 0 ((Z.of_nat (Datatypes.S j) # 1)
                        * (Z.of_nat (2 * n + j + 2) # 1)
                        * (Z.of_nat (2 * n + j + 2) # 1)))
    by (apply Qlt_to_QltT; exact HDq).
  pose proof (qeqT_imp_qeq _ _ (zb2_ga_term_ratio n j)) as Hr.
  replace (n + Datatypes.S j + n + 1)%nat with (2 * n + j + 2)%nat in Hr by lia.
  replace (n + Datatypes.S j)%nat with (n + j + 1)%nat in Hr by lia.
  pose proof (zb2_ib_ND_le n j Hn Hj Hsq) as HN.
  assert (HY0 : QleT' 0 (zb2_term n j))
    by (apply qltT_leT'; apply zb2_term_pos).
  assert (HN0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1)
                         * (Z.of_nat (n + j + 1) # 1)
                         * (Z.of_nat (n + j + 1) # 1)
                         * (Z.of_nat (j + 3) # 1))).
  { apply Qle_to_QleT'.
    repeat apply Qmult_le_0_compat;
      apply QleT'_to_Qle; apply zb2_ga_natpos_ge. }
  apply (zb2_ga_cancel_r _ _
           ((Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)) HcT).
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
  assert (E3 : (zb2_term n j * (Z.of_nat (j + 1) # 1))
               * ((Z.of_nat (Datatypes.S j) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1))
            == zb2_term n j
               * ((Z.of_nat (j + 1) # 1)
                  * ((Z.of_nat (Datatypes.S j) # 1)
                     * (Z.of_nat (2 * n + j + 2) # 1)
                     * (Z.of_nat (2 * n + j + 2) # 1))))
    by ring.
  assert (EL : (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
               * ((Z.of_nat (Datatypes.S j) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1))
            == zb2_term n j
               * ((Z.of_nat (n + j + 1) # 1)
                  * (Z.of_nat (n + j + 1) # 1)
                  * (Z.of_nat (n + j + 1) # 1)
                  * (Z.of_nat (j + 3) # 1))).
  { rewrite E1, Hr, E2. reflexivity. }
  pose proof (zb2_ga_mult_le (zb2_term n j) (zb2_term n j) _ _
                HY0 HN0 (qleT'_refl _) HN) as Hmid.
  pose proof (qeq_leT' _ _ (qeq_imp_qeqT _ _ EL)) as P1.
  pose proof (qeq_leT' _ _
    (qeq_imp_qeqT _ _ (Qeq_sym _ _ (qeqT_imp_qeq _ _ (qeq_imp_qeqT _ _ E3))))) as P2.
  exact (qleT'_trans _ _ _ P1 (qleT'_trans _ _ _ Hmid P2)).
Defined.

(* Potential monotonicity: on the threshold window,
   term(n,S j)*(j+2)*(j+3) <= term(n,j)*(S j)*(j+2), i.e. the potential
   E(j) = term(n,j)*(j+1)(j+2) is nonincreasing in j. Both sides of the
   crossing step are multiplied by (j+2) >= 0. *)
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

(* ===================================================================== *)
(* Section 3: the potential-bound induction and the tail machine         *)
(* ===================================================================== *)

(* Potential bound: on the threshold window the potential
   Isum(n,M) + (M+1)*term(n,M) is nonincreasing in M. Induction on M;
   the step closes with the crossing step at j := M, since
   term(n,S M) + (M+2)*term(n,S M) = (M+3)*term(n,S M) <=
   (M+1)*term(n,M). *)
Lemma zb2_ib_pot_bound : forall n J M : nat,
  (J <= M)%nat -> (2 <= J)%nat -> (2 <= n)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb2_Isum n M + (Z.of_nat (Datatypes.S M) # 1) * zb2_term n M)
        (zb2_Isum n J + (Z.of_nat (Datatypes.S J) # 1) * zb2_term n J).
Proof.
  intros n J M HJM HJ2 Hn Hsq. revert HJM.
  induction M as [| M IH]; intro HJM.
  - exfalso. lia.
  - destruct (Nat.eq_dec J (Datatypes.S M)) as [Heq | Hne].
    + subst J. apply qleT'_refl.
    + assert (HJM' : (J <= M)%nat) by lia.
      assert (HM2 : (2 <= M)%nat) by lia.
      assert (HsqM : (n * n <= Datatypes.S M)%nat) by lia.
      pose proof (QleT'_to_Qle _ _ (IH HJM')) as IHq.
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
      apply (qleT'_trans _ _ _ (qeq_leT' _ _ (qeq_imp_qeqT _ _ E))).
      apply Qle_to_QleT'.
      apply (Qle_trans _ (zb2_Isum n M
                          + (Z.of_nat (Datatypes.S M) # 1) * zb2_term n M)).
      * apply (Qplus_le_compat _ _ _ _ (Qle_refl _) Hs2).
      * exact IHq.
Defined.

(* Tail machine: once started on the threshold window, the partial sum
   at any M >= J is capped by Isum(n,J) + (J+1)*term(n,J): the potential
   is nonincreasing and its term summand is nonnegative. *)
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

(* ===================================================================== *)
(* Section 4: the total budget and the all-M closing bound               *)
(* ===================================================================== *)

(* Total budget at the delivered tail constant c2 = 1/10: the prefix
   constant zb2_ia_C1 = 1/10 plus the tail share 1/10 stays under the
   quarter budget, the instance of the budget interface consumed by the
   assembly side. *)
Lemma zb2_ib_C2_delivered : QleT' (zb2_ia_C1 + (1 # 10)) (1 # 4).
Proof.
  apply (zb2_ia_C1C2_cond (1 # 10)).
  apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* All-M closing bound: with n = S m and J = m^2+2m (threshold S J =
   (S m)^2), the partial sum at every M stays under (1/4)*(1/10)^m.
   For M >= J the tail machine runs and the tail item (J+1)*term(S m,J)
   is rescaled to (1/10)*(1/10)^m through the pointwise cap certificate
   at the single level j := J and the factor (j+2) >= 1; for M < J the
   prefix monotonicity plus the prefix bound close. The pointwise cap
   certificate and the telescoping step enter as explicitly named
   quantified premises. *)
Theorem zb2_ib_sep2_closed : forall m M : nat, (8 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb2_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 10) * q_pow (1 # 10) m)) ->
  (forall J' : nat, QeqT (zb2_ia_Wsum (Datatypes.S J'))
                         (zb2_ia_Wsum J' + zb2_ia_W J')) ->
  QleT' (zb2_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 10) m).
Proof.
  intros m M Hm Hpw Hws.
  pose proof (zb2_ia_init_bound m Hm Hpw Hws) as Hinit.
  assert (Hq0 : Qle 0 (q_pow (1 # 10) m)).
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
    pose proof (QleT'_to_Qle _ _
                  (zb2_ga_natpos_ge (Datatypes.S (m * m + 2 * m)))) as HJge.
    pose proof (QltT_to_Qlt _ _
                  (zb2_term_pos (Datatypes.S m) (m * m + 2 * m))) as Htp.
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
                          + (1 # 10) * q_pow (1 # 10) m)).
      * apply (Qplus_le_compat _ _ _ _ (Qle_refl _)).
        apply (Qle_trans _ (zb2_term (Datatypes.S m) (m * m + 2 * m)
                            * (Z.of_nat (Datatypes.S (m * m + 2 * m)) # 1)
                            * (Z.of_nat (m * m + 2 * m + 2) # 1))).
        -- exact Hscale.
        -- exact Hpwq.
      * apply (Qle_trans _ ((1 # 10) * q_pow (1 # 10) m
                            + (1 # 10) * q_pow (1 # 10) m)).
        -- apply (Qplus_le_compat _ _ _ _).
           ++ exact (QleT'_to_Qle _ _ Hinit).
           ++ apply Qle_refl.
        -- assert (Eq : ((1 # 10) * q_pow (1 # 10) m
                         + (1 # 10) * q_pow (1 # 10) m)
                     == ((1 # 5) * q_pow (1 # 10) m)) by ring.
           rewrite Eq.
           apply (Qmult_le_compat_r (1 # 5) (1 # 4) (q_pow (1 # 10) m)).
           ++ unfold Qle. cbn [Qnum Qden]. lia.
           ++ exact Hq0.
  - assert (HM : (M <= m * m + 2 * m)%nat) by lia.
    pose proof (QleT'_to_Qle _ _
                  (zb2_ia_Isum_mono_M (Datatypes.S m) M (m * m + 2 * m) HM)) as Hmono.
    apply Qle_to_QleT'.
    apply (Qle_trans (zb2_Isum (Datatypes.S m) M)
                     (zb2_Isum (Datatypes.S m) (m * m + 2 * m))).
    + exact Hmono.
    + apply (Qle_trans _ ((1 # 10) * q_pow (1 # 10) m)).
      * exact (QleT'_to_Qle _ _ Hinit).
      * apply (Qmult_le_compat_r (1 # 10) (1 # 4) (q_pow (1 # 10) m)).
        -- unfold Qle. cbn [Qnum Qden]. lia.
        -- exact Hq0.
Defined.

(* ===================================================================== *)
(* Section 5: assumption audit, one line per statement                   *)
(* ===================================================================== *)

Print Assumptions zb2_ib_A2_le.
Print Assumptions zb2_ib_ND_le.
Print Assumptions zb2_ib_term_step_sq.
Print Assumptions zb2_ib_term_E_mono.
Print Assumptions zb2_ib_pot_bound.
Print Assumptions zb2_ib_Isum_tail_conv.
Print Assumptions zb2_ib_C2_delivered.
Print Assumptions zb2_ib_sep2_closed.
