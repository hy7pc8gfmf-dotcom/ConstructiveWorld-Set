(* ========================================================================= *)
(* Module       : u5c_zeta2_sup                                              *)
(* Mission.       Two support results for the Beukers zeta(2) series         *)
(*                estimate: (1) telescoping step identity for the partial    *)
(*                harmonic weight sum zb2_ia_Wsum (S J') == zb2_ia_Wsum J'   *)
(*                + zb2_ia_W J', proved via multiplicative cancellation and  *)
(*                Qinv_mult_distr without unfolding Qinv; (2) peak-band      *)
(*                reduction for the weighted term Wt n j := zb2_term n j *   *)
(*                (j+1) * (j+2), establishing the weighted ratio identity,   *)
(*                rising monotonicity for 2*(j+2) <= n (and j = 0, 1 for     *)
(*                1 <= n), falling monotonicity for 9 <= n <= j, rising and  *)
(*                falling chains, and reduction of global pointwise bounds   *)
(*                to explicit peak-band certificates on [k0, m+1].           *)
(* Dependencies.  Stdlib (QArith, ZArith, Arith, Lia, Setoid);               *)
(*                S01_BaseRing, S02_CauchyComplete, S03_QExp, BeukersLists,  *)
(*                abl_z2_itg_carrier, u5c_zeta2_gapA, u5c_zeta2_a1_sign.     *)
(* References.    F. Beukers, A note on the irrationality of zeta(2) and     *)
(*                zeta(3), Bull. London Math. Soc. 11 (1979), 268-272.       *)
(* Constructivity. Fully constructive; zero axioms, zero classical logic,    *)
(*                zero admits. All theorem and lemma statements carry Set    *)
(*                predicates (QeqT, QleT', QltT) and close with Defined;     *)
(*                internal Prop arithmetic (ring, lia, nia) is bridged at    *)
(*                the boundary via qeq_imp_qeqT, Qle_to_QleT', Qlt_to_QltT.  *)
(* Build.         rocq c -native-compiler no -q -Q <tree root> ""            *)
(*                u5c_zeta2_sup.v                                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists.
Require Import abl_z2_itg_carrier.
Require Import u5c_zeta2_gapA u5c_zeta2_a1_sign.

Open Scope Q_scope.

(* ========================================================================= *)
(* Section 0: Rational cancellation, step identity, and unit shift           *)
(* ========================================================================= *)

Lemma zb2_sup_qeq_cancel_r : forall a b k : Q,
  QltT 0 k -> QeqT (a * k) (b * k) -> QeqT a b.
Proof.
  intros a b k Hk Hab.
  apply qeq_imp_qeqT.
  assert (Hk0 : ~ (k == 0)).
  { intro Heq. pose proof (QltT_to_Qlt _ _ Hk) as Hlt.
    rewrite Heq in Hlt. exact (Qlt_irrefl 0 Hlt). }
  pose proof (qeqT_imp_qeq _ _ Hab) as HabP.
  assert (HC : a * k * / k == b * k * / k) by (rewrite HabP; reflexivity).
  rewrite <- !Qmult_assoc in HC.
  rewrite (Qmult_inv_r k Hk0) in HC.
  rewrite !Qmult_1_r in HC.
  exact HC.
Defined.

Lemma zb2_sup_qstep : forall a c : Q,
  QeqT c (a + 1) -> QltT 0 a -> QltT 0 c ->
  QeqT (/ a) (/ c + / (a * c)).
Proof.
  intros a c HcaT HaT HcT.
  apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ HcaT) as Hca.
  pose proof (QltT_to_Qlt _ _ HaT) as HaP.
  pose proof (QltT_to_Qlt _ _ HcT) as HcP.
  assert (Ha : ~ (a == 0)).
  { intro Heq. rewrite Heq in HaP. exact (Qlt_irrefl 0 HaP). }
  assert (Hac0 : ~ (a * c == 0)).
  { intro Heq. pose proof (Qmult_lt_0_compat _ _ HaP HcP) as Hlt.
    rewrite Heq in Hlt. exact (Qlt_irrefl 0 Hlt). }
  assert (H1 : / a == c * / (a * c)).
  { apply (qeqT_imp_qeq (/ a) (c * / (a * c))).
    apply (zb2_sup_qeq_cancel_r (/ a) (c * / (a * c)) a HaT).
    apply qeq_imp_qeqT.
    assert (EC1 : / a * a == a * / a) by ring.
    assert (EC2 : c * / (a * c) * a == a * (c * / (a * c))) by ring.
    assert (EA3 : a * (c * / (a * c)) == (a * c) * / (a * c)) by ring.
    assert (EA1 : a * / a == 1) by (apply Qmult_inv_r; exact Ha).
    assert (EA2 : (a * c) * / (a * c) == 1) by (apply Qmult_inv_r; exact Hac0).
    rewrite EC1, EC2, EA3, EA1, EA2. reflexivity. }
  assert (H2 : / c == a * / (a * c)).
  { assert (ED : / (a * c) == / a * / c) by (apply Qinv_mult_distr).
    assert (EX : a * / (a * c) == a * (/ a * / c)) by (rewrite ED; reflexivity).
    assert (EY : a * (/ a * / c) == (a * / a) * / c) by ring.
    assert (EZ : a * / a == 1) by (apply Qmult_inv_r; exact Ha).
    assert (EV : (a * / a) * / c == 1 * / c) by (rewrite EZ; reflexivity).
    assert (EW : 1 * / c == / c) by (apply Qmult_1_l).
    exact (Qeq_sym _ _ (Qeq_trans _ _ _ (Qeq_trans _ _ _ (Qeq_trans _ _ _ EX EY) EV) EW)). }
  assert (EG : / c + / (a * c) == (a + 1) * / (a * c)).
  { rewrite H2.
    assert (EG1 : a * / (a * c) + / (a * c) == (a + 1) * / (a * c)) by ring.
    exact EG1. }
  apply (Qeq_trans _ (c * / (a * c)) _).
  - exact H1.
  - apply (Qeq_trans _ ((a + 1) * / (a * c)) _).
    + apply (qeqT_imp_qeq (c * / (a * c)) ((a + 1) * / (a * c))).
      apply (zb2_sup_qeq_cancel_r (c * / (a * c)) ((a + 1) * / (a * c)) (a * c)
               (Qlt_to_QltT _ _ (Qmult_lt_0_compat _ _ HaP HcP))).
      apply qeq_imp_qeqT.
      assert (ED1 : c * / (a * c) * (a * c) == c * ((a * c) * / (a * c))) by ring.
      assert (ED3 : (a + 1) * / (a * c) * (a * c)
                 == (a + 1) * ((a * c) * / (a * c))) by ring.
      assert (ED2 : (a * c) * / (a * c) == 1) by (apply Qmult_inv_r; exact Hac0).
      rewrite ED1, ED3, ED2.
      assert (ED4 : c * 1 == c) by (apply Qmult_1_r).
      assert (ED5 : (a + 1) * 1 == (a + 1)) by (apply Qmult_1_r).
      rewrite ED4, ED5. exact Hca.
    + exact (Qeq_sym _ _ EG).
Defined.

Lemma zb2_sup_qshift : forall a c : Q,
  QeqT (/ a) (/ c + / (a * c)) -> QeqT (1 - 1 / c) ((1 - 1 / a) + 1 / (a * c)).
Proof.
  intros a c H. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ H) as HP.
  unfold Qdiv in *. rewrite !Qmult_1_l in *. rewrite HP. ring.
Defined.

(* ========================================================================= *)
(* Section 1: Telescoping step identity for zb2_ia_Wsum                      *)
(* ========================================================================= *)

Theorem zb2_sup_Ws_step : forall J' : nat,
  QeqT (zb2_ia_Wsum (Datatypes.S J')) (zb2_ia_Wsum J' + zb2_ia_W J').
Proof.
  intro J'. unfold zb2_ia_Wsum, zb2_ia_W.
  replace (J' + 2)%nat with (Datatypes.S (Datatypes.S J'))%nat by lia.
  apply (zb2_sup_qshift (Z.of_nat (Datatypes.S J') # 1)
                        (Z.of_nat (Datatypes.S (Datatypes.S J')) # 1)).
  apply (zb2_sup_qstep (Z.of_nat (Datatypes.S J') # 1)
                       (Z.of_nat (Datatypes.S (Datatypes.S J')) # 1)).
  - apply qeq_imp_qeqT.
    assert (Hn : (Datatypes.S (Datatypes.S J') = Datatypes.S J' + 1)%nat) by lia.
    rewrite Hn. rewrite Nat2Z.inj_add. unfold Qeq, Qplus. cbn [Qnum Qden Qmult]. lia.
  - apply zb2_ga_natpos_lt. lia.
  - apply zb2_ga_natpos_lt. lia.
Defined.

(* ========================================================================= *)
(* Section 2: Weighted term ratio, monotonicity, and peak-band reduction     *)
(* ========================================================================= *)

Definition zb2_sup_Wt (n j : nat) : Q :=
  zb2_term n j * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1).

Lemma zb2_sup_Hpw_ratio : forall n j : nat,
  QeqT (zb2_sup_Wt n (Datatypes.S j)
        * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
           * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))
       (zb2_sup_Wt n j
        * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
           * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
Proof.
  intros n j.
  pose proof (qeqT_imp_qeq _ _ (zb2_ga_term_ratio n j)) as Hr.
  replace (n + Datatypes.S j + n + 1)%nat with (2 * n + j + 2)%nat in Hr by lia.
  replace (n + Datatypes.S j)%nat with (n + j + 1)%nat in Hr by lia.
  unfold zb2_sup_Wt.
  replace (Datatypes.S j + 2)%nat with (j + 3)%nat by lia.
  replace (Datatypes.S (Datatypes.S j))%nat with (j + 2)%nat by lia.
  apply qeq_imp_qeqT.
  assert (E1 : (zb2_term n (Datatypes.S j)
                * (Z.of_nat (j + 2) # 1) * (Z.of_nat (j + 3) # 1))
               * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
                  * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
            == (zb2_term n (Datatypes.S j)
                * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))
               * ((Z.of_nat (j + 2) # 1) * (Z.of_nat (j + 3) # 1)
                  * (Z.of_nat (Datatypes.S j) # 1)))
    by ring.
  rewrite E1, Hr. ring.
Defined.

Lemma zb2_sup_Wt_ge0 : forall n j : nat, QleT' 0 (zb2_sup_Wt n j).
Proof.
  intros n j. apply Qle_to_QleT'. unfold zb2_sup_Wt. apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply (Qlt_le_weak 0). apply QltT_to_Qlt. apply zb2_term_pos.
    + apply QleT'_to_Qle. apply zb2_ia_natpos_ge.
  - apply QleT'_to_Qle. apply zb2_ia_natpos_ge.
Defined.

Lemma zb2_sup_P4_lt : forall p1 p2 p3 p4 : Q,
  QltT 0 p1 -> QltT 0 p2 -> QltT 0 p3 -> QltT 0 p4 ->
  QltT 0 (((p1 * p2) * p3) * p4)%Q.
Proof.
  intros p1 p2 p3 p4 H1 H2 H3 H4.
  apply Qlt_to_QltT.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat.
    + apply Qmult_lt_0_compat.
      * exact (QltT_to_Qlt _ _ H1).
      * exact (QltT_to_Qlt _ _ H2).
    + exact (QltT_to_Qlt _ _ H3).
  - exact (QltT_to_Qlt _ _ H4).
Defined.

Theorem zb2_sup_Hpw_rise : forall n j : nat, (2 * (j + 2) <= n)%nat ->
  QleT' (zb2_sup_Wt n j) (zb2_sup_Wt n (Datatypes.S j)).
Proof.
  intros n j H. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (zb2_sup_Hpw_ratio n j)) as Hr.
  assert (HPQ : ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
                 * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
             <= ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                 * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
  { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
    assert (Hz : (Z.of_nat (Datatypes.S j) * Z.of_nat (Datatypes.S j)
                  * (Z.of_nat (2 * n + j + 2) * Z.of_nat (2 * n + j + 2))
              <= Z.of_nat (n + j + 1) * Z.of_nat (n + j + 1)
                 * Z.of_nat (n + j + 1) * Z.of_nat (j + 3))%Z).
    { remember (n - 2 * (j + 2))%nat as u eqn:Eu.
      assert (Hu : (n = 2 * (j + 2) + u)%nat) by lia.
      rewrite Hu. nia. }
    nia. }
  pose proof (QleT'_to_Qle _ _ (zb2_sup_Wt_ge0 n j)) as HW0.
  apply (zb2_ia_cancel_rP (zb2_sup_Wt n j) (zb2_sup_Wt n (Datatypes.S j))
           ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))).
  - apply QltT_to_Qlt. apply zb2_sup_P4_lt; apply zb2_ia_natpos_lt; lia.
  - apply (Qle_trans (zb2_sup_Wt n j * ((Z.of_nat (Datatypes.S j) # 1)
             * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)
             * (Z.of_nat (2 * n + j + 2) # 1)))
            (zb2_sup_Wt n j * ((Z.of_nat (n + j + 1) # 1)
             * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
             * (Z.of_nat (j + 3) # 1)))
            (zb2_sup_Wt n (Datatypes.S j) * ((Z.of_nat (Datatypes.S j) # 1)
             * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)
             * (Z.of_nat (2 * n + j + 2) # 1)))).
    + assert (HE1 : zb2_sup_Wt n j * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1))
                == ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                   * zb2_sup_Wt n j) by ring.
      assert (HE2 : zb2_sup_Wt n j * ((Z.of_nat (n + j + 1) # 1)
                   * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                   * (Z.of_nat (j + 3) # 1))
                == ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                   * zb2_sup_Wt n j) by ring.
      rewrite HE1, HE2. apply (Qmult_le_compat_r _ _ _ HPQ HW0).
    + rewrite Hr. apply Qle_refl.
Defined.

Lemma zb2_sup_rise_s0 : forall n : nat, (1 <= n)%nat ->
  QleT' (zb2_sup_Wt n 0) (zb2_sup_Wt n 1).
Proof.
  intros n Hn. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (zb2_sup_Hpw_ratio n 0)) as Hr.
  replace (2 * n + 0 + 2)%nat with (2 * n + 2)%nat in Hr by lia.
  replace (n + 0 + 1)%nat with (n + 1)%nat in Hr by lia.
  replace (0 + 3)%nat with 3%nat in Hr by lia.
  apply (zb2_ia_cancel_rP (zb2_sup_Wt n 0) (zb2_sup_Wt n 1)
           ((Z.of_nat 1 # 1) * (Z.of_nat 1 # 1)
            * (Z.of_nat (2 * n + 2) # 1) * (Z.of_nat (2 * n + 2) # 1))).
  - apply QltT_to_Qlt. apply zb2_sup_P4_lt; apply zb2_ia_natpos_lt; lia.
  - pose proof (QleT'_to_Qle _ _ (zb2_sup_Wt_ge0 n 0)) as HW0.
    apply (Qle_trans (zb2_sup_Wt n 0 * ((Z.of_nat 1 # 1) * (Z.of_nat 1 # 1)
             * (Z.of_nat (2 * n + 2) # 1) * (Z.of_nat (2 * n + 2) # 1)))
            (zb2_sup_Wt n 0 * ((Z.of_nat (n + 1) # 1) * (Z.of_nat (n + 1) # 1)
             * (Z.of_nat (n + 1) # 1) * (Z.of_nat 3 # 1)))
            (zb2_sup_Wt n 1 * ((Z.of_nat 1 # 1) * (Z.of_nat 1 # 1)
             * (Z.of_nat (2 * n + 2) # 1) * (Z.of_nat (2 * n + 2) # 1)))).
    + assert (HE1 : zb2_sup_Wt n 0 * ((Z.of_nat 1 # 1) * (Z.of_nat 1 # 1)
                   * (Z.of_nat (2 * n + 2) # 1) * (Z.of_nat (2 * n + 2) # 1))
                == ((Z.of_nat 1 # 1) * (Z.of_nat 1 # 1)
                    * (Z.of_nat (2 * n + 2) # 1) * (Z.of_nat (2 * n + 2) # 1))
                   * zb2_sup_Wt n 0) by ring.
      assert (HE2 : zb2_sup_Wt n 0 * ((Z.of_nat (n + 1) # 1) * (Z.of_nat (n + 1) # 1)
                   * (Z.of_nat (n + 1) # 1) * (Z.of_nat 3 # 1))
                == ((Z.of_nat (n + 1) # 1) * (Z.of_nat (n + 1) # 1)
                    * (Z.of_nat (n + 1) # 1) * (Z.of_nat 3 # 1))
                   * zb2_sup_Wt n 0) by ring.
      assert (HPQ : ((Z.of_nat 1 # 1) * (Z.of_nat 1 # 1)
                     * (Z.of_nat (2 * n + 2) # 1) * (Z.of_nat (2 * n + 2) # 1))
                 <= ((Z.of_nat (n + 1) # 1) * (Z.of_nat (n + 1) # 1)
                     * (Z.of_nat (n + 1) # 1) * (Z.of_nat 3 # 1))).
      { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
        assert (Hz : (Z.of_nat 1 * Z.of_nat 1 * (Z.of_nat (2 * n + 2) * Z.of_nat (2 * n + 2))
                  <= Z.of_nat (n + 1) * Z.of_nat (n + 1) * Z.of_nat (n + 1)
                     * Z.of_nat 3)%Z).
        { remember (n - 1)%nat as u eqn:Eu.
          assert (Hu : (n = 1 + u)%nat) by lia.
          rewrite Hu. nia. }
        nia. }
      rewrite HE1, HE2. apply (Qmult_le_compat_r _ _ _ HPQ HW0).
    + rewrite Hr. apply Qle_refl.
Defined.

Lemma zb2_sup_rise_s1 : forall n : nat, (1 <= n)%nat ->
  QleT' (zb2_sup_Wt n 1) (zb2_sup_Wt n 2).
Proof.
  intros n Hn. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (zb2_sup_Hpw_ratio n 1)) as Hr.
  replace (2 * n + 1 + 2)%nat with (2 * n + 3)%nat in Hr by lia.
  replace (n + 1 + 1)%nat with (n + 2)%nat in Hr by lia.
  replace (1 + 3)%nat with 4%nat in Hr by lia.
  replace (Datatypes.S 1)%nat with 2%nat in Hr by lia.
  apply (zb2_ia_cancel_rP (zb2_sup_Wt n 1) (zb2_sup_Wt n 2)
           ((Z.of_nat 2 # 1) * (Z.of_nat 2 # 1)
            * (Z.of_nat (2 * n + 3) # 1) * (Z.of_nat (2 * n + 3) # 1))).
  - apply QltT_to_Qlt. apply zb2_sup_P4_lt; apply zb2_ia_natpos_lt; lia.
  - pose proof (QleT'_to_Qle _ _ (zb2_sup_Wt_ge0 n 1)) as HW0.
    apply (Qle_trans (zb2_sup_Wt n 1 * ((Z.of_nat 2 # 1) * (Z.of_nat 2 # 1)
             * (Z.of_nat (2 * n + 3) # 1) * (Z.of_nat (2 * n + 3) # 1)))
            (zb2_sup_Wt n 1 * ((Z.of_nat (n + 2) # 1) * (Z.of_nat (n + 2) # 1)
             * (Z.of_nat (n + 2) # 1) * (Z.of_nat 4 # 1)))
            (zb2_sup_Wt n 2 * ((Z.of_nat 2 # 1) * (Z.of_nat 2 # 1)
             * (Z.of_nat (2 * n + 3) # 1) * (Z.of_nat (2 * n + 3) # 1)))).
    + assert (HE1 : zb2_sup_Wt n 1 * ((Z.of_nat 2 # 1) * (Z.of_nat 2 # 1)
                   * (Z.of_nat (2 * n + 3) # 1) * (Z.of_nat (2 * n + 3) # 1))
                == ((Z.of_nat 2 # 1) * (Z.of_nat 2 # 1)
                    * (Z.of_nat (2 * n + 3) # 1) * (Z.of_nat (2 * n + 3) # 1))
                   * zb2_sup_Wt n 1) by ring.
      assert (HE2 : zb2_sup_Wt n 1 * ((Z.of_nat (n + 2) # 1) * (Z.of_nat (n + 2) # 1)
                   * (Z.of_nat (n + 2) # 1) * (Z.of_nat 4 # 1))
                == ((Z.of_nat (n + 2) # 1) * (Z.of_nat (n + 2) # 1)
                    * (Z.of_nat (n + 2) # 1) * (Z.of_nat 4 # 1))
                   * zb2_sup_Wt n 1) by ring.
      assert (HPQ : ((Z.of_nat 2 # 1) * (Z.of_nat 2 # 1)
                     * (Z.of_nat (2 * n + 3) # 1) * (Z.of_nat (2 * n + 3) # 1))
                 <= ((Z.of_nat (n + 2) # 1) * (Z.of_nat (n + 2) # 1)
                     * (Z.of_nat (n + 2) # 1) * (Z.of_nat 4 # 1))).
      { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
        assert (Hz : (Z.of_nat 2 * Z.of_nat 2
                      * (Z.of_nat (2 * n + 3) * Z.of_nat (2 * n + 3))
                  <= Z.of_nat (n + 2) * Z.of_nat (n + 2) * Z.of_nat (n + 2)
                     * Z.of_nat 4)%Z).
        { remember (n - 1)%nat as u eqn:Eu.
          assert (Hu : (n = 1 + u)%nat) by lia.
          rewrite Hu. nia. }
        nia. }
      rewrite HE1, HE2. apply (Qmult_le_compat_r _ _ _ HPQ HW0).
    + rewrite Hr. apply Qle_refl.
Defined.

Lemma zb2_sup_rise_step : forall n k : nat, (1 <= n)%nat -> (2 * k + 4 <= n)%nat ->
  QleT' (zb2_sup_Wt n k) (zb2_sup_Wt n (Datatypes.S k)).
Proof.
  intros n k Hn Hk. destruct k as [| [| k']].
  - apply zb2_sup_rise_s0. exact Hn.
  - apply zb2_sup_rise_s1. exact Hn.
  - apply zb2_sup_Hpw_rise. lia.
Defined.

Lemma zb2_sup_rise_chain : forall n a b : nat, (1 <= n)%nat -> (a <= b)%nat ->
  (2 * b + 4 <= n)%nat -> QleT' (zb2_sup_Wt n a) (zb2_sup_Wt n (Datatypes.S b)).
Proof.
  intros n a b Hn Hab Hk. induction b as [| b IH].
  - assert (Ha : (a = 0)%nat) by lia. subst a.
    apply zb2_sup_rise_step; lia.
  - destruct (Nat.eq_dec a (Datatypes.S b)) as [Heq | Hne].
    + subst a. apply zb2_sup_rise_step; lia.
    + assert (Hale : (a <= b)%nat) by lia.
      assert (Hkb : (2 * b + 4 <= n)%nat) by lia.
      pose proof (IH Hale Hkb) as IHq.
      pose proof (zb2_sup_rise_step n (Datatypes.S b) Hn Hk) as Hstep.
      apply (qleT'_trans _ (zb2_sup_Wt n (Datatypes.S b)) _ IHq Hstep).
Defined.

Theorem zb2_sup_Hpw_fall : forall n j : nat, (9 <= n)%nat -> (n <= j)%nat ->
  QleT' (zb2_sup_Wt n (Datatypes.S j)) (zb2_sup_Wt n j).
Proof.
  intros n j Hn Hj. apply Qle_to_QleT'.
  pose proof (qeqT_imp_qeq _ _ (zb2_sup_Hpw_ratio n j)) as Hr.
  assert (HQP : ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                 * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
             <= ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
                 * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))).
  { unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
    assert (Hz : (Z.of_nat (n + j + 1) * Z.of_nat (n + j + 1)
                  * Z.of_nat (n + j + 1) * Z.of_nat (j + 3)
              <= Z.of_nat (Datatypes.S j) * Z.of_nat (Datatypes.S j)
                 * (Z.of_nat (2 * n + j + 2) * Z.of_nat (2 * n + j + 2)))%Z).
    { remember (n - 9)%nat as v eqn:Ev.
      assert (Hv2 : (n = 9 + v)%nat) by lia.
      rewrite Hv2.
      remember (j - (9 + v))%nat as d eqn:Ed.
      assert (Hd2 : (j = 9 + v + d)%nat) by lia.
      rewrite Hd2. nia. }
    nia. }
  pose proof (QleT'_to_Qle _ _ (zb2_sup_Wt_ge0 n j)) as HW0.
  apply (zb2_ia_cancel_rP (zb2_sup_Wt n (Datatypes.S j)) (zb2_sup_Wt n j)
           ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))).
  - apply QltT_to_Qlt. apply zb2_sup_P4_lt; apply zb2_ia_natpos_lt; lia.
  - apply (Qle_trans (zb2_sup_Wt n (Datatypes.S j) * ((Z.of_nat (Datatypes.S j) # 1)
             * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)
             * (Z.of_nat (2 * n + j + 2) # 1)))
            (zb2_sup_Wt n j * ((Z.of_nat (n + j + 1) # 1)
             * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
             * (Z.of_nat (j + 3) # 1)))
            (zb2_sup_Wt n j * ((Z.of_nat (Datatypes.S j) # 1)
             * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)
             * (Z.of_nat (2 * n + j + 2) # 1)))).
    + rewrite Hr. apply Qle_refl.
    + assert (HE3 : zb2_sup_Wt n j * ((Z.of_nat (n + j + 1) # 1)
                   * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                   * (Z.of_nat (j + 3) # 1))
                == ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                   * zb2_sup_Wt n j) by ring.
      assert (HE4 : zb2_sup_Wt n j * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1))
                == ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                   * zb2_sup_Wt n j) by ring.
      rewrite HE3, HE4. apply (Qmult_le_compat_r _ _ _ HQP HW0).
Defined.

Lemma zb2_sup_fall_chain : forall n d : nat, (9 <= n)%nat ->
  QleT' (zb2_sup_Wt n (n + d)) (zb2_sup_Wt n n).
Proof.
  intros n d Hn. induction d as [| d IH].
  - rewrite Nat.add_0_r. apply Qle_to_QleT'. apply Qle_refl.
  - replace (n + Datatypes.S d)%nat with (Datatypes.S (n + d))%nat by lia.
    apply (qleT'_trans _ (zb2_sup_Wt n (n + d)) _).
    + apply zb2_sup_Hpw_fall; lia.
    + exact IH.
Defined.

Theorem zb2_sup_Hpw_reduce : forall m k0 : nat, (8 <= m)%nat ->
  (2 * k0 + 2 <= Datatypes.S m)%nat ->
  (forall k : nat, (k0 <= k <= Datatypes.S m)%nat ->
     QleT' (zb2_sup_Wt (Datatypes.S m) k) ((1 # 10) * q_pow (1 # 10) m)) ->
  forall j : nat,
     QleT' (zb2_sup_Wt (Datatypes.S m) j) ((1 # 10) * q_pow (1 # 10) m).
Proof.
  intros m k0 Hm Hk0 Hband j.
  destruct (le_lt_dec j (Datatypes.S m)) as [Hj1 | Hj2].
  - destruct (le_lt_dec k0 j) as [Hin | Hlo].
    + apply Hband. lia.
    + destruct k0 as [| k0'].
      * exfalso. lia.
      * assert (Hchain : QleT' (zb2_sup_Wt (Datatypes.S m) j)
                               (zb2_sup_Wt (Datatypes.S m) (Datatypes.S k0'))).
        { apply (zb2_sup_rise_chain (Datatypes.S m) j k0'); lia. }
        apply (qleT'_trans _ (zb2_sup_Wt (Datatypes.S m) (Datatypes.S k0')) _
                 Hchain (Hband (Datatypes.S k0') ltac:(lia))).
  - assert (Hd : j = (Datatypes.S m + (j - Datatypes.S m))%nat) by lia.
    pose proof (zb2_sup_fall_chain (Datatypes.S m) (j - Datatypes.S m) ltac:(lia))
      as Hfc.
    rewrite <- Hd in Hfc.
    apply (qleT'_trans _ (zb2_sup_Wt (Datatypes.S m) (Datatypes.S m)) _
             Hfc (Hband (Datatypes.S m) ltac:(lia))).
Defined.

(* ========================================================================= *)
(* Section 3: Assumption audit                                               *)
(* ========================================================================= *)

Print Assumptions zb2_sup_qeq_cancel_r.
Print Assumptions zb2_sup_qstep.
Print Assumptions zb2_sup_qshift.
Print Assumptions zb2_sup_Ws_step.
Print Assumptions zb2_sup_Wt_ge0.
Print Assumptions zb2_sup_Hpw_ratio.
Print Assumptions zb2_sup_Hpw_rise.
Print Assumptions zb2_sup_rise_s0.
Print Assumptions zb2_sup_rise_s1.
Print Assumptions zb2_sup_rise_step.
Print Assumptions zb2_sup_rise_chain.
Print Assumptions zb2_sup_Hpw_fall.
Print Assumptions zb2_sup_fall_chain.
Print Assumptions zb2_sup_Hpw_reduce.
