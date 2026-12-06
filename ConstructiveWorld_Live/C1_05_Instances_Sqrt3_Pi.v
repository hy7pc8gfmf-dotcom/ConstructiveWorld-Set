(* ========================================================================= *)
(* Mission:        V-C1-5 flagship instances: the unconditional sqrt(3)      *)
(*                 runnable C1_DiophantinePowerBound instance (E=1, tau=1,   *)
(*                 M=4/1, pure-N Newton stream), the pure-Set statement-face *)
(*                 historical bridge c1_from_piu_mu_criterion isolating the  *)
(*                 piu_mu consumption (H1: non-runtime, proof-only), and the *)
(*                 three strict-surplus pi hex carry fuels (H5).             *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa, Qfield) + C0_SetOrderQ +  *)
(*                 C1_03_DiophantineRunBounds; read-only consumption of the  *)
(*                 Set repo modules UpReqSqrt3Irrational (is3_no_sqrt3),     *)
(*                 piu_zz_constants and the isolation bridge                 *)
(*                 piu_mu_criterion (only inside this leaf, per H1).         *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-5,     *)
(*                 section 2.2 C1_05 verbatim carriers, verdicts H1/H5).     *)
(* Constructivity: Zero axioms, zero Prop statements or fields, zero         *)
(*                 unsafe extraction; all definitions and proofs Defined.    *)
(* Build:          coqc -Q ConstructiveWorld_Live "" -Q <sandbox> ""         *)
(*                 C1_05_Instances_Sqrt3_Pi.v                                *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa Qfield Setoid.
Require Import C0_SetOrderQ C0_DigitStream C1_03_DiophantineRunBounds.
Require Import piu_mu_criterion piu_zz_constants UpReqSqrt3Irrational.

Open Scope Q_scope.

Ltac hyp_ZleS H P :=
  match type of H with
  | ZleS ?x ?y => assert (P : (x <= y)%Z) by (apply Z.leb_le; destruct H; reflexivity)
  end.
Ltac hyp_QleS H P :=
  match type of H with
  | QleS ?x ?y => assert (P : x <= y) by (apply Qle_bool_iff; destruct H; reflexivity)
  end.
Ltac hyp_QltS H P :=
  match type of H with
  | QltS ?x ?y =>
      assert (P : x < y) by (
        let Hb := fresh "Hb" in
        assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity);
        destruct (Qle_bool y x) eqn:Eqtmp; [discriminate Hb |];
        destruct (Qlt_le_dec x y) as [Hlt | Hle]; [exact Hlt |];
        apply Qle_bool_iff in Hle; rewrite Hle in Eqtmp; discriminate Eqtmp)
  end.

(* === 1. historical-carrier face bridges (Set to Set, zero bare Prop) === *)

Lemma c1_piu_qle_bridge : forall x y : Q, piu_mu_QleT x y -> QleS x y.
Proof.
  intros x y H. destruct H as [Hle]. unfold QleS.
  destruct (Qle_bool x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate.
Defined.

Lemma mkZleS : forall x y : Z, (x <= y)%Z -> ZleS x y.
Proof.
  intros x y H. unfold ZleS. destruct (Z.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. assert (Hb : Z.leb x y = true) by (apply Z.leb_le; exact H).
    rewrite Hb in E. discriminate.
Defined.

Lemma mkNleS : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y H. unfold NleS. destruct (N.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. assert (Hb : N.leb x y = true) by (apply N.leb_le; exact H).
    rewrite Hb in E. discriminate.
Defined.

Lemma mkNatLeS : forall x y : nat, (x <= y)%nat -> NatLeS x y.
Proof.
  intros x y H. unfold NatLeS. destruct (Nat.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. assert (Hb : Nat.leb x y = true) by (apply Nat.leb_le; exact H).
    rewrite Hb in E. discriminate.
Defined.

Ltac hyp_NatLeS H P :=
  match type of H with
  | NatLeS ?x ?y => assert (P : (x <= y)%nat) by (apply Nat.leb_le; destruct H; reflexivity)
  end.


(* === 2. unconditional sqrt(3) flagship instance (spec v1.0 orbit C:      *)
(*     E=1, tau=1, M_num=4, M_den=1). Read-only consumption of the         *)
(*     Set-repo Newton stream [is3_x] with its decay gauge                *)
(*     [is3_delta_pow_le] ([ir2_qp n] is the rational 2^n); the witness    *)
(*     interface stays pure binary N.                                     *)

Definition c1_sqrt3_seq : N -> Q := fun m : N => is3_x (N.to_nat m).

Lemma c1_sqrt3_pneq : forall p q : Z, (1 <= q)%Z -> (p * p = 3 * q * q)%Z -> False.
Proof.
  intros p q Hq Hc. apply (is3_no_sqrt3 (inject_Z p / inject_Z q)).
  assert (Hq0 : ~ (inject_Z q == 0)) by (intro Hz; unfold inject_Z, Qeq in Hz; cbn [Qnum Qden] in Hz; lia).
  assert (Hin : (inject_Z (p * p)%Z == inject_Z (3 * q * q)%Z)%Q) by (unfold Qeq, inject_Z; cbn [Qnum Qden]; lia).
  rewrite !inject_Z_mult in Hin.
  assert (Hqq2 : (inject_Z (q * q)%Z == inject_Z q * inject_Z q)%Q)
    by (rewrite inject_Z_mult; reflexivity).
  assert (Huv : (inject_Z p / inject_Z q * inject_Z q == inject_Z p)%Q).
  { unfold Qdiv. rewrite <- (Qmult_assoc (inject_Z p) (/ inject_Z q) (inject_Z q)).
    rewrite (Qmult_comm (/ inject_Z q) (inject_Z q)).
    rewrite (Qmult_inv_r (inject_Z q) Hq0). lra. }
  assert (Hmul : ((inject_Z p / inject_Z q) * (inject_Z p / inject_Z q)
                  * (inject_Z q * inject_Z q) == 3 * (inject_Z q * inject_Z q))%Q).
  { assert (Hsh : ((inject_Z p / inject_Z q) * (inject_Z p / inject_Z q)
                   * (inject_Z q * inject_Z q)
                   == (inject_Z p / inject_Z q * inject_Z q)
                      * (inject_Z p / inject_Z q * inject_Z q))%Q) by ring.
    setoid_rewrite Hsh. setoid_rewrite Huv.
    setoid_rewrite Hin. ring. }
  destruct (Qeq_dec ((inject_Z p / inject_Z q) * (inject_Z p / inject_Z q))
                    (3 # 1)) as [Eq3 | NEq3]; [exact Eq3 | exfalso].
  assert (HB0 : ~ (inject_Z q * inject_Z q == 0)).
  { intro Hz.
    destruct (Qmult_integral (inject_Z q) (inject_Z q) Hz) as [Hd | Hd];
      contradiction. }
  apply NEq3.
  exact (proj1 (Qmult_inj_r ((inject_Z p / inject_Z q) * (inject_Z p / inject_Z q))
                (3 # 1) (inject_Z q * inject_Z q) HB0) Hmul).
Defined.

(* === 2b. flagship: unconditional sqrt(3) Diophantine power bound        *)
(*    (spec v1.0 orbit C: E=1, tau=1, M_num=4, M_den=1; decay gauge rides *)
(*     is3_delta_pow_le, witness interface pure binary N).                *)

Definition c1_sqrt3_dval (p q : Z) : Q := ((1 # 1) / (4 * inject_Z q))%Q.

Lemma c1_Nle_to_nat : forall a b : N, N.le a b -> (N.to_nat a <= N.to_nat b)%nat.
Proof.
  intros a b H.
  destruct (Nat.le_gt_cases (N.to_nat a) (N.to_nat b)) as [Hle | Hgt]; [exact Hle | exfalso].
  destruct (a ?= b)%N eqn:Ec.
  - apply N.compare_eq_iff in Ec. rewrite Ec in Hgt. lia.
  - rewrite N2Nat.inj_compare in Ec. apply Nat.compare_lt_iff in Ec. lia.
  - unfold N.le in H; cbv beta in H. congruence.
Qed.

Lemma c1_Qeq_le : forall x y : Q, (x == y)%Q -> (x <= y)%Q.
Proof.
  intros [nx dx] [ny dy] H. unfold Qeq, Qle in *. cbn [Qnum Qden] in *. lia.
Qed.

Lemma c1_qmlcl : forall z x y : Q, (0 <= z)%Q -> (x <= y)%Q -> (z * x <= z * y)%Q.
Proof.
  intros z x y Hz H. rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Theorem c1_sqrt3_flagship : C1_DiophantinePowerBound c1_sqrt3_seq.
Proof.
  apply (mkC1DPB c1_sqrt3_seq 1%N 1%N (booleq_refl true) 4%Z 1%Z
                 (booleq_refl true) (booleq_refl true) c1_sqrt3_dval).
  - (* c1_dval_nn *)
    intros p q Hq. hyp_ZleS Hq Hq1.
    assert (Hq4p : (0 < 4 * inject_Z q)%Q) by (unfold Qlt, inject_Z, Qmult; cbn [Qnum Qden]; lia).
    destruct (piu_mu_Qinv_nonneg (4 * inject_Z q) Hq4p) as [Hnn].
    unfold c1_sqrt3_dval.
    assert (Hconv : ((1#1) / (4 * inject_Z q) == / (4 * inject_Z q))%Q)
      by (unfold Qdiv; rewrite Qmult_1_l; reflexivity).
    rewrite <- Hconv in Hnn.
    exact (c1_piu_qle_bridge _ _ (piu_mu_QleT_i _ _ Hnn)).
  - (* c1_dval_le: the 1/(4q) irrationality-measure floor *)
    intros p q Hq. hyp_ZleS Hq Hq1.
    assert (Hqpos : (0 < inject_Z q)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (Hq0 : ~ (inject_Z q == 0)) by (intro Hz; lra).
    assert (Hqnn : (0 <= inject_Z q)%Q) by (apply Qlt_le_weak; exact Hqpos).
    assert (Hnz : (3 * q * q - p * p <> 0)%Z).
    { intro Hz. apply (is3_no_sqrtZ p q); lia. }
    assert (Hbig : (1 <= Z.abs (3 * q * q - p * p))%Z).
    { pose proof (Z.abs_nonneg (3 * q * q - p * p)) as Ha.
      destruct (Z.le_gt_cases 0 (3 * q * q - p * p)) as [Hc | Hc]; lia. }
    assert (Habs1 : (1 <= Qabs (inject_Z (3 * q * q - p * p)))%Q).
    { unfold Qle, inject_Z. cbn [Qnum Qden Qabs]. lia. }
    assert (Hlogp : (0 < 32 * q * q)%Z) by lia.
    destruct (Z.log2_spec (32 * q * q) Hlogp) as [Hlo Hhi].
    pose proof (Z.log2_nonneg (32 * q * q)) as Hlgn.
    assert (HL1 : (1 <= Z.succ (Z.log2 (32 * q * q)))%Z) by lia.
    assert (HL0 : (0 <= Z.succ (Z.log2 (32 * q * q)))%Z) by lia.
    pose proof (Z2Nat.id (Z.succ (Z.log2 (32 * q * q))) HL0) as HLid.
    assert (Hpow : forall m : N,
            NleS (N.of_nat (Z.to_nat (Z.succ (Z.log2 (32 * q * q))))) m ->
            (32 * q * q <= Z.pow 2 (Z.of_nat (N.to_nat m)))%Z).
    { intros m Hm. hyp_Nle Hm Hmk.
      pose proof (c1_Nle_to_nat
        (N.of_nat (Z.to_nat (Z.succ (Z.log2 (32 * q * q))))) m Hmk) as Hmn.
      rewrite Nat2N.id in Hmn.
      pose proof (proj1 (Nat2Z.inj_le (Z.to_nat (Z.succ (Z.log2 (32 * q * q))))
                    (N.to_nat m)) Hmn) as Hmz.
      rewrite HLid in Hmz.
      pose proof (Z.pow_le_mono_r 2 (Z.succ (Z.log2 (32 * q * q)))
                    (Z.of_nat (N.to_nat m)) (ltac:(lia)) Hmz) as Hmono.
      assert (HpL : Z.pow 2 (Z.log2 (32 * q * q) + 1)
                    = Z.pow 2 (Z.succ (Z.log2 (32 * q * q)))) by (f_equal; apply Z.add_1_r).
      rewrite <- HpL in Hmono. lia. }
    assert (Hmain : forall m : N,
            NleS (N.of_nat (Z.to_nat (Z.succ (Z.log2 (32 * q * q))))) m ->
            (((1#1) / (4 * inject_Z q))
             <= Qabs (inject_Z q * is3_x (N.to_nat m) - inject_Z p))%Q).
    { intros m Hm. pose proof (Hpow m Hm) as Hpw.
      set (n := N.to_nat m) in *.
      assert (Hn1 : (1 <= n)%nat).
      { destruct (Nat.le_gt_cases 1 n) as [Hle | Hgt]; [exact Hle | exfalso].
        assert (Hn0 : n = 0%nat) by lia. rewrite Hn0 in Hpw.
        cbn [Z.of_nat Z.pow] in Hpw. lia. }
      assert (Hxub : (is3_x n <= (7#4))%Q) by (apply (is3_x_ub n Hn1)).
      assert (Hxlb : ((5#3) <= is3_x n)%Q) by (apply (is3_x_lb n)).
      assert (Hxp : (0 < is3_x n)%Q) by (apply (is3_x_pos n)).
      assert (Hqxub : (is3_x n * inject_Z q <= ((7#4)) * inject_Z q)%Q)
        by (apply (Qmult_le_compat_r (is3_x n) ((7#4)) (inject_Z q));
              [exact Hxub | exact Hqnn]).
      assert (Hqxlb : (((5#3)) * inject_Z q <= is3_x n * inject_Z q)%Q)
        by (apply (Qmult_le_compat_r ((5#3)) (is3_x n) (inject_Z q));
              [exact Hxlb | exact Hqnn]).
      pose proof (is3_delta_pow_le n Hn1) as Hdp.
      pose proof (ir2_qp_pos n) as Hir2p.
      assert (Hge0q : (0 <= inject_Z q * inject_Z q)%Q)
        by (apply Qmult_le_0_compat; [exact Hqnn | exact Hqnn]).
      assert (Hq2d : (inject_Z q * inject_Z q * is3_delta n <= (1#32))%Q).
      { pose proof (Qmult_le_compat_r (is3_delta n * ir2_qp n) 1
                      (inject_Z q * inject_Z q) Hdp Hge0q) as Hs1.
        assert (Hzz : (32 * q * q <= Z.of_nat (2 ^ n))%Z).
        { pose proof (Nat2Z.inj_pow 2 n) as H2z.
          change (2 ^ Z.of_nat n)%Z with ((Z.of_nat 2) ^ (Z.of_nat n))%Z in Hpw.
          rewrite <- H2z in Hpw. lia. }
        assert (Hi2 : (inject_Z (32 * q * q) <= ir2_qp n)%Q).
        { assert (HleQ : (inject_Z (32 * q * q) <= inject_Z (Z.of_nat (2 ^ n)))%Q).
          { destruct (piu_mu_Zle_Qle (32 * q * q) (Z.of_nat (2 ^ n)) Hzz) as [Hq2T].
            exact Hq2T. }
          rewrite (ir2_qp_pow n). exact HleQ. }
        rewrite !inject_Z_mult in Hi2.
        change (inject_Z 32%Z) with ((32#1))%Q in Hi2.
        pose proof (c1_qmlcl (1#32) ((32#1) * inject_Z q * inject_Z q) (ir2_qp n)
                      (ltac:(lra)) Hi2) as Hs2.
        assert (Hr32 : (((1#32)) * ((32#1) * inject_Z q * inject_Z q)
                        == (1#1) * (inject_Z q * inject_Z q))%Q)
          by (rewrite Qmult_assoc; ring).
        rewrite Hr32 in Hs2.
        assert (Hs3 : ((is3_delta n * ir2_qp n) * (inject_Z q * inject_Z q)
                       <= ((1#32)) * ir2_qp n)%Q)
          by (apply (Qle_trans _ ((1#1) * (inject_Z q * inject_Z q))); assumption).
        assert (Hs3eq : ((is3_delta n * ir2_qp n) * (inject_Z q * inject_Z q)
                         == (is3_delta n * (inject_Z q * inject_Z q)) * ir2_qp n)%Q)
          by ring.
        assert (Hs3b : ((is3_delta n * (inject_Z q * inject_Z q)) * ir2_qp n
                        <= ((1#32)) * ir2_qp n)%Q).
        { apply (Qle_trans _ ((is3_delta n * ir2_qp n) * (inject_Z q * inject_Z q))).
          - rewrite Hs3eq. lra.
          - exact Hs3. }
        destruct (piu_mu_mult_le_r_inv (is3_delta n * (inject_Z q * inject_Z q))
                        ((1#32)) (ir2_qp n) Hir2p Hs3b) as [Hq2d'].
        lra. }
      assert (Hsq : (is3_x n * is3_x n == is3_delta n + 3)%Q)
        by (unfold is3_delta; ring).
      assert (Hid : (inject_Z (3 * q * q - p * p)
                     == (inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                        - inject_Z p * inject_Z p
                        + (- ((inject_Z q * inject_Z q) * is3_delta n)))%Q).
      { unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult.
        rewrite Hsq. ring. }
      assert (Htri : (Qabs (inject_Z (3 * q * q - p * p))
                      <= Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                               - inject_Z p * inject_Z p)
                      + (inject_Z q * inject_Z q) * is3_delta n)%Q).
      { pose proof (Qabs_triangle ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                        - inject_Z p * inject_Z p)
                      (- ((inject_Z q * inject_Z q) * is3_delta n))) as Ht.
        assert (HtL : (Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                        - inject_Z p * inject_Z p
                        + (- ((inject_Z q * inject_Z q) * is3_delta n)))
                       == Qabs (inject_Z (3 * q * q - p * p)))%Q)
          by (rewrite Hid; reflexivity).
        assert (Hwpos : (0 <= (inject_Z q * inject_Z q) * is3_delta n)%Q)
          by (apply Qmult_le_0_compat;
                [exact Hge0q | exact (is3_delta_ge0 n)]).
        assert (HtR : (Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                       - inject_Z p * inject_Z p)
                       + Qabs (- ((inject_Z q * inject_Z q) * is3_delta n))
                       == Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                       - inject_Z p * inject_Z p)
                       + (inject_Z q * inject_Z q) * is3_delta n)%Q)
          by (rewrite Qabs_opp,
                (Qabs_pos ((inject_Z q * inject_Z q) * is3_delta n) Hwpos);
              reflexivity).
        apply (Qle_trans _ (Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                     - inject_Z p * inject_Z p
                     + (- ((inject_Z q * inject_Z q) * is3_delta n))))).
        - exact (c1_Qeq_le _ _ (eq_sym HtL)).
        - apply (Qle_trans _ (Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                      - inject_Z p * inject_Z p)
                    + Qabs (- ((inject_Z q * inject_Z q) * is3_delta n)))).
          + exact Ht.
          + exact (c1_Qeq_le _ _ HtR). }
      assert (Hnum : ((31#32) <= Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                       - inject_Z p * inject_Z p))%Q) by lra.
      assert (HA2 : (((1#1) / (4 * inject_Z q)) <= ((1#4)) * inject_Z q)%Q).
      { destruct (Qlt_le_dec (((1#4)) * inject_Z q) ((1#1) / (4 * inject_Z q)))
          as [Hlt2 | Hge2].
        - exfalso.
          assert (Hq4nz : ~ (4 * inject_Z q == 0)) by (intro Hz4; lra).
          assert (Hd1 : ((1#1) / (4 * inject_Z q) * (4 * inject_Z q) == 1)%Q).
          { pose proof (Qmult_inv_r (4 * inject_Z q) Hq4nz) as Hi.
            unfold Qdiv. rewrite Qmult_1_l,
              (Qmult_comm (/ (4 * inject_Z q)) (4 * inject_Z q)). exact Hi. }
          pose proof (Qmult_lt_compat_r (((1#4)) * inject_Z q)
                        ((1#1) / (4 * inject_Z q)) (4 * inject_Z q)
                        (ltac:(unfold Qlt, inject_Z, Qmult; cbn [Qnum Qden]; lia))
                        Hlt2) as Hlt3.
          rewrite Hd1 in Hlt3.
          assert (Hq1Q : ((1#1) <= inject_Z q)%Q).
          { destruct (piu_mu_Zle_Qle 1 q Hq1) as [Hq1T].
            change (inject_Z 1%Z) with ((1#1))%Q in Hq1T. exact Hq1T. }
          assert (Hqq1 : (1 <= inject_Z q * inject_Z q)%Q).
          { pose proof (Qmult_le_compat_r ((1#1)) (inject_Z q) (inject_Z q)
                          Hq1Q Hqnn) as Hb1.
            apply (Qle_trans _ (((1#1)) * inject_Z q)).
            - apply (Qle_trans _ (inject_Z q)).
              + exact Hq1Q.
              + exact (c1_Qeq_le _ _ (eq_sym (Qmult_1_l (inject_Z q)))).
            - exact Hb1. }
          lra.
        - exact Hge2. }
      destruct (Z.le_gt_cases 0 p) as [Hp0 | Hpn].
      + destruct (Z_lt_le_dec p (2 * q)) as [Hplt | Hpge].
        * assert (Hpq : (inject_Z p <= (2#1) * inject_Z q)%Q).
          { assert (Hpz2 : (p <= 2 * q)%Z) by lia.
            destruct (piu_mu_Zle_Qle p (2 * q) Hpz2) as [Hq2T].
            rewrite inject_Z_mult in Hq2T.
            change (inject_Z 2%Z) with (2#1)%Q in Hq2T. exact Hq2T. }
          assert (Hdenb : (inject_Z q * is3_x n + inject_Z p
                           <= ((15#4)) * inject_Z q)%Q) by lra.
          assert (Hdenp : (0 < inject_Z q * is3_x n + inject_Z p)%Q).
          { pose proof (Qmult_lt_0_compat (inject_Z q) (is3_x n) Hqpos Hxp) as Hqx.
            destruct (piu_mu_Zle_Qle 0 p Hp0) as [Hp0Q].
            change (inject_Z 0%Z) with 0%Q in Hp0Q.
            lra. }
          assert (Ha1 : (Qabs (inject_Z q * is3_x n - inject_Z p)
                          * (inject_Z q * is3_x n + inject_Z p)
                          == Qabs (inject_Z q * is3_x n - inject_Z p)
                             * Qabs (inject_Z q * is3_x n + inject_Z p))%Q).
          { rewrite (Qabs_pos (inject_Z q * is3_x n + inject_Z p)
                       (Qlt_le_weak 0 _ Hdenp)). reflexivity. }
          assert (Ha2 : (Qabs ((inject_Z q * is3_x n - inject_Z p)
                               * (inject_Z q * is3_x n + inject_Z p))
                         == Qabs (inject_Z q * is3_x n - inject_Z p)
                            * Qabs (inject_Z q * is3_x n + inject_Z p))%Q)
            by (rewrite Qabs_Qmult; reflexivity).
          assert (Ha3 : ((inject_Z q * is3_x n - inject_Z p)
                         * (inject_Z q * is3_x n + inject_Z p)
                         == (inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                            - inject_Z p * inject_Z p)%Q) by ring.
          assert (Huv : (Qabs ((inject_Z q * inject_Z q) * (is3_x n * is3_x n)
                          - inject_Z p * inject_Z p)
                          == Qabs (inject_Z q * is3_x n - inject_Z p)
                             * (inject_Z q * is3_x n + inject_Z p))%Q).
          { rewrite Ha1, <- Ha2, <- Ha3. reflexivity. }
          destruct (Qlt_le_dec ((1#1) / (4 * inject_Z q))
                    (Qabs (inject_Z q * is3_x n - inject_Z p))) as [Hlt4 | Hbad4].
          -- exact (Qlt_le_weak _ _ Hlt4).
          -- exfalso.
             assert (Hq4nz : ~ (4 * inject_Z q == 0)) by (intro Hz4; lra).
             pose proof (Qmult_le_0_compat ((15#4)) (inject_Z q) (ltac:(lra)) Hqnn) as Hz15.
             pose proof (Qmult_le_compat_r (Qabs (inject_Z q * is3_x n - inject_Z p))
                           (((1#1)) / (4 * inject_Z q)) (((15#4)) * inject_Z q)
                           Hbad4 Hz15) as Hc1.
             assert (Hi4 : ((4 * inject_Z q) * / (4 * inject_Z q) == 1)%Q)
               by exact (Qmult_inv_r (4 * inject_Z q) Hq4nz).
             assert (Hq4 : (inject_Z q * / (4 * inject_Z q) == (1#4))%Q).
             { apply (proj1 (Qmult_inj_r (inject_Z q * / (4 * inject_Z q)) (1#4)
                               (inject_Z q) Hq0)).
               assert (Hring : ((inject_Z q * / (4 * inject_Z q)) * inject_Z q
                                == ((4 * inject_Z q) * / (4 * inject_Z q))
                                   * (((1#4)) * inject_Z q))%Q) by ring.
               rewrite Hring. rewrite Hi4.
               exact (Qmult_1_l (((1#4)) * inject_Z q)). }
             assert (Hnum15 : ((1#1) / (4 * inject_Z q)
                               * (((15#4)) * inject_Z q) == (15#16))%Q).
             { unfold Qdiv.
               exact (Qeq_trans
                 (((1#1) * / (4 * inject_Z q)) * (((15#4)) * inject_Z q))
                 ((inject_Z q * / (4 * inject_Z q)) * ((15#4)))
                 ((15#16))
                 (ltac:(ring))
                 (Qeq_trans
                    ((inject_Z q * / (4 * inject_Z q)) * ((15#4)))
                    ((1#4) * ((15#4)))
                    ((15#16))
                    (proj2 (Qmult_inj_r (inject_Z q * / (4 * inject_Z q)) (1#4)
                              ((15#4))
                              (ltac:(intro Hz; unfold Qeq in Hz;
                                     cbn [Qnum Qden] in Hz; lia))) Hq4)
                    (ltac:(ring)))). }
             rewrite Hnum15 in Hc1.
             assert (HF1 : (((31#32)) <= Qabs (inject_Z q * is3_x n - inject_Z p)
                             * (((15#4)) * inject_Z q))%Q).
             { apply (Qle_trans _ (Qabs (inject_Z q * is3_x n - inject_Z p)
                        * (inject_Z q * is3_x n + inject_Z p))).
               - apply (Qle_trans _ (Qabs ((inject_Z q * inject_Z q)
                                * (is3_x n * is3_x n)
                                - inject_Z p * inject_Z p))).
                 + exact Hnum.
                 + exact (c1_Qeq_le _ _ Huv).
               - apply (c1_qmlcl (Qabs (inject_Z q * is3_x n - inject_Z p)));
                   [apply Qabs_nonneg | exact Hdenb]. }
             assert (Hbad2 : ((31#32) <= (15#16))%Q)
               by (apply (Qle_trans _ (Qabs (inject_Z q * is3_x n - inject_Z p)
                          * (((15#4)) * inject_Z q))); assumption).
             assert (Hn31 : ~ ((31#32) <= (15#16))%Q) by (intro Hbad3; lra).
             exact (Hn31 Hbad2).
        * assert (Hpq2 : ((2#1) * inject_Z q <= inject_Z p)%Q).
          { destruct (piu_mu_Zle_Qle (2 * q) p Hpge) as [Hq2T].
            rewrite inject_Z_mult in Hq2T.
            change (inject_Z 2%Z) with (2#1)%Q in Hq2T. exact Hq2T. }
          assert (Hle0 : (inject_Z q * is3_x n - inject_Z p <= 0)%Q) by lra.
          rewrite (Qabs_neg (inject_Z q * is3_x n - inject_Z p) Hle0).
          assert (HA1 : (((1#4)) * inject_Z q
                          <= - (inject_Z q * is3_x n - inject_Z p))%Q) by lra.
          apply (Qle_trans _ (((1#4)) * inject_Z q)); [exact HA2 | exact HA1].
      + assert (HA1 : (((1#4)) * inject_Z q
                        <= Qabs (inject_Z q * is3_x n - inject_Z p))%Q).
        { destruct (piu_mu_Zle_Qle 0 (- p) (ltac:(lia))) as [HpnQ].
          rewrite inject_Z_opp in HpnQ.
          change (inject_Z 0%Z) with 0%Q in HpnQ.
          destruct (Qlt_le_dec 0 (inject_Z q * is3_x n - inject_Z p)) as [Hs | Hs].
          - rewrite (Qabs_pos (inject_Z q * is3_x n - inject_Z p)
                       (Qlt_le_weak 0 _ Hs)).
            pose proof (Qmult_le_compat_r ((5#3)) (is3_x n) (inject_Z q)
                          Hxlb Hqnn) as Hb2. lra.
          - rewrite (Qabs_neg (inject_Z q * is3_x n - inject_Z p) Hs).
            pose proof (Qmult_le_compat_r ((5#3)) (is3_x n) (inject_Z q)
                          Hxlb Hqnn) as Hb2. lra. }
        apply (Qle_trans _ (((1#4)) * inject_Z q)); [exact HA2 | exact HA1]. }
    exists (N.of_nat (Z.to_nat (Z.succ (Z.log2 (32 * q * q))))).
    intros m Hm. unfold c1_sqrt3_dval, c1_sqrt3_seq.
    exact (c1_piu_qle_bridge _ _ (piu_mu_QleT_i _ _ (Hmain m Hm))).
  - (* c1_pow_lb *)
    intros p q Hq. hyp_ZleS Hq Hq1.
    assert (Hqpos : (0 < inject_Z q)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (Hq0 : ~ (inject_Z q == 0)) by (intro Hz; lra).
    assert (Hq4nz : ~ (4 * inject_Z q == 0)) by (intro Hz4; lra).
    change (inject_Z (1 ^ Z.of_N 1)) with ((1#1))%Q.
    change (inject_Z (4 ^ Z.of_N 1)) with ((4#1))%Q.
    replace (inject_Z (q ^ Z.of_N 1)) with (inject_Z q)%Q
      by (rewrite Z.pow_1_r; reflexivity).
    replace (c1_sqrt3_dval p q ^ Z.of_N 1) with (c1_sqrt3_dval p q)%Q
      by reflexivity.
    unfold c1_sqrt3_dval.
    assert (Hfin : ((1#1) <= inject_Z q)%Q).
    { destruct (piu_mu_Zle_Qle 1 q Hq1) as [Hq1Q].
      change (inject_Z 1%Z) with ((1#1))%Q in Hq1Q. exact Hq1Q. }
    assert (Hd1 : (((1#1) / (4 * inject_Z q)) * (4 * inject_Z q) == 1)%Q).
    { unfold Qdiv. rewrite Qmult_1_l,
        (Qmult_comm (/ (4 * inject_Z q)) (4 * inject_Z q)).
      pose proof (Qmult_inv_r (4 * inject_Z q) Hq4nz) as Hi. exact Hi. }
    assert (Hs : (((4#1)) * ((1#1) / (4 * inject_Z q)) * inject_Z q == (1#1))%Q).
    { apply (Qeq_trans _ (((1#1) / (4 * inject_Z q)) * (4 * inject_Z q))).
      - ring.
      - exact Hd1. }
    exact (c1_piu_qle_bridge _ _ (piu_mu_QleT_i _ _
             (c1_Qeq_le ((1#1))
                (((4#1)) * ((1#1) / (4 * inject_Z q)) * inject_Z q)
                (eq_sym Hs)))).
Defined.

(* === 3. pi hex carry fuels: three-tier strict-surplus drivers            *)
(*    (spec v1.0 verbatim carriers: each fuel M_max(n) dominates the BBP   *)
(*     near-integer error factor 32*(4n+4M+5) with strict surplus margins  *)
(*     +0.5960 / +0.6789 / +0.1414 for the zz71032 / zz8 / hcage tiers).   *)

Definition c1_pi_hex_carry_fuel_zz71032 (N_pos : N) : N := (7 * (N_pos + 1) + 9)%N.

Definition c1_pi_hex_carry_fuel_zz8     (N_pos : N) : N := (8 * (N_pos + 1) + 9)%N.

Definition c1_pi_hex_carry_fuel_hcage   (N_pos : N) : N := (10 * (N_pos + 1) + 9)%N.

(* === 4. historical proof bridge over piu_mu_MuBound (spec v1.0           *)
(*    verbatim signature; pure-Set statement faces throughout; the         *)
(*    piu_mu consumption stays proof-only, never on the OCaml run path,    *)
(*    and the produced C1_DiophantinePowerBound witness computes on N).    *)

Definition c1_from_piu_mu_criterion
  (sigma tau : nat) (dval : Z -> Z -> Q) (kappa : Q) (x_seq : N -> Q)
  (Htau : NatLeS 1 tau) (Hkap : QltS 0 kappa)
  (Hp   : forall a b : Z, QleS 0 (dval a b))
  (Hmb  : piu_mu_MuBound sigma tau dval kappa (1 # 2))
  (Hmir : forall (p : Z) (q : nat), NatLeS 1 q ->
            sigT (fun K : N => forall m : N, NleS K m ->
              QleS (dval (Z.of_nat q) ((- p)%Z))
                   (Qabs (inject_Z (Z.of_nat q) * x_seq m - inject_Z p))))
  : C1_DiophantinePowerBound x_seq.
Proof.
  hyp_NatLeS Htau Ht1.
  hyp_QltS Hkap Hkp.
  assert (Hlt2k : (0 < ((2#1)) * kappa)%Q) by lra.
  assert (Hm2k : (((2#1)) * kappa
                  <= inject_Z (Z.succ (Qfloor (((2#1)) * kappa))))%Q).
  { pose proof (Qlt_floor (((2#1)) * kappa)) as Hfl2.
    exact (Qlt_le_weak _ _ Hfl2). }
  assert (Hf1z : ZleS 1 (Z.succ (Qfloor (((2#1)) * kappa)))).
  { pose proof (Qlt_floor (((2#1)) * kappa)) as Hfl2.
    assert (Hapos : (0 < inject_Z (Qfloor (((2#1)) * kappa) + 1))%Q) by lra.
    assert (Hc : (1 <= Z.succ (Qfloor (((2#1)) * kappa)))%Z).
    { destruct (Z.le_gt_cases 1 (Z.succ (Qfloor (((2#1)) * kappa))))
        as [Hc1 | Hc2].
      - exact Hc1.
      - assert (Hfl0 : (Qfloor (((2#1)) * kappa) + 1 <= 0)%Z) by lia.
        destruct (piu_mu_Zle_Qle (Qfloor (((2#1)) * kappa) + 1) 0 Hfl0)
          as [Hfl4].
        change (inject_Z 0%Z) with 0%Q in Hfl4.
        destruct (Qlt_not_le 0 (inject_Z (Qfloor (((2#1)) * kappa) + 1))
                    Hapos Hfl4). }
    apply mkZleS. exact Hc. }
  assert (HleN : (1 <= N.of_nat tau)%N).
  { destruct (N.le_gt_cases 1%N (N.of_nat tau)) as [Hle | Hgt].
    - exact Hle.
    - exfalso.
      apply N.compare_lt_iff in Hgt.
      rewrite N2Nat.inj_compare in Hgt.
      apply Nat.compare_lt_iff in Hgt.
      change (N.to_nat 1%N) with 1%nat in Hgt.
      rewrite Nat2N.id in Hgt. lia. }
  apply (mkC1DPB x_seq (N.of_nat (sigma + tau)) (N.of_nat tau)
                 (mkNleS 1%N (N.of_nat tau) HleN)
                 (Z.succ (Qfloor (((2#1)) * kappa))) 1%Z Hf1z
                 (booleq_refl true)
                 (fun (p0 q0 : Z) => dval q0 (- p0)%Z)).
  - (* c1_dval_nn *)
    intros p q _. exact (Hp q (- p)%Z).
  - (* c1_dval_le *)
    intros p q Hq. hyp_ZleS Hq Hq1.
    assert (Hnn : (0 <= q)%Z) by lia.
    pose proof (Z2Nat.id q Hnn) as Hq2n.
    assert (Hq'1 : (1 <= Z.to_nat q)%nat).
    { destruct (Nat.le_gt_cases 1 (Z.to_nat q)) as [Hle | Hgt];
        [exact Hle | exfalso].
      assert (Hq0n : Z.to_nat q = 0%nat) by lia.
      rewrite Hq0n in Hq2n. cbn [Z.of_nat] in Hq2n. lia. }
    destruct (Hmir p (Z.to_nat q) (mkNatLeS 1 (Z.to_nat q) Hq'1)) as [K HKm].
    rewrite Hq2n in HKm.
    exists K. intros m Hm. specialize (HKm m Hm). exact HKm.
  - (* c1_pow_lb *)
    intros p q Hq. hyp_ZleS Hq Hq1.
    assert (Hle_e : (1 <= Z.of_nat tau)%Z)
      by (pose proof (proj1 (Nat2Z.inj_le 1 tau) Ht1) as Hl;
          cbn [Z.of_nat] in Hl; lia).
    assert (Hqpos : (0 < inject_Z q)%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (HqnnQ : (0 <= inject_Z q)%Q) by (apply Qlt_le_weak; exact Hqpos).
    assert (HnnD : (0 <= Qpower (dval q (- p)%Z) (Z.of_nat tau))%Q).
    { apply (Qpower_0_le (dval q (- p)%Z) (Z.of_nat tau)).
      pose proof (Hp q (- p)%Z) as Hp2. hyp_QleS Hp2 Hp2'. exact Hp2'. }
    assert (HnnQ2 : (0 <= Qpower (inject_Z q) (Z.of_nat (sigma + tau)))%Q)
      by (apply (Qpower_0_le (inject_Z q) (Z.of_nat (sigma + tau)));
            apply Qlt_le_weak; exact Hqpos).
    assert (H2e0 : (0 <= ((2#1)) ^ Z.of_nat tau)%Q)
      by (apply (Qpower_0_le ((2#1)) (Z.of_nat tau));
            unfold Qle; cbn [Qnum Qden]; lia).
    assert (HQ0 : (0 <= Qpower (dval q (- p)%Z) (Z.of_nat tau)
                   * Qpower (inject_Z q) (Z.of_nat (sigma + tau)))%Q)
      by (apply Qmult_le_0_compat; assumption).
    assert (Hnn : (0 <= q)%Z) by lia.
    pose proof (Z2Nat.id q Hnn) as Hq2n.
    assert (Hq'1 : (1 <= Z.to_nat q)%nat).
    { destruct (Nat.le_gt_cases 1 (Z.to_nat q)) as [Hle | Hgt];
        [exact Hle | exfalso].
      assert (Hq0n : Z.to_nat q = 0%nat) by lia.
      rewrite Hq0n in Hq2n. cbn [Z.of_nat] in Hq2n. lia. }
    destruct (piu_mu_pow_ge (inject_Z (Z.succ (Qfloor (((2#1)) * kappa))))
               (((2#1)) * kappa) (Z.of_nat tau) Hlt2k Hm2k Hle_e) as [Hpk].
    destruct (Hmb p (Z.to_nat q) Hq'1) as [Hle].
    rewrite Hq2n in Hle.
    assert (Hle1 : (((1#2)) ^ Z.of_nat tau * ((2#1)) ^ Z.of_nat tau
                    <= (kappa ^ Z.of_nat tau
                        * Qpower (dval q (- p)%Z) (Z.of_nat tau))
                       * Qpower (inject_Z q) (Z.of_nat (sigma + tau))
                       * ((2#1)) ^ Z.of_nat tau)%Q)
      by (apply (Qmult_le_compat_r (((1#2)) ^ Z.of_nat tau)
                  ((kappa ^ Z.of_nat tau * Qpower (dval q (- p)%Z) (Z.of_nat tau))
                   * Qpower (inject_Z q) (Z.of_nat (sigma + tau)))
                  (((2#1)) ^ Z.of_nat tau)); assumption).
    assert (Hr1 : (((1#2)) ^ Z.of_nat tau * ((2#1)) ^ Z.of_nat tau
                   == (1#1))%Q).
    { rewrite <- (Qmult_power (1 # 2) (2 # 1) (Z.of_nat tau)).
      assert (Hh2 : (((1#2)) * ((2#1)) == (1#1))%Q) by ring.
      rewrite Hh2. apply Qpower_1. }
    assert (Hone : (inject_Z (Z.pow 1 (Z.of_N (N.of_nat tau))) == (1#1))%Q)
      by (rewrite nat_N_Z; rewrite Zpower_Qpower by lia;
          change (inject_Z 1%Z) with ((1#1))%Q; apply Qpower_1).
    assert (Hkap2 : (((2#1) * kappa) ^ Z.of_nat tau
                     == ((2#1)) ^ Z.of_nat tau * kappa ^ Z.of_nat tau)%Q)
      by (apply Qmult_power).
    assert (Hreg : ((kappa ^ Z.of_nat tau * Qpower (dval q (- p)%Z) (Z.of_nat tau))
                    * Qpower (inject_Z q) (Z.of_nat (sigma + tau))
                    * ((2#1)) ^ Z.of_nat tau
                    == ((2#1)) ^ Z.of_nat tau * kappa ^ Z.of_nat tau
                       * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                          * Qpower (inject_Z q) (Z.of_nat (sigma + tau))))%Q)
      by ring.
    assert (Hreg2 : (((2#1)) ^ Z.of_nat tau * kappa ^ Z.of_nat tau
                     * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                        * Qpower (inject_Z q) (Z.of_nat (sigma + tau)))
                     == ((2#1) * kappa) ^ Z.of_nat tau
                        * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                           * Qpower (inject_Z q) (Z.of_nat (sigma + tau))))%Q)
      by (rewrite Hkap2; reflexivity).
    assert (Hgoal : (inject_Z (Z.succ (Qfloor (((2#1)) * kappa)))
                     ^ Z.of_nat tau
                     * Qpower (dval q (- p)%Z) (Z.of_nat tau)
                     * Qpower (inject_Z q) (Z.of_nat (sigma + tau))
                     == inject_Z (Z.succ (Qfloor (((2#1)) * kappa)))
                        ^ Z.of_nat tau
                        * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                           * Qpower (inject_Z q) (Z.of_nat (sigma + tau))))%Q)
      by ring.
    assert (Hmul2 : (((2#1) * kappa) ^ Z.of_nat tau
                     * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                        * Qpower (inject_Z q) (Z.of_nat (sigma + tau)))
                     <= inject_Z (Z.succ (Qfloor (((2#1)) * kappa)))
                        ^ Z.of_nat tau
                        * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                           * Qpower (inject_Z q) (Z.of_nat (sigma + tau))))%Q)
      by (apply (Qmult_le_compat_r (((2#1) * kappa) ^ Z.of_nat tau)
                  (inject_Z (Z.succ (Qfloor (((2#1)) * kappa)))
                   ^ Z.of_nat tau)
                  (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                   * Qpower (inject_Z q) (Z.of_nat (sigma + tau))));
            [exact Hpk | exact HQ0]).
    apply c1_piu_qle_bridge. apply piu_mu_QleT_i.
    rewrite Hone.
    rewrite !nat_N_Z. rewrite !Zpower_Qpower by lia.
    rewrite Hgoal.
    apply (Qle_trans _ (((2#1) * kappa) ^ Z.of_nat tau
              * (Qpower (dval q (- p)%Z) (Z.of_nat tau)
                 * Qpower (inject_Z q) (Z.of_nat (sigma + tau))))).
    { apply (Qle_trans _ ((kappa ^ Z.of_nat tau
                 * Qpower (dval q (- p)%Z) (Z.of_nat tau))
                * Qpower (inject_Z q) (Z.of_nat (sigma + tau))
                * ((2#1)) ^ Z.of_nat tau)).
      - apply (Qle_trans _ (((1#2)) ^ Z.of_nat tau * ((2#1)) ^ Z.of_nat tau)).
        + exact (c1_Qeq_le _ _ (eq_sym Hr1)).
        + exact Hle1.
      - rewrite Hreg, Hreg2. apply Qle_refl. }
    exact Hmul2.
Defined.
