(* ===================================================================== *)
(* Module   : u5c_zeta2_sup2                                             *)
(* Mission. Peak-band certificate engine for the Beukers zeta(2) series: *)
(*   the Pascal bridge q_fact N = q_fact r q_fact (N-r) bkC N r and the  *)
(*   exact identity Wt(n,k)((n+1)C(2n+k+1,n+1))^2 = C(n+k,n)(k+1)(k+2)   *)
(*   reduce the pointwise cap Wt(m+1,k) <= (1/10)(1/10)^m to the pure    *)
(*   nat binomial inequality 10^(m+1)(k+1)(k+2)C(m+1+k,m+1) <=           *)
(*   (m+2)^2 C(2m+k+3,m+2)^2; via zb2_sup_Hpw_reduce this gives the      *)
(*   window machine over an explicit nat certificate family, and the     *)
(*   m = 8 band [3,9] closes unconditionally through seven computed      *)
(*   pins bkC 12..18 pick 9 and bkC 22..28 pick 10.                      *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Setoid; S01_BaseRing     *)
(*   (NatLe/Id), S02_CauchyComplete (QltT/QleT'/QeqT), S03_QExp          *)
(*   (q_fact/q_pow), S07_RealSetoidExpLog (Id_eq/eq_Id), BeukersLists    *)
(*   (bkC/Pascal), abl_z2_itg_carrier, u5c_zeta2_gapA, u5c_zeta2_a1_sign,*)
(*   u5c_zeta2_sup (zb2_sup_Wt/P4_lt/qeq_cancel_r/Hpw_reduce).           *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and    *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979), 268-272; elementary     *)
(*   central-binomial entropy bounds C(m,r) >= (m/r)^r.                  *)
(* Constructivity. Every conclusion face is a Set carrier: QeqT/QltT on  *)
(*   Q, QleT' caps, Id-face Z pins, NatLe-face nat pins; band/window     *)
(*   premises are raw nat-order faces as in the landed u5c_zeta2_sup     *)
(*   window interface. Every item closes with Defined (no Qed); zero     *)
(*   axioms, zero classical logic, zero admits; internal Prop arithmetic *)
(*   (lia/nia/ring) is bridged at the boundary via qeq_imp_qeqT,         *)
(*   Qle_to_QleT', Qlt_to_QltT, NatLe_lift and NatLe_drop.               *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                *)
(*   u5c_zeta2_sup2.v, tree root as the load path root.                  *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp S07_RealSetoidExpLog
  BeukersLists.
Require Import abl_z2_itg_carrier.
Require Import u5c_zeta2_gapA u5c_zeta2_a1_sign u5c_zeta2_sup.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 0: factorial positivity and the tenth-power inverse bridge  *)
(* ============================================================ *)

(* q_fact is strictly positive, by induction on the factor ladder. *)
Lemma zb2s2_qfact_pos : forall n : nat, QltT 0 (q_fact n).
Proof.
  intro n. induction n as [| n IH].
  - exact qltT_0_1.
  - cbn [q_fact]. apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + unfold Qlt. cbn [Qnum Qden]. lia.
    + apply QltT_to_Qlt. exact IH.
Defined.

(* (1/10) * (1/10)^m * 10^(m+1) == 1: the cap-constant power inverse. *)
Lemma zb2s2_tenth_inv : forall m : nat,
  QeqT ((1 # 10) * q_pow (1 # 10) m * (Z.of_nat (10 ^ Datatypes.S m) # 1)) 1%Q.
Proof.
  intro m. apply qeq_imp_qeqT. induction m as [| m IH].
  - cbn [q_pow Nat.pow]. unfold Qeq, Qmult. cbn [Qnum Qden Qmult Pos.mul]. lia.
  - assert (EP : (Z.of_nat (10 ^ Datatypes.S (Datatypes.S m)) # 1)
              == (Z.of_nat 10 # 1) * (Z.of_nat (10 ^ Datatypes.S m) # 1)).
    { replace (10 ^ Datatypes.S (Datatypes.S m))%nat
        with (10 * 10 ^ Datatypes.S m)%nat by (cbn [Nat.pow]; lia).
      unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. rewrite Nat2Z.inj_mul. lia. }
    assert (E10 : (1 # 10) * (Z.of_nat 10 # 1) == 1%Q).
    { unfold Qeq, Qmult. cbn [Qnum Qden Qmult Pos.mul]. lia. }
    assert (ER : (1 # 10) * q_pow (1 # 10) (Datatypes.S m)
                 * (Z.of_nat (10 ^ Datatypes.S (Datatypes.S m)) # 1)
              == ((1 # 10) * q_pow (1 # 10) m * (Z.of_nat (10 ^ Datatypes.S m) # 1))
                 * ((1 # 10) * (Z.of_nat 10 # 1))).
    { cbn [q_pow]. rewrite EP. ring. }
    rewrite ER, IH, E10. reflexivity.
Defined.

(* ============================================================ *)
(* Section 1: Pascal bridge N! = C(N,r) r! (N-r)! in q_fact form       *)
(* ============================================================ *)

Lemma zb2s2_qfact_bkC_bridge : forall N r : nat,
  NatLe r N ->
  QeqT (q_fact N) (q_fact r * q_fact (N - r) * (Z.of_nat (bkC N r) # 1)%Q).
Proof.
  intro N. induction N as [| N IH]; intros r Hr.
  - apply NatLe_drop in Hr. assert (Hr0 : r = 0%nat) by lia. subst r.
    apply qeq_imp_qeqT. unfold Qeq.
    cbn [Nat.sub q_fact bkC Qmult Pos.mul Qnum Qden]. lia.
  - destruct r as [| r'].
    + apply qeq_imp_qeqT.
      assert (EC : (Z.of_nat 1 # 1)%Q == 1%Q) by reflexivity.
      cbn [Nat.sub bkC q_fact]. rewrite EC. ring.
    + apply NatLe_drop in Hr.
      destruct (Nat.eq_dec r' N) as [Heq | Hne].
      * subst r'.
        apply qeq_imp_qeqT.
        assert (EC : (Z.of_nat 1 # 1)%Q == 1%Q) by reflexivity.
        assert (HD : bkC (Datatypes.S N) (Datatypes.S N) = 1%nat)
          by (apply (RealSetoid.Id_eq _ _ (bkC_diag (Datatypes.S N)))).
        rewrite HD.
        replace (Datatypes.S N - Datatypes.S N)%nat with 0%nat by lia.
        cbn [Nat.sub q_fact]. rewrite EC. ring.
      * assert (Hr1 : (r' <= N)%nat) by lia.
        assert (Hr2 : (Datatypes.S r' <= N)%nat) by lia.
        pose proof (bkC_pascal_shift N (Datatypes.S r')) as HP.
        cbv iota in HP.
        pose proof (qeqT_imp_qeq _ _ (IH r' (NatLe_lift _ _ Hr1))) as IH1.
        pose proof (qeqT_imp_qeq _ _ (IH (Datatypes.S r') (NatLe_lift _ _ Hr2)))
          as IH2.
        apply qeq_imp_qeqT.
        assert (Eq1 : q_fact (N - r')
                   == (Z.of_nat (N - r') # 1) * q_fact (N - Datatypes.S r')).
        { assert (Eq0 : (N - r')%nat = Datatypes.S (N - Datatypes.S r')) by lia.
          rewrite Eq0. reflexivity. }
        assert (KEY : q_fact (Datatypes.S r') * q_fact (N - r')
                      * (Z.of_nat (bkC N (Datatypes.S r')) # 1)
                   == (Z.of_nat (N - r') # 1) * q_fact N).
        { rewrite Eq1.
          assert (K1 : q_fact (Datatypes.S r')
                       * ((Z.of_nat (N - r') # 1) * q_fact (N - Datatypes.S r'))
                       * (Z.of_nat (bkC N (Datatypes.S r')) # 1)
                    == (Z.of_nat (N - r') # 1)
                       * (q_fact (Datatypes.S r') * q_fact (N - Datatypes.S r')
                          * (Z.of_nat (bkC N (Datatypes.S r')) # 1))) by ring.
          rewrite K1, IH2. reflexivity. }
        assert (Eplus : (Z.of_nat (bkC N r' + bkC N (Datatypes.S r')) # 1)
                     == (Z.of_nat (bkC N r') # 1)
                        + (Z.of_nat (bkC N (Datatypes.S r')) # 1)).
        { unfold Qeq, Qplus. cbn [Qnum Qden Qmult]. rewrite Nat2Z.inj_add. lia. }
        rewrite <- (RealSetoid.Id_eq _ _ HP). rewrite Eplus.
        replace (Datatypes.S N - Datatypes.S r')%nat with (N - r')%nat by lia.
        cbn [q_fact].
        assert (Hs : q_fact (Datatypes.S r')
                  == (Z.of_nat (Datatypes.S r') # 1) * q_fact r') by reflexivity.
        assert (RW : (Z.of_nat (Datatypes.S r') # 1) * q_fact r' * q_fact (N - r')
                     * ((Z.of_nat (bkC N r') # 1) + (Z.of_nat (bkC N (Datatypes.S r')) # 1))
                  == (Z.of_nat (Datatypes.S r') # 1)
                     * (q_fact r' * q_fact (N - r') * (Z.of_nat (bkC N r') # 1))
                     + (Z.of_nat (N - r') # 1)
                       * (q_fact (Datatypes.S r') * q_fact (N - Datatypes.S r')
                          * (Z.of_nat (bkC N (Datatypes.S r')) # 1))).
        { rewrite Eq1, Hs. ring. }
        rewrite RW, <- IH1, <- IH2.
        rewrite <- Qmult_plus_distr_l.
        assert (EF : (Z.of_nat (Datatypes.S r') # 1) + (Z.of_nat (N - r') # 1)
                  == (Z.of_nat (Datatypes.S N) # 1)).
        { unfold Qeq, Qplus. cbn [Qnum Qden Qmult]. lia. }
        rewrite EF. reflexivity.
Defined.

(* ============================================================ *)
(* Section 2: exact identity                                           *)
(*   Wt(n,k) * ((n+1) C(2n+k+1,n+1))^2 = C(n+k,n) (k+1) (k+2)          *)
(* ============================================================ *)

Theorem zb2s2_Wt_binom_eq : forall n k : nat,
  QeqT (zb2_sup_Wt n k
        * ((Z.of_nat (Datatypes.S n) # 1) * (Z.of_nat (Datatypes.S n) # 1)
           * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1)
           * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1)))
       ((Z.of_nat (bkC (n + k) n) # 1)
        * (Z.of_nat (Datatypes.S k) # 1) * (Z.of_nat (k + 2) # 1)).
Proof.
  intros n k.
  assert (Hband0 : NatLe (Datatypes.S n) (n + k + n + 1)) by (apply NatLe_lift; lia).
  pose proof (zb2s2_qfact_bkC_bridge (n + k + n + 1) (Datatypes.S n) Hband0) as HB0T.
  pose proof (qeqT_imp_qeq _ _ HB0T) as HB0.
  replace (n + k + n + 1 - Datatypes.S n)%nat with (n + k)%nat in HB0 by lia.
  assert (HBq : q_fact (Datatypes.S n)
             == (Z.of_nat (Datatypes.S n) # 1) * q_fact n) by reflexivity.
  rewrite HBq in HB0.
  assert (EB : (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1)
            == (Z.of_nat (Datatypes.S n) # 1)
               * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1)).
  { unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. rewrite Nat2Z.inj_mul. lia. }
  assert (HB0' : q_fact (n + k + n + 1)
              == q_fact (n + k) * q_fact n
                 * (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1)).
  { rewrite EB, HB0. ring. }
  assert (Hbnat : (1 <= bkC (n + k + n + 1) (Datatypes.S n))%nat).
  { apply NatLe_drop. apply bkC_pos. apply NatLe_lift. lia. }
  assert (HXpT : QltT 0 ((Z.of_nat (Datatypes.S n) # 1)
                   * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q).
  { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. apply zb2_ga_natpos_lt. lia.
    - apply QltT_to_Qlt. apply zb2_ga_natpos_lt. exact Hbnat. }
  assert (HXn : ~ (((Z.of_nat (Datatypes.S n) # 1)
                 * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q == 0)).
  { intro H0. pose proof (QltT_to_Qlt _ _ HXpT) as HP. rewrite H0 in HP.
    exact (Qlt_irrefl 0 HP). }
  assert (HApT : QltT 0 (Z.of_nat
                   (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1)%Q).
  { pose proof (QltT_to_Qlt _ _ HXpT) as HP. rewrite <- EB in HP.
    apply Qlt_to_QltT. exact HP. }
  assert (HAn : ~ (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1
                   == 0)).
  { intro H0. pose proof (QltT_to_Qlt _ _ HApT) as HP. rewrite H0 in HP.
    exact (Qlt_irrefl 0 HP). }
  assert (HBf : (q_fact (n + k) * q_fact n / q_fact (n + k + n + 1))%Q
             == (/ (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q).
  { unfold Qdiv.
    apply qeqT_imp_qeq.
    apply (zb2_sup_qeq_cancel_r _ _ _ HApT).
    apply qeq_imp_qeqT.
    transitivity (1%Q).
    - assert (HA2pT : QltT 0 (q_fact (n + k) * q_fact n)%Q).
      { apply Qlt_to_QltT. apply Qmult_lt_0_compat;
          apply QltT_to_Qlt; apply zb2s2_qfact_pos. }
      assert (HA3pT : QltT 0 (q_fact (n + k) * q_fact n
                        * (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q).
      { apply Qlt_to_QltT. apply Qmult_lt_0_compat.
        - apply QltT_to_Qlt. exact HA2pT.
        - apply QltT_to_Qlt. exact HApT. }
      assert (E1 : q_fact (n + k) * q_fact n
                   * / q_fact (n + k + n + 1)
                   * (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1)
                == (q_fact (n + k) * q_fact n
                    * (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1))
                   * / (q_fact (n + k) * q_fact n
                        * (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1))).
      { rewrite HB0'. ring. }
      rewrite E1. apply Qmult_inv_r.
      intro H0. pose proof (QltT_to_Qlt _ _ HA3pT) as HP. rewrite H0 in HP.
      exact (Qlt_irrefl 0 HP).
    - assert (E2 : (/ (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1)
                   * (Z.of_nat (Datatypes.S n * bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q
                == 1%Q).
      { rewrite Qmult_comm. apply Qmult_inv_r. exact HAn. }
      symmetry. exact E2. }
  assert (HY : (/ ((Z.of_nat (Datatypes.S n) # 1)
                * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q
             * ((Z.of_nat (Datatypes.S n) # 1)
                * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q) == 1%Q).
  { rewrite Qmult_comm. apply Qmult_inv_r. exact HXn. }
  apply qeq_imp_qeqT. unfold zb2_sup_Wt, zb2_term.
  rewrite HBf. rewrite EB.
  transitivity ((Z.of_nat (bkC (n + k) n) # 1) * (Z.of_nat (Datatypes.S k) # 1)
                * (Z.of_nat (k + 2) # 1)
                * ((/ ((Z.of_nat (Datatypes.S n) # 1)
                       * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q
                    * ((Z.of_nat (Datatypes.S n) # 1)
                       * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q)
                   * (/ ((Z.of_nat (Datatypes.S n) # 1)
                         * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q
                      * ((Z.of_nat (Datatypes.S n) # 1)
                         * (Z.of_nat (bkC (n + k + n + 1) (Datatypes.S n)) # 1))%Q))).
  { ring. }
  rewrite HY. ring.
Defined.

(* ============================================================ *)
(* Section 3: band certificate machine: a nat binomial certificate     *)
(* yields the pointwise cap Wt(m+1,k) <= (1/10) (1/10)^m               *)
(* ============================================================ *)

Theorem zb2s2_band_cert : forall m k : nat,
  ((10 ^ Datatypes.S m) * (k + 1) * (k + 2) * bkC (Datatypes.S m + k) (Datatypes.S m)
   <= (Datatypes.S m + 1) * (Datatypes.S m + 1)
      * bkC (Datatypes.S m + k + Datatypes.S m + 1) (Datatypes.S (Datatypes.S m))
      * bkC (Datatypes.S m + k + Datatypes.S m + 1) (Datatypes.S (Datatypes.S m)))%nat ->
  QleT' (zb2_sup_Wt (Datatypes.S m) k) ((1 # 10) * q_pow (1 # 10) m).
Proof.
  intros m k Hcert.
  pose proof (zb2s2_Wt_binom_eq (Datatypes.S m) k) as Hbin.
  pose proof (qeqT_imp_qeq _ _ Hbin) as HbinQ.
  apply Qle_to_QleT'.
  assert (Hbnat : (1 <= bkC (Datatypes.S m + k + Datatypes.S m + 1)
                        (Datatypes.S (Datatypes.S m)))%nat).
  { apply NatLe_drop. apply bkC_pos. apply NatLe_lift. lia. }
  assert (HCpos : 0 < (((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                        * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                        * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                        (Datatypes.S (Datatypes.S m))) # 1)
                        * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                        (Datatypes.S (Datatypes.S m))) # 1))
                       * (Z.of_nat (10 ^ Datatypes.S m) # 1))%Q).
  { apply Qmult_lt_0_compat.
    - apply QltT_to_Qlt. apply zb2_sup_P4_lt.
      + apply zb2_ia_natpos_lt. lia.
      + apply zb2_ia_natpos_lt. lia.
      + apply zb2_ia_natpos_lt. exact Hbnat.
      + apply zb2_ia_natpos_lt. exact Hbnat.
    - apply QltT_to_Qlt. apply zb2_ga_natpos_lt.
      assert (Hnz : (10 ^ Datatypes.S m <> 0)%nat) by (apply Nat.pow_nonzero; lia).
      lia. }
  apply (zb2_ia_cancel_rP _ _ _ HCpos).
  assert (E1 : zb2_sup_Wt (Datatypes.S m) k
               * ((((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                    * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                    * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                    (Datatypes.S (Datatypes.S m))) # 1)
                    * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                    (Datatypes.S (Datatypes.S m))) # 1))
                   * (Z.of_nat (10 ^ Datatypes.S m) # 1)))
            == (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
               * (Z.of_nat (Datatypes.S k) # 1) * (Z.of_nat (k + 2) # 1)
               * (Z.of_nat (10 ^ Datatypes.S m) # 1)).
  { transitivity ((zb2_sup_Wt (Datatypes.S m) k
                    * ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                       * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                       * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                       (Datatypes.S (Datatypes.S m))) # 1)
                       * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                        (Datatypes.S (Datatypes.S m))) # 1))%Q)
                  * (Z.of_nat (10 ^ Datatypes.S m) # 1)).
    - ring.
    - rewrite HbinQ. reflexivity. }
  assert (E2 : (1 # 10) * q_pow (1 # 10) m
               * ((((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                    * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                    * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                    (Datatypes.S (Datatypes.S m))) # 1)
                    * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                    (Datatypes.S (Datatypes.S m))) # 1))
                   * (Z.of_nat (10 ^ Datatypes.S m) # 1)))
            == ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                (Datatypes.S (Datatypes.S m))) # 1)
                * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                 (Datatypes.S (Datatypes.S m))) # 1))).
  { transitivity (((1 # 10) * q_pow (1 # 10) m * (Z.of_nat (10 ^ Datatypes.S m) # 1))
                  * ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                     * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                     * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                     (Datatypes.S (Datatypes.S m))) # 1)
                     * (Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                      (Datatypes.S (Datatypes.S m))) # 1))).
    - ring.
    - pose proof (qeqT_imp_qeq _ _ (zb2s2_tenth_inv m)) as HT. rewrite HT. ring. }
  rewrite E1, E2.
  unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
  assert (Hz : (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m))
                * Z.of_nat (Datatypes.S k) * Z.of_nat (k + 2)
                * Z.of_nat (10 ^ Datatypes.S m)
             <= Z.of_nat (Datatypes.S m + 1) * Z.of_nat (Datatypes.S m + 1)
                * Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                (Datatypes.S (Datatypes.S m)))
                * Z.of_nat (bkC (Datatypes.S m + k + Datatypes.S m + 1)
                                (Datatypes.S (Datatypes.S m))))%Z).
  { rewrite <- !Nat2Z.inj_mul. apply (proj1 (Nat2Z.inj_le _ _)). nia. }
  nia.
Defined.

(* ============================================================ *)
(* Section 4: window machine: a nat certificate family over the band   *)
(* [k0, m+1] gives the full-window pointwise cap via Hpw_reduce        *)
(* ============================================================ *)

Theorem zb2s2_Hpw_window : forall m k0 : nat, (8 <= m)%nat ->
  (2 * k0 + 2 <= Datatypes.S m)%nat ->
  (forall k : nat, (k0 <= k <= Datatypes.S m)%nat ->
     ((10 ^ Datatypes.S m) * (k + 1) * (k + 2) * bkC (Datatypes.S m + k) (Datatypes.S m)
      <= (Datatypes.S m + 1) * (Datatypes.S m + 1)
         * bkC (Datatypes.S m + k + Datatypes.S m + 1) (Datatypes.S (Datatypes.S m))
         * bkC (Datatypes.S m + k + Datatypes.S m + 1) (Datatypes.S (Datatypes.S m)))%nat) ->
  forall j : nat,
     QleT' (zb2_sup_Wt (Datatypes.S m) j) ((1 # 10) * q_pow (1 # 10) m).
Proof.
  intros m k0 Hm Hk0 Hband j.
  apply (zb2_sup_Hpw_reduce m k0 Hm Hk0).
  intros k Hk. apply zb2s2_band_cert. apply Hband. exact Hk.
Defined.

(* ============================================================ *)
(* Section 5: the m = 8 band [3,9] closes unconditionally:             *)
(* computed pins bkC 12..18 pick 9 and bkC 22..28 pick 10              *)
(* ============================================================ *)

Lemma zb2s2_bkCZ_12_9 : Id (Z.of_nat (bkC 12 9)) 220%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 12 9 (NatLe_lift 9 12 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_13_9 : Id (Z.of_nat (bkC 13 9)) 715%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 13 9 (NatLe_lift 9 13 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_14_9 : Id (Z.of_nat (bkC 14 9)) 2002%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 14 9 (NatLe_lift 9 14 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_15_9 : Id (Z.of_nat (bkC 15 9)) 5005%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 15 9 (NatLe_lift 9 15 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_16_9 : Id (Z.of_nat (bkC 16 9)) 11440%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 16 9 (NatLe_lift 9 16 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_17_9 : Id (Z.of_nat (bkC 17 9)) 24310%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 17 9 (NatLe_lift 9 17 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_18_9 : Id (Z.of_nat (bkC 18 9)) 48620%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 18 9 (NatLe_lift 9 18 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_22_10 : Id (Z.of_nat (bkC 22 10)) 646646%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 22 10 (NatLe_lift 10 22 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_23_10 : Id (Z.of_nat (bkC 23 10)) 1144066%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 23 10 (NatLe_lift 10 23 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_24_10 : Id (Z.of_nat (bkC 24 10)) 1961256%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 24 10 (NatLe_lift 10 24 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_25_10 : Id (Z.of_nat (bkC 25 10)) 3268760%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 25 10 (NatLe_lift 10 25 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_26_10 : Id (Z.of_nat (bkC 26 10)) 5311735%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 26 10 (NatLe_lift 10 26 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_27_10 : Id (Z.of_nat (bkC 27 10)) 8436285%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 27 10 (NatLe_lift 10 27 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.
Lemma zb2s2_bkCZ_28_10 : Id (Z.of_nat (bkC 28 10)) 13123110%Z.
Proof.
  apply RealSetoid.eq_Id.
  pose proof (zb2s2_qfact_bkC_bridge 28 10 (NatLe_lift 10 28 (ltac:(lia)))) as HT.
  pose proof (qeqT_imp_qeq _ _ HT) as HP.
  cbn [Nat.sub q_fact] in HP.
  unfold Qeq in HP. cbn [Qnum Qden Qmult Pos.mul] in HP.
  lia.
Defined.

Lemma zb2s2_cert_m8_k3 : NatLe ((10 ^ 9 * 4 * 5 * bkC 12 9)%nat)
                               ((10 * 10 * bkC 22 10 * bkC 22 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_12_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_22_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.
Lemma zb2s2_cert_m8_k4 : NatLe ((10 ^ 9 * 5 * 6 * bkC 13 9)%nat)
                               ((10 * 10 * bkC 23 10 * bkC 23 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_13_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_23_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.
Lemma zb2s2_cert_m8_k5 : NatLe ((10 ^ 9 * 6 * 7 * bkC 14 9)%nat)
                               ((10 * 10 * bkC 24 10 * bkC 24 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_14_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_24_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.
Lemma zb2s2_cert_m8_k6 : NatLe ((10 ^ 9 * 7 * 8 * bkC 15 9)%nat)
                               ((10 * 10 * bkC 25 10 * bkC 25 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_15_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_25_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.
Lemma zb2s2_cert_m8_k7 : NatLe ((10 ^ 9 * 8 * 9 * bkC 16 9)%nat)
                               ((10 * 10 * bkC 26 10 * bkC 26 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_16_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_26_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.
Lemma zb2s2_cert_m8_k8 : NatLe ((10 ^ 9 * 9 * 10 * bkC 17 9)%nat)
                               ((10 * 10 * bkC 27 10 * bkC 27 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_17_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_27_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.
Lemma zb2s2_cert_m8_k9 : NatLe ((10 ^ 9 * 10 * 11 * bkC 18 9)%nat)
                               ((10 * 10 * bkC 28 10 * bkC 28 10)%nat).
Proof.
  unfold NatLe. apply RealSetoid.eq_Id.
  apply (proj2 (Nat.leb_le _ _)).
  apply (proj2 (Nat2Z.inj_le _ _)).
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow.
  rewrite (RealSetoid.Id_eq _ _ zb2s2_bkCZ_18_9),
          !(RealSetoid.Id_eq _ _ zb2s2_bkCZ_28_10).
  cbn [Z.pow Z.of_nat]. lia.
Defined.

(* The m = 8 band family: the seven in-band cases consume the computed *)
(* NatLe pins; the out-of-band cases collapse on the band membership.  *)
Theorem zb2s2_Hpw_window_m8 : forall j : nat,
  QleT' (zb2_sup_Wt 9 j) ((1 # 10) * q_pow (1 # 10) 8).
Proof.
  apply (zb2s2_Hpw_window 8 3).
  - lia.
  - lia.
  - intros k Hk.
    destruct k as [|[|[|[|[|[|[|[|[|[|kR]]]]]]]]]]; try lia.
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k3).
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k4).
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k5).
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k6).
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k7).
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k8).
    + exact (NatLe_drop _ _ zb2s2_cert_m8_k9).
Defined.

(* ============================================================ *)
(* Section 6: assumption audit                                         *)
(* ============================================================ *)

Print Assumptions zb2s2_qfact_pos.
Print Assumptions zb2s2_tenth_inv.
Print Assumptions zb2s2_qfact_bkC_bridge.
Print Assumptions zb2s2_Wt_binom_eq.
Print Assumptions zb2s2_band_cert.
Print Assumptions zb2s2_Hpw_window.
Print Assumptions zb2s2_Hpw_window_m8.
Print Assumptions zb2s2_bkCZ_12_9.
Print Assumptions zb2s2_bkCZ_13_9.
Print Assumptions zb2s2_bkCZ_14_9.
Print Assumptions zb2s2_bkCZ_15_9.
Print Assumptions zb2s2_bkCZ_16_9.
Print Assumptions zb2s2_bkCZ_17_9.
Print Assumptions zb2s2_bkCZ_18_9.
Print Assumptions zb2s2_bkCZ_22_10.
Print Assumptions zb2s2_bkCZ_23_10.
Print Assumptions zb2s2_bkCZ_24_10.
Print Assumptions zb2s2_bkCZ_25_10.
Print Assumptions zb2s2_bkCZ_26_10.
Print Assumptions zb2s2_bkCZ_27_10.
Print Assumptions zb2s2_bkCZ_28_10.
Print Assumptions zb2s2_cert_m8_k3.
Print Assumptions zb2s2_cert_m8_k4.
Print Assumptions zb2s2_cert_m8_k5.
Print Assumptions zb2s2_cert_m8_k6.
Print Assumptions zb2s2_cert_m8_k7.
Print Assumptions zb2s2_cert_m8_k8.
Print Assumptions zb2s2_cert_m8_k9.
