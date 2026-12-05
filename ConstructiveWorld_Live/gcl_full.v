(* ========================================================================= *)
(* Module   : gcl_full                                                       *)
(* Mission.  Full supply assembly for the symmetrized Beukers integral       *)
(*           family on the window m in [3,8]: gcl_supply_sym_weld3_full      *)
(*           inhabits the denominator certificate gcl_supply_sym m m with    *)
(*           every weld3 premise discharged.  Chain: filter monotonicity     *)
(*           gives Isum^sym <= D_0 (fourth limb); the Hausdorff moment       *)
(*           u(m,r) = B(m+1+r,m+1) obeys u(m,k) <= (2/3)^k u(m,0) for        *)
(*           k <= m+3, so D_0 <= u(m,0)^2 (9/5)^(m+2); the binomial          *)
(*           partial-sum bound closes D_0; a computed monomial pin gives    *)
(*           u(m,0)^2 (9/5)^(m+2) <= (1/4)(1/12)^m on [3,8].  The Hanson    *)
(*           entropy premise is removed inside the window by gcl_hanson_win; *)
(*           at m = 9 the pin still holds, at m = 10 it fails, so the        *)
(*           window is entropy-limited.                                      *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Setoid/Extraction; S01       *)
(*           BaseRing (NatLe), S02_CauchyComplete (QeqT/QleT'/QltT),         *)
(*           S03_QExp (q_pow), S07_RealSetoidExpLog (Id_eq), BeukersLists    *)
(*           (bkC), HansonLcm (hl_le_t), gcl_isumsym, gcl_cert, gcl_famsym,  *)
(*           gcl_coefficient, gcl_hent.                                      *)
(* References. Beukers, Bull. LMS 11 (1979); Rhin-Viola, Acta Arith. 77      *)
(*           (1996); Hanson, Amer. Math. Monthly 79 (1972).                  *)
(* Constructivity. Statement faces are Set-carried decidable forms           *)
(*           (QeqT/QleT'/QltT/hl_le_t; the value face gcl_supply_sym is      *)
(*           sigT over Q with Id-shaped witnesses).  Two pure-Prop nat       *)
(*           bridge faces (bkC_zero_r, bkC_sym) are nat rewrite rules in     *)
(*           the gcl_pascal1 library style; Prop-side Q reasoning lives      *)
(*           only inside proof bodies, never in the extraction unit; every   *)
(*           result ends Defined; vm_compute stays on the [3,8] pin.         *)
(* Build.    rocq c -native-compiler no -q -Q <tree root> "" gcl_full.v      *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists
              S07_RealSetoidExpLog HansonLcm.
Require Import gcl_isumsym gcl_cert gcl_famsym gcl_coefficient gcl_hent.
Require Import Arch_UpReq_10.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 0.  Small pieces: bridges and nat rewrite rules.      *)
(* ============================================================ *)

Lemma oneQ_T : QeqT (Z.of_nat 1 # 1) 1.
Proof. apply qeq_imp_qeqT. reflexivity. Defined.

(* The j-sum is monotone in the summand (pointwise, bounded index). *)
Lemma gcl_jsum_mono : forall (f g : nat -> Q) (n : nat),
  (forall j : nat, hl_le_t j n -> QleT' (f j) (g j)) ->
  QleT' (gcl_jsum f n) (gcl_jsum g n).
Proof.
  intros f g n. induction n as [| n IH]; intros H.
  - exact (H 0%nat (hl_le_to_le_t 0%nat 0%nat (Nat.le_refl 0%nat))).
  - apply (qleT'_plus_compat (gcl_jsum f n) (gcl_jsum g n)
             (f (Datatypes.S n)) (g (Datatypes.S n))).
    + apply IH. intros j Hj. apply H.
      apply hl_le_to_le_t. pose proof (hl_le_t_to_le j n Hj). lia.
    + apply H. apply hl_le_to_le_t. lia.
Defined.

(* Subtracting a nonnegative quantity does not increase. *)
Lemma gcl_sub_ge0_le : forall A B : Q, QleT' 0 B -> QleT' (A - B) A.
Proof.
  intros A B HB. apply Qle_to_QleT'.
  apply (Qle_trans (A - B) (A + Qopp B) A).
  - unfold Qminus. apply Qle_refl.
  - apply (Qle_trans (A + Qopp B) (A + 0) A).
    + apply (Qplus_le_compat A A (Qopp B) 0).
      * apply Qle_refl.
      * apply (Qle_trans (Qopp B) (Qopp 0) 0).
        -- apply Qopp_le_compat. apply QleT'_to_Qle. exact HB.
        -- apply Qle_refl.
    + exact (QleT'_to_Qle _ _ (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ (Qplus_0_r A)))).
Defined.

(* Left reshaping across a decidable equality face. *)
Lemma gcl_qle_wd_l : forall x y z : Q, QeqT x y -> QleT' y z -> QleT' x z.
Proof.
  intros x y z H Hq. exact (qleT'_trans x y z (qeq_imp_qle x y H) Hq).
Defined.

(* Product of powers: x^k * y^k == (x*y)^k. *)
Lemma gcl_qpow_mul2_T : forall (k : nat) (x y : Q),
  QeqT (q_pow x k * q_pow y k) (q_pow (x * y) k).
Proof.
  intro k. induction k as [| k IH]; intros x y.
  - apply qeq_imp_qeqT. cbn [q_pow]. ring.
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ x k)),
            (qeqT_imp_qeq _ _ (q_pow_succ y k)),
            (qeqT_imp_qeq _ _ (q_pow_succ (x * y) k)).
    rewrite <- (qeqT_imp_qeq _ _ (IH x y)). ring.
Defined.

(* Pure-Prop nat rewrite rules (library style of gcl_pascal1). *)
Lemma bkC_zero_r : forall n : nat, bkC n 0%nat = 1%nat.
Proof. intro n. destruct n as [| n']; reflexivity. Defined.

Lemma bkC_sym : forall n k : nat, (k <= n)%nat -> bkC n k = bkC n (n - k)%nat.
Proof.
  intro n. induction n as [| n IH]; intros k Hk.
  - destruct k as [| k'].
    + reflexivity.
    + lia.
  - destruct k as [| k'].
    + replace (Datatypes.S n - 0)%nat with (Datatypes.S n)%nat by lia.
      rewrite (RealSetoid.Id_eq _ _ (bkC_diag (Datatypes.S n))). reflexivity.
    + assert (Hk' : (k' <= n)%nat) by lia.
      rewrite gcl_pascal1.
      destruct (Nat.eq_dec k' n) as [Heq | Hne].
      * subst k'.
        rewrite (RealSetoid.Id_eq _ _
                   (bkC_out n (Datatypes.S n)
                      (NatLe_lift (Datatypes.S n) (Datatypes.S n)
                        (Nat.le_refl (Datatypes.S n))))).
        rewrite (RealSetoid.Id_eq _ _ (bkC_diag n)).
        replace (Datatypes.S n - Datatypes.S n)%nat with 0%nat by lia.
        reflexivity.
      * assert (Hlt : (Datatypes.S k' <= n)%nat) by lia.
        assert (E1 : bkC n k' = bkC n (n - k')%nat) by (apply IH; lia).
        assert (E2 : bkC n (Datatypes.S k') = bkC n (n - Datatypes.S k')%nat)
          by (apply IH; lia).
        rewrite E1, E2.
        replace (Datatypes.S n - Datatypes.S k')%nat
          with (Datatypes.S (n - Datatypes.S k'))%nat by lia.
        rewrite gcl_pascal1.
        replace (Datatypes.S (n - Datatypes.S k'))%nat with (n - k')%nat by lia.
        rewrite <- E1.
        lia.
Defined.

(* Literal positivity pins. *)
Lemma twothirds_pos : QltT 0 (2#3)%Q.
Proof. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia. Defined.

Lemma natQ_lt_T : forall x : nat, hl_le_t 1 x -> QltT 0 (Z.of_nat x # 1).
Proof.
  intros x H. pose proof (hl_le_t_to_le 1 x H) as Hle.
  apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

(* Right cancellation by a strictly positive factor, Set-faced statement. *)
Lemma qleT_cancel_r : forall a x y : Q,
  QltT 0 a -> QleT' (a * x) (a * y) -> QleT' x y.
Proof.
  intros a x y Ha H.
  destruct (Qlt_le_dec x y) as [Hxy | Hyx].
  - exact (Qle_to_QleT' _ _ (Qlt_le_weak _ _ Hxy)).
  - destruct (Qeq_dec x y) as [Heq | Hne].
    + exact (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ Heq)).
    + exfalso.
      assert (Hlt : (y < x)%Q).
      { destruct (Qlt_le_dec y x) as [Hlt2 | Hle2].
        - exact Hlt2.
        - exfalso. apply Hne. apply Qle_antisym; [exact Hle2 | exact Hyx]. }
      pose proof (Qmult_lt_compat_r y x a (QltT_to_Qlt _ _ Ha) Hlt) as H3.
      pose proof (proj1 (Qle_comp (a * x) (x * a) (Qmult_comm a x)
                                  (a * y) (y * a) (Qmult_comm a y))
                        (QleT'_to_Qle _ _ H)) as H4.
      exact (Qlt_not_le (y * a) (x * a) H3 H4).
Defined.

(* ============================================================ *)
(* Section 1.  Fourth-limb half: the monotone filter chain       *)
(* altsum f (S n) <= altsum f 0 (Pascal plus shifted filtering). *)
(* ============================================================ *)

Lemma gcl_altsum_0 : forall f : nat -> Q, QeqT (gcl_altsum f 0%nat) (f 0%nat).
Proof.
  intro f. apply qeq_imp_qeqT. unfold gcl_altsum. cbn [gcl_jsum gcl_sgn bkC].
  rewrite (qeqT_imp_qeq _ _ oneQ_T). ring.
Defined.

Lemma gcl_altsum_shift_ge0 : forall (n : nat) (f : nat -> Q),
  (forall i j : nat, QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum (fun j : nat => f (Datatypes.S j)) n).
Proof.
  intros n f HCM. apply gcl_altsum_cm. intros i j Hij.
  exact (gcl_qle_wd (gcl_dfa i f (Datatypes.S j))
           (gcl_dfa i (fun k : nat => f (Datatypes.S k)) j) 0%Q
           (mixd_qeqT_sym _ _ (gcl_dfa_shiftfun i f j))
           (HCM i (Datatypes.S j))).
Defined.

Lemma gcl_altsum_dec : forall (n : nat) (f : nat -> Q),
  (forall i j : nat, QleT' 0 (gcl_dfa i f j)) ->
  QleT' (gcl_altsum f (Datatypes.S n)) (gcl_altsum f 0%nat).
Proof.
  intro n. induction n as [| n IH]; intros f HCM.
  - apply (gcl_qle_wd_l (gcl_altsum f (Datatypes.S 0%nat))
             (gcl_altsum f 0%nat - gcl_altsum (fun j : nat => f (Datatypes.S j)) 0%nat)
             (gcl_altsum f 0%nat)).
    + exact (gcl_altsum_pascal 0%nat f).
    + exact (gcl_sub_ge0_le (gcl_altsum f 0%nat)
               (gcl_altsum (fun j : nat => f (Datatypes.S j)) 0%nat)
               (gcl_altsum_shift_ge0 0%nat f HCM)).
  - apply (qleT'_trans (gcl_altsum f (Datatypes.S (Datatypes.S n)))
             (gcl_altsum f (Datatypes.S n)) (gcl_altsum f 0%nat)).
    + apply (gcl_qle_wd_l (gcl_altsum f (Datatypes.S (Datatypes.S n)))
               (gcl_altsum f (Datatypes.S n)
                - gcl_altsum (fun j : nat => f (Datatypes.S j)) (Datatypes.S n))
               (gcl_altsum f (Datatypes.S n))).
      * exact (gcl_altsum_pascal (Datatypes.S n) f).
      * exact (gcl_sub_ge0_le _
                 (gcl_altsum (fun j : nat => f (Datatypes.S j)) (Datatypes.S n))
                 (gcl_altsum_shift_ge0 (Datatypes.S n) f HCM)).
    + apply IH. exact HCM.
Defined.

(* Fourth-limb half, zero premises: Isum^sym <= D_0 for all m, M. *)
Theorem gcl_Isum_sym_le_D0 : forall m M : nat,
  QleT' (gcl_Isum_sym m M) (gcl_isum_kl 1%Q m 0%nat M).
Proof.
  intros m M.
  apply (gcl_qle_wd_l (gcl_Isum_sym m M) (gcl_isym_closed m M)
           (gcl_isum_kl 1%Q m 0%nat M)).
  - exact (gcl_Isum_sym_closed m M).
  - apply (gcl_qle_wd_l (gcl_isym_closed m M)
             (gcl_altsum (fun j : nat => gcl_isum_kl 1%Q m j M)
                         (Datatypes.S (Datatypes.S m)))
             (gcl_isum_kl 1%Q m 0%nat M)).
    + apply qeq_imp_qeqT. unfold gcl_isym_closed, gcl_altsum. reflexivity.
    + apply (qleT'_trans
               (gcl_altsum (fun j : nat => gcl_isum_kl 1%Q m j M)
                           (Datatypes.S (Datatypes.S m)))
               (gcl_altsum (fun j : nat => gcl_isum_kl 1%Q m j M) 0%nat)
               (gcl_isum_kl 1%Q m 0%nat M)).
      * exact (gcl_altsum_dec (Datatypes.S m)
                 (fun j : nat => gcl_isum_kl 1%Q m j M) (gcl_D_cm m M)).
      * apply (gcl_qle_wd_l
                 (gcl_altsum (fun j : nat => gcl_isum_kl 1%Q m j M) 0%nat)
                 ((fun j : nat => gcl_isum_kl 1%Q m j M) 0%nat)
                 (gcl_isum_kl 1%Q m 0%nat M)).
        -- exact (gcl_altsum_0 (fun j : nat => gcl_isum_kl 1%Q m j M)).
        -- apply qleT'_refl.
Defined.

(* ============================================================ *)
(* Section 2.  Decay of u: u(m,k) <= (2/3)^k u(m,0) for          *)
(* k <= m+3 (pointwise ratio, no division).                      *)
(* ============================================================ *)

Lemma gcl_u_ratio_lin : forall m k : nat, hl_le_t k (m + 2) ->
  QleT' ((Z.of_nat (m + 2 + k) # 1)%Q)
        ((2#3) * (Z.of_nat (2 * m + 4 + k) # 1)%Q).
Proof.
  intros m k H. pose proof (hl_le_t_to_le k (m + 2) H) as Hle.
  apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden Qmult]. lia.
Defined.

Lemma gcl_u_decay : forall m k : nat, hl_le_t k (m + 3) ->
  QleT' (gcl_u m k) (q_pow (2#3) k * gcl_u m 0%nat).
Proof.
  intros m k. induction k as [| k IH]; intros Hk.
  - apply qeq_imp_qle. apply qeq_imp_qeqT. cbn [q_pow]. ring.
  - pose proof (hl_le_t_to_le (Datatypes.S k) (m + 3) Hk) as Hle.
    assert (Hk2 : hl_le_t k (m + 2)) by (apply hl_le_to_le_t; lia).
    assert (Hk3 : hl_le_t k (m + 3)) by (apply hl_le_to_le_t; lia).
    pose proof (IH Hk3) as IHd.
    assert (Hmul : QleT' (gcl_u m (Datatypes.S k) * (Z.of_nat (2 * m + 4 + k) # 1))
                         (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat
                          * (Z.of_nat (2 * m + 4 + k) # 1))).
    { apply (qleT'_trans
               (gcl_u m (Datatypes.S k) * (Z.of_nat (2 * m + 4 + k) # 1))
               (q_pow (2#3) k * gcl_u m 0%nat * (Z.of_nat (m + 2 + k) # 1))
               (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat
                * (Z.of_nat (2 * m + 4 + k) # 1))).
      - apply (qleT'_trans
                 (gcl_u m (Datatypes.S k) * (Z.of_nat (2 * m + 4 + k) # 1))
                 (gcl_u m k * (Z.of_nat (m + 2 + k) # 1))
                 (q_pow (2#3) k * gcl_u m 0%nat * (Z.of_nat (m + 2 + k) # 1))).
        + exact (gcl_qle_wd _ _ _ (gcl_u_shift m k) (qleT'_refl _)).
        + exact (qleT'_mult_compat_r (gcl_u m k) (q_pow (2#3) k * gcl_u m 0%nat)
                   (Z.of_nat (m + 2 + k) # 1)
                   (gcl_natQ_ge0_all (m + 2 + k)) IHd).
      - apply (qleT'_trans
                 (q_pow (2#3) k * gcl_u m 0%nat * (Z.of_nat (m + 2 + k) # 1))
                 (q_pow (2#3) k * gcl_u m 0%nat
                  * ((2#3) * (Z.of_nat (2 * m + 4 + k) # 1)))
                 (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat
                  * (Z.of_nat (2 * m + 4 + k) # 1))).
        + exact (qleT'_mult_compat_l (Z.of_nat (m + 2 + k) # 1)
                   ((2#3) * (Z.of_nat (2 * m + 4 + k) # 1))
                   (q_pow (2#3) k * gcl_u m 0%nat)
                   (gcl_mul_ge0 (q_pow (2#3) k) (gcl_u m 0%nat)
                      (qltT_leT' 0%Q (q_pow (2#3) k)
                        (gcl_q_pow_pos (2#3) k twothirds_pos))
                      (qltT_leT' 0%Q (gcl_u m 0%nat) (gcl_u_pos m 0%nat)))
                   (gcl_u_ratio_lin m k Hk2)).
        + apply (gcl_qle_wd
                   (q_pow (2#3) k * gcl_u m 0%nat
                    * ((2#3) * (Z.of_nat (2 * m + 4 + k) # 1)))
                   (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat
                    * (Z.of_nat (2 * m + 4 + k) # 1))
                   (q_pow (2#3) k * gcl_u m 0%nat
                    * ((2#3) * (Z.of_nat (2 * m + 4 + k) # 1)))).
          * apply qeq_imp_qeqT.
            rewrite (qeqT_imp_qeq _ _ (q_pow_succ (2#3) k)). ring.
          * apply qleT'_refl. }
    apply (qleT_cancel_r (Z.of_nat (2 * m + 4 + k) # 1)
             (gcl_u m (Datatypes.S k))
             (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat)).
    + apply natQ_lt_T. apply hl_le_to_le_t. lia.
    + apply Qle_to_QleT'.
      exact (proj1 (Qle_comp
               (gcl_u m (Datatypes.S k) * (Z.of_nat (2 * m + 4 + k) # 1))
               ((Z.of_nat (2 * m + 4 + k) # 1) * gcl_u m (Datatypes.S k))
               (Qmult_comm (gcl_u m (Datatypes.S k)) (Z.of_nat (2 * m + 4 + k) # 1))
               (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat * (Z.of_nat (2 * m + 4 + k) # 1))
               ((Z.of_nat (2 * m + 4 + k) # 1)
                * (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat))
               (Qmult_comm (q_pow (2#3) (Datatypes.S k) * gcl_u m 0%nat)
                           (Z.of_nat (2 * m + 4 + k) # 1)))
             (QleT'_to_Qle _ _ Hmul)).
Defined.

Lemma gcl_u_sq_decay : forall m k : nat, hl_le_t k (m + 3) ->
  QleT' (gcl_u m k * gcl_u m k)
        (q_pow (4#9) k * (gcl_u m 0%nat * gcl_u m 0%nat)).
Proof.
  intros m k Hk. pose proof (gcl_u_decay m k Hk) as Hd.
  assert (Hq : QeqT (q_pow (2#3) k * q_pow (2#3) k) (q_pow (4#9) k)).
  { apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_qpow_mul2_T k (2#3) (2#3))). reflexivity. }
  assert (POSau0 : QleT' 0 (q_pow (2#3) k * gcl_u m 0%nat)).
  { exact (gcl_mul_ge0 (q_pow (2#3) k) (gcl_u m 0%nat)
             (qltT_leT' 0%Q (q_pow (2#3) k) (gcl_q_pow_pos (2#3) k twothirds_pos))
             (qltT_leT' 0%Q (gcl_u m 0%nat) (gcl_u_pos m 0%nat))). }
  apply (gcl_qle_wd ((q_pow (2#3) k * gcl_u m 0%nat) * (q_pow (2#3) k * gcl_u m 0%nat))
           (q_pow (4#9) k * (gcl_u m 0%nat * gcl_u m 0%nat))
           (gcl_u m k * gcl_u m k)).
  - apply qeq_imp_qeqT.
    assert (Hr : (q_pow (2#3) k * gcl_u m 0%nat * (q_pow (2#3) k * gcl_u m 0%nat))
                 == (q_pow (2#3) k * q_pow (2#3) k * (gcl_u m 0%nat * gcl_u m 0%nat)))
      by ring.
    rewrite Hr. rewrite (qeqT_imp_qeq _ _ Hq). ring.
  - exact (qleT'_trans (gcl_u m k * gcl_u m k)
             (gcl_u m k * (q_pow (2#3) k * gcl_u m 0%nat))
             ((q_pow (2#3) k * gcl_u m 0%nat) * (q_pow (2#3) k * gcl_u m 0%nat))
             (qleT'_mult_compat_l (gcl_u m k) (q_pow (2#3) k * gcl_u m 0%nat)
                (gcl_u m k) (qltT_leT' 0%Q (gcl_u m k) (gcl_u_pos m k)) Hd)
             (qleT'_mult_compat_r (gcl_u m k) (q_pow (2#3) k * gcl_u m 0%nat)
                (q_pow (2#3) k * gcl_u m 0%nat) POSau0 Hd)).
Defined.

(* ============================================================ *)
(* Section 3.  D_0 <= u(m,0)^2 * sum C(m+1+k,m+1) (4/9)^k,       *)
(* and the monomial window pin on [3,8].                         *)
(* ============================================================ *)

Theorem gcl_D0_le_bins : forall m M : nat, hl_le_t M (m + 3) ->
  QleT' (gcl_isum_kl 1%Q m 0%nat M)
        (gcl_u m 0%nat * gcl_u m 0%nat
         * gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                              * q_pow (4#9) k) M).
Proof.
  intros m M HM.
  pose proof (hl_le_t_to_le M (m + 3) HM) as HMle.
  apply (gcl_qle_wd_l (gcl_isum_kl 1%Q m 0%nat M)
           (gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                               * (gcl_u m (0 + k)%nat * gcl_u m (0 + k)%nat)) M)
           (gcl_u m 0%nat * gcl_u m 0%nat
            * gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                                 * q_pow (4#9) k) M)).
  - exact (gcl_isum_kl_jsum m M 0%nat).
  - apply (gcl_qle_wd
             (gcl_jsum (fun k : nat => gcl_u m 0%nat * gcl_u m 0%nat
                                  * ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                                     * q_pow (4#9) k)) M)
             (gcl_u m 0%nat * gcl_u m 0%nat
              * gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                                   * q_pow (4#9) k) M)
             (gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                                 * (gcl_u m (0 + k)%nat * gcl_u m (0 + k)%nat)) M)).
    + exact (gcl_jsum_scale (gcl_u m 0%nat * gcl_u m 0%nat)
               (fun k : nat => ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                                * q_pow (4#9) k)) M).
    + apply gcl_jsum_mono. intros k Hk.
      assert (Hk3 : hl_le_t k (m + 3))
        by (apply hl_le_to_le_t;
            pose proof (hl_le_t_to_le k M Hk);
            pose proof (hl_le_t_to_le M (m + 3) HM); lia).
      apply (gcl_qle_wd_l
               ((Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                * (gcl_u m (0 + k)%nat * gcl_u m (0 + k)%nat))
               ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                * (gcl_u m k * gcl_u m k))
               (gcl_u m 0%nat * gcl_u m 0%nat
                * ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1) * q_pow (4#9) k))).
      * apply qeq_imp_qeqT.
        rewrite (bkC_sym (Datatypes.S m + k) (Datatypes.S m)) by lia.
        replace (Datatypes.S m + k - Datatypes.S m)%nat with k%nat by lia.
        reflexivity.
      * apply (gcl_qle_wd
                 ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                  * (q_pow (4#9) k * (gcl_u m 0%nat * gcl_u m 0%nat)))
                 (gcl_u m 0%nat * gcl_u m 0%nat
                  * ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1) * q_pow (4#9) k))
                 ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                  * (gcl_u m k * gcl_u m k))).
        -- apply qeq_imp_qeqT. ring.
        -- exact (qleT'_mult_compat_l (gcl_u m k * gcl_u m k)
                    (q_pow (4#9) k * (gcl_u m 0%nat * gcl_u m 0%nat))
                    ((Z.of_nat (bkC (Datatypes.S m + k) k) # 1))
                    (gcl_natQ_ge0_all (bkC (Datatypes.S m + k) k))
                    (gcl_u_sq_decay m k Hk3)).
Defined.

(* Monomial window pin (computed; ratio rises from 0.329 at m = 3 *)
(* to 0.720 at m = 8; true at m = 9, false from m = 10 on).       *)
Lemma gcl_u0_weight_win : forall m : nat, hl_le_t 3 m -> hl_le_t m 8 ->
  QleT' (gcl_u m 0%nat * gcl_u m 0%nat
         * q_pow (9#5) (Datatypes.S (Datatypes.S m)))
        (gcl_weight_G m).
Proof.
  intros m H3 H8.
  pose proof (hl_le_t_to_le 3 m H3) as P3.
  pose proof (hl_le_t_to_le m 8 H8) as P8.
  destruct m as [|[|[|[|[|[|[|[|[|g]]]]]]]]]; try lia.
  all: vm_compute; reflexivity.
Defined.

(* ============================================================ *)
(* Section 4.  Main result: the windowed full supply assembly.   *)
(* ============================================================ *)

Theorem gcl_supply_sym_weld3_full : forall m : nat,
  hl_le_t 3 m -> hl_le_t m 8 -> gcl_supply_sym m m.
Proof.
  intros m H3 H8.
  assert (Hk3 : hl_le_t m (m + 3)).
  { apply hl_le_to_le_t. pose proof (hl_le_t_to_le m 8 H8) as P8. lia. }
  apply (gcl_supply_sym_weld3_win m m H3 H8).
  apply (qleT'_trans (gcl_Isum_sym m m)
           (gcl_u m 0%nat * gcl_u m 0%nat
            * q_pow (9#5) (Datatypes.S (Datatypes.S m)))
           (gcl_weight_G m)).
  - apply (qleT'_trans (gcl_Isum_sym m m) (gcl_isum_kl 1%Q m 0%nat m)
             (gcl_u m 0%nat * gcl_u m 0%nat
              * q_pow (9#5) (Datatypes.S (Datatypes.S m)))).
    + exact (gcl_Isum_sym_le_D0 m m).
    + apply (qleT'_trans (gcl_isum_kl 1%Q m 0%nat m)
               (gcl_u m 0%nat * gcl_u m 0%nat
                * gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                                     * q_pow (4#9) k) m)
               (gcl_u m 0%nat * gcl_u m 0%nat
                * q_pow (9#5) (Datatypes.S (Datatypes.S m)))).
      * exact (gcl_D0_le_bins m m Hk3).
      * exact (qleT'_mult_compat_l
                 (gcl_jsum (fun k : nat => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                                     * q_pow (4#9) k) m)
                 (q_pow (9#5) (Datatypes.S (Datatypes.S m)))
                 (gcl_u m 0%nat * gcl_u m 0%nat)
                 (gcl_mul_ge0 (gcl_u m 0%nat) (gcl_u m 0%nat)
                    (qltT_leT' 0%Q (gcl_u m 0%nat) (gcl_u_pos m 0%nat))
                    (qltT_leT' 0%Q (gcl_u m 0%nat) (gcl_u_pos m 0%nat)))
                 (gcl_binom_bound m m)).
  - exact (gcl_u0_weight_win m H3 H8).
Defined.

(* ============================================================ *)
(* Section 5.  Assumption audit and extraction face.             *)
(* ============================================================ *)

Print Assumptions gcl_altsum_dec.
Print Assumptions gcl_Isum_sym_le_D0.
Print Assumptions gcl_u_decay.
Print Assumptions gcl_u_sq_decay.
Print Assumptions gcl_D0_le_bins.
Print Assumptions gcl_u0_weight_win.
Print Assumptions gcl_supply_sym_weld3_full.

From Stdlib Require Import Extraction.
Set Extraction Output Directory "_log".
Separate Extraction gcl_supply_sym_weld3_full.
