(* ========================================================================= *)
(* UpAblMetaEngine_mte_sub2                                                   *)
(* Mission. Carry the canonical anchors [mte_rpow_step_lt], [mte_rpow_mono_add], *)
(*   [mte_rpow_ext], [mte_pow_ge], [mte_exp_pow_iter], [mte_inv_divergence],  *)
(*   [mte_exp_divergence]: strict/add monotonicity of the nat power [mte_rpow], *)
(*   its pointwise extensionality, the Bernoulli lower bound, the exp power    *)
(*   iteration identity, the 1/T and exp divergence witnesses, plus their      *)
(*   Print Assumptions audit block, on the real-setoid carrier.               *)
(* Source: ConstructiveWorld_Live/UpAblMetaEngine.v lines 3113-3600, verbatim  *)
(*   transfer with all repairs included; only file ownership and the Require   *)
(*   face differ from the monolith.                                           *)
(* Dependencies. [UpAblMetaEngine_mte_sub1], [S01_BaseRing], [S02_CauchyComplete], *)
(*   [S03_QExp], [S07_RealSetoidExpLog]; Stdlib [Arith], [List], [QArith].     *)
(* Gate status: born-in-place compile green; extraction magic 0/0.            *)
(* Custodian: leafification leaf seat, December 2026 cycle (sub2).            *)
(* Constructivity. Every proof closes with [Qed]; Print Assumptions sweep     *)
(*   20/20 Closed under the global context; zero admits, zero axiom use.      *)
(* Build. [rocq c -native-compiler no -q -Q <live> "" UpAblMetaEngine_mte_sub2.v]. *)
(* ========================================================================= *)


Require Import UpAblMetaEngine_mte_sub1.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
From Stdlib Require Import Arith.Arith List.
From Stdlib Require Import QArith.QArith.

Lemma mte_rpow_step_lt : forall (b : Real) (n : nat),
  real_lt real_one b -> real_lt (mte_rpow b n) (mte_rpow b (Datatypes.S n)).
Proof.
  intros b n Hb.
  assert (Hbp : real_lt real_zero b)
    by (exact (real_lt_trans real_zero real_one b real_lt_zero_one Hb)).
  assert (Hstep : real_lt (real_mult (mte_rpow b n) real_one)
                          (real_mult (mte_rpow b n) b)).
  { exact (real_mult_lt_compat_l real_one b (mte_rpow b n) Hb
             (mte_rpow_pos b n Hbp)). }
  apply (real_lt_eq_lt _ (real_mult (mte_rpow b n) b)).
  - exact (real_eq_lt_lt (mte_rpow b n) (real_mult (mte_rpow b n) real_one)
             (real_mult (mte_rpow b n) b)
             (real_eq_sym (real_mult (mte_rpow b n) real_one) (mte_rpow b n)
                (real_mult_one (mte_rpow b n))) Hstep).
  - exact (real_mult_comm (mte_rpow b n) b).
Qed.

Lemma mte_rpow_mono_add : forall (b : Real) (m d : nat),
  real_lt real_one b -> real_lt (mte_rpow b m) (mte_rpow b (m + Datatypes.S d)).
Proof.
  intros b m d Hb.
  induction d as [| d IH].
  - rewrite (Nat.add_succ_r m 0%nat). rewrite (Nat.add_0_r m).
    exact (mte_rpow_step_lt b m Hb).
  - rewrite (Nat.add_succ_r m (Datatypes.S d)).
    exact (real_lt_trans (mte_rpow b m) (mte_rpow b (m + Datatypes.S d))
             (mte_rpow b (Datatypes.S (m + Datatypes.S d))) IH
             (mte_rpow_step_lt b (m + Datatypes.S d) Hb)).
Qed.

Lemma mte_rpow_ext : forall (a b : Real) (n : nat),
  real_eq a b -> real_eq (mte_rpow a n) (mte_rpow b n).
Proof.
  intros a b n Heq. induction n as [| n IH].
  - exact (real_eq_refl real_one).
  - exact (RealSetoid.real_eq_mult_compat a (mte_rpow a n) b (mte_rpow b n) Heq IH).
Qed.

Lemma mte_pow_ge : forall (h : Real) (n : nat),
  real_lt real_zero h ->
  real_le (real_plus real_one (real_mult (mte_nat_to_R n) h))
          (mte_rpow (real_plus real_one h) n).
Proof.
  intros h n Hh. induction n as [| n IH].
  - right.
    apply (real_eq_trans _ (real_plus real_one real_zero)).
    + exact (RealSetoid.real_eq_plus_compat real_one
               (real_mult (mte_nat_to_R 0) h) real_one real_zero
               (real_eq_refl real_one)
               (real_eq_trans (real_mult (mte_nat_to_R 0) h)
                  (real_mult h (mte_nat_to_R 0)) real_zero
                  (real_mult_comm (mte_nat_to_R 0) h) (real_mult_zero h))).
    + exact (real_plus_zero real_one).
  - 
    assert (H1h : real_lt real_zero (real_plus real_one h))
      by (exact (real_plus_positive real_one h real_lt_zero_one Hh)).
    assert (Hsq : real_le real_zero (real_mult (mte_nat_to_R n) (real_mult h h)))
      by (exact (mte_nat_mult_pos n (real_mult h h) (real_mult_pos_compat h h Hh Hh))).
    assert (Eshift : real_eq (real_mult (mte_nat_to_R (Datatypes.S n)) h)
                             (real_plus (real_mult (mte_nat_to_R n) h) h)).
    { apply (real_eq_trans _ (real_mult h (real_plus real_one (mte_nat_to_R n)))).
      - exact (real_mult_comm (real_plus real_one (mte_nat_to_R n)) h).
      - apply (real_eq_trans _
                 (real_plus (real_mult h real_one) (real_mult h (mte_nat_to_R n)))).
        + exact (real_distrib h real_one (mte_nat_to_R n)).
        + apply (real_eq_trans _ (real_plus h (real_mult h (mte_nat_to_R n)))).
          * exact (RealSetoid.real_eq_plus_compat (real_mult h real_one)
                     (real_mult h (mte_nat_to_R n))
                     h (real_mult h (mte_nat_to_R n))
                     (real_mult_one h)
                     (real_eq_refl (real_mult h (mte_nat_to_R n)))).
          * exact (real_eq_trans (real_plus h (real_mult h (mte_nat_to_R n)))
                     (real_plus h (real_mult (mte_nat_to_R n) h))
                     (real_plus (real_mult (mte_nat_to_R n) h) h)
                     (RealSetoid.real_eq_plus_compat h (real_mult h (mte_nat_to_R n))
                        h (real_mult (mte_nat_to_R n) h)
                        (real_eq_refl h) (real_mult_comm h (mte_nat_to_R n)))
                     (real_plus_comm h (real_mult (mte_nat_to_R n) h))).
    }
    
    assert (HAh : real_eq (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                          (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))).
    { apply (real_eq_trans _ (real_mult h (real_plus real_one (real_mult (mte_nat_to_R n) h)))).
      - exact (real_mult_comm (real_plus real_one (real_mult (mte_nat_to_R n) h)) h).
      - apply (real_eq_trans _
                 (real_plus (real_mult h real_one)
                            (real_mult h (real_mult (mte_nat_to_R n) h)))).
        + exact (real_distrib h real_one (real_mult (mte_nat_to_R n) h)).
        + exact (RealSetoid.real_eq_plus_compat (real_mult h real_one)
                   (real_mult h (real_mult (mte_nat_to_R n) h))
                   h (real_mult (mte_nat_to_R n) (real_mult h h))
                   (real_mult_one h)
                   (real_eq_trans (real_mult h (real_mult (mte_nat_to_R n) h))
                      (real_mult (real_mult (mte_nat_to_R n) h) h)
                      (real_mult (mte_nat_to_R n) (real_mult h h))
                      (real_mult_comm h (real_mult (mte_nat_to_R n) h))
                      (real_eq_sym _ _ (real_mult_assoc (mte_nat_to_R n) h h)))).
    }
    assert (EL : real_eq (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                    (real_plus real_one h))
                         (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                    (real_plus h
                                       (real_mult (mte_nat_to_R n) (real_mult h h))))).
    { apply (real_eq_trans _
               (real_plus (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) real_one)
                          (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) h))).
      - exact (real_distrib (real_plus real_one (real_mult (mte_nat_to_R n) h))
                 real_one h).
      - apply (real_eq_trans _
                 (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                            (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h))))).
        + exact (RealSetoid.real_eq_plus_compat
                    (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) real_one)
                    (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                    (real_plus real_one (real_mult (mte_nat_to_R n) h))
                    (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))
                    (real_mult_one (real_plus real_one (real_mult (mte_nat_to_R n) h)))
                    HAh).
        + exact (real_eq_refl
                    (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                               (real_plus h
                                          (real_mult (mte_nat_to_R n) (real_mult h h))))).
    }
    
    assert (E5 : real_eq (real_plus real_one
                            (real_mult (mte_nat_to_R (Datatypes.S n)) h))
                         (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)).
    { apply (real_eq_trans _
               (real_plus real_one
                  (real_plus (real_mult (mte_nat_to_R n) h) h))).
      - exact (RealSetoid.real_eq_plus_compat real_one
                  (real_mult (mte_nat_to_R (Datatypes.S n)) h)
                  real_one (real_plus (real_mult (mte_nat_to_R n) h) h)
                  (real_eq_refl real_one) Eshift).
      - apply (real_eq_trans _
                 (real_plus real_one
                    (real_plus h (real_mult (mte_nat_to_R n) h)))).
        + apply (RealSetoid.real_eq_plus_compat real_one
                    (real_plus (real_mult (mte_nat_to_R n) h) h)
                    real_one (real_plus h (real_mult (mte_nat_to_R n) h))
                    (real_eq_refl real_one)
                    (real_plus_comm (real_mult (mte_nat_to_R n) h) h)).
        + apply (real_eq_trans _
                     (real_plus (real_plus real_one h)
                                (real_mult (mte_nat_to_R n) h))).
          * exact (real_plus_assoc real_one h (real_mult (mte_nat_to_R n) h)).
          * apply (real_eq_trans _
                       (real_plus (real_mult (mte_nat_to_R n) h)
                                  (real_plus real_one h))).
            -- exact (real_plus_comm (real_plus real_one h)
                        (real_mult (mte_nat_to_R n) h)).
            -- apply (real_eq_trans _
                         (real_plus (real_plus (real_mult (mte_nat_to_R n) h) real_one) h)).
               ++ exact (real_plus_assoc (real_mult (mte_nat_to_R n) h) real_one h).
               ++ exact (RealSetoid.real_eq_plus_compat
                            (real_plus (real_mult (mte_nat_to_R n) h) real_one)
                            h
                            (real_plus real_one (real_mult (mte_nat_to_R n) h))
                            h
                            (real_plus_comm (real_mult (mte_nat_to_R n) h) real_one)
                            (real_eq_refl h)).
    }
    assert (Hle_h : real_le h
                      (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))).
    { apply (mte_le_congr (real_plus h real_zero) h).
      - exact (real_plus_zero h).
      - assert (Hhh : real_le h h).
        { right. exact (real_eq_refl h). }
        exact (mte_le_plus_compat h h real_zero
                 (real_mult (mte_nat_to_R n) (real_mult h h)) Hhh Hsq).
    }
    assert (Hle3 : real_le (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                           (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                      (real_plus h
                                         (real_mult (mte_nat_to_R n) (real_mult h h))))).
    { apply (mte_le_plus_compat
               (real_plus real_one (real_mult (mte_nat_to_R n) h))
               (real_plus real_one (real_mult (mte_nat_to_R n) h))
               h (real_plus h (real_mult (mte_nat_to_R n) (real_mult h h)))).
      - right. exact (real_eq_refl (real_plus real_one (real_mult (mte_nat_to_R n) h))).
      - exact Hle_h.
    }
    assert (Hle4 : real_le (real_plus (real_plus real_one (real_mult (mte_nat_to_R n) h)) h)
                           (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                      (real_plus real_one h))).
    { apply (mte_le_congr_r _ _ _ Hle3 (real_eq_sym _ _ EL)). }
    assert (Hle5 : real_le (real_plus real_one
                              (real_mult (mte_nat_to_R (Datatypes.S n)) h))
                           (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                      (real_plus real_one h))).
    { apply (mte_le_congr_l _ _ _ E5 Hle4). }
    exact (real_le_trans
             (real_plus real_one (real_mult (mte_nat_to_R (Datatypes.S n)) h))
             (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                        (real_plus real_one h))
             (mte_rpow (real_plus real_one h) (Datatypes.S n))
             Hle5
             (mte_le_congr_r (real_mult (real_plus real_one (real_mult (mte_nat_to_R n) h))
                                (real_plus real_one h))
                (real_mult (mte_rpow (real_plus real_one h) n) (real_plus real_one h))
                (mte_rpow (real_plus real_one h) (Datatypes.S n))
                (mte_le_mult_compat_r (real_plus real_one (real_mult (mte_nat_to_R n) h))
                   (mte_rpow (real_plus real_one h) n)
                   (real_plus real_one h) IH H1h)
                (real_mult_comm (mte_rpow (real_plus real_one h) n)
                   (real_plus real_one h)))).

Qed.

Theorem mte_exp_pow_iter : forall (x : Real) (n : nat),
  real_eq (cauchy_real_exp (real_mult x (mte_nat_to_R n)))
          (mte_rpow (cauchy_real_exp x) n).
Proof.
  intros x n. induction n as [| n IH].
  - apply (real_eq_trans _ real_one).
    + apply (real_eq_trans _ (cauchy_real_exp real_zero)).
      * exact (cauchy_real_exp_wd _ _ (real_mult_zero x)).
      * exact cauchy_real_exp_zero.
    + exact (real_eq_refl real_one).
  - apply (real_eq_trans _
               (cauchy_real_exp (real_plus (real_mult x real_one)
                                           (real_mult x (mte_nat_to_R n))))).
    + exact (cauchy_real_exp_wd _ _ (real_distrib x real_one (mte_nat_to_R n))).
    + apply (real_eq_trans _
                 (cauchy_real_exp (real_plus x (real_mult x (mte_nat_to_R n))))).
      * apply (cauchy_real_exp_wd _ _).
        exact (RealSetoid.real_eq_plus_compat (real_mult x real_one)
                   (real_mult x (mte_nat_to_R n))
                   x (real_mult x (mte_nat_to_R n))
                   (real_mult_one x) (real_eq_refl (real_mult x (mte_nat_to_R n)))).
      * apply (real_eq_trans _
                   (real_mult (cauchy_real_exp x)
                              (cauchy_real_exp (real_mult x (mte_nat_to_R n))))).
        -- exact (cauchy_real_exp_plus x (real_mult x (mte_nat_to_R n))).
        -- apply (real_eq_trans _
                       (real_mult (cauchy_real_exp x)
                                  (mte_rpow (cauchy_real_exp x) n))).
           ++ exact (RealSetoid.real_eq_mult_compat (cauchy_real_exp x)
                        (cauchy_real_exp (real_mult x (mte_nat_to_R n)))
                        (cauchy_real_exp x) (mte_rpow (cauchy_real_exp x) n)
                        (real_eq_refl (cauchy_real_exp x)) IH).
           ++ exact (real_eq_refl
                        (real_mult (cauchy_real_exp x)
                                   (mte_rpow (cauchy_real_exp x) n))).
Qed.

Theorem mte_inv_divergence : forall delta : Real,
  real_lt real_zero delta ->
  forall M : nat,
  sigT (fun T0 => And (real_lt real_zero T0)
         (forall T : Real, real_lt real_zero T -> real_lt T T0 ->
            real_lt (real_mult (mte_nat_to_R M) T) delta)).
Proof.
  intros delta Hdelta M.
  destruct M as [| M].
  - exists (real_mult delta (real_inv_pos (mte_nat_to_R 1) (mte_nat_to_R_S_pos 0))).
    split.
    + exact (real_mult_pos_compat delta
                (real_inv_pos (mte_nat_to_R 1) (mte_nat_to_R_S_pos 0))
                Hdelta (real_inv_pos_pos (mte_nat_to_R 1) (mte_nat_to_R_S_pos 0))).
    + intros T HTpos HTlt.
      apply (real_eq_lt_lt (real_mult (mte_nat_to_R 0) T) real_zero delta).
      * exact (real_eq_trans (real_mult (mte_nat_to_R 0) T)
                 (real_mult T (mte_nat_to_R 0)) real_zero
                 (real_mult_comm (mte_nat_to_R 0) T) (real_mult_zero T)).
      * exact Hdelta.
  - assert (HMpos : real_lt real_zero (mte_nat_to_R (Datatypes.S M)))
      by (exact (mte_nat_to_R_S_pos M)).
    assert (Hinvpos : real_lt real_zero
                        (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
      by (exact (real_inv_pos_pos (mte_nat_to_R (Datatypes.S M)) HMpos)).
    exists (real_mult delta (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)).
    split.
    + exact (real_mult_pos_compat delta
                (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)
                Hdelta Hinvpos).
    + intros T HTpos HTlt.
      assert (H1 : real_lt (real_mult (mte_nat_to_R (Datatypes.S M)) T)
                           (real_mult (mte_nat_to_R (Datatypes.S M))
                                      (real_mult delta
                                                 (real_inv_pos
                                                    (mte_nat_to_R (Datatypes.S M))
                                                    HMpos)))).
      { exact (real_mult_lt_compat_l T
                  (real_mult delta (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                  (mte_nat_to_R (Datatypes.S M)) HTlt HMpos). }
      assert (E2 : real_eq (real_mult (mte_nat_to_R (Datatypes.S M))
                                      (real_mult delta
                                                 (real_inv_pos
                                                    (mte_nat_to_R (Datatypes.S M))
                                                    HMpos)))
                           (real_mult delta
                                      (real_mult (mte_nat_to_R (Datatypes.S M))
                                                 (real_inv_pos
                                                    (mte_nat_to_R (Datatypes.S M))
                                                    HMpos)))).
      { apply (real_eq_trans _
                   (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) delta)
                              (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))).
        - exact (real_mult_assoc (mte_nat_to_R (Datatypes.S M)) delta
                    (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)).
        - exact (real_eq_trans
                    (real_mult (real_mult (mte_nat_to_R (Datatypes.S M)) delta)
                               (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                    (real_mult (real_mult delta (mte_nat_to_R (Datatypes.S M)))
                               (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                    (real_mult delta
                               (real_mult (mte_nat_to_R (Datatypes.S M))
                                          (real_inv_pos (mte_nat_to_R (Datatypes.S M))
                                                        HMpos)))
                    (RealSetoid.real_eq_mult_compat
                       (real_mult (mte_nat_to_R (Datatypes.S M)) delta)
                       (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)
                       (real_mult delta (mte_nat_to_R (Datatypes.S M)))
                       (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)
                       (real_mult_comm (mte_nat_to_R (Datatypes.S M)) delta)
                       (real_eq_refl (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))
                    (real_eq_sym _ _
                       (real_mult_assoc delta (mte_nat_to_R (Datatypes.S M))
                          (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))).
      }
      assert (E3 : real_eq (real_mult (mte_nat_to_R (Datatypes.S M))
                                      (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                           real_one)
        by (exact (real_inv_pos_correct (mte_nat_to_R (Datatypes.S M)) HMpos)).
      assert (Edelta : real_eq (real_mult (mte_nat_to_R (Datatypes.S M))
                                          (real_mult delta
                                                     (real_inv_pos (mte_nat_to_R (Datatypes.S M))
                                                                  HMpos)))
                               delta).
      { apply (real_eq_trans _
                   (real_mult delta
                              (real_mult (mte_nat_to_R (Datatypes.S M))
                                         (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))).
        - exact E2.
        - apply (real_eq_trans _ (real_mult delta real_one)).
          + exact (RealSetoid.real_eq_mult_compat delta
                       (real_mult (mte_nat_to_R (Datatypes.S M))
                                  (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos))
                       delta real_one (real_eq_refl delta) E3).
          + exact (real_mult_one delta).
      }
      exact (real_lt_eq_lt (real_mult (mte_nat_to_R (Datatypes.S M)) T)
               (real_mult (mte_nat_to_R (Datatypes.S M))
                          (real_mult delta
                                     (real_inv_pos (mte_nat_to_R (Datatypes.S M)) HMpos)))
               delta H1 Edelta).
Qed.

Theorem mte_exp_divergence : forall x : Real,
  real_lt real_zero x ->
  forall M : nat,
  sigT (fun N => forall n : nat, Nat.le N n ->
    real_lt (mte_nat_to_R M) (mte_rpow (cauchy_real_exp x) n)).
Proof.
  intros x Hx M.
  assert (Hb : real_lt real_one (cauchy_real_exp x))
    by (exact (cauchy_real_exp_gt_one x Hx)).
  set (h := real_plus (cauchy_real_exp x) (real_opp real_one)).
  assert (Hh : real_lt real_zero h)
    by (exact (cauchy_real_exp_minus_one_pos x Hx)).
  assert (Hinv : real_lt real_zero (real_inv_pos h Hh))
    by (exact (real_inv_pos_pos h Hh)).
  assert (Eexp : real_eq (cauchy_real_exp x) (real_plus real_one h)).
  { assert (Hneg : real_eq (real_plus (real_opp real_one) real_one) real_zero)
      by (exact (real_eq_trans (real_plus (real_opp real_one) real_one)
                  (real_plus real_one (real_opp real_one)) real_zero
                  (real_plus_comm (real_opp real_one) real_one)
                  (real_plus_opp real_one))).
    apply (real_eq_sym (real_plus real_one h) (cauchy_real_exp x)).
    apply (real_eq_trans _
               (real_plus (real_plus (cauchy_real_exp x) (real_opp real_one)) real_one)).
    - apply (real_eq_trans _ (real_plus h real_one)).
      + exact (real_plus_comm real_one h).
      + exact (real_eq_refl (real_plus h real_one)).
    - apply (real_eq_trans _
                 (real_plus (cauchy_real_exp x)
                            (real_plus (real_opp real_one) real_one))).
      + exact (real_eq_sym _
                   (real_plus (real_plus (cauchy_real_exp x) (real_opp real_one))
                              real_one)
                   (real_plus_assoc (cauchy_real_exp x) (real_opp real_one) real_one)).
      + apply (real_eq_trans _ (real_plus (cauchy_real_exp x) real_zero)).
        * exact (RealSetoid.real_eq_plus_compat (cauchy_real_exp x)
                     (real_plus (real_opp real_one) real_one)
                     (cauchy_real_exp x) real_zero
                     (real_eq_refl (cauchy_real_exp x)) Hneg).
        * exact (real_plus_zero (cauchy_real_exp x)).
  }
  assert (Hbp : real_lt real_zero (cauchy_real_exp x))
    by (exact (real_lt_trans real_zero real_one (cauchy_real_exp x)
                 real_lt_zero_one Hb)).
  destruct (real_arch (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)))
    as [n0 [Hn2 HBlt]].
  assert (Einv : real_eq (real_mult (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)) h)
                         (mte_nat_to_R M)).
  { apply (real_eq_trans _
               (real_mult (mte_nat_to_R M) (real_mult (real_inv_pos h Hh) h))).
    - exact (real_eq_sym (real_mult (mte_nat_to_R M) (real_mult (real_inv_pos h Hh) h))
                   (real_mult (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)) h)
                   (real_mult_assoc (mte_nat_to_R M) (real_inv_pos h Hh) h)).
    - apply (real_eq_trans _
                   (real_mult (mte_nat_to_R M) (real_mult h (real_inv_pos h Hh)))).
      + exact (RealSetoid.real_eq_mult_compat (mte_nat_to_R M)
                   (real_mult (real_inv_pos h Hh) h)
                   (mte_nat_to_R M) (real_mult h (real_inv_pos h Hh))
                   (real_eq_refl (mte_nat_to_R M)) (real_mult_comm (real_inv_pos h Hh) h)).
      + apply (real_eq_trans _ (real_mult (mte_nat_to_R M) real_one)).
        * exact (RealSetoid.real_eq_mult_compat (mte_nat_to_R M)
                     (real_mult h (real_inv_pos h Hh))
                     (mte_nat_to_R M) real_one
                     (real_eq_refl (mte_nat_to_R M)) (real_inv_pos_correct h Hh)).
        * exact (real_mult_one (mte_nat_to_R M)).
  }
  assert (H5 : real_lt (mte_nat_to_R M) (real_mult (mte_nat_to_R n0) h)).
  { apply (real_lt_eq_lt _ (real_mult (real_const (Z.of_nat n0 # 1)%Q) h)).
    - exact (real_eq_lt_lt (mte_nat_to_R M)
               (real_mult (real_mult (mte_nat_to_R M) (real_inv_pos h Hh)) h)
               (real_mult (real_const (Z.of_nat n0 # 1)%Q) h)
               (real_eq_sym _ _ Einv)
               (real_mult_lt_compat (real_mult (mte_nat_to_R M) (real_inv_pos h Hh))
                  (real_const (Z.of_nat n0 # 1)%Q) h HBlt Hh)).
    - exact (RealSetoid.real_eq_mult_compat (real_const (Z.of_nat n0 # 1)%Q) h
                 (mte_nat_to_R n0) h
                 (real_eq_sym _ _ (mte_nat_const_eq n0)) (real_eq_refl h)).
  }
  assert (Hpow : real_le (real_plus real_one (real_mult (mte_nat_to_R n0) h))
                         (mte_rpow (cauchy_real_exp x) n0)).
  { apply (mte_le_congr_r _ (mte_rpow (real_plus real_one h) n0)).
    - exact (mte_pow_ge h n0 Hh).
    - exact (mte_rpow_ext (real_plus real_one h) (cauchy_real_exp x) n0
               (real_eq_sym _ _ Eexp)).
  }
  assert (Hbase : real_lt (mte_nat_to_R M) (mte_rpow (cauchy_real_exp x) n0)).
  { apply (mte_lt_le_trans (mte_nat_to_R M)
               (real_plus real_one (real_mult (mte_nat_to_R n0) h))).
    - exact (real_lt_trans (mte_nat_to_R M) (real_mult (mte_nat_to_R n0) h)
               (real_plus real_one (real_mult (mte_nat_to_R n0) h)) H5
               (mte_lt_plus_one (real_mult (mte_nat_to_R n0) h))).
    - exact Hpow.
  }
  exists n0. intros n Hn.
  destruct (Nat.eq_dec n n0) as [Heq | Hne].
  - rewrite Heq. exact Hbase.
  - assert (Hgt : (n = n0 + Datatypes.S (n - Datatypes.S n0))%nat).
    { 
      assert (E1 : (n = (n - n0) + n0)%nat)
        by (symmetry; apply Nat.sub_add; exact Hn).
      assert (E2 : Datatypes.S (n - Datatypes.S n0) = (n - n0)%nat).
      { rewrite Nat.sub_succ_r. destruct ((n - n0)%nat) as [| q] eqn:Hq.
        - exfalso.
          assert (Hnn0 : n = n0) by (rewrite E1; reflexivity).
          exact (Hne Hnn0).
        - reflexivity. }
      assert (E3 : (n0 + Datatypes.S (n - Datatypes.S n0))%nat =
                   ((n - n0) + n0)%nat).
      { rewrite (Nat.add_comm n0 (Datatypes.S (n - Datatypes.S n0))),
                E2. reflexivity. }
      exact (eq_trans E1 (eq_sym E3)). }
    rewrite Hgt.
    exact (real_lt_trans (mte_nat_to_R M) (mte_rpow (cauchy_real_exp x) n0)
             (mte_rpow (cauchy_real_exp x)
                (n0 + Datatypes.S (n - Datatypes.S n0)))
             Hbase (mte_rpow_mono_add (cauchy_real_exp x) n0
                      (n - Datatypes.S n0) Hb)).
Qed.

Print Assumptions mte_lt_plus_r.
Print Assumptions mte_lt_plus_one.
Print Assumptions mte_le_congr.
Print Assumptions mte_le_congr_r.
Print Assumptions mte_lt_le_trans.
Print Assumptions mte_le_plus_compat.
Print Assumptions mte_le_mult_compat_r.
Print Assumptions mte_nat_mult_pos.
Print Assumptions mte_nat_to_R_S_pos.
Print Assumptions mte_const_ext.
Print Assumptions mte_const_plus.
Print Assumptions mte_nat_const_eq.
Print Assumptions mte_rpow_pos.
Print Assumptions mte_rpow_step_lt.
Print Assumptions mte_rpow_mono_add.
Print Assumptions mte_rpow_ext.
Print Assumptions mte_pow_ge.
Print Assumptions mte_exp_pow_iter.
Print Assumptions mte_inv_divergence.
Print Assumptions mte_exp_divergence.
