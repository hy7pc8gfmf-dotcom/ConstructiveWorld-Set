(* ========================================================================= *)
(* Module  : UpReqEnvelopeDual                                               *)
(* Mission. Reciprocal-duality envelope package for log/exp: log u >=        *)
(*    1 - 1/u and log(1+x) >= x/(1+x) in eps slack form; e^x <= 1 for        *)
(*    x <= 0 and e^x <=_B 1/(1-x) (Bishop order); the duality ring           *)
(*    exchanging the two axes; the sandwich pair against the two-constant    *)
(*    engine; shared infrastructure and the Bishop left-mult amplifier.      *)
(* Dependencies. S02_CauchyComplete, S03_QExp, S07_RealSetoidExpLog          *)
(*    (RealSetoid family, real_log, RealInterfaceEnhancedMod),               *)
(*    S08_RealMainlineDPO, S09_EntropyReal, S10_KVQuantTrig, UpRealLeB       *)
(*    (real_le_b), UpRealLeB2, UpReqPinskerCore (pnk_core, pnk_two);         *)
(*    Stdlib QArith, Arith.PeanoNat.                                         *)
(* References. Statement faces from the same-name baseline piece; Q          *)
(*    projection consumption per the S02 :1566/:2734 idiom                   *)
(*    (qeqT_imp_qeq + setoid_rewrite + ring).                                *)
(* Constructivity. Statement faces all Set-carried (real_lt/real_le/        *)
(*    real_eq sigT-Or faces, real_le_b Set forall, Q leaves QltT/QeqT):      *)
(*    zero Prop statement atoms, zero Prop components inside Set carriers    *)
(*    (no sigT-embedded Qlt mirroring). Proof bodies use constructive Prop   *)
(*    reasoning on Q only (legal scaffolding). All results end Defined       *)
(*    (transparent, extractable Set data); no pure-Prop bridge face, so      *)
(*    zero Qed. Zero axioms, zero admits, zero classical steps.              *)
(* Build. coqc -native-compiler no -q -Q <world root> ""                     *)
(*    UpReqEnvelopeDual.v (this directory as workdir).                       *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Arith.PeanoNat.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import UpReqPinskerCore.

(* ===== 0. Infrastructure: inverse algebra / exp injectivity / log
   extensionality / strictness helpers ===== *)

(* inv 1 == 1 (one step of inverse uniqueness). *)
Lemma evd_inv_one :
  real_eq (real_inv_pos real_one real_lt_zero_one) real_one.
Proof.
  apply (real_inv_unique real_one
                         (real_inv_pos real_one real_lt_zero_one) real_one).
  - apply real_inv_pos_correct.
  - exact (real_mult_one real_one).
Defined.

(* inv(inv u) == u (inverse uniqueness + commutativity, positive case). *)
Lemma evd_inv_inv : forall (u : Real) (Hu : real_lt real_zero u),
  real_eq (real_inv_pos (real_inv_pos u Hu) (real_inv_pos_pos u Hu)) u.
Proof.
  intros u Hu.
  apply (real_inv_unique (real_inv_pos u Hu)
                         (real_inv_pos (real_inv_pos u Hu) (real_inv_pos_pos u Hu))
                         u).
  - apply real_inv_pos_correct.
  - apply real_eq_trans with (real_mult u (real_inv_pos u Hu)).
    + apply real_mult_comm.
    + apply real_inv_pos_correct.
Defined.

(* exp injectivity (equality reflection): e^a == e^b -> a == b
   (weak trichotomy + strict monotonicity). *)
Lemma evd_exp_inj : forall a b : Real,
  real_eq (cauchy_real_exp a) (cauchy_real_exp b) -> real_eq a b.
Proof.
  intros a b Hab.
  apply real_weak_trich.
  - intro Hlt.
    apply (real_lt_not_eq (cauchy_real_exp a) (cauchy_real_exp b)).
    + apply (cauchy_real_exp_mono a b). exact Hlt.
    + exact Hab.
  - intro Hlt.
    apply (real_lt_not_eq (cauchy_real_exp b) (cauchy_real_exp a)).
    + apply (cauchy_real_exp_mono b a). exact Hlt.
    + apply real_eq_sym. exact Hab.
Defined.

(* log extensionality: x == y -> log x == log y (entirely via exp
   injectivity, never touching the dependent proof slots of log). *)
Lemma evd_log_ext : forall (x y : Real)
  (Hx : real_lt real_zero x) (Hy : real_lt real_zero y),
  real_eq x y -> real_eq (real_log x Hx) (real_log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  apply evd_exp_inj.
  apply real_eq_trans with x.
  - exact (cw_log_exp_right x Hx).
  - apply real_eq_trans with y.
    + exact Hxy.
    + apply real_eq_sym. exact (cw_log_exp_right y Hy).
Defined.

(* Positivity flip: 0 < a -> -a < 0 (pointwise one-hop, the only
   hand-built Q-layer hop of this piece). *)
Lemma evd_lt_opp_flip : forall a : Real,
  real_lt real_zero a -> real_lt (real_opp a) real_zero.
Proof.
  intros a Ha. unfold real_lt in Ha. destruct Ha as [mu [Hmu [N HN]]].
  unfold real_lt. exists mu. split.
  - exact Hmu.
  - exists N. intros n Hn. apply Qlt_to_QltT.
    apply (Qlt_le_trans mu (projT1 a n - projT1 real_zero n)).
    + exact (QltT_to_Qlt mu (projT1 a n - projT1 real_zero n) (HN n Hn)).
    + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj a n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (pnk_zero_proj n)).
      ring.
Defined.

(* strictness + positive slack implies < (double-slack form): the unified
   exit of the two Or branches of real_le. *)
Lemma evd_le_lt_double : forall x y z : Real,
  real_lt real_zero z ->
  real_le x (real_plus y z) ->
  real_lt x (real_plus y (real_plus z z)).
Proof.
  intros x y z Hz Hle. unfold real_le in Hle.
  destruct Hle as [Hlt | Heq].
  - (* lt branch: x < y+z, adding 0 <= z keeps strictness
       (x+0 == x and (y+z)+z == y+(z+z) reshapes) *)
    apply (real_lt_eq_lt x (real_plus (real_plus y z) z)
                         (real_plus y (real_plus z z))).
    + apply (real_eq_lt_lt x (real_plus x real_zero)
                           (real_plus (real_plus y z) z)).
      * apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x real_zero k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (pnk_zero_proj k)).
        ring.
      * apply (real_lt_plus_compat_lt_le x (real_plus y z) real_zero z).
        -- exact Hlt.
        -- unfold real_le. left. exact Hz.
    + apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_plus y z) z k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj y z k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj y (real_plus z z) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj z z k)).
      ring.
  - (* eq branch: x == y+z, adding the positive slack on the right reshapes
       the left member *)
    apply (real_lt_eq_lt x (real_plus (real_plus y z) z)
                         (real_plus y (real_plus z z))).
    + apply (real_eq_lt_lt x (real_plus y z) (real_plus (real_plus y z) z)).
      * exact Heq.
      * exact (real_lt_plus_r_zero (real_plus y z) z Hz).
    + apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_plus y z) z k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj y z k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj y (real_plus z z) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj z z k)).
      ring.
Defined.

(* ===== 1. log lower-bound family ===== *)

(* Main piece: log u >= 1 - 1/u (eps slack form) -- the two-hop shortcut. *)
Theorem evd_log_ge_inv_one_eps : forall (u : Real) (Hu : real_lt real_zero u)
  (eps : Real) (Heps : real_lt real_zero eps),
  real_le (real_plus real_one (real_opp (real_inv_pos u Hu)))
          (real_plus (real_log u Hu) eps).
Proof.
  intros u Hu eps Heps.
  (* Stage 1: the library bound log_le applied to e^{-L}, L := log u *)
  assert (HLpos : real_lt real_zero (cauchy_real_exp (real_opp (real_log u Hu))))
    by apply cauchy_real_exp_pos.
  pose proof (RealInterfaceEnhancedMod.real_log_le_linear_eps
              (cauchy_real_exp (real_opp (real_log u Hu))) eps
              HLpos Heps) as H0.
  (* H0 : log(e^{-L}) <= (e^{-L} + (-1)) + eps *)
  assert (Hleft : real_eq (real_log (cauchy_real_exp (real_opp (real_log u Hu))) HLpos)
                          (real_opp (real_log u Hu)))
    by exact (log_inv_exp_neg_thm (real_opp (real_log u Hu)) HLpos).
  assert (HE : real_eq (cauchy_real_exp (real_opp (real_log u Hu)))
                       (real_inv_pos u Hu)).
  { apply real_eq_trans
      with (real_inv_pos (cauchy_real_exp (real_log u Hu))
                         (cauchy_real_exp_pos (real_log u Hu))).
    - exact (exp_neg_recip (real_log u Hu)
               (cauchy_real_exp_pos (real_log u Hu))).
    - apply real_inv_pos_ext. exact (cw_log_exp_right u Hu). }
  (* transport: -L <= (I + -1) + eps, I := 1/u *)
  assert (H1 : real_le (real_opp (real_log u Hu))
                       (real_plus (real_plus (real_inv_pos u Hu)
                                             (real_opp real_one)) eps)).
  { apply real_le_trans
      with (real_log (cauchy_real_exp (real_opp (real_log u Hu))) HLpos).
    - apply RealSetoid.real_eq_le. apply real_eq_sym. exact Hleft.
    - apply real_le_trans with
        (real_plus (real_plus (cauchy_real_exp (real_opp (real_log u Hu)))
                              (real_opp real_one))
                   eps).
      + exact H0.
      + apply RealSetoid.real_eq_le.
        apply (RealSetoid.real_eq_plus_compat
                 (real_plus (cauchy_real_exp (real_opp (real_log u Hu)))
                            (real_opp real_one))
                 eps
                 (real_plus (real_inv_pos u Hu) (real_opp real_one))
                 eps).
        * apply (RealSetoid.real_eq_plus_compat
                   (cauchy_real_exp (real_opp (real_log u Hu)))
                   (real_opp real_one)
                   (real_inv_pos u Hu) (real_opp real_one)).
          -- exact HE.
          -- apply real_eq_refl.
        * apply real_eq_refl. }
  (* Stage 2: additive algebra. Add L on both sides:
     (-L)+L <= (I-1)+eps+L, the left side == 0 and the right side ==
     I-1+eps+L == L+eps-(1-I), reshaped pointwise by ring. *)
  assert (H2 : real_le (real_plus (real_opp (real_log u Hu))
                                  (real_log u Hu))
                       (real_plus (real_plus (real_plus (real_inv_pos u Hu)
                                                        (real_opp real_one))
                                             eps)
                                  (real_log u Hu))).
  { apply real_le_plus_compat.
    - exact H1.
    - apply real_le_refl. }
  apply real_le_trans with
    (real_plus (real_plus (real_opp (real_log u Hu)) (real_log u Hu))
               (real_plus real_one (real_opp (real_inv_pos u Hu)))).
  - (* 1-I == (-L+L)+(1-I): equality into the chain (pointwise identity) *)
    apply RealSetoid.real_eq_le.
    apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) k)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj (real_plus (real_opp (real_log u Hu)) (real_log u Hu))
                      (real_plus real_one (real_opp (real_inv_pos u Hu))) k)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj (real_opp (real_log u Hu)) (real_log u Hu) k)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) k)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_opp_proj (real_inv_pos u Hu) k)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_log u Hu) k)).
    setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
    ring.
  - apply real_le_trans with
      (real_plus
         (real_plus (real_plus (real_plus (real_inv_pos u Hu) (real_opp real_one))
                               eps)
                    (real_log u Hu))
         (real_plus real_one (real_opp (real_inv_pos u Hu)))).
    + apply real_le_plus_compat.
      * exact H2.
      * apply real_le_refl.
    + (* (I-1+eps+L)+(1-I) == L+eps: equality out of the chain
         (pointwise identity) *)
      apply RealSetoid.real_eq_le.
      apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
           (real_plus
              (real_plus (real_plus (real_inv_pos u Hu) (real_opp real_one))
                         eps)
              (real_log u Hu))
           (real_plus real_one (real_opp (real_inv_pos u Hu))) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
           (real_plus (real_plus (real_inv_pos u Hu) (real_opp real_one))
                      eps)
           (real_log u Hu) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
           (real_plus (real_inv_pos u Hu) (real_opp real_one)) eps k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (real_inv_pos u Hu) (real_opp real_one) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (real_log u Hu) eps k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_opp_proj (real_inv_pos u Hu) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_one k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
      ring.
Defined.

(* Bishop form (one-step direct connection through the Bishop completion
   lemma of the library). *)
Corollary evd_log_ge_inv_one_B : forall (u : Real) (Hu : real_lt real_zero u),
  real_le_b (real_plus real_one (real_opp (real_inv_pos u Hu)))
            (real_log u Hu).
Proof.
  intros u Hu. apply real_le_closure_b_one.
  intros eps Heps. exact (evd_log_ge_inv_one_eps u Hu eps Heps).
Defined.

(* log(1+x) >= x/(1+x) (eps form; instance of the main piece at u := 1+x
   plus a multiplicative identity reshape). *)
Theorem evd_log_one_plus_ge_inv_eps : forall (x : Real)
  (Hx1 : real_lt real_zero (real_plus real_one x))
  (eps : Real) (Heps : real_lt real_zero eps),
  real_le (real_mult x (real_inv_pos (real_plus real_one x) Hx1))
          (real_plus (real_log (real_plus real_one x) Hx1) eps).
Proof.
  intros x Hx1 eps Heps.
  pose proof (evd_log_ge_inv_one_eps (real_plus real_one x) Hx1 eps Heps) as H.
  apply real_le_trans with
    (real_plus real_one
               (real_opp (real_inv_pos (real_plus real_one x) Hx1))).
  - (* x*inv(1+x) == 1 - inv(1+x) (pointwise identity via (1+x)*inv == 1) *)
    apply RealSetoid.real_eq_le.
    apply real_eq_trans with
      (real_plus (real_mult (real_plus real_one x)
                            (real_inv_pos (real_plus real_one x) Hx1))
                 (real_opp (real_inv_pos (real_plus real_one x) Hx1))).
    + (* x*I == (1+x)*I - I: distributivity pointwise (no Q-inverse step) *)
      apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj x (real_inv_pos (real_plus real_one x) Hx1) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (real_mult (real_plus real_one x)
                                   (real_inv_pos (real_plus real_one x) Hx1))
                        (real_opp (real_inv_pos (real_plus real_one x) Hx1))
                        k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj (real_plus real_one x)
           (real_inv_pos (real_plus real_one x) Hx1) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one x k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_opp_proj (real_inv_pos (real_plus real_one x) Hx1) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
      ring.
    + (* (1+x)*I == 1 (inverse correctness) gives 1 - I overall *)
      apply (RealSetoid.real_eq_plus_compat
               (real_mult (real_plus real_one x)
                          (real_inv_pos (real_plus real_one x) Hx1))
               (real_opp (real_inv_pos (real_plus real_one x) Hx1))
               real_one
               (real_opp (real_inv_pos (real_plus real_one x) Hx1))).
      * exact (real_inv_pos_correct (real_plus real_one x) Hx1).
      * apply real_eq_refl.
  - exact H.
Defined.

(* Bishop form of the same bound. *)
Corollary evd_log_one_plus_ge_inv_B : forall (x : Real)
  (Hx1 : real_lt real_zero (real_plus real_one x)),
  real_le_b (real_mult x (real_inv_pos (real_plus real_one x) Hx1))
            (real_log (real_plus real_one x) Hx1).
Proof.
  intros x Hx1. apply real_le_closure_b_one.
  intros eps Heps. exact (evd_log_one_plus_ge_inv_eps x Hx1 eps Heps).
Defined.

(* ===== 2. exp upper-bound family ===== *)

(* Family base: x <= 0 gives e^x <= 1 (monotonicity + e^0 == 1). *)
Theorem evd_exp_le_one_of_le_zero : forall x : Real,
  real_le x real_zero -> real_le (cauchy_real_exp x) real_one.
Proof.
  intros x Hx.
  apply real_le_trans with (cauchy_real_exp real_zero).
  - exact (real_exp_le_mono x real_zero Hx).
  - apply RealSetoid.real_eq_le. exact cauchy_real_exp_zero.
Defined.

(* Bishop promotion: 0 < x < 1 gives e^x <=_B 1/(1-x) (direct connection
   through the plain-form library bound). *)
Theorem evd_exp_le_inv_one_minus_B : forall (x : Real)
  (Hx0 : real_lt real_zero x) (Hx1 : real_lt x real_one),
  real_le_b (cauchy_real_exp x)
            (real_inv_pos (real_plus real_one (real_opp x))
                          (real_lt_opp_plus x real_one Hx1)).
Proof.
  intros x Hx0 Hx1. apply real_le_to_le_b.
  exact (real_exp_le_inv_one_minus x Hx0 Hx1).
Defined.

(* ===== 3. Duality ring: the two cross-axis bridges ===== *)

(* Bridge A: the log-side lower family gives the exp-side "pre-inverse"
   Bishop bound: 1-t <=_B 1/e^t (0 < t < 1). Entirely additive algebra +
   evd_le_lt_double strictness. *)
Theorem evd_dual_log_ge_gives_exp_pre_inv_B :
  forall (t : Real) (Ht1 : real_lt real_zero t) (Ht2 : real_lt t real_one),
  real_le_b (real_plus real_one (real_opp t))
            (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t)).
Proof.
  intros t Ht1 Ht2. unfold real_le_b. intros d Hd.
  assert (Hh : real_lt real_zero
                 (real_mult d (real_inv_pos pnk_two pnk_two_pos))).
  { apply real_mult_positive.
    - exact Hd.
    - apply real_inv_pos_pos. }
  (* family instance: u := e^t (positivity on the spot), eps := d/2 *)
  pose proof (evd_log_ge_inv_one_eps (cauchy_real_exp t)
              (cauchy_real_exp_pos t)
              (real_mult d (real_inv_pos pnk_two pnk_two_pos)) Hh) as Hfam.
  (* log(e^t) == t reshapes the right member *)
  assert (Hfam' : real_le
                    (real_plus real_one
                       (real_opp (real_inv_pos (cauchy_real_exp t)
                                               (cauchy_real_exp_pos t))))
                    (real_plus t
                       (real_mult d (real_inv_pos pnk_two pnk_two_pos)))).
  { apply real_le_trans with
      (real_plus (real_log (cauchy_real_exp t) (cauchy_real_exp_pos t))
                 (real_mult d (real_inv_pos pnk_two pnk_two_pos))).
    - exact Hfam.
    - apply RealSetoid.real_eq_le.
      apply (RealSetoid.real_eq_plus_compat
               (real_log (cauchy_real_exp t) (cauchy_real_exp_pos t))
               (real_mult d (real_inv_pos pnk_two pnk_two_pos))
               t
               (real_mult d (real_inv_pos pnk_two pnk_two_pos))).
      + exact (log_inv_exp_neg_thm t (cauchy_real_exp_pos t)).
      + apply real_eq_refl. }
  (* additive algebra: add W := 1/e^t + (-t) on both sides *)
  assert (Hstep : real_le (real_plus real_one (real_opp t))
                          (real_plus (real_inv_pos (cauchy_real_exp t)
                                                   (cauchy_real_exp_pos t))
                                     (real_mult d
                                        (real_inv_pos pnk_two pnk_two_pos)))).
  { apply real_le_trans with
      (real_plus (real_plus real_one
                             (real_opp (real_inv_pos (cauchy_real_exp t)
                                                     (cauchy_real_exp_pos t))))
                 (real_plus (real_inv_pos (cauchy_real_exp t)
                                         (cauchy_real_exp_pos t))
                            (real_opp t))).
    - apply RealSetoid.real_eq_le.
      apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_opp t) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
           (real_plus real_one
              (real_opp (real_inv_pos (cauchy_real_exp t)
                                      (cauchy_real_exp_pos t))))
           (real_plus (real_inv_pos (cauchy_real_exp t)
                                    (cauchy_real_exp_pos t))
                      (real_opp t)) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj real_one
           (real_opp (real_inv_pos (cauchy_real_exp t)
                                   (cauchy_real_exp_pos t))) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (real_inv_pos (cauchy_real_exp t)
                                      (cauchy_real_exp_pos t))
                        (real_opp t) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_opp_proj (real_inv_pos (cauchy_real_exp t)
                                     (cauchy_real_exp_pos t)) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj t k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
      ring.
    - apply real_le_trans with
        (real_plus (real_plus t
                               (real_mult d
                                  (real_inv_pos pnk_two pnk_two_pos)))
                   (real_plus (real_inv_pos (cauchy_real_exp t)
                                            (cauchy_real_exp_pos t))
                              (real_opp t))).
      + apply real_le_plus_compat.
        * exact Hfam'.
        * apply real_le_refl.
      + apply RealSetoid.real_eq_le.
        apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj (real_plus t (real_mult d (real_inv_pos pnk_two pnk_two_pos)))
             (real_plus (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t))
                        (real_opp t)) k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj t (real_mult d (real_inv_pos pnk_two pnk_two_pos)) k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t))
             (real_opp t) k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t))
             (real_mult d (real_inv_pos pnk_two pnk_two_pos)) k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj t k)).
        ring. }
  (* strictness: h+h == d (order algebra: distributivity +
     inv2+inv2 == 2*inv2 == 1) + evd_le_lt_double *)
  assert (Hhd : real_eq (real_plus
                           (real_mult d (real_inv_pos pnk_two pnk_two_pos))
                           (real_mult d (real_inv_pos pnk_two pnk_two_pos)))
                        d).
  { apply real_eq_trans with
      (real_mult d
                 (real_plus (real_inv_pos pnk_two pnk_two_pos)
                            (real_inv_pos pnk_two pnk_two_pos))).
    - apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
           (real_mult d (real_inv_pos pnk_two pnk_two_pos))
           (real_mult d (real_inv_pos pnk_two pnk_two_pos)) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj d
           (real_plus (real_inv_pos pnk_two pnk_two_pos)
                      (real_inv_pos pnk_two pnk_two_pos)) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj
           (real_inv_pos pnk_two pnk_two_pos)
           (real_inv_pos pnk_two pnk_two_pos) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj d (real_inv_pos pnk_two pnk_two_pos) k)).
      ring.
    - apply real_eq_trans with
        (real_mult d (real_mult pnk_two (real_inv_pos pnk_two pnk_two_pos))).
      + apply (RealSetoid.real_eq_mult_compat d
                 (real_plus (real_inv_pos pnk_two pnk_two_pos)
                            (real_inv_pos pnk_two pnk_two_pos))
                 d
                 (real_mult pnk_two (real_inv_pos pnk_two pnk_two_pos))).
        * apply real_eq_refl.
        * apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_plus_proj
               (real_inv_pos pnk_two pnk_two_pos)
               (real_inv_pos pnk_two pnk_two_pos) k)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_mult_proj pnk_two
               (real_inv_pos pnk_two pnk_two_pos) k)).
          setoid_rewrite (qeqT_imp_qeq _ _ (pnk_two_proj k)).
          ring.
      + apply real_eq_trans with (real_mult d real_one).
        * apply (RealSetoid.real_eq_mult_compat d
                   (real_mult pnk_two (real_inv_pos pnk_two pnk_two_pos))
                   d
                   real_one).
          -- apply real_eq_refl.
          -- exact (real_inv_pos_correct pnk_two pnk_two_pos).
        * apply real_mult_one. }
  apply (real_lt_eq_lt (real_plus real_one (real_opp t))
                       (real_plus (real_inv_pos (cauchy_real_exp t)
                                                (cauchy_real_exp_pos t))
                                  (real_plus
                                     (real_mult d
                                        (real_inv_pos pnk_two pnk_two_pos))
                                     (real_mult d
                                        (real_inv_pos pnk_two pnk_two_pos))))
                       (real_plus (real_inv_pos (cauchy_real_exp t)
                                                (cauchy_real_exp_pos t)) d)).
  - exact (evd_le_lt_double (real_plus real_one (real_opp t))
             (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t))
             (real_mult d (real_inv_pos pnk_two pnk_two_pos)) Hh Hstep).
  - apply (RealSetoid.real_eq_plus_compat
             (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t))
             (real_plus
                (real_mult d (real_inv_pos pnk_two pnk_two_pos))
                (real_mult d (real_inv_pos pnk_two pnk_two_pos)))
             (real_inv_pos (cauchy_real_exp t) (cauchy_real_exp_pos t))
             d).
    + apply real_eq_refl.
    + exact Hhd.
Defined.

(* Bridge B: the exp-side family (Or form) gives the log-side family
   (Or form), the u >= 1 branch. Route: t := 1 - inv(u) in (0,1);
   exp-side gives e^t <= inv(1-t) == u, then the strict branch goes
   through log strict monotonicity and the equality branch through
   exp injectivity (evd_exp_inj + evd_log_ext). *)
Theorem evd_dual_exp_le_gives_log_ge :
  forall (Hexp : forall (t : Real) (Ht1 : real_lt real_zero t)
                                            (Ht2 : real_lt t real_one),
            real_le (cauchy_real_exp t)
                    (real_inv_pos (real_plus real_one (real_opp t))
                                  (real_lt_opp_plus t real_one Ht2)))
  (u : Real) (Hu : real_lt real_zero u) (Hu1 : real_le real_one u),
  real_le (real_plus real_one (real_opp (real_inv_pos u Hu)))
          (real_log u Hu).
Proof.
  intros Hexp u Hu Hu1. unfold real_le in Hu1.
  destruct Hu1 as [Hult | Hueq].
  - (* 1 < u branch *)
    pose proof (real_inv_pos_pos u Hu) as HIUp.
    (* inv u < 1 *)
    assert (HIU1 : real_lt (real_inv_pos u Hu) real_one).
    { apply (real_lt_eq_lt (real_inv_pos u Hu)
                           (real_inv_pos real_one real_lt_zero_one) real_one).
      - exact (real_inv_pos_lt_contra real_one u real_lt_zero_one Hu Hult).
      - exact evd_inv_one. }
    (* t := 1 - inv u in (0,1) *)
    assert (Ht1 : real_lt real_zero (real_plus real_one (real_opp (real_inv_pos u Hu))))
      by exact (real_lt_opp_plus (real_inv_pos u Hu) real_one HIU1).
    assert (Ht2 : real_lt (real_plus real_one (real_opp (real_inv_pos u Hu)))
                          real_one).
    { destruct (evd_lt_opp_flip (real_inv_pos u Hu) HIUp)
        as [mu [Hmu [N HN]]].
      exists mu. split.
      - exact Hmu.
      - exists N. intros n Hn. apply Qlt_to_QltT.
        apply (Qlt_le_trans mu
                 (projT1 real_zero n - projT1 (real_opp (real_inv_pos u Hu)) n)).
        + exact (QltT_to_Qlt mu
                   (projT1 real_zero n
                      - projT1 (real_opp (real_inv_pos u Hu)) n) (HN n Hn)).
        + apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) n)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_opp_proj (real_inv_pos u Hu) n)).
          setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj n)).
          setoid_rewrite (qeqT_imp_qeq _ _ (pnk_zero_proj n)).
          ring. }
    (* exp family at t: e^t <= inv(1-t); 1-t == inv u, inv(inv u) == u *)
    assert (Hkey : real_le (cauchy_real_exp
                              (real_plus real_one
                                         (real_opp (real_inv_pos u Hu)))) u).
    { assert (Hst := Hexp (real_plus real_one (real_opp (real_inv_pos u Hu)))
                          Ht1 Ht2).
      apply real_le_trans with
        (real_inv_pos (real_plus real_one
                                 (real_opp (real_plus real_one
                                                      (real_opp (real_inv_pos u Hu)))))
                      (real_lt_opp_plus (real_plus real_one
                                                   (real_opp (real_inv_pos u Hu)))
                                        real_one Ht2)).
      - exact Hst.
      - apply RealSetoid.real_eq_le.
        apply real_eq_trans with
          (real_inv_pos (real_inv_pos u Hu) (real_inv_pos_pos u Hu)).
        + apply real_inv_pos_ext.
          apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_plus_proj real_one
               (real_opp (real_plus real_one (real_opp (real_inv_pos u Hu)))) k)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_opp_proj (real_plus real_one (real_opp (real_inv_pos u Hu))) k)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) k)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_opp_proj (real_inv_pos u Hu) k)).
          setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
          ring.
        + exact (evd_inv_inv u Hu). }
    unfold real_le in Hkey. destruct Hkey as [Hkeylt | Hkeyeq].
    + (* strict branch: log strict monotonicity *)
      apply real_le_trans with
        (real_log (cauchy_real_exp
                     (real_plus real_one (real_opp (real_inv_pos u Hu))))
                  (cauchy_real_exp_pos
                     (real_plus real_one (real_opp (real_inv_pos u Hu))))).
      * apply RealSetoid.real_eq_le.
        apply real_eq_trans with
          (real_plus real_one (real_opp (real_inv_pos u Hu))).
        -- apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
           setoid_rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) k)).
           setoid_rewrite (qeqT_imp_qeq _ _
             (real_opp_proj (real_inv_pos u Hu) k)).
           setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
           ring.
        -- apply real_eq_sym.
           exact (log_inv_exp_neg_thm
                    (real_plus real_one (real_opp (real_inv_pos u Hu)))
                    (cauchy_real_exp_pos
                       (real_plus real_one (real_opp (real_inv_pos u Hu))))).
      * unfold real_le. left.
        apply real_log_lt_mono. exact Hkeylt.
    + (* equality branch: log u == log(e^t) == t == 1 - inv u *)
      assert (Hlogu : real_eq (real_log u Hu)
                              (real_log
                                 (cauchy_real_exp
                                    (real_plus real_one
                                                 (real_opp (real_inv_pos u Hu))))
                                 (cauchy_real_exp_pos
                                    (real_plus real_one
                                                 (real_opp (real_inv_pos u Hu)))))).
      { apply evd_log_ext. exact (real_eq_sym _ _ Hkeyeq). }
      apply RealSetoid.real_eq_le.
      apply real_eq_trans with
        (real_log (cauchy_real_exp
                     (real_plus real_one (real_opp (real_inv_pos u Hu))))
                  (cauchy_real_exp_pos
                     (real_plus real_one (real_opp (real_inv_pos u Hu))))).
      * apply real_eq_trans with
          (real_plus real_one (real_opp (real_inv_pos u Hu))).
      { apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj real_one (real_opp (real_inv_pos u Hu)) k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_opp_proj (real_inv_pos u Hu) k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
        ring. }
      { exact (real_eq_sym _ _
                 (log_inv_exp_neg_thm
                    (real_plus real_one (real_opp (real_inv_pos u Hu)))
                    (cauchy_real_exp_pos
                       (real_plus real_one
                                    (real_opp (real_inv_pos u Hu)))))). }
      * exact (real_eq_sym _ _ Hlogu).

  - (* u == 1 branch: both sides collapse to zero *)
    assert (Hinv1 : real_eq (real_inv_pos u Hu)
                            (real_inv_pos real_one real_lt_zero_one)).
    { apply real_inv_pos_ext. apply real_eq_sym. exact Hueq. }
    assert (Hlog1 : real_eq (real_log u Hu)
                            (real_log real_one real_lt_zero_one)).
    { apply evd_log_ext. apply real_eq_sym. exact Hueq. }
    apply RealSetoid.real_eq_le.
    apply real_eq_trans with real_zero.
    + (* 1 - inv u == 0: compat chain (refl + the opp_compat of Hinv1 +
         the pointwise collapse) *)
      apply real_eq_trans with (real_plus real_one (real_opp real_one)).
      * apply (RealSetoid.real_eq_plus_compat real_one
                 (real_opp (real_inv_pos u Hu))
                 real_one
                 (real_opp real_one)).
        -- apply real_eq_refl.
        -- apply real_eq_trans with
             (real_opp (real_inv_pos real_one real_lt_zero_one)).
           ++ exact (RealSetoid.real_eq_opp_compat
                       (real_inv_pos u Hu)
                       (real_inv_pos real_one real_lt_zero_one)
                       Hinv1).
           ++ exact (RealSetoid.real_eq_opp_compat
                       (real_inv_pos real_one real_lt_zero_one)
                       real_one
                       evd_inv_one).
      * apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj real_one (real_opp real_one) k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_one k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (pnk_zero_proj k)).
        ring.
    + apply real_eq_sym.
      apply real_eq_trans with (real_log real_one real_lt_zero_one).
      * exact Hlog1.
      * exact (log_inv_one_thm real_lt_zero_one).
Defined.

(* ===== 4. The evd lower bound x pnk upper bound sandwich
   (three-constant engine interface) ===== *)

(* Bishop left-multiplication-by-a-positive amplifier (the Bishop-form
   promotion of real_mult_lt_compat_l, half-slack eps balancing) --
   the common interface of the sandwich and later consumers. *)
Lemma evd_le_b_mult_pos_l : forall a b c : Real,
  real_le_b a b -> real_lt real_zero c ->
  real_le_b (real_mult c a) (real_mult c b).
Proof.
  intros a b c Hab Hc. unfold real_le_b in *. intros d Hd.
  assert (Hic : real_lt real_zero (real_inv_pos c Hc))
    by apply real_inv_pos_pos.
  (* Hab at eps := d*inv(c) *)
  pose proof (Hab (real_mult d (real_inv_pos c Hc))
              (real_mult_positive d (real_inv_pos c Hc) Hd Hic)) as Hlt0.
  assert (Hlt1 : real_lt (real_mult c a)
                         (real_mult c (real_plus b
                            (real_mult d (real_inv_pos c Hc))))).
  { exact (real_mult_lt_compat_l _ _ c Hlt0 Hc). }
  (* right reshape: c*(b + d*inv c) == c*b + d (distributivity pointwise +
     the inverse-correctness order chain) *)
  assert (Hcd : real_eq (real_mult c (real_mult d (real_inv_pos c Hc))) d).
  { apply real_eq_trans with
      (real_mult d (real_mult c (real_inv_pos c Hc))).
    - apply real_eq_trans with
        (real_mult (real_mult c d) (real_inv_pos c Hc)).
      + apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_mult_proj c
             (real_mult d (real_inv_pos c Hc)) k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_mult_proj
             (real_mult c d) (real_inv_pos c Hc) k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj c d k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_mult_proj d (real_inv_pos c Hc) k)).
        ring.
      + apply real_eq_trans with
          (real_mult (real_mult d c) (real_inv_pos c Hc)).
        * apply (RealSetoid.real_eq_mult_compat
                   (real_mult c d) (real_inv_pos c Hc)
                   (real_mult d c) (real_inv_pos c Hc)).
          -- apply real_mult_comm.
          -- apply real_eq_refl.
        * apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_mult_proj
               (real_mult d c) (real_inv_pos c Hc) k)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_mult_proj d
               (real_mult c (real_inv_pos c Hc)) k)).
          setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj d c k)).
          setoid_rewrite (qeqT_imp_qeq _ _
            (real_mult_proj c (real_inv_pos c Hc) k)).
          ring.
    - apply real_eq_trans with (real_mult d real_one).
      + apply (RealSetoid.real_eq_mult_compat d
                 (real_mult c (real_inv_pos c Hc))
                 d
                 real_one).
        * apply real_eq_refl.
        * exact (real_inv_pos_correct c Hc).
      + apply real_mult_one. }
  apply (real_lt_eq_lt (real_mult c a)
                       (real_mult c (real_plus b
                          (real_mult d (real_inv_pos c Hc))))
                       (real_plus (real_mult c b) d)).
  - exact Hlt1.
  - apply real_eq_trans with
      (real_plus (real_mult c b)
                 (real_mult c (real_mult d (real_inv_pos c Hc)))).
    + apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj c
           (real_plus b (real_mult d (real_inv_pos c Hc))) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj b (real_mult d (real_inv_pos c Hc)) k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (real_mult c b)
           (real_mult c (real_mult d (real_inv_pos c Hc))) k)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj c b k)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj c
           (real_mult d (real_inv_pos c Hc)) k)).
      ring.
    + apply (RealSetoid.real_eq_plus_compat (real_mult c b)
               (real_mult c (real_mult d (real_inv_pos c Hc)))
               (real_mult c b) d).
      * apply real_eq_refl.
      * exact Hcd.
Defined.

(* Sandwich upper side: pnk_core at (1+x), direct instance (no dressing). *)
Corollary evd_log_one_plus_pnk_upper_B : forall (x : Real)
  (Hx1 : real_lt real_zero (real_plus real_one x)),
  real_le_b (real_mult (real_plus (real_plus real_one x) real_one)
                       (real_mult pnk_two
                                  (real_log (real_plus real_one x) Hx1)))
            (real_mult (real_plus (real_plus real_one x) (real_opp real_one))
                       (real_plus (real_plus real_one x) pnk_three)).
Proof.
  intros x Hx1. exact (pnk_core (real_plus real_one x) Hx1).
Defined.

(* Sandwich interval piece: 0 < 1+x gives
   (x+2)*2*(x/(1+x)) <=_B (x+2)*2*log(1+x) <=_B x(x+4)
   -- evd lower bound (left-multiplied) x pnk upper bound, with the
   middle quantity explicit in the chain. *)
Corollary evd_log_one_plus_sandwich_B : forall (x : Real)
  (Hx1 : real_lt real_zero (real_plus real_one x)),
  real_le_b (real_mult (real_plus (real_plus real_one x) real_one)
                       (real_mult pnk_two
                          (real_mult x
                             (real_inv_pos (real_plus real_one x) Hx1))))
            (real_mult (real_plus (real_plus real_one x) (real_opp real_one))
                       (real_plus (real_plus real_one x) pnk_three)).
Proof.
  intros x Hx1.
  apply (real_le_b_trans
           (real_mult (real_plus (real_plus real_one x) real_one)
                      (real_mult pnk_two
                         (real_mult x
                            (real_inv_pos (real_plus real_one x) Hx1))))
           (real_mult (real_plus (real_plus real_one x) real_one)
                      (real_mult pnk_two
                                 (real_log (real_plus real_one x) Hx1)))).
  - apply evd_le_b_mult_pos_l.
    + apply evd_le_b_mult_pos_l.
      * apply evd_log_one_plus_ge_inv_B.
      * exact pnk_two_pos.
    + apply (real_lt_eq_lt real_zero
               (real_plus real_one (real_plus real_one x))
               (real_plus (real_plus real_one x) real_one)).
      * exact (real_one_plus_pos (real_plus real_one x) Hx1).
      * apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj real_one (real_plus real_one x) k)).
        setoid_rewrite (qeqT_imp_qeq _ _
          (real_plus_proj (real_plus real_one x) real_one k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one x k)).
        setoid_rewrite (qeqT_imp_qeq _ _ (pnk_one_proj k)).
        ring.
  - apply evd_log_one_plus_pnk_upper_B.
Defined.

(* ===== 5. Assumption audit ===== *)
Print Assumptions evd_inv_one.
Print Assumptions evd_inv_inv.
Print Assumptions evd_exp_inj.
Print Assumptions evd_log_ext.
Print Assumptions evd_lt_opp_flip.
Print Assumptions evd_le_lt_double.
Print Assumptions evd_log_ge_inv_one_eps.
Print Assumptions evd_log_ge_inv_one_B.
Print Assumptions evd_log_one_plus_ge_inv_eps.
Print Assumptions evd_log_one_plus_ge_inv_B.
Print Assumptions evd_exp_le_one_of_le_zero.
Print Assumptions evd_exp_le_inv_one_minus_B.
Print Assumptions evd_dual_log_ge_gives_exp_pre_inv_B.
Print Assumptions evd_dual_exp_le_gives_log_ge.
Print Assumptions evd_le_b_mult_pos_l.
Print Assumptions evd_log_one_plus_pnk_upper_B.
Print Assumptions evd_log_one_plus_sandwich_B.
