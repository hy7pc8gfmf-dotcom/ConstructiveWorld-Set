(* ========================================================================= *)
(* Module   : abl_div_fdiv2_skeleton                                        *)
(* Mission. Generic two-point f-divergence skeleton parameterized over      *)
(*   ratio data, explicit function values, and linear-support positivity    *)
(*   certificates: nonnegativity (df2_j_nonneg) and an upper bound by the   *)
(*   ratio-form chi-square divergence (df2_j_le_cs), instantiated to        *)
(*   chi-square, two-point KL divergence, and squared Hellinger distance.   *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, PinskerTwoPoint,            *)
(*   UpRealLeB, UpRealLeB2, UpRealLeB3, G07_KLWall, G08_Gibbs,              *)
(*   UpReqTrainingEquiv, UpReqPinskerTransport, abl_div_chisq_twopoint,     *)
(*   abl_div_kl_chisq_twopoint, abl_div_hellinger_twopoint; Stdlib          *)
(*   QArith.Qring, QArith.Qfield.                                           *)
(* References. Csiszar f-divergence for binary distributions; two-point     *)
(*   chi-square, KL, and Hellinger instances in the companion modules.      *)
(* Constructivity. Fully constructive on the Set-sorted Real carrier:       *)
(*   equality (real_eq), strict order (real_lt), and Bishop non-strict      *)
(*   order (real_le_b) live in Set over decidable QeqT/QltT predicates;     *)
(*   zero Prop statements and zero Prop components inside Set carriers;     *)
(*   convexity is expressed via explicit linear-support inequalities        *)
(*   without derivatives or case splits; all Definitions are transparent    *)
(*   and all Lemma/Theorem/Corollary terms close with Defined (no Qed);     *)
(*   zero external assumptions and zero unproved obligations.               *)
(* Build. rocq c -native-compiler no -q -Q <library-root> ""                *)
(*   abl_div_fdiv2_skeleton.v                                               *)
(* ========================================================================= *)

From Stdlib Require Import QArith.Qring QArith.Qfield.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import PinskerTwoPoint.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import UpRealLeB3.
Require Import G07_KLWall.
Require Import G08_Gibbs.
Require Import UpReqTrainingEquiv.
Require Import UpReqPinskerTransport.
Require Import abl_div_chisq_twopoint.
Require Import abl_div_kl_chisq_twopoint.
Require Import abl_div_hellinger_twopoint.

(* ---- 0. Generic support lemmas: unit scaling cancellation ---- *)

(* Unit cancellation: w * u == 1 implies w * (D * u) == D. *)
Lemma df2_unit_scale : forall (w u D : Real),
  real_eq (real_mult w u) real_one ->
  real_eq (real_mult w (real_mult D u)) D.
Proof.
  intros w u D Hu.
  apply (real_eq_trans
           (real_mult w (real_mult D u))
           (real_mult D (real_mult w u))
           D).
  - apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    repeat match goal with [ x : Real |- _ ] => destruct x end.
    cbn [projT1 real_plus real_mult real_opp real_one real_zero]. ring.
  - apply (real_eq_trans
             (real_mult D (real_mult w u))
             (real_mult D real_one)
             D).
    + apply (RealSetoid.real_eq_mult_compat D (real_mult w u) D real_one
               (real_eq_refl D) Hu).
    + apply real_mult_one.
Defined.

(* Squared unit cancellation: w * u == 1 implies w * ((D * u) * (D * u)) == (D * D) * u. *)
Lemma df2_unit_scale_sq : forall (w u D : Real),
  real_eq (real_mult w u) real_one ->
  real_eq (real_mult w (real_mult (real_mult D u) (real_mult D u)))
          (real_mult (real_mult D D) u).
Proof.
  intros w u D Hu.
  apply (real_eq_trans
           (real_mult w (real_mult (real_mult D u) (real_mult D u)))
           (real_mult (real_mult (real_mult D D) u) (real_mult w u))
           (real_mult (real_mult D D) u)).
  - apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    repeat match goal with [ x : Real |- _ ] => destruct x end.
    cbn [projT1 real_plus real_mult real_opp real_one real_zero]. ring.
  - apply (real_eq_trans
             (real_mult (real_mult (real_mult D D) u) (real_mult w u))
             (real_mult (real_mult (real_mult D D) u) real_one)
             (real_mult (real_mult D D) u)).
    + apply (RealSetoid.real_eq_mult_compat
               (real_mult (real_mult D D) u) (real_mult w u)
               (real_mult (real_mult D D) u) real_one
               (real_eq_refl (real_mult (real_mult D D) u)) Hu).
    + apply real_mult_one.
Defined.

(* ---- 0.5. Vanishing linear-support sum under normalization ---- *)

Lemma df2_care_sum_zero : forall (q s s' cdown : Real),
  real_eq (real_plus (real_mult q s) (real_mult (p2_one_minus q) s')) real_one ->
  real_eq (real_plus
             (real_mult q (real_mult cdown (real_plus s (real_opp real_one))))
             (real_mult (p2_one_minus q)
                        (real_mult cdown (real_plus s' (real_opp real_one)))))
          real_zero.
Proof.
  intros q s s' cdown Hnorm.
  apply (real_eq_trans
           (real_plus
              (real_mult q (real_mult cdown (real_plus s (real_opp real_one))))
              (real_mult (p2_one_minus q)
                         (real_mult cdown (real_plus s' (real_opp real_one)))))
           (real_mult cdown
              (real_plus
                 (real_plus (real_mult q s) (real_mult (p2_one_minus q) s'))
                 (real_opp real_one)))
           real_zero).
  - apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    repeat match goal with [ x : Real |- _ ] => destruct x end.
    cbn [projT1 p2_one_minus real_plus real_mult real_opp real_one real_zero].
    ring.
  - apply (real_eq_trans
             (real_mult cdown
                (real_plus
                   (real_plus (real_mult q s) (real_mult (p2_one_minus q) s'))
                   (real_opp real_one)))
             (real_mult cdown (real_plus real_one (real_opp real_one)))
             real_zero).
    + apply (RealSetoid.real_eq_mult_compat cdown
               (real_plus
                  (real_plus (real_mult q s) (real_mult (p2_one_minus q) s'))
                  (real_opp real_one))
               cdown
               (real_plus real_one (real_opp real_one))).
      * apply real_eq_refl.
      * apply (RealSetoid.real_eq_plus_compat
                 (real_plus (real_mult q s) (real_mult (p2_one_minus q) s'))
                 (real_opp real_one)
                 real_one (real_opp real_one)).
        -- exact Hnorm.
        -- apply real_eq_refl.
    + apply (real_eq_trans
               (real_mult cdown (real_plus real_one (real_opp real_one)))
               (real_mult cdown real_zero)
               real_zero).
      * apply (RealSetoid.real_eq_mult_compat cdown
                 (real_plus real_one (real_opp real_one)) cdown real_zero
                 (real_eq_refl cdown) (real_plus_opp real_one)).
      * exact (real_mult_zero cdown).
Defined.

(* ============================================================ *)
(* ---- 1. Section FDivTwoPoint: generic two-point f-divergence ---- *)
(* ============================================================ *)

Section FDivTwoPoint.

(* Weight q and ratio values s, s' satisfying q * s + (1 - q) * s' == 1
   (abstracting s := p / q and s' := (1 - p) / (1 - q)). *)
Variable q s s' : Real.
Variable Hq  : real_lt real_zero q.
Variable Hq1 : real_lt real_zero (p2_one_minus q).
Variable Hs  : real_lt real_zero s.
Variable Hs1 : real_lt real_zero s'.
Variable Hnorm : real_eq (real_plus (real_mult q s)
                                    (real_mult (p2_one_minus q) s'))
                        real_one.

(* Three explicit values of the generator: fa := f(s), fb := f(s'), f1 := f(1). *)
Variable fa fb f1 : Real.
Variable Hf1 : real_eq f1 real_zero.

(* Constructive linear lower support at s and s':
   cdown * (u - 1) <=_B f(u) in Bishop non-strict order. *)
Variable cdown : Real.
Variable Hlow_s  : real_le_b (real_mult cdown (real_plus s (real_opp real_one))) fa.
Variable Hlow_s1 : real_le_b (real_mult cdown (real_plus s' (real_opp real_one))) fb.

(* ---- 1.1. Carrier definitions ---- *)

Definition df2_j : Real :=
  real_plus (real_mult q fa) (real_mult (p2_one_minus q) fb).

(* Ratio-form chi-square divergence (with p := q * s, free of inverses). *)
Definition df2_cs_inst : Real :=
  real_plus (real_mult q (real_mult (real_plus s (real_opp real_one))
                                    (real_plus s (real_opp real_one))))
            (real_mult (p2_one_minus q)
                       (real_mult (real_plus s' (real_opp real_one))
                                  (real_plus s' (real_opp real_one)))).

(* ---- 1.2. Generic Theorem 1: J_f >=_B 0 ---- *)

Theorem df2_j_nonneg : real_le_b real_zero df2_j.
Proof.
  assert (T1 : real_le_b
                 (real_mult q (real_mult cdown (real_plus s (real_opp real_one))))
                 (real_mult q fa)).
  { exact (leb3_le_b_pos_scale_l
             (real_mult cdown (real_plus s (real_opp real_one))) fa q Hlow_s Hq). }
  assert (T2 : real_le_b
                 (real_mult (p2_one_minus q)
                            (real_mult cdown (real_plus s' (real_opp real_one))))
                 (real_mult (p2_one_minus q) fb)).
  { exact (leb3_le_b_pos_scale_l
             (real_mult cdown (real_plus s' (real_opp real_one))) fb
             (p2_one_minus q) Hlow_s1 Hq1). }
  assert (HS : real_le_b
                 (real_plus
                    (real_mult q (real_mult cdown (real_plus s (real_opp real_one))))
                    (real_mult (p2_one_minus q)
                               (real_mult cdown (real_plus s' (real_opp real_one)))))
                 (real_plus (real_mult q fa) (real_mult (p2_one_minus q) fb))).
  { exact (real_le_b_plus_compat
             (real_mult q (real_mult cdown (real_plus s (real_opp real_one))))
             (real_mult q fa)
             (real_mult (p2_one_minus q)
                        (real_mult cdown (real_plus s' (real_opp real_one))))
             (real_mult (p2_one_minus q) fb) T1 T2). }
  assert (HEQ := df2_care_sum_zero q s s' cdown Hnorm).
  exact (leb3_le_b_eq_l
           (real_plus
              (real_mult q (real_mult cdown (real_plus s (real_opp real_one))))
              (real_mult (p2_one_minus q)
                         (real_mult cdown (real_plus s' (real_opp real_one)))))
           real_zero df2_j HEQ HS).
Defined.

(* ---- 1.3. Generic Theorem 2: excess upper bound by ratio-form chi-square ---- *)

Variable cup : Real.
Variable Hup_s  : real_le_b
                    (real_plus (real_mult q fa)
                               (real_opp (real_mult q
                                            (real_mult cup (real_plus s (real_opp real_one))))))
                    (real_mult q (real_mult (real_plus s (real_opp real_one))
                                            (real_plus s (real_opp real_one)))).
Variable Hup_s1 : real_le_b
                    (real_plus (real_mult (p2_one_minus q) fb)
                               (real_opp (real_mult (p2_one_minus q)
                                                    (real_mult cup (real_plus s' (real_opp real_one))))))
                    (real_mult (p2_one_minus q)
                               (real_mult (real_plus s' (real_opp real_one))
                                          (real_plus s' (real_opp real_one)))).

Theorem df2_j_le_cs :
  real_le_b
    (real_plus
       (real_plus (real_mult q fa)
                  (real_opp (real_mult q
                               (real_mult cup (real_plus s (real_opp real_one))))))
       (real_plus (real_mult (p2_one_minus q) fb)
                  (real_opp (real_mult (p2_one_minus q)
                                       (real_mult cup (real_plus s' (real_opp real_one)))))))
    df2_cs_inst.
Proof.
  exact (real_le_b_plus_compat
           (real_plus (real_mult q fa)
                      (real_opp (real_mult q
                                   (real_mult cup (real_plus s (real_opp real_one))))))
           (real_mult q (real_mult (real_plus s (real_opp real_one))
                                   (real_plus s (real_opp real_one))))
           (real_plus (real_mult (p2_one_minus q) fb)
                      (real_opp (real_mult (p2_one_minus q)
                                           (real_mult cup (real_plus s' (real_opp real_one))))))
           (real_mult (p2_one_minus q)
                      (real_mult (real_plus s' (real_opp real_one))
                                 (real_plus s' (real_opp real_one))))
           Hup_s Hup_s1).
Defined.

End FDivTwoPoint.

(* ============================================================ *)
(* ---- 2. Ratio instantiation and chi-square instance ----     *)
(* ============================================================ *)

(* ---- 2.0. Normalization for s := p / q and s' := (1 - p) / (1 - q) ---- *)

Lemma df2_norm_inst : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (real_plus
             (real_mult q (real_mult p (real_inv_pos q Hq)))
             (real_mult (p2_one_minus q)
                        (real_mult (p2_one_minus p)
                                   (real_inv_pos (p2_one_minus q) Hq1))))
          real_one.
Proof.
  intros p q Hp Hq Hp1 Hq1.
  apply (real_eq_trans
           (real_plus
              (real_mult q (real_mult p (real_inv_pos q Hq)))
              (real_mult (p2_one_minus q)
                         (real_mult (p2_one_minus p)
                                    (real_inv_pos (p2_one_minus q) Hq1))))
           (real_plus p (p2_one_minus p))
           real_one).
  - apply (RealSetoid.real_eq_plus_compat
             (real_mult q (real_mult p (real_inv_pos q Hq)))
             (real_mult (p2_one_minus q)
                        (real_mult (p2_one_minus p)
                                   (real_inv_pos (p2_one_minus q) Hq1)))
             p (p2_one_minus p)).
    + exact (df2_unit_scale q (real_inv_pos q Hq) p
               (real_inv_pos_correct q Hq)).
    + exact (df2_unit_scale (p2_one_minus q)
               (real_inv_pos (p2_one_minus q) Hq1) (p2_one_minus p)
               (real_inv_pos_correct (p2_one_minus q) Hq1)).
  - apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    repeat match goal with [ x : Real |- _ ] => destruct x end.
    cbn [projT1 p2_one_minus real_plus real_mult real_opp real_one real_zero].
    ring.
Defined.

(* ---- 2.0b. Ratio-shift identities: (x * inv y) - 1 == (x - y) * inv y ---- *)

Lemma df2_ratio_minus_one_eq : forall (p q : Real) (Hq : real_lt real_zero q),
  real_eq (real_plus (real_mult p (real_inv_pos q Hq)) (real_opp real_one))
          (real_mult (real_plus p (real_opp q)) (real_inv_pos q Hq)).
Proof.
  intros p q Hq.
  apply (real_eq_trans
           (real_plus (real_mult p (real_inv_pos q Hq)) (real_opp real_one))
           (real_plus (real_mult p (real_inv_pos q Hq))
                      (real_opp (real_mult q (real_inv_pos q Hq))))
           (real_mult (real_plus p (real_opp q)) (real_inv_pos q Hq))).
  - apply (RealSetoid.real_eq_plus_compat
             (real_mult p (real_inv_pos q Hq)) (real_opp real_one)
             (real_mult p (real_inv_pos q Hq))
             (real_opp (real_mult q (real_inv_pos q Hq)))).
    + apply real_eq_refl.
    + apply (RealSetoid.real_eq_opp_compat real_one
               (real_mult q (real_inv_pos q Hq))).
      apply real_eq_sym. exact (real_inv_pos_correct q Hq).
  - (remember (real_inv_pos q Hq) as iq; d2_ring_eq).
Defined.

Lemma df2_ratio1_minus_one_eq : forall (p q : Real)
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (real_plus (real_mult (p2_one_minus p)
                                (real_inv_pos (p2_one_minus q) Hq1))
                     (real_opp real_one))
          (real_mult (real_plus (p2_one_minus p) (real_opp (p2_one_minus q)))
                     (real_inv_pos (p2_one_minus q) Hq1)).
Proof.
  intros p q Hq1.
  apply (real_eq_trans
           (real_plus (real_mult (p2_one_minus p)
                                 (real_inv_pos (p2_one_minus q) Hq1))
                      (real_opp real_one))
           (real_plus (real_mult (p2_one_minus p)
                                 (real_inv_pos (p2_one_minus q) Hq1))
                      (real_opp (real_mult (p2_one_minus q)
                                           (real_inv_pos (p2_one_minus q) Hq1))))
           (real_mult (real_plus (p2_one_minus p) (real_opp (p2_one_minus q)))
                      (real_inv_pos (p2_one_minus q) Hq1))).
  - apply (RealSetoid.real_eq_plus_compat
             (real_mult (p2_one_minus p) (real_inv_pos (p2_one_minus q) Hq1))
             (real_opp real_one)
             (real_mult (p2_one_minus p) (real_inv_pos (p2_one_minus q) Hq1))
             (real_opp (real_mult (p2_one_minus q)
                                  (real_inv_pos (p2_one_minus q) Hq1)))).
    + apply real_eq_refl.
    + apply (RealSetoid.real_eq_opp_compat real_one
               (real_mult (p2_one_minus q) (real_inv_pos (p2_one_minus q) Hq1))).
      apply real_eq_sym.
      exact (real_inv_pos_correct (p2_one_minus q) Hq1).
  - (remember (real_inv_pos (p2_one_minus q) Hq1) as iq1; d2_ring_eq).
Defined.

(* Ratio-square cancellation: w * (D * inv q - 1)^2 == (D - q)^2 * inv q. *)
Lemma df2_ratio_sq_eq : forall (q w D : Real) (Hq : real_lt real_zero q)
  (Hu : real_eq (real_mult w (real_inv_pos q Hq)) real_one)
  (EC : real_eq (real_plus (real_mult D (real_inv_pos q Hq)) (real_opp real_one))
                (real_mult (real_plus D (real_opp q)) (real_inv_pos q Hq))),
  real_eq (real_mult w
             (real_mult (real_plus (real_mult D (real_inv_pos q Hq))
                                   (real_opp real_one))
                        (real_plus (real_mult D (real_inv_pos q Hq))
                                   (real_opp real_one))))
          (real_mult (real_mult (real_plus D (real_opp q))
                                (real_plus D (real_opp q)))
                     (real_inv_pos q Hq)).
Proof.
  intros q w D Hq Hu EC.
  apply (real_eq_trans
           (real_mult w
              (real_mult (real_plus (real_mult D (real_inv_pos q Hq))
                                    (real_opp real_one))
                         (real_plus (real_mult D (real_inv_pos q Hq))
                                    (real_opp real_one))))
           (real_mult w
              (real_mult (real_mult (real_plus D (real_opp q))
                                    (real_inv_pos q Hq))
                         (real_mult (real_plus D (real_opp q))
                                    (real_inv_pos q Hq))))
           (real_mult (real_mult (real_plus D (real_opp q))
                                 (real_plus D (real_opp q)))
                      (real_inv_pos q Hq))).
  - apply (RealSetoid.real_eq_mult_compat w
             (real_mult (real_plus (real_mult D (real_inv_pos q Hq))
                                   (real_opp real_one))
                        (real_plus (real_mult D (real_inv_pos q Hq))
                                   (real_opp real_one)))
             w
             (real_mult (real_mult (real_plus D (real_opp q))
                                   (real_inv_pos q Hq))
                        (real_mult (real_plus D (real_opp q))
                                   (real_inv_pos q Hq)))).
    + apply real_eq_refl.
    + apply (RealSetoid.real_eq_mult_compat
               (real_plus (real_mult D (real_inv_pos q Hq)) (real_opp real_one))
               (real_plus (real_mult D (real_inv_pos q Hq)) (real_opp real_one))
               (real_mult (real_plus D (real_opp q)) (real_inv_pos q Hq))
               (real_mult (real_plus D (real_opp q)) (real_inv_pos q Hq)) EC EC).
  - exact (df2_unit_scale_sq w (real_inv_pos q Hq) (real_plus D (real_opp q)) Hu).
Defined.

(* ---- 2.1. Chi-square instance: ratio data and substitution identity ---- *)

Definition df2_inst_chisq_s (p q : Real) (Hq : real_lt real_zero q) : Real :=
  real_mult p (real_inv_pos q Hq).

Definition df2_inst_chisq_s1 (p q : Real)
  (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  real_mult (p2_one_minus p) (real_inv_pos (p2_one_minus q) Hq1).

(* Pearson chi-square generator: f(u) := (u - 1)^2. *)
Definition df2_inst_chisq_fa (x : Real) : Real :=
  real_mult (real_plus x (real_opp real_one)) (real_plus x (real_opp real_one)).

(* Substitution identity: df2_cs_inst at the ratio data equals div2_cs. *)
Lemma df2_inst_chisq_eq : forall (p q : Real)
  (Hq : real_lt real_zero q) (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (df2_cs_inst q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1))
          (div2_cs p q Hq Hq1).
Proof.
  intros p q Hq Hq1.
  unfold df2_cs_inst, div2_cs, df2_inst_chisq_s, df2_inst_chisq_s1,
         df2_inst_chisq_fa.
  cbn [p2_diff p2_one_minus p2_tvsq].
  apply (RealSetoid.real_eq_plus_compat
           (real_mult q
              (real_mult (real_plus (real_mult p (real_inv_pos q Hq))
                                    (real_opp real_one))
                         (real_plus (real_mult p (real_inv_pos q Hq))
                                    (real_opp real_one))))
           (real_mult (real_plus real_one (real_opp q))
              (real_mult
                 (real_plus (real_mult (real_plus real_one (real_opp p))
                                       (real_inv_pos (real_plus real_one (real_opp q)) Hq1))
                            (real_opp real_one))
                 (real_plus (real_mult (real_plus real_one (real_opp p))
                                       (real_inv_pos (real_plus real_one (real_opp q)) Hq1))
                            (real_opp real_one))))
           (real_mult
              (real_mult (real_plus p (real_opp q)) (real_plus p (real_opp q)))
              (real_inv_pos q Hq))
           (real_mult
              (real_mult (real_plus p (real_opp q)) (real_plus p (real_opp q)))
              (real_inv_pos (real_plus real_one (real_opp q)) Hq1))).
  - exact (df2_ratio_sq_eq q q p Hq (real_inv_pos_correct q Hq)
             (df2_ratio_minus_one_eq p q Hq)).
  - apply (real_eq_trans
             (real_mult (real_plus real_one (real_opp q))
                (real_mult
                   (real_plus (real_mult (real_plus real_one (real_opp p))
                                         (real_inv_pos (real_plus real_one (real_opp q)) Hq1))
                              (real_opp real_one))
                   (real_plus (real_mult (real_plus real_one (real_opp p))
                                         (real_inv_pos (real_plus real_one (real_opp q)) Hq1))
                              (real_opp real_one))))
             (real_mult
                (real_mult (real_plus (real_plus real_one (real_opp p))
                                      (real_opp (real_plus real_one (real_opp q))))
                           (real_plus (real_plus real_one (real_opp p))
                                      (real_opp (real_plus real_one (real_opp q)))))
                (real_inv_pos (real_plus real_one (real_opp q)) Hq1))
             (real_mult
                (real_mult (real_plus p (real_opp q)) (real_plus p (real_opp q)))
                (real_inv_pos (real_plus real_one (real_opp q)) Hq1))).
    + exact (df2_ratio_sq_eq (real_plus real_one (real_opp q))
               (real_plus real_one (real_opp q)) (real_plus real_one (real_opp p))
               Hq1
               (real_inv_pos_correct (real_plus real_one (real_opp q)) Hq1)
               (df2_ratio1_minus_one_eq p q Hq1)).
    + (remember (real_inv_pos (real_plus real_one (real_opp q)) Hq1) as iq1;
       d2_ring_eq).
Defined.

Definition df2_inst_chisq_j (p q : Real)
  (Hq : real_lt real_zero q) (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  df2_j q
        (df2_inst_chisq_fa (df2_inst_chisq_s p q Hq))
        (df2_inst_chisq_fa (df2_inst_chisq_s1 p q Hq1)).

(* Zero-slope lower support certificate for chi-square: 0 * (x - 1) <=_B (x - 1)^2. *)
Lemma df2_inst_chisq_hlow (x : Real) :
  real_le_b (real_mult real_zero (real_plus x (real_opp real_one)))
            (df2_inst_chisq_fa x).
Proof.
  apply (leb3_le_b_eq_l real_zero
           (real_mult real_zero (real_plus x (real_opp real_one)))
           (df2_inst_chisq_fa x)).
  - apply real_eq_sym. d2_ring_eq.
  - exact (real_square_nonneg_B (real_plus x (real_opp real_one))).
Defined.

(* ---- 2.2. Chi-square nonnegativity via the generic skeleton ---- *)

Corollary df2_inst_chisq_nonneg : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b real_zero (div2_cs p q Hq Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  apply (leb3_le_b_eq_r real_zero
           (df2_inst_chisq_j p q Hq Hq1) (div2_cs p q Hq Hq1)).
  - exact (df2_j_nonneg q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1)
             Hq Hq1
             (df2_norm_inst p q Hp Hq Hp1 Hq1)
             (df2_inst_chisq_fa (df2_inst_chisq_s p q Hq))
             (df2_inst_chisq_fa (df2_inst_chisq_s1 p q Hq1))
             real_zero
             (df2_inst_chisq_hlow (df2_inst_chisq_s p q Hq))
             (df2_inst_chisq_hlow (df2_inst_chisq_s1 p q Hq1))).
  - exact (df2_inst_chisq_eq p q Hq Hq1).
Defined.

(* ============================================================ *)
(* ---- 3. KL2 instance: excess generator s * log s - (s - 1) ---- *)
(* ============================================================ *)

(* ---- 3.0b. Zero-slope tail cancellation: X - c * (0 * S) == X ---- *)

Lemma df2_sub_zero_r : forall (X c S : Real),
  real_eq (real_plus X (real_opp (real_mult c (real_mult real_zero S)))) X.
Proof.
  intros X c S.
  apply (real_eq_trans
           (real_plus X (real_opp (real_mult c (real_mult real_zero S))))
           (real_plus X (real_opp real_zero))
           X).
  - apply (RealSetoid.real_eq_plus_compat X
             (real_opp (real_mult c (real_mult real_zero S)))
             X (real_opp real_zero)).
    + apply real_eq_refl.
    + apply (RealSetoid.real_eq_opp_compat
               (real_mult c (real_mult real_zero S)) real_zero).
      d2_ring_eq.
  - apply (real_eq_trans
             (real_plus X (real_opp real_zero))
             (real_plus X real_zero)
             X).
    + apply (RealSetoid.real_eq_plus_compat X (real_opp real_zero) X real_zero).
      * apply real_eq_refl.
      * d2_ring_eq.
    + apply real_plus_zero.
Defined.

(* ---- 3.0c. Distributivity helper: q * (P - (S - 1)) == q * P + (q - q * S) ---- *)

Lemma df2_fanout_ring : forall (q S P : Real),
  real_eq (real_mult q (real_plus P (real_opp (real_plus S (real_opp real_one)))))
          (real_plus (real_mult q P)
                     (real_plus q (real_opp (real_mult q S)))).
Proof.
  intros q S P.
  apply real_eq_of_zero_diff; intro n0; apply qeq_imp_qeqT.
  repeat match goal with [ x : Real |- _ ] => destruct x end.
  cbn [projT1 real_plus real_mult real_opp real_one real_zero].
  ring.
Defined.

(* ---- 3.0. Mirror excess nonnegativity: 0 <=_B (inv x - 1) - log(inv x) ---- *)

Lemma df2_E_mirror_nonneg : forall (x : Real) (Hx : real_lt real_zero x),
  real_le_b real_zero
    (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
               (real_opp (real_log (real_inv_pos x Hx)
                                   (real_inv_pos_pos x Hx)))).
Proof.
  intros x Hx.
  unfold real_le_b. intros e He.
  assert (HBe : real_lt (real_log (real_inv_pos x Hx)
                                  (real_inv_pos_pos x Hx))
                        (real_plus (real_plus (real_inv_pos x Hx)
                                              (real_opp real_one)) e)).
  { exact (real_log_le_linear_B (real_inv_pos x Hx)
                                (real_inv_pos_pos x Hx) e He). }
  assert (Hlt0 : real_lt real_zero
                   (real_plus
                      (real_opp (real_log (real_inv_pos x Hx)
                                          (real_inv_pos_pos x Hx)))
                      (real_plus (real_plus (real_inv_pos x Hx)
                                            (real_opp real_one)) e))).
  { apply (RealSetoid.real_lt_id_l real_zero
             (real_plus
                (real_opp (real_log (real_inv_pos x Hx)
                                    (real_inv_pos_pos x Hx)))
                (real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx)))
             (real_plus
                (real_opp (real_log (real_inv_pos x Hx)
                                    (real_inv_pos_pos x Hx)))
                (real_plus (real_plus (real_inv_pos x Hx)
                                      (real_opp real_one)) e))).
    - apply real_eq_sym.
      apply (real_eq_trans
               (real_plus
                  (real_opp (real_log (real_inv_pos x Hx)
                                      (real_inv_pos_pos x Hx)))
                  (real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx)))
               (real_plus
                  (real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx))
                  (real_opp (real_log (real_inv_pos x Hx)
                                      (real_inv_pos_pos x Hx))))
               real_zero).
      + apply real_plus_comm.
      + apply real_plus_opp.
    - exact (real_lt_plus_translate
               (real_opp (real_log (real_inv_pos x Hx)
                                   (real_inv_pos_pos x Hx)))
               (real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx))
               (real_plus (real_plus (real_inv_pos x Hx)
                                     (real_opp real_one)) e) HBe). }
  apply (RealSetoid.real_lt_id_r real_zero
           (real_plus
              (real_opp (real_log (real_inv_pos x Hx)
                                  (real_inv_pos_pos x Hx)))
              (real_plus (real_plus (real_inv_pos x Hx)
                                    (real_opp real_one)) e))
           (real_plus
              (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                         (real_opp (real_log (real_inv_pos x Hx)
                                             (real_inv_pos_pos x Hx))))
              e)).
  - apply (real_eq_trans
             (real_plus
                (real_opp (real_log (real_inv_pos x Hx)
                                    (real_inv_pos_pos x Hx)))
                (real_plus (real_plus (real_inv_pos x Hx)
                                      (real_opp real_one)) e))
             (real_plus
                (real_plus
                   (real_opp (real_log (real_inv_pos x Hx)
                                       (real_inv_pos_pos x Hx)))
                   (real_plus (real_inv_pos x Hx) (real_opp real_one)))
                e)
             (real_plus
                (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                           (real_opp (real_log (real_inv_pos x Hx)
                                               (real_inv_pos_pos x Hx))))
                e)).
    + apply real_plus_assoc.
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus
                  (real_opp (real_log (real_inv_pos x Hx)
                                      (real_inv_pos_pos x Hx)))
                  (real_plus (real_inv_pos x Hx) (real_opp real_one)))
               e
               (real_plus
                  (real_plus (real_inv_pos x Hx) (real_opp real_one))
                  (real_opp (real_log (real_inv_pos x Hx)
                                      (real_inv_pos_pos x Hx))))
               e).
      * apply real_plus_comm.
      * apply real_eq_refl.
  - exact Hlt0.
Defined.

(* ---- 3.1. Pointwise nonnegativity of KL excess: 0 <=_B x * log x - (x - 1) ---- *)

Lemma df2_inst_kl_f_nonneg : forall (x : Real) (Hx : real_lt real_zero x),
  real_le_b real_zero
    (real_plus (real_mult x (real_log x Hx))
               (real_opp (real_plus x (real_opp real_one)))).
Proof.
  intros x Hx.
  assert (LOGM : real_eq (real_log (real_inv_pos x Hx)
                                   (real_inv_pos_pos x Hx))
                         (real_opp (real_log x Hx)))
    by exact (real_log_inv_pos_opp x Hx).
  assert (EM' : real_le_b real_zero
                  (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                             (real_log x Hx))).
  { apply (leb3_le_b_eq_r real_zero
             (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                        (real_opp (real_log (real_inv_pos x Hx)
                                            (real_inv_pos_pos x Hx))))
             (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                        (real_log x Hx))).
    - exact (df2_E_mirror_nonneg x Hx).
    - apply (RealSetoid.real_eq_plus_compat
               (real_plus (real_inv_pos x Hx) (real_opp real_one))
               (real_opp (real_log (real_inv_pos x Hx)
                                   (real_inv_pos_pos x Hx)))
               (real_plus (real_inv_pos x Hx) (real_opp real_one))
               (real_log x Hx)).
      + apply real_eq_refl.
      + apply (real_eq_trans
                 (real_opp (real_log (real_inv_pos x Hx)
                                     (real_inv_pos_pos x Hx)))
                 (real_opp (real_opp (real_log x Hx)))
                 (real_log x Hx)).
        * apply (RealSetoid.real_eq_opp_compat
                   (real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx))
                   (real_opp (real_log x Hx)) LOGM).
        * exact (real_opp_opp (real_log x Hx)). }
  assert (SCL : real_le_b (real_mult x real_zero)
                  (real_mult x
                     (real_plus (real_plus (real_inv_pos x Hx)
                                           (real_opp real_one))
                                (real_log x Hx)))).
  { exact (leb3_le_b_pos_scale_l real_zero
             (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                        (real_log x Hx)) x EM' Hx). }
  apply (leb3_le_b_eq_r real_zero
           (real_mult x
              (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                         (real_log x Hx)))
           (real_plus (real_mult x (real_log x Hx))
                      (real_opp (real_plus x (real_opp real_one))))).
  - apply (leb3_le_b_eq_l (real_mult x real_zero) real_zero
             (real_mult x
                (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                           (real_log x Hx)))).
    + apply real_mult_zero.
    + exact SCL.
  - apply (real_eq_trans
             (real_mult x
                (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                           (real_log x Hx)))
             (real_plus
                (real_plus (real_mult x (real_inv_pos x Hx))
                           (real_mult x (real_opp real_one)))
                (real_mult x (real_log x Hx)))
             (real_plus (real_mult x (real_log x Hx))
                        (real_opp (real_plus x (real_opp real_one))))).
    + assert (HR1 : real_eq
                 (real_mult x
                    (real_plus (real_plus (real_inv_pos x Hx) (real_opp real_one))
                               (real_log x Hx)))
                 (real_plus
                    (real_plus (real_mult x (real_inv_pos x Hx))
                               (real_mult x (real_opp real_one)))
                    (real_mult x (real_log x Hx))))
        by (clear LOGM;
            remember (real_inv_pos x Hx) as ix;
            remember (real_log x Hx) as Lx;
            d2_ring_eq).
      exact HR1.
    + apply (real_eq_trans
               (real_plus
                  (real_plus (real_mult x (real_inv_pos x Hx))
                             (real_mult x (real_opp real_one)))
                  (real_mult x (real_log x Hx)))
               (real_plus
                  (real_plus real_one (real_mult x (real_opp real_one)))
                  (real_mult x (real_log x Hx)))
               (real_plus (real_mult x (real_log x Hx))
                          (real_opp (real_plus x (real_opp real_one))))).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_plus (real_mult x (real_inv_pos x Hx))
                            (real_mult x (real_opp real_one)))
                 (real_mult x (real_log x Hx))
                 (real_plus real_one (real_mult x (real_opp real_one)))
                 (real_mult x (real_log x Hx))).
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_mult x (real_inv_pos x Hx))
                     (real_mult x (real_opp real_one))
                     real_one
                     (real_mult x (real_opp real_one))).
           ++ exact (real_inv_pos_correct x Hx).
           ++ apply real_eq_refl.
        -- apply real_eq_refl.
      * assert (HR2 : real_eq
                   (real_plus
                      (real_plus real_one (real_mult x (real_opp real_one)))
                      (real_mult x (real_log x Hx)))
                   (real_plus (real_mult x (real_log x Hx))
                              (real_opp (real_plus x (real_opp real_one)))))
          by (clear LOGM; remember (real_log x Hx) as Lx; d2_ring_eq).
         exact HR2.
Defined.

(* ---- 3.2. KL2 ratio and excess generator definitions ---- *)

Definition df2_inst_kl_Ls (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) : Real :=
  real_log (real_mult p (real_inv_pos q Hq))
           (real_mult_positive p (real_inv_pos q Hq) Hp
              (real_inv_pos_pos q Hq)).

Definition df2_inst_kl_fa (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) : Real :=
  real_plus (real_mult (df2_inst_chisq_s p q Hq) (df2_inst_kl_Ls p q Hp Hq))
            (real_opp (real_plus (df2_inst_chisq_s p q Hq)
                                 (real_opp real_one))).

Definition df2_inst_kl_Ls1 (p q : Real)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  real_log (real_mult (p2_one_minus p) (real_inv_pos (p2_one_minus q) Hq1))
           (real_mult_positive (p2_one_minus p)
                               (real_inv_pos (p2_one_minus q) Hq1) Hp1
                               (real_inv_pos_pos (p2_one_minus q) Hq1)).

Definition df2_inst_kl_fb (p q : Real)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  real_plus (real_mult (df2_inst_chisq_s1 p q Hq1)
                       (df2_inst_kl_Ls1 p q Hp1 Hq1))
            (real_opp (real_plus (df2_inst_chisq_s1 p q Hq1)
                                 (real_opp real_one))).

Definition df2_inst_kl_j (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  df2_j q (df2_inst_kl_fa p q Hp Hq) (df2_inst_kl_fb p q Hp1 Hq1).

(* ---- 3.3. Lower-support certificates for KL2 (cdown := 0) ---- *)

Lemma df2_inst_kl_hlow : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_le_b (real_mult real_zero
                       (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one)))
            (df2_inst_kl_fa p q Hp Hq).
Proof.
  intros p q Hp Hq.
  apply (leb3_le_b_eq_l real_zero
           (real_mult real_zero
              (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one)))
           (df2_inst_kl_fa p q Hp Hq)).
  - (remember (df2_inst_chisq_s p q Hq) as S;
      apply real_eq_sym; d2_ring_eq).
  - exact (df2_inst_kl_f_nonneg (df2_inst_chisq_s p q Hq)
             (real_mult_positive p (real_inv_pos q Hq) Hp
                (real_inv_pos_pos q Hq))).
Defined.

Lemma df2_inst_kl_hlow1 : forall (p q : Real)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b (real_mult real_zero
                       (real_plus (df2_inst_chisq_s1 p q Hq1)
                                  (real_opp real_one)))
            (df2_inst_kl_fb p q Hp1 Hq1).
Proof.
  intros p q Hp1 Hq1.
  apply (leb3_le_b_eq_l real_zero
           (real_mult real_zero
              (real_plus (df2_inst_chisq_s1 p q Hq1) (real_opp real_one)))
           (df2_inst_kl_fb p q Hp1 Hq1)).
  - (remember (df2_inst_chisq_s1 p q Hq1) as S1;
      apply real_eq_sym; d2_ring_eq).
  - exact (df2_inst_kl_f_nonneg (df2_inst_chisq_s1 p q Hq1)
             (real_mult_positive (p2_one_minus p)
                                 (real_inv_pos (p2_one_minus q) Hq1) Hp1
                                 (real_inv_pos_pos (p2_one_minus q) Hq1))).
Defined.

(* ---- 3.4. KL term identities: q * (s * log s) == - p * log(q / p) ---- *)

Lemma df2_log_split_mirror : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_eq (real_plus (real_log p Hp) (real_opp (real_log q Hq)))
          (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                              (real_mult_positive q (real_inv_pos p Hp)
                                 Hq (real_inv_pos_pos p Hp)))).
Proof.
  intros p q Hp Hq.
  apply (real_eq_trans
           (real_plus (real_log p Hp) (real_opp (real_log q Hq)))
           (real_opp (real_plus (real_log q Hq) (real_opp (real_log p Hp))))
           (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                               (real_mult_positive q (real_inv_pos p Hp)
                                  Hq (real_inv_pos_pos p Hp))))).
  - (remember (real_log p Hp) as LP;
      remember (real_log q Hq) as LQ;
      apply real_eq_of_zero_diff; intro n0; apply qeq_imp_qeqT;
      repeat match goal with [ x : Real |- _ ] => destruct x end;
      cbn [projT1 real_plus real_opp];
      ring).
  - apply (RealSetoid.real_eq_opp_compat
             (real_plus (real_log q Hq) (real_opp (real_log p Hp)))
             (real_log (real_mult q (real_inv_pos p Hp))
                       (real_mult_positive q (real_inv_pos p Hp)
                          Hq (real_inv_pos_pos p Hp)))).
    exact (real_eq_sym
             (real_log (real_mult q (real_inv_pos p Hp))
                       (real_mult_positive q (real_inv_pos p Hp)
                          Hq (real_inv_pos_pos p Hp)))
             (real_plus (real_log q Hq) (real_opp (real_log p Hp)))
             (dkc_log_split q p Hq Hp)).
Defined.

Lemma df2_inst_kl_term_eq : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_eq (real_mult q (real_mult (df2_inst_chisq_s p q Hq)
                                  (df2_inst_kl_Ls p q Hp Hq)))
          (real_mult p (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                           (real_mult_positive q
                                              (real_inv_pos p Hp) Hq
                                              (real_inv_pos_pos p Hp))))).
Proof.
  intros p q Hp Hq.
  apply (real_eq_trans
           (real_mult q (real_mult (df2_inst_chisq_s p q Hq)
                                   (df2_inst_kl_Ls p q Hp Hq)))
           (real_mult p (real_plus (real_log p Hp)
                                   (real_opp (real_log q Hq))))
           (real_mult p (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                            (real_mult_positive q
                                               (real_inv_pos p Hp) Hq
                                               (real_inv_pos_pos p Hp)))))).
  - apply (real_eq_trans
             (real_mult q (real_mult (df2_inst_chisq_s p q Hq)
                                     (df2_inst_kl_Ls p q Hp Hq)))
             (real_mult p (df2_inst_kl_Ls p q Hp Hq))
             (real_mult p (real_plus (real_log p Hp)
                                     (real_opp (real_log q Hq))))).
    + apply (real_eq_trans
               (real_mult q (real_mult (df2_inst_chisq_s p q Hq)
                                       (df2_inst_kl_Ls p q Hp Hq)))
               (real_mult q (real_mult (real_mult p (df2_inst_kl_Ls p q Hp Hq))
                                       (real_inv_pos q Hq)))
               (real_mult p (df2_inst_kl_Ls p q Hp Hq))).
      * (unfold df2_inst_chisq_s;
         remember (real_inv_pos q Hq) as iq;
         remember (df2_inst_kl_Ls p q Hp Hq) as Ls;
         d2_ring_eq).
      * exact (df2_unit_scale q (real_inv_pos q Hq)
                 (real_mult p (df2_inst_kl_Ls p q Hp Hq))
                 (real_inv_pos_correct q Hq)).
    + apply (RealSetoid.real_eq_mult_compat p (df2_inst_kl_Ls p q Hp Hq)
               p (real_plus (real_log p Hp) (real_opp (real_log q Hq)))
               (real_eq_refl p) (dkc_log_split p q Hp Hq)).
  - apply (RealSetoid.real_eq_mult_compat p
             (real_plus (real_log p Hp) (real_opp (real_log q Hq)))
             p
             (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                 (real_mult_positive q (real_inv_pos p Hp)
                                    Hq (real_inv_pos_pos p Hp))))
             (real_eq_refl p)
             (df2_log_split_mirror p q Hp Hq)).
Defined.

Lemma df2_inst_kl_term1_eq : forall (p q : Real)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (real_mult (p2_one_minus q)
                     (real_mult (df2_inst_chisq_s1 p q Hq1)
                                (df2_inst_kl_Ls1 p q Hp1 Hq1)))
          (real_mult (p2_one_minus p)
                     (real_opp (real_log
                                  (real_mult (p2_one_minus q)
                                             (real_inv_pos (p2_one_minus p) Hp1))
                                  (real_mult_positive (p2_one_minus q)
                                     (real_inv_pos (p2_one_minus p) Hp1) Hq1
                                     (real_inv_pos_pos (p2_one_minus p) Hp1))))).
Proof.
  intros p q Hp1 Hq1.
  apply (real_eq_trans
           (real_mult (p2_one_minus q)
              (real_mult (df2_inst_chisq_s1 p q Hq1)
                         (df2_inst_kl_Ls1 p q Hp1 Hq1)))
           (real_mult (p2_one_minus p)
              (real_plus (real_log (p2_one_minus p) Hp1)
                         (real_opp (real_log (p2_one_minus q) Hq1))))
           (real_mult (p2_one_minus p)
              (real_opp (real_log
                           (real_mult (p2_one_minus q)
                                      (real_inv_pos (p2_one_minus p) Hp1))
                           (real_mult_positive (p2_one_minus q)
                              (real_inv_pos (p2_one_minus p) Hp1) Hq1
                              (real_inv_pos_pos (p2_one_minus p) Hp1)))))).
  - apply (real_eq_trans
             (real_mult (p2_one_minus q)
                (real_mult (df2_inst_chisq_s1 p q Hq1)
                           (df2_inst_kl_Ls1 p q Hp1 Hq1)))
             (real_mult (p2_one_minus p) (df2_inst_kl_Ls1 p q Hp1 Hq1))
             (real_mult (p2_one_minus p)
                (real_plus (real_log (p2_one_minus p) Hp1)
                           (real_opp (real_log (p2_one_minus q) Hq1))))).
    + apply (real_eq_trans
               (real_mult (p2_one_minus q)
                  (real_mult (df2_inst_chisq_s1 p q Hq1)
                             (df2_inst_kl_Ls1 p q Hp1 Hq1)))
               (real_mult (p2_one_minus q)
                  (real_mult (real_mult (p2_one_minus p)
                                        (df2_inst_kl_Ls1 p q Hp1 Hq1))
                             (real_inv_pos (p2_one_minus q) Hq1)))
               (real_mult (p2_one_minus p) (df2_inst_kl_Ls1 p q Hp1 Hq1))).
      * (unfold df2_inst_chisq_s1;
         remember (real_inv_pos (p2_one_minus q) Hq1) as iq1;
         remember (df2_inst_kl_Ls1 p q Hp1 Hq1) as Ls1;
         d2_ring_eq).
      * exact (df2_unit_scale (p2_one_minus q)
                 (real_inv_pos (p2_one_minus q) Hq1)
                 (real_mult (p2_one_minus p) (df2_inst_kl_Ls1 p q Hp1 Hq1))
                 (real_inv_pos_correct (p2_one_minus q) Hq1)).
    + apply (RealSetoid.real_eq_mult_compat (p2_one_minus p)
               (df2_inst_kl_Ls1 p q Hp1 Hq1)
               (p2_one_minus p)
               (real_plus (real_log (p2_one_minus p) Hp1)
                          (real_opp (real_log (p2_one_minus q) Hq1)))
               (real_eq_refl (p2_one_minus p))
               (dkc_log_split (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)).
  - apply (RealSetoid.real_eq_mult_compat (p2_one_minus p)
             (real_plus (real_log (p2_one_minus p) Hp1)
                        (real_opp (real_log (p2_one_minus q) Hq1)))
             (p2_one_minus p)
             (real_opp (real_log
                          (real_mult (p2_one_minus q)
                                     (real_inv_pos (p2_one_minus p) Hp1))
                          (real_mult_positive (p2_one_minus q)
                             (real_inv_pos (p2_one_minus p) Hp1) Hq1
                             (real_inv_pos_pos (p2_one_minus p) Hp1))))
             (real_eq_refl (p2_one_minus p))
             (df2_log_split_mirror (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)).
Defined.

(* ---- 3.5. Substitution identity: J_KL == p2_kl2 ---- *)

Lemma df2_inst_kl_eq : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (df2_inst_kl_j p q Hp Hq Hp1 Hq1) (p2_kl2 p q Hp Hq Hp1 Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  assert (HN := df2_norm_inst p q Hp Hq Hp1 Hq1).
  unfold df2_inst_kl_j, df2_j, df2_inst_kl_fa, df2_inst_kl_fb,
         df2_inst_chisq_s, df2_inst_chisq_s1, p2_kl2, real_kl_term.
  apply (real_eq_trans
           (real_plus
              (real_mult q
                 (real_plus (real_mult (real_mult p (real_inv_pos q Hq))
                                       (df2_inst_kl_Ls p q Hp Hq))
                            (real_opp (real_plus (real_mult p (real_inv_pos q Hq))
                                                 (real_opp real_one)))))
              (real_mult (p2_one_minus q)
                 (real_plus (real_mult (real_mult (p2_one_minus p)
                                                   (real_inv_pos (p2_one_minus q) Hq1))
                                       (df2_inst_kl_Ls1 p q Hp1 Hq1))
                            (real_opp (real_plus (real_mult (p2_one_minus p)
                                                            (real_inv_pos (p2_one_minus q) Hq1))
                                                 (real_opp real_one))))))
           (real_plus
              (real_mult q
                 (real_mult (real_mult p (real_inv_pos q Hq))
                            (df2_inst_kl_Ls p q Hp Hq)))
              (real_plus
                 (real_mult (p2_one_minus q)
                            (real_mult (real_mult (p2_one_minus p)
                                                  (real_inv_pos (p2_one_minus q) Hq1))
                                       (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                 (real_plus real_one
                            (real_opp
                               (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                          (real_mult (p2_one_minus q)
                                                     (real_mult (p2_one_minus p)
                                                                (real_inv_pos (p2_one_minus q) Hq1))))))))
           (real_plus
              (real_mult p
                 (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                     (real_mult_positive q (real_inv_pos p Hp)
                                        Hq (real_inv_pos_pos p Hp)))))
              (real_mult (p2_one_minus p)
                 (real_opp (real_log (real_mult (p2_one_minus q)
                                                (real_inv_pos (p2_one_minus p) Hp1))
                                     (real_mult_positive (p2_one_minus q)
                                        (real_inv_pos (p2_one_minus p) Hp1)
                                        Hq1 (real_inv_pos_pos (p2_one_minus p) Hp1))))))).
  - (remember (real_inv_pos q Hq) as iq;
      remember (real_inv_pos (p2_one_minus q) Hq1) as iq1;
      remember (df2_inst_kl_Ls p q Hp Hq) as Ls;
      remember (df2_inst_kl_Ls1 p q Hp1 Hq1) as Ls1;
      d2_ring_eq).
  - apply (real_eq_trans
             (real_plus
                (real_mult q
                   (real_mult (real_mult p (real_inv_pos q Hq))
                              (df2_inst_kl_Ls p q Hp Hq)))
                (real_plus
                   (real_mult (p2_one_minus q)
                              (real_mult (real_mult (p2_one_minus p)
                                                    (real_inv_pos (p2_one_minus q) Hq1))
                                         (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                   (real_plus real_one
                              (real_opp
                                 (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                            (real_mult (p2_one_minus q)
                                                       (real_mult (p2_one_minus p)
                                                                  (real_inv_pos (p2_one_minus q) Hq1))))))))
             (real_plus
                (real_mult q
                   (real_mult (real_mult p (real_inv_pos q Hq))
                              (df2_inst_kl_Ls p q Hp Hq)))
                (real_plus
                   (real_mult (p2_one_minus q)
                              (real_mult (real_mult (p2_one_minus p)
                                                    (real_inv_pos (p2_one_minus q) Hq1))
                                         (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                   real_zero))
             (real_plus
                (real_mult p
                   (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                       (real_mult_positive q (real_inv_pos p Hp)
                                          Hq (real_inv_pos_pos p Hp)))))
                (real_mult (p2_one_minus p)
                   (real_opp (real_log (real_mult (p2_one_minus q)
                                                  (real_inv_pos (p2_one_minus p) Hp1))
                                       (real_mult_positive (p2_one_minus q)
                                          (real_inv_pos (p2_one_minus p) Hp1)
                                          Hq1 (real_inv_pos_pos (p2_one_minus p) Hp1))))))).
    + apply (RealSetoid.real_eq_plus_compat
               (real_mult q
                  (real_mult (real_mult p (real_inv_pos q Hq))
                             (df2_inst_kl_Ls p q Hp Hq)))
               (real_plus
                  (real_mult (p2_one_minus q)
                             (real_mult (real_mult (p2_one_minus p)
                                                   (real_inv_pos (p2_one_minus q) Hq1))
                                        (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                  (real_plus real_one
                             (real_opp
                                (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                           (real_mult (p2_one_minus q)
                                                      (real_mult (p2_one_minus p)
                                                                 (real_inv_pos (p2_one_minus q) Hq1)))))))
               (real_mult q
                  (real_mult (real_mult p (real_inv_pos q Hq))
                             (df2_inst_kl_Ls p q Hp Hq)))
               (real_plus
                  (real_mult (p2_one_minus q)
                             (real_mult (real_mult (p2_one_minus p)
                                                   (real_inv_pos (p2_one_minus q) Hq1))
                                        (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                  real_zero)).
      * apply real_eq_refl.
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult (p2_one_minus q)
                    (real_mult (real_mult (p2_one_minus p)
                                          (real_inv_pos (p2_one_minus q) Hq1))
                               (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                 (real_plus real_one
                            (real_opp
                               (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                          (real_mult (p2_one_minus q)
                                                     (real_mult (p2_one_minus p)
                                                                (real_inv_pos (p2_one_minus q) Hq1))))))
                 (real_mult (p2_one_minus q)
                    (real_mult (real_mult (p2_one_minus p)
                                          (real_inv_pos (p2_one_minus q) Hq1))
                               (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                 real_zero).
        -- apply real_eq_refl.
        -- apply (real_eq_trans
                    (real_plus real_one
                               (real_opp
                                  (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                             (real_mult (p2_one_minus q)
                                                        (real_mult (p2_one_minus p)
                                                                   (real_inv_pos (p2_one_minus q) Hq1))))))
                    (real_plus real_one (real_opp real_one))
                    real_zero).
           ++ apply (RealSetoid.real_eq_plus_compat real_one
                       (real_opp
                          (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                     (real_mult (p2_one_minus q)
                                                (real_mult (p2_one_minus p)
                                                           (real_inv_pos (p2_one_minus q) Hq1)))))
                       real_one (real_opp real_one)).
              ** apply real_eq_refl.
              ** apply (RealSetoid.real_eq_opp_compat
                          (real_plus (real_mult q (real_mult p (real_inv_pos q Hq)))
                                     (real_mult (p2_one_minus q)
                                                (real_mult (p2_one_minus p)
                                                           (real_inv_pos (p2_one_minus q) Hq1))))
                          real_one).
                 exact HN.
           ++ apply real_plus_opp.
    + apply (real_eq_trans
               (real_plus
                  (real_mult q
                     (real_mult (real_mult p (real_inv_pos q Hq))
                                (df2_inst_kl_Ls p q Hp Hq)))
                  (real_plus
                     (real_mult (p2_one_minus q)
                                (real_mult (real_mult (p2_one_minus p)
                                                      (real_inv_pos (p2_one_minus q) Hq1))
                                           (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                     real_zero))
               (real_plus
                  (real_mult q
                     (real_mult (real_mult p (real_inv_pos q Hq))
                                (df2_inst_kl_Ls p q Hp Hq)))
                  (real_mult (p2_one_minus q)
                             (real_mult (real_mult (p2_one_minus p)
                                                   (real_inv_pos (p2_one_minus q) Hq1))
                                        (df2_inst_kl_Ls1 p q Hp1 Hq1))))
               (real_plus
                  (real_mult p
                     (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                         (real_mult_positive q (real_inv_pos p Hp)
                                            Hq (real_inv_pos_pos p Hp)))))
                  (real_mult (p2_one_minus p)
                     (real_opp (real_log (real_mult (p2_one_minus q)
                                                    (real_inv_pos (p2_one_minus p) Hp1))
                                         (real_mult_positive (p2_one_minus q)
                                            (real_inv_pos (p2_one_minus p) Hp1)
                                            Hq1 (real_inv_pos_pos (p2_one_minus p) Hp1))))))).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult q
                    (real_mult (real_mult p (real_inv_pos q Hq))
                               (df2_inst_kl_Ls p q Hp Hq)))
                 (real_plus
                    (real_mult (p2_one_minus q)
                               (real_mult (real_mult (p2_one_minus p)
                                                     (real_inv_pos (p2_one_minus q) Hq1))
                                          (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                    real_zero)
                 (real_mult q
                    (real_mult (real_mult p (real_inv_pos q Hq))
                               (df2_inst_kl_Ls p q Hp Hq)))
                 (real_mult (p2_one_minus q)
                    (real_mult (real_mult (p2_one_minus p)
                                          (real_inv_pos (p2_one_minus q) Hq1))
                               (df2_inst_kl_Ls1 p q Hp1 Hq1)))).
        -- apply real_eq_refl.
        -- apply real_plus_zero.
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult q
                    (real_mult (real_mult p (real_inv_pos q Hq))
                               (df2_inst_kl_Ls p q Hp Hq)))
                 (real_mult (p2_one_minus q)
                    (real_mult (real_mult (p2_one_minus p)
                                          (real_inv_pos (p2_one_minus q) Hq1))
                               (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                 (real_mult p
                    (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                        (real_mult_positive q (real_inv_pos p Hp)
                                           Hq (real_inv_pos_pos p Hp)))))
                 (real_mult (p2_one_minus p)
                    (real_opp (real_log (real_mult (p2_one_minus q)
                                                   (real_inv_pos (p2_one_minus p) Hp1))
                                        (real_mult_positive (p2_one_minus q)
                                           (real_inv_pos (p2_one_minus p) Hp1)
                                           Hq1 (real_inv_pos_pos (p2_one_minus p) Hp1)))))).
        -- exact (df2_inst_kl_term_eq p q Hp Hq).
        -- exact (df2_inst_kl_term1_eq p q Hp1 Hq1).
Defined.

(* ---- 3.6. Upper-support certificates (cup := 0) and KL2 corollaries ---- *)

Lemma df2_inst_kl_up : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_le_b
    (real_plus (real_mult q (df2_inst_kl_fa p q Hp Hq))
               (real_opp (real_mult q
                            (real_mult real_zero
                                       (real_plus (df2_inst_chisq_s p q Hq)
                                                  (real_opp real_one))))))
    (real_mult q (real_mult (real_plus (df2_inst_chisq_s p q Hq)
                                       (real_opp real_one))
                            (real_plus (df2_inst_chisq_s p q Hq)
                                       (real_opp real_one)))).
Proof.
  intros p q Hp Hq.
  apply (leb3_le_b_eq_r
           (real_plus (real_mult q (df2_inst_kl_fa p q Hp Hq))
                      (real_opp (real_mult q
                                 (real_mult real_zero
                                            (real_plus (df2_inst_chisq_s p q Hq)
                                                       (real_opp real_one))))))
           (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
           (real_mult q (real_mult (real_plus (df2_inst_chisq_s p q Hq)
                                              (real_opp real_one))
                                   (real_plus (df2_inst_chisq_s p q Hq)
                                              (real_opp real_one))))).
  - apply (leb3_le_b_eq_l
             (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_plus (real_mult q (df2_inst_kl_fa p q Hp Hq))
                        (real_opp (real_mult q
                                   (real_mult real_zero
                                              (real_plus (df2_inst_chisq_s p q Hq)
                                                         (real_opp real_one))))))
             (real_mult (p2_tvsq p q) (real_inv_pos q Hq))).
    + apply real_eq_sym.
      apply (real_eq_trans
               (real_plus (real_mult q (df2_inst_kl_fa p q Hp Hq))
                          (real_opp (real_mult q
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s p q Hq)
                                                           (real_opp real_one))))))
               (real_mult q (df2_inst_kl_fa p q Hp Hq))
               (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))).
      * exact (df2_sub_zero_r (real_mult q (df2_inst_kl_fa p q Hp Hq)) q
                 (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one))).
      * unfold df2_inst_kl_fa.
        apply (real_eq_trans
                 (real_mult q
                    (real_plus (real_mult (df2_inst_chisq_s p q Hq)
                                          (df2_inst_kl_Ls p q Hp Hq))
                               (real_opp (real_plus (df2_inst_chisq_s p q Hq)
                                                    (real_opp real_one)))))
                 (real_plus
                    (real_mult q (real_mult (df2_inst_chisq_s p q Hq)
                                            (df2_inst_kl_Ls p q Hp Hq)))
                    (real_plus q
                               (real_opp (real_mult q (df2_inst_chisq_s p q Hq)))))
                 (real_plus (real_kl_term p q Hp Hq)
                            (real_plus q (real_opp p)))).
        -- apply df2_fanout_ring.
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_mult q (real_mult (df2_inst_chisq_s p q Hq)
                                             (df2_inst_kl_Ls p q Hp Hq)))
                     (real_plus q (real_opp (real_mult q (df2_inst_chisq_s p q Hq))))
                     (real_kl_term p q Hp Hq)
                     (real_plus q (real_opp p))).
           ++ exact (df2_inst_kl_term_eq p q Hp Hq).
           ++ apply (RealSetoid.real_eq_plus_compat q
                       (real_opp (real_mult q (df2_inst_chisq_s p q Hq)))
                       q (real_opp p)).
              ** apply real_eq_refl.
              ** apply (RealSetoid.real_eq_opp_compat
                          (real_mult q (df2_inst_chisq_s p q Hq)) p).
                 exact (df2_unit_scale q (real_inv_pos q Hq) p
                          (real_inv_pos_correct q Hq)).
    + exact (dkc_gap_le_term p q Hp Hq).
  - apply real_eq_sym.
    exact (df2_ratio_sq_eq q q p Hq (real_inv_pos_correct q Hq)
             (df2_ratio_minus_one_eq p q Hq)).
Defined.

Lemma df2_inst_kl_up1 : forall (p q : Real)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b
    (real_plus (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
               (real_opp (real_mult (p2_one_minus q)
                            (real_mult real_zero
                                       (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                  (real_opp real_one))))))
    (real_mult (p2_one_minus q)
               (real_mult (real_plus (df2_inst_chisq_s1 p q Hq1)
                                     (real_opp real_one))
                          (real_plus (df2_inst_chisq_s1 p q Hq1)
                                     (real_opp real_one)))).
Proof.
  intros p q Hp1 Hq1.
  apply (leb3_le_b_eq_r
           (real_plus (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                      (real_opp (real_mult (p2_one_minus q)
                                 (real_mult real_zero
                                            (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                       (real_opp real_one))))))
           (real_mult (p2_tvsq (p2_one_minus p) (p2_one_minus q))
                      (real_inv_pos (p2_one_minus q) Hq1))
           (real_mult (p2_one_minus q)
                      (real_mult (real_plus (df2_inst_chisq_s1 p q Hq1)
                                            (real_opp real_one))
                                 (real_plus (df2_inst_chisq_s1 p q Hq1)
                                            (real_opp real_one))))).
  - apply (leb3_le_b_eq_l
             (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                        (real_plus (p2_one_minus q) (real_opp (p2_one_minus p))))
             (real_plus (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                        (real_opp (real_mult (p2_one_minus q)
                                   (real_mult real_zero
                                              (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                         (real_opp real_one))))))
             (real_mult (p2_tvsq (p2_one_minus p) (p2_one_minus q))
                        (real_inv_pos (p2_one_minus q) Hq1))).
    + apply real_eq_sym.
      apply (real_eq_trans
               (real_plus (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                          (real_opp (real_mult (p2_one_minus q)
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                           (real_opp real_one))))))
               (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
               (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                          (real_plus (p2_one_minus q) (real_opp (p2_one_minus p))))).
      * exact (df2_sub_zero_r
                 (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                 (p2_one_minus q)
                 (real_plus (df2_inst_chisq_s1 p q Hq1) (real_opp real_one))).
      * unfold df2_inst_kl_fb.
        apply (real_eq_trans
                 (real_mult (p2_one_minus q)
                    (real_plus (real_mult (df2_inst_chisq_s1 p q Hq1)
                                          (df2_inst_kl_Ls1 p q Hp1 Hq1))
                               (real_opp (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                    (real_opp real_one)))))
                 (real_plus
                    (real_mult (p2_one_minus q)
                               (real_mult (df2_inst_chisq_s1 p q Hq1)
                                          (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                    (real_plus (p2_one_minus q)
                               (real_opp (real_mult (p2_one_minus q)
                                                    (df2_inst_chisq_s1 p q Hq1)))))
                 (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                            (real_plus (p2_one_minus q)
                                       (real_opp (p2_one_minus p))))).
        -- apply df2_fanout_ring.
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_mult (p2_one_minus q)
                                (real_mult (df2_inst_chisq_s1 p q Hq1)
                                           (df2_inst_kl_Ls1 p q Hp1 Hq1)))
                     (real_plus (p2_one_minus q)
                                (real_opp (real_mult (p2_one_minus q)
                                                     (df2_inst_chisq_s1 p q Hq1))))
                     (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                     (real_plus (p2_one_minus q) (real_opp (p2_one_minus p)))).
           ++ exact (df2_inst_kl_term1_eq p q Hp1 Hq1).
           ++ apply (RealSetoid.real_eq_plus_compat (p2_one_minus q)
                       (real_opp (real_mult (p2_one_minus q) (df2_inst_chisq_s1 p q Hq1)))
                       (p2_one_minus q) (real_opp (p2_one_minus p))).
              ** apply real_eq_refl.
              ** apply (RealSetoid.real_eq_opp_compat
                          (real_mult (p2_one_minus q) (df2_inst_chisq_s1 p q Hq1))
                          (p2_one_minus p)).
                 exact (df2_unit_scale (p2_one_minus q)
                          (real_inv_pos (p2_one_minus q) Hq1) (p2_one_minus p)
                          (real_inv_pos_correct (p2_one_minus q) Hq1)).
    + exact (dkc_gap_le_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1).
  - apply real_eq_sym.
    exact (df2_ratio_sq_eq (p2_one_minus q) (p2_one_minus q) (p2_one_minus p)
             Hq1 (real_inv_pos_correct (p2_one_minus q) Hq1)
             (df2_ratio1_minus_one_eq p q Hq1)).
Defined.

Lemma df2_inst_kl_le_cs_raw : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b (df2_inst_kl_j p q Hp Hq Hp1 Hq1) (div2_cs p q Hq Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  apply (leb3_le_b_eq_r (df2_inst_kl_j p q Hp Hq Hp1 Hq1)
           (df2_cs_inst q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1))
           (div2_cs p q Hq Hq1)).
  - apply (leb3_le_b_eq_l
             (real_plus
                (real_plus (real_mult q (df2_inst_kl_fa p q Hp Hq))
                           (real_opp (real_mult q
                                      (real_mult real_zero
                                                 (real_plus (df2_inst_chisq_s p q Hq)
                                                            (real_opp real_one))))))
                (real_plus (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                           (real_opp (real_mult (p2_one_minus q)
                                      (real_mult real_zero
                                                 (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                            (real_opp real_one)))))))
             (df2_inst_kl_j p q Hp Hq Hp1 Hq1)
             (df2_cs_inst q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1))).
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus (real_mult q (df2_inst_kl_fa p q Hp Hq))
                          (real_opp (real_mult q
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s p q Hq)
                                                           (real_opp real_one))))))
               (real_plus (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                          (real_opp (real_mult (p2_one_minus q)
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                           (real_opp real_one))))))
               (real_mult q (df2_inst_kl_fa p q Hp Hq))
               (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))).
      * exact (df2_sub_zero_r (real_mult q (df2_inst_kl_fa p q Hp Hq)) q
                 (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one))).
      * exact (df2_sub_zero_r
                 (real_mult (p2_one_minus q) (df2_inst_kl_fb p q Hp1 Hq1))
                 (p2_one_minus q)
                 (real_plus (df2_inst_chisq_s1 p q Hq1) (real_opp real_one))).
    + exact (df2_j_le_cs q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1)
               (df2_inst_kl_fa p q Hp Hq) (df2_inst_kl_fb p q Hp1 Hq1)
               real_zero (df2_inst_kl_up p q Hp Hq) (df2_inst_kl_up1 p q Hp1 Hq1)).
  - exact (df2_inst_chisq_eq p q Hq Hq1).
Defined.

Corollary df2_inst_kl_nonneg : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b real_zero (p2_kl2 p q Hp Hq Hp1 Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  apply (leb3_le_b_eq_r real_zero
           (df2_inst_kl_j p q Hp Hq Hp1 Hq1) (p2_kl2 p q Hp Hq Hp1 Hq1)).
  - exact (df2_j_nonneg q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1)
             Hq Hq1 (df2_norm_inst p q Hp Hq Hp1 Hq1)
             (df2_inst_kl_fa p q Hp Hq) (df2_inst_kl_fb p q Hp1 Hq1)
             real_zero
             (df2_inst_kl_hlow p q Hp Hq) (df2_inst_kl_hlow1 p q Hp1 Hq1)).
  - exact (df2_inst_kl_eq p q Hp Hq Hp1 Hq1).
Defined.

Corollary df2_inst_kl_le_cs : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q) (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1) (div2_cs p q Hq Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  apply (leb3_le_b_eq_l (df2_inst_kl_j p q Hp Hq Hp1 Hq1)
           (p2_kl2 p q Hp Hq Hp1 Hq1) (div2_cs p q Hq Hq1)).
  - exact (df2_inst_kl_eq p q Hp Hq Hp1 Hq1).
  - exact (df2_inst_kl_le_cs_raw p q Hp Hq Hp1 Hq1).
Defined.

(* ============================================================ *)
(* ---- 4. Hellinger instance: witness-square generator ----    *)
(* ============================================================ *)

(* Generator data f(s) := (sp - sq)^2 * inv q (equal to (sqrt s - 1)^2
   under the square-root witnesses sp^2 = p, sq^2 = q). *)

Definition df2_inst_hel_fa (p q sp sq : Real) (Hq : real_lt real_zero q) : Real :=
  real_mult (p2_tvsq sp sq) (real_inv_pos q Hq).

Definition df2_inst_hel_fb (p q sp1 sq1 : Real)
  (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  real_mult (p2_tvsq sp1 sq1) (real_inv_pos (p2_one_minus q) Hq1).

Definition df2_inst_hel_j (p q sp sq sp1 sq1 : Real)
  (Hq : real_lt real_zero q) (Hq1 : real_lt real_zero (p2_one_minus q)) : Real :=
  df2_j q (df2_inst_hel_fa p q sp sq Hq) (df2_inst_hel_fb p q sp1 sq1 Hq1).

(* ---- 4.1. Lower-support certificates for Hellinger (cdown := 0) ---- *)

Lemma df2_inst_hel_hlow : forall (p q sp sq : Real) (Hq : real_lt real_zero q),
  real_le_b (real_mult real_zero
                       (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one)))
            (df2_inst_hel_fa p q sp sq Hq).
Proof.
  intros p q sp sq Hq.
  apply (leb3_le_b_eq_l real_zero
           (real_mult real_zero
              (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one)))
           (df2_inst_hel_fa p q sp sq Hq)).
  - (remember (df2_inst_chisq_s p q Hq) as S;
      apply real_eq_sym; d2_ring_eq).
  - apply (leb3_le_b_eq_r real_zero
             (real_mult (real_inv_pos q Hq) (p2_tvsq sp sq))
             (real_mult (p2_tvsq sp sq) (real_inv_pos q Hq))).
    + apply (leb3_le_b_eq_l (real_mult (real_inv_pos q Hq) real_zero) real_zero
               (real_mult (real_inv_pos q Hq) (p2_tvsq sp sq))).
      * (remember (real_inv_pos q Hq) as iq; d2_ring_eq).
      * exact (leb3_le_b_pos_scale_l real_zero (p2_tvsq sp sq)
                 (real_inv_pos q Hq)
                 (real_square_nonneg_B (p2_diff sp sq))
                 (real_inv_pos_pos q Hq)).
    + apply real_mult_comm.
Defined.

Lemma df2_inst_hel_hlow1 : forall (p q sp1 sq1 : Real)
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b (real_mult real_zero
                       (real_plus (df2_inst_chisq_s1 p q Hq1)
                                  (real_opp real_one)))
            (df2_inst_hel_fb p q sp1 sq1 Hq1).
Proof.
  intros p q sp1 sq1 Hq1.
  apply (leb3_le_b_eq_l real_zero
           (real_mult real_zero
              (real_plus (df2_inst_chisq_s1 p q Hq1) (real_opp real_one)))
           (df2_inst_hel_fb p q sp1 sq1 Hq1)).
  - (remember (df2_inst_chisq_s1 p q Hq1) as S1;
      apply real_eq_sym; d2_ring_eq).
  - apply (leb3_le_b_eq_r real_zero
             (real_mult (real_inv_pos (p2_one_minus q) Hq1) (p2_tvsq sp1 sq1))
             (real_mult (p2_tvsq sp1 sq1) (real_inv_pos (p2_one_minus q) Hq1))).
    + apply (leb3_le_b_eq_l
               (real_mult (real_inv_pos (p2_one_minus q) Hq1) real_zero)
               real_zero
               (real_mult (real_inv_pos (p2_one_minus q) Hq1) (p2_tvsq sp1 sq1))).
      * (remember (real_inv_pos (p2_one_minus q) Hq1) as iq1; d2_ring_eq).
      * exact (leb3_le_b_pos_scale_l real_zero (p2_tvsq sp1 sq1)
                 (real_inv_pos (p2_one_minus q) Hq1)
                 (real_square_nonneg_B (p2_diff sp1 sq1))
                 (real_inv_pos_pos (p2_one_minus q) Hq1)).
    + apply real_mult_comm.
Defined.

(* ---- 4.2. Substitution identity: J_hel == dhe_h2 ---- *)

Lemma df2_inst_hel_eq : forall (p q sp sq sp1 sq1 : Real)
  (Hq : real_lt real_zero q) (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (df2_inst_hel_j p q sp sq sp1 sq1 Hq Hq1)
          (dhe_h2 p q sp sq sp1 sq1).
Proof.
  intros p q sp sq sp1 sq1 Hq Hq1.
  unfold df2_inst_hel_j, df2_j, df2_inst_hel_fa, df2_inst_hel_fb, dhe_h2.
  apply (RealSetoid.real_eq_plus_compat
           (real_mult q (real_mult (p2_tvsq sp sq) (real_inv_pos q Hq)))
           (real_mult (p2_one_minus q)
                      (real_mult (p2_tvsq sp1 sq1)
                                 (real_inv_pos (p2_one_minus q) Hq1)))
           (p2_tvsq sp sq)
           (p2_tvsq sp1 sq1)).
  - exact (df2_unit_scale q (real_inv_pos q Hq) (p2_tvsq sp sq)
             (real_inv_pos_correct q Hq)).
  - exact (df2_unit_scale (p2_one_minus q) (real_inv_pos (p2_one_minus q) Hq1)
             (p2_tvsq sp1 sq1)
             (real_inv_pos_correct (p2_one_minus q) Hq1)).
Defined.

(* ---- 4.3. Upper-support certificates (Hellinger <= gap <= chi-square) ---- *)

Lemma df2_inst_hel_up : forall (p q sp sq : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_le_b
    (real_plus (real_mult q (df2_inst_hel_fa p q sp sq Hq))
               (real_opp (real_mult q
                            (real_mult real_zero
                                       (real_plus (df2_inst_chisq_s p q Hq)
                                                  (real_opp real_one))))))
    (real_mult q (real_mult (real_plus (df2_inst_chisq_s p q Hq)
                                       (real_opp real_one))
                            (real_plus (df2_inst_chisq_s p q Hq)
                                       (real_opp real_one)))).
Proof.
  intros p q sp sq Hp Hq Hsp Hsq Hspe Hsqe.
  apply (leb3_le_b_eq_r
           (real_plus (real_mult q (df2_inst_hel_fa p q sp sq Hq))
                      (real_opp (real_mult q
                                 (real_mult real_zero
                                            (real_plus (df2_inst_chisq_s p q Hq)
                                                       (real_opp real_one))))))
           (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
           (real_mult q (real_mult (real_plus (df2_inst_chisq_s p q Hq)
                                              (real_opp real_one))
                                   (real_plus (df2_inst_chisq_s p q Hq)
                                              (real_opp real_one))))).
  - apply (leb3_le_b_eq_l (p2_tvsq sp sq)
             (real_plus (real_mult q (df2_inst_hel_fa p q sp sq Hq))
                        (real_opp (real_mult q
                                   (real_mult real_zero
                                              (real_plus (df2_inst_chisq_s p q Hq)
                                                         (real_opp real_one))))))
             (real_mult (p2_tvsq p q) (real_inv_pos q Hq))).
    + apply real_eq_sym.
      apply (real_eq_trans
               (real_plus (real_mult q (df2_inst_hel_fa p q sp sq Hq))
                          (real_opp (real_mult q
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s p q Hq)
                                                           (real_opp real_one))))))
               (real_mult q (df2_inst_hel_fa p q sp sq Hq))
               (p2_tvsq sp sq)).
      * exact (df2_sub_zero_r (real_mult q (df2_inst_hel_fa p q sp sq Hq)) q
                 (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one))).
      * unfold df2_inst_hel_fa.
        exact (df2_unit_scale q (real_inv_pos q Hq) (p2_tvsq sp sq)
                 (real_inv_pos_correct q Hq)).
    + apply (real_le_b_trans (p2_tvsq sp sq)
               (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
               (real_mult (p2_tvsq p q) (real_inv_pos q Hq))).
      * exact (dhe_gap_ge_h2term p q sp sq Hp Hq Hsp Hsq Hspe Hsqe).
      * exact (dkc_gap_le_term p q Hp Hq).
  - apply real_eq_sym.
    exact (df2_ratio_sq_eq q q p Hq (real_inv_pos_correct q Hq)
             (df2_ratio_minus_one_eq p q Hq)).
Defined.

Lemma df2_inst_hel_up1 : forall (p q sp1 sq1 : Real)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q)),
  real_le_b
    (real_plus (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
               (real_opp (real_mult (p2_one_minus q)
                            (real_mult real_zero
                                       (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                  (real_opp real_one))))))
    (real_mult (p2_one_minus q)
               (real_mult (real_plus (df2_inst_chisq_s1 p q Hq1)
                                     (real_opp real_one))
                          (real_plus (df2_inst_chisq_s1 p q Hq1)
                                     (real_opp real_one)))).
Proof.
  intros p q sp1 sq1 Hp1 Hq1 Hsp1 Hsq1 Hsp1e Hsq1e.
  apply (leb3_le_b_eq_r
           (real_plus (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                      (real_opp (real_mult (p2_one_minus q)
                                 (real_mult real_zero
                                            (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                       (real_opp real_one))))))
           (real_mult (p2_tvsq (p2_one_minus p) (p2_one_minus q))
                      (real_inv_pos (p2_one_minus q) Hq1))
           (real_mult (p2_one_minus q)
                      (real_mult (real_plus (df2_inst_chisq_s1 p q Hq1)
                                            (real_opp real_one))
                                 (real_plus (df2_inst_chisq_s1 p q Hq1)
                                            (real_opp real_one))))).
  - apply (leb3_le_b_eq_l (p2_tvsq sp1 sq1)
             (real_plus (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                        (real_opp (real_mult (p2_one_minus q)
                                   (real_mult real_zero
                                              (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                         (real_opp real_one))))))
             (real_mult (p2_tvsq (p2_one_minus p) (p2_one_minus q))
                        (real_inv_pos (p2_one_minus q) Hq1))).
    + apply real_eq_sym.
      apply (real_eq_trans
               (real_plus (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                          (real_opp (real_mult (p2_one_minus q)
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                           (real_opp real_one))))))
               (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
               (p2_tvsq sp1 sq1)).
      * exact (df2_sub_zero_r
                 (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                 (p2_one_minus q)
                 (real_plus (df2_inst_chisq_s1 p q Hq1) (real_opp real_one))).
      * unfold df2_inst_hel_fb.
        exact (df2_unit_scale (p2_one_minus q)
                 (real_inv_pos (p2_one_minus q) Hq1) (p2_tvsq sp1 sq1)
                 (real_inv_pos_correct (p2_one_minus q) Hq1)).
    + apply (real_le_b_trans (p2_tvsq sp1 sq1)
               (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                          (real_plus (p2_one_minus q) (real_opp (p2_one_minus p))))
               (real_mult (p2_tvsq (p2_one_minus p) (p2_one_minus q))
                          (real_inv_pos (p2_one_minus q) Hq1))).
      * exact (dhe_gap_ge_h2term (p2_one_minus p) (p2_one_minus q) sp1 sq1
                 Hp1 Hq1 Hsp1 Hsq1 Hsp1e Hsq1e).
      * exact (dkc_gap_le_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1).
  - apply real_eq_sym.
    exact (df2_ratio_sq_eq (p2_one_minus q) (p2_one_minus q) (p2_one_minus p)
             Hq1 (real_inv_pos_correct (p2_one_minus q) Hq1)
             (df2_ratio1_minus_one_eq p q Hq1)).
Defined.

(* ---- 4.4. Hellinger corollaries: H^2 >=_B 0 and H^2 <=_B chi-square ---- *)

Lemma df2_inst_hel_le_cs_raw : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q)),
  real_le_b (df2_inst_hel_j p q sp sq sp1 sq1 Hq Hq1) (div2_cs p q Hq Hq1).
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1 Hspe Hsqe Hsp1e Hsq1e.
  apply (leb3_le_b_eq_r (df2_inst_hel_j p q sp sq sp1 sq1 Hq Hq1)
           (df2_cs_inst q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1))
           (div2_cs p q Hq Hq1)).
  - apply (leb3_le_b_eq_l
             (real_plus
                (real_plus (real_mult q (df2_inst_hel_fa p q sp sq Hq))
                           (real_opp (real_mult q
                                      (real_mult real_zero
                                                 (real_plus (df2_inst_chisq_s p q Hq)
                                                            (real_opp real_one))))))
                (real_plus (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                           (real_opp (real_mult (p2_one_minus q)
                                      (real_mult real_zero
                                                 (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                            (real_opp real_one)))))))
             (df2_inst_hel_j p q sp sq sp1 sq1 Hq Hq1)
             (df2_cs_inst q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1))).
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus (real_mult q (df2_inst_hel_fa p q sp sq Hq))
                          (real_opp (real_mult q
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s p q Hq)
                                                           (real_opp real_one))))))
               (real_plus (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                          (real_opp (real_mult (p2_one_minus q)
                                     (real_mult real_zero
                                                (real_plus (df2_inst_chisq_s1 p q Hq1)
                                                           (real_opp real_one))))))
               (real_mult q (df2_inst_hel_fa p q sp sq Hq))
               (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))).
      * exact (df2_sub_zero_r (real_mult q (df2_inst_hel_fa p q sp sq Hq)) q
                 (real_plus (df2_inst_chisq_s p q Hq) (real_opp real_one))).
      * exact (df2_sub_zero_r
                 (real_mult (p2_one_minus q) (df2_inst_hel_fb p q sp1 sq1 Hq1))
                 (p2_one_minus q)
                 (real_plus (df2_inst_chisq_s1 p q Hq1) (real_opp real_one))).
    + exact (df2_j_le_cs q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1)
               (df2_inst_hel_fa p q sp sq Hq) (df2_inst_hel_fb p q sp1 sq1 Hq1)
               real_zero (df2_inst_hel_up p q sp sq Hp Hq Hsp Hsq Hspe Hsqe)
               (df2_inst_hel_up1 p q sp1 sq1 Hp1 Hq1 Hsp1 Hsq1 Hsp1e Hsq1e)).
  - exact (df2_inst_chisq_eq p q Hq Hq1).
Defined.

Corollary df2_inst_hel_nonneg : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q)),
  real_le_b real_zero (dhe_h2 p q sp sq sp1 sq1).
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1 Hspe Hsqe Hsp1e Hsq1e.
  apply (leb3_le_b_eq_r real_zero
           (df2_inst_hel_j p q sp sq sp1 sq1 Hq Hq1) (dhe_h2 p q sp sq sp1 sq1)).
  - exact (df2_j_nonneg q (df2_inst_chisq_s p q Hq) (df2_inst_chisq_s1 p q Hq1)
             Hq Hq1 (df2_norm_inst p q Hp Hq Hp1 Hq1)
             (df2_inst_hel_fa p q sp sq Hq) (df2_inst_hel_fb p q sp1 sq1 Hq1)
             real_zero
             (df2_inst_hel_hlow p q sp sq Hq) (df2_inst_hel_hlow1 p q sp1 sq1 Hq1)).
  - exact (df2_inst_hel_eq p q sp sq sp1 sq1 Hq Hq1).
Defined.

Corollary df2_inst_hel_le_cs : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q)),
  real_le_b (dhe_h2 p q sp sq sp1 sq1) (div2_cs p q Hq Hq1).
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1 Hspe Hsqe Hsp1e Hsq1e.
  apply (leb3_le_b_eq_l (df2_inst_hel_j p q sp sq sp1 sq1 Hq Hq1)
           (dhe_h2 p q sp sq sp1 sq1) (div2_cs p q Hq Hq1)).
  - exact (df2_inst_hel_eq p q sp sq sp1 sq1 Hq Hq1).
  - exact (df2_inst_hel_le_cs_raw p q sp sq sp1 sq1 Hp Hq Hp1 Hq1
             Hsp Hsq Hsp1 Hsq1 Hspe Hsqe Hsp1e Hsq1e).
Defined.

(* ============================================================ *)
(* ---- 5. Remark on generic TV^2 lower bounds ----             *)
(* ============================================================ *)
(* A generic lower bound of the form TV^2 <=_B c * J_f requires
   instance-specific curvature certificates comparing f(u) against a
   quadratic lower support at u = 1 (c = 1 for chi-square, c = 2 for
   KL divergence via Pinsker's inequality, c = 2 for squared Hellinger
   distance), together with a two-point assembly bridge for p2_tvsq.
   Those instance-specific curvature certificates are left outside the
   present linear-support skeleton. *)

(* ============================================================ *)
(* ---- Assumption audit ----                                   *)
(* ============================================================ *)

Print Assumptions df2_unit_scale.
Print Assumptions df2_unit_scale_sq.
Print Assumptions df2_care_sum_zero.
Print Assumptions df2_j_nonneg.
Print Assumptions df2_j_le_cs.
Print Assumptions df2_norm_inst.
Print Assumptions df2_ratio_minus_one_eq.
Print Assumptions df2_ratio1_minus_one_eq.
Print Assumptions df2_ratio_sq_eq.
Print Assumptions df2_inst_chisq_eq.
Print Assumptions df2_inst_chisq_hlow.
Print Assumptions df2_inst_chisq_nonneg.
Print Assumptions df2_sub_zero_r.
Print Assumptions df2_fanout_ring.
Print Assumptions df2_E_mirror_nonneg.
Print Assumptions df2_inst_kl_f_nonneg.
Print Assumptions df2_inst_kl_hlow.
Print Assumptions df2_inst_kl_hlow1.
Print Assumptions df2_log_split_mirror.
Print Assumptions df2_inst_kl_term_eq.
Print Assumptions df2_inst_kl_term1_eq.
Print Assumptions df2_inst_kl_eq.
Print Assumptions df2_inst_kl_up.
Print Assumptions df2_inst_kl_up1.
Print Assumptions df2_inst_kl_le_cs_raw.
Print Assumptions df2_inst_kl_nonneg.
Print Assumptions df2_inst_kl_le_cs.
Print Assumptions df2_inst_hel_hlow.
Print Assumptions df2_inst_hel_hlow1.
Print Assumptions df2_inst_hel_eq.
Print Assumptions df2_inst_hel_up.
Print Assumptions df2_inst_hel_up1.
Print Assumptions df2_inst_hel_le_cs_raw.
Print Assumptions df2_inst_hel_nonneg.
Print Assumptions df2_inst_hel_le_cs.
