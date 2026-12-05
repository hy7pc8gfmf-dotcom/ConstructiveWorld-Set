(* ========================================================================= *)
(* Module   : UpReqTempDualList                                              *)
(* Mission. General list carrier for the temperature-family duality: from    *)
(*   equal entropy, equal expected energy, and normalization, with the       *)
(*   candidate pointwise positive, it derives the designated-point equality  *)
(*   p s0 = p_T s0 on the decomposed carrier app l1 (cons s0 l2), and        *)
(*   assembles the five-clause certificate temp_energy_dual_closed_list      *)
(*   (normalization, positivity, energy constraint, optimality, uniqueness)  *)
(*   in sigT form.                                                           *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,             *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,            *)
(*   S14_B5BatchBlock, S15_TailFEPUp, UpRealLeB, G08_Gibbs, UpReqTempDefs,   *)
(*   UpReqEntropyDeficitTemp, UpReqEntropyMaxTemp, UpReqKLSTangent,          *)
(*   UpReqTempDual.                                                          *)
(* References. Gibbs (Boltzmann) temperature family; stdlib List fold sums;  *)
(*   Bishop constructive order carrier of UpRealLeB.                         *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" UpReqTempDualList.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpRealLeB.
Require Import G08_Gibbs.
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqEntropyMaxTemp.
Require Import UpReqKLSTangent.
Require Import UpReqTempDual.

(* ============================================================ *)
(* Section 1: helper lemmas for the general list carrier.        *)
(* ============================================================ *)

(* Constant-zero fold: a list of pointwise zeros sums to zero.        *)
(* nil case by real_eq_refl, cons case by comm plus plus_zero.        *)
Lemma t34_list_sum_const_zero : forall (X : Type) (l : list X),
  real_eq (real_list_sum X (fun _ : X => real_zero) l) real_zero.
Proof.
  intros X l. induction l as [| w l IH].
  - apply real_eq_refl.
  - (* cons: sum (cons w l) = 0 + sum l = sum l + 0 = sum l = 0, via   *)
    (*   refl, comm, plus_zero and IH. No simpl: simpl would delta     *)
    (*   expand real_zero and the unfolded shape would miss the        *)
    (*   library lemma.                                                *)
    exact (real_eq_trans
             (real_list_sum X (fun _ : X => real_zero) (cons w l))
             (real_list_sum X (fun _ : X => real_zero) l)
             real_zero
             (real_eq_trans
                (real_plus real_zero
                   (real_list_sum X (fun _ : X => real_zero) l))
                (real_plus (real_list_sum X (fun _ : X => real_zero) l)
                           real_zero)
                (real_list_sum X (fun _ : X => real_zero) l)
                (real_plus_comm real_zero
                   (real_list_sum X (fun _ : X => real_zero) l))
                (real_plus_zero (real_list_sum X (fun _ : X => real_zero) l)))
             IH).
Defined.

(* Pointwise zero <=_B implies sum zero <=_B, closed by direct        *)
(* induction at the real_le_b unfolding level.                        *)
Lemma t34_list_sum_le_b_nonneg : forall (X : Type) (f : X -> Real) (l : list X),
  (forall w : X, real_le_b real_zero (f w)) ->
  real_le_b real_zero (real_list_sum X f l).
Proof.
  intros X f l Hpt.
  unfold real_le_b.
  induction l as [| w l IH].
  - (* nil: sum nil = 0 closes by the iota-side conversion check;        *)
    (*   0 < 0 + eps is the lt-shift lemma applied directly.             *)
    intros eps Heps.
    exact (real_lt_plus_r_zero real_zero eps Heps).
  - (* cons: eps-halving witness, pointwise and induction branches,      *)
    (*   closed by the four-part real_lt_compat reshaping.               *)
    intros eps Heps.
    assert (Hpos : real_lt real_zero (real_mult eps gibbsd_half)).
    { exact (real_mult_positive eps gibbsd_half Heps gibbsd_half_pos). }
    assert (Ha : real_lt real_zero
                   (real_plus (f w) (real_mult eps gibbsd_half))).
    { exact (Hpt w (real_mult eps gibbsd_half) Hpos). }
    assert (Ht : real_lt real_zero
                   (real_plus (real_list_sum X f l)
                              (real_mult eps gibbsd_half))).
    { exact (IH (real_mult eps gibbsd_half) Hpos). }
    apply (RealSetoid.real_lt_compat
             (real_plus real_zero real_zero)
             real_zero
             (real_plus (real_plus (f w) (real_mult eps gibbsd_half))
                        (real_plus (real_list_sum X f l)
                                   (real_mult eps gibbsd_half)))
             (real_plus (real_plus (f w) (real_list_sum X f l)) eps)).
    + exact (real_plus_zero real_zero).
    + exact (real_eq_trans
               (real_plus (real_plus (f w) (real_mult eps gibbsd_half))
                          (real_plus (real_list_sum X f l)
                                     (real_mult eps gibbsd_half)))
               (real_plus (real_plus (f w) (real_list_sum X f l))
                          (real_plus (real_mult eps gibbsd_half)
                                     (real_mult eps gibbsd_half)))
               (real_plus (real_plus (f w) (real_list_sum X f l)) eps)
               (real_plus_swap_mid (f w) (real_mult eps gibbsd_half)
                                   (real_list_sum X f l)
                                   (real_mult eps gibbsd_half))
               (RealSetoid.real_eq_plus_compat
                  (real_plus (f w) (real_list_sum X f l))
                  (real_plus (real_mult eps gibbsd_half)
                             (real_mult eps gibbsd_half))
                  (real_plus (f w) (real_list_sum X f l))
                  eps
                  (real_eq_refl (real_plus (f w) (real_list_sum X f l)))
                  (gibbsd_half_sum eps))).
    + exact (real_lt_plus_compat _ _ _ _ Ha Ht).
Defined.

(* Nonemptiness of the decomposed carrier, feeding the positivity     *)
(* interface slot; the two prefix cases close by discriminate, and    *)
(* the conclusion exits in Set through Empty_set.                     *)
Lemma t34_app_cons_nonnil : forall (X : Type) (l1 : list X) (s0 : X) (l2 : list X),
  app l1 (cons s0 l2) = nil -> Empty_set.
Proof.
  intros X l1 s0 l2 H. destruct l1.
  - simpl in H. discriminate H.
  - simpl in H. discriminate H.
Defined.

(* Main extraction lemma. On the decomposed carrier app l1 (cons s0   *)
(* l2), pointwise zero <=_B plus a fold equal to zero force the       *)
(* designated-position term to equal zero.                            *)
(* Prefix induction: the nil case clamps the two-term head            *)
(* (clamp_head); the cons case clamps the tail sum (clamp_head_r)     *)
(* and continues by induction. Grade note: the Bishop <=_B grade      *)
(* (UpRealLeB) is the constructively reachable form; only an exact    *)
(* Or-form extraction at every position would touch the trichotomy    *)
(* decidability bound.                                                *)
Lemma t34_list_sum_zero_extract : forall (X : Type) (f : X -> Real)
    (l1 : list X) (s0 : X) (l2 : list X),
  (forall w : X, real_le_b real_zero (f w)) ->
  real_eq (real_list_sum X f (app l1 (cons s0 l2))) real_zero ->
  real_eq real_zero (f s0).
Proof.
  intros X f l1.
  induction l1 as [| w l1 IH]; intros s0 l2 Hpt Hsum.
  - (* Empty prefix: app nil reduces (change keeps the delta shape       *)
    (*   stable); the two-term clamp takes the head term, the unfolded  *)
    (*   shape matches by the exact-side conversion check.               *)
    change (real_eq (real_list_sum X f (cons s0 l2)) real_zero) in Hsum.
    exact (gibbe2_clamp_head (f s0) (real_list_sum X f l2)
             (Hpt s0)
             (t34_list_sum_le_b_nonneg X f l2 Hpt)
             Hsum).
  - (* Nonempty prefix: app cons reduces, the two-term clamp takes the   *)
    (*   tail sum, and induction advances into the remaining prefix.     *)
    change (real_eq
              (real_plus (f w) (real_list_sum X f (app l1 (cons s0 l2))))
              real_zero) in Hsum.
    assert (Htail : real_eq (real_list_sum X f (app l1 (cons s0 l2))) real_zero).
    { apply (real_eq_sym real_zero
               (real_list_sum X f (app l1 (cons s0 l2)))).
      exact (gibbe2_clamp_head_r (f w)
               (real_list_sum X f (app l1 (cons s0 l2)))
               (Hpt w)
               (t34_list_sum_le_b_nonneg X f (app l1 (cons s0 l2)) Hpt)
               Hsum). }
    exact (IH s0 l2 Hpt Htail).
Defined.

(* ============================================================ *)
(* Section 2: general list pointwise extraction, main theorem    *)
(*   t34_gibbs_equality_list. This is the general list           *)
(*   decomposed-position generalization of                       *)
(*   gibbe2_gibbs_equality_bool (G08, two-state Boolean sample): *)
(*   double normalization plus sum kl_term = 0 force p s0 = q s0 *)
(*   at the designated position. The chain is the five-step      *)
(*   termwise kl_term elimination chain.                         *)
(* ============================================================ *)
Theorem t34_gibbs_equality_list :
  forall (X : Type) (p q : X -> Real)
    (Hp : forall s : X, real_lt real_zero (p s))
    (Hq : forall s : X, real_lt real_zero (q s))
    (l1 : list X) (s0 : X) (l2 : list X)
    (Hnp : real_eq (real_list_sum X p (app l1 (cons s0 l2))) real_one)
    (Hnq : real_eq (real_list_sum X q (app l1 (cons s0 l2))) real_one),
    real_eq (real_list_sum X
               (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
               (app l1 (cons s0 l2)))
            real_zero ->
    real_eq (p s0) (q s0).
Proof.
  intros X p q Hp Hq l1 s0 l2 Hnp Hnq Hkl.
  (* Step 1: sum (p - q) = 0, from gibbsd_list_sum_minus plus double   *)
  (*   normalization plus plus_opp.                                    *)
  assert (HsumG : real_eq
           (real_list_sum X
              (fun s : X => real_plus (p s) (real_opp (q s)))
              (app l1 (cons s0 l2)))
           real_zero).
  { apply (real_eq_trans
             (real_list_sum X
                (fun s : X => real_plus (p s) (real_opp (q s)))
                (app l1 (cons s0 l2)))
             (real_plus (real_list_sum X p (app l1 (cons s0 l2)))
                        (real_opp (real_list_sum X q (app l1 (cons s0 l2)))))
             real_zero).
    - exact (gibbsd_list_sum_minus X p q (app l1 (cons s0 l2))).
    - apply (real_eq_trans
               (real_plus (real_list_sum X p (app l1 (cons s0 l2)))
                          (real_opp (real_list_sum X q (app l1 (cons s0 l2)))))
               (real_plus real_one (real_opp real_one))
               real_zero).
      + apply (RealSetoid.real_eq_plus_compat
                 (real_list_sum X p (app l1 (cons s0 l2)))
                 (real_opp (real_list_sum X q (app l1 (cons s0 l2))))
                 real_one
                 (real_opp real_one)
                 Hnp
                 (RealSetoid.real_eq_opp_compat
                    (real_list_sum X q (app l1 (cons s0 l2)))
                    real_one Hnq)).
      + exact (real_plus_opp real_one). }
  (* Step 2: sum (kl + -(p - q)) = 0, from the add split sum, the opp  *)
  (*   reshaping, and the two zero branches.                           *)
  assert (HsumD : real_eq
           (real_list_sum X
              (fun s : X => real_plus
                 (real_kl_term (p s) (q s) (Hp s) (Hq s))
                 (real_opp (real_plus (p s) (real_opp (q s)))))
              (app l1 (cons s0 l2)))
           real_zero).
  { apply (real_eq_trans
             (real_list_sum X
                (fun s : X => real_plus
                   (real_kl_term (p s) (q s) (Hp s) (Hq s))
                   (real_opp (real_plus (p s) (real_opp (q s)))))
                (app l1 (cons s0 l2)))
             (real_plus
                (real_list_sum X
                   (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                   (app l1 (cons s0 l2)))
                (real_opp
                   (real_list_sum X
                      (fun s : X => real_plus (p s) (real_opp (q s)))
                      (app l1 (cons s0 l2)))))
             real_zero).
    - apply (real_eq_trans
               (real_list_sum X
                  (fun s : X => real_plus
                     (real_kl_term (p s) (q s) (Hp s) (Hq s))
                     (real_opp (real_plus (p s) (real_opp (q s)))))
                  (app l1 (cons s0 l2)))
               (real_plus
                  (real_list_sum X
                     (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                     (app l1 (cons s0 l2)))
                  (real_list_sum X
                     (fun s : X => real_opp (real_plus (p s) (real_opp (q s))))
                     (app l1 (cons s0 l2))))
               (real_plus
                  (real_list_sum X
                     (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                     (app l1 (cons s0 l2)))
                  (real_opp
                     (real_list_sum X
                        (fun s : X => real_plus (p s) (real_opp (q s)))
                        (app l1 (cons s0 l2)))))).
      + exact (real_list_sum_add X
                 (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                 (fun s : X => real_opp (real_plus (p s) (real_opp (q s))))
                 (app l1 (cons s0 l2))).
      + apply (RealSetoid.real_eq_plus_compat
                 (real_list_sum X
                    (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                    (app l1 (cons s0 l2)))
                 (real_list_sum X
                    (fun s : X => real_opp (real_plus (p s) (real_opp (q s))))
                    (app l1 (cons s0 l2)))
                 (real_list_sum X
                    (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                    (app l1 (cons s0 l2)))
                 (real_opp
                    (real_list_sum X
                       (fun s : X => real_plus (p s) (real_opp (q s)))
                       (app l1 (cons s0 l2))))
                 (real_eq_refl
                    (real_list_sum X
                       (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                       (app l1 (cons s0 l2))))
                 (real_list_sum_opp X
                    (fun s : X => real_plus (p s) (real_opp (q s)))
                    (app l1 (cons s0 l2)))).
    - apply (real_eq_trans
               (real_plus
                  (real_list_sum X
                     (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                     (app l1 (cons s0 l2)))
                  (real_opp
                     (real_list_sum X
                        (fun s : X => real_plus (p s) (real_opp (q s)))
                        (app l1 (cons s0 l2)))))
               (real_plus real_zero (real_opp real_zero))
               real_zero).
      + apply (RealSetoid.real_eq_plus_compat
                 (real_list_sum X
                    (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
                    (app l1 (cons s0 l2)))
                 (real_opp
                    (real_list_sum X
                       (fun s : X => real_plus (p s) (real_opp (q s)))
                       (app l1 (cons s0 l2))))
                 real_zero
                 (real_opp real_zero)
                 Hkl
                 (RealSetoid.real_eq_opp_compat
                    (real_list_sum X
                       (fun s : X => real_plus (p s) (real_opp (q s)))
                       (app l1 (cons s0 l2)))
                    real_zero HsumG)).
      + apply (real_eq_trans
                 (real_plus real_zero (real_opp real_zero))
                 (real_plus real_zero real_zero)
                 real_zero).
        * apply (RealSetoid.real_eq_plus_compat real_zero
                    (real_opp real_zero) real_zero real_zero
                    (real_eq_refl real_zero) (real_opp_zero)).
        * exact (real_plus_zero real_zero). }
  (* Step 3: pointwise zero <=_B for kl + -(p - q), from the D0        *)
  (*   tangent slot plus the B3 difference positivity.                 *)
  assert (HptD : forall s : X,
           real_le_b real_zero
             (real_plus (real_kl_term (p s) (q s) (Hp s) (Hq s))
                        (real_opp (real_plus (p s) (real_opp (q s)))))).
  { intro s.
    exact (gibbe2_le_b_nonneg_diff
             (real_plus (p s) (real_opp (q s)))
             (real_kl_term (p s) (q s) (Hp s) (Hq s))
             (gibbsd_gibbs_pointwise_B X p q s (Hp s) (Hq s))). }
  (* Step 4: decomposed-position extraction (main helper) gives        *)
  (*   D s0 = 0.                                                       *)
  assert (Hclamp0 : real_eq real_zero
           (real_plus (real_kl_term (p s0) (q s0) (Hp s0) (Hq s0))
                      (real_opp (real_plus (p s0) (real_opp (q s0)))))).
  { exact (t34_list_sum_zero_extract X
             (fun s : X => real_plus
                (real_kl_term (p s) (q s) (Hp s) (Hq s))
                (real_opp (real_plus (p s) (real_opp (q s)))))
             l1 s0 l2 HptD HsumD). }
  (* Step 5: kl = p - q (D0), tangent equality (D1), injectivity (T1), *)
  (*   then p = q.                                                     *)
  assert (HkG : real_eq (real_kl_term (p s0) (q s0) (Hp s0) (Hq s0))
                        (real_plus (p s0) (real_opp (q s0)))).
  { exact (gibbe2_kl_eq_of_w_zero (p s0) (q s0) (Hp s0) (Hq s0)
             (real_eq_sym _ _ Hclamp0)). }
  assert (Htan : real_eq
           (real_log
              (real_mult (q s0) (real_inv_pos (p s0) (Hp s0)))
              (real_mult_positive (q s0) (real_inv_pos (p s0) (Hp s0))
                 (Hq s0) (real_inv_pos_pos (p s0) (Hp s0))))
           (real_plus
              (real_mult (q s0) (real_inv_pos (p s0) (Hp s0)))
              (real_opp real_one))).
  { exact (gibbe2_tangent_eq (p s0) (q s0) (Hp s0) (Hq s0) HkG). }
  assert (Hu1 : real_eq
           (real_mult (q s0) (real_inv_pos (p s0) (Hp s0))) real_one).
  { exact (t1_log_eq_linear_inject
             (real_mult (q s0) (real_inv_pos (p s0) (Hp s0)))
             (real_mult_positive (q s0) (real_inv_pos (p s0) (Hp s0))
                (Hq s0) (real_inv_pos_pos (p s0) (Hp s0)))
             Htan). }
  apply (real_eq_trans (p s0)
           (real_mult (p s0) (real_mult (q s0) (real_inv_pos (p s0) (Hp s0))))
           (q s0)).
  - apply (real_eq_trans (p s0) (real_mult (p s0) real_one)
             (real_mult (p s0) (real_mult (q s0) (real_inv_pos (p s0) (Hp s0))))).
    + apply (real_eq_sym (real_mult (p s0) real_one) (p s0)
               (real_mult_one (p s0))).
    + apply (RealSetoid.real_eq_mult_compat (p s0) real_one (p s0)
               (real_mult (q s0) (real_inv_pos (p s0) (Hp s0)))
               (real_eq_refl (p s0))
               (real_eq_sym (real_mult (q s0) (real_inv_pos (p s0) (Hp s0)))
                  real_one Hu1)).
  - exact (gibbsd_p_mult_ratio (p s0) (q s0) (Hp s0)).
Defined.

(* ============================================================ *)
(* Section 3: Section ListTempDual, general list carrier         *)
(*   assembly. The carrier is the decomposed form                *)
(*   app l1 (cons s0 l2) (same shape as the Part 4 precedent);   *)
(*   the four sum-face interfaces and the monotone extension     *)
(*   slot are supplied off the shelf by the S08 real_list_sum    *)
(*   family.                                                     *)
(* ============================================================ *)
Section ListTempDual.

Variable X : Type.
Variable l1 : list X.
Variable s0 : X.
Variable l2 : list X.
Variable T0 : Real.
Variable T0_pos : real_lt real_zero T0.
Variable e0 : X -> Real.

(* Sum face and the five interfaces, all supplied at full arity by    *)
(* the S08 real_list_sum family.                                      *)
Let Lst : list X := app l1 (cons s0 l2).
Let lsumf : (X -> Real) -> Real := fun f : X -> Real => real_list_sum X f Lst.
Let lpos : forall f : X -> Real,
    (forall w : X, real_lt real_zero (f w)) -> real_lt real_zero (lsumf f) :=
  fun (f : X -> Real) (Hf : forall w : X, real_lt real_zero (f w)) =>
    (* The Set-carrier nonemptiness lemma feeds the upstream Prop       *)
    (*   nonnil slot through the empty elimination (proof-level         *)
    (*   scaffold only; the exit type stays real_lt in Set).            *)
    real_list_sum_pos X f Lst Hf
      (fun Hc : app l1 (cons s0 l2) = nil =>
         match t34_app_cons_nonnil X l1 s0 l2 Hc with end).
Let lext : forall (f g : X -> Real),
    (forall w : X, real_eq (f w) (g w)) -> real_eq (lsumf f) (lsumf g) :=
  fun (f g : X -> Real) (Hfg : forall w : X, real_eq (f w) (g w)) =>
    real_list_sum_ext X f g Lst Hfg.
Let lle : forall (f g : X -> Real),
    (forall w : X, real_le (f w) (g w)) -> real_le (lsumf f) (lsumf g) :=
  fun (f g : X -> Real) (Hfg : forall w : X, real_le (f w) (g w)) =>
    real_list_sum_le X f g Lst Hfg.
Let llinear : forall (a : Real) (f : X -> Real),
    real_eq (lsumf (fun w : X => real_mult a (f w)))
            (real_mult a (lsumf f)) :=
  fun (a : Real) (f : X -> Real) => real_list_sum_linear X a f Lst.
Let ladd : forall (f g : X -> Real),
    real_eq (lsumf (fun w : X => real_plus (f w) (g w)))
            (real_plus (lsumf f) (lsumf g)) :=
  fun (f g : X -> Real) => real_list_sum_add X f g Lst.

(* Temperature family instances at full arity, by explicit            *)
(* application of the T6 lemmas.                                      *)
Let bB : X -> Real := real_boltzmann_dist_temp X lsumf lpos T0 T0_pos e0.
Let bBpos : forall w : X, real_lt real_zero (bB w) :=
  real_boltzmann_dist_temp_pos X lsumf lpos T0 T0_pos e0.
Let bE_T : Real := real_energy_exp_temp X lsumf lpos T0 T0_pos e0.
Let lH (q : X -> Real) (Hq : forall w : X, real_lt real_zero (q w)) : Real :=
  real_entropy_dist X lsumf q Hq.
Let lKL (p : X -> Real) (Hp : forall w : X, real_lt real_zero (p w)) : Real :=
  real_KL_temp X lsumf lpos T0 T0_pos e0 p Hp.
Let lEen (q : X -> Real) : Real :=
  lsumf (fun w : X => real_mult (q w) (e0 w)).

Let bBnorm : real_eq (lsumf bB) real_one :=
  real_boltzmann_dist_temp_normalized X lsumf lpos lext llinear T0 T0_pos e0.

(* ---------------------------------------------------------- *)
(* Grade 4.6d: equal entropy plus equal energy plus             *)
(* normalization force the designated point p s0 = p_T s0.      *)
(* The chain is the helper t13_entropy_eq_kl_zero (entropy      *)
(* deficit converse gives KL = 0) plus the entropy-deficit      *)
(* bridge reshaping to sum kl_term = 0, closed by the Section 2 *)
(* termwise kl_term elimination.                                *)
(* ---------------------------------------------------------- *)
Lemma t34_entropy_eq_pointwise_list :
  forall (p : X -> Real) (Hp : forall w : X, real_lt real_zero (p w)),
    real_eq (lsumf p) real_one ->
    real_eq (lEen p) bE_T ->
    real_eq (lH p Hp) (lH bB bBpos) ->
    real_eq (p s0) (bB s0).
Proof.
  intros p Hp Hnp Henergy Hent.
  apply (t34_gibbs_equality_list X p bB Hp bBpos l1 s0 l2 Hnp bBnorm).
  apply (real_eq_trans
           (lsumf (fun w : X => real_kl_term (p w) (bB w) (Hp w) (bBpos w)))
           (lKL p Hp)
           real_zero).
  - exact (real_eq_sym
             (real_KL_temp X lsumf lpos T0 T0_pos e0 p Hp)
             (lsumf (fun w : X => real_kl_term (p w) (bB w) (Hp w) (bBpos w)))
             (real_KL_temp_kl_term_bridge X lsumf lpos lext T0 T0_pos e0 p Hp)).
  - exact (t13_entropy_eq_kl_zero X lsumf lpos lext llinear ladd
             T0 T0_pos e0 p Hp Hnp Henergy Hent).
Defined.

(* ---------------------------------------------------------- *)
(* Optimality clause instance (per-eps grade, zero interface    *)
(* premises): the entropy upper bound is re-derived inline in   *)
(* five steps (entropy deficit lemma, KL lemma, two witnesses,  *)
(* negative elimination), with no whole-lemma forwarding.       *)
(* ---------------------------------------------------------- *)
Lemma t34_list_max_entropy_le_eps :
  forall (p : X -> Real) (Hp : forall w : X, real_lt real_zero (p w)),
    real_eq (lsumf p) real_one ->
    real_eq (lEen p) bE_T ->
    forall eps : Real, real_lt real_zero eps ->
    real_le (lH p Hp) (real_plus (lH bB bBpos) eps).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  (* Part one: the temperature version of the entropy deficit at       *)
  (*   full arity, thirteen explicit arguments (T6b lemma):            *)
  (*   S_{p_T} - S_p = KL_p.                                           *)
  assert (Hdef : real_eq (real_minus_r (lH bB bBpos) (lH p Hp)) (lKL p Hp)).
  { exact (real_entropy_deficit_kl_temp X lsumf lpos lext llinear ladd
             T0 T0_pos e0 p Hp Hnp Henergy). }
  assert (Hkl : real_le real_zero (real_plus (lKL p Hp) eps)).
  { exact (real_KL_temp_ge_zero_eps X lsumf lpos lext lle llinear ladd
             T0 T0_pos e0 p Hp Hnp eps Heps). }
  (* Part three: reshaping from KL to the entropy-deficit branch       *)
  (*   (real_le_id_r plus the eq_plus_compat_adapt diagonal).          *)
  assert (Hstep : real_le real_zero
           (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps)).
  { apply (RealSetoid.real_le_id_r real_zero (real_plus (lKL p Hp) eps)
             (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps)
             (RealSetoid.real_eq_plus_compat_adapt (lKL p Hp)
                (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps eps
                (real_eq_sym (real_plus (lH bB bBpos) (real_opp (lH p Hp)))
                             (lKL p Hp) Hdef)
                (real_eq_refl eps))).
    exact Hkl. }
  (* Part four: nonnegative addend branch (helper                      *)
  (*   real_le_plus_nonneg_r).                                         *)
  assert (H1 : real_le (lH p Hp)
           (real_plus (lH p Hp)
              (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps))).
  { exact (real_le_plus_nonneg_r (lH p Hp)
             (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps)
             Hstep). }
  (* Part five: negative elimination reshaping closes (helper          *)
  (*   real_plus_neg_cancel_shift_eps).                                *)
  exact (RealSetoid.real_le_id_r (lH p Hp)
           (real_plus (lH p Hp)
              (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps))
           (real_plus (lH bB bBpos) eps)
           (real_plus_neg_cancel_shift_eps (lH p Hp) (lH bB bBpos) eps)
           H1).
Defined.

(* ---------------------------------------------------------- *)
(* Assembly: temp_energy_dual_closed_list, the five-clause      *)
(* sigT form on the general list carrier. Clause 1              *)
(* normalization, clause 2 positivity (second sigT witness      *)
(* slot), clause 3 energy constraint (definitional              *)
(* convergence), clause 4 optimality (per-eps grade, zero       *)
(* interface premises), clause 5 uniqueness (decomposed-position*)
(* grade), all closed.                                          *)
(* ---------------------------------------------------------- *)
Theorem temp_energy_dual_closed_list :
  sigT (fun pb : X -> Real =>
    sigT (fun Hpb : forall w : X, real_lt real_zero (pb w) =>
      prod (real_eq (lsumf pb) real_one)
        (prod (real_eq (lEen pb) bE_T)
          (prod (forall (p : X -> Real) (Hp : forall w : X, real_lt real_zero (p w)),
                  real_eq (lsumf p) real_one ->
                  real_eq (lEen p) bE_T ->
                  forall eps : Real, real_lt real_zero eps ->
                  real_le (lH p Hp) (real_plus (lH pb Hpb) eps))
                (forall (p : X -> Real) (Hp : forall w : X, real_lt real_zero (p w)),
                  real_eq (lsumf p) real_one ->
                  real_eq (lEen p) bE_T ->
                  real_eq (lH p Hp) (lH pb Hpb) ->
                  real_eq (p s0) (pb s0)))))).
Proof.
  exists bB. exists bBpos.
  split.
  - exact bBnorm.
  - split.
    + exact (real_eq_refl (lEen bB)).
    + split.
      * intros p Hp Hnp Henergy eps Heps.
        exact (t34_list_max_entropy_le_eps p Hp Hnp Henergy eps Heps).
      * intros p Hp Hnp Henergy HeqH.
        exact (t34_entropy_eq_pointwise_list p Hp Hnp Henergy HeqH).
Defined.

End ListTempDual.

(* ============================================================ *)
(* Section 4: audit tail, extraction check with zero-axiom       *)
(* witnesses.                                                    *)
(* ============================================================ *)
Print Assumptions t34_list_sum_const_zero.
Print Assumptions t34_list_sum_le_b_nonneg.
Print Assumptions t34_app_cons_nonnil.
Print Assumptions t34_list_sum_zero_extract.
Print Assumptions t34_gibbs_equality_list.
Print Assumptions t34_entropy_eq_pointwise_list.
Print Assumptions t34_list_max_entropy_le_eps.
Print Assumptions temp_energy_dual_closed_list.
