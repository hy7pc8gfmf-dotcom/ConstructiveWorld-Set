(* ========================================================================= *)
(* Module   : UpReqTempDualList                                              *)
(* Mission. The generic list-carrier assembly of the temperature/energy      *)
(*     duality: equal entropy + equal expected energy + normalization +      *)
(*     pointwise positivity force pointwise agreement [p s0 == p_T s0] at    *)
(*     the designated state of the decomposition carrier                     *)
(*     [app l1 (cons s0 l2)] (the KL-term elimination chain in five steps);  *)
(*     the assembly [temp_energy_dual_closed_list] then packs the            *)
(*     temperature-scaled Boltzmann distribution, its positivity witness,    *)
(*     normalization, energy agreement, per-eps maximality, and              *)
(*     decomposition-position uniqueness into one sigT product.              *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp (Real layer: Set-valued         *)
(*     [real_lt]/[real_eq]/[real_le], Setoid algebra, the [real_list_sum]    *)
(*     family), UpRealLeB, G08_Gibbs ([gibbsd_*]/[gibbe2_*] stock),          *)
(*     UpReqTempDefs, UpReqEntropyDeficitTemp, UpReqEntropyMaxTemp,          *)
(*     UpReqKLSTangent, UpReqTempDual ([t13_entropy_eq_kl_zero]).            *)
(* References. The Gibbs variational principle at fixed expected energy      *)
(*     (Boltzmann-Gibbs thermostatistics); Bishop's [real_le_b] face is the  *)
(*     constructive reachable strength for the pointwise extraction, since   *)
(*     a full disjunctive exact extraction needs order trichotomy.           *)
(* Constructivity. Statement faces fully Set-carried: [real_lt]/[real_eq]/   *)
(*     [real_le]/[real_le_b] are Set-valued and the sigT pack has only       *)
(*     Set-typed components (positivity witness included), so no Prop        *)
(*     component enters an embedded face and no Qlt-mirror clause is needed. *)
(*     The one Prop-face premise slot of the library (list nonemptiness in   *)
(*     [real_list_sum_pos]) is discharged inline in the proof body. Every    *)
(*     proof ends in [Defined]; no pure-Prop bridge occurs. Zero axioms,     *)
(*     zero admits.                                                          *)
(* Build. coqc -native-compiler no -q -Q <live world root> "" UpReqTempDualList.v *)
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

(* ============================================================ *)

(* The constant-zero fold: the sum of the constant-zero family over any     *)
(* list is [== 0] (nil branch by reflexivity; cons branch by commutativity  *)
(* plus the right-zero law, then the induction premise).                    *)
Lemma t34_list_sum_const_zero : forall (X : Type) (l : list X),
  real_eq (real_list_sum X (fun _ : X => real_zero) l) real_zero.
Proof.
  intros X l. induction l as [| w l IH].
  - apply real_eq_refl.
  - (* cons: sum (cons w l) == 0 + sum l == sum l + 0 == sum l == 0
       (refl / comm / plus_zero / IH; no simpl -- simpl would delta-expand
       real_zero and the unfolded shape would mismatch the library lemmas) *)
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

(* Pointwise [0 <=_B] implies a nonnegative sum (a direct structural        *)
(* induction on the [real_le_b] unfolding).                                 *)
Lemma t34_list_sum_le_b_nonneg : forall (X : Type) (f : X -> Real) (l : list X),
  (forall w : X, real_le_b real_zero (f w)) ->
  real_le_b real_zero (real_list_sum X f l).
Proof.
  intros X f l Hpt.
  unfold real_le_b.
  induction l as [| w l IH].
  - (* nil: sum nil == 0 (an iota-side check closes it), 0 < 0 + eps by the
       order-translation lemma *)
    intros eps Heps.
    exact (real_lt_plus_r_zero real_zero eps Heps).
  - (* cons: a halved eps witness, the pointwise and induction branches, and
       a four-segment rewrite through [real_lt_compat] *)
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

(* A-3, the main new piece (sum zero forces a position zero): with the      *)
(* carrier taken in the decomposition shape [app l1 (cons s0 l2)], a        *)
(* pointwise-[0 <=_B] family whose fold is [== 0] has [== 0] at the         *)
(* designated position s0.                                                  *)
(*   Prefix induction: the nil branch clamps the head term (clamp_head);    *)
(*   the cons branch clamps the tail sum (clamp_head_r) and recurses.       *)
(*   Strength note: Bishop's [<=_B] face is the constructive reachable      *)
(*   grade; a full Or-face exact extraction at every position is what       *)
(*   would touch the trichotomy barrier.                                    *)
Lemma t34_list_sum_zero_extract : forall (X : Type) (f : X -> Real)
    (l1 : list X) (s0 : X) (l2 : list X),
  (forall w : X, real_le_b real_zero (f w)) ->
  real_eq (real_list_sum X f (app l1 (cons s0 l2))) real_zero ->
  real_eq real_zero (f s0).
Proof.
  intros X f l1.
  induction l1 as [| w l1 IH]; intros s0 l2 Hpt Hsum.
  - (* empty prefix: app nil reduces (a change keeps the shape stable
       against simpl's delta moves); the two-term clamp takes the head item *)
    change (real_eq (real_list_sum X f (cons s0 l2)) real_zero) in Hsum.
    exact (gibbe2_clamp_head (f s0) (real_list_sum X f l2)
             (Hpt s0)
             (t34_list_sum_le_b_nonneg X f l2 Hpt)
             Hsum).
  - (* nonempty prefix: app cons reduces, the two-term clamp takes the tail
       sum, and the induction premise advances into the remaining prefix *)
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
(* Part B: the generic list pointwise-extraction main piece                *)
(*   ([t34_gibbs_equality_list]): the generic list decomposition-position  *)
(*   generalization of the two-state bool exemplar (G08) -- double         *)
(*   normalization plus [sum kl_term == 0] forces [p s0 == q s0].          *)
(*   The chain is the five-step KL-term elimination listed above.          *)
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
  (* Step 1: sum (p - q) == 0 (sum-minus, double normalization, plus_opp) *)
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
  (* Step 2: sum (kl + -(p - q)) == 0 (the additive split, the opp re-carrier,
       and the two zero branches) *)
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
  (* Step 3: pointwise [0 <=_B kl + -(p - q)] (the D0 tangent slot plus the
     B3 difference positivity) *)
  assert (HptD : forall s : X,
           real_le_b real_zero
             (real_plus (real_kl_term (p s) (q s) (Hp s) (Hq s))
                        (real_opp (real_plus (p s) (real_opp (q s)))))).
  { intro s.
    exact (gibbe2_le_b_nonneg_diff
             (real_plus (p s) (real_opp (q s)))
             (real_kl_term (p s) (q s) (Hp s) (Hq s))
             (gibbsd_gibbs_pointwise_B X p q s (Hp s) (Hq s))). }
  (* Step 4: the decomposition-position extraction (A-3) gives [D s0 == 0] *)
  assert (Hclamp0 : real_eq real_zero
           (real_plus (real_kl_term (p s0) (q s0) (Hp s0) (Hq s0))
                      (real_opp (real_plus (p s0) (real_opp (q s0)))))).
  { exact (t34_list_sum_zero_extract X
             (fun s : X => real_plus
                (real_kl_term (p s) (q s) (Hp s) (Hq s))
                (real_opp (real_plus (p s) (real_opp (q s)))))
             l1 s0 l2 HptD HsumD). }
  (* Step 5: kl == p - q (D0), the tangent point (D1), the injection (T1),
     then [p == q] *)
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
(* Part C: the generic list-carrier assembly.                              *)
(*   The carrier is the decomposition shape [app l1 (cons s0 l2)]; the     *)
(*   four sum-interface slots and the monotone-extension slot are all     *)
(*   supplied off the shelf by the [real_list_sum] family.                *)
(* ============================================================ *)
Section ListTempDual.

Variable X : Type.
Variable l1 : list X.
Variable s0 : X.
Variable l2 : list X.
Variable T0 : Real.
Variable T0_pos : real_lt real_zero T0.
Variable e0 : X -> Real.

(* The sum face and its five slots (the [real_list_sum] family, full        *)
(* arity; the nonemptiness premise of the positivity lemma is discharged    *)
(* inline, never as a named statement).                                     *)
Let Lst : list X := app l1 (cons s0 l2).
Let lsumf : (X -> Real) -> Real := fun f : X -> Real => real_list_sum X f Lst.
Let lpos : forall f : X -> Real,
    (forall w : X, real_lt real_zero (f w)) -> real_lt real_zero (lsumf f) :=
  fun (f : X -> Real) (Hf : forall w : X, real_lt real_zero (f w)) =>
    real_list_sum_pos X f Lst Hf
      ltac:(intros Hc; unfold Lst in Hc;
            destruct l1 as [| w l1']; simpl in Hc; discriminate Hc).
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

(* The temperature family, instantiated with full arity. *)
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
(* The uniqueness branch: equal entropy + equal energy +             *)
(* normalization force pointwise agreement [p s0 == p_T s0] at the   *)
(* designated position.  The chain runs the entropy-equality to      *)
(* KL-zero bridge backwards, re-carries through the entropy-deficit  *)
(* identity to [sum kl_term == 0], and closes with the Part B        *)
(* per-term KL-term elimination.                                     *)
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
(* The maximality branch (per-eps grade, no interface premise): the    *)
(* entropy upper bound chain is replayed inline (the entropy-deficit   *)
(* identity, the per-eps KL nonnegativity, and two witness transports),*)
(* with no whole-piece forwarding.                                     *)
(* ---------------------------------------------------------- *)
Lemma t34_list_max_entropy_le_eps :
  forall (p : X -> Real) (Hp : forall w : X, real_lt real_zero (p w)),
    real_eq (lsumf p) real_one ->
    real_eq (lEen p) bE_T ->
    forall eps : Real, real_lt real_zero eps ->
    real_le (lH p Hp) (real_plus (lH bB bBpos) eps).
Proof.
  intros p Hp Hnp Henergy eps Heps.
  (* Segment one: the temperature form of the entropy deficit,
     [S_{p_T} - S_p == KL_p], all arguments explicit. *)
  assert (Hdef : real_eq (real_minus_r (lH bB bBpos) (lH p Hp)) (lKL p Hp)).
  { exact (real_entropy_deficit_kl_temp X lsumf lpos lext llinear ladd
             T0 T0_pos e0 p Hp Hnp Henergy). }
  assert (Hkl : real_le real_zero (real_plus (lKL p Hp) eps)).
  { exact (real_KL_temp_ge_zero_eps X lsumf lpos lext lle llinear ladd
             T0 T0_pos e0 p Hp Hnp eps Heps). }
  (* Segment three: transport onto the deficit summand. *)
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
  (* Segment four: adding a nonnegative summand. *)
  assert (H1 : real_le (lH p Hp)
           (real_plus (lH p Hp)
              (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps))).
  { exact (real_le_plus_nonneg_r (lH p Hp)
             (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps)
             Hstep). }
  (* Segment five: close by the negative-cancellation transport. *)
  exact (RealSetoid.real_le_id_r (lH p Hp)
           (real_plus (lH p Hp)
              (real_plus (real_plus (lH bB bBpos) (real_opp (lH p Hp))) eps))
           (real_plus (lH bB bBpos) eps)
           (real_plus_neg_cancel_shift_eps (lH p Hp) (lH bB bBpos) eps)
           H1).
Defined.

(* ---------------------------------------------------------- *)
(* The assembly [temp_energy_dual_closed_list]: the generic list       *)
(* carrier's five-conjunct sigT package -- normalization (conjunct 1), *)
(* pointwise positivity (the second sigT witness slot), the energy     *)
(* agreement (a definitional convergence), the maximality branch       *)
(* (per-eps grade, no interface premise), and the uniqueness branch    *)
(* (the decomposition-position grade) -- all closed.                   *)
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
(* Assumption audit: every named result is closed under the global      *)
(* context.                                                             *)
(* ============================================================ *)
Print Assumptions t34_list_sum_const_zero.
Print Assumptions t34_list_sum_le_b_nonneg.
Print Assumptions t34_list_sum_zero_extract.
Print Assumptions t34_gibbs_equality_list.
Print Assumptions t34_entropy_eq_pointwise_list.
Print Assumptions t34_list_max_entropy_le_eps.
Print Assumptions temp_energy_dual_closed_list.
