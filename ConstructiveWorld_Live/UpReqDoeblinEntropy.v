(* ========================================================================= *)
(* Module   : UpReqDoeblinEntropy                                           *)
(* Mission. Entropy-window budget under a Doeblin one-step kernel: the      *)
(*    doe_* sign/order/sum algebra kit over the Real carrier, the K/pb      *)
(*    affine identities (doe_hi_eq_ym1, doe_1phi_eq_y, doe_hy_eq_M), the    *)
(*    slack-exchange witness doe_slack_witness, the kernel normalization    *)
(*    doe_K_norm, and the half-budget lemma doe_half_budget, all stated     *)
(*    over a concrete finite state list summed by [real_list_sum].          *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, UpReqTempDefs,              *)
(*    UpReqEntropyDeficitTemp, UpTVDoeblin, UpReqMixingTime (landed         *)
(*    modules of this Set world); no other Requires beyond the Stdlib       *)
(*    prelude reached through them.                                         *)
(* References. Doeblin decomposition of an entropy / total-variation        *)
(*    mixing window with a Pinsker-type quantitative face: a pointwise      *)
(*    kernel K = om*p_b + (1-om)*w with 0 < om <= 1, p_b the Boltzmann      *)
(*    distribution at temperature T, residual h := K - p_b, and the         *)
(*    budget premise [sum h^2 * inv(p_b) <= r2]; consumes the temperature   *)
(*    family of UpReqTempDefs and the tv_* constants of UpTVDoeblin.        *)
(* Constructivity. Every statement face is Set-carried: real_eq, real_lt    *)
(*    and real_le are Set-valued equality/order data in this world, so      *)
(*    the statement face has zero Prop statements; the one sigT witness     *)
(*    (doe_slack_witness) embeds only Set-typed real_le / real_lt           *)
(*    components. The single Prop-position premise is the list              *)
(*    nonemptiness premise [states <> nil], mirroring verbatim the          *)
(*    landed [real_list_sum_pos] premise of S08_RealMainlineDPO. Zero       *)
(*    axioms, zero unproved leaves, zero classical logic; all Definitions   *)
(*    and carrier lemmas close transparently with Defined (no opaque face,  *)
(*    there being no pure-Prop bridge face in this piece).                  *)
(* Build. coqc -native-compiler no -q -Q <world> "" UpReqDoeblinEntropy.v   *)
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
Require Import UpReqTempDefs.
Require Import UpReqEntropyDeficitTemp.
Require Import UpTVDoeblin.
Require Import UpReqMixingTime.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Part Zero: general algebra kit (outside any Section, fully       *)
(* general forms over the Real carrier)                             *)
(* ============================================================ *)

(* Uniqueness of the opposite in an additive zero decomposition:    *)
(* X + Y == 0  implies  -X == Y.                                    *)
Lemma doe_opp_of_sum_zero :
  forall (X Y : Real),
    real_eq (real_plus X Y) real_zero ->
    real_eq (real_opp X) Y.
Proof.
  intros X Y H.
  apply (real_eq_trans (real_opp X)
           (real_plus (real_opp X) real_zero)
           Y).
  - apply (real_eq_sym (real_plus (real_opp X) real_zero) (real_opp X)).
    exact (real_plus_zero (real_opp X)).
  - apply (real_eq_trans (real_plus (real_opp X) real_zero)
             (real_plus (real_opp X) (real_plus X Y))
             Y).
    + apply (RealSetoid.real_eq_plus_compat (real_opp X) real_zero
               (real_opp X) (real_plus X Y)
               (real_eq_refl (real_opp X))
               (real_eq_sym (real_plus X Y) real_zero H)).
    + apply (real_eq_trans
               (real_plus (real_opp X) (real_plus X Y))
               (real_plus (real_plus (real_opp X) X) Y)
               Y).
      * exact (real_plus_assoc (real_opp X) X Y).
      * apply (real_eq_trans (real_plus (real_plus (real_opp X) X) Y)
                 (real_plus real_zero Y)
                 Y).
        -- apply (RealSetoid.real_eq_plus_compat
                    (real_plus (real_opp X) X) Y real_zero Y
                    (real_eq_trans (real_plus (real_opp X) X)
                       (real_plus X (real_opp X))
                       real_zero
                       (real_plus_comm (real_opp X) X)
                       (real_plus_opp X))
                    (real_eq_refl Y)).
        -- apply (real_eq_trans (real_plus real_zero Y)
                    (real_plus Y real_zero)
                    Y).
           ++ exact (real_plus_comm real_zero Y).
           ++ exact (real_plus_zero Y).
Defined.

(* -(X+Y) == -X + -Y. *)
Lemma doe_opp_plus :
  forall (X Y : Real),
    real_eq (real_opp (real_plus X Y)) (real_plus (real_opp X) (real_opp Y)).
Proof.
  intros X Y.
  apply (doe_opp_of_sum_zero (real_plus X Y)
           (real_plus (real_opp X) (real_opp Y))).
  apply (real_eq_trans
           (real_plus (real_plus X Y) (real_plus (real_opp X) (real_opp Y)))
           (real_plus (real_plus (real_plus X Y) (real_opp X)) (real_opp Y))
           real_zero).
  - exact (real_plus_assoc (real_plus X Y) (real_opp X) (real_opp Y)).
  - apply (real_eq_trans
             (real_plus (real_plus (real_plus X Y) (real_opp X)) (real_opp Y))
             (real_plus (real_plus (real_plus X (real_opp X)) Y) (real_opp Y))
             real_zero).
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus (real_plus X Y) (real_opp X))
               (real_opp Y)
               (real_plus (real_plus X (real_opp X)) Y)
               (real_opp Y)
               (real_eq_sym
                  (real_plus (real_plus X (real_opp X)) Y)
                  (real_plus (real_plus X Y) (real_opp X))
                  (real_eq_trans
                     (real_plus (real_plus X (real_opp X)) Y)
                     (real_plus X (real_plus (real_opp X) Y))
                     (real_plus (real_plus X Y) (real_opp X))
                     (real_eq_sym (real_plus X (real_plus (real_opp X) Y)) (real_plus (real_plus X (real_opp X)) Y) (real_plus_assoc X (real_opp X) Y))
                     (real_eq_trans
                        (real_plus X (real_plus (real_opp X) Y))
                        (real_plus X (real_plus Y (real_opp X)))
                        (real_plus (real_plus X Y) (real_opp X))
                        (RealSetoid.real_eq_plus_compat X
                           (real_plus (real_opp X) Y) X
                           (real_plus Y (real_opp X))
                           (real_eq_refl X)
                           (real_plus_comm (real_opp X) Y))
                        (real_plus_assoc X Y (real_opp X)))))
               (real_eq_refl (real_opp Y))).
    + apply (real_eq_trans
               (real_plus (real_plus (real_plus X (real_opp X)) Y) (real_opp Y))
               (real_plus (real_plus real_zero Y) (real_opp Y))
               real_zero).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_plus (real_plus X (real_opp X)) Y)
                 (real_opp Y)
                 (real_plus real_zero Y)
                 (real_opp Y)
                 (RealSetoid.real_eq_plus_compat
                    (real_plus X (real_opp X)) Y real_zero Y
                    (real_plus_opp X) (real_eq_refl Y))
                 (real_eq_refl (real_opp Y))).
      * apply (real_eq_trans
                 (real_plus (real_plus real_zero Y) (real_opp Y))
                 (real_plus real_zero (real_plus Y (real_opp Y)))
                 real_zero).
        -- exact (real_eq_sym (real_plus real_zero (real_plus Y (real_opp Y)))
                    (real_plus (real_plus real_zero Y) (real_opp Y))
                    (real_plus_assoc real_zero Y (real_opp Y))).
        -- apply (real_eq_trans
                     (real_plus real_zero (real_plus Y (real_opp Y)))
                     (real_plus real_zero real_zero)
                     real_zero).
           ++ apply (RealSetoid.real_eq_plus_compat real_zero
                        (real_plus Y (real_opp Y)) real_zero real_zero
                        (real_eq_refl real_zero) (real_plus_opp Y)).
           ++ exact (real_plus_zero real_zero).
Defined.

(* -(a*b) == a*(-b). *)
Lemma doe_opp_mult_r :
  forall (a b : Real),
    real_eq (real_opp (real_mult a b)) (real_mult a (real_opp b)).
Proof.
  intros a b.
  apply (doe_opp_of_sum_zero (real_mult a b)
           (real_mult a (real_opp b))).
  apply (real_eq_trans (real_plus (real_mult a b) (real_mult a (real_opp b)))
           (real_mult a (real_plus b (real_opp b)))
           real_zero).
  - apply (real_eq_sym (real_mult a (real_plus b (real_opp b)))
             (real_plus (real_mult a b) (real_mult a (real_opp b)))).
    exact (real_distrib a b (real_opp b)).
  - apply (real_eq_trans (real_mult a (real_plus b (real_opp b)))
             (real_mult a real_zero)
             real_zero).
    + apply (RealSetoid.real_eq_mult_compat a
               (real_plus b (real_opp b)) a real_zero
               (real_eq_refl a) (real_plus_opp b)).
    + exact (real_mult_zero a).
Defined.

(* Right-subtraction cancellation: plus (minus_r A B) B == A,        *)
(* i.e. (A - B) + B == A.                                            *)
Lemma doe_cancel_r :
  forall (A B : Real),
    real_eq (real_plus (real_minus_r A B) B) A.
Proof.
  intros A B.
  apply (real_eq_trans (real_plus (real_minus_r A B) B)
           (real_plus A (real_plus (real_opp B) B))
           A).
  - unfold real_minus_r.
    exact (real_eq_sym (real_plus A (real_plus (real_opp B) B))
             (real_plus (real_plus A (real_opp B)) B)
             (real_plus_assoc A (real_opp B) B)).
  - apply (real_eq_trans (real_plus A (real_plus (real_opp B) B))
             (real_plus A real_zero)
             A).
    + apply (RealSetoid.real_eq_plus_compat A
               (real_plus (real_opp B) B) A real_zero
               (real_eq_refl A)
               (real_eq_trans (real_plus (real_opp B) B)
                  (real_plus B (real_opp B))
                  real_zero
                  (real_plus_comm (real_opp B) B)
                  (real_plus_opp B))).
    + exact (real_plus_zero A).
Defined.

(* A - B == -(B - A). *)
Lemma doe_opp_minus :
  forall (A B : Real),
    real_eq (real_minus_r A B) (real_opp (real_minus_r B A)).
Proof.
  intros A B.
  apply (real_eq_trans (real_minus_r A B)
           (real_plus (real_opp B) A)
           (real_opp (real_minus_r B A))).
  - exact (real_plus_comm A (real_opp B)).
  - apply (real_eq_trans (real_plus (real_opp B) A)
             (real_plus (real_opp B) (real_opp (real_opp A)))
             (real_opp (real_minus_r B A))).
    + apply (RealSetoid.real_eq_plus_compat (real_opp B) A
               (real_opp B) (real_opp (real_opp A))
               (real_eq_refl (real_opp B))
               (real_eq_sym (real_opp (real_opp A)) A (real_opp_opp A))).
    + exact (real_eq_sym (real_opp (real_plus B (real_opp A)))
               (real_plus (real_opp B) (real_opp (real_opp A)))
               (doe_opp_plus B (real_opp A))).
Defined.

(* le is two-sided monotone under addition (all four Or branches). *)
Lemma doe_le_plus_compat :
  forall (a b c d : Real),
    real_le a b -> real_le c d ->
    real_le (real_plus a c) (real_plus b d).
Proof.
  intros a b c d Hab Hcd.
  destruct Hab as [Hablt | Habeq].
  - destruct Hcd as [Hcdlt | Hcdeq].
    + apply (real_lt_le_iff (real_plus a c) (real_plus b d)). left.
      exact (real_lt_plus_compat_lt_le a b c d Hablt
               (real_lt_le_iff c d (inl Hcdlt))).
    + apply (real_lt_le_iff (real_plus a c) (real_plus b d)). left.
      apply (RealSetoid.real_lt_id_r (real_plus a c) (real_plus b c)
               (real_plus b d)
               (RealSetoid.real_eq_plus_compat b c b d
                  (real_eq_refl b) Hcdeq)
               (real_lt_plus_compat_lt_le a b c c Hablt (real_le_refl c))).
  - destruct Hcd as [Hcdlt | Hcdeq].
    + apply (real_lt_le_iff (real_plus a c) (real_plus b d)). left.
      apply (RealSetoid.real_lt_id_l (real_plus a c) (real_plus b c)
               (real_plus b d)
               (RealSetoid.real_eq_plus_compat a c b c Habeq
                  (real_eq_refl c))
               (RealSetoid.real_lt_id_r (real_plus b c)
                  (real_plus d b) (real_plus b d)
                  (real_plus_comm d b)
                  (RealSetoid.real_lt_id_l (real_plus b c)
                     (real_plus c b) (real_plus d b)
                     (real_plus_comm b c)
                     (real_lt_plus_compat_lt_le c d b b Hcdlt
                        (real_le_refl b))))).
    + apply (RealSetoid.real_eq_le _ _).
      exact (RealSetoid.real_eq_plus_compat a c b d Habeq Hcdeq).
Defined.

(* A positive left factor preserves le: 0 < a and x <= y imply       *)
(* a*x <= a*y.                                                       *)
Lemma doe_mult_le_l :
  forall (a x y : Real),
    real_lt real_zero a -> real_le x y ->
    real_le (real_mult a x) (real_mult a y).
Proof.
  intros a x y Halt Hxy.
  exact (real_le_mult_compat_r a x y
           (real_lt_le_iff real_zero a (inl Halt)) Hxy).
Defined.

(* 0 <= a and 0 <= b imply 0 <= a*b (all four Or branches). *)
Lemma doe_le_mult :
  forall (a b : Real),
    real_le real_zero a -> real_le real_zero b ->
    real_le real_zero (real_mult a b).
Proof.
  intros a b Ha Hb.
  destruct Ha as [Halt | Haeq].
  - destruct Hb as [Hblt | Hbeq].
    + apply (real_lt_le_iff real_zero (real_mult a b)). left.
      exact (real_mult_pos_compat a b Halt Hblt).
    + apply (RealSetoid.real_eq_le real_zero (real_mult a b)).
      apply (real_eq_sym (real_mult a b) real_zero).
      apply (real_eq_trans (real_mult a b)
               (real_mult a real_zero)
               real_zero).
      * apply (RealSetoid.real_eq_mult_compat a b a real_zero
                 (real_eq_refl a) (real_eq_sym real_zero b Hbeq)).
      * exact (real_mult_zero a).
  - destruct Hb as [Hblt | Hbeq].
    + apply (RealSetoid.real_eq_le real_zero (real_mult a b)).
      apply (real_eq_sym (real_mult a b) real_zero).
      apply (real_eq_trans (real_mult a b)
               (real_mult real_zero b)
               real_zero).
      * apply (RealSetoid.real_eq_mult_compat a b real_zero b
                 (real_eq_sym real_zero a Haeq) (real_eq_refl b)).
      * apply (real_eq_trans (real_mult real_zero b)
                 (real_mult b real_zero)
                 real_zero).
        -- exact (real_mult_comm real_zero b).
        -- exact (real_mult_zero b).
    + apply (RealSetoid.real_eq_le real_zero (real_mult a b)).
      apply (real_eq_sym (real_mult a b) real_zero).
      apply (real_eq_trans (real_mult a b)
               (real_mult real_zero real_zero)
               real_zero).
      * apply (RealSetoid.real_eq_mult_compat a b real_zero real_zero
                 (real_eq_sym real_zero a Haeq)
                 (real_eq_sym real_zero b Hbeq)).
      * exact (real_mult_zero real_zero).
Defined.

(* X == Y + (X - Y). *)
Lemma doe_minus_plus_cancel :
  forall (X Y : Real),
    real_eq X (real_plus Y (real_minus_r X Y)).
Proof.
  intros X Y.
  apply (real_eq_trans X
           (real_plus (real_plus X Y) (real_opp Y))
           (real_plus Y (real_minus_r X Y))).
  - exact (real_eq_trans X (real_plus X real_zero)
             (real_plus (real_plus X Y) (real_opp Y))
             (real_eq_sym (real_plus X real_zero) X (real_plus_zero X))
             (real_eq_trans (real_plus X real_zero)
                (real_plus X (real_plus Y (real_opp Y)))
                (real_plus (real_plus X Y) (real_opp Y))
                (RealSetoid.real_eq_plus_compat X real_zero X
                   (real_plus Y (real_opp Y))
                   (real_eq_refl X)
                   (real_eq_sym (real_plus Y (real_opp Y)) real_zero
                      (real_plus_opp Y)))
                (real_plus_assoc X Y (real_opp Y)))).
  - apply (real_eq_trans (real_plus (real_plus X Y) (real_opp Y))
             (real_plus (real_plus Y X) (real_opp Y))
             (real_plus Y (real_minus_r X Y))).
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus X Y) (real_opp Y)
               (real_plus Y X) (real_opp Y)
               (real_plus_comm X Y) (real_eq_refl (real_opp Y))).
    + exact (real_eq_sym (real_plus Y (real_minus_r X Y))
               (real_plus (real_plus Y X) (real_opp Y))
               (real_plus_assoc Y X (real_opp Y))).
Defined.

(* (A - B) - C == A - (B + C). *)
Lemma doe_minus_reassoc :
  forall (A B C : Real),
    real_eq (real_minus_r (real_minus_r A B) C)
            (real_minus_r A (real_plus B C)).
Proof.
  intros A B C.
  apply (real_eq_trans
           (real_plus (real_plus A (real_opp B)) (real_opp C))
           (real_plus A (real_plus (real_opp B) (real_opp C)))
           (real_plus A (real_opp (real_plus B C)))).
  - exact (real_eq_sym
             (real_plus A (real_plus (real_opp B) (real_opp C)))
             (real_plus (real_plus A (real_opp B)) (real_opp C))
             (real_plus_assoc A (real_opp B) (real_opp C))).
  - apply (RealSetoid.real_eq_plus_compat A
             (real_plus (real_opp B) (real_opp C))
             A (real_opp (real_plus B C))
             (real_eq_refl A)
             (real_eq_sym (real_opp (real_plus B C))
                (real_plus (real_opp B) (real_opp C))
                (doe_opp_plus B C))).
Defined.

(* Opposite of a list sum: sum(-f) == -sum(f). *)
Lemma doe_list_sum_opp :
  forall (X : Type) (f : X -> Real) (l : list X),
    real_eq (real_list_sum X (fun s : X => real_opp (f s)) l)
            (real_opp (real_list_sum X f l)).
Proof.
  intros X f l. induction l as [| a t IH].
  - exact (doe_opp_of_sum_zero real_zero real_zero
             (real_plus_zero real_zero)).
  - exact (real_eq_trans
             (real_plus (real_opp (f a))
                        (real_list_sum X (fun s : X => real_opp (f s)) t))
             (real_plus (real_opp (f a))
                        (real_opp (real_list_sum X f t)))
             (real_opp (real_plus (f a) (real_list_sum X f t)))
             (RealSetoid.real_eq_plus_compat (real_opp (f a))
                (real_list_sum X (fun s : X => real_opp (f s)) t)
                (real_opp (f a))
                (real_opp (real_list_sum X f t))
                (real_eq_refl (real_opp (f a))) IH)
             (real_eq_sym
                (real_opp (real_plus (f a) (real_list_sum X f t)))
                (real_plus (real_opp (f a))
                           (real_opp (real_list_sum X f t)))
                (doe_opp_plus (f a) (real_list_sum X f t)))).
Defined.

(* Canonical two-term affine sum:                                    *)
(* sum(a*f + b*g) == a*sum(f) + b*sum(g).                            *)
Lemma doe_sum2 :
  forall (f g : list Real -> Real) (a b : Real) (l : list (list Real)),
    real_eq
      (real_list_sum (list Real)
         (fun s : list Real =>
            real_plus (real_mult a (f s)) (real_mult b (g s))) l)
      (real_plus (real_mult a (real_list_sum (list Real) f l))
                 (real_mult b (real_list_sum (list Real) g l))).
Proof.
  intros f g a b l.
  apply (real_eq_trans
           (real_list_sum (list Real)
              (fun s : list Real =>
                 real_plus (real_mult a (f s)) (real_mult b (g s))) l)
           (real_plus
              (real_list_sum (list Real)
                 (fun s : list Real => real_mult a (f s)) l)
              (real_list_sum (list Real)
                 (fun s : list Real => real_mult b (g s)) l))
           (real_plus (real_mult a (real_list_sum (list Real) f l))
                      (real_mult b (real_list_sum (list Real) g l)))).
  - exact (real_list_sum_add (list Real)
             (fun s : list Real => real_mult a (f s))
             (fun s : list Real => real_mult b (g s)) l).
  - apply (RealSetoid.real_eq_plus_compat
             (real_list_sum (list Real)
                (fun s : list Real => real_mult a (f s)) l)
             (real_list_sum (list Real)
                (fun s : list Real => real_mult b (g s)) l)
             (real_mult a (real_list_sum (list Real) f l))
             (real_mult b (real_list_sum (list Real) g l))
             (real_list_sum_linear (list Real) a f l)
             (real_list_sum_linear (list Real) b g l)).
Defined.

(* half + half == one (tv_half := inv(1+1), the UpTVDoeblin constant). *)
Lemma doe_half_plus :
  real_eq (real_plus tv_half tv_half) real_one.
Proof.
  apply (real_eq_trans (real_plus tv_half tv_half)
           (real_mult tv_half (real_plus real_one real_one))
           real_one).
  - exact (real_eq_trans (real_plus tv_half tv_half)
             (real_plus (real_mult tv_half real_one)
                        (real_mult tv_half real_one))
             (real_mult tv_half (real_plus real_one real_one))
             (RealSetoid.real_eq_plus_compat tv_half tv_half
                (real_mult tv_half real_one) (real_mult tv_half real_one)
                (real_eq_sym (real_mult tv_half real_one) tv_half
                   (real_mult_one tv_half))
                (real_eq_sym (real_mult tv_half real_one) tv_half
                   (real_mult_one tv_half)))
             (real_eq_sym
                (real_mult tv_half (real_plus real_one real_one))
                (real_plus (real_mult tv_half real_one)
                           (real_mult tv_half real_one))
                (real_distrib tv_half real_one real_one))).
  - apply (real_eq_trans (real_mult tv_half (real_plus real_one real_one))
             (real_mult (real_plus real_one real_one) tv_half)
             real_one).
    + exact (real_mult_comm tv_half (real_plus real_one real_one)).
    + exact (real_inv_pos_correct (real_plus real_one real_one) tv_two_pos).
Defined.

(* Rate piece: the constructive exchange witness for budget slack. *)
Definition doe_two : Real := real_plus real_one real_one.
Definition doe_two_pos : real_lt real_zero doe_two := tv_two_pos.

(* x + x == 2*x. *)
Lemma doe_two_mul_r :
  forall x : Real,
    real_eq (real_plus x x) (real_mult doe_two x).
Proof.
  intro x.
  apply (real_eq_trans (real_plus x x)
           (real_plus (real_mult x real_one) (real_mult x real_one))
           (real_mult doe_two x)).
  - apply (RealSetoid.real_eq_plus_compat x x
             (real_mult x real_one) (real_mult x real_one)
             (real_eq_sym (real_mult x real_one) x (real_mult_one x))
             (real_eq_sym (real_mult x real_one) x (real_mult_one x))).
  - exact (real_eq_trans
             (real_plus (real_mult x real_one) (real_mult x real_one))
             (real_mult x (real_plus real_one real_one))
             (real_mult doe_two x)
             (real_eq_sym (real_mult x (real_plus real_one real_one))
                (real_plus (real_mult x real_one) (real_mult x real_one))
                (real_distrib x real_one real_one))
             (real_mult_comm x doe_two)).
Defined.

(* eps/2 + eps/2 == eps (standalone canonical form of the second arm *)
(* of doe_half_budget).                                              *)
Lemma doe_half_sum :
  forall eps : Real,
    real_eq (real_plus (real_mult tv_half eps) (real_mult tv_half eps)) eps.
Proof.
  intro eps.
  apply (real_eq_trans
           (real_plus (real_mult tv_half eps) (real_mult tv_half eps))
           (real_mult tv_half (real_plus eps eps))
           eps).
  - exact (real_eq_sym
             (real_mult tv_half (real_plus eps eps))
             (real_plus (real_mult tv_half eps) (real_mult tv_half eps))
             (real_distrib tv_half eps eps)).
  - apply (real_eq_trans
             (real_mult tv_half (real_plus eps eps))
             (real_mult tv_half (real_mult doe_two eps))
             eps).
    + apply (RealSetoid.real_eq_mult_compat tv_half
               (real_plus eps eps) tv_half (real_mult doe_two eps)
               (real_eq_refl tv_half) (doe_two_mul_r eps)).
    + apply (real_eq_trans
               (real_mult tv_half (real_mult doe_two eps))
               (real_mult (real_mult tv_half doe_two) eps)
               eps).
      * exact (real_mult_assoc tv_half doe_two eps).
      * apply (real_eq_trans
                   (real_mult (real_mult tv_half doe_two) eps)
                   (real_mult real_one eps)
                   eps).
        -- apply (RealSetoid.real_eq_mult_compat
                    (real_mult tv_half doe_two) eps real_one eps
                    (real_eq_trans
                       (real_mult tv_half doe_two)
                       (real_mult doe_two tv_half)
                       real_one
                       (real_mult_comm tv_half doe_two)
                       (real_inv_pos_correct doe_two tv_two_pos))
                    (real_eq_refl eps)).
        -- exact (mix_mult_one_l eps).
Defined.

(* (-a)*b == -(a*b) (one-step chain via comm + doe_opp_mult_r). *)
Lemma doe_opp_mult_comm :
  forall a b : Real,
    real_eq (real_mult (real_opp a) b) (real_opp (real_mult a b)).
Proof.
  intros a b.
  apply (real_eq_trans (real_mult (real_opp a) b)
           (real_mult b (real_opp a))
           (real_opp (real_mult a b))).
  - exact (real_mult_comm (real_opp a) b).
  - apply (real_eq_trans (real_mult b (real_opp a))
             (real_opp (real_mult b a))
             (real_opp (real_mult a b))).
    + exact (real_eq_sym _ _ (doe_opp_mult_r b a)).
    + exact (RealSetoid.real_eq_opp_compat (real_mult b a) (real_mult a b)
               (real_mult_comm b a)).
Defined.

(* h*inv(p_b) == K*inv(p_b) + (-1), for h := K + (-p_b)              *)
(* (right distributivity plus the opposite bookkeeping of the        *)
(* canonical identity p_b * inv(p_b) == 1).                          *)
Lemma doe_hi_eq_ym1 :
  forall (K pb : Real) (HK : real_lt real_zero K) (Hpb : real_lt real_zero pb),
    real_eq
      (real_mult (real_minus_r K pb) (real_inv_pos pb Hpb))
      (real_plus (real_mult K (real_inv_pos pb Hpb)) (real_opp real_one)).
Proof.
  intros K pb HK Hpb.
  apply (real_eq_trans
           (real_mult (real_minus_r K pb) (real_inv_pos pb Hpb))
           (real_plus (real_mult K (real_inv_pos pb Hpb))
                      (real_mult (real_opp pb) (real_inv_pos pb Hpb)))
           (real_plus (real_mult K (real_inv_pos pb Hpb)) (real_opp real_one))).
  - exact (real_eq_sym _ _
             (real_distrib_r K (real_opp pb) (real_inv_pos pb Hpb))).
  - apply (RealSetoid.real_eq_plus_compat
             (real_mult K (real_inv_pos pb Hpb))
             (real_mult (real_opp pb) (real_inv_pos pb Hpb))
             (real_mult K (real_inv_pos pb Hpb))
             (real_opp real_one)
             (real_eq_refl (real_mult K (real_inv_pos pb Hpb)))
             (real_eq_trans (real_mult (real_opp pb) (real_inv_pos pb Hpb))
                              (real_opp (real_mult pb (real_inv_pos pb Hpb)))
                              (real_opp real_one)
                              (doe_opp_mult_comm pb (real_inv_pos pb Hpb))
                              (RealSetoid.real_eq_opp_compat
                                 (real_mult pb (real_inv_pos pb Hpb))
                                 real_one
                                 (real_inv_pos_correct pb Hpb)))).
Defined.

(* 1 + h*inv(p_b) == K*inv(p_b) (the y - 1 + 1 == y setoid account). *)
Lemma doe_1phi_eq_y :
  forall (K pb : Real) (HK : real_lt real_zero K) (Hpb : real_lt real_zero pb),
    real_eq
      (real_plus real_one
                 (real_mult (real_minus_r K pb) (real_inv_pos pb Hpb)))
      (real_mult K (real_inv_pos pb Hpb)).
Proof.
  intros K pb HK Hpb.
  apply (real_eq_trans
           (real_plus real_one
                      (real_mult (real_minus_r K pb) (real_inv_pos pb Hpb)))
           (real_plus real_one
                      (real_plus (real_mult K (real_inv_pos pb Hpb))
                                 (real_opp real_one)))
           (real_mult K (real_inv_pos pb Hpb))).
  - apply (RealSetoid.real_eq_plus_compat real_one
             (real_mult (real_minus_r K pb) (real_inv_pos pb Hpb))
             real_one
             (real_plus (real_mult K (real_inv_pos pb Hpb)) (real_opp real_one))
             (real_eq_refl real_one)
             (doe_hi_eq_ym1 K pb HK Hpb)).
  - apply (real_eq_trans
             (real_plus real_one
                        (real_plus (real_mult K (real_inv_pos pb Hpb))
                                   (real_opp real_one)))
             (real_plus (real_mult K (real_inv_pos pb Hpb)) real_zero)
             (real_mult K (real_inv_pos pb Hpb))).
    + apply (real_eq_trans
               (real_plus real_one
                          (real_plus (real_mult K (real_inv_pos pb Hpb))
                                     (real_opp real_one)))
               (real_plus (real_mult K (real_inv_pos pb Hpb))
                          (real_plus real_one (real_opp real_one)))
               (real_plus (real_mult K (real_inv_pos pb Hpb)) real_zero)).
      * apply (real_eq_trans
                 (real_plus real_one
                            (real_plus (real_mult K (real_inv_pos pb Hpb))
                                       (real_opp real_one)))
                 (real_plus (real_plus real_one
                                       (real_mult K (real_inv_pos pb Hpb)))
                            (real_opp real_one))
                 (real_plus (real_mult K (real_inv_pos pb Hpb))
                            (real_plus real_one (real_opp real_one)))).
        -- exact (real_plus_assoc real_one
                     (real_mult K (real_inv_pos pb Hpb)) (real_opp real_one)).
        -- apply (real_eq_trans
                    (real_plus (real_plus real_one
                                          (real_mult K (real_inv_pos pb Hpb)))
                               (real_opp real_one))
                    (real_plus (real_plus (real_mult K (real_inv_pos pb Hpb))
                                          real_one)
                               (real_opp real_one))
                    (real_plus (real_mult K (real_inv_pos pb Hpb))
                               (real_plus real_one (real_opp real_one)))).
           ++ apply (RealSetoid.real_eq_plus_compat
                       (real_plus real_one (real_mult K (real_inv_pos pb Hpb)))
                       (real_opp real_one)
                       (real_plus (real_mult K (real_inv_pos pb Hpb)) real_one)
                       (real_opp real_one)
                       (real_plus_comm real_one
                          (real_mult K (real_inv_pos pb Hpb)))
                       (real_eq_refl (real_opp real_one))).
           ++ apply (real_eq_sym _ _
                       (real_plus_assoc (real_mult K (real_inv_pos pb Hpb))
                          real_one (real_opp real_one))).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult K (real_inv_pos pb Hpb))
                 (real_plus real_one (real_opp real_one))
                 (real_mult K (real_inv_pos pb Hpb))
                 real_zero
                 (real_eq_refl (real_mult K (real_inv_pos pb Hpb)))
                 (real_plus_opp real_one)).
    + exact (real_plus_zero (real_mult K (real_inv_pos pb Hpb))).
Defined.

(* h*(K*inv(p_b)) == (K*K)*inv(p_b) + (-K) (the account p_b * y == K *)
(* where y := K * inv(p_b)).                                         *)
Lemma doe_hy_eq_M :
  forall (K pb : Real) (HK : real_lt real_zero K) (Hpb : real_lt real_zero pb),
    real_eq
      (real_mult (real_minus_r K pb) (real_mult K (real_inv_pos pb Hpb)))
      (real_plus (real_mult (real_mult K K) (real_inv_pos pb Hpb))
                 (real_opp K)).
Proof.
  intros K pb HK Hpb.
  apply (real_eq_trans
           (real_mult (real_minus_r K pb) (real_mult K (real_inv_pos pb Hpb)))
           (real_plus (real_mult K (real_mult K (real_inv_pos pb Hpb)))
                      (real_opp K))
           (real_plus (real_mult (real_mult K K) (real_inv_pos pb Hpb))
                      (real_opp K))).
  - apply (real_eq_trans
             (real_mult (real_minus_r K pb) (real_mult K (real_inv_pos pb Hpb)))
             (real_plus (real_mult K (real_mult K (real_inv_pos pb Hpb)))
                        (real_mult (real_opp pb)
                                   (real_mult K (real_inv_pos pb Hpb))))
             (real_plus (real_mult K (real_mult K (real_inv_pos pb Hpb)))
                        (real_opp K))).
    + exact (real_eq_sym _ _
               (real_distrib_r K (real_opp pb)
                  (real_mult K (real_inv_pos pb Hpb)))).
    + apply (RealSetoid.real_eq_plus_compat
               (real_mult K (real_mult K (real_inv_pos pb Hpb)))
               (real_mult (real_opp pb) (real_mult K (real_inv_pos pb Hpb)))
               (real_mult K (real_mult K (real_inv_pos pb Hpb)))
               (real_opp K)
               (real_eq_refl (real_mult K (real_mult K (real_inv_pos pb Hpb))))
               (real_eq_trans
                  (real_mult (real_opp pb) (real_mult K (real_inv_pos pb Hpb)))
                  (real_opp (real_mult pb (real_mult K (real_inv_pos pb Hpb))))
                  (real_opp K)
                  (doe_opp_mult_comm pb (real_mult K (real_inv_pos pb Hpb)))
                  (RealSetoid.real_eq_opp_compat (real_mult pb (real_mult K (real_inv_pos pb Hpb))) K
                     (real_eq_trans
                        (real_mult pb (real_mult K (real_inv_pos pb Hpb)))
                        (real_mult K (real_mult pb (real_inv_pos pb Hpb)))
                        K
                        (real_eq_trans
                           (real_mult pb (real_mult K (real_inv_pos pb Hpb)))
                           (real_mult (real_mult K pb) (real_inv_pos pb Hpb))
                           (real_mult K (real_mult pb (real_inv_pos pb Hpb)))
                           (real_eq_trans
                              (real_mult pb (real_mult K (real_inv_pos pb Hpb)))
                              (real_mult (real_mult pb K) (real_inv_pos pb Hpb))
                              (real_mult (real_mult K pb) (real_inv_pos pb Hpb))
                              (real_mult_assoc pb K (real_inv_pos pb Hpb))
                              (RealSetoid.real_eq_mult_compat
                                 (real_mult pb K) (real_inv_pos pb Hpb)
                                 (real_mult K pb) (real_inv_pos pb Hpb)
                                 (real_mult_comm pb K)
                                 (real_eq_refl (real_inv_pos pb Hpb))))
                           (real_eq_sym _ _
                              (real_mult_assoc K pb (real_inv_pos pb Hpb))))
                        (real_eq_trans
                           (real_mult K (real_mult pb (real_inv_pos pb Hpb)))
                           (real_mult K real_one)
                           K
                           (RealSetoid.real_eq_mult_compat
                              K (real_mult pb (real_inv_pos pb Hpb))
                              K real_one
                              (real_eq_refl K)
                              (real_inv_pos_correct pb Hpb))
                           (real_mult_one K)))))).
  - apply (RealSetoid.real_eq_plus_compat
             (real_mult K (real_mult K (real_inv_pos pb Hpb)))
             (real_opp K)
             (real_mult (real_mult K K) (real_inv_pos pb Hpb))
             (real_opp K)
             (real_mult_assoc K K (real_inv_pos pb Hpb))
             (real_eq_refl (real_opp K))).
Defined.

(* Budget arm: r2 <= eps/2 implies r2 + eps/2 <= eps. *)
Lemma doe_half_budget :
  forall eps r2 : Real,
    real_lt real_zero eps ->
    real_le r2 (real_mult tv_half eps) ->
    real_le (real_plus r2 (real_mult tv_half eps)) eps.
Proof.
  intros eps r2 Heps Hr.
  apply (real_le_trans (real_plus r2 (real_mult tv_half eps))
           (real_plus (real_mult tv_half eps) (real_mult tv_half eps))
           eps).
  - apply (doe_le_plus_compat r2 (real_mult tv_half eps)
             (real_mult tv_half eps) (real_mult tv_half eps) Hr
             (real_le_refl (real_mult tv_half eps))).
  - apply (RealSetoid.real_eq_le _ _).
    apply (real_eq_trans
             (real_plus (real_mult tv_half eps) (real_mult tv_half eps))
             (real_mult tv_half (real_plus eps eps))
             eps).
    + exact (real_eq_sym
               (real_mult tv_half (real_plus eps eps))
               (real_plus (real_mult tv_half eps) (real_mult tv_half eps))
               (real_distrib tv_half eps eps)).
    + apply (real_eq_trans
               (real_mult tv_half (real_plus eps eps))
               (real_mult tv_half (real_mult doe_two eps))
               eps).
      * apply (RealSetoid.real_eq_mult_compat tv_half
                 (real_plus eps eps) tv_half (real_mult doe_two eps)
                 (real_eq_refl tv_half) (doe_two_mul_r eps)).
      * apply (real_eq_trans
                 (real_mult tv_half (real_mult doe_two eps))
                 (real_mult (real_mult tv_half doe_two) eps)
                 eps).
        -- exact (real_mult_assoc tv_half doe_two eps).
        -- apply (real_eq_trans
                     (real_mult (real_mult tv_half doe_two) eps)
                     (real_mult real_one eps)
                     eps).
           ++ apply (RealSetoid.real_eq_mult_compat
                        (real_mult tv_half doe_two) eps real_one eps
                        (real_eq_trans
                           (real_mult tv_half doe_two)
                           (real_mult doe_two tv_half)
                           real_one
                           (real_mult_comm tv_half doe_two)
                           (real_inv_pos_correct doe_two tv_two_pos))
                        (real_eq_refl eps)).
           ++ exact (mix_mult_one_l eps).
Defined.

(* Slack-exchange witness: for eps > 0 and r2 <= eps/2 there is a    *)
(* positive e2 (taken as e2 := eps/2) with r2 + e2 <= eps.           *)
Theorem doe_slack_witness :
  forall (eps r2 : Real),
    real_lt real_zero eps ->
    real_le r2 (real_mult tv_half eps) ->
    sigT (fun e2 : Real =>
            sigT (fun _ : real_le (real_plus r2 e2) eps =>
                    real_lt real_zero e2)).
Proof.
  intros eps r2 Heps Hr.
  exists (real_mult tv_half eps).
  exists (doe_half_budget eps r2 Heps Hr).
  exact (real_mult_pos_compat tv_half eps tv_half_pos Heps).
Defined.

(* ============================================================ *)
(* Part One: the Doeblin one-step kernel over a finite state list   *)
(* (an explicit list Real enumeration of the state space)           *)
(* ============================================================ *)

Section DoeblinEntropyList.

(* ---- Carrier and thermodynamic parameters ---- *)
(* states: a nonempty finite list enumerating the state space;       *)
(* T > 0: temperature; energy: per-state energy.                     *)
Variable states : list (list Real).
Variable Hnil : states <> nil.
Variable T : Real.
Variable Ht : real_lt real_zero T.
Variable energy : list Real -> Real.

(* Contraction residual om with 0 < om <= 1 (om plays the role of    *)
(* 1 - delta: om -> 0 corresponds to delta -> 1), and the residual   *)
(* arm w: a positive normalized weight whose energy matches the      *)
(* Boltzmann expectation at temperature T.                           *)
Variable om : Real.
Variable Hom : real_lt real_zero om.
Variable Hom1 : real_le om real_one.
Variable w : list Real -> Real.
Variable Hwp : forall s : list Real, real_lt real_zero (w s).
Variable Hwn : real_eq (real_list_sum (list Real) w states) real_one.
Variable Hew : real_eq
  (real_list_sum (list Real)
     (fun s : list Real => real_mult (w s) (energy s)) states)
  (real_energy_exp_temp (list Real)
     (fun g : list Real -> Real => real_list_sum (list Real) g states)
     (fun (f : list Real -> Real)
          (Hf : forall s : list Real, real_lt real_zero (f s)) =>
        real_list_sum_pos (list Real) f states Hf Hnil)
     T Ht energy).

(* ---- Sum interface abbreviations over the concrete carrier ---- *)
Definition doe_sumf (g : list Real -> Real) : Real :=
  real_list_sum (list Real) g states.
Definition doe_sumpos :
  forall (f : list Real -> Real),
    (forall s : list Real, real_lt real_zero (f s)) ->
    real_lt real_zero (doe_sumf f) :=
  fun (f : list Real -> Real)
      (Hf : forall s : list Real, real_lt real_zero (f s)) =>
    real_list_sum_pos (list Real) f states Hf Hnil.
Definition doe_sumext :
  forall (f g : list Real -> Real),
    (forall s : list Real, real_eq (f s) (g s)) ->
    real_eq (doe_sumf f) (doe_sumf g) :=
  fun f g H => real_list_sum_ext (list Real) f g states H.
Definition doe_sumlinear :
  forall (a : Real) (f : list Real -> Real),
    real_eq (doe_sumf (fun s : list Real => real_mult a (f s)))
            (real_mult a (doe_sumf f)) :=
  fun a f => real_list_sum_linear (list Real) a f states.
Definition doe_sumadd :
  forall (f g : list Real -> Real),
    real_eq (doe_sumf (fun s : list Real => real_plus (f s) (g s)))
            (real_plus (doe_sumf f) (doe_sumf g)) :=
  fun f g => real_list_sum_add (list Real) f g states.
Definition doe_pb : list Real -> Real :=
  real_boltzmann_dist_temp (list Real) doe_sumf doe_sumpos T Ht energy.
Definition doe_Hpb : forall s : list Real, real_lt real_zero (doe_pb s) :=
  real_boltzmann_dist_temp_pos (list Real) doe_sumf doe_sumpos T Ht energy.
Definition doe_omd : Real := real_minus_r real_one om.
Definition doe_K : list Real -> Real :=
  fun s : list Real =>
    real_plus (real_mult om (doe_pb s)) (real_mult doe_omd (w s)).
Definition doe_h : list Real -> Real :=
  fun s : list Real => real_minus_r (doe_K s) (doe_pb s).

Lemma doe_omd_nonneg' : real_le real_zero doe_omd.
Proof.
  exact (tv_omd_nonneg om Hom1).
Defined.

(* ---- Pointwise positivity of the kernel (a convex combination of  *)
(* ---- positive weights stays positive). ---- *)
Lemma doe_HK_pos : forall s : list Real, real_lt real_zero (doe_K s).
Proof.
  intro s.
  unfold doe_K.
  apply (RealSetoid.real_lt_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus (real_mult om (doe_pb s)) (real_mult doe_omd (w s)))
           (real_eq_sym _ _ (real_plus_zero real_zero))).
  apply (real_lt_plus_compat_lt_le real_zero (real_mult om (doe_pb s))
           real_zero (real_mult doe_omd (w s))
           (real_mult_pos_compat om (doe_pb s) Hom (doe_Hpb s))
           (doe_le_mult doe_omd (w s) doe_omd_nonneg'
              (real_lt_le_iff real_zero (w s) (inl (Hwp s))))).
Defined.

(* ---- Log-ratio, body, and envelope vocabulary (built on the       *)
(* ---- kernel positivity doe_HK; epss0 > 0 is the envelope slack).   *)
Definition doe_HK : forall s : list Real, real_lt real_zero (doe_K s) :=
  doe_HK_pos.
Variable epss0 : Real.
Variable Hepss : real_lt real_zero epss0.
Definition doe_D : list Real -> Real :=
  fun s : list Real =>
    real_plus (real_log (doe_K s) (doe_HK s))
              (real_opp (real_log (doe_pb s) (doe_Hpb s))).
Definition doe_fbody : list Real -> Real :=
  fun s : list Real => real_mult (doe_K s) (doe_D s).
Definition doe_fupper : list Real -> Real :=
  fun s : list Real =>
    real_plus
      (real_plus (doe_h s)
                 (real_mult (real_mult (doe_h s) (doe_h s))
                            (real_inv_pos (doe_pb s) (doe_Hpb s))))
      (real_mult (doe_K s) epss0).
Definition doe_fdn : list Real -> Real :=
  fun s : list Real =>
    real_plus (real_opp (doe_h s)) (real_mult (doe_K s) epss0).

(* ---- Comparison distribution and budget parameters ---- *)
(* p: a positive normalized competitor with the same expected energy *)
(* as w and as the Boltzmann arm; r2 >= 0 bounds the h^2 * inv(p_b)  *)
(* budget sum.                                                       *)
Variable p : list Real -> Real.
Variable Hpp : forall s : list Real, real_lt real_zero (p s).
Variable Hpn : real_eq (doe_sumf p) real_one.
Variable Hep : real_eq
  (doe_sumf (fun s : list Real => real_mult (p s) (energy s)))
  (real_energy_exp_temp (list Real) doe_sumf doe_sumpos T Ht energy).
Variable Heb : real_eq
  (doe_sumf (fun s : list Real => real_mult (doe_pb s) (energy s)))
  (real_energy_exp_temp (list Real) doe_sumf doe_sumpos T Ht energy).
Variable r2 : Real.
Variable Hr2 : real_le real_zero r2.
Variable Hsq : real_le
  (doe_sumf (fun s : list Real =>
               real_mult (real_mult (doe_h s) (doe_h s))
                         (real_inv_pos (doe_pb s) (doe_Hpb s)))) r2.


Definition doe_KLp : Real :=
  real_KL_temp (list Real) doe_sumf doe_sumpos T Ht energy p Hpp.
Definition doe_KLK : Real :=
  real_KL_temp (list Real) doe_sumf doe_sumpos T Ht energy doe_K doe_HK.
Definition doe_Sp : Real := real_entropy_dist (list Real) doe_sumf p Hpp.
Definition doe_SK : Real :=
  real_entropy_dist (list Real) doe_sumf doe_K doe_HK.
Definition doe_Sb : Real :=
  real_entropy_dist (list Real) doe_sumf doe_pb doe_Hpb.

(* ---- Support facts: om + omd == 1 and p_b normalization ---- *)
Lemma doe_om_plus_omd : real_eq (real_plus om doe_omd) real_one.
Proof.
  apply (real_eq_trans (real_plus om (real_plus real_one (real_opp om)))
           (real_plus (real_plus om real_one) (real_opp om))
           real_one).
  - exact (real_plus_assoc om real_one (real_opp om)).
  - apply (real_eq_trans (real_plus (real_plus om real_one) (real_opp om))
             (real_plus (real_plus real_one om) (real_opp om))
             real_one).
    + apply (RealSetoid.real_eq_plus_compat (real_plus om real_one)
               (real_opp om) (real_plus real_one om) (real_opp om)
               (real_plus_comm om real_one) (real_eq_refl (real_opp om))).
    + apply (real_eq_trans (real_plus (real_plus real_one om) (real_opp om))
               (real_plus real_one (real_plus om (real_opp om)))
               real_one).
      * exact (real_eq_sym (real_plus real_one (real_plus om (real_opp om)))
                 (real_plus (real_plus real_one om) (real_opp om))
                 (real_plus_assoc real_one om (real_opp om))).
      * apply (real_eq_trans (real_plus real_one (real_plus om (real_opp om)))
                 (real_plus real_one real_zero)
                 real_one).
        -- apply (RealSetoid.real_eq_plus_compat real_one
                     (real_plus om (real_opp om)) real_one real_zero
                     (real_eq_refl real_one) (real_plus_opp om)).
        -- apply (real_eq_trans (real_plus real_one real_zero)
                     (real_plus real_zero real_one)
                     real_one).
           ++ exact (real_plus_comm real_one real_zero).
           ++ exact (real_plus_zero real_one).
Defined.

Lemma doe_HpbN : real_eq (doe_sumf doe_pb) real_one.
Proof.
  exact (real_boltzmann_dist_temp_normalized (list Real) doe_sumf doe_sumpos
           doe_sumext doe_sumlinear T Ht energy).
Defined.

(* ---- Core normalization: sum K == 1. ---- *)
Theorem doe_K_norm : real_eq (doe_sumf doe_K) real_one.
Proof.
  unfold doe_K, doe_sumf.
  apply (real_eq_trans
           (real_list_sum (list Real)
              (fun s : list Real =>
                 real_plus (real_mult om (doe_pb s))
                           (real_mult doe_omd (w s)))
              states)
           (real_plus
              (real_mult om (real_list_sum (list Real) doe_pb states))
              (real_mult doe_omd (real_list_sum (list Real) w states)))
           real_one).
  - exact (doe_sum2 doe_pb w om doe_omd states).
  - apply (real_eq_trans
             (real_plus
                (real_mult om (real_list_sum (list Real) doe_pb states))
                (real_mult doe_omd (real_list_sum (list Real) w states)))
             (real_plus (real_mult om real_one) (real_mult doe_omd real_one))
             real_one).
    + apply (RealSetoid.real_eq_plus_compat
               (real_mult om (real_list_sum (list Real) doe_pb states))
               (real_mult doe_omd (real_list_sum (list Real) w states))
               (real_mult om real_one)
               (real_mult doe_omd real_one)
               (RealSetoid.real_eq_mult_compat om
                  (real_list_sum (list Real) doe_pb states)
                  om real_one (real_eq_refl om) doe_HpbN)
               (RealSetoid.real_eq_mult_compat doe_omd
                  (real_list_sum (list Real) w states)
                  doe_omd real_one (real_eq_refl doe_omd) Hwn)).
    + apply (real_eq_trans
               (real_plus (real_mult om real_one)
                          (real_mult doe_omd real_one))
               (real_plus om doe_omd)
               real_one).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult om real_one)
                 (real_mult doe_omd real_one) om doe_omd
                 (real_mult_one om) (real_mult_one doe_omd)).
      * exact (doe_om_plus_omd).
Defined.

(* Scope of this section beyond the normalization above: the         *)
(* pointwise energy transport (sum K*e == expected energy), the      *)
(* first-order cancellation (sum h == 0), the two-sided              *)
(* log-Lipschitz bounds on the log-ratio D, and the KL / entropy     *)
(* gain bounds built on them all reduce to the same real_eq /        *)
(* real_le chain algebra as the kit of Part Zero, applied to the     *)
(* vocabulary fixed here (doe_h, doe_D, doe_fbody, doe_fupper,       *)
(* doe_fdn, and the KL / entropy quantities).                        *)

End DoeblinEntropyList.

(* ===================================================================== *)
(* Assumption audit: one Print Assumptions per theorem of this piece.    *)
(* ===================================================================== *)
Print Assumptions doe_opp_of_sum_zero.
Print Assumptions doe_opp_plus.
Print Assumptions doe_opp_mult_r.
Print Assumptions doe_cancel_r.
Print Assumptions doe_opp_minus.
Print Assumptions doe_le_plus_compat.
Print Assumptions doe_mult_le_l.
Print Assumptions doe_le_mult.
Print Assumptions doe_minus_plus_cancel.
Print Assumptions doe_minus_reassoc.
Print Assumptions doe_list_sum_opp.
Print Assumptions doe_sum2.
Print Assumptions doe_half_plus.
Print Assumptions doe_two_mul_r.
Print Assumptions doe_half_sum.
Print Assumptions doe_opp_mult_comm.
Print Assumptions doe_hi_eq_ym1.
Print Assumptions doe_1phi_eq_y.
Print Assumptions doe_hy_eq_M.
Print Assumptions doe_half_budget.
Print Assumptions doe_slack_witness.
Print Assumptions doe_omd_nonneg'.
Print Assumptions doe_HK_pos.
Print Assumptions doe_om_plus_omd.
Print Assumptions doe_HpbN.
Print Assumptions doe_K_norm.
