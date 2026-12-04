(* ========================================================================= *)
(* Module   : EngelWeighted                                                  *)
(* Mission. List-weighted Engel form of Cauchy-Schwarz at two carriers: the  *)
(*   Q-level engine ew_q_engel (pointwise w >= 0 implies (sum w*f)^2 <=      *)
(*   (sum w)*(sum w*f*f), by list induction on the Lagrange deviation        *)
(*   identity (p+SW)(p*t*t+C) - (p*t+B)^2 = p*sum_j w_j (f_j - t)^2          *)
(*   + (SW*C - B*B), corollary ew_q_engel_norm); the Bishop-form real lift   *)
(*   ew_r_engel_b (face real_le_b); and the generic summation-interface load *)
(*   lemma ew_pinsker_p2_load over ext/add/linear/le slots, closing          *)
(*   le zero ((sum w) * (sum w*f*f)).                                        *)
(* Dependencies. Stdlib List/QArith/ZArith/Lia; backbone S01_BaseRing ..     *)
(*   S15_TailFEPUp (QleT'/QeqT bridges, real_lt/real_eq/real_le from S02,    *)
(*   RealSetoid order algebra from S07, real_list_sum from S08,              *)
(*   real_minus_r from S12); UpReqAlgebra, UpRealLeB (real_le_b,             *)
(*   real_square_nonneg_B), UpReqPinskerTransport (pnt_* combinators).       *)
(* References. The Pinsker P2 weighted-transport exit of                     *)
(*   UpReqPinskerTransport; Bishop-style constructive analysis; the          *)
(*   same-named baseline module in ConstructiveWorld-Main whose statement    *)
(*   names are carried over verbatim (Qeq premise faces restated on QeqT).   *)
(* Constructivity. Statement faces entirely Set-carried: Q faces via the     *)
(*   decidable mirrors QleT'/QeqT of S02 (Qcompare boolean reflection);      *)
(*   real faces via the library's existing real_lt/real_eq/real_le/          *)
(*   real_le_b carriers (real_lt/real_eq are sigT forms mirroring the        *)
(*   stdlib Qcompare shape with Cauchy witnesses; declared per the mirror    *)
(*   register; no new sigT order face). Proof bodies may take constructive   *)
(*   Prop detours over stdlib Qeq/Qle (Lia on Z only); section premises      *)
(*   are interface arguments discharged at End; zero axioms; definitions     *)
(*   transparent; proofs close with Qed; audited by 
(* ============================================================ *)
(* Desk disposition E-20261204-EW01 (20261204): convertible      *)
(* bridges. The four EwGa2 statements above spell real_eq /      *)
(* real_le / real_zero / real_mult / real_opp explicitly; the    *)
(* module instance binds the class fields req:=real_eq,          *)
(* le:=real_le, zero:=real_zero, plus:=real_plus, mult:=real_mult,*)
(* opp:=real_opp, one:=real_one (S07_RealSetoidExpLog), so each  *)
(* explicitized statement is CONVERTIBLE to the original bare    *)
(* class-projection spelling. These four Examples are the        *)
(* machine-checked witnesses (exact across the conversion).      *)
(* ============================================================ *)

Example ew_g2_sum_zero_convertible : req (sumf (fun _ : SEg => zero)) zero.
Proof. exact ew_g2_sum_zero. Defined.

Example ew_g2_sum_nonneg_convertible : forall g : SEg -> Real,
  (forall s : SEg, le zero (g s)) -> le zero (sumf g).
Proof. exact ew_g2_sum_nonneg. Defined.

Example ew_g2_sum_opp_convertible : forall g : SEg -> Real,
  req (sumf (fun s => opp (g s))) (opp (sumf g)).
Proof. exact ew_g2_sum_opp. Defined.

Example ew_pinsker_p2_load_convertible : forall (w f : SEg -> Real),
  (forall s : SEg, le zero (w s)) ->
  (forall s : SEg, le zero (mult (mult (w s) (f s)) (f s))) ->
  le zero (mult (sumf w) (sumf (fun s => mult (mult (w s) (f s)) (f s)))).
Proof. exact ew_pinsker_p2_load. Defined.

Print Assumptions.       *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" EngelWeighted.v      *)
(* ========================================================================= *)

Set Printing Width 500.
(* ============================================================ *)

From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import QArith.QArith QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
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
Require Import UpReqAlgebra.
Require Import UpRealLeB.
Require Import UpReqPinskerTransport.
Import RealInterfaceEnhancedMod.

Open Scope Q_scope.

(* ============================================================ *)
(* Part Q0: finite QeqT compatibility family (statement faces on the        *)
(*   decidable mirror QeqT, not on the Prop face Qeq; the Prop algebra      *)
(*   of stdlib QArith is used inside proof bodies only).                    *)
(* ============================================================ *)

Lemma ew_qeqT_plus_r : forall (a b c : Q), QeqT b c -> QeqT (a + b) (a + c).
Proof.
  intros a b c H. apply qeq_imp_qeqT.
  exact (Qplus_comp a a (Qeq_refl a) b c (qeqT_imp_qeq b c H)).
Defined.

Lemma ew_qeqT_mult_l : forall (a b c : Q), QeqT b c -> QeqT (a * b) (a * c).
Proof.
  intros a b c H. apply qeq_imp_qeqT.
  exact (Qmult_comp a a (Qeq_refl a) b c (qeqT_imp_qeq b c H)).
Defined.

Lemma ew_qeqT_mult_r : forall (a b c : Q), QeqT b c -> QeqT (b * a) (c * a).
Proof.
  intros a b c H. apply qeq_imp_qeqT.
  exact (Qmult_comp b c (qeqT_imp_qeq b c H) a a (Qeq_refl a)).
Defined.

Lemma ew_qprop_le_eq_r : forall (a b c : Q), QleT' a b -> QeqT b c -> QleT' a c.
Proof.
  intros a b c H1 H2. apply Qle_to_QleT'.
  exact (proj1 (Qle_comp a a (Qeq_refl a) b c (qeqT_imp_qeq b c H2))
               (QleT'_to_Qle a b H1)).
Defined.

Lemma ew_qprop_le_eq_l : forall (a a' b : Q), QeqT a a' -> QleT' a b -> QleT' a' b.
Proof.
  intros a a' b H1 H2. apply Qle_to_QleT'.
  exact (proj1 (Qle_comp a a' (qeqT_imp_qeq a a' H1) b b (Qeq_refl b))
               (QleT'_to_Qle a b H2)).
Defined.

(* ============================================================ *)
(* Part Q1: Q-level nonnegativity engine (QleT' statement faces; the        *)
(*   internal argument runs at the Prop face Qle).                          *)
(* ============================================================ *)

(* Squares are nonnegative: QleT' 0 (t*t), by trichotomy on Qcompare.       *)
Lemma ew_q_sq_nonnegT : forall t : Q, QleT' 0 (t * t).
Proof.
  intro t. apply Qle_to_QleT'.
  destruct (Qlt_le_dec t 0) as [Hn | Hp].
  - (* t < 0: 0 <= -t, hence 0 <= (-t)*(-t) and (-t)*(-t) == t*t *)
    assert (Hpos : 0 <= - t).
    { apply Qopp_lt_compat in Hn. apply Qlt_le_weak in Hn.
      destruct t as [nt dt].
      unfold Qle in *. cbn [Qopp Qnum Qden] in *. simpl in *. lia. }
    assert (Hpre : 0 * (- t) <= (- t) * (- t))
      by (apply (Qmult_le_compat_r 0 (- t) (- t) Hpos Hpos)).
    assert (Hs2 : 0 <= (- t) * (- t)).
    { assert (Hsame : 0 * (- t) == 0) by ring.
      exact (proj1 (Qle_comp (0 * (- t)) 0 Hsame
                      ((- t) * (- t)) ((- t) * (- t))
                      (Qeq_refl ((- t) * (- t)))) Hpre). }
    assert (Hsame : (- t) * (- t) == t * t) by ring.
    exact (proj1 (Qle_comp 0 0 (Qeq_refl 0) ((- t) * (- t)) (t * t) Hsame) Hs2).
  - (* 0 <= t: 0*t <= t*t and 0*t == 0 *)
    assert (Hpre : 0 * t <= t * t) by (apply (Qmult_le_compat_r 0 t t Hp Hp)).
    assert (Hsame : 0 * t == 0) by ring.
    exact (proj1 (Qle_comp (0 * t) 0 Hsame (t * t) (t * t)
                    (Qeq_refl (t * t))) Hpre).
Defined.

Lemma ew_q_mul_nonnegT : forall a b : Q,
  QleT' 0 a -> QleT' 0 b -> QleT' 0 (a * b).
Proof.
  intros a b Ha Hb. apply Qle_to_QleT'.
  assert (Hpre : 0 * b <= a * b)
    by (apply (Qmult_le_compat_r 0 a b (QleT'_to_Qle 0 a Ha)
                                   (QleT'_to_Qle 0 b Hb))).
  assert (Hsame : 0 * b == 0) by ring.
  exact (proj1 (Qle_comp (0 * b) 0 Hsame (a * b) (a * b)
                  (Qeq_refl (a * b))) Hpre).
Defined.

Lemma ew_qle_eq_l : forall (a a' b : Q), QeqT a a' -> QleT' a b -> QleT' a' b.
Proof.
  intros a a' b Ha Hb. apply (ew_qprop_le_eq_l a a' b); [exact Ha | exact Hb].
Defined.

(* ============================================================ *)
(* Part Q2: list-weighted sums and the deviation-square sum (Q layer;       *)
(*   the carrier variable is a plain Set, kept generic).                    *)
(* ============================================================ *)

Section EwQ.

Variable SE : Set.

Fixpoint ew_q_sum (g : SE -> Q) (l : list SE) : Q :=
  match l with
  | nil => 0
  | s :: r => g s + ew_q_sum g r
  end.

(* Deviation-square density: w * (f - x)^2 pointwise, summed by ew_q_sum    *)
(* so the main lemma closes by unification.                                 *)
Definition ew_q_sqdevf (w f : SE -> Q) (x : Q) : SE -> Q :=
  fun s => w s * ((f s - x) * (f s - x)).

Definition ew_q_sqdev (w f : SE -> Q) (x : Q) (l : list SE) : Q :=
  ew_q_sum (ew_q_sqdevf w f x) l.

(* Pointwise nonnegativity lifts to the list sum. *)
Lemma ew_q_sum_nonneg : forall (g : SE -> Q) (l : list SE),
  (forall s : SE, QleT' 0 (g s)) -> QleT' 0 (ew_q_sum g l).
Proof.
  intros g l Hpt. induction l as [| s rest IH]; cbn [ew_q_sum].
  - apply qleT'_refl.
  - apply (ew_qle_eq_l (0 + 0) 0).
    + apply qeq_imp_qeqT. ring.
    + apply qleT'_plus_compat; [apply Hpt | exact IH].
Defined.

(* Lagrange deviation identity (list induction; the cons step transports    *)
(* the induction premise along the sum and closes by ring).              *)
Lemma ew_q_sqdev_id : forall (w f : SE -> Q) (x : Q) (l : list SE),
  QeqT (ew_q_sqdev w f x l)
       (ew_q_sum (fun s => w s * f s * f s) l
          - (1 + 1) * x * ew_q_sum (fun s => w s * f s) l
          + x * x * ew_q_sum w l).
Proof.
  intros w f x l. induction l as [| s rest IH]; cbn [ew_q_sqdev ew_q_sqdevf ew_q_sum].
  - apply qeq_imp_qeqT. ring.
  - apply qeq_imp_qeqT.
    apply Qeq_trans with
      (w s * ((f s - x) * (f s - x))
         + (ew_q_sum (fun s0 => w s0 * f s0 * f s0) rest
              - (1 + 1) * x * ew_q_sum (fun s0 => w s0 * f s0) rest
              + x * x * ew_q_sum w rest)).
    + apply (Qplus_comp (w s * ((f s - x) * (f s - x)))
               (w s * ((f s - x) * (f s - x)))
               (Qeq_refl (w s * ((f s - x) * (f s - x))))).
      exact (qeqT_imp_qeq _ _ IH).
    + ring.
Defined.

(* Right-hand transport on the QleT' face (Set-layer eq-transport). *)
Lemma ew_qle_eq_r : forall (a b b' : Q), QleT' a b -> QeqT b b' -> QleT' a b'.
Proof.
  intros a b b' Hab Hbb. apply qleT'_trans with b.
  - exact Hab.
  - apply qeq_leT'. exact Hbb.
Defined.

(* Cons-step algebra kernel (fully atomic, at the QleT' face): the          *)
(* induction premise plus the nonnegative deviation piece close the step.   *)
Lemma ew_q_cons_core : forall (p t B C SW : Q),
  QleT' (B * B) (SW * C) ->
  QleT' 0 (p * (C - (1 + 1) * t * B + t * t * SW)) ->
  QleT' ((p * t + B) * (p * t + B)) ((p + SW) * (p * t * t + C)).
Proof.
  intros p t B C SW H1 H2.
  apply qleT'_trans with
    ((p * t + B) * (p * t + B)
       + p * (C - (1 + 1) * t * B + t * t * SW)
       + (SW * C - B * B)).
  - apply qleT'_trans with
      ((p * t + B) * (p * t + B)
         + p * (C - (1 + 1) * t * B + t * t * SW)).
    + apply qleT'_plus_nonneg_rT. exact H2.
    + apply qleT'_plus_nonneg_rT.
      apply (ew_qle_eq_l (B * B + (- (B * B))) 0).
      * apply qeq_imp_qeqT. ring.
      * apply (qleT'_plus_compat (B * B) (SW * C) (- (B * B)) (- (B * B))).
        -- exact H1.
        -- apply qleT'_refl.
  - apply (ew_qle_eq_r
             ((p * t + B) * (p * t + B)
                + p * (C - (1 + 1) * t * B + t * t * SW)
                + (SW * C - B * B))
             ((p * t + B) * (p * t + B)
                + p * (C - (1 + 1) * t * B + t * t * SW)
                + (SW * C - B * B))
             ((p + SW) * (p * t * t + C))).
    + apply qleT'_refl.
    + apply qeq_imp_qeqT. ring.
Defined.

(* ============ Main Q piece: weighted Engel-CS,                            *)
(*   (sum w*f)^2 <= (sum w) * (sum w*f*f) under pointwise w >= 0 ============ *)
Lemma ew_q_engel : forall (w f : SE -> Q) (l : list SE),
  (forall s : SE, QleT' 0 (w s)) ->
  QleT' (ew_q_sum (fun s => w s * f s) l * ew_q_sum (fun s => w s * f s) l)
        (ew_q_sum w l * ew_q_sum (fun s => w s * f s * f s) l).
Proof.
  intros w f l Hw. induction l as [| s rest IH]; cbn [ew_q_sum].
  - apply qleT'_refl.
  - (* cons: let d be the rest deviation sum at f s; transport the identity *)
    (* into the kernel's second premise and close. *)
    assert (Hd : QleT' 0 (ew_q_sqdev w f (f s) rest)).
    { unfold ew_q_sqdev. apply (ew_q_sum_nonneg (ew_q_sqdevf w f (f s)) rest).
      intro s0. apply ew_q_mul_nonnegT.
      - apply Hw.
      - apply ew_q_sq_nonnegT. }
    apply (ew_q_cons_core (w s) (f s)).
    + exact IH.
    + apply (ew_qle_eq_r 0
               (w s * ew_q_sqdev w f (f s) rest)
               (w s * (ew_q_sum (fun s0 => w s0 * f s0 * f s0) rest
                         - (1 + 1) * f s * ew_q_sum (fun s0 => w s0 * f s0) rest
                         + f s * f s * ew_q_sum w rest))).
      * apply ew_q_mul_nonnegT.
        -- apply Hw.
        -- exact Hd.
      * apply (ew_qeqT_mult_l (w s)). apply ew_q_sqdev_id.
Defined.

(* Normalized corollary: sum w == 1 (on the QeqT face) collapses the        *)
(* weight factor. *)
Lemma ew_q_engel_norm : forall (w f : SE -> Q) (l : list SE),
  (forall s : SE, QleT' 0 (w s)) ->
  QeqT (ew_q_sum w l) 1 ->
  QleT' (ew_q_sum (fun s => w s * f s) l * ew_q_sum (fun s => w s * f s) l)
        (ew_q_sum (fun s => w s * f s * f s) l).
Proof.
  intros w f l Hw Hn.
  apply (ew_qle_eq_r
           (ew_q_sum (fun s => w s * f s) l * ew_q_sum (fun s => w s * f s) l)
           (ew_q_sum w l * ew_q_sum (fun s => w s * f s * f s) l)
           (ew_q_sum (fun s => w s * f s * f s) l)).
  - apply ew_q_engel. exact Hw.
  - apply qeq_imp_qeqT.
    apply Qeq_trans with (1 * ew_q_sum (fun s => w s * f s * f s) l).
    + exact (Qmult_comp (ew_q_sum w l) 1
               (qeqT_imp_qeq (ew_q_sum w l) 1 Hn)
               (ew_q_sum (fun s => w s * f s * f s) l)
               (ew_q_sum (fun s => w s * f s * f s) l)
               (Qeq_refl (ew_q_sum (fun s => w s * f s * f s) l))).
    + ring.
Defined.

End EwQ.

(* ============================================================ *)
(* Part R0: real-layer nonnegative product (the Or-encoded real_le face)    *)
(*   and the Bishop bridge; the product face is                             *)
(*   real_le_mult_compat_weak (S07) with the zero end transported.          *)
(*   The mixed Bishop x Or premise version branches on 0 == a / 0 < a       *)
(*   (constructively legitimate).                                           *)
(* ============================================================ *)

Lemma ew_r_mul_nonneg : forall x y : Real,
  real_le real_zero x -> real_le real_zero y ->
  real_le real_zero (real_mult x y).
Proof.
  intros x y Hx Hy.
  apply (real_le_trans real_zero (real_mult real_zero y) (real_mult x y)).
  - apply (RealSetoid.real_eq_le). apply real_eq_sym.
    exact (real_eq_trans (real_mult real_zero y) (real_mult y real_zero)
             real_zero (real_mult_comm real_zero y) (real_mult_zero y)).
  - exact (real_le_mult_compat_weak real_zero x y Hy Hx).
Defined.

Lemma ew_r_mul_nonneg_b : forall x y : Real,
  real_le real_zero x -> real_le_b real_zero y ->
  real_le_b real_zero (real_mult x y).
Proof.
  intros x y Hx Hy. destruct Hx as [Hlt | Heq].
  - exact (pnt_mult_pos_le_b x y Hlt Hy).
  - (* x == 0: x*y == 0, conclusion transported along eq to 0 <=_B 0 *)
    apply (pnt_le_b_eq_r real_zero real_zero (real_mult x y)).
    + apply real_eq_sym.
      exact (real_eq_trans (real_mult x y) (real_mult real_zero y) real_zero
               (RealSetoid.real_eq_mult_compat x y real_zero y
                  (real_eq_sym real_zero x Heq) (real_eq_refl y))
               (real_eq_trans (real_mult real_zero y) (real_mult y real_zero)
                  real_zero (real_mult_comm real_zero y) (real_mult_zero y))).
    + apply pnt_le_b_refl.
Defined.

(* Bishop difference form: x <=_B y implies 0 <=_B y + (opp x). *)
Lemma ew_r_le_b_sub : forall x y : Real,
  real_le_b x y -> real_le_b real_zero (real_plus y (real_opp x)).
Proof.
  intros x y Hxy eps Heps.
  assert (Hkey : real_lt real_zero (real_plus (real_plus y (real_opp x)) eps)).
  { apply (RealSetoid.real_lt_compat
             (real_plus (real_opp x) x) real_zero
             (real_plus (real_opp x) (real_plus y eps))
             (real_plus (real_plus y (real_opp x)) eps)).
    - pnt_ring_eq.
    - pnt_ring_eq.
    - exact (real_lt_plus_translate (real_opp x) x (real_plus y eps)
               (Hxy eps Heps)). }
  apply (RealSetoid.real_lt_compat real_zero real_zero
           (real_plus (real_plus y (real_opp x)) eps)
           (real_plus (real_plus y (real_opp x)) eps)).
  - apply real_eq_refl.
  - apply real_eq_refl.
  - exact Hkey.
Defined.

(* Two-step nonnegative addition chain: 0 <=_B c1, 0 <=_B c2 imply          *)
(* x <=_B (x + c1) + c2.                                                    *)
Lemma ew_r_le_b_add2 : forall x c1 c2 : Real,
  real_le_b real_zero c1 -> real_le_b real_zero c2 ->
  real_le_b x (real_plus (real_plus x c1) c2).
Proof.
  intros x c1 c2 H1 H2.
  apply (pnt_le_b_trans x (real_plus x c1) (real_plus (real_plus x c1) c2)).
  - exact (pnt_le_b_add_r x x c1 H1 (pnt_le_b_refl x)).
  - exact (pnt_le_b_add_r (real_plus x c1) (real_plus x c1) c2 H2
             (pnt_le_b_refl (real_plus x c1))).
Defined.

(* ============================================================ *)
(* Part R1: real-layer list-weighted pieces (the global constructive        *)
(*   reals Real with real_list_sum).                                        *)
(* ============================================================ *)

(* Cons-step atomic algebra kernel (fully atomic, discharged by the ring    *)
(* combinator). *)
Lemma ew_r_sqdev_step : forall (a t x C0 B0 W0 : Real),
  real_eq
    (real_plus
       (real_mult a (real_mult (real_minus_r t x) (real_minus_r t x)))
       (real_plus (real_minus_r C0 (real_mult (real_plus real_one real_one)
                                  (real_mult x B0)))
                  (real_mult (real_mult x x) W0)))
    (real_plus
       (real_minus_r (real_plus (real_mult (real_mult a t) t) C0)
                     (real_mult (real_plus real_one real_one)
                        (real_mult x (real_plus (real_mult a t) B0))))
       (real_mult (real_mult x x) (real_plus a W0))).
Proof.
  intros a t x C0 B0 W0. pnt_ring_eq.
Defined.

(* Lagrange deviation identity (real layer, list induction; the cons step   *)
(* is the atomic kernel plus transport of the induction premise). *)
Lemma ew_r_sqdev_id : forall (TY : Type) (w f : TY -> Real) (x : Real) (l : list TY),
  real_eq
    (real_list_sum TY
       (fun s => real_mult (w s)
                   (real_mult (real_minus_r (f s) x) (real_minus_r (f s) x))) l)
    (real_plus
       (real_minus_r
          (real_list_sum TY (fun s => real_mult (real_mult (w s) (f s)) (f s)) l)
          (real_mult (real_plus real_one real_one)
             (real_mult x
                (real_list_sum TY (fun s => real_mult (w s) (f s)) l))))
       (real_mult (real_mult x x)
          (real_list_sum TY w l))).
Proof.
  intros TY w f x l. induction l as [| s rest IH]; cbn [real_list_sum].
  - pnt_ring_eq.
  - apply (real_eq_trans
             _ (real_plus
                  (real_mult (w s)
                     (real_mult (real_minus_r (f s) x) (real_minus_r (f s) x)))
                  (real_plus
                     (real_minus_r
                        (real_list_sum TY
                           (fun s0 => real_mult (real_mult (w s0) (f s0)) (f s0))
                           rest)
                        (real_mult (real_plus real_one real_one)
                           (real_mult x
                              (real_list_sum TY (fun s0 => real_mult (w s0) (f s0))
                                 rest))))
                     (real_mult (real_mult x x)
                        (real_list_sum TY w rest))))).
    + apply (RealSetoid.real_eq_plus_compat).
      * apply real_eq_refl.
      * exact IH.
    + apply (ew_r_sqdev_step (w s) (f s) x
               (real_list_sum TY
                  (fun s0 => real_mult (real_mult (w s0) (f s0)) (f s0)) rest)
               (real_list_sum TY (fun s0 => real_mult (w s0) (f s0)) rest)
               (real_list_sum TY w rest)).
Defined.

(* Real-layer master identity (cons-step algebra kernel, fully atomic). *)
Lemma ew_r_master : forall (a t B C SW : Real),
  real_eq
    (real_mult (real_plus a SW) (real_plus (real_mult (real_mult a t) t) C))
    (real_plus
       (real_plus
          (real_mult (real_plus (real_mult a t) B)
                     (real_plus (real_mult a t) B))
          (real_mult a
             (real_plus (real_minus_r C (real_mult (real_plus real_one real_one)
                          (real_mult t B)))
                        (real_mult (real_mult t t) SW))))
       (real_minus_r (real_mult SW C) (real_mult B B))).
Proof.
  intros a t B C SW. pnt_ring_eq.
Defined.

(* ============ Main R piece: weighted Engel-CS in Bishop form              *)
(*   (the real-layer exit for the Pinsker P2 weighted transport) ============ *)
Lemma ew_r_engel_b : forall (TY : Type) (w f : TY -> Real) (l : list TY),
  (forall s : TY, real_le real_zero (w s)) ->
  real_le_b
    (real_mult
       (real_list_sum TY (fun s => real_mult (w s) (f s)) l)
       (real_list_sum TY (fun s => real_mult (w s) (f s)) l))
    (real_mult
       (real_list_sum TY w l)
       (real_list_sum TY (fun s => real_mult (real_mult (w s) (f s)) (f s)) l)).
Proof.
  intros TY w f l Hw. induction l as [| s rest IH]; cbn [real_list_sum].
  - apply pnt_le_b_refl.
  - (* cons: three nonnegative pieces chained; the master identity        *)
    (* re-expresses the right-hand side as left + w s * D + (SW*C - B*B). *)
    set (B := real_list_sum TY (fun s0 => real_mult (w s0) (f s0)) rest).
    set (C := real_list_sum TY (fun s0 => real_mult (real_mult (w s0) (f s0)) (f s0)) rest).
    set (SW := real_list_sum TY w rest).
    set (D := real_list_sum TY
                (fun s0 => real_mult (w s0)
                            (real_mult (real_minus_r (f s0) (f s))
                               (real_minus_r (f s0) (f s)))) rest).
    (* deviation piece: 0 <=_B D *)
    assert (HD : real_le_b real_zero D).
    { apply pnt_list_sum_nonneg_b. intro s0.
      apply ew_r_mul_nonneg_b.
      - apply Hw.
      - exact (real_square_nonneg_B (real_minus_r (f s0) (f s))). }
    (* weight piece: 0 <=_B w s * D *)
    assert (HW : real_le_b real_zero (real_mult (w s) D)).
    { apply ew_r_mul_nonneg_b. apply Hw. exact HD. }
    (* induction difference piece: 0 <=_B SW*C - B*B *)
    assert (HSUB : real_le_b real_zero (real_plus (real_mult SW C)
                                     (real_opp (real_mult B B)))).
    { apply ew_r_le_b_sub. exact IH. }
    (* identity transport: RHS == LHS + w s * D + (SW*C - B*B) *)
    assert (Hmaster : real_eq
        (real_mult (real_plus (w s) SW) (real_plus (real_mult (real_mult (w s) (f s)) (f s)) C))
        (real_plus
           (real_plus
              (real_mult (real_plus (real_mult (w s) (f s)) B)
                         (real_plus (real_mult (w s) (f s)) B))
              (real_mult (w s) D))
           (real_plus (real_mult SW C) (real_opp (real_mult B B))))).
    { apply (real_eq_trans
               _ (real_plus
                    (real_plus
                       (real_mult (real_plus (real_mult (w s) (f s)) B)
                                  (real_plus (real_mult (w s) (f s)) B))
                       (real_mult (w s)
                          (real_plus
                             (real_minus_r C
                                (real_mult (real_plus real_one real_one)
                                   (real_mult (f s) B)))
                             (real_mult (real_mult (f s) (f s)) SW))))
                    (real_plus (real_mult SW C) (real_opp (real_mult B B))))).
      - apply ew_r_master.
      - apply (RealSetoid.real_eq_plus_compat).
        + apply (RealSetoid.real_eq_plus_compat).
          * apply real_eq_refl.
          * apply (RealSetoid.real_eq_mult_compat (w s)
                     (real_plus
                        (real_minus_r C
                           (real_mult (real_plus real_one real_one)
                              (real_mult (f s) B)))
                        (real_mult (real_mult (f s) (f s)) SW)) (w s) D).
            apply real_eq_refl.
            exact (real_eq_sym _ _ (ew_r_sqdev_id TY w f (f s) rest)).
        + apply real_eq_refl. }
    (* Bishop three-piece chain *)
    apply (pnt_le_b_eq_r
             (real_mult (real_plus (real_mult (w s) (f s)) B)
                         (real_plus (real_mult (w s) (f s)) B))
             (real_plus
                (real_plus
                   (real_mult (real_plus (real_mult (w s) (f s)) B)
                              (real_plus (real_mult (w s) (f s)) B))
                   (real_mult (w s) D))
                (real_plus (real_mult SW C) (real_opp (real_mult B B))))
             (real_mult (real_plus (w s) SW)
                         (real_plus (real_mult (real_mult (w s) (f s)) (f s)) C))).
    + exact (real_eq_sym _ _ Hmaster).
    + apply (ew_r_le_b_add2
               (real_mult (real_plus (real_mult (w s) (f s)) B)
                           (real_plus (real_mult (w s) (f s)) B))
               (real_mult (w s) D)
               (real_plus (real_mult SW C) (real_opp (real_mult B B)))).
      * exact HW.
      * exact HSUB.
Defined.

(* ============================================================ *)
(* Part L: load lemma over the generic summation interface (mirroring the   *)
(*   ext/add/linear/le slots of the GibbsAssembly interface face; the log   *)
(*   slot is not consumed and is not declared here -- an honest reduction    *)
(*   of the consumed face).                                                 *)
(*   ew_pinsker_p2_load: the weighted transport exit for the Pinsker P2     *)
(*   slot (closed form): with the weight sum and the weighted square sum    *)
(*   both nonnegative pointwise (the square slot supplied pointwise by      *)
(*   w*f*f), le zero ((sum w) * (sum w*f*f)) follows.                       *)
(* ============================================================ *)

Section EwGa2.

Variable SEg : Set.

Variable sumf : (SEg -> Real) -> Real.
Hypothesis ew_g2_sum_ext :
  forall f g : SEg -> Real,
    (forall s : SEg, real_eq (f s) (g s)) -> real_eq (sumf f) (sumf g).
Hypothesis ew_g2_sum_add :
  forall f g : SEg -> Real,
    real_eq (sumf (fun s => real_plus (f s) (g s)))
            (real_plus (sumf f) (sumf g)).
Hypothesis ew_g2_sum_linear :
  forall (a : Real) (f : SEg -> Real),
    real_eq (sumf (fun s => real_mult a (f s))) (real_mult a (sumf f)).
Hypothesis ew_g2_sum_le :
  forall f g : SEg -> Real,
    (forall s : SEg, real_le (f s) (g s)) -> real_le (sumf f) (sumf g).

(* The zero function sums to zero (ext + add + cancellation). *)
Lemma ew_g2_sum_zero : real_eq (sumf (fun _ : SEg => real_zero)) real_zero.
Proof.
  assert (Hs : real_eq (sumf (fun _ : SEg => real_zero))
                   (real_plus (sumf (fun _ : SEg => real_zero))
                         (sumf (fun _ : SEg => real_zero)))).
  { apply (req_trans _ (sumf (fun _ : SEg => real_plus real_zero real_zero))).
    - apply ew_g2_sum_ext. intro s.
      exact (req_sym (real_plus real_zero real_zero) real_zero
               (req_plus_zero_l real_zero)).
    - apply ew_g2_sum_add. }
  exact (req_add_cancel_l (sumf (fun _ : SEg => real_zero))
            (sumf (fun _ : SEg => real_zero)) real_zero
            (req_trans (real_plus (sumf (fun _ : SEg => real_zero))
                              (sumf (fun _ : SEg => real_zero)))
                       (sumf (fun _ : SEg => real_zero))
                       (real_plus real_zero (sumf (fun _ : SEg => real_zero)))
                       (req_sym _ _ Hs)
                       (req_sym _ _ (req_plus_zero_l (sumf (fun _ : SEg => real_zero)))))).
Defined.

(* Pointwise nonnegativity lifts to the sum (ew_g2_sum_le against the       *)
(* zero function). *)
Lemma ew_g2_sum_nonneg : forall g : SEg -> Real,
  (forall s : SEg, real_le real_zero (g s)) -> real_le real_zero (sumf g).
Proof.
  intros g Hpt.
  apply (le_id_l real_zero (sumf (fun _ : SEg => real_zero)) (sumf g)).
  - exact (req_sym _ _ ew_g2_sum_zero).
  - apply (ew_g2_sum_le (fun _ : SEg => real_zero) g). intro s. apply Hpt.
Defined.

(* Linear-sum consumer: the negative lifts, sum (opp g) == opp (sum g)      *)
(* (pointwise opp g == (opp one) * g, then linear, then one-normalize). *)
Lemma ew_g2_sum_opp : forall g : SEg -> Real,
  real_eq (sumf (fun s => real_opp (g s))) (real_opp (sumf g)).
Proof.
  intro g.
  apply (req_trans _ (sumf (fun s => real_mult (real_opp real_one) (g s)))).
  - apply ew_g2_sum_ext. intro s.
    apply (req_trans (real_opp (g s)) (real_opp (real_mult real_one (g s)))).
    + apply RealSetoid.real_eq_opp_compat.
      exact (req_sym (real_mult real_one (g s)) (g s) (req_mult_one_l (g s))).
    + exact (req_sym (real_mult (real_opp real_one) (g s))
               (real_opp (real_mult real_one (g s)))
               (req_opp_mult_r real_one (g s))).
  - apply (req_trans _ (real_mult (real_opp real_one) (sumf g))).
    + apply ew_g2_sum_linear.
    + apply (req_trans (real_mult (real_opp real_one) (sumf g))
               (real_opp (real_mult real_one (sumf g)))).
      * exact (req_opp_mult_r real_one (sumf g)).
      * apply RealSetoid.real_eq_opp_compat. exact (req_mult_one_l (sumf g)).
Defined.

(* ============ Load lemma: ew_pinsker_p2_load ============ *)
Lemma ew_pinsker_p2_load : forall (w f : SEg -> Real),
  (forall s : SEg, real_le real_zero (w s)) ->
  (forall s : SEg, real_le real_zero
     (real_mult (real_mult (w s) (f s)) (f s))) ->
  real_le real_zero
    (real_mult (sumf w)
       (sumf (fun s => real_mult (real_mult (w s) (f s)) (f s)))).
Proof.
  intros w f Hw Hpt.
  apply (le_trans real_zero
           (real_mult (sumf w) real_zero)
           (real_mult (sumf w)
              (sumf (fun s => real_mult (real_mult (w s) (f s)) (f s))))).
  - apply (le_id_r real_zero real_zero (real_mult (sumf w) real_zero)).
    + exact (req_sym (real_mult (sumf w) real_zero) real_zero
               (req_mult_zero_r (sumf w))).
    + apply le_refl.
  - exact (req_le_mult_compat_r (sumf w) real_zero
             (sumf (fun s => real_mult (real_mult (w s) (f s)) (f s)))
             (ew_g2_sum_nonneg w Hw) (ew_g2_sum_nonneg _ Hpt)).
Defined.

End EwGa2.

(* ---- Closing assumption audit (one line per theorem of this piece) ---- *)
Print Assumptions ew_qeqT_plus_r.
Print Assumptions ew_qeqT_mult_l.
Print Assumptions ew_qeqT_mult_r.
Print Assumptions ew_qprop_le_eq_r.
Print Assumptions ew_qprop_le_eq_l.
Print Assumptions ew_q_sq_nonnegT.
Print Assumptions ew_q_mul_nonnegT.
Print Assumptions ew_qle_eq_l.
Print Assumptions ew_q_sum_nonneg.
Print Assumptions ew_q_sqdev_id.
Print Assumptions ew_qle_eq_r.
Print Assumptions ew_q_cons_core.
Print Assumptions ew_q_engel.
Print Assumptions ew_q_engel_norm.
Print Assumptions ew_r_mul_nonneg.
Print Assumptions ew_r_mul_nonneg_b.
Print Assumptions ew_r_le_b_sub.
Print Assumptions ew_r_le_b_add2.
Print Assumptions ew_r_sqdev_step.
Print Assumptions ew_r_sqdev_id.
Print Assumptions ew_r_master.
Print Assumptions ew_r_engel_b.
Print Assumptions ew_g2_sum_zero.
Print Assumptions ew_g2_sum_nonneg.
Print Assumptions ew_g2_sum_opp.
Print Assumptions ew_pinsker_p2_load.
