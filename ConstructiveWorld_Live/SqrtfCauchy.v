(* ========================================================================= *)
(* Module   : SqrtfCauchy                                                    *)
(* Mission.  Cauchy completeness of the Newton residual sequence for the    *)
(*            functional square root: for a > 0 and start x > 0 the         *)
(*            residuals sfc_t n := half * (z_n - a/z_n) of the Newton       *)
(*            iterates satisfy the per-eps Cauchy criterion (main theorem  *)
(*            sfc_newton_cauchy, Bishop per-eps form; companions           *)
(*            sfc_pick_K, sfc_geom_tail_t).                                 *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, UpReqAlgebra, UpReqSqrtF;   *)
(*            Stdlib QArith/ZArith/Setoid/Morphisms/Arith/Lia.              *)
(* References. Statement faces verbatim from the same-named host module of *)
(*            the source tree modulo carrier completion: the setoid        *)
(*            interface is the zero-argument class RealInterfaceEnhanced   *)
(*            Setoid with global instance RealEnhancedReal (S07); the bare *)
(*            req/lt/le/abs/metric faces are instance projections          *)
(*            (slot-face precedent SqrtfCauchyDischarge).                  *)
(* Constructivity. Statements Set-carried on the concrete informative     *)
(*            carriers real_eq/real_lt/real_le (S02 sigT/Or shapes); the  *)
(*            erased class slot faces are rerouted to these carriers by   *)
(*            three Notation abbreviations at file head, so extraction    *)
(*            stays informative end to end. Conclusions sigT-over-nat,   *)
(*            extractable. The registered wall le zero (mult t t) (per-  *)
(*            real sign data on the Or encoding) stays as the honest      *)
(*            explicit premise Hsq of its consumers; discharged          *)
(*            concretely: metric = abs(a-b) definitionally,                *)
(*            abs_le_plus_eps by the Or split, 1 < 1+1, mixed lt/le        *)
(*            compat (real_lt_plus_compat_lt_le), and the Archimedean      *)
(*            geometric decay via real_arch + real_const algebra. Qed on  *)
(*            pure proof bridges only; data carriers transparent; zero    *)
(*            axioms, zero admits.                                         *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""              *)
(*            SqrtfCauchy.v (single shot, sandbox directory as workdir).    *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Arith.Arith Lia.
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
Require Import UpReqSqrtF.
Import RealInterfaceEnhancedMod.
Local Open Scope Q_scope.

(* Surgery note. The statement faces of this piece are spelled on the
   Set-carried S02 carriers: the zero-argument class slot faces (the
   mod-level req/lt/le abbreviations) extract as erased logical types,
   so every statement face reads the concrete informative carrier
   (real_eq/real_lt/real_le) that the global instance fields are
   literally made of. The slot-face tokens are rerouted by the three
   abbreviations below; proof bodies stay byte-identical and typecheck
   by the definitional unfolding of the instance fields. *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

Section SqrtfCauchy.

Notation R := Real.

Let zero := @zero RealEnhancedReal.
Let one := @one RealEnhancedReal.
Let plus := @plus RealEnhancedReal.
Let mult := @mult RealEnhancedReal.
Let opp := @opp RealEnhancedReal.
Let inv_pos := @inv_pos RealEnhancedReal.

Definition sfc_two : R := plus one one.
Definition sfc_half : R := inv_pos sfc_two req_two_pos.


(* ===== interface slot discharges on the Real carrier ===== *)

Lemma sfc_metric_abs : forall a b : R, req (metric a b) (abs (req_minus a b)).
Proof.
  intros a b. exact (real_eq_refl (real_metric a b)).
Qed.

Lemma sfc_abs_le_plus_eps_real :
  forall t : Real, real_le real_zero t ->
  forall eps : Real, real_lt real_zero eps ->
  real_le (real_abs t) (real_plus t eps).
Proof.
  intros t Hle eps Heps.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heq].
  - assert (Habs : real_eq (real_abs t) t)
      by exact (real_abs_pos_req t Hlt).
    assert (Htz : real_lt (real_plus t real_zero) (real_plus t eps))
      by exact (real_lt_plus_translate t real_zero eps Heps).
    assert (Hte : real_lt t (real_plus t eps))
      by exact (lt_id_l t (real_plus t real_zero) (real_plus t eps)
                  (real_eq_sym (real_plus t real_zero) t (real_plus_zero t))
                  Htz).
    assert (Habslt : real_lt (real_abs t) (real_plus t eps))
      by exact (lt_id_l (real_abs t) t (real_plus t eps) Habs Hte).
    apply (lt_le_iff (real_abs t) (real_plus t eps)).
    left. exact Habslt.
  - assert (Hsym : real_eq t real_zero)
      by exact (real_eq_sym real_zero t Heq).
    assert (Habs0 : real_eq (real_abs t) real_zero)
      by exact (real_eq_trans (real_abs t) (real_abs real_zero) real_zero
                  (req_abs_compat t real_zero Hsym)
                  real_abs_zero_req).
    assert (Hpt : real_eq (real_plus t eps) (real_plus real_zero eps))
      by exact (req_plus_compat t real_zero eps eps Hsym (real_eq_refl eps)).
    assert (Hpt2 : real_eq (real_plus t eps) eps)
      by exact (real_eq_trans (real_plus t eps)
                  (real_plus real_zero eps) eps Hpt
                  (real_eq_trans (real_plus real_zero eps)
                     (real_plus eps real_zero) eps
                     (real_plus_comm real_zero eps) (real_plus_zero eps))).
    assert (Hlt1 : real_lt real_zero (real_plus t eps))
      by exact (lt_id_r real_zero eps (real_plus t eps)
                  (real_eq_sym (real_plus t eps) eps Hpt2) Heps).
    assert (Habslt : real_lt (real_abs t) (real_plus t eps))
      by exact (lt_id_l (real_abs t) real_zero (real_plus t eps) Habs0 Hlt1).
    apply (lt_le_iff (real_abs t) (real_plus t eps)).
    left. exact Habslt.
Qed.

Lemma sfc_abs_le_plus_eps :
  forall t : R, le zero t -> forall eps : R, lt zero eps -> le (abs t) (plus t eps).
Proof. exact sfc_abs_le_plus_eps_real. Qed.

Lemma sfc_lt_one_two_slot : lt one sfc_two.
Proof.
  exact (lt_id_l real_one (real_plus real_one real_zero) (real_plus real_one real_one)
           (real_eq_sym (real_plus real_one real_zero) real_one (real_plus_zero real_one))
           (real_lt_plus_translate real_one real_zero real_one real_lt_zero_one)).
Qed.

Lemma sfc_lt_plus_compat_lt_le :
  forall a b c d : R, lt a b -> le c d -> lt (plus a c) (plus b d).
Proof. exact real_lt_plus_compat_lt_le. Qed.


(* ===== section-zero helpers (statement faces verbatim) ===== *)

Fixpoint sfc_pow_half (k : nat) : R :=
  match k with
  | Datatypes.O => one
  | Datatypes.S k' => mult (sfc_pow_half k') sfc_half
  end.







Lemma sfc_two_pos : lt zero sfc_two.
Proof. exact req_two_pos. Qed.

Lemma sfc_half_pos : lt zero sfc_half.
Proof. exact (inv_pos_pos sfc_two req_two_pos). Qed.

Lemma sfc_lt_le : forall a b : R, lt a b -> le a b.
Proof.
  intros a b H. exact (lt_le_iff a b (inl H)).
Qed.

Lemma sfc_le_of_req : forall u v : R, req u v -> le u v.
Proof.
  intros u v H.
  exact (req_le_compat v u v v (req_sym u v H) (req_refl v) (le_refl v)).
Qed.

Lemma sfc_le_plus_r : forall u v : R, le zero v -> le u (plus u v).
Proof.
  intros u v H.
  exact (req_le_compat (plus u zero) u (plus u v) (plus u v)
                       (plus_zero u) (req_refl (plus u v))
                       (le_plus_compat u u zero v (le_refl u) H)).
Qed.

Lemma sfc_le_mult_l : forall c a b : R, lt zero c -> le a b ->
  le (mult c a) (mult c b).
Proof.
  intros c a b Hc H.
  exact (req_le_compat (mult a c) (mult c a) (mult b c) (mult c b)
                       (mult_comm a c) (mult_comm b c) (le_mult_compat a b c Hc H)).
Qed.

Lemma sfc_lt_zero_two : lt zero sfc_two.
Proof.
  exact req_two_pos.
Qed.

Lemma sfc_lt_one_two : lt one sfc_two.
Proof. exact sfc_lt_one_two_slot. Qed.

Lemma sfc_inv_one : req (inv_pos one one_pos) one.
Proof.
  apply (req_trans (inv_pos one one_pos)
                   (mult one (inv_pos one one_pos))
                   one).
  - exact (req_sym (mult one (inv_pos one one_pos))
                   (inv_pos one one_pos) (req_mult_one_l (inv_pos one one_pos))).
  - exact (inv_pos_correct one one_pos).
Qed.

Lemma sfc_half_le_one : le sfc_half one.
Proof.
  apply (req_le_compat sfc_half sfc_half (inv_pos one one_pos) one
           (req_refl sfc_half) (sfc_inv_one)).
  exact (inv_pos_le_compat one sfc_two one_pos req_two_pos
           (sfc_lt_le one sfc_two sfc_lt_one_two)).
Qed.

Definition sfc_qrt : R := mult sfc_half sfc_half.

Lemma sfc_qrt_pos : lt zero sfc_qrt.
Proof. exact (mult_positive sfc_half sfc_half sfc_half_pos sfc_half_pos). Qed.

Lemma sfc_qrt_lt_half : lt sfc_qrt sfc_half.
Proof.
  apply (req_lt_compat sfc_qrt sfc_qrt (mult one sfc_half) sfc_half
           (req_refl sfc_qrt) (req_mult_one_l sfc_half)).
  exact (lt_mult_compat sfc_half one sfc_half sfc_half_pos
           (req_lt_compat (mult one sfc_half) sfc_half
                          (mult sfc_two sfc_half) one
                          (req_mult_one_l sfc_half)
                          (inv_pos_correct sfc_two req_two_pos)
                          (lt_mult_compat one sfc_two sfc_half sfc_half_pos
                             sfc_lt_one_two))).
Qed.

Lemma sfc_two_half_mult : forall X : R, req (mult sfc_two (mult sfc_half X)) X.
Proof.
  intro X.
  apply (req_trans (mult sfc_two (mult sfc_half X))
                   (mult (mult sfc_two sfc_half) X)
                   X).
  - exact (mult_assoc sfc_two sfc_half X).
  - apply (req_trans (mult (mult sfc_two sfc_half) X)
                     (mult one X)
                     X).
    + exact (req_mult_compat (mult sfc_two sfc_half) one X X
               (req_trans (mult sfc_two sfc_half) (mult sfc_half sfc_two) one
                          (mult_comm sfc_two sfc_half)
                          (req_trans (mult sfc_half sfc_two)
                                     (mult sfc_two sfc_half) one
                                     (mult_comm sfc_half sfc_two)
                                     (inv_pos_correct sfc_two req_two_pos)))
               (req_refl X)).
    + exact (req_mult_one_l X).
Qed.

Lemma sfc_half_tail : forall X : R, req (mult sfc_half (plus X X)) X.
Proof.
  intro X.
  exact (req_trans (mult sfc_half (plus X X))
                   (mult nsq_half (plus X X)) X
                   (req_mult_compat sfc_half nsq_half (plus X X) (plus X X)
                      (inv_pos_ext sfc_two nsq_two req_two_pos nsq_two_pos
                         (req_refl (plus one one)))
                      (req_refl (plus X X)))
                   (nsq_tail X)).
Qed.

Fixpoint sfc_sumf (f : nat -> R) (n : nat) : R :=
  match n with
  | Datatypes.O => zero
  | Datatypes.S m => plus (sfc_sumf f m) (f m)
  end.

Lemma sfc_sumf_nonneg : forall (f : nat -> R),
  (forall j : nat, le zero (f j)) ->
  forall n : nat, le zero (sfc_sumf f n).
Proof.
  intros f Hf n. induction n as [| n IH].
  - exact (le_refl zero).
  - exact (req_le_compat (plus zero zero) zero
                         (sfc_sumf f (Datatypes.S n)) (sfc_sumf f (Datatypes.S n))
                         (plus_zero zero) (req_refl (sfc_sumf f (Datatypes.S n)))
                         (le_plus_compat zero (sfc_sumf f n) zero (f n)
                            IH (Hf n))).
Qed.

Lemma sfc_sumf_nonneg_le_two : forall (f : nat -> R),
  (forall j : nat, le zero (f j)) ->
  forall X : nat, le zero (mult sfc_two (f X)).
Proof.
  intros f Hnn X.
  exact (req_le_compat (mult zero (f X)) zero
                       (mult sfc_two (f X)) (mult sfc_two (f X))
                       (req_trans (mult zero (f X)) (mult (f X) zero) zero (mult_comm zero (f X)) (mult_zero (f X)))
                       (req_refl (mult sfc_two (f X)))
                       (le_mult_compat_weak zero sfc_two (f X) (Hnn X)
                          (sfc_lt_le zero sfc_two sfc_lt_zero_two))).
Qed.

Lemma sfc_geom_inv : forall (f : nat -> R),
  (forall j : nat, le zero (f j)) ->
  (forall j : nat, le (f (Datatypes.S j)) (mult sfc_half (f j))) ->
  forall J : nat,
    le (plus (sfc_sumf f (Datatypes.S J)) (mult sfc_two (f (Datatypes.S J))))
       (mult sfc_two (f Datatypes.O)).
Proof.
  intros f Hnn Hdec J. induction J as [| J IH].
  - 
    apply (le_trans (plus (sfc_sumf f (Datatypes.S Datatypes.O))
                          (mult sfc_two (f (Datatypes.S Datatypes.O))))
                    (plus (f Datatypes.O) (mult sfc_two (mult sfc_half (f Datatypes.O))))
                    (mult sfc_two (f Datatypes.O))).
    + exact (le_plus_compat
                (sfc_sumf f (Datatypes.S Datatypes.O)) (f Datatypes.O)
                (mult sfc_two (f (Datatypes.S Datatypes.O)))
                (mult sfc_two (mult sfc_half (f Datatypes.O)))
                (sfc_le_of_req (sfc_sumf f (Datatypes.S Datatypes.O)) (f Datatypes.O)
                   (req_plus_zero_l (f Datatypes.O)))
                (sfc_le_mult_l sfc_two (f (Datatypes.S Datatypes.O))
                   (mult sfc_half (f Datatypes.O))
                   sfc_lt_zero_two (Hdec Datatypes.O))).
    + exact (sfc_le_of_req (plus (f Datatypes.O)
                                 (mult sfc_two (mult sfc_half (f Datatypes.O))))
                           (mult sfc_two (f Datatypes.O))
                           (req_trans (plus (f Datatypes.O)
                                            (mult sfc_two (mult sfc_half (f Datatypes.O))))
                                      (plus (f Datatypes.O) (f Datatypes.O))
                                      (mult sfc_two (f Datatypes.O))
                                      (req_plus_compat (f Datatypes.O) (f Datatypes.O)
                                                       (mult sfc_two (mult sfc_half (f Datatypes.O)))
                                                       (f Datatypes.O)
                                                       (req_refl (f Datatypes.O))
                                                       (sfc_two_half_mult (f Datatypes.O)))
                                      (req_sym (mult (plus one one) (f Datatypes.O))
                                               (plus (f Datatypes.O) (f Datatypes.O))
                                               (req_two_mult (f Datatypes.O))))).
  - 

    apply (le_trans (plus (sfc_sumf f (Datatypes.S (Datatypes.S J)))
                          (mult sfc_two (f (Datatypes.S (Datatypes.S J)))))
                    (plus (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                          (mult sfc_two (mult sfc_half (f (Datatypes.S J)))))
                    (mult sfc_two (f Datatypes.O))).
    + exact (le_plus_compat
                (sfc_sumf f (Datatypes.S (Datatypes.S J)))
                (sfc_sumf f (Datatypes.S (Datatypes.S J)))
                (mult sfc_two (f (Datatypes.S (Datatypes.S J))))
                (mult sfc_two (mult sfc_half (f (Datatypes.S J))))
                (le_refl (sfc_sumf f (Datatypes.S (Datatypes.S J))))
                (sfc_le_mult_l sfc_two (f (Datatypes.S (Datatypes.S J)))
                   (mult sfc_half (f (Datatypes.S J)))
                   sfc_lt_zero_two (Hdec (Datatypes.S J)))).
    + apply (le_trans (plus (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                            (mult sfc_two (mult sfc_half (f (Datatypes.S J)))))
                      (plus (sfc_sumf f (Datatypes.S J))
                            (plus (f (Datatypes.S J)) (f (Datatypes.S J))))
                      (mult sfc_two (f Datatypes.O))).
      * exact (le_id_l
                  (plus (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                        (mult sfc_two (mult sfc_half (f (Datatypes.S J)))))
                  (plus (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                        (f (Datatypes.S J)))
                  (plus (sfc_sumf f (Datatypes.S J))
                        (plus (f (Datatypes.S J)) (f (Datatypes.S J))))
                  (req_plus_compat (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                                   (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                                   (mult sfc_two (mult sfc_half (f (Datatypes.S J))))
                                   (f (Datatypes.S J))
                                   (req_refl (plus (sfc_sumf f (Datatypes.S J))
                                                   (f (Datatypes.S J))))
                                   (sfc_two_half_mult (f (Datatypes.S J))))
                  (sfc_le_of_req
                     (plus (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                           (f (Datatypes.S J)))
                     (plus (sfc_sumf f (Datatypes.S J))
                           (plus (f (Datatypes.S J)) (f (Datatypes.S J))))
                     (req_sym (plus (sfc_sumf f (Datatypes.S J))
                                    (plus (f (Datatypes.S J)) (f (Datatypes.S J))))
                              (plus (plus (sfc_sumf f (Datatypes.S J)) (f (Datatypes.S J)))
                                    (f (Datatypes.S J)))
                              (plus_assoc (sfc_sumf f (Datatypes.S J))
                                          (f (Datatypes.S J))
                                          (f (Datatypes.S J)))))).
      * apply (le_trans (plus (sfc_sumf f (Datatypes.S J))
                              (plus (f (Datatypes.S J)) (f (Datatypes.S J))))
                        (plus (sfc_sumf f (Datatypes.S J))
                              (mult sfc_two (f (Datatypes.S J))))
                        (mult sfc_two (f Datatypes.O))).
        -- exact (sfc_le_of_req
                     (plus (sfc_sumf f (Datatypes.S J))
                           (plus (f (Datatypes.S J)) (f (Datatypes.S J))))
                     (plus (sfc_sumf f (Datatypes.S J))
                           (mult sfc_two (f (Datatypes.S J))))
                     (req_plus_compat (sfc_sumf f (Datatypes.S J))
                                      (sfc_sumf f (Datatypes.S J))
                                      (plus (f (Datatypes.S J)) (f (Datatypes.S J)))
                                      (mult sfc_two (f (Datatypes.S J)))
                                      (req_refl (sfc_sumf f (Datatypes.S J)))
                                      (req_sym (mult (plus one one) (f (Datatypes.S J)))
                                               (plus (f (Datatypes.S J)) (f (Datatypes.S J)))
                                               (req_two_mult (f (Datatypes.S J)))))).
        -- exact IH.
Qed.

Lemma sfc_geom_tail : forall (f : nat -> R),
  (forall j : nat, le zero (f j)) ->
  (forall j : nat, le (f (Datatypes.S j)) (mult sfc_half (f j))) ->
  forall J : nat,
    le (sfc_sumf f (Datatypes.S J)) (mult sfc_two (f Datatypes.O)).
Proof.
  intros f Hnn Hdec J.
  apply (le_trans (sfc_sumf f (Datatypes.S J))
                  (plus (sfc_sumf f (Datatypes.S J))
                        (mult sfc_two (f (Datatypes.S J))))
                  (mult sfc_two (f Datatypes.O))).
  - exact (sfc_le_plus_r (sfc_sumf f (Datatypes.S J))
                         (mult sfc_two (f (Datatypes.S J)))
                         (sfc_sumf_nonneg_le_two f Hnn (Datatypes.S J))).
  - exact (sfc_geom_inv f Hnn Hdec J).
Qed.

Lemma sfc_minus_chain : forall u v w : R,
  req (req_minus u w) (plus (req_minus u v) (req_minus v w)).
Proof.
  intros u v w.
  apply (req_trans (plus u (opp w))
                   (plus u (plus zero (opp w)))
                   (plus (plus u (opp v)) (plus v (opp w)))).
  - exact (req_plus_compat u u (opp w) (plus zero (opp w))
             (req_refl u)
             (req_sym (plus zero (opp w)) (opp w) (req_plus_zero_l (opp w)))).
  - apply (req_trans (plus u (plus zero (opp w)))
                     (plus u (plus (plus (opp v) v) (opp w)))
                     (plus (plus u (opp v)) (plus v (opp w)))).
    + exact (req_plus_compat u u (plus zero (opp w))
                             (plus (plus (opp v) v) (opp w))
                             (req_refl u)
                             (req_sym (plus (plus (opp v) v) (opp w))
                                      (plus zero (opp w))
                                      (req_plus_compat (plus (opp v) v) zero (opp w) (opp w)
                                                       (req_trans (plus (opp v) v)
                                                                  (plus v (opp v))
                                                                  zero
                                                                  (plus_comm (opp v) v)
                                                                  (plus_opp v))
                                                       (req_refl (opp w))))).
    + apply (req_trans (plus u (plus (plus (opp v) v) (opp w)))
                       (plus u (plus (opp v) (plus v (opp w))))
                       (plus (plus u (opp v)) (plus v (opp w)))).
      * exact (req_plus_compat u u
                  (plus (plus (opp v) v) (opp w))
                  (plus (opp v) (plus v (opp w)))
                  (req_refl u)
                  (req_sym (plus (opp v) (plus v (opp w)))
                           (plus (plus (opp v) v) (opp w))
                           (plus_assoc (opp v) v (opp w)))).
      * exact (plus_assoc u (opp v) (plus v (opp w))).
Qed.

Lemma sfc_le_zero_minus : forall u v : R, le u v -> le zero (req_minus v u).
Proof.
  intros u v H.
  exact (req_le_compat (plus u (opp u)) zero (plus v (opp u)) (req_minus v u)
                       (plus_opp u) (req_refl (req_minus v u))
                       (le_plus_compat u v (opp u) (opp u) H (le_refl (opp u)))).
Qed.

Lemma sfc_le_minus_compat : forall w u v : R, le u v ->
  le (req_minus w v) (req_minus w u).
Proof.
  intros w u v H.
  exact (le_plus_compat w w (opp v) (opp u) (le_refl w) (opp_le_compat u v H)).
Qed.

Lemma sfc_req_minus_half : forall u : R,
  req (req_minus u (mult sfc_half u)) (mult sfc_half u).
Proof.
  intro u.
  apply (req_trans (plus u (opp (mult sfc_half u)))
                   (plus (mult sfc_half (plus u u)) (opp (mult sfc_half u)))
                   (mult sfc_half u)).
  - exact (req_plus_compat u (mult sfc_half (plus u u))
                           (opp (mult sfc_half u)) (opp (mult sfc_half u))
                           (req_sym (mult sfc_half (plus u u)) u (sfc_half_tail u))
                           (req_refl (opp (mult sfc_half u)))).
  - apply (req_trans (plus (mult sfc_half (plus u u)) (opp (mult sfc_half u)))
                     (plus (plus (mult sfc_half u) (mult sfc_half u))
                           (opp (mult sfc_half u)))
                     (mult sfc_half u)).
    + exact (req_plus_compat (mult sfc_half (plus u u))
                             (plus (mult sfc_half u) (mult sfc_half u))
                             (opp (mult sfc_half u)) (opp (mult sfc_half u))
                             (distrib sfc_half u u)
                             (req_refl (opp (mult sfc_half u)))).
    + apply (req_trans (plus (plus (mult sfc_half u) (mult sfc_half u))
                             (opp (mult sfc_half u)))
                       (plus (mult sfc_half u)
                             (plus (mult sfc_half u) (opp (mult sfc_half u))))
                       (mult sfc_half u)).
      * exact (req_sym (plus (mult sfc_half u)
                             (plus (mult sfc_half u) (opp (mult sfc_half u))))
                       (plus (plus (mult sfc_half u) (mult sfc_half u))
                             (opp (mult sfc_half u)))
                       (plus_assoc (mult sfc_half u) (mult sfc_half u)
                                   (opp (mult sfc_half u)))).
      * apply (req_trans (plus (mult sfc_half u)
                               (plus (mult sfc_half u) (opp (mult sfc_half u))))
                         (plus (mult sfc_half u) zero)
                         (mult sfc_half u)).
        -- exact (req_plus_compat (mult sfc_half u) (mult sfc_half u)
                                  (plus (mult sfc_half u) (opp (mult sfc_half u)))
                                  zero
                                  (req_refl (mult sfc_half u))
                                  (plus_opp (mult sfc_half u))).
        -- exact (plus_zero (mult sfc_half u)).
Qed.

Local Open Scope Q_scope.
(* ===== Archimedean geometric decay, discharged concretely =====
   Route: real_arch bounds every Real by a constant; the constant face is
   transported to the geometric two-power family by the exact pointwise
   real_const algebra, and the halving family inverts it by the exact
   inv_pos_correct face. No approximation bookkeeping anywhere. *)

Fixpoint zpow2 (k : nat) : Z :=
  match k with
  | Datatypes.O => 1%Z
  | Datatypes.S k' => (zpow2 k' * 2)%Z
  end.

Fixpoint sfc_pow_two (k : nat) : R :=
  match k with
  | Datatypes.O => one
  | Datatypes.S k' => mult (sfc_pow_two k') sfc_two
  end.

Lemma sfc_pow_half_pos : forall k : nat, lt zero (sfc_pow_half k).
Proof.
  induction k as [| k IH].
  - exact one_pos.
  - exact (mult_positive (sfc_pow_half k) sfc_half IH sfc_half_pos).
Qed.

Lemma qabs_zero_eq : Qabs 0%Q == 0%Q.
Proof.
  exact (Qeq_trans (Qabs 0%Q) (- 0)%Q 0%Q
           (Qabs_neg 0%Q (Qle_refl 0%Q)) (Qeq_refl 0%Q)).
Qed.

Lemma qabs_self_zero : forall z : Q, Qabs (z - z) == 0%Q.
Proof.
  intro z.
  apply (Qeq_trans _ (Qabs 0%Q) _).
  - apply Qabs_wd. ring.
  - exact qabs_zero_eq.
Qed.

Lemma pointwise_abs_zero : forall (u v : Q) (eps : Q),
  QltT 0 eps -> Qeq u v -> QltT (Qabs (u - v)) eps.
Proof.
  intros u v eps Heps Huv.
  assert (Hz : Qabs (u - v) == 0%Q).
  { apply (Qeq_trans _ (Qabs (v - v)) _).
    - apply Qabs_wd. exact (Qminus_comp u v Huv v v (Qeq_refl v)).
    - exact (qabs_self_zero v). }
  exact (qltT_eq_compat_l 0%Q (Qabs (u - v)) eps
           (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hz)) Heps).
Qed.

Lemma real_one_const : real_eq real_one (real_const (1#1)%Q).
Proof.
  intros eps Heps. exists (Datatypes.O). intros m _.
  change (projT1 real_one m) with (1%Q).
  exact (pointwise_abs_zero (1%Q) (projT1 (real_const (1#1)%Q) m) eps Heps
           (Qeq_sym (projT1 (real_const (1#1)%Q) m) (1#1)%Q
              (qeqT_imp_qeq _ _ (real_const_proj (1#1)%Q m)))).
Qed.

Lemma real_const_ext : forall c d : Q, QeqT c d -> real_eq (real_const c) (real_const d).
Proof.
  intros c d Hcd eps Heps. exists (Datatypes.O). intros m _.
  change (projT1 (real_const c) m) with c.
  exact (pointwise_abs_zero c (projT1 (real_const d) m) eps Heps
           (Qeq_trans c d (projT1 (real_const d) m) (qeqT_imp_qeq c d Hcd)
              (Qeq_sym (projT1 (real_const d) m) d
                 (qeqT_imp_qeq _ _ (real_const_proj d m))))).
Qed.

Lemma real_const_mult_compat : forall a b : Q,
  real_eq (real_mult (real_const a) (real_const b)) (real_const (a * b)%Q).
Proof.
  intros a b eps Heps. exists (Datatypes.O). intros m _.
  change (projT1 (real_const (a * b)%Q) m) with (a * b)%Q.
  exact (pointwise_abs_zero
           (projT1 (real_mult (real_const a) (real_const b)) m) ((a * b)%Q) eps Heps
           (Qeq_trans (projT1 (real_mult (real_const a) (real_const b)) m)
                      ((projT1 (real_const a) m) * (projT1 (real_const b) m))%Q
                      ((a * b)%Q)
                      (qeqT_imp_qeq _ _ (real_mult_proj (real_const a) (real_const b) m))
                      (Qmult_comp (projT1 (real_const a) m) a
                                  (qeqT_imp_qeq _ _ (real_const_proj a m))
                                  (projT1 (real_const b) m) b
                                  (qeqT_imp_qeq _ _ (real_const_proj b m))))).
Qed.

Lemma real_const_plus_compat : forall a b : Q,
  real_eq (real_plus (real_const a) (real_const b)) (real_const (a + b)%Q).
Proof.
  intros a b eps Heps. exists (Datatypes.O). intros m _.
  change (projT1 (real_const (a + b)%Q) m) with ((a + b)%Q).
  exact (pointwise_abs_zero
           (projT1 (real_plus (real_const a) (real_const b)) m) ((a + b)%Q) eps Heps
           (Qeq_trans (projT1 (real_plus (real_const a) (real_const b)) m)
                      ((projT1 (real_const a) m) + (projT1 (real_const b) m))%Q
                      ((a + b)%Q)
                      (qeqT_imp_qeq _ _ (real_plus_proj (real_const a) (real_const b) m))
                      (Qplus_comp (projT1 (real_const a) m) a
                                  (qeqT_imp_qeq _ _ (real_const_proj a m))
                                  (projT1 (real_const b) m) b
                                  (qeqT_imp_qeq _ _ (real_const_proj b m))))).
Qed.

Lemma sfc_two_const : real_eq sfc_two (real_const (2#1)%Q).
Proof.
  exact (real_eq_trans (plus one one)
           (real_plus (real_const (1#1)%Q) (real_const (1#1)%Q))
           (real_const (2#1)%Q)
           (req_plus_compat one (real_const (1#1)%Q) one (real_const (1#1)%Q)
              real_one_const real_one_const)
           (real_const_plus_compat (1#1)%Q (1#1)%Q)).
Qed.

Lemma sfc_pow_two_const :
  forall k : nat, real_eq (sfc_pow_two k) (real_const ((zpow2 k)#1)%Q).
Proof.
  induction k as [| k IH].
  - exact real_one_const.
  - replace (zpow2 (Datatypes.S k)) with ((zpow2 k) * 2)%Z by reflexivity.
    exact (real_eq_trans (mult (sfc_pow_two k) sfc_two)
             (real_mult (real_const ((zpow2 k)#1)%Q) (real_const (2#1)%Q))
             (real_const ((zpow2 k * 2)#1)%Q)
             (req_mult_compat (sfc_pow_two k) (real_const ((zpow2 k)#1)%Q)
                sfc_two (real_const (2#1)%Q) IH sfc_two_const)
             (real_const_mult_compat ((zpow2 k)#1)%Q (2#1)%Q)).
Qed.

Lemma sfc_pow_split : forall k : nat, req (mult (sfc_pow_half k) (sfc_pow_two k)) one.
Proof.
  induction k as [| k IH].
  - exact (req_mult_one_l one).
  - change (sfc_pow_half (Datatypes.S k)) with (mult (sfc_pow_half k) sfc_half).
    change (sfc_pow_two (Datatypes.S k)) with (mult (sfc_pow_two k) sfc_two).
    assert (A1 : req (mult (mult (sfc_pow_half k) sfc_half)
                           (mult (sfc_pow_two k) sfc_two))
                     (mult (mult (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k))
                           sfc_two)).
    { exact (mult_assoc (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k) sfc_two). }
    assert (B1 : req (mult (mult (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k))
                           sfc_two)
                     (mult (mult (sfc_pow_half k)
                                 (mult sfc_half (sfc_pow_two k)))
                           sfc_two)).
    { exact (req_mult_compat
                (mult (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k))
                (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k)))
                sfc_two sfc_two
                (req_sym (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k)))
                         (mult (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k))
                         (mult_assoc (sfc_pow_half k) sfc_half (sfc_pow_two k)))
                (req_refl sfc_two)). }
    assert (B2 : req (mult (mult (sfc_pow_half k)
                                 (mult sfc_half (sfc_pow_two k)))
                           sfc_two)
                     (mult sfc_half sfc_two)).
    { assert (C1 : req (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k)))
                       (mult (sfc_pow_half k) (mult (sfc_pow_two k) sfc_half))).
      { exact (req_mult_compat (sfc_pow_half k) (sfc_pow_half k)
                 (mult sfc_half (sfc_pow_two k)) (mult (sfc_pow_two k) sfc_half)
                 (req_refl (sfc_pow_half k)) (mult_comm sfc_half (sfc_pow_two k))). }
      assert (C2 : req (mult (sfc_pow_half k) (mult (sfc_pow_two k) sfc_half))
                       (mult (mult (sfc_pow_half k) (sfc_pow_two k)) sfc_half)).
      { exact (mult_assoc (sfc_pow_half k) (sfc_pow_two k) sfc_half). }
      assert (C3 : req (mult (mult (sfc_pow_half k) (sfc_pow_two k)) sfc_half)
                       (mult one sfc_half)).
      { exact (req_mult_compat (mult (sfc_pow_half k) (sfc_pow_two k)) one
                  sfc_half sfc_half IH (req_refl sfc_half)). }
      assert (C4 : req (mult one sfc_half) sfc_half).
      { exact (req_mult_one_l sfc_half). }
      exact (req_mult_compat
                (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k)))
                sfc_half sfc_two sfc_two
                (req_trans (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k)))
                           (mult (sfc_pow_half k) (mult (sfc_pow_two k) sfc_half))
                           sfc_half C1
                           (req_trans (mult (sfc_pow_half k) (mult (sfc_pow_two k) sfc_half))
                                      (mult (mult (sfc_pow_half k) (sfc_pow_two k)) sfc_half)
                                      sfc_half C2
                                      (req_trans (mult (mult (sfc_pow_half k) (sfc_pow_two k)) sfc_half)
                                                 (mult one sfc_half) sfc_half C3 C4)))
                (req_refl sfc_two)). }
    exact (req_trans
             (mult (mult (sfc_pow_half k) sfc_half) (mult (sfc_pow_two k) sfc_two))
             (mult (mult (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k)) sfc_two)
             one A1
             (req_trans
                (mult (mult (mult (sfc_pow_half k) sfc_half) (sfc_pow_two k)) sfc_two)
                (mult (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k))) sfc_two)
                one B1
                (req_trans
                   (mult (mult (sfc_pow_half k) (mult sfc_half (sfc_pow_two k))) sfc_two)
                   (mult sfc_half sfc_two)
                   one B2
                   (req_trans (mult sfc_half sfc_two) (mult sfc_two sfc_half) one
                      (mult_comm sfc_half sfc_two)
                      (inv_pos_correct sfc_two req_two_pos))))).
Qed.

Lemma zpow2_pos : forall k : nat, (1 <= zpow2 k)%Z.
Proof.
  induction k as [| k IH].
  - simpl. lia.
  - simpl. lia.
Qed.

Lemma zpow2_gt_self : forall k : nat, (1 <= k)%nat -> Z.lt (Z.of_nat k) (zpow2 k).
Proof.
  induction k as [| k IH]; intros Hk.
  - lia.
  - replace (Z.of_nat (Datatypes.S k)) with (Z.succ (Z.of_nat k)) by lia.
    replace (zpow2 (Datatypes.S k)) with ((zpow2 k) * 2)%Z by reflexivity.
    destruct k as [| k'].
    + simpl. lia.
    + assert (H1 : (1 <= (Datatypes.S k'))%nat) by lia.
      assert (Hlt := IH H1).
      assert (Hpos := zpow2_pos (Datatypes.S k')).
      lia.
Qed.

Lemma qlt_nat_zpow2 :
  forall k : nat, (1 <= k)%nat -> QltT (Z.of_nat k # 1) ((zpow2 k)#1)%Q.
Proof.
  intros k Hk. apply Qlt_to_QltT. unfold Qlt.
  change (Qnum (Z.of_nat k # 1)) with (Z.of_nat k).
  change (Qden (Z.of_nat k # 1)) with 1%positive.
  change (Qnum ((zpow2 k)#1)%Q) with (zpow2 k).
  change (Qden ((zpow2 k)#1)%Q) with 1%positive.
  apply Z.ltb_lt.
  assert (Hgt := zpow2_gt_self k Hk). lia.
Qed.

Lemma sfc_arch_decay : forall (c eps : R), le zero c -> lt zero eps ->
  sigT (fun k : nat => lt (mult c (sfc_pow_half k)) eps).
Proof.
  intros c eps Hc Heps.
  destruct (real_arch (mult c (inv_pos eps Heps))) as [n [Hn2 Harch]].
  assert (Hge : (1 <= n)%nat).
  { assert (Hle := NatLe_drop 2 n Hn2). lia. }
  assert (Hm1 : lt (mult (mult c (inv_pos eps Heps)) eps)
                   (mult (real_const (Z.of_nat n # 1)) eps)).
  { exact (lt_mult_compat (mult c (inv_pos eps Heps))
             (real_const (Z.of_nat n # 1)) eps Heps Harch). }
  assert (Ei1 : req (mult (inv_pos eps Heps) eps) one).
  { exact (req_trans (mult (inv_pos eps Heps) eps)
                     (mult eps (inv_pos eps Heps)) one
                     (mult_comm (inv_pos eps Heps) eps)
                     (inv_pos_correct eps Heps)). }
  assert (E1 : req (mult (mult c (inv_pos eps Heps)) eps) c).
  { exact (req_trans (mult (mult c (inv_pos eps Heps)) eps)
                     (mult c (mult (inv_pos eps Heps) eps)) c
                     (req_sym (mult c (mult (inv_pos eps Heps) eps))
                              (mult (mult c (inv_pos eps Heps)) eps)
                              (mult_assoc c (inv_pos eps Heps) eps))
                     (req_trans (mult c (mult (inv_pos eps Heps) eps))
                                (mult c one) c
                                (req_mult_compat c c (mult (inv_pos eps Heps) eps) one
                                   (req_refl c) Ei1)
                                (mult_one c))). }
  assert (H2 : lt c (mult (real_const (Z.of_nat n # 1)) eps)).
  { exact (req_lt_compat (mult (mult c (inv_pos eps Heps)) eps) c
             (mult (real_const (Z.of_nat n # 1)) eps)
             (mult (real_const (Z.of_nat n # 1)) eps)
             E1 (req_refl (mult (real_const (Z.of_nat n # 1)) eps)) Hm1). }
  assert (Hph : lt zero (sfc_pow_half n)) by exact (sfc_pow_half_pos n).
  assert (Hle1 : le (real_const (Z.of_nat n # 1)) (sfc_pow_two n)).
  { apply (lt_le_iff _ _). left.
    exact (lt_id_r (real_const (Z.of_nat n # 1)) (real_const ((zpow2 n)#1)%Q)
             (sfc_pow_two n)
             (req_sym (sfc_pow_two n) (real_const ((zpow2 n)#1)%Q)
                (sfc_pow_two_const n))
             (real_const_lt (Z.of_nat n # 1) ((zpow2 n)#1)%Q (qlt_nat_zpow2 n Hge))). }
  assert (Hle2 : le (mult (real_const (Z.of_nat n # 1)) eps) (mult eps (sfc_pow_two n))).
  { apply (le_trans (mult (real_const (Z.of_nat n # 1)) eps)
                    (mult (sfc_pow_two n) eps)
                    (mult eps (sfc_pow_two n))).
    - exact (le_mult_compat (real_const (Z.of_nat n # 1)) (sfc_pow_two n) eps Heps Hle1).
    - exact (sfc_le_of_req (mult (sfc_pow_two n) eps) (mult eps (sfc_pow_two n))
               (mult_comm (sfc_pow_two n) eps)). }
  assert (H2b : lt c (mult eps (sfc_pow_two n))).
  { exact (lt_le_trans c (mult (real_const (Z.of_nat n # 1)) eps)
             (mult eps (sfc_pow_two n)) H2 Hle2). }
  assert (H3 : lt (mult c (sfc_pow_half n))
                  (mult (mult eps (sfc_pow_two n)) (sfc_pow_half n))).
  { exact (lt_mult_compat c (mult eps (sfc_pow_two n)) (sfc_pow_half n) Hph H2b). }
  assert (Ep1 : req (mult (sfc_pow_two n) (sfc_pow_half n)) one).
  { exact (req_trans (mult (sfc_pow_two n) (sfc_pow_half n))
                     (mult (sfc_pow_half n) (sfc_pow_two n)) one
                     (mult_comm (sfc_pow_two n) (sfc_pow_half n))
                     (sfc_pow_split n)). }
  assert (E2 : req (mult (mult eps (sfc_pow_two n)) (sfc_pow_half n)) eps).
  { exact (req_trans (mult (mult eps (sfc_pow_two n)) (sfc_pow_half n))
                     (mult eps (mult (sfc_pow_two n) (sfc_pow_half n))) eps
                     (req_sym (mult eps (mult (sfc_pow_two n) (sfc_pow_half n)))
                              (mult (mult eps (sfc_pow_two n)) (sfc_pow_half n))
                              (mult_assoc eps (sfc_pow_two n) (sfc_pow_half n)))
                     (req_trans (mult eps (mult (sfc_pow_two n) (sfc_pow_half n)))
                                (mult eps one) eps
                                (req_mult_compat eps eps
                                   (mult (sfc_pow_two n) (sfc_pow_half n)) one
                                   (req_refl eps) Ep1)
                                (mult_one eps))). }
  exists n.
  exact (req_lt_compat (mult c (sfc_pow_half n)) (mult c (sfc_pow_half n))
           (mult (mult eps (sfc_pow_two n)) (sfc_pow_half n)) eps
           (req_refl (mult c (sfc_pow_half n))) E2 H3).
Qed.

Close Scope Q_scope.


(* ===== residual chain: explicit a/Ha/x/Hx carriers ===== *)

Definition sfc_t (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (n : nat) : R :=
  sqrtf_slack a (sqrtf_newton a Ha x Hx n) Ha (sqrtf_newton_pos a Ha x Hx n).




Lemma sfc_step_eq : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  req (plus (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n))
      (sqrtf_newton a Ha x Hx n).
Proof. intros a Ha x Hx.
  intro n.
  apply (req_trans (plus (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n))
                   (plus (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                            (sqrtf_newton_pos a Ha x Hx n))
                         (sqrtf_slack a (sqrtf_newton a Ha x Hx n) Ha
                            (sqrtf_newton_pos a Ha x Hx n)))
                   (sqrtf_newton a Ha x Hx n)).
  - exact (req_plus_compat (sqrtf_newton a Ha x Hx (Datatypes.S n))
                           (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                              (sqrtf_newton_pos a Ha x Hx n))
                           (sfc_t a Ha x Hx  n)
                           (sqrtf_slack a (sqrtf_newton a Ha x Hx n) Ha
                              (sqrtf_newton_pos a Ha x Hx n))
                           (sqrtf_newton_succ a Ha x Hx n)
                           (req_refl (sfc_t a Ha x Hx  n))).
  - exact (nsq_step_plus_slack a (sqrtf_newton a Ha x Hx n) Ha
             (sqrtf_newton_pos a Ha x Hx n)).
Qed.

Lemma sfc_step_minus : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  req (req_minus (sqrtf_newton a Ha x Hx n)
                 (sqrtf_newton a Ha x Hx (Datatypes.S n)))
      (sfc_t a Ha x Hx  n).
Proof. intros a Ha x Hx.
  intro n.
  apply (req_trans (req_minus (sqrtf_newton a Ha x Hx n)
                              (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                   (plus (plus (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n))
                         (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                   (sfc_t a Ha x Hx  n)).
  - exact (req_plus_compat (sqrtf_newton a Ha x Hx n)
                           (plus (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n))
                           (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                           (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                           (req_sym (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                          (sfc_t a Ha x Hx  n))
                                    (sqrtf_newton a Ha x Hx n)
                                    (sfc_step_eq a Ha x Hx  n))
                           (req_refl (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))).
  - apply (req_trans (plus (plus (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n))
                           (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                     (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                           (plus (sfc_t a Ha x Hx  n)
                                 (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))))
                     (sfc_t a Ha x Hx  n)).
    + exact (req_sym (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                           (plus (sfc_t a Ha x Hx  n) (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))))
                     (plus (plus (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n))
                           (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                     (plus_assoc (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sfc_t a Ha x Hx  n)
                                 (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))).
    + apply (req_trans (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                             (plus (sfc_t a Ha x Hx  n) (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))))
                       (plus (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                   (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                             (sfc_t a Ha x Hx  n))
                       (sfc_t a Ha x Hx  n)).
      * exact (req_trans (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                               (plus (sfc_t a Ha x Hx  n) (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))))
                         (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                               (plus (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))) (sfc_t a Ha x Hx  n)))
                         (plus (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                     (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                               (sfc_t a Ha x Hx  n))
                         (req_plus_compat (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                          (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                          (plus (sfc_t a Ha x Hx  n) (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                          (plus (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))) (sfc_t a Ha x Hx  n))
                                          (req_refl (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                          (plus_comm (sfc_t a Ha x Hx  n) (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))))
                         (plus_assoc (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                     (opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                     (sfc_t a Ha x Hx  n))).
      * exact (req_trans (plus (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                     (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                               (sfc_t a Ha x Hx  n))
                         (plus zero (sfc_t a Ha x Hx  n))
                         (sfc_t a Ha x Hx  n)
                         (req_plus_compat (plus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                (opp (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                          zero
                                          (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n)
                                          (plus_opp (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                          (req_refl (sfc_t a Ha x Hx  n)))
                         (req_plus_zero_l (sfc_t a Ha x Hx  n))).
Qed.

Lemma sfc_z_ge_half : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  le (mult sfc_half (sqrtf_newton a Ha x Hx n))
     (sqrtf_newton a Ha x Hx (Datatypes.S n)).
Proof. intros a Ha x Hx.
  intro n.
  apply (req_le_compat (mult sfc_half (sqrtf_newton a Ha x Hx n))
                       (mult sfc_half (sqrtf_newton a Ha x Hx n))
                       (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                          (sqrtf_newton_pos a Ha x Hx n))
                       (sqrtf_newton a Ha x Hx (Datatypes.S n))
                       (req_refl (mult sfc_half (sqrtf_newton a Ha x Hx n)))
                       (req_sym (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                   (sqrtf_newton_pos a Ha x Hx n))
                                (sqrtf_newton_succ a Ha x Hx n))).
  exact (req_le_compat (mult sfc_half (sqrtf_newton a Ha x Hx n))
                       (mult sfc_half (sqrtf_newton a Ha x Hx n))
                       (mult sfc_half (plus (sqrtf_newton a Ha x Hx n)
                                            (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                             (sqrtf_newton_pos a Ha x Hx n)))))
                       (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                          (sqrtf_newton_pos a Ha x Hx n))
                       (req_refl (mult sfc_half (sqrtf_newton a Ha x Hx n)))
                       (req_trans (mult sfc_half (plus (sqrtf_newton a Ha x Hx n)
                                                       (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                                        (sqrtf_newton_pos a Ha x Hx n)))))
                                  (mult nsq_half (plus (sqrtf_newton a Ha x Hx n)
                                                       (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                                        (sqrtf_newton_pos a Ha x Hx n)))))
                                  (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                     (sqrtf_newton_pos a Ha x Hx n))
                                  (req_mult_compat sfc_half nsq_half
                                     (plus (sqrtf_newton a Ha x Hx n)
                                           (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                            (sqrtf_newton_pos a Ha x Hx n))))
                                     (plus (sqrtf_newton a Ha x Hx n)
                                           (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                            (sqrtf_newton_pos a Ha x Hx n))))
                                     (inv_pos_ext sfc_two nsq_two req_two_pos nsq_two_pos
                                        (req_refl (plus one one)))
                                     (req_refl (plus (sqrtf_newton a Ha x Hx n)
                                                     (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                                      (sqrtf_newton_pos a Ha x Hx n))))))
                                  (req_refl (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                               (sqrtf_newton_pos a Ha x Hx n))))
                       (sfc_le_mult_l sfc_half (sqrtf_newton a Ha x Hx n)
                          (plus (sqrtf_newton a Ha x Hx n)
                             (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                (sqrtf_newton_pos a Ha x Hx n))))
                          sfc_half_pos
                          (sfc_le_plus_r (sqrtf_newton a Ha x Hx n)
                             (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                (sqrtf_newton_pos a Ha x Hx n)))
                             (sfc_lt_le zero (mult a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                         (sqrtf_newton_pos a Ha x Hx n)))
                                (mult_positive a (inv_pos (sqrtf_newton a Ha x Hx n)
                                                          (sqrtf_newton_pos a Ha x Hx n))
                                   Ha (inv_pos_pos (sqrtf_newton a Ha x Hx n)
                                                   (sqrtf_newton_pos a Ha x Hx n))))))).
Qed.

Lemma sfc_two_z_ge : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  le (sqrtf_newton a Ha x Hx n)
     (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))).
Proof. intros a Ha x Hx.
  intro n.
  apply (req_le_compat (mult sfc_two (mult sfc_half (sqrtf_newton a Ha x Hx n)))
                       (sqrtf_newton a Ha x Hx n)
                       (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                       (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                       (sfc_two_half_mult (sqrtf_newton a Ha x Hx n))
                       (req_refl (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))).
  exact (sfc_le_mult_l sfc_two (mult sfc_half (sqrtf_newton a Ha x Hx n))
           (sqrtf_newton a Ha x Hx (Datatypes.S n))
           sfc_lt_zero_two (sfc_z_ge_half a Ha x Hx  n)).
Qed.

Lemma sfc_az_le : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall n : nat,
  le (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
     (sqrtf_newton a Ha x Hx (Datatypes.S n)).
Proof. intros a Ha x Hx Hsq.
  intro n.
  exact (sqrtf_inv_le_self a (sqrtf_newton a Ha x Hx (Datatypes.S n)) Ha
           (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))
           (sqrtf_iterate_sq_ge Hsq a Ha x Hx n)).
Qed.

Lemma sfc_t_nonneg : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall n : nat, le zero (sfc_t a Ha x Hx  (Datatypes.S n)).
Proof. intros a Ha x Hx Hsq.
  intro n.
  exact (req_le_compat
           (mult zero sfc_half) zero
           (mult (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                            (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                 sfc_half)
           (sfc_t a Ha x Hx  (Datatypes.S n))
           (req_trans (mult zero sfc_half) (mult sfc_half zero) zero
                      (mult_comm zero sfc_half) (mult_zero sfc_half))
           (req_trans (mult (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                       (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                  (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                            sfc_half)
                      (mult sfc_half (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                           (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))))
                      (sfc_t a Ha x Hx  (Datatypes.S n))
                      (mult_comm (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                            (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                                 sfc_half)
                      (req_trans (mult sfc_half (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                           (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))))
                                 (mult nsq_half (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                           (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))))
                                 (sfc_t a Ha x Hx  (Datatypes.S n))
                                 (req_mult_compat sfc_half nsq_half
                                                  (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                             (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                        (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                                                  (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                             (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                        (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                                                  (inv_pos_ext sfc_two nsq_two req_two_pos nsq_two_pos
                                                               (req_refl (plus one one)))
                                                  (req_refl (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                       (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                                  (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))))
                                 (req_refl (sfc_t a Ha x Hx  (Datatypes.S n)))))
           (le_mult_compat zero
              (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                         (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                    (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
              sfc_half
              sfc_half_pos
              (sfc_le_zero_minus
                 (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                 (sqrtf_newton a Ha x Hx (Datatypes.S n))
                 (sfc_az_le a Ha x Hx Hsq  n)))).
Qed.

Lemma sfc_t_le_half_z : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  le (sfc_t a Ha x Hx  (Datatypes.S n))
     (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))).
Proof. intros a Ha x Hx.
  intro n.
  apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S n))
                  (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                             (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                  (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))).
  - apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S n))
                    (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                               (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                    (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                               (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))))).
    + exact (req_le_compat (sfc_t a Ha x Hx  (Datatypes.S n))
                           (sfc_t a Ha x Hx  (Datatypes.S n))
                           (sfc_t a Ha x Hx  (Datatypes.S n))
                           (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                      (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                           (req_refl (sfc_t a Ha x Hx  (Datatypes.S n)))
                           (req_sym (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                               (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                                    (sfc_t a Ha x Hx  (Datatypes.S n))
                                    (sfc_step_minus a Ha x Hx  (Datatypes.S n)))
                           (le_refl (sfc_t a Ha x Hx  (Datatypes.S n)))).
    + exact (sfc_le_minus_compat (sqrtf_newton a Ha x Hx (Datatypes.S n))
                (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n)))
                (sfc_z_ge_half a Ha x Hx  (Datatypes.S n))).
  - exact (sfc_le_of_req (req_minus (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                    (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                         (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                         (sfc_req_minus_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))).
Qed.

Lemma sfc_slack_ext : forall (a : R) (Ha : lt zero a), forall (u v : R) (Hu : lt zero u) (Hv : lt zero v),
  req u v -> req (sqrtf_slack a u Ha Hu) (sqrtf_slack a v Ha Hv).
Proof. intros a Ha.
  intros u v Hu Hv H.
  apply (req_trans (sqrtf_slack a u Ha Hu)
                   (mult nsq_half (plus u (opp (mult a (inv_pos u Hu)))))
                   (sqrtf_slack a v Ha Hv)).
  - exact (req_refl (sqrtf_slack a u Ha Hu)).
  - apply (req_trans (mult nsq_half (plus u (opp (mult a (inv_pos u Hu)))))
                     (mult sfc_half (plus u (opp (mult a (inv_pos u Hu)))))
                     (sqrtf_slack a v Ha Hv)).
    + exact (req_mult_compat nsq_half sfc_half
               (plus u (opp (mult a (inv_pos u Hu))))
               (plus u (opp (mult a (inv_pos u Hu))))
               (inv_pos_ext nsq_two sfc_two nsq_two_pos req_two_pos
                  (req_refl (plus one one)))
               (req_refl (plus u (opp (mult a (inv_pos u Hu)))))).
    + apply (req_trans (mult sfc_half (plus u (opp (mult a (inv_pos u Hu)))))
                       (mult sfc_half (plus v (opp (mult a (inv_pos v Hv)))))
                       (sqrtf_slack a v Ha Hv)).
      * exact (req_mult_compat sfc_half sfc_half
                 (plus u (opp (mult a (inv_pos u Hu))))
                 (plus v (opp (mult a (inv_pos v Hv))))
                 (req_refl sfc_half)
                 (req_plus_compat u v (opp (mult a (inv_pos u Hu)))
                                    (opp (mult a (inv_pos v Hv)))
                                    H
                                    (req_opp_compat (mult a (inv_pos u Hu))
                                                    (mult a (inv_pos v Hv))
                                                    (req_mult_compat a a (inv_pos u Hu)
                                                       (inv_pos v Hv) (req_refl a)
                                                       (inv_pos_ext u v Hu Hv H))))).
      * apply (req_trans (mult sfc_half (plus v (opp (mult a (inv_pos v Hv)))))
                         (mult nsq_half (plus v (opp (mult a (inv_pos v Hv)))))
                         (sqrtf_slack a v Ha Hv)).
        -- exact (req_mult_compat sfc_half nsq_half
                    (plus v (opp (mult a (inv_pos v Hv))))
                    (plus v (opp (mult a (inv_pos v Hv))))
                    (inv_pos_ext sfc_two nsq_two req_two_pos nsq_two_pos
                       (req_refl (plus one one)))
                    (req_refl (plus v (opp (mult a (inv_pos v Hv)))))).
        -- exact (req_refl (sqrtf_slack a v Ha Hv)).
Qed.
Lemma sfc_t_rec : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  req (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
            (sfc_t a Ha x Hx  (Datatypes.S n)))
      (mult (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n)).
Proof. intros a Ha x Hx.
  intro n.
  apply (req_trans (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                         (sfc_t a Ha x Hx  (Datatypes.S n)))
                   (mult (mult sfc_two (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                            (sqrtf_newton_pos a Ha x Hx n)))
                         (sqrtf_slack a (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                            (sqrtf_newton_pos a Ha x Hx n))
                                    Ha (sqrtf_step_pos a (sqrtf_newton a Ha x Hx n) Ha
                                           (sqrtf_newton_pos a Ha x Hx n))))
                   (mult (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n))).
  - exact (req_sym (mult (mult sfc_two (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                            (sqrtf_newton_pos a Ha x Hx n)))
                         (sqrtf_slack a (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                            (sqrtf_newton_pos a Ha x Hx n))
                                    Ha (sqrtf_step_pos a (sqrtf_newton a Ha x Hx n) Ha
                                           (sqrtf_newton_pos a Ha x Hx n))))
                   (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                         (sfc_t a Ha x Hx  (Datatypes.S n)))
                   (req_mult_compat (mult sfc_two (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                                      (sqrtf_newton_pos a Ha x Hx n)))
                                    (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                    (sqrtf_slack a (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                                       (sqrtf_newton_pos a Ha x Hx n))
                                              Ha (sqrtf_step_pos a (sqrtf_newton a Ha x Hx n) Ha
                                                     (sqrtf_newton_pos a Ha x Hx n)))
                                    (sfc_t a Ha x Hx  (Datatypes.S n))
                                    (req_mult_compat sfc_two sfc_two
                                       (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                          (sqrtf_newton_pos a Ha x Hx n))
                                       (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                       (req_refl sfc_two)
                                       (req_sym (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                                   (sqrtf_newton_pos a Ha x Hx n))
                                                (sqrtf_newton_succ a Ha x Hx n)))
                                    (sfc_slack_ext a Ha  (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                                      (sqrtf_newton_pos a Ha x Hx n))
                                                   (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                   (sqrtf_step_pos a (sqrtf_newton a Ha x Hx n) Ha
                                                      (sqrtf_newton_pos a Ha x Hx n))
                                                   (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))
                                                   (req_sym (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                            (sqrtf_step a (sqrtf_newton a Ha x Hx n) Ha
                                                               (sqrtf_newton_pos a Ha x Hx n))
                                                            (sqrtf_newton_succ a Ha x Hx n))))).
  - exact (nsq_slack_contraction a (sqrtf_newton a Ha x Hx n) Ha
              (sqrtf_newton_pos a Ha x Hx n)).
Qed.

Lemma sfc_t_eq : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall n : nat,
  req (sfc_t a Ha x Hx  (Datatypes.S n))
      (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                     (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                        (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
            (mult (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n))).
Proof. intros a Ha x Hx.
  intro n.
  apply (req_trans (sfc_t a Ha x Hx  (Datatypes.S n))
                   (mult (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                       (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                          (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                               (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                         (sfc_t a Ha x Hx  (Datatypes.S n)))
                   (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                  (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                     (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                         (mult (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n)))).
  - apply (req_trans (sfc_t a Ha x Hx  (Datatypes.S n))
                     (mult one (sfc_t a Ha x Hx  (Datatypes.S n)))
                     (mult (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                         (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                 (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                           (sfc_t a Ha x Hx  (Datatypes.S n)))).
    + exact (req_sym (mult one (sfc_t a Ha x Hx  (Datatypes.S n))) (sfc_t a Ha x Hx  (Datatypes.S n))
                     (req_mult_one_l (sfc_t a Ha x Hx  (Datatypes.S n)))).
    + exact (req_sym (mult (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                        (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                           (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                               (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                         (sfc_t a Ha x Hx  (Datatypes.S n)))
                     (mult one (sfc_t a Ha x Hx  (Datatypes.S n)))
                     (req_mult_compat
                        (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                      (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                         (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                              (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                        one
                        (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n))
                        (req_trans (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                  (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                                     (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                         (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                   (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                         (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                  (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                                     (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                                   one
                                   (mult_comm (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                       (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                                          (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                              (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                   (inv_pos_correct (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                    (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                        (req_refl (sfc_t a Ha x Hx  (Datatypes.S n))))).
  - apply (req_trans (mult (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                        (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                           (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                              (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                        (sfc_t a Ha x Hx  (Datatypes.S n)))
                     (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                   (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                           (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                 (sfc_t a Ha x Hx  (Datatypes.S n))))
                     (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                   (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                           (mult (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n)))).
    + exact (req_sym (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                    (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                           (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                 (sfc_t a Ha x Hx  (Datatypes.S n))))
                     (mult (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                       (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                          (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                               (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                          (sfc_t a Ha x Hx  (Datatypes.S n)))
                     (mult_assoc (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                            (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                               (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                 (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                 (sfc_t a Ha x Hx  (Datatypes.S n)))).
    + exact (req_mult_compat
                (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                         (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                         (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                (mult (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                      (sfc_t a Ha x Hx  (Datatypes.S n)))
                (mult (sfc_t a Ha x Hx  n) (sfc_t a Ha x Hx  n))
                (req_refl (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                   (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S n)) req_two_pos
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                (sfc_t_rec a Ha x Hx  n)).
Qed.

Lemma sfc_t_decay : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall n : nat,
  le (sfc_t a Ha x Hx  (Datatypes.S (Datatypes.S n))) (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n))).
Proof. intros a Ha x Hx Hsq.
  intro n.
  apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S (Datatypes.S n)))
                  (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                                 (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))) req_two_pos
                                    (sqrtf_newton_pos a Ha x Hx (Datatypes.S (Datatypes.S n)))))
                        (mult (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n))))
                  (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))).
  - exact (sfc_le_of_req _ _ (sfc_t_eq a Ha x Hx  (Datatypes.S n))).
  - apply (le_trans (mult (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                                  (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))) req_two_pos
                                     (sqrtf_newton_pos a Ha x Hx (Datatypes.S (Datatypes.S n)))))
                         (mult (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n))))
                    (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                   (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                          (mult (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n))))
                    (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))).
    + exact (le_mult_compat_weak
                (inv_pos (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                         (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))) req_two_pos
                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S (Datatypes.S n)))))
                (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                         (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                (mult (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n)))
                (Hsq (sfc_t a Ha x Hx  (Datatypes.S n)))
                (inv_pos_le_compat (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                   (mult sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))))
                                   (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))
                                   (mult_positive sfc_two (sqrtf_newton a Ha x Hx (Datatypes.S (Datatypes.S n))) req_two_pos
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S (Datatypes.S n))))
                                   (sfc_two_z_ge a Ha x Hx  (Datatypes.S n)))).
    + apply (le_trans (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                        (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                               (mult (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n))))
                       (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                             (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                   (sfc_t a Ha x Hx  (Datatypes.S n))))
                       (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))).
      * exact (sfc_le_mult_l (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                (mult (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n)))
                (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                      (sfc_t a Ha x Hx  (Datatypes.S n)))
                (inv_pos_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                   (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                (le_mult_compat_weak (sfc_t a Ha x Hx  (Datatypes.S n))
                                     (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                     (sfc_t a Ha x Hx  (Datatypes.S n))
                                     (sfc_t_nonneg a Ha x Hx Hsq  n)
                                     (sfc_t_le_half_z a Ha x Hx  n))).
      * apply (sfc_le_of_req (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                              (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                   (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                         (sfc_t a Ha x Hx  (Datatypes.S n))))
                             (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))).
        -- apply (req_trans (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                              (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                   (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                         (sfc_t a Ha x Hx  (Datatypes.S n))))
                            (mult (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                        (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                 (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                  (sfc_t a Ha x Hx  (Datatypes.S n)))
                            (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))).
           ++ exact (req_trans (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                        (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                             (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                   (sfc_t a Ha x Hx  (Datatypes.S n))))
                                       (mult (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                                       (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                              (sfc_t a Ha x Hx  (Datatypes.S n)))
                                       (mult (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                   (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                             (sfc_t a Ha x Hx  (Datatypes.S n)))
                                       (mult_assoc (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                                   (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                   (sfc_t a Ha x Hx  (Datatypes.S n)))
                                       (req_mult_compat (mult (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                          (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                                         (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                                        (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                                                              (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))
                                                        (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n))
                                                        (mult_comm (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                                                                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))
                                                                   (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))))
                                        (req_refl (sfc_t a Ha x Hx  (Datatypes.S n))))).
           ++ exact (req_trans (mult (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))) (inv_pos
                       (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))) (sfc_t a Ha x Hx 
                       (Datatypes.S n))) (mult (mult sfc_half one) (sfc_t a Ha x Hx  (Datatypes.S n))) (mult sfc_half (sfc_t a Ha x Hx 
                       (Datatypes.S n))) (req_mult_compat (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S
                       n))) (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S
                       n)))) (mult sfc_half one) (sfc_t a Ha x Hx  (Datatypes.S n)) (sfc_t a Ha x Hx 
                       (Datatypes.S n)) (req_trans (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n)))
                       (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S
                       n)))) (mult sfc_half (mult (sqrtf_newton a Ha x Hx (Datatypes.S n)) (inv_pos (sqrtf_newton a Ha
                       x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))) (mult sfc_half one)
                       (req_sym (mult sfc_half (mult (sqrtf_newton a Ha x Hx (Datatypes.S n))
                       (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S
                       n))))) (mult (mult sfc_half (sqrtf_newton a Ha x Hx (Datatypes.S n))) (inv_pos (sqrtf_newton a
                       Ha x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))) (mult_assoc sfc_half
                       (sqrtf_newton a Ha x Hx (Datatypes.S n)) (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n))))) (req_mult_compat sfc_half sfc_half (mult
                       (sqrtf_newton a Ha x Hx (Datatypes.S n)) (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S n))
                       (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))) one (req_refl sfc_half) (inv_pos_correct
                       (sqrtf_newton a Ha x Hx (Datatypes.S n)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S n)))))
                       (req_refl (sfc_t a Ha x Hx  (Datatypes.S n)))) (req_mult_compat (mult sfc_half one) sfc_half (sfc_t a Ha x Hx 
                       (Datatypes.S n)) (sfc_t a Ha x Hx  (Datatypes.S n)) (mult_one sfc_half) (req_refl (sfc_t a Ha x Hx  (Datatypes.S
                       n))))).
Qed.

Lemma sfc_t_pow_decay : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall k : nat,
  le (sfc_t a Ha x Hx  (Datatypes.S k))
     (mult (sfc_pow_half k) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))).
Proof. intros a Ha x Hx Hsq.
  induction k as [| k IH].
  - exact (req_le_compat (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
                         (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
                         (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
                         (mult one (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                         (req_refl (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                         (req_sym (mult one (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                                  (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
                                  (req_mult_one_l (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))))
                         (le_refl (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))).
  - apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S (Datatypes.S k)))
                    (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S k)))
                    (mult (sfc_pow_half (Datatypes.S k))
                          (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))).
    + exact (sfc_t_decay a Ha x Hx Hsq  k).
    + apply (req_le_compat (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S k)))
                           (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S k)))
                           (mult sfc_half (mult (sfc_pow_half k)
                                                (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))))
                           (mult (sfc_pow_half (Datatypes.S k))
                                 (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                           (req_refl (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S k))))).
      * exact (req_trans (mult sfc_half (mult (sfc_pow_half k)
                                              (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))))
                         (mult (mult sfc_half (sfc_pow_half k))
                               (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                         (mult (sfc_pow_half (Datatypes.S k))
                               (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                         (mult_assoc sfc_half (sfc_pow_half k)
                                     (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                         (req_mult_compat (mult sfc_half (sfc_pow_half k))
                                          (mult (sfc_pow_half k) sfc_half)
                                          (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
                                          (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
                                          (mult_comm sfc_half (sfc_pow_half k))
                                          (req_refl (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))))).
      * exact (sfc_le_mult_l sfc_half (sfc_t a Ha x Hx  (Datatypes.S k))
                 (mult (sfc_pow_half k) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                 sfc_half_pos IH).
Qed.

Lemma sfc_t_mono : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall n : nat,
  le (sfc_t a Ha x Hx  (Datatypes.S (Datatypes.S n))) (sfc_t a Ha x Hx  (Datatypes.S n)).
Proof. intros a Ha x Hx Hsq.
  intros n.
  apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S (Datatypes.S n)))
                  (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))
                  (sfc_t a Ha x Hx  (Datatypes.S n))).
  + exact (sfc_t_decay a Ha x Hx Hsq  n).
  + apply (le_trans (mult sfc_half (sfc_t a Ha x Hx  (Datatypes.S n)))
                    (mult one (sfc_t a Ha x Hx  (Datatypes.S n)))
                    (sfc_t a Ha x Hx  (Datatypes.S n))).
    * exact (le_mult_compat_weak sfc_half one (sfc_t a Ha x Hx  (Datatypes.S n))
                                (sfc_t_nonneg a Ha x Hx Hsq  n) (sfc_half_le_one)).
    * exact (sfc_le_of_req (mult one (sfc_t a Ha x Hx  (Datatypes.S n)))
                           (sfc_t a Ha x Hx  (Datatypes.S n))
                           (req_mult_one_l (sfc_t a Ha x Hx  (Datatypes.S n)))).
Qed.

Lemma sfc_t_mono_from : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall (k n : nat),
  le (sfc_t a Ha x Hx  (Datatypes.S (n + k))) (sfc_t a Ha x Hx  (Datatypes.S n)).
Proof. intros a Ha x Hx Hsq.
  intros k n. induction k as [| k IH].
  - replace (n + Datatypes.O) with n by lia.
    exact (le_refl (sfc_t a Ha x Hx  (Datatypes.S n))).
  - replace (n + Datatypes.S k) with (Datatypes.S (n + k)) by lia.
    apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S (Datatypes.S (n + k))))
                    (sfc_t a Ha x Hx  (Datatypes.S (n + k)))
                    (sfc_t a Ha x Hx  (Datatypes.S n))).
    + exact (sfc_t_mono a Ha x Hx Hsq  (n + k)).
    + exact IH.
Qed.

Lemma sfc_geom_tail_t : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall (m J : nat), (1 <= m)%nat ->
  le (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) J) (mult sfc_two (sfc_t a Ha x Hx  m)).
Proof. intros a Ha x Hx Hsq.
  intros m J Hm.
  replace (sfc_t a Ha x Hx  m) with (sfc_t a Ha x Hx  (m + Datatypes.O)) by (f_equal; lia).
  destruct J as [| J'].
  - destruct m as [| m'']; [ lia | ].
    exact (sfc_sumf_nonneg_le_two (fun j => sfc_t a Ha x Hx  (Datatypes.S m'' + j))
             (fun j => sfc_t_nonneg a Ha x Hx Hsq  (m'' + j)) Datatypes.O).
  - apply (sfc_geom_tail (fun j => sfc_t a Ha x Hx  (m + j))).
    + intros j.
      replace (m + j) with (Datatypes.S ((m - 1) + j)) by lia.
      exact (sfc_t_nonneg a Ha x Hx Hsq  ((m - 1) + j)).
    + intros j.
      replace (m + Datatypes.S j) with (Datatypes.S (Datatypes.S ((m - 1) + j))) by lia.
      replace (m + j) with (Datatypes.S ((m - 1) + j)) by lia.
      exact (sfc_t_decay a Ha x Hx Hsq  ((m - 1) + j)).
Qed.

Lemma sfc_telescope : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x), forall m J : nat,
  req (req_minus (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx (m + J)))
      (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) J).
Proof. intros a Ha x Hx.
  intros m J. induction J as [| J IH].
  - replace (m + Datatypes.O) with m by lia.
    exact (req_trans (req_minus (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx m))
                     zero zero
                     (plus_opp (sqrtf_newton a Ha x Hx m))
                     (req_refl zero)).
  - replace (m + Datatypes.S J) with (Datatypes.S (m + J)) by lia.
    apply (req_trans (req_minus (sqrtf_newton a Ha x Hx m)
                                (sqrtf_newton a Ha x Hx (Datatypes.S (m + J))))
                     (plus (req_minus (sqrtf_newton a Ha x Hx m)
                                      (sqrtf_newton a Ha x Hx (m + J)))
                           (req_minus (sqrtf_newton a Ha x Hx (m + J))
                                      (sqrtf_newton a Ha x Hx (Datatypes.S (m + J)))))
                     (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (Datatypes.S J))).
    + exact (sfc_minus_chain (sqrtf_newton a Ha x Hx m)
                             (sqrtf_newton a Ha x Hx (m + J))
                             (sqrtf_newton a Ha x Hx (Datatypes.S (m + J)))).
    + apply (req_trans (plus (req_minus (sqrtf_newton a Ha x Hx m)
                                        (sqrtf_newton a Ha x Hx (m + J)))
                             (req_minus (sqrtf_newton a Ha x Hx (m + J))
                                        (sqrtf_newton a Ha x Hx (Datatypes.S (m + J)))))
                       (plus (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) J)
                             (sfc_t a Ha x Hx  (m + J)))
                       (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (Datatypes.S J))).
      * exact (req_plus_compat (req_minus (sqrtf_newton a Ha x Hx m)
                                          (sqrtf_newton a Ha x Hx (m + J)))
                               (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) J)
                               (req_minus (sqrtf_newton a Ha x Hx (m + J))
                                          (sqrtf_newton a Ha x Hx (Datatypes.S (m + J))))
                               (sfc_t a Ha x Hx  (m + J))
                               IH
                               (sfc_step_minus a Ha x Hx  (m + J))).
      * exact (req_refl (plus (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) J) (sfc_t a Ha x Hx  (m + J)))).
Qed.

Lemma sfc_pick_K : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), 
  sigT (fun K : nat =>
        le (sfc_t a Ha x Hx  K)
           (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                            (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))))).
Proof. intros a Ha x Hx Hsq.
  destruct (sfc_arch_decay (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O))
              (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                               (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))))
              (sfc_t_nonneg a Ha x Hx Hsq  Datatypes.O)
              (mult_positive a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O)) (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))) Ha
                 (inv_pos_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                              (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O)))))
    as [k Hk].
  exists (Datatypes.S k).
  apply (le_trans (sfc_t a Ha x Hx  (Datatypes.S k))
                  (mult (sfc_pow_half k) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                  (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                                   (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))))).
  - exact (sfc_t_pow_decay a Ha x Hx Hsq  k).
  - exact (sfc_lt_le (mult (sfc_pow_half k) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                     (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                                      (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))))
                     (req_lt_compat (mult (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)) (sfc_pow_half k))
                                    (mult (sfc_pow_half k) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                                    (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                                                     (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))))
                                    (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                                                     (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O))))
                                    (mult_comm (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)) (sfc_pow_half k))
                                    (req_refl (mult a (inv_pos (sqrtf_newton a Ha x Hx (Datatypes.S Datatypes.O))
                                                               (sqrtf_newton_pos a Ha x Hx (Datatypes.S Datatypes.O)))))
                                    Hk)).
Qed.

Lemma sfc_cauchy_pair : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall (K : nat) (eps : R),
  lt zero eps ->
  lt (sfc_t a Ha x Hx  (Datatypes.S K)) (mult sfc_qrt eps) ->
  forall m n : nat, (Datatypes.S K <= m)%nat -> (m <= n)%nat ->
  lt (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n)) eps.
Proof. intros a Ha x Hx Hsq.
  intros K eps Heps HtN m n HKm Hmn.
  assert (Hm1 : (1 <= m)%nat) by lia.
  assert (HJ : (m + (n - m))%nat = n) by lia.
  assert (Hsumnn : le zero (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m))).
  { apply sfc_sumf_nonneg. intros j.
    replace (m + j) with (Datatypes.S ((m - 1) + j)) by lia.
    exact (sfc_t_nonneg a Ha x Hx Hsq  ((m - 1) + j)). }
  assert (Hgeom : le (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m))
                     (mult sfc_two (sfc_t a Ha x Hx  m))) by exact (sfc_geom_tail_t a Ha x Hx Hsq  m (n - m) Hm1).
  assert (Htm : le (sfc_t a Ha x Hx  m) (sfc_t a Ha x Hx  (Datatypes.S K))).
  { replace m with (Datatypes.S (K + (m - 1 - K))) by lia.
    exact (sfc_t_mono_from a Ha x Hx Hsq  (m - 1 - K) K). }
  assert (Htmq : le (sfc_t a Ha x Hx  m) (mult sfc_qrt eps))
    by exact (le_trans (sfc_t a Ha x Hx  m) (sfc_t a Ha x Hx  (Datatypes.S K)) (mult sfc_qrt eps)
           Htm (sfc_lt_le (sfc_t a Ha x Hx  (Datatypes.S K)) (mult sfc_qrt eps) HtN)).
  assert (Htwo : le (mult sfc_two (sfc_t a Ha x Hx  m)) (mult sfc_two (mult sfc_qrt eps)))
    by exact (sfc_le_mult_l sfc_two (sfc_t a Ha x Hx  m) (mult sfc_qrt eps) sfc_lt_zero_two Htmq).
  
  assert (Eh : req (mult sfc_two (mult sfc_qrt eps)) (mult sfc_half eps)).
  { apply (req_trans (mult sfc_two (mult sfc_qrt eps))
                     (mult (mult sfc_two sfc_qrt) eps)
                     (mult sfc_half eps)).
    - exact (mult_assoc sfc_two sfc_qrt eps).
    - exact (req_mult_compat (mult sfc_two sfc_qrt) sfc_half eps eps
                (sfc_two_half_mult sfc_half) (req_refl eps)). }
  assert (Htel : req (req_minus (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                     (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m))).
  { pose proof (sfc_telescope a Ha x Hx  m (n - m)) as Ht0. rewrite HJ in Ht0. exact Ht0. }
  assert (Hbound : le (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                      (plus (mult sfc_half eps) (mult sfc_qrt eps))).
  { apply (le_trans (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                    (plus (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m)) (mult sfc_qrt eps))
                    (plus (mult sfc_half eps) (mult sfc_qrt eps))).
    - apply (le_trans (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                      (abs (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m)))
                      (plus (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m)) (mult sfc_qrt eps))).
      + apply (req_le_compat
                  (abs (req_minus (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n)))
                  (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                  (abs (req_minus (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n)))
                  (abs (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m)))).
        * exact (req_sym (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                         (abs (req_minus (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n)))
                         (sfc_metric_abs (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))).
        * exact (req_abs_compat (req_minus (sqrtf_newton a Ha x Hx m)
                                           (sqrtf_newton a Ha x Hx n))
                                (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m)) Htel).
        * exact (le_refl (abs (req_minus (sqrtf_newton a Ha x Hx m)
                                         (sqrtf_newton a Ha x Hx n)))).
      + exact (sfc_abs_le_plus_eps (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m))
                  Hsumnn (mult sfc_qrt eps) (mult_positive sfc_qrt eps sfc_qrt_pos Heps)).
    - exact (le_plus_compat (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m))
                            (mult sfc_half eps)
                            (mult sfc_qrt eps)
                            (mult sfc_qrt eps)
                (le_trans (sfc_sumf (fun j => sfc_t a Ha x Hx  (m + j)) (n - m))
                          (mult sfc_two (sfc_t a Ha x Hx  m))
                          (mult sfc_half eps)
                          Hgeom
                          (le_trans (mult sfc_two (sfc_t a Ha x Hx  m))
                                    (mult sfc_two (mult sfc_qrt eps))
                                    (mult sfc_half eps)
                                    Htwo
(sfc_le_of_req (mult sfc_two (mult sfc_qrt eps)) (mult sfc_half eps) Eh)))
                (le_refl (mult sfc_qrt eps))). }
  
  apply (le_lt_trans _ _ _ Hbound).
  apply (req_lt_compat (plus (mult sfc_qrt eps) (mult sfc_half eps))
                       (plus (mult sfc_half eps) (mult sfc_qrt eps))
                       (plus (mult sfc_half eps) (mult sfc_half eps))
                       eps
                       (plus_comm (mult sfc_qrt eps) (mult sfc_half eps))
                       (req_trans (plus (mult sfc_half eps) (mult sfc_half eps))
                                  (mult sfc_half (plus eps eps))
                                  eps
                                  (req_sym (mult sfc_half (plus eps eps))
                                           (plus (mult sfc_half eps) (mult sfc_half eps))
                                           (distrib sfc_half eps eps))
                                  (sfc_half_tail eps))).
  apply (sfc_lt_plus_compat_lt_le (mult sfc_qrt eps) (mult sfc_half eps)
           (mult sfc_half eps) (mult sfc_half eps)
           (lt_mult_compat sfc_qrt sfc_half eps Heps sfc_qrt_lt_half)
           (le_refl (mult sfc_half eps))).
Qed.

Lemma sfc_newton_cauchy : forall (a : R) (Ha : lt zero a) (x : R) (Hx : lt zero x) (Hsq : forall t : R, le zero (mult t t)), forall eps : R, lt zero eps ->
  sigT (fun N : nat => forall m n : nat, NatLe N m -> NatLe N n ->
    lt (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n)) eps).
Proof. intros a Ha x Hx Hsq.
  intros eps Heps.
  destruct (sfc_arch_decay (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)) (mult sfc_qrt eps)
              (sfc_t_nonneg a Ha x Hx Hsq  Datatypes.O) (mult_positive sfc_qrt eps sfc_qrt_pos Heps)) as [k1 Hk1].
  assert (HtN : lt (sfc_t a Ha x Hx  (Datatypes.S k1)) (mult sfc_qrt eps)).
  { apply (le_lt_trans (sfc_t a Ha x Hx  (Datatypes.S k1))
                       (mult (sfc_pow_half k1) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                       (mult sfc_qrt eps)
                       (sfc_t_pow_decay a Ha x Hx Hsq  k1)
                       (req_lt_compat (mult (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)) (sfc_pow_half k1))
                                      (mult (sfc_pow_half k1) (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)))
                                      (mult sfc_qrt eps) (mult sfc_qrt eps)
                                      (mult_comm (sfc_t a Ha x Hx  (Datatypes.S Datatypes.O)) (sfc_pow_half k1))
                                      (req_refl (mult sfc_qrt eps))
                                      Hk1)). }
  exists (Datatypes.S k1).
  intros m n Hm Hn.
  destruct (Nat.leb m n) eqn:Eb.
  - exact (sfc_cauchy_pair a Ha x Hx Hsq  k1 eps Heps HtN m n
             (NatLe_drop (Datatypes.S k1) m Hm) (proj1 (Nat.leb_le m n) Eb)).
  - apply (req_lt_compat (metric (sqrtf_newton a Ha x Hx n) (sqrtf_newton a Ha x Hx m))
                         (metric (sqrtf_newton a Ha x Hx m) (sqrtf_newton a Ha x Hx n))
                         eps
                         eps
                         (metric_sym (sqrtf_newton a Ha x Hx n) (sqrtf_newton a Ha x Hx m))
                         (req_refl eps)).
    exact (sfc_cauchy_pair a Ha x Hx Hsq  k1 eps Heps HtN n m
             (NatLe_drop (Datatypes.S k1) n Hn)
             (Nat.lt_le_incl _ _ (proj1 (Nat.leb_gt m n) Eb))).
Qed.

End SqrtfCauchy.

(* ===== assumption audit: one line per theorem ===== *)

Print Assumptions sfc_metric_abs.
Print Assumptions sfc_abs_le_plus_eps_real.
Print Assumptions sfc_abs_le_plus_eps.
Print Assumptions sfc_lt_one_two_slot.
Print Assumptions sfc_lt_plus_compat_lt_le.
Print Assumptions sfc_two_pos.
Print Assumptions sfc_half_pos.
Print Assumptions sfc_lt_le.
Print Assumptions sfc_le_of_req.
Print Assumptions sfc_le_plus_r.
Print Assumptions sfc_le_mult_l.
Print Assumptions sfc_lt_zero_two.
Print Assumptions sfc_lt_one_two.
Print Assumptions sfc_inv_one.
Print Assumptions sfc_half_le_one.
Print Assumptions sfc_qrt_pos.
Print Assumptions sfc_qrt_lt_half.
Print Assumptions sfc_two_half_mult.
Print Assumptions sfc_half_tail.
Print Assumptions sfc_sumf_nonneg.
Print Assumptions sfc_sumf_nonneg_le_two.
Print Assumptions sfc_geom_inv.
Print Assumptions sfc_geom_tail.
Print Assumptions sfc_minus_chain.
Print Assumptions sfc_le_zero_minus.
Print Assumptions sfc_le_minus_compat.
Print Assumptions sfc_req_minus_half.
Print Assumptions sfc_pow_half_pos.
Print Assumptions qabs_zero_eq.
Print Assumptions qabs_self_zero.
Print Assumptions pointwise_abs_zero.
Print Assumptions real_one_const.
Print Assumptions real_const_ext.
Print Assumptions real_const_mult_compat.
Print Assumptions real_const_plus_compat.
Print Assumptions sfc_two_const.
Print Assumptions sfc_pow_two_const.
Print Assumptions sfc_pow_split.
Print Assumptions zpow2_pos.
Print Assumptions zpow2_gt_self.
Print Assumptions qlt_nat_zpow2.
Print Assumptions sfc_arch_decay.
Print Assumptions sfc_step_eq.
Print Assumptions sfc_step_minus.
Print Assumptions sfc_z_ge_half.
Print Assumptions sfc_two_z_ge.
Print Assumptions sfc_az_le.
Print Assumptions sfc_t_nonneg.
Print Assumptions sfc_t_le_half_z.
Print Assumptions sfc_slack_ext.
Print Assumptions sfc_t_rec.
Print Assumptions sfc_t_eq.
Print Assumptions sfc_t_decay.
Print Assumptions sfc_t_pow_decay.
Print Assumptions sfc_t_mono.
Print Assumptions sfc_t_mono_from.
Print Assumptions sfc_geom_tail_t.
Print Assumptions sfc_telescope.
Print Assumptions sfc_pick_K.
Print Assumptions sfc_cauchy_pair.
Print Assumptions sfc_newton_cauchy.

Extraction "sfc_G3.ml" sfc_newton_cauchy sfc_pick_K sfc_geom_tail_t.
