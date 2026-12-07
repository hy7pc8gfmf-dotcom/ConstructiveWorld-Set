(* ConstructiveWorld-Set -- the paper-7 contraction-chain per-eps boundary piece. *)
(** * UpAblP7_WallEpsChain_B: per-eps boundary witnesses and iterated copies of
      the contraction-chain body, on Set.
    Mission.  (i) [uabp7an_abs_nonneg_uncond] ([le zero a -> req (abs a) a],
      the [abs_pos] field weakened to the weak premise) with its Q-layer
      auxiliaries, concrete core and per-eps bridge; (ii) the lo/hi bridge
      family for the half [inv_pos (plus one one) two_pos]; (iii) the
      instantiation, re-proof and sum-swap forms of the P7BoundedSoftmaxDeep
      outlets; (iv) universal copies and the kappa-package of the
      Paper7Ablation outlets; (v) Cauchy-real instances of
      [p7a_expf_wd]/[p7a_expf_mono_le]; (vi) chain-body per-eps iteration,
      cmk mirrors, cf2 supplies; (vii) ConcB2 Delta/z bounds and witnesses.
    Dependencies.  Stdlib [QArith], [Qabs], [List], [Bool], [Arith],
      [Setoid], [Morphisms], [Lia], [Qminmax], [Extraction]; the chain
      [S01_BaseRing]..[S15_TailFEPUp], [AttnDoeblin], [P7BoundedSoftmaxDeep],
      [Paper7Ablation]; the UpReq* concrete modules are Required inside the
      concrete sections below.
    References.  The baseline module UpAblP7_WallEpsChain_B of
      ConstructiveWorld-Main (statement names carried over, Set-carrier
      completion); Bishop's constructive analysis.
    Constructivity.  All statement faces are Set-carried: interface
      predicates resolve to the Set-valued [real_lt]/[real_le]/[real_eq]
      through [RealEnhancedReal]; own Q faces use decidable
      [QltT]/[QeqT]/[QleT'].  Prop appears only as mirrored stdlib shapes
      ([Qlt]/[Qeq]/[In] premise slots from upstream lemmas, negative-face
      scaffolding, ex falso), never in an extracted carrier.  Section
      Variables/Hypotheses are discharged honest interface premises
      (upstream-mirrored expf slots; no concrete instance in-tree).  Zero axioms, zero admits; definitions transparent [Defined]; proofs end in [Qed] as opaque data of Set-carried statements.
    Build.  [rocq c -native-compiler no -q -Q . "" UpAblP7_WallEpsChain_B.v]
      on Rocq 9.1 (r237 fastcheck single-shot). *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qround Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax.
From Stdlib Require Import Extraction.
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
Require Import AttnDoeblin.
Require Import P7BoundedSoftmaxDeep.
Require Import Paper7Ablation.
(* The concrete-layer modules UpReqAlgebra/UpReqSumD/UpReqSampling/
   UpReqConcSoftmax/UpReqConcMixSel/UpReqConcFin2/UpReqConcB2 carry
   top-level carrier notations (R/req/lt/le := Real/...); they are
   Required and Imported only inside the concrete sections below, so the
   abstract-interface sections keep the unshadowed S-chain scope. *)

(* Extraction-face pinning (zero statement-face change; kernel-neutral
   codegen directives): inline the transparent interface instance
   [RealEnhancedReal] and the three type-position projections. *)
Extraction Inline RealInterfaceEnhancedMod.RealEnhancedReal.
Extraction Inline RealInterfaceEnhancedMod.req.
Extraction Inline RealInterfaceEnhancedMod.lt.
Extraction Inline RealInterfaceEnhancedMod.le.

(* ============================================================ *)
(* Part I. Unconditional absolute-value non-negativity on the    *)
(* concrete Cauchy-real layer (uabp7an family).                  *)
(* ============================================================ *)

Section Uabp7anPiece.

Require Import UpReqAlgebra.
Import RealInterfaceEnhancedMod.

(* The interface class over the global Real carrier: pin the three
   type-position projections onto their concrete carriers. *)
Notation R := Real.
Notation le := real_le.
Notation req := real_eq.
Notation lt := real_lt.

(* I.0 Q-layer auxiliaries (order facts of the half and the quarter,
   the Qabs lower-bound flip; zero classical logic). *)

(* Negative zero identity: QeqT (- 0)%Q 0%Q (reused in several places). *)
Lemma uabp7an_qneg0 : QeqT (- 0)%Q 0%Q.
Proof. apply qeq_imp_qeqT. ring. Qed.

(* e/2 strictly positive: QltT 0 (e/2) from QltT 0 e, via the decidable
   Q-order split and Qplus_le_compat. *)
Lemma uabp7an_qlt_half : forall e : Q, QltT 0 e -> QltT 0 (e / 2).
Proof.
  intros e He.
  assert (HeQ : 0 < e) by (apply QltT_to_Qlt; exact He).
  apply Qlt_to_QltT.
  assert (Hsum : e / 2 + e / 2 == e) by field.
  destruct (Qlt_le_dec 0 (e / 2)) as [Hc | Hc].
  - exact Hc.
  - exfalso.
    assert (Hle : e / 2 + e / 2 <= 0 + 0)
      by (apply (Qplus_le_compat (e / 2) 0 (e / 2) 0); [exact Hc | exact Hc]).
    assert (Hz1 : (0 + 0)%Q == 0%Q) by ring.
    rewrite Hz1 in Hle.
    rewrite Hsum in Hle.
    exact (Qlt_not_le 0 e HeQ Hle).
Qed.

(* Half-addition identity: QeqT (e/2 + e/2) e. *)
Lemma uabp7an_half_add : forall e : Q, QeqT (e / 2 + e / 2) e.
Proof. intro e. apply qeq_imp_qeqT. field. Qed.

(* Half strictly below: QltT (e/2) e (from QltT 0 e). *)
Lemma uabp7an_half_lt : forall e : Q, QltT 0 e -> QltT (e / 2) e.
Proof.
  intros e He.
  apply Qlt_to_QltT.
  assert (Hh : QltT 0 (e / 2)) by (apply uabp7an_qlt_half; exact He).
  assert (HhQ : 0 < e / 2) by (apply QltT_to_Qlt; exact Hh).
  assert (H1 : e / 2 + 0 < e / 2 + e / 2)
    by (apply (proj2 (Qplus_lt_r 0 (e / 2) (e / 2))); exact HhQ).
  assert (Hz0 : (e / 2 + 0)%Q == (e / 2)%Q) by ring.
  rewrite Hz0 in H1.
  assert (Hsum : e / 2 + e / 2 == e) by field.
  rewrite Hsum in H1.
  exact H1.
Qed.

(* Half strictly below the negative-zero shape: QltT (e/2) (e - 0)
   (matches the projection target form of the Cauchy representation). *)
Lemma uabp7an_half_lt_m0 : forall e : Q, QltT 0 e -> QltT (e / 2) (e - 0).
Proof.
  intros e He.
  apply Qlt_to_QltT.
  assert (HhQ : 0 < e / 2)
    by (apply QltT_to_Qlt; apply uabp7an_qlt_half; exact He).
  assert (H1 : e / 2 + 0 < e / 2 + e / 2)
    by (apply (proj2 (Qplus_lt_r 0 (e / 2) (e / 2))); exact HhQ).
  assert (Hz0 : (e / 2 + 0)%Q == (e / 2)%Q) by ring.
  rewrite Hz0 in H1.
  assert (Hsum : e / 2 + e / 2 == e - 0) by field.
  rewrite Hsum in H1.
  exact H1.
Qed.

(* Half not above: QleT' (e/2) e (from QltT 0 e). *)
Lemma uabp7an_half_le : forall e : Q, QltT 0 e -> QleT' (e / 2) e.
Proof.
  intros e He.
  assert (HhQ : 0 < e / 2)
    by (apply QltT_to_Qlt; apply uabp7an_qlt_half; exact He).
  assert (H1 : e / 2 + 0 < e / 2 + e / 2)
    by (apply (proj2 (Qplus_lt_r 0 (e / 2) (e / 2))); exact HhQ).
  assert (Hz0 : (e / 2 + 0)%Q == (e / 2)%Q) by ring.
  rewrite Hz0 in H1.
  assert (Hsum : e / 2 + e / 2 == e) by field.
  rewrite Hsum in H1.
  apply Qle_to_QleT'. apply Qlt_le_weak. exact H1.
Qed.

(* Quarter strictly below the half: QltT (e/4) (e/2) (from QltT 0 e). *)
Lemma uabp7an_q4_lt_q2 : forall e : Q, QltT 0 e -> QltT (e / 4) (e / 2).
Proof.
  intros e He.
  apply Qlt_to_QltT.
  assert (Hq4 : QltT 0 (e / 4)) by (apply uabp7an_qlt_half; exact He).
  assert (Hq4Q : 0 < e / 4) by (apply QltT_to_Qlt; exact Hq4).
  assert (H1 : e / 4 + 0 < e / 4 + e / 4)
    by (apply (proj2 (Qplus_lt_r 0 (e / 4) (e / 4))); exact Hq4Q).
  assert (Hz0 : (e / 4 + 0)%Q == (e / 4)%Q) by ring.
  rewrite Hz0 in H1.
  assert (Hsum : e / 4 + e / 4 == e / 2) by field.
  rewrite Hsum in H1.
  exact H1.
Qed.

(* Qabs lower-bound flip: QltT (Qabs x) e and QltT 0 e give QltT (- e) x
   (decidable Q-order split plus Qopp_lt_compat). *)
Lemma uabp7an_abs_lb : forall x e : Q,
  QltT 0 e -> QltT (Qabs x) e -> QltT (- e) x.
Proof.
  intros x e He Hb.
  assert (HeQ : 0 < e) by (apply QltT_to_Qlt; exact He).
  assert (HbQ : Qabs x < e) by (apply QltT_to_Qlt; exact Hb).
  apply Qlt_to_QltT.
  destruct (Qlt_le_dec x 0) as [Hx | Hx].
  - assert (Hx' : x <= 0) by (apply Qlt_le_weak; exact Hx).
    rewrite (Qabs_neg x Hx') in HbQ.
    rewrite <- (Qopp_involutive x).
    exact (Qopp_lt_compat (- x) e HbQ).
  - assert (H0 : (- e) < (- 0)) by (apply (Qopp_lt_compat 0 e HeQ)).
    assert (Hzq0 : (- 0)%Q == 0%Q)
      by (apply qeqT_imp_qeq; exact uabp7an_qneg0).
    rewrite Hzq0 in H0.
    exact (Qlt_le_trans (- e) 0 x H0 Hx).
Qed.

(* Pointwise tail auxiliary: QltT (- x) (eps/2) and QltT 0 eps give
   QltT (Qabs (Qabs x - x)) eps.
   Proof: decidable Q-order sign split; Qabs_pos/Qabs_neg locate the
   absolute value; the core Q step reduces to "weak non-negativity
   (per-eps lower bound) implies |a| == a". *)
Lemma uabp7an_pt_tail : forall x eps : Q,
  QltT 0 eps -> QltT (- x) (eps / 2) -> QltT (Qabs (Qabs x - x)) eps.
Proof.
  intros x eps Heps Hneg.
  assert (HepsQ : 0 < eps) by (apply QltT_to_Qlt; exact Heps).
  assert (HnegQ : - x < eps / 2) by (apply QltT_to_Qlt; exact Hneg).
  apply Qlt_to_QltT.
  destruct (Qlt_le_dec x 0) as [Hx | Hx].
  - (* x < 0: |x| == -x; goal |-2x| == -2x < eps. *)
    assert (Hx' : x <= 0) by (apply Qlt_le_weak; exact Hx).
    rewrite (Qabs_neg x Hx').
    assert (Hsp : (- x - x)%Q == (- (2 * x))%Q) by ring.
    rewrite Hsp.
    assert (H2xpos : 0 < - (2 * x)).
    { assert (Hlt2 : x + x < 0 + 0)
        by (apply (Qplus_lt_compat x 0 x 0); exact Hx).
      assert (Hz1 : (0 + 0)%Q == 0%Q) by ring.
      rewrite Hz1 in Hlt2.
      assert (Hz2 : (x + x)%Q == (2 * x)%Q) by ring.
      rewrite Hz2 in Hlt2.
      assert (H0 : (- 0)%Q < (- (2 * x)))
        by (apply (Qopp_lt_compat (2 * x) 0); exact Hlt2).
      assert (Hzq0 : (- 0)%Q == 0%Q)
        by (apply qeqT_imp_qeq; exact uabp7an_qneg0).
      rewrite Hzq0 in H0.
      exact H0. }
    rewrite (Qabs_pos (- (2 * x)) (Qlt_le_weak _ _ H2xpos)).
    assert (Hz3 : (- (2 * x))%Q == ((- x) + (- x))%Q) by ring.
    rewrite Hz3.
    assert (Hfin : (- x) + (- x) < eps / 2 + eps / 2)
      by (apply (Qplus_lt_compat (- x) (eps / 2) (- x) (eps / 2)); exact HnegQ).
    assert (HsumE : eps / 2 + eps / 2 == eps) by field.
    rewrite HsumE in Hfin.
    exact Hfin.
  - (* x >= 0: |x| == x; the difference collapses to zero. *)
    rewrite (Qabs_pos x Hx).
    assert (Hzd : (x - x)%Q == 0%Q) by ring.
    rewrite Hzd.
    rewrite (Qabs_neg 0 (Qle_refl 0)).
    assert (Hzq0 : (- 0)%Q == 0%Q)
      by (apply qeqT_imp_qeq; exact uabp7an_qneg0).
    rewrite Hzq0.
    exact HepsQ.
Qed.

(* I.1 Main piece: unconditional abs non-negativity on the concrete
   layer (zero assumption slots beyond the statement premise). *)

Lemma uabp7an_core : forall a : Real,
  real_le real_zero a -> real_eq (real_abs a) a.
Proof.
  intros a H. destruct a as [u Hu]. destruct H as [Hlt | Heq].
  - (* Strictly positive branch: the witness e locates Qabs_pos pointwise,
       the difference collapses to zero. *)
    destruct Hlt as [e [He [N HN]]].
    unfold real_eq. intros eps Heps. exists N. intros n Hn.
    specialize (HN n Hn).
    change (QltT (Qabs (Qabs (u n) - u n)) eps).
    assert (HeQ : 0 < e) by (apply QltT_to_Qlt; exact He).
    assert (HNQ : e < u n - 0) by (apply QltT_to_Qlt; exact HN).
    assert (Hzq : (u n - 0)%Q == u n) by ring.
    rewrite Hzq in HNQ.
    assert (Hpos : 0 < u n) by exact (Qlt_trans 0 e (u n) HeQ HNQ).
    assert (Habs : Qabs (u n) == u n)
      by (apply Qabs_pos; apply Qlt_le_weak; exact Hpos).
    apply Qlt_to_QltT.
    assert (Hzd : (Qabs (u n) - u n)%Q == 0%Q) by (rewrite Habs; ring).
    rewrite Hzd.
    rewrite (Qabs_neg 0 (Qle_refl 0)).
    assert (Hzq0 : (- 0)%Q == 0%Q)
      by (apply qeqT_imp_qeq; exact uabp7an_qneg0).
    rewrite Hzq0.
    apply QltT_to_Qlt. exact Heps.
  - (* Weak branch real_eq: half-eps plus the Qabs_triangle double
       allowance. *)
    unfold real_eq. intros eps Heps.
    assert (Hhalf : QltT 0 (eps / 2))
      by (apply uabp7an_qlt_half; exact Heps).
    destruct (Heq (eps / 2)%Q Hhalf) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    change (QltT (Qabs (Qabs (u n) - u n)) eps).
    assert (HNQ : Qabs (0 - u n) < eps / 2) by (apply QltT_to_Qlt; exact HN).
    assert (Hzm : (0 - u n)%Q == (- u n)%Q) by ring.
    rewrite Hzm in HNQ.
    rewrite (Qabs_opp (u n)) in HNQ.
    apply Qlt_to_QltT.
    apply (Qle_lt_trans _ (Qabs (u n) + Qabs (u n)) _).
    + assert (Hsp : (Qabs (u n) - u n)%Q
                    == (Qabs (u n) + (- u n))%Q) by ring.
      rewrite Hsp.
      apply (Qle_trans _ (Qabs (Qabs (u n)) + Qabs (- u n))).
      * apply Qabs_triangle.
      * rewrite (Qabs_pos (Qabs (u n)) (Qabs_nonneg (u n))).
        rewrite (Qabs_opp (u n)).
        apply Qle_refl.
    + assert (HsumE : eps / 2 + eps / 2 == eps)
        by (apply qeqT_imp_qeq; apply uabp7an_half_add).
      rewrite <- HsumE.
      exact (Qplus_lt_compat (Qabs (u n)) (eps / 2)
                             (Qabs (u n)) (eps / 2) HNQ HNQ).
Qed.

(* Interface-field statement forms (le/abs/req from the instance
   RealEnhancedReal fields).  The unconditional
   "le zero a -> req (abs a) a" universal piece: the interface field
   abs_pos covers only the strict premise lt zero a; this piece weakens
   that premise to le zero a. *)
Lemma uabp7an_abs_nonneg_uncond : forall a : Real,
  le zero a -> req (abs a) a.
Proof. intros a H. exact (uabp7an_core a H). Qed.

(* I.2 Bridge 1 (abstract interface layer): the unconditional piece
   implies the interface per-eps abs_nonneg form (with the le zero a
   premise).  Stated on the global Real carrier (the interface class in
   this tree is unargumentized); derived from req_plus_le_lt_pos and the
   interface lt_le_iff/le_id_r. *)

Lemma uabp7an_uncond_to_eps : forall a : R,
  le zero a -> req (abs a) a ->
  forall eps : R, lt zero eps -> le zero (plus (abs a) eps).
Proof.
  intros a Hle Heq eps Heps.
  apply (lt_le_iff zero (plus (abs a) eps)). left.
  apply (req_plus_le_lt_pos (abs a) eps).
  - apply (le_id_r zero a (abs a) (req_sym (abs a) a Heq) Hle).
  - exact Heps.
Qed.

(* I.3 Bridge 2 (concrete layer): the Bishop per-eps non-negativity form
   implies the unconditional piece (reverse bridge).  Premise shape = the
   interface abs_nonneg field applied to a itself (forall eps > 0,
   le zero (a + eps)).  Route: take the quarter-constant witness; extract
   the pointwise lower bound (-a_n < eps/2) from each Or branch of
   real_le; close by the uabp7an_pt_tail sign split; the Q order is
   decidable, zero classical logic. *)

Lemma uabp7an_eps_to_uncond : forall a : Real,
  (forall eps : Real, lt zero eps -> le zero (plus a eps)) ->
  req (abs a) a.
Proof.
  intros a Hbis. destruct a as [u Hu].
  assert (Hcore : real_eq (real_abs (existT (fun u : nat -> Q => cauchy u) u Hu)) (existT (fun u : nat -> Q => cauchy u) u Hu)).
  { intros eps Heps.
    assert (HepsQ : 0 < eps) by (apply QltT_to_Qlt; exact Heps).
    assert (Hhalf : QltT 0 (eps / 2))
      by (apply uabp7an_qlt_half; exact Heps).
    assert (Hq2 : 0 < eps / 2)
      by (apply QltT_to_Qlt; apply uabp7an_qlt_half; exact Heps).
    assert (Hq4 : 0 < eps / 4).
    { assert (Hz : eps / 4 == eps / 2 / 2) by field.
      rewrite Hz.
      apply QltT_to_Qlt. apply uabp7an_qlt_half. exact Hhalf. }
    assert (Hq4T : QltT 0 (eps / 4)) by (apply Qlt_to_QltT; exact Hq4).
    assert (Hq42 : eps / 4 < eps / 2)
      by (apply QltT_to_Qlt; apply uabp7an_q4_lt_q2; exact Heps).
    (* Strict-positivity witness of the quarter-constant real
       (real_lt construction, half of eps/4). *)
    assert (Hltc : lt zero (real_const (eps / 4))).
    { assert (Hltc2 : real_lt real_zero (real_const (eps / 4))).
      { unfold real_lt. exists (eps / 4 / 2)%Q. split.
        - apply uabp7an_qlt_half. exact Hq4T.
        - exists 0%nat. intros n _.
          apply uabp7an_half_lt_m0. exact Hq4T. }
      exact Hltc2. }
    destruct (Hbis (real_const (eps / 4)) Hltc) as [Hb | Hb].
    - (* inl strict branch: e1 < a_n + eps/4 gives -a_n < eps/2. *)
      unfold real_le in Hb. destruct Hb as [e1 [He1 [N1 HN1]]].
      exists N1. intros n Hn. specialize (HN1 n Hn).
      change (QltT (Qabs (Qabs (u n) - u n)) eps).
      assert (HN1Q : e1 < u n + eps / 4 - 0) by (apply QltT_to_Qlt; exact HN1).
      assert (Hzq : (u n + eps / 4 - 0)%Q
                    == (u n + eps / 4)%Q) by ring.
      rewrite Hzq in HN1Q.
      apply QltT_to_Qlt in He1.
      assert (Hpos2 : 0 < u n + eps / 4)
        by exact (Qlt_trans 0 e1 (u n + eps / 4) He1 HN1Q).
      assert (Hneg0 : - (u n + eps / 4) < 0).
      { assert (H0 : - (u n + eps / 4) < (- 0))
          by (apply (Qopp_lt_compat 0 (u n + eps / 4)); exact Hpos2).
        assert (Hzq0 : (- 0)%Q == 0%Q)
          by (apply qeqT_imp_qeq; exact uabp7an_qneg0).
        rewrite Hzq0 in H0. exact H0. }
      assert (Hs : eps / 4 + -(u n + eps / 4) < eps / 4 + 0)
        by (apply (proj2 (Qplus_lt_r (- (u n + eps / 4)) 0 (eps / 4)));
            exact Hneg0).
      assert (Hzs : (eps / 4 + -(u n + eps / 4))%Q
                    == (- u n)%Q) by ring.
      rewrite Hzs in Hs.
      assert (Hzs2 : (eps / 4 + 0)%Q == (eps / 4)%Q) by ring.
      rewrite Hzs2 in Hs.
      assert (Hneg : - u n < eps / 2)
        by exact (Qlt_trans (- u n) (eps / 4) (eps / 2) Hs Hq42).
      apply (uabp7an_pt_tail (u n) eps Heps).
      apply Qlt_to_QltT. exact Hneg.
    - (* inr equality branch: |a_n + eps/4| < eps/4, lower-bound flip,
         then -a_n < eps/2. *)
      unfold real_eq in Hb.
      destruct (Hb (eps / 4)%Q Hq4T) as [N2 HN2].
      exists N2. intros n Hn. specialize (HN2 n Hn).
      change (QltT (Qabs (Qabs (u n) - u n)) eps).
      assert (HN2Q : Qabs (0 - (u n + eps / 4)) < eps / 4)
        by (apply QltT_to_Qlt; exact HN2).
      assert (Hsp0 : (0 - (u n + eps / 4))%Q
                     == (-(u n + eps / 4))%Q) by ring.
      rewrite Hsp0 in HN2Q.
      rewrite (Qabs_opp (u n + eps / 4)) in HN2Q.
      assert (HN2QT : QltT (Qabs (u n + eps / 4)) (eps / 4))
        by (apply Qlt_to_QltT; exact HN2Q).
      assert (Hlb : - (eps / 4) < u n + eps / 4)
        by (apply QltT_to_Qlt;
            exact (uabp7an_abs_lb (u n + eps / 4) (eps / 4) Hq4T HN2QT)).
      assert (Hs : -(eps / 4) + -(eps / 4) < -(eps / 4) + (u n + eps / 4))
        by (apply (proj2 (Qplus_lt_r (- (eps / 4)) (u n + eps / 4) (- (eps / 4))));
            exact Hlb).
      assert (Hs1 : (-(eps / 4) + -(eps / 4))%Q == (-(eps / 2))%Q) by field.
      rewrite Hs1 in Hs.
      assert (Hs2 : (-(eps / 4) + (u n + eps / 4))%Q
                    == u n) by ring.
      rewrite Hs2 in Hs.
      assert (Hneg : - u n < eps / 2).
      { assert (H0 : - u n < - (-(eps / 2)))
          by (apply (Qopp_lt_compat (-(eps / 2)) (u n)); exact Hs).
        rewrite Qopp_involutive in H0.
        exact H0. }
      apply (uabp7an_pt_tail (u n) eps Heps).
      apply Qlt_to_QltT. exact Hneg. }
  exact Hcore.
Qed.

End Uabp7anPiece.

(* ============================================================ *)
(* Part II. The lo/hi bridge family (uahlb): order facts of the  *)
(* half form half := inv_pos (plus one one) two_pos, boundedness *)
(* of its square, on the abstract interface.                     *)
(* ============================================================ *)

(* ---- Part 2.1: uahlb_le_neq_lt -- the Or encoding of "le plus
   disequality implies lt". ----
   Convention: the order le of the RealInterfaceEnhanced layer is encoded
   as Or (lt, Id); the Or encoding is analyzed branch-wise: the lt branch
   is taken directly; the eq branch contradicts the neq premise
   (Empty_set elimination, constructive, no classical logic). *)

Section UahlbBridgeOr.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Theorem uahlb_le_neq_lt : forall a b : R,
  Or (lt a b) (Id a b) -> Not (Id a b) -> lt a b.
Proof.
  intros a b Hle Hneq.
  destruct Hle as [Hlt | Heq].
  - exact Hlt.
  - destruct (Hneq Heq).
Qed.

End UahlbBridgeOr.

(* ---- Part 2.2: uahlb_le_abs_neq_lt -- abstract le plus disequality
   implies lt. ----
   The abstract le has no branch-decomposition field; the case analysis
   goes through the decidable-order face ord_le_dec at the (b, a) slot:
   the le b a branch yields Id a b with le a b by le_antisym, colliding
   with the neq premise (Empty_set elimination); the non-le branch yields
   lt b a by not_le_lt, flipped.  Constructive case analysis, no classical
   logic. *)

Section UahlbBridgeLe.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

(* Projection aliases: take the fields field-by-field through
   match Build_DecidableOrder, guarding against field-name shadowing. *)
Definition uahlb_ord_dec : forall a b : R, Or (le a b) (Not (le a b)) :=
  match DO with
  | Build_DecidableOrder _ old _ _ _ _ => old
  end.

Definition uahlb_not_le_lt : forall a b : R, Not (le a b) -> lt b a :=
  match DO with
  | Build_DecidableOrder _ _ _ _ nll _ => nll
  end.

Theorem uahlb_le_abs_neq_lt : forall a b : R,
  le a b -> Not (Id a b) -> lt a b.
Proof.
  intros a b Hle Hneq.
  destruct (uahlb_ord_dec b a) as [Hle' | Hnle'].
  - destruct (Hneq (le_antisym a b Hle Hle')).
  - exact (uahlb_not_le_lt b a Hnle').
Qed.

End UahlbBridgeLe.

(* ---- Part 2.3: uahlb_delta_star_bounded_half -- the full-premise form
   of delta* in (0,1). ----
   half := inv_pos (plus one one) two_pos (positivity by two_pos and
   inv_pos_pos); half2 := mult half half (the abstract shape of the
   delta* := lo^2 definition slot).  First uahlb_half2_le_one and
   uahlb_half2_neq_one, then assembled through the uahlb_eq_dec
   auxiliary. *)

Section UahlbHalfStar.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

(* eq_dec projection alias (the same match-projection recipe as
   uahlb_ord_dec). *)
Definition uahlb_eq_dec : forall a b : R, Or (Id a b) (Not (Id a b)) :=
  match DO with
  | Build_DecidableOrder _ _ _ ed _ _ => ed
  end.

Let half := inv_pos (plus one one) two_pos.
Let half2 := mult half half.

(* Proof material (the doubling identities of the half):
   0 < half (inv_pos_pos at two_pos); 0 < half2 (mult_positive);
   half2 + half2 = half (half_twice half); half + half = 1 (mult_one and
   half_twice one); 1 = (half2 + half2) + (half2 + half2) (identity
   rearrangement).  The next two pieces consume exactly this family. *)

Lemma uahlb_half2_le_one : le half2 one.
Proof.
  assert (Lh : le zero half2).
  { exact (lt_le_iff zero half2
             (@inl (lt zero half2) (Id zero half2)
                (mult_positive half half
                   (inv_pos_pos (plus one one) two_pos)
                   (inv_pos_pos (plus one one) two_pos)))). }
  assert (L1 : le half2 (plus half2 half2)).
  { exact (le_plus_nonneg_r half2 half2 Lh). }
  assert (L2 : le half2 half).
  { exact (le_id_r half2 (plus half2 half2) half (half_twice half) L1). }
  assert (Lh2 : le zero half).
  { exact (lt_le_iff zero half
             (@inl (lt zero half) (Id zero half)
                (inv_pos_pos (plus one one) two_pos))). }
  assert (L3 : le half (plus half half)).
  { exact (le_plus_nonneg_r half half Lh2). }
  exact (le_trans half2 half one L2
           (le_id_r half (plus half half) one
              (id_trans (id_cong (fun x => plus x x)
                          (id_sym (mult_one half)))
                 (half_twice one))
              L3)).
Qed.

Lemma uahlb_half2_neq_one : Not (Id half2 one).
Proof.
  intro Hid.
  assert (Hone2 : Id one (plus (plus half2 half2) (plus half2 half2))).
  { exact (id_trans
             (id_sym (id_trans (id_cong (fun x => plus x x)
                          (id_sym (mult_one half)))
                        (half_twice one)))
             (id_sym (id_cong (fun x => plus x x) (half_twice half)))). }
  assert (Hfour : Id one (plus (plus one one) (plus one one))).
  { exact (id_trans Hone2
             (id_cong (fun x => plus (plus x x) (plus x x)) Hid)). }
  assert (Hstep3 : Id zero
             (plus (plus (plus one one) (plus one one)) (opp one))).
  { exact (id_trans (id_sym (plus_opp one))
             (id_cong (fun x => plus x (opp one)) Hfour)). }
  assert (Hinner : Id (plus (plus one one) (opp one)) one).
  { exact (id_trans (id_sym (plus_assoc one one (opp one)))
             (id_trans (id_cong (fun w => plus one w) (plus_opp one))
                (plus_zero one))). }
  assert (Hthree : Id zero (plus (plus one one) one)).
  { exact (id_trans Hstep3
             (id_trans
                (id_sym (plus_assoc (plus one one) (plus one one)
                          (opp one)))
                (id_cong (fun w => plus (plus one one) w) Hinner))). }
  exact (lt_irrefl zero
           (lt_id_r zero (plus (plus one one) one) zero (id_sym Hthree)
              (plus_positive (plus one one) one two_pos one_pos))).
Qed.

(* uahlb_delta_star_bounded_half: the conjunction 0 < half2 and
   half2 < 1.  The half2 < 1 branch: case analysis by eq_dec rebuilds the
   Or encoding of le -- the Id branch directly (inr); the disequality
   branch lifts to lt via uahlb_le_abs_neq_lt (inl); then
   uahlb_le_neq_lt closes: the lt branch directly, the Id branch
   contradicts uahlb_half2_neq_one.  The 0 < half2 branch:
   mult_positive. *)
Theorem uahlb_delta_star_bounded_half :
  And (lt zero half2) (lt half2 one).
Proof.
  assert (Hneq : Not (Id half2 one)).
  { exact uahlb_half2_neq_one. }
  assert (Hle1 : le half2 one).
  { exact uahlb_half2_le_one. }
  assert (O : Or (lt half2 one) (Id half2 one)).
  { destruct (uahlb_eq_dec half2 one) as [Hid | Hneq'].
    - exact (@inr (lt half2 one) (Id half2 one) Hid).
    - exact (@inl (lt half2 one) (Id half2 one)
               (uahlb_le_abs_neq_lt half2 one Hle1 Hneq')). }
  split.
  - exact (mult_positive half half
             (inv_pos_pos (plus one one) two_pos)
             (inv_pos_pos (plus one one) two_pos)).
  - exact (uahlb_le_neq_lt half2 one O Hneq).
Qed.

End UahlbHalfStar.

(* ============================================================ *)
(* Part III. The P7BoundedSoftmaxDeep outlet theorems:           *)
(* instantiation, independent re-proof, and the three forms of   *)
(* the sum-swap identity (uaft family).                          *)
(* ============================================================ *)

(* ---- Part 3.1: the scale 1 <= hi^2 and the factor-reciprocal
   (nine-argument premise section). ---- *)

Section UaftScale.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

(* uaft_one_le_hi_sq_one: the instance of p7d_one_le_hi_sq at
   temperature := 1 and spread := 1 (one_pos supplies both positivity
   slots; invT := inv_pos one one_pos; the exponential family stays
   abstract -- the library carries no concrete real exponential). *)
Theorem uaft_one_le_hi_sq_one :
  forall (expf : R -> R) (expf_pos : forall x : R, lt zero (expf x))
         (expf_zero : Id (expf zero) one)
         (expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b)))
         (expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b)),
  le one (mult (expf (mult (inv_pos one one_pos) one))
               (expf (mult (inv_pos one one_pos) one))).
Proof.
  intros expf expf_pos expf_zero expf_plus expf_mono_lt.
  exact (p7d_one_le_hi_sq one one_pos one one_pos expf expf_pos
           expf_zero expf_plus expf_mono_lt).
Qed.

(* uaft_one_le_hi_sq_indep: an independent re-proof of the same
   conclusion as p7d_one_le_hi_sq -- first the identity chain
   lo * hi = one (expf_plus, distrib, plus_comm, plus_opp, mult_zero,
   expf_zero), then the lo < hi monotone chain (lt_mult_compat,
   mult_comm, lt_id_l) with le_mult_compat_r, yielding 1 <= hi * hi;
   the source-module pieces bs_lo_hi_eq / bs_lo_lt_hi are not consumed. *)
Theorem uaft_one_le_hi_sq_indep :
  forall (temp : R) (temp_pos : lt zero temp) (Delta : R) (Delta_pos : lt zero Delta)
         (expf : R -> R) (expf_pos : forall x : R, lt zero (expf x))
         (expf_zero : Id (expf zero) one)
         (expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b)))
         (expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b)),
  le one (mult (expf (mult (inv_pos temp temp_pos) Delta))
               (expf (mult (inv_pos temp temp_pos) Delta))).
Proof.
  intros temp temp_pos Delta Delta_pos expf expf_pos expf_zero expf_plus expf_mono_lt.
  assert (Hlhi : Id (mult (expf (mult (inv_pos temp temp_pos) (opp Delta)))
                          (expf (mult (inv_pos temp temp_pos) Delta))) one).
  { exact (id_trans (id_sym (expf_plus (mult (inv_pos temp temp_pos) (opp Delta))
                                       (mult (inv_pos temp temp_pos) Delta)))
             (id_trans (id_cong expf (id_sym (distrib (inv_pos temp temp_pos)
                                                     (opp Delta) Delta)))
             (id_trans (id_cong expf (id_cong (fun w : R => mult (inv_pos temp temp_pos) w)
                                    (plus_comm (opp Delta) Delta)))
             (id_trans (id_cong expf (id_cong (fun w : R => mult (inv_pos temp temp_pos) w)
                                    (plus_opp Delta)))
                       (id_trans (id_cong expf (mult_zero (inv_pos temp temp_pos)))
                                 expf_zero))))). }
  assert (Hopplt : lt (opp Delta) Delta).
  { exact (le_lt_trans (opp Delta) zero Delta
             (le_id_r (opp Delta) (opp zero) zero opp_zero_t13
                (opp_le_compat zero Delta (lt_le_iff zero Delta (inl Delta_pos))))
             Delta_pos). }
  assert (Hlohi : lt (expf (mult (inv_pos temp temp_pos) (opp Delta)))
                     (expf (mult (inv_pos temp temp_pos) Delta))).
  { apply (expf_mono_lt (mult (inv_pos temp temp_pos) (opp Delta))
                        (mult (inv_pos temp temp_pos) Delta)).
    exact (lt_id_l (mult (inv_pos temp temp_pos) (opp Delta))
                   (mult (opp Delta) (inv_pos temp temp_pos))
                   (mult (inv_pos temp temp_pos) Delta)
                   (mult_comm (inv_pos temp temp_pos) (opp Delta))
                   (lt_id_r (mult (opp Delta) (inv_pos temp temp_pos))
                            (mult Delta (inv_pos temp temp_pos))
                            (mult (inv_pos temp temp_pos) Delta)
                            (mult_comm Delta (inv_pos temp temp_pos))
                            (lt_mult_compat (opp Delta) Delta
                               (inv_pos temp temp_pos)
                               (inv_pos_pos temp temp_pos) Hopplt))). }
  apply (le_trans _ (mult (expf (mult (inv_pos temp temp_pos) Delta))
                          (expf (mult (inv_pos temp temp_pos) (opp Delta))))).
  - exact (le_id_l one (mult (expf (mult (inv_pos temp temp_pos) Delta))
                             (expf (mult (inv_pos temp temp_pos) (opp Delta))))
             (mult (expf (mult (inv_pos temp temp_pos) Delta))
                   (expf (mult (inv_pos temp temp_pos) (opp Delta))))
             (id_sym (id_trans (mult_comm (expf (mult (inv_pos temp temp_pos) Delta))
                                          (expf (mult (inv_pos temp temp_pos) (opp Delta))))
                               Hlhi))
             (le_refl (mult (expf (mult (inv_pos temp temp_pos) Delta))
                            (expf (mult (inv_pos temp temp_pos) (opp Delta)))))). 
  - exact (le_mult_compat_r (expf (mult (inv_pos temp temp_pos) Delta))
               (expf (mult (inv_pos temp temp_pos) (opp Delta)))
               (expf (mult (inv_pos temp temp_pos) Delta))
               (lt_le_iff zero (expf (mult (inv_pos temp temp_pos) Delta))
                          (inl (expf_pos (mult (inv_pos temp temp_pos) Delta))))
               (lt_le_iff (expf (mult (inv_pos temp temp_pos) (opp Delta)))
                          (expf (mult (inv_pos temp temp_pos) Delta))
                          (inl Hlohi))).
Qed.

(* uaft_factor_over_hi_one: the instance of p7d_factor_over_hi at
   temperature := 1 -- the factor-reciprocal identity
   e^{a/T} * (e^{Delta/T})^{-1} = e^{(a - Delta)/T}; the hi positivity
   premise is supplied by bs_hi_pos at one/one. *)
Theorem uaft_factor_over_hi_one :
  forall (a b : R) (expf : R -> R)
         (expf_pos : forall x : R, lt zero (expf x))
         (expf_zero : Id (expf zero) one)
         (expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b))),
  Id (mult (expf (mult (inv_pos one one_pos) a))
           (inv_pos (expf (mult (inv_pos one one_pos) one))
                    (AttnDoeblin.bs_hi_pos one one_pos one expf expf_pos)))
     (expf (mult (inv_pos one one_pos) (plus a (opp one)))).
Proof.
  intros a b expf expf_pos expf_zero expf_plus.
  exact (p7d_factor_over_hi one one_pos one a b expf expf_pos expf_zero expf_plus).
Qed.

End UaftScale.

(* ---- Part 3.2: the singleton non-emptiness, both directions
   (nR > 0 and enum non-empty). ----
   In the source module's outlet face the reverse piece
   p7d_nR_pos_gives_enum_nonempty needs no sum instance, while the
   forward piece p7d_enum_nonempty_gives_nR_pos needs a universal sum
   slot; this piece supplies the concrete shapes on the singleton. *)

Section UaftTail.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.

(* uaft_singleton_nR_pos: nat_to_R > 0 on the singleton carrier --
   length (s :: nil) definitionally reduces to S (length nil) and matches
   the universal AttnDoeblin.nat_to_R_pos directly. *)
Theorem uaft_singleton_nR_pos : forall s : S,
  lt zero (AttnDoeblin.nat_to_R (length (s :: nil))).
Proof.
  intro s.
  exact (AttnDoeblin.nat_to_R_pos (length (nil : list S))).
Qed.

(* uaft_singleton_nonempty_hand: an independent re-proof -- from
   Id (s :: nil) nil via the length map to Id one zero, contradicting
   one_pos (through lt_id_l into lt_irrefl). *)
Theorem uaft_singleton_nonempty_hand : forall s : S, Not (Id (s :: nil) nil).
Proof.
  intros s H.
  assert (Hone0 : Id one zero).
  { exact (id_trans (id_sym (plus_zero one))
             (id_cong (fun l : list S => AttnDoeblin.nat_to_R (length l)) H)). }
  exact (lt_irrefl one (lt_id_l one zero one Hone0 one_pos)).
Qed.

(* uaft_singleton_nonempty_via_mother: the same statement through
   p7d_nR_pos_gives_enum_nonempty at the singleton carrier -- an
   independent proof alongside uaft_singleton_nonempty_hand. *)
Theorem uaft_singleton_nonempty_via_mother : forall s : S, Not (Id (s :: nil) nil).
Proof.
  intro s.
  exact (p7d_nR_pos_gives_enum_nonempty (s :: nil)
           (AttnDoeblin.nat_to_R_pos (length (nil : list S)))).
Qed.

End UaftTail.

(* ---- Part 3.3: the sum-swap identity in three forms (explicit
   universal / carrier identity / singleton). ----
   Background: the eight-field SumOver instance cannot be constructed
   (the zero_nonneg universal slot needs enum-surjectivity data), so the
   swap identity is argued in three forms: the explicit universal form,
   the carrier identity, and the singleton computation. *)

Section UaftCarrier.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.

(* uaft_swap_of_sum_eq_list_explicit: the universal form of the source
   module's p7d_swap_of_sum_eq_list -- the sum instance SO, the enum and
   the sum_eq_list certificate are lifted from section Variables to
   explicit premises, and the statement holds for every f. *)
Theorem uaft_swap_of_sum_eq_list_explicit :
  forall (SO : SumOver RI SS) (enum : list S)
         (sum_eq_list : forall g : S -> R,
            Id (@sum_over_S RI SS SO g) (AttnDoeblin.bs_list_sum g enum))
         (f : S -> S -> R),
  Id (@sum_over_S RI SS SO (fun s : S => @sum_over_S RI SS SO (fun s' : S => f s s')))
     (@sum_over_S RI SS SO (fun s' : S => @sum_over_S RI SS SO (fun s : S => f s s'))).
Proof.
  intros SO enum sum_eq_list f.
  exact (p7d_swap_of_sum_eq_list enum sum_eq_list f).
Qed.

(* uaft_swap_list_carrier_id: with the bs_list_sum fold as the summation
   carrier, the swap identity is the list-Fubini identity (through
   p7d_lsum_fubini_gen); no SumOver instance is needed. *)
Theorem uaft_swap_list_carrier_id :
  forall (enum : list S) (f : S -> S -> R),
  Id (AttnDoeblin.bs_list_sum
        (fun s : S => AttnDoeblin.bs_list_sum (fun s' : S => f s s') enum) enum)
     (AttnDoeblin.bs_list_sum
        (fun s' : S => AttnDoeblin.bs_list_sum (fun s : S => f s s') enum) enum).
Proof.
  intros enum f.
  exact (p7d_lsum_fubini_gen f enum enum).
Qed.

(* uaft_swap_singleton_carrier: at the singleton carrier (szero :: nil)
   the inner and outer folds definitionally reduce to the same form
   (id_refl, no lemma). *)
Theorem uaft_swap_singleton_carrier :
  forall f : S -> S -> R,
  Id (AttnDoeblin.bs_list_sum
        (fun s : S => AttnDoeblin.bs_list_sum (fun s' : S => f s s') (szero :: nil))
        (szero :: nil))
     (AttnDoeblin.bs_list_sum
        (fun s' : S => AttnDoeblin.bs_list_sum (fun s : S => f s s') (szero :: nil))
        (szero :: nil)).
Proof.
  intro f.
  exact id_refl.
Qed.

End UaftCarrier.

(* ============================================================ *)
(* Part IV. The Paper7Ablation outlet theorems: universal copies *)
(* and the constructive kappa package (uabp7 family).            *)
(* ============================================================ *)

(* ---- Part 4.1: kappa-selector supply copies (the delta* face and the
   1 - delta* face).  The section preamble matches the upstream
   P7aKappa/P7aExpf sections (implicit interface context plus the base
   instance declaration). ---- *)
Section P7aMirrorKappa.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

(* uabp7_delta_star_pos_mirror: the universal copy of p7a_delta_star_pos
   (outlet without a decidable-order argument). *)
Theorem uabp7_delta_star_pos_mirror :
  forall lo : R, lt zero lo -> lt zero (mult lo lo).
Proof.
  intros lo Hlo.
  exact (mult_positive lo lo Hlo Hlo).
Qed.

(* uabp7_delta_star_pos_half: p7a_delta_star_pos at lo := the half
   (constructive instance). *)
Theorem uabp7_delta_star_pos_half :
  lt zero (mult (inv_pos (plus one one) two_pos)
                (inv_pos (plus one one) two_pos)).
Proof.
  exact (mult_positive (inv_pos (plus one one) two_pos)
           (inv_pos (plus one one) two_pos)
           (inv_pos_pos (plus one one) two_pos)
           (inv_pos_pos (plus one one) two_pos)).
Qed.

(* uabp7_omd_pos_mirror: the universal copy of p7a_omd_pos (the upstream
   proof does not use lo_pos, so the outlet carries no such premise; the
   outlet carries the decidable-order argument, applied with the fully
   explicit @-form). *)
Theorem uabp7_omd_pos_mirror :
  forall lo : R, lt (mult lo lo) one ->
    lt zero (minus one (mult lo lo)).
Proof.
  intros lo Hds.
  exact (@p7a_omd_pos RI DO lo Hds).
Qed.

(* uabp7_omd_lt_one_mirror: the universal copy of p7a_omd_lt_one. *)
Theorem uabp7_omd_lt_one_mirror :
  forall lo : R, lt zero lo -> lt (minus one (mult lo lo)) one.
Proof.
  intros lo Hlo.
  exact (@p7a_omd_lt_one RI DO lo Hlo).
Qed.

(* uabp7_omd_lt_one_half: p7a_omd_lt_one at the half (constructive
   instance; the kappa = 3/4 upper bound). *)
Theorem uabp7_omd_lt_one_half :
  lt (minus one (mult (inv_pos (plus one one) two_pos)
                      (inv_pos (plus one one) two_pos))) one.
Proof.
  exact (@p7a_omd_lt_one RI DO (inv_pos (plus one one) two_pos)
           (inv_pos_pos (plus one one) two_pos)).
Qed.

(* uabp7_expf_wd_mirror: the interface copy of p7a_expf_wd (congruence
   needs no independent assumption). *)
Theorem uabp7_expf_wd_mirror :
  forall (expf : R -> R)
         (expf_pos : forall x : R, lt zero (expf x))
         (expf_zero : Id (expf zero) one)
         (expf_plus : forall a b : R,
                        Id (expf (plus a b)) (mult (expf a) (expf b)))
         (a b : R), Id a b -> Id (expf a) (expf b).
Proof.
  intros expf expf_pos expf_zero expf_plus a b Hab.
  assert (He := expf_pos (opp b)).
  assert (Ha1 : Id (mult (expf a) (expf (opp b))) one).
  { apply (id_trans (id_sym (expf_plus a (opp b)))).
    apply (id_trans (id_cong expf
             (id_trans (id_cong (fun x => plus x (opp b)) Hab)
                       (plus_opp b)))).
    exact expf_zero. }
  assert (Hb1 : Id (mult (expf b) (expf (opp b))) one).
  { apply (id_trans (id_sym (expf_plus b (opp b)))).
    apply (id_trans (id_cong expf (plus_opp b)) expf_zero). }
  apply (mult_cancel_l (expf (opp b)) (expf a) (expf b) He).
  apply (id_trans (id_trans (mult_comm (expf (opp b)) (expf a)) Ha1)
                  (id_sym (id_trans (mult_comm (expf (opp b)) (expf b)) Hb1))).
Qed.

End P7aMirrorKappa.

(* ============================================================ *)
(* Part 4.2: the kappa := 1 - delta* in (0,1) premise assembly (the
   paper Section 6.3 reference face).
   Aliases: invT := inv_pos temp temp_pos, lo := expf (invT * -Delta),
   hi := expf (invT * Delta), delta_star := lo * lo -- isomorphic to the
   BoundedSoftmax aliases of AttnDoeblin.  Route: six basic facts first
   (uabp7_kappa_lo_pos/hi_pos/opp_lt/lo_lt_hi/lo_hi_eq/ds_lt_one, the
   instance forms of the upstream bs_lo_pos/bs_opp_lt/bs_lo_lt_hi/
   bs_lo_hi_eq), then the upstream p7a_omd_pos/p7a_omd_lt_one applied
   with the fully explicit @-form, closed by the Set-layer And as the
   premise conjunction Corollary uabp7_kappa_in01_package (the statement
   is literally "0 < 1 - delta* and 1 - delta* < 1").
   Substitution notes: lt_id_r_loc and lt_id_r have the same shape, the
   latter is used throughout; uabp7_kappa_opp_lt avoids the
   opp_le_compat-plus-opp-zero route and takes the two-step route
   lt_zero_opp + lt_le_iff + le_lt_trans; both substitutions avoid extra
   Requires. *)
(* ------------------------------------------------------------ *)
(* Honest premise-face declaration for this section: the nine section
   Variables -- temp/temp_pos/Delta/Delta_pos (data and positivity
   certificates) and expf/expf_pos/expf_zero/expf_plus/expf_mono_lt (the
   five exponential-interface slots) -- mirror the interface face of the
   upstream P7aKappa/P7aExpf sections; every slot is genuinely consumed
   by the proofs of this section (no dead slot).  Discharge is blocked by
   two facts: (1) the in-tree concrete Cauchy exponential (S07) is not in
   this piece's dependency face, and adding it would hit a fresh
   red-line; (2) the instances use the upstream p7a_omd_pos /
   p7a_omd_lt_one, which need a DecidableOrder instance, and the library
   carries no concrete DecidableOrder instance for Real (decidability of
   the order is the blocked LPO-family threshold).  They stay honest
   explicit premise obligations, not disguised admits. *)
(* ------------------------------------------------------------ *)
Section P7aKappaPackage.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

Variable temp : R.
Variable temp_pos : lt zero temp.
Variable Delta : R.
Variable Delta_pos : lt zero Delta.
Variable expf : R -> R.
Variable expf_pos : forall x : R, lt zero (expf x).
Variable expf_zero : Id (expf zero) one.
Variable expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b)).
Variable expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b).

(* Alias face: isomorphic to the BoundedSoftmax aliases of AttnDoeblin. *)
Let invT := inv_pos temp temp_pos.
Let lo := expf (mult invT (opp Delta)).
Let hi := expf (mult invT Delta).
Let delta_star := mult lo lo.

(* uabp7_kappa_lo_pos: 0 < lo (the instance form of bs_lo_pos, one step
   by expf_pos). *)
Theorem uabp7_kappa_lo_pos : lt zero lo.
Proof.
  exact (expf_pos (mult invT (opp Delta))).
Qed.

(* uabp7_kappa_hi_pos: 0 < hi (the instance form of bs_hi_pos). *)
Theorem uabp7_kappa_hi_pos : lt zero hi.
Proof.
  exact (expf_pos (mult invT Delta)).
Qed.

(* uabp7_kappa_opp_lt: -Delta < Delta (the instance form of bs_opp_lt;
   the two-step route lt_zero_opp + lt_le_iff + le_lt_trans, with no
   dependency on the opp-zero identity). *)
Theorem uabp7_kappa_opp_lt : lt (opp Delta) Delta.
Proof.
  exact (le_lt_trans (opp Delta) zero Delta
           (lt_le_iff (opp Delta) zero (inl (lt_zero_opp Delta Delta_pos)))
           Delta_pos).
Qed.

(* uabp7_kappa_lo_lt_hi: lo < hi (the instance form of bs_lo_lt_hi; a
   four-step chain: expf_mono_lt + lt_id_l + lt_id_r + lt_mult_compat,
   inv_pos_pos supplying the invT positivity). *)
Theorem uabp7_kappa_lo_lt_hi : lt lo hi.
Proof.
  apply (expf_mono_lt (mult invT (opp Delta)) (mult invT Delta)).
  apply (lt_id_l _ (mult (opp Delta) invT) _ (mult_comm invT (opp Delta))).
  apply (lt_id_r _ _ _ (mult_comm Delta invT)).
  exact (lt_mult_compat (opp Delta) Delta invT (inv_pos_pos temp temp_pos)
           uabp7_kappa_opp_lt).
Qed.

(* uabp7_kappa_lo_hi_eq: lo * hi = one (the instance form of
   bs_lo_hi_eq; the expf additive core). *)
Theorem uabp7_kappa_lo_hi_eq : Id (mult lo hi) one.
Proof.
  apply (id_trans (id_sym (expf_plus (mult invT (opp Delta)) (mult invT Delta)))).
  apply (id_trans (id_cong expf (id_sym (distrib invT (opp Delta) Delta)))).
  apply (id_trans (id_cong expf (id_cong (fun w => mult invT w)
                 (id_trans (plus_comm (opp Delta) Delta) (plus_opp Delta))))).
  exact (id_trans (id_cong expf (mult_zero invT)) expf_zero).
Qed.

(* uabp7_kappa_ds_lt_one: delta* := lo * lo < 1 (the instance form of
   bs_delta_star_lt_one). *)
Theorem uabp7_kappa_ds_lt_one : lt delta_star one.
Proof.
  apply (lt_id_r _ _ _ uabp7_kappa_lo_hi_eq).
  apply (lt_id_r _ _ _ (mult_comm hi lo)).
  exact (lt_mult_compat lo hi lo uabp7_kappa_lo_pos uabp7_kappa_lo_lt_hi).
Qed.

(* uabp7_kappa_omd_pos_inst: p7a_omd_pos fully applied, premised on
   delta_star < 1 (that is, 0 < 1 - delta_star). *)
Theorem uabp7_kappa_omd_pos_inst : lt zero (minus one delta_star).
Proof.
  exact (@p7a_omd_pos RI DO lo uabp7_kappa_ds_lt_one).
Qed.

(* uabp7_kappa_omd_lt_one_inst: p7a_omd_lt_one fully applied, premised
   on 0 < lo (1 - delta* < 1). *)
Theorem uabp7_kappa_omd_lt_one_inst : lt (minus one delta_star) one.
Proof.
  exact (@p7a_omd_lt_one RI DO lo uabp7_kappa_lo_pos).
Qed.

(* uabp7_kappa_in01_package (closing): the premise conjunction for
   kappa := 1 - delta* in (0,1).  The statement is literally
   "0 < 1 - delta* and 1 - delta* < 1" (Set-layer And). *)
Corollary uabp7_kappa_in01_package :
  And (lt zero (minus one delta_star)) (lt (minus one delta_star) one).
Proof.
  exact (pair uabp7_kappa_omd_pos_inst uabp7_kappa_omd_lt_one_inst).
Qed.

End P7aKappaPackage.

(* ============================================================ *)
(* Part 4.3: the bounded-softmax upper-bound piece p7a_lo_lt_one at
   temp := one, Delta := one -- the concrete instance face (mirroring
   the upstream P7aSoftBound shape).
   Chain: one_pos + inv_pos_pos + lt_zero_opp.  Three pieces:
   uabp7_sb_one_lo_lt_one is the universal invT copy at one/one (the
   discharged order Delta -> Delta_pos -> expf -> expf_zero ->
   expf_mono_lt -> invT -> Hin; temp is unused by the upstream slot and
   therefore carries no such argument); uabp7_sb_one_lo_lt_one_instant
   is the instance at invT := inv_pos one one_pos;
   uabp7_sb_one_lo_lt_one_chain is the independent four-step chain
   (zero upstream consumption, aligned with the proof structure of the
   upstream p7a_lo_lt_one). *)
(* ------------------------------------------------------------ *)
(* Honest premise-face declaration: expf/expf_zero/expf_mono_lt are the
   exponential-interface slots (the same shape as the upstream section),
   genuinely consumed by all three theorems; the in-tree concrete Cauchy
   exponential is not in this piece's dependency face, so discharge is
   blocked; they stay honest explicit premise obligations. *)
(* ------------------------------------------------------------ *)
Section P7aSbInst.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Variable expf : R -> R.
Variable expf_zero : Id (expf zero) one.
Variable expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b).

(* uabp7_sb_one_lo_lt_one: the instance copy of p7a_lo_lt_one at
   temp := one, Delta := one. *)
Theorem uabp7_sb_one_lo_lt_one : forall invT : R,
  lt zero invT -> lt (expf (mult invT (opp one))) one.
Proof.
  intros invT Hin.
  assert (Hond := lt_zero_opp one one_pos).
  assert (Hm : lt (mult (opp one) invT) zero).
  { apply (lt_id_r (mult (opp one) invT) (mult zero invT) zero
             (id_trans (mult_comm zero invT) (mult_zero invT))).
    exact (lt_mult_compat (opp one) zero invT Hin Hond). }
  apply (lt_id_r (expf (mult invT (opp one))) (expf zero) one expf_zero).
  apply (expf_mono_lt (mult invT (opp one)) zero).
  apply (lt_id_l (mult invT (opp one)) (mult (opp one) invT) zero
                   (mult_comm invT (opp one))).
  exact Hm.
Qed.

(* uabp7_sb_one_lo_lt_one_instant: p7a_lo_lt_one_instant at one/one
   (one_pos supplies both positivity slots; invT := inv_pos one
   one_pos). *)
Theorem uabp7_sb_one_lo_lt_one_instant :
  lt (expf (mult (inv_pos one one_pos) (opp one))) one.
Proof.
  exact (p7a_lo_lt_one_instant one one_pos one one_pos
           expf expf_zero expf_mono_lt).
Qed.

(* uabp7_sb_one_lo_lt_one_chain (the independent four-step chain, zero
   upstream consumption): lt_zero_opp + lt_mult_compat + expf_mono_lt +
   expf_zero. *)
Theorem uabp7_sb_one_lo_lt_one_chain :
  lt (expf (mult (inv_pos one one_pos) (opp one))) one.
Proof.
  assert (Hond := lt_zero_opp one one_pos).
  assert (Hm : lt (mult (opp one) (inv_pos one one_pos)) zero).
  { apply (lt_id_r (mult (opp one) (inv_pos one one_pos))
             (mult zero (inv_pos one one_pos)) zero
             (id_trans (mult_comm zero (inv_pos one one_pos))
                       (mult_zero (inv_pos one one_pos)))).
    exact (lt_mult_compat (opp one) zero (inv_pos one one_pos)
             (inv_pos_pos one one_pos) Hond). }
  apply (lt_id_r (expf (mult (inv_pos one one_pos) (opp one)))
           (expf zero) one expf_zero).
  apply (expf_mono_lt (mult (inv_pos one one_pos) (opp one)) zero).
  apply (lt_id_l (mult (inv_pos one one_pos) (opp one))
           (mult (opp one) (inv_pos one one_pos)) zero
           (mult_comm (inv_pos one one_pos) (opp one))).
  exact Hm.
Qed.

End P7aSbInst.

(* ============================================================ *)
(* Part V. The Cauchy-real instance realizations of p7a_expf_wd  *)
(* and p7a_expf_mono_le (the s1inst family).                     *)
(* ============================================================ *)

(* ---- V.1: continuity of the exponential at zero (the congruence step
   of the assembly chain). ----
   x == 0 implies e^x == 1.  Proved from the S03 primitives alone,
   without consuming cauchy_real_exp_wd. *)
Lemma s1inst_exp_cong_zero : forall x : Real,
  real_eq x real_zero -> real_eq (cauchy_real_exp x) real_one.
Proof.
  intros x Hx. destruct x as [u Hu].
  unfold real_eq in Hx |- *.
  intros eps Heps.
  destruct (real_norm_bounded (existT (fun s : Qseq => cauchy s) u Hu))
    as [M [HMpos HM]].
  assert (HMnonnegT : QleT' 0 M) by (apply qltT_leT'; exact HMpos).
  destruct (exp_series_arch M HMnonnegT) as [C [HC1 HC]].
  assert (HCposT : QltT 0 C).
  { apply (qltT_leT'_ltT 0 1 C). exact qltT_0_1. exact HC1. }
  assert (HCpos : Qlt 0 C) by (apply QltT_to_Qlt; exact HCposT).
  assert (HCnonneg : Qle 0 C) by (apply (Qlt_le_weak 0 C); exact HCpos).
  assert (HepsC : QltT 0 (eps / (2 * C))).
  { apply (qltT_div_pos eps (2 * C)).
    - exact Heps.
    - apply (qmult_ltT_0_compat 2 C). exact qltT_0_2. exact HCposT. }
  destruct (Hx (eps / (2 * C))%Q HepsC) as [N1 HN1].
  exists N1. intros n Hn.
  cbn [projT1] in HN1.
  simpl.
  (* Goal: [QltT (Qabs (exp_partial n (u n) - 1)) eps]. *)
  assert (Hshape : QeqT (Qabs (exp_partial n (u n) - exp_partial n 0))
                        (Qabs (exp_partial n (u n) - 1))).
  { apply qeq_imp_qeqT.
    setoid_rewrite (qeqT_imp_qeq _ _ (exp_partial_zero n)). reflexivity. }
  apply (qltT_eq_compat_l (Qabs (exp_partial n (u n) - exp_partial n 0))
                          (Qabs (exp_partial n (u n) - 1))
                          eps Hshape).
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ (Qabs (u n - 0) * C) _).
  - apply (Qle_trans _ (Qabs (u n - 0) * exp_series n M) _).
    + exact (QleT'_to_Qle _ _
               (exp_partial_lipschitz (u n) 0 M n HMnonnegT (HM n) HMnonnegT)).
    + apply (Qmult_le_compat_nonneg (Qabs (u n - 0)) (Qabs (u n - 0))
                                    (exp_series n M) C).
      * split; [apply Qabs_nonneg | apply Qle_refl].
      * split.
        -- apply QleT'_to_Qle. apply (exp_series_nonneg n M HMnonnegT).
        -- apply QleT'_to_Qle. apply (HC n).
  - apply (Qle_lt_trans _ ((eps / (2 * C)) * C) _).
    + apply (Qmult_le_compat_r (Qabs (u n - 0)) (eps / (2 * C)) C).
      * apply (Qlt_le_weak (Qabs (u n - 0)) (eps / (2 * C))).
        apply QltT_to_Qlt. exact (HN1 n Hn).
      * exact HCnonneg.
    + apply (Qle_lt_trans _ (eps / 2) _).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
        assert (Hc : (eps / (2 * C)) * C == eps / 2).
        { unfold Qdiv. field.
          intro Hz. exact (Qlt_not_eq 0 C HCpos (Qeq_sym C 0 Hz)). }
        exact Hc.
      * apply QltT_to_Qlt. apply (q_half_lt_self eps). exact Heps.
Qed.

(* ---- V.2: left cancellation of real multiplication (modeled on
   mult_cancel_l of S01_BaseRing). ---- *)
Lemma s1inst_real_mult_cancel_l : forall a b c : Real,
  real_lt real_zero a ->
  real_eq (real_mult a b) (real_mult a c) -> real_eq b c.
Proof.
  intros a b c Ha Habc.
  assert (H1 : real_eq (real_mult (real_inv_pos a Ha) (real_mult a b))
                       (real_mult (real_inv_pos a Ha) (real_mult a c))).
  { apply (RealSetoid.real_eq_mult_compat (real_inv_pos a Ha) (real_mult a b)
             (real_inv_pos a Ha) (real_mult a c)).
    - apply real_eq_refl.
    - exact Habc. }
  assert (Hinv : real_eq (real_mult (real_inv_pos a Ha) a) real_one).
  { apply (real_eq_trans _ (real_mult a (real_inv_pos a Ha)) _).
    - apply real_mult_comm.
    - exact (real_inv_pos_correct a Ha). }
  assert (Honeb : real_eq (real_mult real_one b) b).
  { apply (real_eq_trans _ (real_mult b real_one) _).
    - apply real_mult_comm.
    - exact (real_mult_one b). }
  assert (Honec : real_eq (real_mult real_one c) c).
  { apply (real_eq_trans _ (real_mult c real_one) _).
    - apply real_mult_comm.
    - exact (real_mult_one c). }
  assert (Hlb : real_eq (real_mult (real_inv_pos a Ha) (real_mult a b)) b).
  { apply (real_eq_trans _ (real_mult (real_mult (real_inv_pos a Ha) a) b) _).
    - exact (real_mult_assoc (real_inv_pos a Ha) a b).
    - apply (real_eq_trans _ (real_mult real_one b) _).
      + apply (RealSetoid.real_eq_mult_compat
                 (real_mult (real_inv_pos a Ha) a) b real_one b).
        * exact Hinv.
        * apply real_eq_refl.
      + exact Honeb. }
  assert (Hrc : real_eq (real_mult (real_inv_pos a Ha) (real_mult a c)) c).
  { apply (real_eq_trans _ (real_mult (real_mult (real_inv_pos a Ha) a) c) _).
    - exact (real_mult_assoc (real_inv_pos a Ha) a c).
    - apply (real_eq_trans _ (real_mult real_one c) _).
      + apply (RealSetoid.real_eq_mult_compat
                 (real_mult (real_inv_pos a Ha) a) c real_one c).
        * exact Hinv.
        * apply real_eq_refl.
      + exact Honec. }
  apply (real_eq_trans b (real_mult (real_inv_pos a Ha) (real_mult a b)) c).
  - apply real_eq_sym. exact Hlb.
  - exact (real_eq_trans _ _ _ H1 Hrc).
Qed.

(* ---- V.3: the assembly form (the three-field elimination chain). ----
   The instance statement of p7a_expf_wd: the real_eq congruence of the
   Cauchy exponential, rebuilt from the three field pieces
   cauchy_real_exp_plus / cauchy_real_exp_zero / cauchy_real_exp_pos
   together with V.1/V.2, replaying the multiplicative-inverse
   elimination chain of p7a_expf_wd; the direct form is not consumed. *)
Theorem s1inst_p7a_expf_wd : forall a b : Real,
  real_eq a b -> real_eq (cauchy_real_exp a) (cauchy_real_exp b).
Proof.
  intros a b Hab.
  assert (Ha1 : real_eq (real_mult (cauchy_real_exp a)
                                  (cauchy_real_exp (real_opp b))) real_one).
  { apply (real_eq_trans _ (cauchy_real_exp (real_plus a (real_opp b))) _).
    - apply real_eq_sym. exact (cauchy_real_exp_plus a (real_opp b)).
    - apply (s1inst_exp_cong_zero (real_plus a (real_opp b))).
      apply (real_eq_trans (real_plus a (real_opp b))
             (real_plus b (real_opp b)) real_zero).
      + exact (RealSetoid.real_eq_plus_compat a (real_opp b) b (real_opp b)
                 Hab (real_eq_refl (real_opp b))).
      + exact (real_plus_opp b). }
  assert (Hb1 : real_eq (real_mult (cauchy_real_exp b)
                                  (cauchy_real_exp (real_opp b))) real_one).
  { apply (real_eq_trans _ (cauchy_real_exp (real_plus b (real_opp b))) _).
    - apply real_eq_sym. exact (cauchy_real_exp_plus b (real_opp b)).
    - apply (s1inst_exp_cong_zero (real_plus b (real_opp b))).
      exact (real_plus_opp b). }
  apply (s1inst_real_mult_cancel_l (cauchy_real_exp (real_opp b))
           (cauchy_real_exp a) (cauchy_real_exp b)
           (cauchy_real_exp_pos (real_opp b))).
  apply (real_eq_trans
           (real_mult (cauchy_real_exp (real_opp b)) (cauchy_real_exp a))
           real_one
           (real_mult (cauchy_real_exp (real_opp b)) (cauchy_real_exp b))).
  - apply (real_eq_trans _ (real_mult (cauchy_real_exp a)
                     (cauchy_real_exp (real_opp b))) _).
    + apply real_mult_comm.
    + exact Ha1.
  - apply real_eq_sym.
    apply (real_eq_trans _ (real_mult (cauchy_real_exp b)
                      (cauchy_real_exp (real_opp b))) _).
    + apply real_mult_comm.
    + exact Hb1.
Qed.

(* ---- V.4: the direct form (one of the two covers); consumes
   cauchy_real_exp_wd directly. ---- *)
Theorem s1inst_p7a_expf_wd_direct : forall a b : Real,
  real_eq a b -> real_eq (cauchy_real_exp a) (cauchy_real_exp b).
Proof.
  exact cauchy_real_exp_wd.
Qed.

(* ---- V.5: the dual cover (the abstract ablation statement vs the
   Cauchy instance). ----
   Type note: the abstract branch is a Type-level forall quantifying the
   interface, which the Set-wise And cannot host, so the pair is packed
   in sigT: the first component is the proof of the abstract ablation
   statement (p7a_expf_wd in fully applied form, the genuine
   Paper7Ablation dependency), the second component is the assembly and
   direct double cover of the Cauchy instance statement. *)
Corollary s1inst_dual_cover :
  sigT
    (fun _ : forall {RI : S01_BaseRing.RealInterfaceEnhanced}
                    (expf : @S01_BaseRing.R RI -> @S01_BaseRing.R RI),
       (forall x : @S01_BaseRing.R RI,
          @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (expf x)) ->
       S01_BaseRing.Id (expf (@S01_BaseRing.zero RI))
                       (@S01_BaseRing.one RI) ->
       (forall a b : @S01_BaseRing.R RI,
          S01_BaseRing.Id (expf (@S01_BaseRing.plus RI a b))
                          (@S01_BaseRing.mult RI (expf a) (expf b))) ->
       forall a b : @S01_BaseRing.R RI,
         S01_BaseRing.Id a b -> S01_BaseRing.Id (expf a) (expf b) =>
     And
       (forall a b : Real,
          real_eq a b -> real_eq (cauchy_real_exp a) (cauchy_real_exp b))
       (forall a b : Real,
          real_eq a b -> real_eq (cauchy_real_exp a) (cauchy_real_exp b))).
Proof.
  (* Abstract ablation branch: citing p7a_expf_wd bare would trigger eager
     instantiation of the implicit interface argument and mismatch the
     expected type, whose leading quantifier is the explicit RI; hence
     the fully applied @-form. *)
  exists (fun (RI : S01_BaseRing.RealInterfaceEnhanced)
             (expf : @S01_BaseRing.R RI -> @S01_BaseRing.R RI)
             (expf_pos : forall x : @S01_BaseRing.R RI,
                 @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (expf x))
             (expf_zero : S01_BaseRing.Id (expf (@S01_BaseRing.zero RI))
                            (@S01_BaseRing.one RI))
             (expf_plus : forall a b : @S01_BaseRing.R RI,
                 S01_BaseRing.Id (expf (@S01_BaseRing.plus RI a b))
                                 (@S01_BaseRing.mult RI (expf a) (expf b))) =>
           @p7a_expf_wd RI expf expf_pos expf_zero expf_plus).
  split.
  - exact s1inst_p7a_expf_wd.
  - exact s1inst_p7a_expf_wd_direct.
Qed.

(* ---- V.6: the mono_le instance (mono_lt + Or decomposition + the wd
   path). ----
   real_le is Or (real_lt) (real_eq) (S02_CauchyComplete): the strict
   branch takes the slot-5 strict monotonicity cauchy_real_exp_mono; the
   equality branch takes the assembly-form wd path.  A decidable
   trichotomy order is not satisfiable on the Cauchy instance (the strong
   trichotomy form of LPO is unprovable), so the Or encoding is the
   model-level counterpart of the decidable-order trichotomy. *)
Theorem s1inst_p7a_expf_mono_le : forall a b : Real,
  real_le a b -> real_le (cauchy_real_exp a) (cauchy_real_exp b).
Proof.
  intros a b Hab.
  unfold real_le in Hab |- *.
  destruct Hab as [Hlt | Heq].
  - (* Strict branch: the slot-5 strict monotonicity applies directly. *)
    left. exact (cauchy_real_exp_mono a b Hlt).
  - (* Equality branch: the assembly-form wd path (the three-field
       elimination chain). *)
    right. exact (s1inst_p7a_expf_wd a b Heq).
Qed.

(* ============================================================ *)
(* Part VI. The chain-body per-eps boundary pieces and the eps   *)
(* iteration copies (ubw_b family).                              *)
(* ============================================================ *)

Section UbwbPiece.

Require Import UpReqAlgebra.
Require Import UpReqSumD.
Require Import UpReqSampling.
Require Import UpReqConcSoftmax.
Require Import UpReqConcMixSel.
Require Import UpReqConcFin2.
Import RealInterfaceEnhancedMod.

Notation R := Real.
Notation le := real_le.
Notation req := real_eq.
Notation lt := real_lt.

(* ---- VI.1: the mixed-addition strict-order certificate (the closed
   certificate for the first argument of the cmk selector). ---- *)

(* lt a b -> le c d -> lt (a+c) (b+d).  Closed directly by the finished
   concrete-layer product real_lt_plus_compat_lt_le of S07 (the same
   instantiation as the mix-select feed; the interface lt/le resolve to
   real_lt/real_le through the instance RealEnhancedReal).  This slot is
   an honest certificate slot in the library (the UpReqAlgebra
   ReqStrictOrderBridge: not derivable from the interface fields at the
   abstract layer); this piece closes it at the concrete layer with zero
   admits. *)
Theorem ubw_b_lt_plus_compat_lt_le : forall a b c d : Real,
  lt a b -> le c d -> lt (plus a c) (plus b d).
Proof.
  exact real_lt_plus_compat_lt_le.
Qed.

(* ---- VI.2: the small machine (the req-chain auxiliaries and the
   carrier). ---- *)

(* Two-point mixed-sign carrier: the positive branch point (true) is a,
   the negative branch point (false) is -b -- the mixed-sign shape of the
   plain-unprovability note recorded next to the conc-softmax sum. *)
Definition ubw_b_mixed_f (a b : Real) : bool -> Real :=
  fun s : bool => if s then a else opp b.

(* Left-distributivity auxiliary: the interface distrib field is the
   right form; the left form is bridged by commutativity (a four-segment
   req chain). *)
Lemma ubw_b_mult_plus_distr_l : forall a b c : Real,
  req (mult (plus a b) c) (plus (mult a c) (mult b c)).
Proof.
  intros a b c.
  exact (req_trans (mult (plus a b) c) (mult c (plus a b))
           (plus (mult a c) (mult b c))
           (mult_comm (plus a b) c)
           (req_trans (mult c (plus a b))
              (plus (mult c a) (mult c b))
              (plus (mult a c) (mult b c))
              (distrib c a b)
              (req_plus_compat (mult c a) (mult a c) (mult c b) (mult b c)
                 (mult_comm c a) (mult_comm c b)))).
Qed.

(* Non-strict addition monotonicity with the same right addend:
   le a b implies le (a + c) (b + c).  Two branches of the Or encoding
   (le is definitionally Or lt req; both branches verified friction-free):
   the lt branch takes the VI.1 closed certificate, the req branch takes
   the plus congruence conversion. *)
Lemma ubw_b_le_plus_r : forall a b c : Real,
  le a b -> le (plus a c) (plus b c).
Proof.
  intros a b c Hle.
  destruct Hle as [Hlt | Heq].
  - apply lt_le_iff. apply inl.
    exact (ubw_b_lt_plus_compat_lt_le a b c c Hlt (le_refl c)).
  - exact (le_id_r (plus a c) (plus a c) (plus b c)
             (req_plus_compat a b c c Heq (req_refl c))
             (le_refl (plus a c))).
Qed.

(* The req lifting lemma: req a b implies le a b (the inr branch of
   lt_le_iff, a bypass piece). *)
Lemma ubw_b_req_le : forall a b : Real,
  req a b -> le a b.
Proof.
  intros a b Hreq.
  exact (lt_le_iff a b (inr Hreq)).
Qed.

(* ---- VI.3: the chain-body per-eps boundary honesty pieces. ---- *)

(* 3a. The upgrade-direction boundary lemma: the plain chain conclusion
   implies the per-eps chain conclusion (the constructible direction).
   Together with the negative witness of 3b it forms the two sides of the
   boundary: the upgrade direction is free, and the slack-elimination
   argument direction is the unprovability result. *)
Lemma ubw_b_plain_upgrade_eps : forall X Y eps : Real,
  le X Y -> lt zero eps -> le X (plus Y eps).
Proof.
  intros X Y eps Hle Heps.
  exact (le_trans X (plus X zero) (plus Y eps)
           (req_le_plus_nonneg_r X zero (le_refl zero))
           (le_plus_compat X Y zero eps Hle (lt_le_iff zero eps (inl Heps)))).
Qed.

(* The slack-elimination argument principle (the boundary object; it
   appears only as a type, and this piece assumes nothing about it): the
   per-eps upper-bound family closes to the plain upper bound. *)
Definition ubw_b_deslack_principle : Set :=
  forall X Y : Real,
    (forall eps : Real, lt zero eps -> le X (plus Y eps)) -> le X Y.

(* 3b. The general negative witness: the slack-elimination argument
   principle buys the plain unprovability instance.  The per-eps triangle
   of the conc-softmax sum (the free tier) is exactly the per-eps
   approximation of the plain form of the unprovability result: what the
   slack elimination buys is the unprovability result itself -- the
   completeness boundary of the chain-body per-eps conversion equals the
   unprovability result. *)
Lemma ubw_b_deslack_wall : forall (S : Set) (enum : list S) (f : S -> Real),
  ubw_b_deslack_principle ->
  le (abs (csm_sumf S enum f))
     (csm_sumf S enum (fun s : S => abs (f s))).
Proof.
  intros S enum f Hdeslack.
  apply Hdeslack.
  intros eps Heps.
  exact (csm_abs_sum_le_eps S enum f eps Heps).
Qed.

(* 3c. The mixed-sign anchor: the pointwise proved facts of the two-point
   carrier's positive and negative branches (sigT packing against the
   universe pitfall -- the Set-valued conjunction goes through the
   dependent pair, the same-family packing shape). *)
Lemma ubw_b_twopt_mixed_sign : forall a b : Real,
  lt zero a -> lt zero b ->
  sigT (fun _ : lt zero (ubw_b_mixed_f a b true) =>
        lt (ubw_b_mixed_f a b false) zero).
Proof.
  intros a b Ha Hb.
  exact (existT _
           Ha
           (req_lt_id_r_loc (opp b) (opp zero) zero
              (req_trans (opp zero) (plus zero (opp zero)) zero
                 (req_sym (plus zero (opp zero)) (opp zero)
                    (req_plus_zero_l (opp zero)))
                 (plus_opp zero))
              (opp_lt_compat zero b Hb))).
Qed.

(* 3d. The negative-witness packing piece (the death-certificate
   paradigm): the dual certificate -- "the slack-elimination argument
   principle buys the plain unprovability instance on the mixed-sign
   carrier" times "the carrier is genuinely of mixed sign" -- packed in
   sigT; the theorem-ized fixation of the completeness boundary of the
   chain-body per-eps conversion. *)
Theorem ubw_b_death_certificate : forall a b : Real,
  lt zero a -> lt zero b ->
  sigT
    (fun _ : ubw_b_deslack_principle ->
        le (abs (csm_sumf bool (true :: false :: nil) (ubw_b_mixed_f a b)))
           (csm_sumf bool (true :: false :: nil)
              (fun s : bool => abs (ubw_b_mixed_f a b s))) =>
     sigT (fun _ : lt zero (ubw_b_mixed_f a b true) =>
           lt (ubw_b_mixed_f a b false) zero)).
Proof.
  intros a b Ha Hb.
  exact (existT _
           (fun Hdeslack =>
              ubw_b_deslack_wall bool (true :: false :: nil)
                (ubw_b_mixed_f a b) Hdeslack)
           (existT _ Ha
              (req_lt_id_r_loc (opp b) (opp zero) zero
                 (req_trans (opp zero) (plus zero (opp zero)) zero
                    (req_sym (plus zero (opp zero)) (opp zero)
                       (req_plus_zero_l (opp zero)))
                    (plus_opp zero))
                 (opp_lt_compat zero b Hb)))).
Qed.

(* ---- VI.4: the chain-body eps iteration copy and the cmk endpoint
   dependency mirrors. ---- *)

Section ChainEpsBody.

(* The chain body: the step operator and the TV functional abstraction
   (the library counterparts: the rsq/k_step kernel iteration and
   tv_req); the per-eps form of the chain-body single-step contraction is
   an honest certificate argument slot (declared in the file header). *)
Variable S : Set.
Variable tvr : (S -> Real) -> (S -> Real) -> Real.
Variable tstep : (S -> Real) -> (S -> Real).
Variable omd : Real.
Variable eps0 : Real.

Hypothesis Homd_pos : lt zero omd.
Hypothesis Homd_lt_one : lt omd one.

(* The chain-body eps contraction argument slot: the per-eps form of
   the tv_contraction chain-body layer -- the interface argument premise
   face is isomorphic to the assumption slots of the in-library
   rsq_bounded_softmax_tv_iter consumed by cmk_* *)
Hypothesis Hstep_eps : forall mu nu : S -> Real,
  le (tvr (tstep mu) (tstep nu)) (plus (mult omd (tvr mu nu)) eps0).

(* The slack coefficient: c_0 = 0, c_{n+1} = 1 + omd * c_n -- the
   recurrence closes exactly, no geometric-series bounding stand-in. *)
Fixpoint ubw_b_cslack (n : nat) : Real :=
  match n with
  | 0%nat => zero
  | Datatypes.S m => plus one (mult omd (ubw_b_cslack m))
  end.

(* The chain step iteration (the same shape as rsq_u_titer / k_titer /
   cmk_titer). *)
Fixpoint ubw_b_titer (n : nat) (mu : S -> Real) : S -> Real :=
  match n with
  | 0%nat => mu
  | Datatypes.S m => tstep (ubw_b_titer m mu)
  end.

(* 4a. The chain-body eps iteration copy: after n steps,
   TV <= omd^n * TV0 + c_n * eps0 (the exact slack recurrence).
   Base case: the req mult-unit reshaping; the recursive step = the
   interface premise once + the IH lifted by omd-multiplication
   (req_le_mult_compat_r) + the same-right-addend monotonicity
   (ubw_b_le_plus_r) + the distrib/assoc/comm req chain closing the
   c_{n+1} recurrence. *)
Theorem ubw_b_chain_eps_iter : forall (n : nat) (mu nu : S -> Real),
  le (tvr (ubw_b_titer n mu) (ubw_b_titer n nu))
     (plus (mult (req_r_pow omd n) (tvr mu nu))
           (mult (ubw_b_cslack n) eps0)).
Proof.
  intro n. induction n as [| n IH]; intros mu nu.
  - (* Base: omd^0 = one and c_0 = zero; the req chain returns TV0
       itself. *)
    exact (le_trans (tvr mu nu) (mult one (tvr mu nu))
             (plus (mult (req_r_pow omd 0%nat) (tvr mu nu))
                   (mult (ubw_b_cslack 0%nat) eps0))
             (le_id_r (tvr mu nu) (tvr mu nu) (mult one (tvr mu nu))
                (req_sym (mult one (tvr mu nu)) (tvr mu nu)
                   (req_mult_one_l (tvr mu nu)))
                (le_refl (tvr mu nu)))
             (le_id_r (mult one (tvr mu nu))
                (plus (mult one (tvr mu nu)) zero)
                (plus (mult (req_r_pow omd 0%nat) (tvr mu nu))
                      (mult (ubw_b_cslack 0%nat) eps0))
                (req_trans (plus (mult one (tvr mu nu)) zero)
                   (plus (mult one (tvr mu nu)) (mult zero eps0))
                   (plus (mult (req_r_pow omd 0%nat) (tvr mu nu))
                         (mult (ubw_b_cslack 0%nat) eps0))
                   (req_plus_compat (mult one (tvr mu nu))
                      (mult one (tvr mu nu))
                      zero (mult zero eps0)
                      (req_refl (mult one (tvr mu nu)))
                      (req_sym (mult zero eps0) zero
                         (req_trans (mult zero eps0) (mult eps0 zero) zero
                            (mult_comm zero eps0) (mult_zero eps0))))
                   (req_refl (plus (mult (req_r_pow omd 0%nat) (tvr mu nu))
                              (mult (ubw_b_cslack 0%nat) eps0))))
                (req_le_plus_nonneg_r (mult one (tvr mu nu)) zero
                   (le_refl zero)))).
  - (* Recursive step. *)
    assert (Homd_le0 : le zero omd) by exact (lt_le_iff zero omd (inl Homd_pos)).
    apply (le_trans
             (tvr (ubw_b_titer (Datatypes.S n) mu)
                  (ubw_b_titer (Datatypes.S n) nu))
             (plus (mult omd (tvr (ubw_b_titer n mu) (ubw_b_titer n nu))) eps0)
             (plus (mult (req_r_pow omd (Datatypes.S n)) (tvr mu nu))
                   (mult (ubw_b_cslack (Datatypes.S n)) eps0))).
    + (* The interface premise once (the chain-body single-step eps
         contraction). *)
      exact (Hstep_eps (ubw_b_titer n mu) (ubw_b_titer n nu)).
    + (* Lift the IH by the omd multiplication, then add eps0 on the
         same right side. *)
      apply (le_trans
               (plus (mult omd (tvr (ubw_b_titer n mu) (ubw_b_titer n nu))) eps0)
               (plus (mult omd (plus (mult (req_r_pow omd n) (tvr mu nu))
                              (mult (ubw_b_cslack n) eps0)))
                     eps0)
               (plus (mult (req_r_pow omd (Datatypes.S n)) (tvr mu nu))
                     (mult (ubw_b_cslack (Datatypes.S n)) eps0))).
      * exact (ubw_b_le_plus_r
                 (mult omd (tvr (ubw_b_titer n mu) (ubw_b_titer n nu)))
                 (mult omd (plus (mult (req_r_pow omd n) (tvr mu nu))
                                 (mult (ubw_b_cslack n) eps0)))
                 eps0
                 (req_le_mult_compat_r omd
                    (tvr (ubw_b_titer n mu) (ubw_b_titer n nu))
                    (plus (mult (req_r_pow omd n) (tvr mu nu))
                          (mult (ubw_b_cslack n) eps0))
                    Homd_le0 (IH mu nu))).
      * (* The req chain (flattened into three segments): the middle term
           -> (distrib) -> (A + T) + eps0 -> (assoc symmetric) ->
           A + (T + eps0) -> (mult_assoc + tail chain) -> the right side;
           le_id_r + le_refl lift it to le. *)
        exact (ubw_b_req_le
                 (plus (mult omd (plus (mult (req_r_pow omd n) (tvr mu nu))
                                (mult (ubw_b_cslack n) eps0)))
                       eps0)
                 (plus (mult (req_r_pow omd (Datatypes.S n)) (tvr mu nu))
                       (mult (ubw_b_cslack (Datatypes.S n)) eps0))
                 (req_trans
                    (plus (mult omd (plus (mult (req_r_pow omd n) (tvr mu nu))
                                   (mult (ubw_b_cslack n) eps0)))
                          eps0)
                    (plus (plus (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                           (mult omd (mult (ubw_b_cslack n) eps0)))
                          eps0)
                    (plus (mult (req_r_pow omd (Datatypes.S n)) (tvr mu nu))
                          (mult (ubw_b_cslack (Datatypes.S n)) eps0))
                    (req_plus_compat
                       (mult omd (plus (mult (req_r_pow omd n) (tvr mu nu))
                                (mult (ubw_b_cslack n) eps0)))
                       (plus (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                          (mult omd (mult (ubw_b_cslack n) eps0)))
                       eps0 eps0
                       (distrib omd (mult (req_r_pow omd n) (tvr mu nu))
                          (mult (ubw_b_cslack n) eps0))
                       (req_refl eps0))
                    (req_trans
                       (plus (plus (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                              (mult omd (mult (ubw_b_cslack n) eps0)))
                             eps0)
                       (plus (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                          (plus (mult omd (mult (ubw_b_cslack n) eps0)) eps0))
                       (plus (mult (req_r_pow omd (Datatypes.S n)) (tvr mu nu))
                             (mult (ubw_b_cslack (Datatypes.S n)) eps0))
                       (req_sym
                          (plus (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                             (plus (mult omd (mult (ubw_b_cslack n) eps0)) eps0))
                          (plus (plus (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                                   (mult omd (mult (ubw_b_cslack n) eps0)))
                                eps0)
                          (plus_assoc (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                             (mult omd (mult (ubw_b_cslack n) eps0)) eps0))
                       (req_plus_compat
                          (mult omd (mult (req_r_pow omd n) (tvr mu nu)))
                          (mult (mult omd (req_r_pow omd n)) (tvr mu nu))
                          (plus (mult omd (mult (ubw_b_cslack n) eps0)) eps0)
                          (mult (ubw_b_cslack (Datatypes.S n)) eps0)
                          (mult_assoc omd (req_r_pow omd n) (tvr mu nu))
                          (req_trans
                             (plus (mult omd (mult (ubw_b_cslack n) eps0)) eps0)
                             (plus eps0 (mult omd (mult (ubw_b_cslack n) eps0)))
                             (mult (ubw_b_cslack (Datatypes.S n)) eps0)
                             (plus_comm (mult omd (mult (ubw_b_cslack n) eps0)) eps0)
                             (req_trans
                                (plus eps0 (mult omd (mult (ubw_b_cslack n) eps0)))
                                (plus (mult one eps0)
                                   (mult (mult omd (ubw_b_cslack n)) eps0))
                                (mult (ubw_b_cslack (Datatypes.S n)) eps0)
                                (req_plus_compat eps0 (mult one eps0)
                                   (mult omd (mult (ubw_b_cslack n) eps0))
                                   (mult (mult omd (ubw_b_cslack n)) eps0)
                                   (req_sym (mult one eps0) eps0
                                      (req_trans (mult one eps0)
                                         (mult eps0 one) eps0
                                         (mult_comm one eps0)
                                         (mult_one eps0)))
                                   (mult_assoc omd (ubw_b_cslack n) eps0))
                                (req_sym (mult (ubw_b_cslack (Datatypes.S n)) eps0)
                                   (plus (mult one eps0)
                                      (mult (mult omd (ubw_b_cslack n)) eps0))
                                   (ubw_b_mult_plus_distr_l one
                                      (mult omd (ubw_b_cslack n)) eps0))))))
        )).
Qed.

(* 4b. The cmk endpoint dependency mirror, strict version.
   The assembly is isomorphic slot-by-slot to cmk_attention_mixing_time:
   the k selection takes the in-library cmk_k_select (the constructive
   core directly; the first certificate = the VI.1 closed certificate),
   and the power conversion cmk_r_pow/req_r_pow replays the same req
   chain as the source module (cmk_r_pow_req_r_pow + req_mult_compat +
   lt_id_r); the chain dependency takes the per-eps form (4a), and the
   conclusion's right side carries the honest slack c_k * eps0 (le_lt_trans
   with same-right-addend strictification). *)
Theorem ubw_b_cmk_eps_mirror : forall mu nu : S -> Real,
  forall budget : Real,
  lt zero budget ->
  le zero (tvr mu nu) ->
  (forall x : Real, le zero x ->
     sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))) ->
  sigT (fun k : nat =>
    lt (tvr (ubw_b_titer k mu) (ubw_b_titer k nu))
       (plus budget (mult (ubw_b_cslack k) eps0))).
Proof.
  intros mu nu budget Hbudget Htv0 Harch.
  destruct (cmk_k_select ubw_b_lt_plus_compat_lt_le omd (tvr mu nu) budget
             Homd_pos Homd_lt_one Htv0 Hbudget Harch) as [k Hk].
  assert (Hk2 : lt (mult (req_r_pow omd k) (tvr mu nu)) budget).
  { exact (lt_id_l (mult (req_r_pow omd k) (tvr mu nu))
                   (mult (cmk_r_pow omd k) (tvr mu nu)) budget
                   (req_mult_compat (req_r_pow omd k) (cmk_r_pow omd k)
                      (tvr mu nu) (tvr mu nu)
                      (req_sym (cmk_r_pow omd k) (req_r_pow omd k)
                         (cmk_r_pow_req_r_pow omd k))
                      (req_refl (tvr mu nu)))
                   Hk). }
  exists k.
  apply (le_lt_trans
           (tvr (ubw_b_titer k mu) (ubw_b_titer k nu))
           (plus (mult (req_r_pow omd k) (tvr mu nu))
                 (mult (ubw_b_cslack k) eps0))
           (plus budget (mult (ubw_b_cslack k) eps0))).
  - exact (ubw_b_chain_eps_iter k mu nu).
  - exact (ubw_b_lt_plus_compat_lt_le
             (mult (req_r_pow omd k) (tvr mu nu)) budget
             (mult (ubw_b_cslack k) eps0) (mult (ubw_b_cslack k) eps0)
             Hk2 (le_refl (mult (ubw_b_cslack k) eps0))).
Qed.

(* 4c. The cmk endpoint dependency mirror, non-strict version
   (isomorphic to cmk_attention_mixing_time_le; the k selection takes
   cmk_k_select_le, converted through le_id_l). *)
Theorem ubw_b_cmk_eps_mirror_le : forall mu nu : S -> Real,
  forall budget : Real,
  lt zero budget ->
  le zero (tvr mu nu) ->
  (forall x : Real, le zero x ->
     sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))) ->
  sigT (fun k : nat =>
    le (tvr (ubw_b_titer k mu) (ubw_b_titer k nu))
       (plus budget (mult (ubw_b_cslack k) eps0))).
Proof.
  intros mu nu budget Hbudget Htv0 Harch.
  destruct (cmk_k_select_le ubw_b_lt_plus_compat_lt_le omd (tvr mu nu) budget
             Homd_pos Homd_lt_one Htv0 Hbudget Harch) as [k Hk].
  assert (Hk2 : le (mult (req_r_pow omd k) (tvr mu nu)) budget).
  { exact (le_id_l (mult (req_r_pow omd k) (tvr mu nu))
                   (mult (cmk_r_pow omd k) (tvr mu nu)) budget
                   (req_mult_compat (req_r_pow omd k) (cmk_r_pow omd k)
                      (tvr mu nu) (tvr mu nu)
                      (req_sym (cmk_r_pow omd k) (req_r_pow omd k)
                         (cmk_r_pow_req_r_pow omd k))
                      (req_refl (tvr mu nu)))
                   Hk). }
  exists k.
  apply (le_trans
           (tvr (ubw_b_titer k mu) (ubw_b_titer k nu))
           (plus (mult (req_r_pow omd k) (tvr mu nu))
                 (mult (ubw_b_cslack k) eps0))
           (plus budget (mult (ubw_b_cslack k) eps0))).
  - exact (ubw_b_chain_eps_iter k mu nu).
  - exact (ubw_b_le_plus_r (mult (req_r_pow omd k) (tvr mu nu)) budget
             (mult (ubw_b_cslack k) eps0) Hk2).
Qed.

End ChainEpsBody.

(* ---- VI.5: the supply section (signature-preserving discharge; the
   original section declarations and the three premise declarations
   are unchanged): the three chain-body certificate slots are supplied on
   the cf2 instance (the two-point bounded softmax concrete layer of
   UpReqConcFin2).  The Homd_pos slot cites cf2_omd_pos; the Homd_lt_one
   slot is derived from cf2_aux_ds_omd and cf2_ds_pos through the strict
   addition monotonicity and the right-side req conversion chain; the
   Hstep_eps slot cites cf2_tv_contraction_eps (the per-eps single-step
   contraction with both-side normalization premises, the slack argument
   universally quantified -- stronger than the fixed-slack original
   premise form).  The abstract three slots keep their premise
   identity; this section is the discharge certificate on the concrete
   instance, packed in sigT for downstream wholesale consumption. ---- *)

Theorem ubw_b_omd_pos_supply : lt zero cf2_omd.
Proof.
  exact cf2_omd_pos.
Qed.

Theorem ubw_b_omd_lt_one_supply : lt cf2_omd one.
Proof.
  exact (lt_id_r cf2_omd (plus cf2_delta_star cf2_omd) one
           cf2_aux_ds_omd
           (lt_id_l cf2_omd (plus zero cf2_omd)
              (plus cf2_delta_star cf2_omd)
              (req_sym (plus zero cf2_omd) cf2_omd (req_plus_zero_l cf2_omd))
              (ubw_b_lt_plus_compat_lt_le zero cf2_delta_star cf2_omd cf2_omd
                 cf2_ds_pos (le_refl cf2_omd)))).
Qed.

Theorem ubw_b_step_eps_supply :
  forall (mu nu : bool -> Real) (eps : Real),
    req (cf2_sumf mu) one -> req (cf2_sumf nu) one -> lt zero eps ->
    le (cf2_tv (cf2_k_step mu) (cf2_k_step nu))
       (plus (mult cf2_omd (cf2_tv mu nu)) eps).
Proof.
  exact cf2_tv_contraction_eps.
Qed.

Theorem ubw_b_cf2_certs :
  sigT (fun _ : lt zero cf2_omd =>
        sigT (fun _ : lt cf2_omd one =>
              forall (mu nu : bool -> Real) (eps : Real),
                req (cf2_sumf mu) one -> req (cf2_sumf nu) one ->
                lt zero eps ->
                le (cf2_tv (cf2_k_step mu) (cf2_k_step nu))
                   (plus (mult cf2_omd (cf2_tv mu nu)) eps))).
Proof.
  exact (existT _ ubw_b_omd_pos_supply
           (existT _ ubw_b_omd_lt_one_supply ubw_b_step_eps_supply)).
Qed.

End UbwbPiece.

(* ============================================================ *)
(* Part VII. The ConcB2 +1-slack constant Delta and center z:    *)
(* instance two-sided bounds and strict non-realizability        *)
(* (cb2w family).                                                *)
(* ============================================================ *)

Section Cb2wPiece.

Require Import UpReqConcB2.
Import RealInterfaceEnhancedMod.

(* ---- VII.1: the instance data face (a-group: the non-degenerate
   instance; the b-group reuses the all-zero face cb2_smoke_* of the
   source module). ---- *)

Definition cb2w_q : unit -> list Real := fun _ => real_one :: nil.
Definition cb2w_k : unit -> list Real := fun _ => real_one :: nil.
Definition cb2w_lmax : list (list Real * list Real) :=
  (real_one :: nil, real_one :: nil) :: nil.

(* The completeness certificate (lmax holds the unique pair; one step by
   in_eq). *)
Lemma cb2w_complete : forall s s' : unit, In (cb2w_q s, cb2w_k s') cb2w_lmax.
Proof. intros s s'. apply in_eq. Qed.

(* The non-degenerate numeric anchors: z = 1 and Delta = 2 (contrasting
   the all-zero degenerate instance z = 0, core = 0). *)
Lemma cb2w_z_pw_one : forall n : nat,
  QeqT (projT1 (cb2_z unit cb2w_q cb2w_k real_one tt tt) n) 1%Q.
Proof.
  intro n.
  (* Unfold the instance shells (the constant bodies of cb2w_q/cb2w_k)
     and the source-module core (cb2_z = temp * dot) layer by layer, then
     close by conversion. *)
  apply qeq_imp_qeqT.
  unfold cb2_z, cb2w_q, cb2w_k.
  reflexivity.
Qed.

Lemma cb2w_Delta_pw_two : forall n : nat,
  QeqT (projT1 (cb2_Delta real_one cb2w_lmax) n) 2%Q.
Proof.
  intro n.
  (* Unfold the assembly face (cb2_Delta = core + one), the capped core
     (cb2_Delta_core = temp * maxabs) and the instance list cb2w_lmax,
     then close by conversion. *)
  apply qeq_imp_qeqT.
  unfold cb2_Delta, cb2_Delta_core, cb2w_lmax.
  reflexivity.
Qed.

(* ---- VII.2: the strict forms on the non-degenerate instance (the
   concrete value eps := 1#2).  The proof structure mirrors the source
   module's chain (cb2_Delta_pos / cb2_z_lb / cb2_z_ub) line by line,
   with temp := real_one and lmax := cb2w_lmax; the pointwise
   inequalities all consume the source-module lemmas
   (cb2_maxabs_nonneg / cb2_dot_le_max / cb2_qplus_one_gap /
   cb2_qminus_gap), i.e. the instance-level rebuild of cb2_Delta_core. ---- *)

(* a-2: the instance-level rebuild of Delta positivity (isomorphic to
   the strict branch of the source module's cb2_Delta_pos). *)
Theorem cb2w_Delta_pos_half : real_lt real_zero (cb2_Delta real_one cb2w_lmax).
Proof.
  destruct one_pos as [e0 [He0 [N0 HN0]]].
  unfold real_lt. exists (1#2)%Q. split.
  - exact cb2_qhalf_pos.
  - exists N0. intros n Hn.
    specialize (HN0 n Hn).
    apply QltT_to_Qlt in HN0.
    assert (Hz0 : projT1 real_zero n == 0%Q) by reflexivity.
    rewrite Hz0 in HN0.
    assert (Hzn : Qeq (projT1 real_one n - 0) (projT1 real_one n)) by ring.
    rewrite Hzn in HN0.
    assert (Htn0 : Qle 0 (projT1 real_one n)).
    { apply (Qle_trans 0 e0 (projT1 real_one n)).
      - apply Qlt_le_weak. exact (QltT_to_Qlt 0 e0 He0).
      - exact (Qlt_le_weak e0 (projT1 real_one n) HN0). }
    assert (HM0 : Qle 0 (projT1 (cb2_list_max_abs real_zero cb2w_lmax) n))
      by exact (cb2_maxabs_nonneg cb2w_lmax n).
    assert (HX : Qle 0 (projT1 real_one n
                         * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n))
      by (apply cb2_qmul_nonneg; assumption).
    apply Qlt_to_QltT.
    unfold cb2_Delta, cb2_Delta_core.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj _ _ _)).
    rewrite !(qeqT_imp_qeq _ _ (real_mult_proj _ _ _)).
    assert (H1 : projT1 real_one n == 1%Q) by reflexivity.
    rewrite H1.
    change (projT1 real_zero n) with 0%Q.
    assert (HX1 : Qle 0 (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)).
    { rewrite <- H1. exact HX. }
    assert (Hzg : Qeq (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)
                      (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n
                       + 1 - 0)) by ring.
    exact (cb2_qlt_eq_r (1#2)%Q
             (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)
             (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1 - 0)
             (Qlt_le_trans (1#2)%Q 1%Q
                (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)
                cb2_qhalf_lt_one
                (cb2_qplus_one_gap
                   (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n) HX1))
             Hzg).
Qed.

(* a-3: the instance-level rebuild of the strict upper bound of z
   (isomorphic to the inl branch of the source module's cb2_z_ub; the
   statement is strengthened to the real_lt body itself). *)
Theorem cb2w_z_ub_lt :
  real_lt (cb2_z unit cb2w_q cb2w_k real_one tt tt)
          (cb2_Delta real_one cb2w_lmax).
Proof.
  destruct one_pos as [e0 [He0 [N0 HN0]]].
  unfold real_lt. exists (1#2)%Q. split.
  - exact cb2_qhalf_pos.
  - exists N0. intros n Hn.
    specialize (HN0 n Hn).
    apply QltT_to_Qlt in HN0.
    assert (Hz0 : projT1 real_zero n == 0%Q) by reflexivity.
    rewrite Hz0 in HN0.
    assert (Hzn : Qeq (projT1 real_one n - 0) (projT1 real_one n)) by ring.
    rewrite Hzn in HN0.
    assert (Htn0 : Qle 0 (projT1 real_one n)).
    { apply (Qle_trans 0 e0 (projT1 real_one n)).
      - apply Qlt_le_weak. exact (QltT_to_Qlt 0 e0 He0).
      - exact (Qlt_le_weak e0 (projT1 real_one n) HN0). }
    assert (Hbd : Qle (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
                      (projT1 (cb2_list_max_abs real_zero cb2w_lmax) n))
      by exact (cb2_dot_le_max cb2w_lmax (cb2w_q tt) (cb2w_k tt) n
                  (cb2w_complete tt tt)).
    assert (Huv : Qle (projT1 real_one n * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)
                      (projT1 real_one n
                        * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)).
    { apply cb2_qmul_nonneg_r.
      - exact Htn0.
      - apply (Qle_trans (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)
                         (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))).
        + apply cb2_qabs_ge.
        + exact Hbd. }
    apply Qlt_to_QltT.
    unfold cb2_z, cb2_Delta, cb2_Delta_core.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj _ _ _)).
    rewrite !(qeqT_imp_qeq _ _ (real_mult_proj _ _ _)).
    assert (H1 : projT1 real_one n == 1%Q) by reflexivity.
    rewrite H1.
    assert (Huv1 : Qle (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)
                       (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)).
    { rewrite <- H1. exact Huv. }
    exact (Qlt_le_trans (1#2)%Q 1%Q
             (Qminus (Qplus (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n) 1)
                     (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
             cb2_qhalf_lt_one
             (cb2_qminus_gap
                (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)
                (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)
                Huv1)).
Qed.

(* a-4: the instance-level rebuild of the strict lower bound of z
   (isomorphic to the inl branch of the source module's cb2_z_lb; the
   statement is strengthened to the real_lt body itself). *)
Theorem cb2w_z_lb_lt :
  real_lt (real_opp (cb2_Delta real_one cb2w_lmax))
          (cb2_z unit cb2w_q cb2w_k real_one tt tt).
Proof.
  destruct one_pos as [e0 [He0 [N0 HN0]]].
  unfold real_lt. exists (1#2)%Q. split.
  - exact cb2_qhalf_pos.
  - exists N0. intros n Hn.
    specialize (HN0 n Hn).
    apply QltT_to_Qlt in HN0.
    assert (Hz0 : projT1 real_zero n == 0%Q) by reflexivity.
    rewrite Hz0 in HN0.
    assert (Hzn : Qeq (projT1 real_one n - 0) (projT1 real_one n)) by ring.
    rewrite Hzn in HN0.
    assert (Htn0 : Qle 0 (projT1 real_one n)).
    { apply (Qle_trans 0 e0 (projT1 real_one n)).
      - apply Qlt_le_weak. exact (QltT_to_Qlt 0 e0 He0).
      - exact (Qlt_le_weak e0 (projT1 real_one n) HN0). }
    assert (Hbd : Qle (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
                      (projT1 (cb2_list_max_abs real_zero cb2w_lmax) n))
      by exact (cb2_dot_le_max cb2w_lmax (cb2w_q tt) (cb2w_k tt) n
                  (cb2w_complete tt tt)).
    assert (Hdn_ge : Qle (Qopp (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)))
                         (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
      by exact (cb2_qopp_abs_le (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)).
    assert (Hu : Qle (projT1 real_one n
                       * Qopp (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)))
                     (projT1 real_one n
                       * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
      by (apply cb2_qmul_nonneg_r; [exact Htn0 | exact Hdn_ge]).
    assert (Hw : Qle 0 (projT1 real_one n
                         * Qminus (projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)
                             (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))))
      by (apply cb2_qmul_nonneg; [exact Htn0 | exact (cb2_qle_minus _ _ Hbd)]).
    apply Qlt_to_QltT.
    unfold cb2_z, cb2_Delta, cb2_Delta_core.
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj _ _)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj _ _ _)).
    rewrite !(qeqT_imp_qeq _ _ (real_mult_proj _ _ _)).
    assert (H1 : projT1 real_one n == 1%Q) by reflexivity.
    rewrite H1.
    assert (Hw1 : Qle 0 (1 * Qopp (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
                          + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)).
    { rewrite <- H1.
      assert (Hzr : Qeq (projT1 real_one n
                          * Qminus (projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)
                              (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)))
                        (projT1 real_one n
                          * Qopp (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
                         + projT1 real_one n
                          * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)) by ring.
      rewrite <- Hzr. exact Hw. }
    assert (Htot1 : Qle 0 (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
                           + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)).
    { apply (Qle_trans 0
               (1 * Qopp (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n))
                + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)
               (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
                + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n)).
      - exact Hw1.
      - apply Qplus_le_compat.
        + assert (Hu1 : Qle (1 * Qopp (Qabs (projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)))
                            (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n)).
          { rewrite <- H1. exact Hu. }
          exact Hu1.
        + apply Qle_refl. }
    assert (Hzg : Qeq (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
                       + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)
                      (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
                       - Qopp (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)))
      by ring.
    exact (cb2_qlt_eq_r (1#2)%Q
             (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
              + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)
             (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
              - Qopp (1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1))
             (Qlt_le_trans (1#2)%Q 1%Q
                (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
                 + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n + 1)
                cb2_qhalf_lt_one
                (cb2_qplus_one_gap
                   (1 * projT1 (cb2_dot (cb2w_q tt) (cb2w_k tt)) n
                    + 1 * projT1 (cb2_list_max_abs real_zero cb2w_lmax) n) Htot1))
             Hzg).
Qed.

(* a-5: the direct application of the in-library fully-argumentized
   general lemmas (cb2_z_lb_all / cb2_z_ub_all with the actual arguments
   temp_pos := one_pos and lmax_complete := cb2w_complete), packed in the
   Set-layer And. *)
Theorem cb2w_export_pack :
  And (real_le (real_opp (cb2_Delta real_one cb2w_lmax))
               (cb2_z unit cb2w_q cb2w_k real_one tt tt))
      (real_le (cb2_z unit cb2w_q cb2w_k real_one tt tt)
               (cb2_Delta real_one cb2w_lmax)).
Proof.
  split.
  - exact (cb2_z_lb_all unit cb2w_q cb2w_k real_one one_pos
             cb2w_lmax cb2w_complete tt tt).
  - exact (cb2_z_ub_all unit cb2w_q cb2w_k real_one one_pos
             cb2w_lmax cb2w_complete tt tt).
Qed.

(* ---- VII.3: the all-zero degenerate contrast pieces (the
   theorem-ization of the limitation honestly recorded in the source
   module's header): a strict witness of the uniform eventual gap shape
   collides with a pointwise constantly-zero gap into a contradiction
   (0 < eps and eps < 0, through the Qlt transitivity and irreflexivity;
   zero classical logic). ---- *)

(* b-1. The general negative lemma: on a pair with a constantly-zero
   pointwise gap, no real_lt witness exists (constructive negation; the
   premise and conclusion use the mirrored stdlib Qeq face and the
   Set-layer Not). *)
Lemma cb2w_gap_zero_no_lt : forall x y : Real,
  (forall n : nat, QeqT (projT1 y n - projT1 x n) 0%Q) -> Not (real_lt x y).
Proof.
  intros x y Hgap Hlt.
  destruct Hlt as [eps [Heps [N0 HN]]].
  assert (HNn : QltT eps (projT1 y N0 - projT1 x N0)).
  { apply HN. exact (NatLe_lift N0 N0 (le_n N0)). }
  apply QltT_to_Qlt in HNn.
  rewrite (qeqT_imp_qeq _ _ (Hgap N0)) in HNn.
  apply QltT_to_Qlt in Heps.
  assert (Hbad : Qlt 0 0%Q) by exact (Qlt_trans 0 eps 0%Q Heps HNn).
  exact (False_rect Empty_set (Qlt_irrefl 0%Q Hbad)).
Qed.

(* b-2. The pointwise face of the all-zero degenerate instance:
   cb2_Delta_core = 0 pointwise (computed to zero on the cb2_smoke_lmax
   face). *)
Lemma cb2w_core_zero_pw : forall n : nat,
  QeqT (projT1 (cb2_Delta_core real_one cb2_smoke_lmax) n) 0%Q.
Proof.
  intro n.
  (* Unfold the capped core cb2_Delta_core and the all-zero instance
     cb2_smoke_lmax (temp * maxabs computed to zero on the zero list),
     then close by conversion. *)
  apply qeq_imp_qeqT.
  unfold cb2_Delta_core, cb2_smoke_lmax.
  reflexivity.
Qed.

(* b-3. The pointwise zero gap between the capped core and the kernel
   value on the all-zero instance. *)
Lemma cb2w_core_gap_zero : forall n : nat,
  QeqT (projT1 (cb2_Delta_core real_one cb2_smoke_lmax) n
        - projT1 (cb2_z unit cb2_smoke_q cb2_smoke_k real_one tt tt) n) 0%Q.
Proof.
  intro n.
  (* Unfold the capped core and the kernel value (five layers: the two
     source-module definitions cb2_Delta_core/cb2_z plus the three
     b-group instance constants cb2_smoke_lmax/cb2_smoke_q/cb2_smoke_k);
     the pointwise gap difference closes to zero by conversion. *)
  apply qeq_imp_qeqT.
  unfold cb2_Delta_core, cb2_smoke_lmax, cb2_z, cb2_smoke_q, cb2_smoke_k.
  reflexivity.
Qed.

(* b-4. The negative witness: under the all-zero degeneration, no strict
   positivity witness of cb2_Delta_core exists. *)
Theorem cb2w_core_pos_death :
  Not (real_lt real_zero (cb2_Delta_core real_one cb2_smoke_lmax)).
Proof.
  exact (cb2w_gap_zero_no_lt real_zero (cb2_Delta_core real_one cb2_smoke_lmax)
           cb2w_core_gap_zero).
Qed.

Theorem cb2w_z_ub_core_death :
  Not (real_lt (cb2_z unit cb2_smoke_q cb2_smoke_k real_one tt tt)
               (cb2_Delta_core real_one cb2_smoke_lmax)).
Proof.
  exact (cb2w_gap_zero_no_lt
           (cb2_z unit cb2_smoke_q cb2_smoke_k real_one tt tt)
           (cb2_Delta_core real_one cb2_smoke_lmax)
           cb2w_core_gap_zero).
Qed.

(* b-5. The conjunction packing of the negative witnesses: the pointwise
   constantly-zero face times the two strict-witness non-existence
   certificates (Set-layer And over Set-layer Not). *)
Theorem cb2w_death_certificate :
  And (forall n : nat, QeqT (projT1 (cb2_Delta_core real_one cb2_smoke_lmax) n) 0%Q)
      (And (Not (real_lt real_zero (cb2_Delta_core real_one cb2_smoke_lmax)))
           (Not (real_lt (cb2_z unit cb2_smoke_q cb2_smoke_k real_one tt tt)
                         (cb2_Delta_core real_one cb2_smoke_lmax)))).
Proof.
  split.
  - exact cb2w_core_zero_pw.
  - split.
    + exact (fun H => cb2w_core_pos_death H).
    + exact (fun H => cb2w_z_ub_core_death H).
Qed.

End Cb2wPiece.

(* ============================================================ *)
(* Closing section: the assumption audit, one Print Assumptions   *)
(* per statement (each must report Closed under the global        *)
(* context).                                                      *)
(* ============================================================ *)

(* Part I (the uabp7an family). *)
Print Assumptions uabp7an_qneg0.
Print Assumptions uabp7an_qlt_half.
Print Assumptions uabp7an_half_add.
Print Assumptions uabp7an_half_lt.
Print Assumptions uabp7an_half_le.
Print Assumptions uabp7an_q4_lt_q2.
Print Assumptions uabp7an_half_lt_m0.
Print Assumptions uabp7an_abs_lb.
Print Assumptions uabp7an_pt_tail.
Print Assumptions uabp7an_core.
Print Assumptions uabp7an_abs_nonneg_uncond.
Print Assumptions uabp7an_uncond_to_eps.
Print Assumptions uabp7an_eps_to_uncond.

(* Part II (the uahlb family). *)
Print Assumptions uahlb_le_neq_lt.
Print Assumptions uahlb_le_abs_neq_lt.
Print Assumptions uahlb_half2_le_one.
Print Assumptions uahlb_half2_neq_one.
Print Assumptions uahlb_delta_star_bounded_half.

(* Part III (the uaft family). *)
Print Assumptions uaft_one_le_hi_sq_one.
Print Assumptions uaft_one_le_hi_sq_indep.
Print Assumptions uaft_factor_over_hi_one.
Print Assumptions uaft_singleton_nR_pos.
Print Assumptions uaft_singleton_nonempty_hand.
Print Assumptions uaft_singleton_nonempty_via_mother.
Print Assumptions uaft_swap_of_sum_eq_list_explicit.
Print Assumptions uaft_swap_list_carrier_id.
Print Assumptions uaft_swap_singleton_carrier.

(* Part IV (the uabp7 family). *)
Print Assumptions uabp7_delta_star_pos_mirror.
Print Assumptions uabp7_delta_star_pos_half.
Print Assumptions uabp7_omd_pos_mirror.
Print Assumptions uabp7_omd_lt_one_mirror.
Print Assumptions uabp7_omd_lt_one_half.
Print Assumptions uabp7_expf_wd_mirror.
Print Assumptions uabp7_kappa_lo_pos.
Print Assumptions uabp7_kappa_hi_pos.
Print Assumptions uabp7_kappa_opp_lt.
Print Assumptions uabp7_kappa_lo_lt_hi.
Print Assumptions uabp7_kappa_lo_hi_eq.
Print Assumptions uabp7_kappa_ds_lt_one.
Print Assumptions uabp7_kappa_omd_pos_inst.
Print Assumptions uabp7_kappa_omd_lt_one_inst.
Print Assumptions uabp7_kappa_in01_package.
Print Assumptions uabp7_sb_one_lo_lt_one.
Print Assumptions uabp7_sb_one_lo_lt_one_instant.
Print Assumptions uabp7_sb_one_lo_lt_one_chain.

(* Part V (the s1inst family). *)
Print Assumptions s1inst_exp_cong_zero.
Print Assumptions s1inst_real_mult_cancel_l.
Print Assumptions s1inst_p7a_expf_wd.
Print Assumptions s1inst_p7a_expf_wd_direct.
Print Assumptions s1inst_dual_cover.
Print Assumptions s1inst_p7a_expf_mono_le.

(* Part VI (the ubw_b family). *)
Print Assumptions ubw_b_lt_plus_compat_lt_le.
Print Assumptions ubw_b_mult_plus_distr_l.
Print Assumptions ubw_b_le_plus_r.
Print Assumptions ubw_b_req_le.
Print Assumptions ubw_b_plain_upgrade_eps.
Print Assumptions ubw_b_deslack_wall.
Print Assumptions ubw_b_twopt_mixed_sign.
Print Assumptions ubw_b_death_certificate.
Print Assumptions ubw_b_chain_eps_iter.
Print Assumptions ubw_b_cmk_eps_mirror.
Print Assumptions ubw_b_cmk_eps_mirror_le.
Print Assumptions ubw_b_omd_pos_supply.
Print Assumptions ubw_b_omd_lt_one_supply.
Print Assumptions ubw_b_step_eps_supply.
Print Assumptions ubw_b_cf2_certs.

(* Part VII (the cb2w family). *)
Print Assumptions cb2w_complete.
Print Assumptions cb2w_z_pw_one.
Print Assumptions cb2w_Delta_pw_two.
Print Assumptions cb2w_Delta_pos_half.
Print Assumptions cb2w_z_ub_lt.
Print Assumptions cb2w_z_lb_lt.
Print Assumptions cb2w_export_pack.
Print Assumptions cb2w_gap_zero_no_lt.
Print Assumptions cb2w_core_zero_pw.
Print Assumptions cb2w_core_pos_death.
Print Assumptions cb2w_core_gap_zero.
Print Assumptions cb2w_z_ub_core_death.
Print Assumptions cb2w_death_certificate.
