(* ========================================================================= *)
(* Module   : UpReqQArchSite                                                *)
(* Mission. Constructive closure of the Archimedean site premise of the     *)
(*            bishop selection contract: for p, v, b : Q with 0 < p < 1,    *)
(*            0 < v, 0 < b, an explicit computable exponent j : nat         *)
(*            witnesses p^j * v <= b, carried as sigT over j; the witness   *)
(*            is the ceiling exponent S (Z.to_nat (Qfloor (v/(b*(1-p))))).  *)
(* Dependencies. UpReqMixLogE (mixe_qpow, mixe_qofnat, mixe_qofnat_nonneg,  *)
(*            mixe_qfloor_lt, mixe_qlt_01, mixe_qeq_le), R2BishopLogSel     *)
(*            (rb_bern_sharp'), S02_CauchyComplete (QltT, QleT' and the     *)
(*            Qlt/Qle order bridges); Stdlib QArith/Qround/ZArith.          *)
(* References. Baseline rational-layer piece UpReqQArchSite.v: same theorem *)
(*            shape and witness formula; premise faces lifted from Prop Qlt *)
(*            to the decidable Set form QltT, conclusion face Qle -> QleT'. *)
(* Constructivity. Statement face is zero-Prop: the four premises and the   *)
(*            sigT conclusion component are Set-valued (QltT/QleT' are Id   *)
(*            over boolean comparisons), so projT1 extracts j as pure nat   *)
(*            computation. Proof body: constructive Q-order reasoning only, *)
(*            no classical logic, no axioms, no admits. All definitions are *)
(*            transparent (Defined); no Qed-closed bridge, hence no Qed.    *)
(* Build. rocq c -native-compiler no -q -Q <world root> ""                  *)
(*            UpReqQArchSite.v (single shot, this directory as workdir).    *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qround.
From Stdlib Require Import ZArith.ZArith.

Require Import S02_CauchyComplete
  ( QltT, QleT', QltT_to_Qlt, Qle_to_QleT', QleT'_to_Qle ).
Require Import UpReqMixLogE.
Require Import R2BishopLogSel.

Open Scope Q_scope.

(* ============================================================ *)
(* Site selector: j := S (Z.to_nat (Qfloor (x / y))), the explicit ceiling    *)
(* exponent of x / y. mixe_qfloor_lt gives x / y < mixe_qofnat j with no      *)
(* premise at all, and the returned exponent is pure nat computation.         *)
(* ============================================================ *)
Definition qarch_ceil (x y : Q) : nat :=
  Datatypes.S (Z.to_nat (Qfloor (Qdiv x y))).

(* ============================================================ *)
(* The site theorem: an explicit exponent j caps p^j * v under b.             *)
(* Premise and conclusion faces are the decidable Set forms QltT / QleT';     *)
(* the proof body chains constructive Q-order reasoning only.                 *)
(* ============================================================ *)
Theorem qarch_site : forall (p v b : Q),
  QltT 0 p -> QltT p 1 -> QltT 0 v -> QltT 0 b ->
  sigT (fun j : nat => QleT' (mixe_qpow p j * v) b).
Proof.
  intros p v b Hp0 Hp1 Hv Hb.
  (* Prop mirrors of the Set premises (internal reasoning only) *)
  assert (Hp0q : (0 < p)%Q) by exact (QltT_to_Qlt 0 p Hp0).
  assert (Hp1q : (p < 1)%Q) by exact (QltT_to_Qlt p 1 Hp1).
  assert (Hvq : (0 < v)%Q) by exact (QltT_to_Qlt 0 v Hv).
  assert (Hbq : (0 < b)%Q) by exact (QltT_to_Qlt 0 b Hb).
  assert (Hp0T : QleT' 0 p)
    by exact (Qle_to_QleT' 0 p (Qlt_le_weak 0 p Hp0q)).
  (* 0 < w <= 1 for w := 1 - p *)
  assert (Hw0s : (0 < 1 - p)%Q) by exact (proj1 (Qlt_minus_iff p 1) Hp1q).
  assert (Hp0le : (0 <= p)%Q) by exact (Qlt_le_weak 0 p Hp0q).
  assert (Hw1 : ((1 - p) <= 1)%Q).
  { pose proof (Qopp_le_compat 0 p Hp0le) as H1.
    pose proof (Qplus_le_compat (- p) (- 0) 1 1 H1 (Qle_refl 1)) as H2.
    assert (Hr1 : (- p + 1)%Q == (1 - p)%Q) by ring.
    rewrite Hr1 in H2.
    assert (Hr2 : (- 0 + 1)%Q == 1%Q) by ring.
    rewrite Hr2 in H2.
    exact H2. }
  assert (Hw0le : (0 <= 1 - p)%Q) by exact (Qlt_le_weak 0 (1 - p) Hw0s).
  assert (Hb0le : (0 <= v)%Q) by exact (Qlt_le_weak 0 v Hvq).
  assert (Hbb0le : (0 <= b)%Q) by exact (Qlt_le_weak 0 b Hbq).
  (* b * w > 0 and its nonvanishing *)
  assert (Hbw : (0 < b * (1 - p))%Q)
    by exact (Qmult_lt_0_compat b (1 - p) Hbq Hw0s).
  assert (Hbwne : ~ ((b * (1 - p)) == 0)%Q).
  { intro Hz.
    apply (Qlt_not_eq 0 (b * (1 - p)) Hbw).
    exact (Qeq_sym (b * (1 - p)) 0 Hz). }
  (* Archimedean step: v / (b * w) < mixe_qofnat j, premise-free *)
  assert (Harch : (Qdiv v (b * (1 - p)) <
                   mixe_qofnat (qarch_ceil v (b * (1 - p))))%Q).
  { exact (QltT_to_Qlt _ _ (mixe_qfloor_lt (Qdiv v (b * (1 - p))))). }
  (* division algebra: v / (b * w) * (w * b) == v *)
  assert (Hinv1 : (Qinv (b * (1 - p)) * (b * (1 - p)) == 1)%Q).
  { rewrite (Qmult_comm (Qinv (b * (1 - p))) (b * (1 - p))).
    apply (Qmult_inv_r (b * (1 - p))).
    exact Hbwne. }
  assert (HdivA : (Qdiv v (b * (1 - p)) * ((1 - p) * b) == v)%Q).
  { unfold Qdiv.
    rewrite (Qmult_comm (1 - p) b).
    rewrite <- Qmult_assoc.
    rewrite Hinv1.
    apply (Qmult_1_r v). }
  (* multiply the strict side by w * b > 0: v < j * w * b *)
  assert (Hwb0 : (0 < (1 - p) * b)%Q)
    by exact (Qmult_lt_0_compat (1 - p) b Hw0s Hbq).
  assert (Hvlt : (v < mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b)%Q).
  { pose proof (Qmult_lt_compat_r (Qdiv v (b * (1 - p)))
                  (mixe_qofnat (qarch_ceil v (b * (1 - p))))
                  ((1 - p) * b) Hwb0 Harch) as Hm.
    rewrite HdivA in Hm.
    rewrite Qmult_assoc in Hm.
    exact Hm. }
  (* j * w >= 0; 1 + j * w > 0; the Bernoulli sharpened step *)
  assert (Hjw : (0 <= mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
  { apply (Qmult_le_0_compat (mixe_qofnat (qarch_ceil v (b * (1 - p)))) (1 - p)).
    - exact (QleT'_to_Qle _ _ (mixe_qofnat_nonneg (qarch_ceil v (b * (1 - p))))).
    - exact Hw0le. }
  assert (H01 : (0 < 1)%Q) by exact (QltT_to_Qlt 0 1 mixe_qlt_01).
  assert (HS0 : (0 < 1 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
  { apply (Qlt_le_trans 0 1).
    - exact H01.
    - exact (Qplus_le_compat 1 1 0
               (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))
               (Qle_refl 1) Hjw). }
  assert (Hbern : (mixe_qpow p (qarch_ceil v (b * (1 - p))) *
                   (1 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p)) <= 1)%Q).
  { exact (QleT'_to_Qle _ _
             (rb_bern_sharp' p (qarch_ceil v (b * (1 - p))) Hp0T Hp1)). }
  set (S := (1 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
  (* chain one: (p^j * S) * v <= 1 * v *)
  assert (Hstep1 : ((mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) * v <= 1 * v)%Q).
  { apply (Qmult_le_compat_r (mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) 1 v).
    - exact Hbern.
    - exact Hb0le. }
  (* chain two: j * w * b <= S * b (shift j * w <= 1 + j * w through 0 + j * w) *)
  assert (Hstep2 : (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b <= S * b)%Q).
  { apply (Qmult_le_compat_r (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p)) S b).
    - apply (Qle_trans _ (0 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))).
      + apply QleT'_to_Qle. apply mixe_qeq_le. ring.
      + exact (Qplus_le_compat 0 1
                 (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))
                 (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))
                 (Qlt_le_weak 0 1 H01)
                 (Qle_refl (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p)))).
    - exact Hbb0le. }
  (* total chain: (p^j * S) * v <= S * b *)
  assert (Hchain : ((mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) * v <= S * b)%Q).
  { apply (Qle_trans _ _ _ Hstep1).
    apply (Qle_trans _ (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b)).
    - rewrite Qmult_1_l.
      apply (Qlt_le_weak v (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b)).
      exact Hvlt.
    - exact Hstep2. }
  (* move S to the right factor, then cancel the positive S on the right *)
  assert (HeqS : ((mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) * v ==
                  S * (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v))%Q) by ring.
  rewrite HeqS in Hchain.
  rewrite (Qmult_comm S (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v)) in Hchain.
  rewrite (Qmult_comm S b) in Hchain.
  (* deliver the site witness *)
  exists (qarch_ceil v (b * (1 - p))).
  apply Qle_to_QleT'.
  exact (Qmult_lt_0_le_reg_r (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v) b S
           HS0 Hchain).
Defined.

(* Extraction face: the exponent constructor. The sigT elimination goes     *)
(* through this explicitly type-annotated definition; projT1 keeps the      *)
(* computation on the pure nat/Q layer.                                     *)
Definition qarch_site_j (p v b : Q)
  (Hp0 : QltT 0 p) (Hp1 : QltT p 1) (Hv : QltT 0 v) (Hb : QltT 0 b) : nat :=
  projT1 (qarch_site p v b Hp0 Hp1 Hv Hb).

(* ============================================================ *)
(* Computation pin of the selector formula (no statement face):              *)
(* 1 / (1/2) = 2 floors to 2, so the ceiling exponent is 3.                  *)
(* ============================================================ *)

Eval vm_compute in (qarch_ceil 1 (1 # 2)).

(* ============================================================ *)
(* Assumption audit                                                          *)
(* ============================================================ *)

Print Assumptions qarch_site.
Print Assumptions qarch_site_j.
