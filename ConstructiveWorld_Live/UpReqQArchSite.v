(* ========================================================================= *)
(* Module   : UpReqQArchSite                                                 *)
(* Mission. For rationals p, v, b with 0 < p < 1 and 0 < v, 0 < b, build an  *)
(*   explicit natural index j with (mixe_qpow p j) * v <= b, closing the     *)
(*   Q-arch site contract demanded by mix_k_select_bishop.                   *)
(* Dependencies. UpReqMixLogE, R2BishopLogSel, S02_CauchyComplete, Stdlib    *)
(*   QArith (QArith_base, Qround, Qring), Lia.                               *)
(* References. Bernoulli inequality via rb_bern_sharp'; Archimedean floor    *)
(*   station mixe_qfloor_lt on the rational line Q.                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live "" UpReqQArchSite.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith_base.
From Stdlib Require Import QArith.Qround.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import Lia.
Require Import S02_CauchyComplete.
Require Import UpReqMixLogE.
Require Import R2BishopLogSel.

Open Scope Q_scope.

(* ========================================================================= *)
(* Section 1. Ceiling station: j := S (Z.to_nat (Qfloor (x / y))) is an      *)
(* explicit nat index with x / y < mixe_qofnat j, by mixe_qfloor_lt alone.   *)
(* ========================================================================= *)
Definition qarch_ceil (x y : Q) : nat :=
  Datatypes.S (Z.to_nat (Qfloor (Qdiv x y))).

(* Section 2. Site theorem. The statement face matches the antecedent
   contract of mix_k_select_bishop verbatim: the four order antecedents
   use the boolean face QltT and the witness body is the boolean face
   QleT', so the whole statement is Set carried and projT1 extracts. *)
Theorem qarch_site : forall (p v b : Q),
  QltT 0 p -> QltT p 1 -> QltT 0 v -> QltT 0 b ->
  sigT (fun j : nat => QleT' (mixe_qpow p j * v) b).
Proof.
  intros p v b Hp0 Hp1 Hv Hb.
  (* Section 3. Propositional shadows of the four antecedents, used only as
     scaffolding inside the chain; every exit returns to a Set face. *)
  pose proof (QltT_to_Qlt 0 p Hp0) as Hp0p.
  pose proof (QltT_to_Qlt p 1 Hp1) as Hp1p.
  pose proof (QltT_to_Qlt 0 v Hv) as Hvp.
  pose proof (QltT_to_Qlt 0 b Hb) as Hbp.
  (* 0 < w <= 1 for w := 1 - p *)
  assert (Hw0s : (0 < 1 - p)%Q) by (exact (proj1 (Qlt_minus_iff p 1) Hp1p)).
  assert (Hp0le : (0 <= p)%Q) by (apply (Qlt_le_weak 0%Q p); exact Hp0p).
  assert (Hw1 : ((1 - p) <= 1)%Q).
  { pose proof (Qopp_le_compat 0%Q p Hp0le) as H1.
    pose proof (Qplus_le_compat (- p)%Q (- 0)%Q 1%Q 1%Q H1 (Qle_refl 1%Q)) as H2.
    assert (Hr1 : (- p + 1)%Q == (1 - p)%Q) by ring.
    rewrite Hr1 in H2.
    assert (Hr2 : (- 0 + 1)%Q == 1%Q) by ring.
    rewrite Hr2 in H2.
    exact H2. }
  assert (Hw0le : (0 <= 1 - p)%Q) by (apply (Qlt_le_weak 0%Q (1 - p)%Q); exact Hw0s).
  assert (Hv0le : (0 <= v)%Q) by (apply (Qlt_le_weak 0%Q v); exact Hvp).
  assert (Hb0le : (0 <= b)%Q) by (apply (Qlt_le_weak 0%Q b); exact Hbp).
  (* Section 4. b * w > 0 and its nonvanishing. *)
  assert (Hbw : (0 < b * (1 - p))%Q)
    by (apply (Qmult_lt_0_compat b (1 - p)%Q Hbp Hw0s)).
  assert (Hbwne : ~ ((b * (1 - p)) == 0)%Q).
  { intro Hz.
    apply (Qlt_not_eq 0%Q (b * (1 - p))%Q Hbw).
    exact (Qeq_sym (b * (1 - p))%Q 0%Q Hz). }
  (* Section 5. Archimedean station: v / (b*w) < mixe_qofnat j with j
     explicit; then the division algebra v / (b*w) * (w*b) == v. *)
  assert (Harch : (Qdiv v (b * (1 - p)) <
                   mixe_qofnat (qarch_ceil v (b * (1 - p))))%Q).
  { exact (QltT_to_Qlt _ _ (mixe_qfloor_lt (Qdiv v (b * (1 - p))%Q))). }
  assert (Hinv1 : (Qinv (b * (1 - p)) * (b * (1 - p)) == 1)%Q).
  { rewrite (Qmult_comm (Qinv (b * (1 - p))) (b * (1 - p))).
    apply (Qmult_inv_r (b * (1 - p))%Q).
    exact Hbwne. }
  assert (HdivA : (Qdiv v (b * (1 - p)) * ((1 - p) * b) == v)%Q).
  { unfold Qdiv.
    rewrite (Qmult_comm (1 - p) b).
    rewrite <- Qmult_assoc.
    rewrite Hinv1.
    apply (Qmult_1_r v). }
  assert (Hwb0 : (0 < (1 - p) * b)%Q)
    by (apply (Qmult_lt_0_compat (1 - p)%Q b Hw0s Hbp)).
  assert (Hvlt : (v < mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b)%Q).
  { pose proof (Qmult_lt_compat_r (Qdiv v (b * (1 - p)))
                  (mixe_qofnat (qarch_ceil v (b * (1 - p))))
                  ((1 - p) * b) Hwb0 Harch) as Hm.
    rewrite HdivA in Hm.
    rewrite Qmult_assoc in Hm.
    exact Hm. }
  (* Section 6. j*w >= 0; 1 + j*w > 0; Bernoulli sharpening on p. *)
  assert (Hjw : (0 <= mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
  { pose proof (QleT'_to_Qle 0 (mixe_qofnat (qarch_ceil v (b * (1 - p))))
                  (mixe_qofnat_nonneg (qarch_ceil v (b * (1 - p))))) as Hjn.
    apply (Qmult_le_0_compat (mixe_qofnat (qarch_ceil v (b * (1 - p)))) (1 - p)%Q).
    - exact Hjn.
    - exact Hw0le. }
  assert (H01 : (0 < 1)%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HS0 : (0 < 1 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
  { apply (Qlt_le_trans 0%Q 1%Q).
    - exact H01.
    - exact (Qplus_le_compat 1%Q 1%Q 0%Q
               (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))
               (Qle_refl 1%Q) Hjw). }
  assert (Hbern : (mixe_qpow p (qarch_ceil v (b * (1 - p))) *
                   (1 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p)) <= 1)%Q).
  { pose proof (rb_bern_sharp' p (qarch_ceil v (b * (1 - p)))
                  (qltT_leT' 0 p Hp0) Hp1) as HbS.
    exact (QleT'_to_Qle _ _ HbS). }
  set (S := (1 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
  (* Section 7. Chain one: (p^j * S) * v <= 1 * v. *)
  assert (Hstep1 : ((mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) * v <= 1 * v)%Q).
  { apply (Qmult_le_compat_r (mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) 1%Q v).
    - exact Hbern.
    - exact Hv0le. }
  (* Section 8. Chain two: j*w*b <= S*b, with the 0 + j*w relay station. *)
  assert (Hstep2 : (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b <= S * b)%Q).
  { apply (Qmult_le_compat_r (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p)) S b).
    - apply (Qle_trans _ (0 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q).
      + assert (Hj0 : (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) ==
                       0 + mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q) by ring.
        exact (QleT'_to_Qle _ _ (mixe_qeq_le _ _ Hj0)).
      + exact (Qplus_le_compat 0%Q 1%Q
                 (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))
                 (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))
                 (Qlt_le_weak 0%Q 1%Q H01)
                 (Qle_refl (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p))%Q)).
    - exact Hb0le. }
  (* Section 9. Full chain: (p^j * S) * v <= S * b. *)
  assert (Hchain : ((mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) * v <= S * b)%Q).
  { apply (Qle_trans _ _ _ Hstep1).
    apply (Qle_trans _ (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b)%Q).
    - rewrite Qmult_1_l.
      apply (Qlt_le_weak v (mixe_qofnat (qarch_ceil v (b * (1 - p))) * (1 - p) * b)%Q).
      exact Hvlt.
    - exact Hstep2. }
  (* Section 10. Move S to the left factor, then cancel the positive S. *)
  assert (HeqS : ((mixe_qpow p (qarch_ceil v (b * (1 - p))) * S) * v ==
                  S * (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v))%Q) by ring.
  rewrite HeqS in Hchain.
  rewrite (Qmult_comm S (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v)) in Hchain.
  rewrite (Qmult_comm S b) in Hchain.
  (* Section 11. Witness delivery: exit back to the Set face QleT'. *)
  exists (qarch_ceil v (b * (1 - p))).
  exact (Qle_to_QleT' (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v) b
          (Qmult_lt_0_le_reg_r
            (mixe_qpow p (qarch_ceil v (b * (1 - p))) * v) b S HS0 Hchain)).
Defined.

(* Section 12. Extraction wrapper: j as a pure computational nat. The four
   boolean antecedents erase at extraction time, so the extracted term is
   a function into nat. *)
Definition qarch_site_j (p v b : Q)
  (Hp0 : QltT 0 p) (Hp1 : QltT p 1) (Hv : QltT 0 v) (Hb : QltT 0 b) : nat :=
  projT1 (qarch_site p v b Hp0 Hp1 Hv Hb).

(* Kernel audit: both constants close under the global context. *)
Print Assumptions qarch_site.
Print Assumptions qarch_site_j.
