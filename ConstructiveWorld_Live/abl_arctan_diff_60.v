(* ========================================================================= *)
(* Module   : abl_arctan_diff_60                                           *)
(* Mission. Point-engine block for the arctan difference identity: the      *)
(*            division-free Qinv slope identity, the convexity kernel       *)
(*            (|x|<=1, |x+h|<=1, 0<=k<=1 gives |x+k*h|<=1), the Real        *)
(*            certificate 1+w*w > 0, the positivity lift for                *)
(*            D = 1+(x+h)*x with kernel |inv(D)*h| <= 1/3, the              *)
(*            slope identity s*inv(1+u^2) - dw*inv(1+w0^2) ==               *)
(*            s^2*v*inv((1+(u+s)v)*(1+u^2)) by real_eq, and its <= 1        *)
(*            corollary form.                                               *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*            S07_RealSetoidExpLog, S09_EntropyReal, S11_TP3B5,             *)
(*            abl_arctan_diff_20, abl_arctan_cert_bridge_21; Stdlib         *)
(*            QArith/Arith/Setoid/Morphisms/Lia/Extraction.                 *)
(* References. NsepBudgetVerify.v (header and audit form); S01_BaseRing.v   *)
(*            and LW0LeibWindow.v (decidable Q-order bridge family).        *)
(* Constructivity. statement faces are Set-sorted throughout: Q hypotheses  *)
(*            use the decidable QltT/QleT' faces, Q conclusions use         *)
(*            QeqT/QleT', Real faces use the landed Set-sorted real_lt      *)
(*            and real_eq carriers of S02_CauchyComplete (QltT nested in    *)
(*            sigT only as mirrored from those landed carriers), and the    *)
(*            real_inv_pos disclosure rides a sigT with a QeqT point face.  *)
(*            Proof bodies use constructive Prop reasoning only (field,     *)
(*            ring, lia on the decidable Q faces, NatLe lifts); Qed closes  *)
(*            the Set-sorted carrier lemmas as opaque proofs, all           *)
(*            definitions are transparent (none is added here); zero        *)
(*            axioms, zero proof escapes, zero classical logic; extraction  *)
(*            of the conclusion carriers is part of the closing audit.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" single shot. *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S09_EntropyReal.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_cert_bridge_21.
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* P1. Q point engine for the slope identity (division-free      *)
(*   Qinv form): with 1+(u+s)*v > 0 and 1+u*v > 0,               *)
(*   s/A - [dw point form]*[D^2/G] == s^2*v/((1+(u+s)*v)*A),     *)
(*   where A = 1+u^2, G = (1+u^2)(1+v^2), and the dw point form  *)
(*   is stated in the joined-inverse shape produced by the       *)
(*   landed w-increment engine of abl_arctan_cert_bridge_21.     *)
(* ============================================================ *)
Lemma abl9_slope_pt : forall u v s : Q,
  QltT 0 (1 + (u + s) * v) -> QltT 0 (1 + u * v) ->
  QeqT (s * Qinv (1 + u * u)
        + - ((s * (1 + v * v)
                * Qinv ((1 + (u + s) * v) * (1 + u * v)))
             * ((1 + u * v) * (1 + u * v)
                  * Qinv ((1 + u * u) * (1 + v * v)))))
       (s * s * v * Qinv ((1 + (u + s) * v) * (1 + u * u))).
Proof.
  intros u v s H1 H2.
  apply qeq_imp_qeqT.
  assert (Hlt1 : Qlt 0 (1 + (u + s) * v)) by (apply QltT_to_Qlt; exact H1).
  assert (Hlt2 : Qlt 0 (1 + u * v)) by (apply QltT_to_Qlt; exact H2).
  assert (Hne1 : ~ (1 + (u + s) * v == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (1 + (u + s) * v) Hlt1).
    apply Qeq_sym. exact Hz. }
  assert (Hne2 : ~ (1 + u * v == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (1 + u * v) Hlt2).
    apply Qeq_sym. exact Hz. }
  assert (HneA : ~ (1 + u * u == 0)).
  { intros Hz. destruct (abl9_q_pos_sq u (qeq_imp_qeqT _ _ Hz)). }
  assert (HneB : ~ (1 + v * v == 0)).
  { intros Hz. destruct (abl9_q_pos_sq v (qeq_imp_qeqT _ _ Hz)). }
  assert (Hne1c : ~ ((1 + (u + s) * v) * (1 + u * v) == 0)).
  { intros Hz. destruct (Qmult_integral (1 + (u + s) * v) (1 + u * v) Hz)
      as [Hz1 | Hz2].
    - exact (Hne1 Hz1).
    - exact (Hne2 Hz2). }
  assert (HneG : ~ ((1 + u * u) * (1 + v * v) == 0)).
  { intros Hz. destruct (Qmult_integral (1 + u * u) (1 + v * v) Hz)
      as [Hz1 | Hz2].
    - exact (HneA Hz1).
    - exact (HneB Hz2). }
  field. repeat split; assumption.
Qed.

(* ============================================================ *)
(* P2. Q convexity kernel: |x| <= 1, |x+h| <= 1, 0 <= k <= 1     *)
(*   give |x + k*h| <= 1, via x + k*h == (1-k)*x + k*(x+h),      *)
(*   the triangle inequality and nonnegative-coefficient mixing. *)
(* ============================================================ *)
Lemma abl9_conv_bnd_pt : forall x t k : Q,
  QleT' (Qabs x) 1 -> QleT' (Qabs (x + t)) 1 ->
  QleT' 0 k -> QleT' k 1 ->
  QleT' (Qabs (x + k * t)) 1.
Proof.
  intros x t k Hx Hxt Hk0 Hk1.
  apply Qle_to_QleT'.
  assert (Hx' : Qle (Qabs x) 1) by (apply QleT'_to_Qle; exact Hx).
  assert (Hxt' : Qle (Qabs (x + t)) 1) by (apply QleT'_to_Qle; exact Hxt).
  assert (Hk0' : Qle 0 k) by (apply QleT'_to_Qle; exact Hk0).
  assert (Hk1' : Qle k 1) by (apply QleT'_to_Qle; exact Hk1).
  assert (H1m : Qle 0 (1 - k)).
  { assert (Hopp : Qle (-1) (- k)) by (apply (Qopp_le_compat k 1); exact Hk1').
    assert (Hadd : Qle (-1 + 1) (- k + 1))
      by (apply (Qplus_le_compat (-1) (- k) 1 1);
            [exact Hopp | apply Qle_refl]).
    assert (E0 : 0 == -1 + 1) by ring.
    assert (E1 : - k + 1 == 1 - k) by ring.
    apply (Qle_trans 0 (-1 + 1) (1 - k)).
    - apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. exact E0.
    - apply (Qle_trans (-1 + 1) (- k + 1) (1 - k)).
      + exact Hadd.
      + apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. exact E1. }
  assert (Hsplit : x + k * t == (1 - k) * x + k * (x + t)) by ring.
  apply (Qle_trans (Qabs (x + k * t))
                   ((1 - k) * Qabs x + k * Qabs (x + t)) 1).
  - apply (Qle_trans (Qabs (x + k * t))
           (Qabs ((1 - k) * x + k * (x + t)))
           ((1 - k) * Qabs x + k * Qabs (x + t))).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. exact Hsplit.
    + apply (Qle_trans (Qabs ((1 - k) * x + k * (x + t)))
             (Qabs ((1 - k) * x) + Qabs (k * (x + t)))
             ((1 - k) * Qabs x + k * Qabs (x + t))).
      * apply Qabs_triangle.
      * apply Qplus_le_compat.
        -- rewrite Qabs_Qmult.
           assert (Habs1m : Qabs (1 - k) == 1 - k)
             by (apply Qabs_pos; exact H1m).
           rewrite Habs1m. apply Qle_refl.
        -- rewrite Qabs_Qmult.
           assert (Habsk : Qabs k == k) by (apply Qabs_pos; exact Hk0').
           rewrite Habsk. apply Qle_refl.
  - apply (Qle_trans ((1 - k) * Qabs x + k * Qabs (x + t))
                     ((1 - k) * 1 + k * 1) 1).
    + apply Qplus_le_compat.
      * rewrite (Qmult_comm (1 - k) (Qabs x)). rewrite (Qmult_comm (1 - k) 1).
        apply (Qmult_le_compat_r (Qabs x) 1 (1 - k)).
        -- exact Hx'.
        -- exact H1m.
      * rewrite (Qmult_comm k (Qabs (x + t))). rewrite (Qmult_comm k 1).
        apply (Qmult_le_compat_r (Qabs (x + t)) 1 k).
        -- exact Hxt'.
        -- exact Hk0'.
    + apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* ============================================================ *)
(* P3. Unconditional Real certificate 0 < 1 + w*w, riding the    *)
(*   landed Set-sorted real_lt carrier with witness 1/2 at       *)
(*   every coordinate.                                           *)
(* ============================================================ *)
Lemma abl9_wsq_pos : forall w : Real,
  real_lt real_zero (real_plus real_one (real_mult w w)).
Proof.
  intros w.
  unfold real_lt.
  exists (1 # 2). split.
  - reflexivity.
  - exists (0%nat). intros n Hn.
    apply Qlt_to_QltT.
    apply (Qlt_le_trans (1 # 2) 1
             (projT1 (real_plus real_one (real_mult w w)) n
              - projT1 real_zero n)).
    + unfold Qlt. simpl. lia.
    + apply (Qle_trans 1 (1 + projT1 w n * projT1 w n)
             (projT1 (real_plus real_one (real_mult w w)) n
              - projT1 real_zero n)).
      * apply (Qle_trans 1 (1 + 0) (1 + projT1 w n * projT1 w n)).
        -- apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply (Qplus_le_compat 1 1 0 (projT1 w n * projT1 w n)).
           ++ apply Qle_refl.
           ++ apply QleT'_to_Qle. apply Qsquare_nonneg.
      * apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult w w) n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj w w n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        cbn [projT1 real_zero]. ring.
Qed.

(* ============================================================ *)
(* P4. Pointwise-to-Real lift: if |x_n| <= 1 and |h_n| <= 1/4    *)
(*   at every coordinate, then D = 1 + (x+h)*x is a strictly     *)
(*   positive Real (witness 1/2, rate 0), since D >= 3/4         *)
(*   pointwise by the landed path-denominator kernel.            *)
(* ============================================================ *)
Lemma abl9_D_pos_cond : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hhb : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)),
  real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)).
Proof.
  intros x h Hx Hhb.
  unfold real_lt.
  exists (1 # 2). split.
  - reflexivity.
  - exists (0%nat). intros n Hn.
    apply Qlt_to_QltT.
    apply (Qlt_le_trans (1 # 2) (3 # 4)
             (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
              - projT1 real_zero n)).
    + unfold Qlt. simpl. lia.
    + apply (Qle_trans (3 # 4)
             (1 + (projT1 x n + projT1 h n) * projT1 x n)
             (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
              - projT1 real_zero n)).
      * apply QleT'_to_Qle.
        apply (abl9_q_path_den (projT1 x n) (projT1 h n)).
        -- apply QleT'_to_Qle. apply Hx.
        -- apply QleT'_to_Qle. apply Hhb.
      * apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        cbn [projT1 real_zero]. ring.
Qed.

(* ============================================================ *)
(* P5. Q point kernel for the W domain certificate:              *)
(*   D >= 3/4 and |h| <= 1/4 give |inv(D)*h| <= 1/3              *)
(*   (inv(D) <= 4/3 and the nonnegative mixing 4/3 * 1/4 = 1/3). *)
(* ============================================================ *)
Lemma abl9_invq_bnd : forall Dq hq : Q,
  QleT' (3 # 4) Dq -> QleT' (Qabs hq) (1 # 4) ->
  QleT' (Qabs (Qinv Dq * hq)) (1 # 3).
Proof.
  intros Dq hq Hd Hh.
  apply (qleT'_trans (Qabs (Qinv Dq * hq)) (Qabs (Qinv Dq) * Qabs hq) (1 # 3)).
  - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_Qmult.
  - apply Qle_to_QleT'.
    apply (Qle_trans (Qabs (Qinv Dq) * Qabs hq)
             ((4 # 3) * (1 # 4)) (1 # 3)).
    + apply (Qmult_le_compat_nonneg (Qabs (Qinv Dq)) (4 # 3)
               (Qabs hq) (1 # 4)).
      * split.
        -- apply Qabs_nonneg.
        -- assert (HdQ : Qle (3 # 4) Dq) by (apply QleT'_to_Qle; exact Hd).
           assert (Hpos : Qlt 0 Dq).
           { assert (H12 : Qlt 0 (1 # 2)) by (unfold Qlt; simpl; lia).
             assert (H34 : Qlt (1 # 2) (3 # 4)) by (unfold Qlt; simpl; lia).
             apply (Qlt_trans 0 (1 # 2) Dq).
             - exact H12.
             - exact (Qlt_le_trans (1 # 2) (3 # 4) Dq H34 HdQ). }
           assert (Habsinv : Qabs (Qinv Dq) == Qinv Dq).
           { apply (Qabs_pos (Qinv Dq)).
             apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hpos. }
           rewrite Habsinv.
           assert (H34pos : Qlt 0 (3 # 4)) by (unfold Qlt; simpl; lia).
           assert (Hinv34 : Qinv (3 # 4) == (4 # 3)) by reflexivity.
           destruct (Qle_lt_or_eq (3 # 4) Dq HdQ) as [Hlt | Heq].
           ++ rewrite <- Hinv34. apply Qlt_le_weak.
              exact (proj1 (Qinv_lt_contravar (3 # 4) Dq H34pos Hpos) Hlt).
           ++ rewrite (Qeq_sym _ _ Heq). apply Qle_refl.
      * split.
        -- apply Qabs_nonneg.
        -- apply QleT'_to_Qle. exact Hh.
    + apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* ============================================================ *)
(* P5b. Definitional disclosure of real_inv_pos: its coordinate  *)
(*   at m is inv(d_m) for m >= N and inv(d_N) otherwise, where   *)
(*   N is the rate coordinate of the positivity certificate.     *)
(*   The point face is the decidable QeqT; the two branches are  *)
(*   read off by conversion from the transparent definition.     *)
(* ============================================================ *)
Lemma abl9_inv_pos_shape : forall (D : Real) (HD : real_lt real_zero D),
  sigT (fun N : nat => forall m : nat,
    QeqT (projT1 (real_inv_pos D HD) m)
         (if Nat.leb N m then Qinv (projT1 D m) else Qinv (projT1 D N))).
Proof.
  intros D HD.
  destruct D as [u Hu].
  destruct HD as [eps0 [Heps0 [N0 HN0]]].
  exists N0. intros m.
  apply qeq_imp_qeqT.
  reflexivity.
Qed.

(* ============================================================ *)
(* P6. Pointwise domain certificate for W = inv(D)*h: with the   *)
(*   positivity certificate HD for D = 1+(x+h)*x (any one, via   *)
(*   the disclosure of P5b) and |x_n| <= 1, |h_n| <= 1/4 at      *)
(*   every coordinate, every coordinate of W satisfies           *)
(*   |W_n| <= 1/3. Both the late branch (n >= N, inv(d_n)) and   *)
(*   the early branch (n < N, inv(d_N)) pass through the same    *)
(*   pointwise 3/4 lower bound of D1.                            *)
(* ============================================================ *)
Lemma abl9_W_dom_cond : forall (x h : Real)
  (HD : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hhb : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)),
  forall n : nat,
  QleT' (Qabs (projT1 (real_mult (real_inv_pos
             (real_plus real_one (real_mult (real_plus x h) x)) HD) h) n))
        (1 # 3).
Proof.
  intros x h HD Hx Hhb n.
  destruct (abl9_inv_pos_shape
              (real_plus real_one (real_mult (real_plus x h) x)) HD)
    as [Ninv HNinv].
  assert (Hm : projT1 (real_mult (real_inv_pos
                     (real_plus real_one (real_mult (real_plus x h) x)) HD)
                     h) n
            == projT1 (real_inv_pos
                        (real_plus real_one (real_mult (real_plus x h) x)) HD) n
               * projT1 h n)
    by (rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_inv_pos
                    (real_plus real_one (real_mult (real_plus x h) x)) HD) h n));
        reflexivity).
  assert (Hd1n : projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
            == 1 + (projT1 x n + projT1 h n) * projT1 x n).
  { rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)). reflexivity. }
  assert (HdN : projT1 (real_plus real_one (real_mult (real_plus x h) x)) Ninv
            == 1 + (projT1 x Ninv + projT1 h Ninv) * projT1 x Ninv).
  { rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus x h) x) Ninv)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x Ninv)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h Ninv)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj Ninv)). reflexivity. }
  destruct (Nat.leb Ninv n) eqn:E.
  - assert (Hshape : Qabs (projT1 (real_mult (real_inv_pos
                        (real_plus real_one (real_mult (real_plus x h) x)) HD)
                        h) n)
              == Qabs (Qinv (projT1 (real_plus real_one
                                (real_mult (real_plus x h) x)) n)
                       * projT1 h n)).
    { rewrite Hm. rewrite (qeqT_imp_qeq _ _ (HNinv n)). rewrite E. reflexivity. }
    assert (Hfin : Qle (Qabs (projT1 (real_mult (real_inv_pos
                        (real_plus real_one (real_mult (real_plus x h) x)) HD)
                        h) n)) (1 # 3)).
    { rewrite Hshape.
      apply QleT'_to_Qle.
      apply (abl9_invq_bnd
               (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n)
               (projT1 h n)).
      + apply (qleT'_trans (3 # 4)
                 (1 + (projT1 x n + projT1 h n) * projT1 x n)
                 (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n)).
        * apply (abl9_q_path_den (projT1 x n) (projT1 h n)).
          -- apply QleT'_to_Qle. apply Hx.
          -- apply QleT'_to_Qle. apply Hhb.
        * apply qeq_leT'. apply qeq_imp_qeqT. apply Qeq_sym. exact Hd1n.
      + exact (Hhb n). }
    exact (Qle_to_QleT' _ _ Hfin).
  - assert (Hshape : Qabs (projT1 (real_mult (real_inv_pos
                        (real_plus real_one (real_mult (real_plus x h) x)) HD)
                        h) n)
              == Qabs (Qinv (projT1 (real_plus real_one
                                (real_mult (real_plus x h) x)) Ninv)
                       * projT1 h n)).
    { rewrite Hm. rewrite (qeqT_imp_qeq _ _ (HNinv n)). rewrite E. reflexivity. }
    assert (Hfin : Qle (Qabs (projT1 (real_mult (real_inv_pos
                        (real_plus real_one (real_mult (real_plus x h) x)) HD)
                        h) n)) (1 # 3)).
    { rewrite Hshape.
      apply QleT'_to_Qle.
      apply (abl9_invq_bnd
               (projT1 (real_plus real_one (real_mult (real_plus x h) x)) Ninv)
               (projT1 h n)).
      + apply (qleT'_trans (3 # 4)
                 (1 + (projT1 x Ninv + projT1 h Ninv) * projT1 x Ninv)
                 (projT1 (real_plus real_one (real_mult (real_plus x h) x)) Ninv)).
        * apply (abl9_q_path_den (projT1 x Ninv) (projT1 h Ninv)).
          -- apply QleT'_to_Qle. apply Hx.
          -- apply QleT'_to_Qle. apply Hhb.
        * apply qeq_leT'. apply qeq_imp_qeqT. apply Qeq_sym. exact HdN.
      + exact (Hhb n). }
    exact (Qle_to_QleT' _ _ Hfin).
Qed.

(* ============================================================ *)
(* P7. Real-layer slope identity (main deliverable):             *)
(*   s*inv(1+u^2) - dw*inv(1+w0^2)                               *)
(*     == s^2*v*inv((1+(u+s)*v)*(1+u^2)),                        *)
(*   where w0 = (u-v)*inv(1+u*v) and dw = w(u+s,v) - w(u,v).     *)
(*   Carried by the landed real_eq carrier; the proof reduces    *)
(*   every coordinate past the common rate via the landed        *)
(*   projection lemmas, aligns inv(1+w0^2) with D^2/G by the     *)
(*   landed square engine, dw with the joined-inverse point      *)
(*   form by the landed increment engine, and closes with the    *)
(*   P1 point engine.                                            *)
(* ============================================================ *)
Lemma abl9_slope_real : forall (u v s : Real)
  (H1 : real_lt real_zero (real_plus real_one (real_mult (real_plus u s) v)))
  (H2 : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_eq
    (real_plus
       (real_mult s (real_inv_pos (real_plus real_one (real_mult u u))
                       (b3r_one_sq_real_pos u)))
       (real_opp
          (real_mult
             (real_plus (abl9_brg_w_real (real_plus u s) v H1)
                        (real_opp (abl9_brg_w_real u v H2)))
             (real_inv_pos (real_plus real_one
                                (real_mult (abl9_brg_w_real u v H2)
                                           (abl9_brg_w_real u v H2)))
                          (abl9_wsq_pos (abl9_brg_w_real u v H2))))))
    (real_mult (real_mult (real_mult s s) v)
       (real_inv_pos
          (real_mult (real_plus real_one (real_mult (real_plus u s) v))
                     (real_plus real_one (real_mult u u)))
          (real_mult_positive
             (real_plus real_one (real_mult (real_plus u s) v))
             (real_plus real_one (real_mult u u)) H1
             (b3r_one_sq_real_pos u)))).
Proof.
  intros u v s H1 H2.
  pose proof H1 as H1C. destruct H1C as [e1 [He1 [M1 HM1]]].
  pose proof H2 as H2C. destruct H2C as [e2 [He2 [M2 HM2]]].
  destruct (abl9_brg_w_proj (real_plus u s) v H1) as [Nw1 HNw1].
  destruct (abl9_brg_w_proj u v H2) as [Nw2 HNw2].
  destruct (real_inv_proj (real_plus real_one (real_mult u u))
             (b3r_one_sq_real_pos u)) as [Nu HNu].
  destruct (real_inv_proj
              (real_mult (real_plus real_one (real_mult (real_plus u s) v))
                         (real_plus real_one (real_mult u u)))
              (real_mult_positive
                 (real_plus real_one (real_mult (real_plus u s) v))
                 (real_plus real_one (real_mult u u)) H1
                 (b3r_one_sq_real_pos u))) as [Nd HNd].
  destruct (real_inv_proj (real_plus real_one
                              (real_mult (abl9_brg_w_real u v H2)
                                         (abl9_brg_w_real u v H2)))
             (abl9_wsq_pos (abl9_brg_w_real u v H2))) as [Nw0 HNw0].
  apply (abl9_brg_pt_eq _ _
           (Nat.max Nw1 (Nat.max Nw2
              (Nat.max Nu (Nat.max Nd (Nat.max Nw0 (Nat.max M1 M2))))))).
  intros n Hn.
  assert (HleN : ((Nat.max Nw1 (Nat.max Nw2
                    (Nat.max Nu (Nat.max Nd
                       (Nat.max Nw0 (Nat.max M1 M2)))))) <= n)%nat)
    by (apply NatLe_lift_le; exact Hn).
  assert (Hnw1 : (Nw1 <= n)%nat) by lia.
  assert (Hnw2 : (Nw2 <= n)%nat) by lia.
  assert (Hnu : (Nu <= n)%nat) by lia.
  assert (Hnd : (Nd <= n)%nat) by lia.
  assert (Hnw0 : (Nw0 <= n)%nat) by lia.
  assert (Hm1 : (M1 <= n)%nat) by lia.
  assert (Hm2 : (M2 <= n)%nat) by lia.
  assert (Hnw1L : NatLe Nw1 n) by (apply NatLe_lift; exact Hnw1).
  assert (Hnw2L : NatLe Nw2 n) by (apply NatLe_lift; exact Hnw2).
  assert (HnuL : NatLe Nu n) by (apply NatLe_lift; exact Hnu).
  assert (HndL : NatLe Nd n) by (apply NatLe_lift; exact Hnd).
  assert (Hnw0L : NatLe Nw0 n) by (apply NatLe_lift; exact Hnw0).
  assert (Huhp : projT1 (real_plus u s) n == projT1 u n + projT1 s n)
    by (apply qeqT_imp_qeq; apply real_plus_proj).
  assert (HltT1 : QltT 0 (1 + (projT1 u n + projT1 s n) * projT1 v n)).
  { apply Qlt_to_QltT.
    apply (Qlt_le_trans 0
             (projT1 (real_plus real_one (real_mult (real_plus u s) v)) n
              - projT1 real_zero n)
             (1 + (projT1 u n + projT1 s n) * projT1 v n)).
    - apply (Qlt_trans 0 e1 _).
      + apply QltT_to_Qlt. exact He1.
      + apply QltT_to_Qlt. apply (HM1 n). apply NatLe_lift. exact Hm1.
    - apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _
                 (real_plus_proj real_one (real_mult (real_plus u s) v) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u s) v n)).
      rewrite Huhp.
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [projT1 real_zero]. ring. }
  assert (HltT2 : QltT 0 (1 + projT1 u n * projT1 v n)).
  { apply Qlt_to_QltT.
    apply (Qlt_le_trans 0
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n)).
    - apply (Qlt_trans 0 e2 _).
      + apply QltT_to_Qlt. exact He2.
      + apply QltT_to_Qlt. apply (HM2 n). apply NatLe_lift. exact Hm2.
    - apply QleT'_to_Qle. apply qeq_leT'. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _
                 (real_plus_proj real_one (real_mult u v) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [projT1 real_zero]. ring. }
  assert (Hwsq := abl9_brg_wsq_pt (projT1 u n) (projT1 v n) HltT2).
  assert (Hinvw0 :
    Qinv (1 + (projT1 u n - projT1 v n) * Qinv (1 + projT1 u n * projT1 v n)
              * ((projT1 u n - projT1 v n)
                 * Qinv (1 + projT1 u n * projT1 v n)))
    == (1 + projT1 u n * projT1 v n) * (1 + projT1 u n * projT1 v n)
       * Qinv ((1 + projT1 u n * projT1 u n)
               * (1 + projT1 v n * projT1 v n))).
  { rewrite (qeqT_imp_qeq _ _ Hwsq).
    rewrite (Qinv_mult_distr ((1 + projT1 u n * projT1 u n)
                              * (1 + projT1 v n * projT1 v n))
               (Qinv ((1 + projT1 u n * projT1 v n)
                      * (1 + projT1 u n * projT1 v n)))).
    rewrite (Qinv_mult_distr (1 + projT1 u n * projT1 u n)
               (1 + projT1 v n * projT1 v n)).
    rewrite (Qinv_involutive ((1 + projT1 u n * projT1 v n)
                              * (1 + projT1 u n * projT1 v n))).
    ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj
                (real_mult s (real_inv_pos (real_plus real_one
                              (real_mult u u))
                                (b3r_one_sq_real_pos u)))
                (real_opp
                   (real_mult
                      (real_plus (abl9_brg_w_real (real_plus u s) v H1)
                                 (real_opp (abl9_brg_w_real u v H2)))
                      (real_inv_pos (real_plus real_one
                                         (real_mult (abl9_brg_w_real u v H2)
                                                    (abl9_brg_w_real u v H2)))
                                       (abl9_wsq_pos
                                          (abl9_brg_w_real u v H2)))))
                n)).
  rewrite (qeqT_imp_qeq _ _
             (real_opp_proj
                (real_mult
                   (real_plus (abl9_brg_w_real (real_plus u s) v H1)
                              (real_opp (abl9_brg_w_real u v H2)))
                   (real_inv_pos (real_plus real_one
                                      (real_mult (abl9_brg_w_real u v H2)
                                                 (abl9_brg_w_real u v H2)))
                                (abl9_wsq_pos (abl9_brg_w_real u v H2)))) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj s
                (real_inv_pos (real_plus real_one (real_mult u u))
                   (b3r_one_sq_real_pos u)) n)).
  rewrite (qeqT_imp_qeq _ _ (HNu n HnuL)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj
                (real_plus (abl9_brg_w_real (real_plus u s) v H1)
                           (real_opp (abl9_brg_w_real u v H2)))
                (real_inv_pos (real_plus real_one
                                   (real_mult (abl9_brg_w_real u v H2)
                                              (abl9_brg_w_real u v H2)))
                             (abl9_wsq_pos (abl9_brg_w_real u v H2))) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj (abl9_brg_w_real (real_plus u s) v H1)
                (real_opp (abl9_brg_w_real u v H2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (abl9_brg_w_real u v H2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw1 n Hnw1L)). rewrite Huhp.
  rewrite (qeqT_imp_qeq _ _ (HNw2 n Hnw2L)).
  rewrite (qeqT_imp_qeq _ _ (HNw0 n Hnw0L)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one
                (real_mult (abl9_brg_w_real u v H2)
                           (abl9_brg_w_real u v H2)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (abl9_brg_w_real u v H2)
                (abl9_brg_w_real u v H2) n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (HNw2 n Hnw2L)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_mult (real_mult s s) v)
                (real_inv_pos
                   (real_mult (real_plus real_one
                        (real_mult (real_plus u s) v))
                      (real_plus real_one (real_mult u u)))
                   (real_mult_positive
                      (real_plus real_one (real_mult (real_plus u s) v))
                      (real_plus real_one (real_mult u u)) H1
                      (b3r_one_sq_real_pos u))) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_mult s s) v n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj s s n)).
  rewrite (qeqT_imp_qeq _ _ (HNd n HndL)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_plus real_one (real_mult (real_plus u s) v))
                (real_plus real_one (real_mult u u)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one (real_mult (real_plus u s) v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u s) v n)).
  rewrite Huhp.
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _
             (abl9_brg_wincr_pt (projT1 u n) (projT1 v n) (projT1 s n)
                HltT1 HltT2)).
  rewrite Hinvw0.
  assert (Hsp := abl9_slope_pt (projT1 u n) (projT1 v n) (projT1 s n)
             HltT1 HltT2).
  rewrite <- (qeqT_imp_qeq _ _ Hsp).
  ring.
Qed.

(* ============================================================ *)
(* P8. Corollary form of P6 against the <= 1 slot: the same      *)
(*   hypotheses give |W_n| <= 1 at every coordinate, chained    *)
(*   through the 1/3 bound.                                     *)
(* ============================================================ *)
Lemma abl9_W_cert_unit : forall (x h : Real)
  (HD : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hhb : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)),
  forall n : nat,
  QleT' (Qabs (projT1 (real_mult (real_inv_pos
             (real_plus real_one (real_mult (real_plus x h) x)) HD) h) n)) 1.
Proof.
  intros x h HD Hx Hhb n.
  apply (qleT'_trans _ (1 # 3) _).
  - apply (abl9_W_dom_cond x h HD Hx Hhb n).
  - apply Qle_to_QleT'. unfold Qle. simpl. lia.
Qed.

(* ============================================================ *)
(* Closing audit: one Print Assumptions per lemma of this piece, *)
(* plus an extraction check of the Real-carried conclusion      *)
(* faces (criterion: no Obj.magic in the printed extraction).    *)
(* ============================================================ *)
Print Assumptions abl9_slope_pt.
Print Assumptions abl9_conv_bnd_pt.
Print Assumptions abl9_wsq_pos.
Print Assumptions abl9_D_pos_cond.
Print Assumptions abl9_invq_bnd.
Print Assumptions abl9_inv_pos_shape.
Print Assumptions abl9_W_dom_cond.
Print Assumptions abl9_slope_real.
Print Assumptions abl9_W_cert_unit.

Recursive Extraction abl9_slope_real abl9_W_dom_cond abl9_conv_bnd_pt.
