(* ========================================================================= *)
(* Module   : abl_arctan_diff_40                                            *)
(* Mission. Cauchy-real lifting of the slope-composition identity for       *)
(*            w(u,v) := (u-v) * inv(1+u*v): whenever 1+u*v and 1+(u+h)*v    *)
(*            are positive, h*inv(1+u*u) - (w(u+h,v)-w(u,v))*(1+u*v)^2 *    *)
(*            inv((1+u*u)*(1+v*v)) == h*h*v*inv((1+(u+h)*v)*(1+u*u))        *)
(*            holds as real_eq of Cauchy reals, and the path value          *)
(*            satisfies |w(x+t,x)| <= 1 pointwise whenever |x| <= 1 and     *)
(*            |t| <= 1/4 pointwise.                                         *)
(* Dependencies. S01_BaseRing (Id, NatLe), S02_CauchyComplete (Real,        *)
(*            real_eq/real_lt, arithmetic carriers, the QltT/QleT'/QeqT     *)
(*            reflection family, pointwise projections), S07                *)
(*            (real_mult_positive), S09 (real_inv_proj), S11                *)
(*            (b3r_one_proj), abl_arctan_diff_19, abl_arctan_diff_20        *)
(*            (abl9_slope_id, abl9_q_path_den, abl9_Qabs_wd),               *)
(*            abl_arctan_cert_bridge_21; Stdlib QArith/Arith/Lia.           *)
(* References. The rational slope identity abl9_slope_id and the path       *)
(*            denominator bound abl9_q_path_den (3/4 <= 1+(x+t)*x for       *)
(*            |x| <= 1, |t| <= 1/4) in abl_arctan_diff_20; the early-term   *)
(*            point form Qinv(D(N0)) of real_inv_pos below rate N0.         *)
(* Constructivity. Statement faces are Set-sorted: hypotheses carry the     *)
(*            decidable forms QltT/QleT'/QeqT/real_lt, conclusions are      *)
(*            real_eq/QeqT/QleT', all extractable Set carriers; no Prop     *)
(*            component enters any Set carrier. Zero axioms, zero           *)
(*            classical logic, zero admits; constructive Prop reasoning     *)
(*            lives only inside proof bodies. Qed is confined to these      *)
(*            lemma blocks; every Definition stays transparent.             *)
(* Build. rocq c -native-compiler no -q -Q <live world root> ""             *)
(*            abl_arctan_diff_40.v (compiled in this directory).            *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms Lia.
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
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_cert_bridge_21.

(* ============================================================ *)
(* Rational engine wrapper: the slope-composition identity in       *)
(*   Qinv (multiplicative) form, with decidable positivity         *)
(*   hypotheses. The divisor form of abl9_slope_id (division       *)
(*   defined as multiplication by Qinv) is convertible to this     *)
(*   form, so the rational lemma is used up to conversion.         *)
(* ============================================================ *)
Lemma abl9_slope_id_pt : forall a b d : Q,
  QltT 0 (1 + (a + d) * b) -> QltT 0 (1 + a * b) ->
  QeqT
    (d * Qinv (1 + a * a)
    - ((a + d - b) * Qinv (1 + (a + d) * b) - (a - b) * Qinv (1 + a * b))
      * ((1 + a * b) * (1 + a * b) * Qinv ((1 + a * a) * (1 + b * b))))
    (d * d * b * Qinv ((1 + (a + d) * b) * (1 + a * a))).
Proof.
  intros a b d H1 H2.
  assert (Hp1 : ~ (1 + (a + d) * b == 0)).
  { intro Hz.
    apply (Qlt_not_eq 0 (1 + (a + d) * b) (QltT_to_Qlt 0 (1 + (a + d) * b) H1)).
    apply Qeq_sym. exact Hz. }
  assert (Hp2 : ~ (1 + a * b == 0)).
  { intro Hz.
    apply (Qlt_not_eq 0 (1 + a * b) (QltT_to_Qlt 0 (1 + a * b) H2)).
    apply Qeq_sym. exact Hz. }
  exact (abl9_slope_id a b d Hp1 Hp2).
Qed.

(* ============================================================ *)
(* Pointwise path bound (denominator route D1): for |a1| <= 1,      *)
(*   |t1| <= 1/4, |a2| <= 1, |t2| <= 1/4 and f == t1, the factor    *)
(*   f satisfies |f * Qinv(1+(a2+t2)*a2)| <= 1: |f| <= 1/4 and      *)
(*   3/4 <= 1+(a2+t2)*a2 gives Qinv of the denominator <= 4/3,      *)
(*   and (1/4)*(4/3) = 1/3 <= 1.                                    *)
(* ============================================================ *)
Lemma abl9_wpath_pt_bnd : forall f a1 t1 a2 t2 : Q,
  QleT' (Qabs a1) 1 -> QleT' (Qabs t1) (1 # 4) ->
  QleT' (Qabs a2) 1 -> QleT' (Qabs t2) (1 # 4) ->
  QeqT f (a1 + t1 + - a1) ->
  QleT' (Qabs (f * Qinv (1 + (a2 + t2) * a2))) 1.
Proof.
  intros f a1 t1 a2 t2 Ha1 Ht1 Ha2 Ht2 Ef.
  apply Qle_to_QleT'.
  assert (Ef2 : f == t1).
  { rewrite (qeqT_imp_qeq _ _ Ef). ring. }
  assert (Hfa1 : Qle (Qabs a1) 1) by (apply QleT'_to_Qle; exact Ha1).
  assert (Hft1 : Qle (Qabs t1) (1 # 4)) by (apply QleT'_to_Qle; exact Ht1).
  assert (Hfa2 : Qle (Qabs a2) 1) by (apply QleT'_to_Qle; exact Ha2).
  assert (Hft2 : Qle (Qabs t2) (1 # 4)) by (apply QleT'_to_Qle; exact Ht2).
  assert (Hf : Qle (Qabs f) (1 # 4)).
  { apply (Qle_trans (Qabs f) (Qabs t1) (1 # 4)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. exact Ef2.
    - exact Hft1. }
  assert (HD : QleT' (3 # 4) (1 + (a2 + t2) * a2))
    by (apply abl9_q_path_den; assumption).
  assert (HDq : Qle (3 # 4) (1 + (a2 + t2) * a2))
    by (exact (QleT'_to_Qle _ _ HD)).
  assert (H34 : Qlt 0 (3 # 4)) by (unfold Qlt; simpl; lia).
  assert (HDpos : Qlt 0 (1 + (a2 + t2) * a2)).
  { apply (Qlt_le_trans 0 (3 # 4) (1 + (a2 + t2) * a2)).
    - exact H34.
    - exact HDq. }
  assert (Hinv : Qle (Qinv (1 + (a2 + t2) * a2)) (4 # 3)).
  { destruct (Qle_lt_or_eq (3 # 4) (1 + (a2 + t2) * a2) HDq) as [Hlt | Heq].
    - apply Qlt_le_weak.
      exact (proj1 (Qinv_lt_contravar (3 # 4) (1 + (a2 + t2) * a2) H34 HDpos)
                   Hlt).
    - rewrite (Qeq_sym _ _ Heq). apply Qle_refl. }
  assert (Hshape : Qabs (f * Qinv (1 + (a2 + t2) * a2))
                   == Qabs f * Qinv (1 + (a2 + t2) * a2)).
  { rewrite Qabs_Qmult. rewrite Qabs_Qinv.
    rewrite (Qabs_pos (1 + (a2 + t2) * a2)
               (Qlt_le_weak 0 (1 + (a2 + t2) * a2) HDpos)).
    reflexivity. }
  rewrite Hshape.
  apply (Qle_trans (Qabs f * Qinv (1 + (a2 + t2) * a2)) ((1 # 4) * (4 # 3)) 1).
  - apply (Qmult_le_compat_nonneg (Qabs f) (1 # 4)
             (Qinv (1 + (a2 + t2) * a2)) (4 # 3)).
    + split; [apply Qabs_nonneg | exact Hf].
    + split.
      * apply Qinv_le_0_compat. apply Qlt_le_weak. exact HDpos.
      * exact Hinv.
  - apply (Qle_trans ((1 # 4) * (4 # 3)) (1 # 3) 1).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    + unfold Qle. simpl. lia.
Qed.

(* ============================================================ *)
(* Main item: the Cauchy-real slope-composition identity.           *)
(*   Both sides are real carriers; the closure goes through the     *)
(*   pointwise-difference closer abl9_brg_pt_eq: at each index n    *)
(*   past the joint rate N, the pointwise projections of both       *)
(*   sides satisfy the rational identity, so their difference is    *)
(*   zero and the rate-bounded real_eq follows.                     *)
(* ============================================================ *)
Lemma abl9_slope_id_real : forall (u v h : Real)
  (H1 : real_lt real_zero (real_plus real_one (real_mult (real_plus u h) v)))
  (H2 : real_lt real_zero (real_plus real_one (real_mult u v)))
  (Hu2 : real_lt real_zero (real_plus real_one (real_mult u u)))
  (Hv2 : real_lt real_zero (real_plus real_one (real_mult v v))),
  real_eq
    (real_plus
       (real_mult h (real_inv_pos (real_plus real_one (real_mult u u)) Hu2))
       (real_opp
          (real_mult
             (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                        (real_opp (abl9_brg_w_real u v H2)))
             (real_mult
                (real_mult (real_plus real_one (real_mult u v))
                           (real_plus real_one (real_mult u v)))
                (real_inv_pos
                   (real_mult (real_plus real_one (real_mult u u))
                              (real_plus real_one (real_mult v v)))
                   (real_mult_positive (real_plus real_one (real_mult u u))
                                       (real_plus real_one (real_mult v v))
                                       Hu2 Hv2))))))
    (real_mult
       (real_mult (real_mult h h) v)
       (real_inv_pos
          (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                     (real_plus real_one (real_mult u u)))
          (real_mult_positive (real_plus real_one (real_mult (real_plus u h) v))
                              (real_plus real_one (real_mult u u)) H1 Hu2))).
Proof.
  intros u v h H1 H2 Hu2 Hv2.
  pose proof H1 as H1C. destruct H1C as [e1 [He1 [M1 HM1]]].
  pose proof H2 as H2C. destruct H2C as [e2 [He2 [M2 HM2]]].
  destruct (real_inv_proj (real_plus real_one (real_mult u u)) Hu2)
    as [Nu HNu].
  destruct (real_inv_proj
              (real_mult (real_plus real_one (real_mult u u))
                         (real_plus real_one (real_mult v v)))
              (real_mult_positive (real_plus real_one (real_mult u u))
                                  (real_plus real_one (real_mult v v))
                                  Hu2 Hv2)) as [ND HND].
  destruct (real_inv_proj
              (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                         (real_plus real_one (real_mult u u)))
              (real_mult_positive (real_plus real_one (real_mult (real_plus u h) v))
                                  (real_plus real_one (real_mult u u))
                                  H1 Hu2)) as [NE HNE].
  destruct (abl9_brg_w_proj (real_plus u h) v H1) as [Nw1 HNw1].
  destruct (abl9_brg_w_proj u v H2) as [Nw2 HNw2].
  apply (abl9_brg_pt_eq _ _
           (Nat.max Nu (Nat.max ND (Nat.max NE (Nat.max Nw1
              (Nat.max Nw2 (Nat.max M1 M2))))))).
  intros n Hn.
  apply qeq_imp_qeqT.
  assert (Hnle : (Nat.max Nu (Nat.max ND (Nat.max NE (Nat.max Nw1
                    (Nat.max Nw2 (Nat.max M1 M2))))) <= n)%nat)
    by (apply NatLe_drop_le; exact Hn).
  assert (HnNu : NatLe Nu n) by (apply NatLe_lift; lia).
  assert (HnND : NatLe ND n) by (apply NatLe_lift; lia).
  assert (HnNE : NatLe NE n) by (apply NatLe_lift; lia).
  assert (Hnw1 : NatLe Nw1 n) by (apply NatLe_lift; lia).
  assert (Hnw2 : NatLe Nw2 n) by (apply NatLe_lift; lia).
  assert (Hm1 : NatLe M1 n) by (apply NatLe_lift; lia).
  assert (Hm2 : NatLe M2 n) by (apply NatLe_lift; lia).
  assert (Huhp : projT1 (real_plus u h) n == projT1 u n + projT1 h n)
    by (exact (qeqT_imp_qeq _ _ (real_plus_proj u h n))).
  assert (Hlt1 : Qlt 0 (1 + (projT1 u n + projT1 h n) * projT1 v n)).
  { apply (Qlt_le_trans 0
             (projT1 (real_plus real_one (real_mult (real_plus u h) v)) n
              - projT1 real_zero n)
             (1 + (projT1 u n + projT1 h n) * projT1 v n)).
    - apply (Qlt_trans 0 e1 _).
      + apply QltT_to_Qlt. exact He1.
      + apply QltT_to_Qlt. apply (HM1 n). exact Hm1.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _
                 (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
      rewrite Huhp.
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [projT1 real_zero]. ring. }
  assert (Hlt1T : QltT 0 (1 + (projT1 u n + projT1 h n) * projT1 v n))
    by (apply Qlt_to_QltT; exact Hlt1).
  assert (Hnz1 : ~ (1 + (projT1 u n + projT1 h n) * projT1 v n == 0)).
  { intro Hz.
    apply (Qlt_not_eq 0 (1 + (projT1 u n + projT1 h n) * projT1 v n) Hlt1).
    apply Qeq_sym. exact Hz. }
  assert (Hlt2 : Qlt 0 (1 + projT1 u n * projT1 v n)).
  { apply (Qlt_le_trans 0
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n)).
    - apply (Qlt_trans 0 e2 _).
      + apply QltT_to_Qlt. exact He2.
      + apply QltT_to_Qlt. apply (HM2 n). exact Hm2.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [projT1 real_zero]. ring. }
  assert (Hlt2T : QltT 0 (1 + projT1 u n * projT1 v n))
    by (apply Qlt_to_QltT; exact Hlt2).
  assert (Hnz2 : ~ (1 + projT1 u n * projT1 v n == 0)).
  { intro Hz.
    apply (Qlt_not_eq 0 (1 + projT1 u n * projT1 v n) Hlt2).
    apply Qeq_sym. exact Hz. }
  (* Pointwise projection of the left side, outside in. *)
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj
                (real_mult h (real_inv_pos (real_plus real_one (real_mult u u)) Hu2))
                (real_opp
                   (real_mult
                      (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                                 (real_opp (abl9_brg_w_real u v H2)))
                      (real_mult
                         (real_mult (real_plus real_one (real_mult u v))
                                    (real_plus real_one (real_mult u v)))
                         (real_inv_pos
                            (real_mult (real_plus real_one (real_mult u u))
                                       (real_plus real_one (real_mult v v)))
                            (real_mult_positive (real_plus real_one (real_mult u u))
                                                (real_plus real_one (real_mult v v))
                                                Hu2 Hv2))))) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj h
                (real_inv_pos (real_plus real_one (real_mult u u)) Hu2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNu n HnNu)).
  rewrite (qeqT_imp_qeq _ _
             (real_opp_proj
                (real_mult
                   (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                              (real_opp (abl9_brg_w_real u v H2)))
                   (real_mult
                      (real_mult (real_plus real_one (real_mult u v))
                                 (real_plus real_one (real_mult u v)))
                      (real_inv_pos
                         (real_mult (real_plus real_one (real_mult u u))
                                    (real_plus real_one (real_mult v v)))
                         (real_mult_positive (real_plus real_one (real_mult u u))
                                             (real_plus real_one (real_mult v v))
                                             Hu2 Hv2)))) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj
                (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                           (real_opp (abl9_brg_w_real u v H2)))
                (real_mult
                   (real_mult (real_plus real_one (real_mult u v))
                              (real_plus real_one (real_mult u v)))
                   (real_inv_pos
                      (real_mult (real_plus real_one (real_mult u u))
                                 (real_plus real_one (real_mult v v)))
                      (real_mult_positive (real_plus real_one (real_mult u u))
                                          (real_plus real_one (real_mult v v))
                                          Hu2 Hv2))) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj (abl9_brg_w_real (real_plus u h) v H1)
                (real_opp (abl9_brg_w_real u v H2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (abl9_brg_w_real u v H2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw1 n Hnw1)). rewrite Huhp.
  rewrite (qeqT_imp_qeq _ _ (HNw2 n Hnw2)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj
                (real_mult (real_plus real_one (real_mult u v))
                           (real_plus real_one (real_mult u v)))
                (real_inv_pos
                   (real_mult (real_plus real_one (real_mult u u))
                              (real_plus real_one (real_mult v v)))
                   (real_mult_positive (real_plus real_one (real_mult u u))
                                       (real_plus real_one (real_mult v v))
                                       Hu2 Hv2)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_plus real_one (real_mult u v))
                (real_plus real_one (real_mult u v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (HND n HnND)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_plus real_one (real_mult u u))
                (real_plus real_one (real_mult v v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult v v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj v v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  (* Pointwise projection of the right side. *)
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_mult (real_mult h h) v)
                (real_inv_pos
                   (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                              (real_plus real_one (real_mult u u)))
                   (real_mult_positive
                      (real_plus real_one (real_mult (real_plus u h) v))
                      (real_plus real_one (real_mult u u)) H1 Hu2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_mult h h) v n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj h h n)).
  rewrite (qeqT_imp_qeq _ _ (HNE n HnNE)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_plus real_one (real_mult (real_plus u h) v))
                (real_plus real_one (real_mult u u)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
  rewrite Huhp.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _
             (abl9_slope_id_pt (projT1 u n) (projT1 v n) (projT1 h n)
                Hlt1T Hlt2T)).
  ring.
Qed.

(* ============================================================ *)
(* Path domain certificate: |w(x+t,x)| <= 1 at every index, given   *)
(*   |x| <= 1 and |t| <= 1/4 at every index and the positivity of   *)
(*   1+(x+t)*x. The carrier of w(x+t,x) is                          *)
(*   f(n) * Qinv(1+(x(n)+t(n))*x(n)) past the positivity rate N0,   *)
(*   and f(n) * Qinv(1+(x(N0)+t(N0))*x(N0)) below it (the early-term *)
(*   shape of real_inv_pos); both branches pass the pointwise       *)
(*   bound with the index-n and index-N0 bounds respectively.       *)
(* ============================================================ *)
Lemma abl9_brg_wpath_dom : forall (x t : Real)
  (Hxt : real_lt real_zero (real_plus real_one (real_mult (real_plus x t) x)))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Ht : forall n : nat, QleT' (Qabs (projT1 t n)) (1 # 4)),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9_brg_w_real (real_plus x t) x Hxt) n)) 1.
Proof.
  intros x t Hxt Hx Ht n.
  destruct x as [xn Hxn]. destruct t as [tn Htn].
  destruct Hxt as [e0 [He0 [N0 HN0]]].
  unfold abl9_brg_w_real.
  cbn [projT1 real_plus real_opp real_mult real_one real_inv_pos].
  destruct (Nat.leb N0 n) eqn:E.
  - apply (abl9_wpath_pt_bnd (xn n + tn n + - xn n) (xn n) (tn n)
             (xn n) (tn n)).
    + exact (Hx n).
    + exact (Ht n).
    + exact (Hx n).
    + exact (Ht n).
    + apply qeq_imp_qeqT. ring.
  - apply (abl9_wpath_pt_bnd (xn n + tn n + - xn n) (xn n) (tn n)
             (xn N0) (tn N0)).
    + exact (Hx n).
    + exact (Ht n).
    + exact (Hx N0).
    + exact (Ht N0).
    + apply qeq_imp_qeqT. ring.
Qed.

(* ============================================================ *)
(* Assumption audit: one line per theorem of this module.           *)
(* ============================================================ *)
Print Assumptions abl9_slope_id_pt.
Print Assumptions abl9_slope_id_real.
Print Assumptions abl9_wpath_pt_bnd.
Print Assumptions abl9_brg_wpath_dom.
