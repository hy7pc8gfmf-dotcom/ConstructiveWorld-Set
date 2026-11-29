(* ========================================================================= *)
(* Module   : abl_arctan_cert_bridge_21                                     *)
(* Mission. Real-layer certificate bridge for the arctan-difference axis:   *)
(*            lifts the Q-layer identities of abl_arctan_diff_19 (w(u) :=   *)
(*            (u-v) Qinv(1+uv); the 1+w*w identity and the w-increment      *)
(*            identity, division and kernel forms) to Real-layer            *)
(*            statements, supplies w(u,v) with pointwise projection and     *)
(*            certificate-independence faces, and closes the domain         *)
(*            certificate |w| <= 8/15 < 1 for |u|,|v| <= 1/4.               *)
(* Dependencies. S01_BaseRing (Id/NatLe/And), S02_CauchyComplete (Real,     *)
(*            real_eq/real_lt/QltT/QleT'/QeqT bridges), S03_QExp,           *)
(*            S07_RealSetoidExpLog, S09_EntropyReal, S11_TP3B5,             *)
(*            abl_arctan_diff_19; Stdlib QArith/Arith.                      *)
(* References. NsepBudgetVerify.v (header/audit form); S01_BaseRing.v and   *)
(*            LW0LeibWindow.v (decidable Q-order bridge family).            *)
(* Constructivity. statement faces are Set-sorted throughout: order and     *)
(*            disequality predicates use the decidable bool-reflection      *)
(*            forms QltT/QleT'/QeqT/NatLe; the point engines carry          *)
(*            QltT 0 (1+a*b) positivity; witnesses ride sigT carriers       *)
(*            with zero Prop components; Prop only inside proof bodies      *)
(*            (Q ring/field arithmetic, NatLe reads); no axioms/admits;     *)
(*            Qed closes Set-sorted bridge lemmas; definitions transparent. *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" single shot.  *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S09_EntropyReal.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_19.
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* Unified real_eq closer: a rate-bounded pointwise QeqT        *)
(* difference of the carrier sequences yields real_eq (witness  *)
(* N an explicit argument; premise face Set-sorted NatLe/QeqT,  *)
(* real_eq_of_zero_diff with a rate bound.                      *)
(* ============================================================ *)
Lemma abl9_brg_pt_eq : forall (X Y : Real) (N : nat),
  (forall n : nat, NatLe N n -> QeqT (projT1 X n - projT1 Y n) 0) ->
  real_eq X Y.
Proof.
  intros X Y N HN eps Heps.
  exists N. intros n Hn.
  assert (Hz : projT1 X n - projT1 Y n == 0)
    by (apply qeqT_imp_qeq; exact (HN n Hn)).
  unfold QltT, Qlt_bool.
  assert (H0lt : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hcmp0 : Qcompare 0 eps = Lt) by (apply Qlt_alt; exact H0lt).
  assert (Hd : Qabs (projT1 X n - projT1 Y n) == 0)
    by (rewrite Hz; reflexivity).
  assert (Hcmp : Qcompare (Qabs (projT1 X n - projT1 Y n)) eps = Lt).
  { assert (Hc1 : Qcompare (Qabs (projT1 X n - projT1 Y n)) eps
                    = Qcompare 0 eps)
      by (exact (Qcompare_comp (Qabs (projT1 X n - projT1 Y n)) 0 Hd eps eps
                   (Qeq_refl eps))).
    rewrite Hc1. exact Hcmp0. }
  rewrite Hcmp. reflexivity.
Qed.

(* Point positivity transfer: from a positive floor eps0 and a  *)
(* certified bound QltT eps0 d, the point form p of d (QeqT)    *)
(* inherits the decidable positivity QltT 0 p consumed by the   *)
(* point engines.                                               *)
Lemma abl9_brg_den_pos : forall d p eps0 : Q,
  QltT 0 eps0 -> QltT eps0 d -> QeqT p d -> QltT 0 p.
Proof.
  intros d p eps0 Heps0 HN Hp.
  apply (qltT_eq_compat_r p d 0).
  - exact Hp.
  - apply Qlt_to_QltT. apply (Qlt_trans 0 eps0 d).
    + apply QltT_to_Qlt. exact Heps0.
    + apply QltT_to_Qlt. exact HN.
Qed.

(* ============================================================ *)
(* Q engine 1: point form of the 1+w*w identity in division     *)
(* shape; the guard is the decidable positivity QltT 0 (1+a*b). *)
(* ============================================================ *)
Lemma abl9_brg_wsq_pt : forall a b : Q,
  QltT 0 (1 + a * b) ->
  QeqT (1 + (a - b) * Qinv (1 + a * b) * ((a - b) * Qinv (1 + a * b)))
       ((1 + a * a) * (1 + b * b)
          * Qinv ((1 + a * b) * (1 + a * b))).
Proof.
  intros a b Hpos.
  apply qeq_imp_qeqT.
  assert (Hnz : ~ (1 + a * b == 0)).
  { intros Hz. apply (Qlt_not_eq 0 (1 + a * b)).
    - apply QltT_to_Qlt. exact Hpos.
    - apply Qeq_sym. exact Hz. }
  assert (Hnz2 : ~ ((1 + a * b) * (1 + a * b) == 0)).
  { intros Hp. destruct (Qmult_integral (1 + a * b) (1 + a * b) Hp) as [Hq | Hq];
      exact (Hnz Hq). }
  field; try assumption.
Qed.

(* ============================================================ *)
(* Q engine 2: point form of the w-increment identity in        *)
(* division shape; guards are the two decidable positivities.   *)
(* ============================================================ *)
Lemma abl9_brg_wincr_pt : forall a b s : Q,
  QltT 0 (1 + (a + s) * b) -> QltT 0 (1 + a * b) ->
  QeqT ((a + s - b) * Qinv (1 + (a + s) * b) - (a - b) * Qinv (1 + a * b))
       (s * (1 + b * b)
          * Qinv ((1 + (a + s) * b) * (1 + a * b))).
Proof.
  intros a b s H1 H2.
  apply qeq_imp_qeqT.
  assert (Hnz1 : ~ (1 + (a + s) * b == 0)).
  { intros Hz. apply (Qlt_not_eq 0 (1 + (a + s) * b)).
    - apply QltT_to_Qlt. exact H1.
    - apply Qeq_sym. exact Hz. }
  assert (Hnz2 : ~ (1 + a * b == 0)).
  { intros Hz. apply (Qlt_not_eq 0 (1 + a * b)).
    - apply QltT_to_Qlt. exact H2.
    - apply Qeq_sym. exact Hz. }
  assert (Hnz12 : ~ ((1 + (a + s) * b) * (1 + a * b) == 0)).
  { intros Hp.
    destruct (Qmult_integral (1 + (a + s) * b) (1 + a * b) Hp) as [Hq | Hq].
    - exact (Hnz1 Hq).
    - exact (Hnz2 Hq). }
  field. split; assumption.
Qed.

(* ============================================================ *)
(* Q engine 3: point form of the division-free 1+w*w kernel,    *)
(* consuming the landed engine abl9_wsq_ring_id.                *)
(* ============================================================ *)
Lemma abl9_brg_wsq_kernel_pt : forall a b : Q,
  QltT 0 (1 + a * b) ->
  QeqT ((1 + a * b) * (1 + a * b)
          * (1 + (a - b) * Qinv (1 + a * b) * ((a - b) * Qinv (1 + a * b))))
       ((1 + a * a) * (1 + b * b)).
Proof.
  intros a b Hpos.
  assert (Hinv : (1 + a * b) * Qinv (1 + a * b) == 1).
  { apply Qmult_inv_r. intros Hz.
    apply (Qlt_not_eq 0 (1 + a * b)).
    - apply QltT_to_Qlt. exact Hpos.
    - apply Qeq_sym. exact Hz. }
  assert (Hcore := qeqT_imp_qeq _ _ (abl9_wsq_ring_id a b)).
  apply qeq_imp_qeqT.
  assert (Hstep : (1 + a * b) * (1 + a * b)
           * (1 + (a - b) * Qinv (1 + a * b) * ((a - b) * Qinv (1 + a * b)))
           == (1 + a * b) * (1 + a * b)
              + (a - b) * (a - b)
                * ((1 + a * b) * Qinv (1 + a * b))
                * ((1 + a * b) * Qinv (1 + a * b))).
  { ring. }
  rewrite Hstep. rewrite Hinv.
  apply (Qeq_trans _ ((1 + a * b) * (1 + a * b) + (a - b) * (a - b)) _).
  - ring.
  - exact Hcore.
Qed.

(* ============================================================ *)
(* Q engine 4: point form of the division-free w-increment      *)
(* kernel, consuming the landed engine abl9_wincr_ring_id.      *)
(* ============================================================ *)
Lemma abl9_brg_wincr_kernel_pt : forall a b s : Q,
  QltT 0 (1 + (a + s) * b) -> QltT 0 (1 + a * b) ->
  QeqT ((1 + (a + s) * b) * (1 + a * b)
          * ((a + s - b) * Qinv (1 + (a + s) * b) - (a - b) * Qinv (1 + a * b)))
       (s * (1 + b * b)).
Proof.
  intros a b s H1 H2.
  assert (Hinv1 : (1 + (a + s) * b) * Qinv (1 + (a + s) * b) == 1).
  { apply Qmult_inv_r. intros Hz.
    apply (Qlt_not_eq 0 (1 + (a + s) * b)).
    - apply QltT_to_Qlt. exact H1.
    - apply Qeq_sym. exact Hz. }
  assert (Hinv2 : (1 + a * b) * Qinv (1 + a * b) == 1).
  { apply Qmult_inv_r. intros Hz.
    apply (Qlt_not_eq 0 (1 + a * b)).
    - apply QltT_to_Qlt. exact H2.
    - apply Qeq_sym. exact Hz. }
  assert (Hcore := qeqT_imp_qeq _ _ (abl9_wincr_ring_id a b s)).
  apply qeq_imp_qeqT.
  assert (Hshape : (1 + (a + s) * b) * (1 + a * b)
           * ((a + s - b) * Qinv (1 + (a + s) * b)
              - (a - b) * Qinv (1 + a * b))
           == (a + s - b)
              * ((1 + a * b)
                 * ((1 + (a + s) * b) * Qinv (1 + (a + s) * b)))
              - (a - b)
              * ((1 + (a + s) * b)
                 * ((1 + a * b) * Qinv (1 + a * b)))).
  { ring. }
  rewrite Hshape. rewrite Hinv1. rewrite Hinv2.
  apply (Qeq_trans _ ((a + s - b) * (1 + a * b)
                      - (a - b) * (1 + (a + s) * b)) _).
  - ring.
  - exact Hcore.
Qed.

(* ============================================================ *)
(* (a) The Real constructor w(u,v) := (u-v)*inv(1+uv), carried  *)
(*     by real_inv_pos with the positivity certificate as an    *)
(*     explicit Set-sorted argument.                           *)
(* ============================================================ *)
Definition abl9_brg_w_real (u v : Real)
  (Huv : real_lt real_zero (real_plus real_one (real_mult u v))) : Real :=
  real_mult (real_plus u (real_opp v))
            (real_inv_pos (real_plus real_one (real_mult u v)) Huv).

(* Pointwise projection of w past the witness rate: a sigT     *)
(* carrier with a QeqT point face.                             *)
Lemma abl9_brg_w_proj : forall (u v : Real)
  (Huv : real_lt real_zero (real_plus real_one (real_mult u v))),
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    QeqT (projT1 (abl9_brg_w_real u v Huv) n)
         ((projT1 u n - projT1 v n)
            * Qinv (1 + projT1 u n * projT1 v n))).
Proof.
  intros u v Huv.
  destruct (real_inv_proj (real_plus real_one (real_mult u v)) Huv)
    as [Ninv HNinv].
  exists Ninv. intros n Hn.
  unfold abl9_brg_w_real.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u (real_opp v))
             (real_inv_pos (real_plus real_one (real_mult u v)) Huv) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj u (real_opp v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj v n)).
  rewrite (qeqT_imp_qeq _ _ (HNinv n Hn)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  reflexivity.
Qed.

(* Certificate independence: w does not depend on the choice   *)
(* of the positivity certificate (aligned with                 *)
(* real_inv_pos_ext).                                          *)
Lemma abl9_brg_w_ext : forall (u v : Real)
  (Huv Huv' : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_eq (abl9_brg_w_real u v Huv) (abl9_brg_w_real u v Huv').
Proof.
  intros u v Huv Huv'.
  unfold abl9_brg_w_real.
  apply (RealSetoid.real_eq_mult_compat (real_plus u (real_opp v))
          (real_inv_pos (real_plus real_one (real_mult u v)) Huv)
          (real_plus u (real_opp v))
          (real_inv_pos (real_plus real_one (real_mult u v)) Huv')).
  - apply real_eq_refl.
  - apply (real_inv_pos_ext (real_plus real_one (real_mult u v))
             (real_plus real_one (real_mult u v)) Huv Huv').
    apply real_eq_refl.
Qed.

(* Positivity of (1+uv)^2: the RHS certificate of bridge (b).  *)
Lemma abl9_brg_Dsq_pos : forall (u v : Real)
  (Huv : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_lt real_zero
    (real_mult (real_plus real_one (real_mult u v))
               (real_plus real_one (real_mult u v))).
Proof.
  intros u v Huv.
  exact (real_mult_positive (real_plus real_one (real_mult u v))
           (real_plus real_one (real_mult u v)) Huv Huv).
Qed.

(* ============================================================ *)
(* (b) The 1+w*w identity at the Real layer (division form):    *)
(*     1 + w*w == (1+u^2)(1+v^2) inv((1+uv)^2) under real_eq.   *)
(* ============================================================ *)
Lemma abl9_brg_wsq_real : forall (u v : Real)
  (Huv : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_eq
    (real_plus real_one
       (real_mult (abl9_brg_w_real u v Huv) (abl9_brg_w_real u v Huv)))
    (real_mult
       (real_mult (real_plus real_one (real_mult u u))
                  (real_plus real_one (real_mult v v)))
       (real_inv_pos (real_mult (real_plus real_one (real_mult u v))
                                (real_plus real_one (real_mult u v)))
                     (abl9_brg_Dsq_pos u v Huv))).
Proof.
  intros u v Huv.
  pose proof Huv as HuvC. destruct HuvC as [eps0 [Heps0 [N0 HN0]]].
  destruct (abl9_brg_w_proj u v Huv) as [Nw HNw].
  destruct (real_inv_proj (real_mult (real_plus real_one (real_mult u v))
                            (real_plus real_one (real_mult u v)))
                          (abl9_brg_Dsq_pos u v Huv)) as [ND HND].
  apply (abl9_brg_pt_eq _ _ (Nat.max Nw (Nat.max ND N0))).
  intros n Hn.
  assert (hnw : NatLe Nw n)
    by exact (natle_max_l_inv Nw (Nat.max ND N0) n Hn).
  assert (hnd : NatLe ND n)
    by exact (natle_max_l_inv ND N0 n
                (natle_max_r_inv Nw (Nat.max ND N0) n Hn)).
  assert (hn0 : NatLe N0 n)
    by exact (natle_max_r_inv ND N0 n
                (natle_max_r_inv Nw (Nat.max ND N0) n Hn)).
  assert (Hlt : QltT 0 (1 + projT1 u n * projT1 v n)).
  { apply (abl9_brg_den_pos
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n) eps0 Heps0 (HN0 n hn0)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
    ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
             (real_mult (abl9_brg_w_real u v Huv)
                        (abl9_brg_w_real u v Huv)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (abl9_brg_w_real u v Huv)
             (abl9_brg_w_real u v Huv) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw n hnw)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj
             (real_mult (real_plus real_one (real_mult u u))
                        (real_plus real_one (real_mult v v)))
             (real_inv_pos (real_mult (real_plus real_one (real_mult u v))
                                      (real_plus real_one (real_mult u v)))
                           (abl9_brg_Dsq_pos u v Huv)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult u u))
             (real_plus real_one (real_mult v v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult v v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj v v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (HND n hnd)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult u v))
             (real_plus real_one (real_mult u v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  assert (Heng := abl9_brg_wsq_pt (projT1 u n) (projT1 v n) Hlt).
  rewrite (qeqT_imp_qeq _ _ Heng). ring.
Qed.

(* ============================================================ *)
(* (b, kernel form) Cross-multiplied 1+w*w identity:            *)
(*     (1+uv)^2 (1+w*w) == (1+u^2)(1+v^2) under real_eq.        *)
(* ============================================================ *)
Lemma abl9_brg_wsq_real_kernel : forall (u v : Real)
  (Huv : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_eq
    (real_mult (real_mult (real_plus real_one (real_mult u v))
                          (real_plus real_one (real_mult u v)))
               (real_plus real_one
                  (real_mult (abl9_brg_w_real u v Huv)
                             (abl9_brg_w_real u v Huv))))
    (real_mult (real_plus real_one (real_mult u u))
               (real_plus real_one (real_mult v v))).
Proof.
  intros u v Huv.
  pose proof Huv as HuvC. destruct HuvC as [eps0 [Heps0 [N0 HN0]]].
  destruct (abl9_brg_w_proj u v Huv) as [Nw HNw].
  apply (abl9_brg_pt_eq _ _ (Nat.max Nw N0)).
  intros n Hn.
  assert (hnw : NatLe Nw n)
    by exact (natle_max_l_inv Nw N0 n Hn).
  assert (hn0 : NatLe N0 n)
    by exact (natle_max_r_inv Nw N0 n Hn).
  assert (Hlt : QltT 0 (1 + projT1 u n * projT1 v n)).
  { apply (abl9_brg_den_pos
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n) eps0 Heps0 (HN0 n hn0)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
    ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_mult (real_plus real_one
             (real_mult u v)) (real_plus real_one (real_mult u v)))
             (real_plus real_one
                (real_mult (abl9_brg_w_real u v Huv)
                           (abl9_brg_w_real u v Huv))) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult u v))
             (real_plus real_one (real_mult u v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
             (real_mult (abl9_brg_w_real u v Huv)
                        (abl9_brg_w_real u v Huv)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (abl9_brg_w_real u v Huv)
             (abl9_brg_w_real u v Huv) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw n hnw)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult u u))
             (real_plus real_one (real_mult v v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult v v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj v v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  assert (Heng := abl9_brg_wsq_kernel_pt (projT1 u n) (projT1 v n) Hlt).
  rewrite (qeqT_imp_qeq _ _ Heng). ring.
Qed.

(* ============================================================ *)
(* (c) The w-increment identity at the Real layer (division     *)
(*     form): w(u+h,v) - w(u,v) == h(1+v^2) inv(D1 D2).         *)
(* ============================================================ *)
Lemma abl9_brg_wincr_real : forall (u h v : Real)
  (H1 : real_lt real_zero
          (real_plus real_one (real_mult (real_plus u h) v)))
  (H2 : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_eq
    (real_plus (abl9_brg_w_real (real_plus u h) v H1)
               (real_opp (abl9_brg_w_real u v H2)))
    (real_mult
       (real_mult h (real_plus real_one (real_mult v v)))
       (real_inv_pos
          (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                     (real_plus real_one (real_mult u v)))
          (real_mult_positive
             (real_plus real_one (real_mult (real_plus u h) v))
             (real_plus real_one (real_mult u v)) H1 H2))).
Proof.
  intros u h v H1 H2.
  pose proof H1 as H1C. destruct H1C as [eps1 [Heps1 [M1 HM1]]].
  pose proof H2 as H2C. destruct H2C as [eps2 [Heps2 [M2 HM2]]].
  destruct (abl9_brg_w_proj (real_plus u h) v H1) as [Nw1 HNw1].
  destruct (abl9_brg_w_proj u v H2) as [Nw2 HNw2].
  destruct (real_inv_proj
              (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                         (real_plus real_one (real_mult u v)))
              (real_mult_positive
                 (real_plus real_one (real_mult (real_plus u h) v))
                 (real_plus real_one (real_mult u v)) H1 H2)) as [ND HND].
  apply (abl9_brg_pt_eq _ _
           (Nat.max Nw1 (Nat.max Nw2 (Nat.max ND (Nat.max M1 M2))))).
  intros n Hn.
  assert (hnw1 : NatLe Nw1 n)
    by exact (natle_max_l_inv Nw1
                (Nat.max Nw2 (Nat.max ND (Nat.max M1 M2))) n Hn).
  assert (hnw2 : NatLe Nw2 n)
    by exact (natle_max_l_inv Nw2 (Nat.max ND (Nat.max M1 M2)) n
                (natle_max_r_inv Nw1
                   (Nat.max Nw2 (Nat.max ND (Nat.max M1 M2))) n Hn)).
  assert (hnd : NatLe ND n)
    by exact (natle_max_l_inv ND (Nat.max M1 M2) n
                (natle_max_r_inv Nw2 (Nat.max ND (Nat.max M1 M2)) n
                   (natle_max_r_inv Nw1
                      (Nat.max Nw2 (Nat.max ND (Nat.max M1 M2))) n Hn))).
  assert (hm1 : NatLe M1 n)
    by exact (natle_max_l_inv M1 M2 n
                (natle_max_r_inv ND (Nat.max M1 M2) n
                   (natle_max_r_inv Nw2 (Nat.max ND (Nat.max M1 M2)) n
                      (natle_max_r_inv Nw1
                         (Nat.max Nw2 (Nat.max ND (Nat.max M1 M2))) n Hn)))).
  assert (hm2 : NatLe M2 n)
    by exact (natle_max_r_inv M1 M2 n
                (natle_max_r_inv ND (Nat.max M1 M2) n
                   (natle_max_r_inv Nw2 (Nat.max ND (Nat.max M1 M2)) n
                      (natle_max_r_inv Nw1
                         (Nat.max Nw2 (Nat.max ND (Nat.max M1 M2))) n Hn)))).
  assert (Huhp : QeqT (projT1 (real_plus u h) n)
                      (projT1 u n + projT1 h n))
    by exact (real_plus_proj u h n).
  assert (Hlt1 : QltT 0 (1 + (projT1 u n + projT1 h n) * projT1 v n)).
  { apply (abl9_brg_den_pos
             (projT1 (real_plus real_one (real_mult (real_plus u h) v)) n
              - projT1 real_zero n)
             (1 + (projT1 u n + projT1 h n) * projT1 v n)
             eps1 Heps1 (HM1 n hm1)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
    rewrite (qeqT_imp_qeq _ _ Huhp).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
    ring. }
  assert (Hlt2 : QltT 0 (1 + projT1 u n * projT1 v n)).
  { apply (abl9_brg_den_pos
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n) eps2 Heps2 (HM2 n hm2)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
    ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj
             (abl9_brg_w_real (real_plus u h) v H1)
             (real_opp (abl9_brg_w_real u v H2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (abl9_brg_w_real u v H2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw1 n hnw1)).
  rewrite (qeqT_imp_qeq _ _ (HNw2 n hnw2)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_mult h (real_plus real_one (real_mult v v)))
                (real_inv_pos
                   (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                              (real_plus real_one (real_mult u v)))
                   (real_mult_positive
                      (real_plus real_one (real_mult (real_plus u h) v))
                      (real_plus real_one (real_mult u v)) H1 H2)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj h (real_plus real_one (real_mult v v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult v v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj v v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (HND n hnd)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_plus real_one (real_mult (real_plus u h) v))
                (real_plus real_one (real_mult u v)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
  rewrite (qeqT_imp_qeq _ _ Huhp).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  assert (Heng := abl9_brg_wincr_pt (projT1 u n) (projT1 v n) (projT1 h n)
                    Hlt1 Hlt2).
  rewrite (qeqT_imp_qeq _ _ Heng). ring.
Qed.

(* ============================================================ *)
(* (c, kernel form) Cross-multiplied w-increment identity:      *)
(*     (1+(u+h)v)(1+uv) (w(u+h,v)-w(u,v)) == h(1+v^2).          *)
(* ============================================================ *)
Lemma abl9_brg_wincr_real_kernel : forall (u h v : Real)
  (H1 : real_lt real_zero
          (real_plus real_one (real_mult (real_plus u h) v)))
  (H2 : real_lt real_zero (real_plus real_one (real_mult u v))),
  real_eq
    (real_mult
       (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                  (real_plus real_one (real_mult u v)))
       (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                  (real_opp (abl9_brg_w_real u v H2))))
    (real_mult h (real_plus real_one (real_mult v v))).
Proof.
  intros u h v H1 H2.
  pose proof H1 as H1C. destruct H1C as [eps1 [Heps1 [M1 HM1]]].
  pose proof H2 as H2C. destruct H2C as [eps2 [Heps2 [M2 HM2]]].
  destruct (abl9_brg_w_proj (real_plus u h) v H1) as [Nw1 HNw1].
  destruct (abl9_brg_w_proj u v H2) as [Nw2 HNw2].
  apply (abl9_brg_pt_eq _ _
           (Nat.max Nw1 (Nat.max Nw2 (Nat.max M1 M2)))).
  intros n Hn.
  assert (hnw1 : NatLe Nw1 n)
    by exact (natle_max_l_inv Nw1 (Nat.max Nw2 (Nat.max M1 M2)) n Hn).
  assert (hnw2 : NatLe Nw2 n)
    by exact (natle_max_l_inv Nw2 (Nat.max M1 M2) n
                (natle_max_r_inv Nw1 (Nat.max Nw2 (Nat.max M1 M2)) n Hn)).
  assert (hm1 : NatLe M1 n)
    by exact (natle_max_l_inv M1 M2 n
                (natle_max_r_inv Nw2 (Nat.max M1 M2) n
                   (natle_max_r_inv Nw1 (Nat.max Nw2 (Nat.max M1 M2)) n Hn))).
  assert (hm2 : NatLe M2 n)
    by exact (natle_max_r_inv M1 M2 n
                (natle_max_r_inv Nw2 (Nat.max M1 M2) n
                   (natle_max_r_inv Nw1 (Nat.max Nw2 (Nat.max M1 M2)) n Hn))).
  assert (Huhp : QeqT (projT1 (real_plus u h) n)
                      (projT1 u n + projT1 h n))
    by exact (real_plus_proj u h n).
  assert (Hlt1 : QltT 0 (1 + (projT1 u n + projT1 h n) * projT1 v n)).
  { apply (abl9_brg_den_pos
             (projT1 (real_plus real_one (real_mult (real_plus u h) v)) n
              - projT1 real_zero n)
             (1 + (projT1 u n + projT1 h n) * projT1 v n)
             eps1 Heps1 (HM1 n hm1)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
    rewrite (qeqT_imp_qeq _ _ Huhp).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
    ring. }
  assert (Hlt2 : QltT 0 (1 + projT1 u n * projT1 v n)).
  { apply (abl9_brg_den_pos
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n) eps2 Heps2 (HM2 n hm2)).
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_zero_proj n)).
    ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_mult (real_plus real_one
                   (real_mult (real_plus u h) v))
                 (real_plus real_one (real_mult u v)))
                (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                           (real_opp (abl9_brg_w_real u v H2))) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj (real_plus real_one (real_mult (real_plus u h) v))
                (real_plus real_one (real_mult u v)) n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
  rewrite (qeqT_imp_qeq _ _ Huhp).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _
             (real_plus_proj (abl9_brg_w_real (real_plus u h) v H1)
                (real_opp (abl9_brg_w_real u v H2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (abl9_brg_w_real u v H2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw1 n hnw1)).
  rewrite (qeqT_imp_qeq _ _ (HNw2 n hnw2)).
  rewrite (qeqT_imp_qeq _ _ Huhp).
  rewrite (qeqT_imp_qeq _ _
             (real_mult_proj h (real_plus real_one (real_mult v v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult v v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj v v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  assert (Heng := abl9_brg_wincr_kernel_pt (projT1 u n) (projT1 v n)
                    (projT1 h n) Hlt1 Hlt2).
  rewrite (qeqT_imp_qeq _ _ Heng). ring.
Qed.

(* ============================================================ *)
(* (d) Q point bound: |a1|,|b1|,|a2|,|b2| <= 1/4 implies        *)
(*     |(a1-b1) Qinv(1+a2 b2)| <= 1 (arithmetic chain:          *)
(*     |a1-b1| <= 1/2; 1+a2 b2 >= 15/16 > 0 so the inverse is   *)
(*     at most 16/15; the product is at most 8/15 < 1).         *)
(* ============================================================ *)
Lemma abl9_brg_winv_bnd : forall a1 b1 a2 b2 : Q,
  QleT' (Qabs a1) (1 # 4) -> QleT' (Qabs b1) (1 # 4) ->
  QleT' (Qabs a2) (1 # 4) -> QleT' (Qabs b2) (1 # 4) ->
  QleT' (Qabs ((a1 - b1) * Qinv (1 + a2 * b2))) 1.
Proof.
  intros a1 b1 a2 b2 Ha1 Hb1 Ha2 Hb2.
  apply Qle_to_QleT'.
  assert (Hab : Qle (Qabs (a1 - b1)) (1 # 2)).
  { apply (Qle_trans _ (Qabs a1 + Qabs (- b1)) _).
    - apply (Qabs_triangle a1 (- b1)).
    - rewrite Qabs_opp.
      apply (Qle_trans _ ((1 # 4) + (1 # 4)) _).
      + apply Qplus_le_compat.
        * exact (QleT'_to_Qle _ _ Ha1).
        * exact (QleT'_to_Qle _ _ Hb1).
      + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  assert (Hd : Qle (15 # 16) (1 + a2 * b2)).
  { assert (Habnd : Qle (Qabs (a2 * b2)) (1 # 16)).
    { rewrite Qabs_Qmult.
      apply (Qmult_le_compat_nonneg (Qabs a2) (1 # 4) (Qabs b2) (1 # 4)).
      - split.
        + apply Qabs_nonneg.
        + exact (QleT'_to_Qle _ _ Ha2).
      - split.
        + apply Qabs_nonneg.
        + exact (QleT'_to_Qle _ _ Hb2). }
    assert (Hlow : Qle (- (1 # 16)) (a2 * b2)).
    { exact (proj1 (proj1 (Qabs_Qle_condition (a2 * b2) (1 # 16)) Habnd)). }
    apply (Qle_trans _ (1 + - (1 # 16)) _).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply (Qplus_le_compat 1 1 (- (1 # 16)) (a2 * b2)).
      + apply Qle_refl.
      + exact Hlow. }
  assert (Hdpos : Qlt 0 (1 + a2 * b2)).
  { apply (Qlt_le_trans 0 (15 # 16) _).
    - unfold Qlt. simpl. lia.
    - exact Hd. }
  assert (H16 : Qlt 0 (15 # 16)) by (unfold Qlt; simpl; lia).
  assert (Hinv : Qle (Qinv (1 + a2 * b2)) (16 # 15)).
  { destruct (Qle_lt_or_eq (15 # 16) (1 + a2 * b2) Hd) as [Hlt | Heq].
    - apply Qlt_le_weak.
      exact (proj1 (Qinv_lt_contravar (15 # 16) (1 + a2 * b2) H16 Hdpos) Hlt).
    - rewrite (Qeq_sym _ _ Heq). apply Qle_refl. }
  assert (Hshape : Qabs ((a1 - b1) * Qinv (1 + a2 * b2))
                   == Qabs (a1 - b1) * Qinv (1 + a2 * b2)).
  { rewrite Qabs_Qmult. rewrite Qabs_Qinv.
    rewrite (Qabs_pos (1 + a2 * b2) (Qlt_le_weak 0 (1 + a2 * b2) Hdpos)).
    reflexivity. }
  rewrite Hshape.
  apply (Qle_trans _ ((1 # 2) * (16 # 15)) _).
  - apply (Qmult_le_compat_nonneg (Qabs (a1 - b1)) (1 # 2)
             (Qinv (1 + a2 * b2)) (16 # 15)).
    + split; [apply Qabs_nonneg | exact Hab].
    + split.
      * apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hdpos.
      * exact Hinv.
  - apply (Qle_trans _ (8 # 15) _).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    + unfold Qle. simpl. lia.
Qed.

(* ============================================================ *)
(* (d) Global domain certificate: |u|,|v| <= 1/4 pointwise      *)
(*     implies |w(u,v)| <= 1 at every rate n (the early-tail    *)
(*     branch of real_inv_pos reads the inverse at the witness  *)
(*     rate N0, which obeys the same 15/16 bound).              *)
(* ============================================================ *)
Lemma abl9_brg_w_dom : forall (u v : Real)
  (Huv : real_lt real_zero (real_plus real_one (real_mult u v)))
  (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) (1 # 4))
  (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) (1 # 4)),
  forall n : nat, QleT' (Qabs (projT1 (abl9_brg_w_real u v Huv) n)) 1.
Proof.
  intros u v Huv Hu Hv n.
  destruct u as [un Hun]. destruct v as [vn Hvn].
  destruct Huv as [e0 [He0 [N0 HN0]]].
  unfold abl9_brg_w_real.
  cbn [projT1 real_plus real_opp real_mult real_one real_inv_pos].
  destruct (Nat.leb N0 n) eqn:E.
  - apply (abl9_brg_winv_bnd (un n) (vn n) (un n) (vn n)).
    + exact (Hu n).
    + exact (Hv n).
    + exact (Hu n).
    + exact (Hv n).
  - apply (abl9_brg_winv_bnd (un n) (vn n) (un N0) (vn N0)).
    + exact (Hu n).
    + exact (Hv n).
    + exact (Hu N0).
    + exact (Hv N0).
Qed.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per theorem.         *)
(* ============================================================ *)
Print Assumptions abl9_brg_pt_eq.
Print Assumptions abl9_brg_den_pos.
Print Assumptions abl9_brg_wsq_pt.
Print Assumptions abl9_brg_wincr_pt.
Print Assumptions abl9_brg_wsq_kernel_pt.
Print Assumptions abl9_brg_wincr_kernel_pt.
Print Assumptions abl9_brg_w_proj.
Print Assumptions abl9_brg_w_ext.
Print Assumptions abl9_brg_Dsq_pos.
Print Assumptions abl9_brg_wsq_real.
Print Assumptions abl9_brg_wsq_real_kernel.
Print Assumptions abl9_brg_wincr_real.
Print Assumptions abl9_brg_wincr_real_kernel.
Print Assumptions abl9_brg_winv_bnd.
Print Assumptions abl9_brg_w_dom.

(* Extraction spot-check: the conclusion faces carry the        *)
(* witness and the point value, no Prop debris.                 *)
Recursive Extraction abl9_brg_w_real abl9_brg_w_proj abl9_brg_wsq_real
  abl9_brg_wincr_real abl9_brg_w_dom.
