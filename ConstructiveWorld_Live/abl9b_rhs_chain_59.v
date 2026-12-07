(* ========================================================================= *)
(* Module   : abl9b_rhs_chain_59                                             *)
(* Mission. Right-half real-layer closure toolkit for the m -> infinity     *)
(*            three-term eps chain: the 1-Lipschitz clamp carrier           *)
(*            min(max(x,-1),1); a uniform arctan tail selector on the       *)
(*            closed band |u|,|v| <= 1; reciprocal Lipschitz on             *)
(*            [3/4,inf); and the m -> infinity closure skeleton for the     *)
(*            scaled carrier w(k_m x, k_m h), k_m = 1 - 1/m.               *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*            S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs, *)
(*            S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,   *)
(*            S10_KVQuantTrig, S11_TP3B5, abl9b_skeleton_30,                *)
(*            abl_arctan_diff_20, abl_arctan_diff_45, abl9b_rho_chain_53;   *)
(*            Stdlib QArith/Qabs/Qminmax/Bool/Arith/Setoid/Morphisms/Lia.  *)
(* References. b5b_ap_uniform S11:7163; arctan_real_proj S11:938;            *)
(*            b5n_xinv_le S11:12071; b3_qmult_le_l S11:3645;                 *)
(*            QltT/QleT'/QeqT/real_eq S02:150/201/227/513; min/max_proj    *)
(*            S07:7959/7970; clamp_lip 53:342; arg_wd 45:48.              *)
(* Constructivity. Every conclusion face is Set-carried: QltT/QleT'/QeqT    *)
(*            bool-reflection leaves, real_eq/real_lt, sigT certificates    *)
(*            embedding only QltT/QleT' fibers; Prop faces stay in proofs  *)
(*            and hypotheses. The few Prop-typed bridge lemmas lift        *)
(*            QeqT facts to the rewriting face and are the only Qed        *)
(*            closures (pure-Prop bridges); all other faces end Defined.   *)
(*            The Qle-topped Lipschitz convenience face is subsumed by     *)
(*            its QleT' face, and the reciprocal-difference identity       *)
(*            takes QleT' domain certificates instead of disequation       *)
(*            premises. Zero axioms, zero classical logic.                *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" this file.   *)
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
Require Import abl_arctan_diff_20.
Require Import abl9b_skeleton_30.
Require Import abl_arctan_diff_45.
Require Import abl9b_rho_chain_53.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qminmax
               Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia.

(* ============================================================ *)
(* Section 0: Prop-typed bridge helpers. The landed modules      *)
(* state projection facts in the decidable QeqT face; rewriting  *)
(* consumes the constructive == face, so each fact is lifted     *)
(* once here. These are the only Qed closures of this file      *)
(* (pure-Prop bridges); every Set-faced lemma below ends         *)
(* Defined.                                                     *)
(* ============================================================ *)

Lemma abl9b_rhs_qeq_le : forall a b : Q, a == b -> Qle a b.
Proof.
  intros a b Hab.
  apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hab.
Qed.

Lemma abl9b_rhs_qabs_wd : forall x y : Q, x == y -> Qabs x == Qabs y.
Proof. intros x y H. apply qeqT_imp_qeq. apply abl9_Qabs_wd. exact H. Qed.

Lemma abl9b_rhs_arctan_pt_congr : forall (u : Real)
  (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) 1) (n : nat),
  projT1 (cauchy_real_arctan u Hu) n == arctan_partial n (projT1 u n).
Proof. intros u Hu n. apply qeqT_imp_qeq. apply arctan_real_proj. Qed.

(* ============================================================ *)
(* Section 1: scalar positivity pins, QltT face.                 *)
(* ============================================================ *)

Lemma abl9b_rhs_q34_pos : QltT 0 (3#4).
Proof. apply Qlt_to_QltT. unfold Qlt. simpl. lia. Defined.

Lemma abl9b_rhs_q916_pos : QltT 0 (9#16).
Proof. apply Qlt_to_QltT. unfold Qlt. simpl. lia. Defined.

Lemma abl9b_rhs_q169_pos : QltT 0 (16#9).
Proof. apply Qlt_to_QltT. unfold Qlt. simpl. lia. Defined.

(* ============================================================ *)
(* Section 2: the clamp carrier min(max(x,-1),1) and its         *)
(* 1-Lipschitz face.                                            *)
(* ============================================================ *)

Definition abl9b_rhs_clamp1 (a : Real) : Real :=
  real_min (real_max a (real_const (-1))) (real_const 1).

Definition abl9b_rhs_dom1 (a : Real) :
  forall n : nat, QleT' (Qabs (projT1 (abl9b_rhs_clamp1 a) n)) 1 :=
  fun n : nat => abl9b_w_clamp_dom a n.

(* Pointwise disclosure: clamp1 a reads as Qmin (Qmax a_n (-1)) 1. *)
Lemma abl9b_rhs_clamp1_proj : forall (a : Real) (n : nat),
  QeqT (projT1 (abl9b_rhs_clamp1 a) n) (Qmin (Qmax (projT1 a n) (-1)) 1).
Proof.
  intros a n. apply qeq_imp_qeqT.
  unfold abl9b_rhs_clamp1.
  rewrite (qeqT_imp_qeq _ _ (real_min_proj (real_max a (real_const (-1)))
                              (real_const 1) n)).
  rewrite (qeqT_imp_qeq _ _ (real_max_proj a (real_const (-1)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj (-1) n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj 1 n)).
  reflexivity.
Defined.

(* The landed clamp face abl9b_wc is definitionally the clamp carrier *)
(* applied to the weight w, pointwise.                               *)
Lemma abl9b_rhs_wc_clamp1 : forall (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (n : nat),
  QeqT (projT1 (abl9b_wc x h Hd) n)
       (projT1 (abl9b_rhs_clamp1 (abl9b_w x h Hd)) n).
Proof. intros x h Hd n. apply qeq_imp_qeqT. reflexivity. Defined.

(* Set-level 1-Lipschitz face: the landed general-radius core at *)
(* radius c := 1, re-anchored through the projection disclosure.  *)
Lemma abl9b_rhs_clamp1_lip : forall (a b : Real) (n : nat),
  QleT' (Qabs (projT1 (abl9b_rhs_clamp1 a) n - projT1 (abl9b_rhs_clamp1 b) n))
        (Qabs (projT1 a n - projT1 b n)).
Proof.
  intros a b n.
  apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (abl9b_rhs_clamp1_proj a n)).
  rewrite (qeqT_imp_qeq _ _ (abl9b_rhs_clamp1_proj b n)).
  apply QleT'_to_Qle.
  apply (abl9b_q_clamp_lip 1 (projT1 a n) (projT1 b n)).
  apply Qle_to_QleT'. unfold Qle. simpl. lia.
Defined.

(* ============================================================ *)
(* Section 3: arctan tail agreement on the closed band.          *)
(* ============================================================ *)

(* Uniform tail selector: on the band |u|,|v| <= 1 a pointwise    *)
(* distance bound <= d0 from level M on forces pointwise arctan  *)
(* distance < eps; the witness pair (M,d0) is uniform over the    *)
(* whole sequence pair (b5b_ap_uniform re-anchor).                *)
Lemma abl9b_rhs_arctan_contract : forall (eps : Q), QltT 0 eps ->
  sigT (fun M : nat =>
  sigT (fun d0 : Q =>
  sigT (fun Hd0 : QltT 0 d0 =>
  forall (u v : Real)
         (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) 1)
         (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1),
   (forall n : nat, NatLe M n -> QleT' (Qabs (projT1 u n - projT1 v n)) d0) ->
   forall n : nat, NatLe M n ->
   QltT (Qabs (projT1 (cauchy_real_arctan u Hu) n
              - projT1 (cauchy_real_arctan v Hv) n)) eps))).
Proof.
  intros eps Heps.
  destruct (b5b_ap_uniform eps (QltT_to_Qlt 0 eps Heps)) as [M [d0 [Hd0 Hcore]]].
  exists M. exists d0. exists Hd0.
  intros u v Hu Hv Hclose n Hn.
  assert (HAB : projT1 (cauchy_real_arctan u Hu) n
                - projT1 (cauchy_real_arctan v Hv) n
                == arctan_partial n (projT1 u n)
                   - arctan_partial n (projT1 v n)).
  { pose proof (abl9b_rhs_arctan_pt_congr u Hu n) as HA.
    pose proof (abl9b_rhs_arctan_pt_congr v Hv n) as HB.
    rewrite HA. rewrite HB. ring. }
  apply (abl9_QltT_transfer_l
           (Qabs (arctan_partial n (projT1 u n)
                - arctan_partial n (projT1 v n)))
           (Qabs (projT1 (cauchy_real_arctan u Hu) n
                - projT1 (cauchy_real_arctan v Hv) n)) eps).
  - apply abl9b_rhs_qabs_wd. apply Qeq_sym. exact HAB.
  - exact (Hcore n (projT1 u n) (projT1 v n) Hn (Hu n) (Hv n) (Hclose n Hn)).
Defined.

(* Tail transport: once the weight w lies in the 1/3-band, the    *)
(* clamped representative coincides with it, so the clamp-1 face  *)
(* of abl9b_wc carries real_eq to the weight.                     *)
Lemma abl9b_rhs_wc1_w_real_eq : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (abl9b_wc x h Hd) (abl9b_w x h Hd).
Proof.
  intros x h Hx Hh4 Hd e He.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  exists Nw. intros n Hn.
  destruct (HNw n Hn) as [Hb43 Hb13].
  assert (Hid : QeqT (projT1 (abl9b_wc x h Hd) n)
                     (projT1 (abl9b_w x h Hd) n))
    by exact (abl9b_wc_id_pt (abl9b_w x h Hd) n Hb13).
  assert (Hz : projT1 (abl9b_wc x h Hd) n - projT1 (abl9b_w x h Hd) n == 0%Q)
    by (rewrite (qeqT_imp_qeq _ _ Hid); ring).
  apply (abl9_QltT_transfer_l 0%Q
           (Qabs (projT1 (abl9b_wc x h Hd) n
                - projT1 (abl9b_w x h Hd) n)) e).
  - apply Qeq_sym.
    apply (Qeq_trans _ (Qabs 0%Q) _).
    + apply abl9b_rhs_qabs_wd. exact Hz.
    + reflexivity.
  - exact He.
Defined.

(* Pointwise-equal sequences give real_eq arctan carriers         *)
(* (re-export of the landed tail-agreement face for this chain).  *)
Lemma abl9b_rhs_arctan_arg_eq : forall (u v : Real)
  (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) 1)
  (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1)
  (N : nat),
  (forall n : nat, NatLe N n -> QeqT (projT1 u n) (projT1 v n)) ->
  real_eq (cauchy_real_arctan u Hu) (cauchy_real_arctan v Hv).
Proof. intros u v Hu Hv N Hpt. exact (abl9_arctan_arg_wd u v Hu Hv N Hpt). Defined.

(* ============================================================ *)
(* Section 4: reciprocal Lipschitz on [3/4,inf).                 *)
(* ============================================================ *)

(* Lower product bound: 3/4 <= a, 3/4 <= b gives 9/16 <= a*b.     *)
Lemma abl9b_rhs_qmul_3434 : forall a b : Q,
  QleT' (3#4) a -> QleT' (3#4) b -> QleT' (9#16) (a * b).
Proof.
  intros a b Ha Hb.
  assert (Ha' : Qle (3#4) a) by (exact (QleT'_to_Qle _ _ Ha)).
  assert (Hb' : Qle (3#4) b) by (exact (QleT'_to_Qle _ _ Hb)).
  assert (H34 : Qlt 0 (3#4)) by (unfold Qlt; simpl; lia).
  apply Qle_to_QleT'.
  apply (Qle_trans (9#16) ((3#4) * (3#4)) (a * b)).
  - apply abl9b_rhs_qeq_le. reflexivity.
  - apply (Qle_trans ((3#4) * (3#4)) (a * (3#4)) (a * b)).
    + apply (Qmult_le_compat_r (3#4) a (3#4)).
      * exact Ha'.
      * unfold Qle. simpl. lia.
    + apply QleT'_to_Qle.
      apply (b3_qmult_le_l (3#4) b a).
      * apply Qlt_le_weak.
        apply (Qlt_le_trans 0 (3#4) a); [exact H34 | exact Ha'].
      * exact Hb'.
Defined.

(* Difference identity: on the 3/4-domain, inv a - inv b equals   *)
(* (b - a) * inv(a*b) as a QeqT face; the domain certificates     *)
(* replace the disequation premises constructively.               *)
Lemma abl9b_rhs_qinv_diff : forall a b : Q,
  QleT' (3#4) a -> QleT' (3#4) b ->
  QeqT (Qinv a - Qinv b) ((b - a) * Qinv (a * b)).
Proof.
  intros a b Ha Hb.
  assert (Ha' : Qle (3#4) a) by (exact (QleT'_to_Qle _ _ Ha)).
  assert (Hb' : Qle (3#4) b) by (exact (QleT'_to_Qle _ _ Hb)).
  assert (H34 : Qlt 0 (3#4)) by (unfold Qlt; simpl; lia).
  assert (Hapos : Qlt 0 a)
    by (apply (Qlt_le_trans 0 (3#4) a); [exact H34 | exact Ha']).
  assert (Hbpos : Qlt 0 b)
    by (apply (Qlt_le_trans 0 (3#4) b); [exact H34 | exact Hb']).
  assert (Hnza : ~ (a == 0)).
  { intro Hz. exact (Qlt_not_eq 0 a Hapos (Qeq_sym a 0 Hz)). }
  assert (Hnzb : ~ (b == 0)).
  { intro Hz. exact (Qlt_not_eq 0 b Hbpos (Qeq_sym b 0 Hz)). }
  assert (Hzab : ~ (a * b == 0)).
  { intro Hz. destruct (Qmult_integral a b Hz) as [Hc | Hc].
    - exact (Hnza Hc).
    - exact (Hnzb Hc). }
  assert (Haba : Qinv a * a == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r. exact Hnza. }
  assert (Habb : Qinv b * b == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r. exact Hnzb. }
  assert (Hm : a * b * Qinv (a * b) == 1) by (apply Qmult_inv_r; exact Hzab).
  apply qeq_imp_qeqT.
  assert (Hs : (Qinv a - Qinv b) * (a * b) == b - a).
  { assert (Hfac : (Qinv a - Qinv b) * (a * b)
                   == (Qinv a * a) * b - (Qinv b * b) * a) by ring.
    rewrite Hfac, Haba, Habb. ring. }
  apply (Qeq_trans _ ((Qinv a - Qinv b) * (a * b) * Qinv (a * b))).
  - assert (Hassoc : (Qinv a - Qinv b) * (a * b) * Qinv (a * b)
                     == (Qinv a - Qinv b) * ((a * b) * Qinv (a * b))) by ring.
    rewrite Hassoc, Hm. ring.
  - rewrite Hs. reflexivity.
Defined.

(* Main face: |inv a - inv b| <= (16/9)|a - b| on [3/4,inf).      *)
Lemma abl9b_rhs_qinv_lip : forall a b : Q,
  QleT' (3#4) a -> QleT' (3#4) b ->
  QleT' (Qabs (Qinv a - Qinv b)) ((16#9) * Qabs (a - b)).
Proof.
  intros a b Ha Hb.
  assert (Ha' : Qle (3#4) a) by (exact (QleT'_to_Qle _ _ Ha)).
  assert (Hb' : Qle (3#4) b) by (exact (QleT'_to_Qle _ _ Hb)).
  assert (H34 : Qlt 0 (3#4)) by (unfold Qlt; simpl; lia).
  assert (Hapos : Qlt 0 a)
    by (apply (Qlt_le_trans 0 (3#4) a); [exact H34 | exact Ha']).
  assert (Hbpos : Qlt 0 b)
    by (apply (Qlt_le_trans 0 (3#4) b); [exact H34 | exact Hb']).
  assert (Habpos : Qlt 0 (a * b)) by (apply (Qmult_lt_0_compat a b); assumption).
  assert (Habge : QleT' (9#16) (a * b))
    by exact (abl9b_rhs_qmul_3434 a b Ha Hb).
  assert (Hinvle : Qle (Qinv (a * b)) (16#9)).
  { assert (Ht1 : QleT' (1 * Qinv (a * b)) (Qinv (9#16))).
    { apply (b5n_xinv_le 1 (a * b) (9#16)).
      - exact Habpos.
      - exact (QltT_to_Qlt 0 (9#16) abl9b_rhs_q916_pos).
      - apply (Qle_trans (1 * (9#16)) (9#16) (a * b)).
        + apply abl9b_rhs_qeq_le. ring.
        + exact (QleT'_to_Qle _ _ Habge). }
    apply (Qle_trans (Qinv (a * b)) (1 * Qinv (a * b)) (16#9)).
    - apply abl9b_rhs_qeq_le. ring.
    - apply (Qle_trans (1 * Qinv (a * b)) (Qinv (9#16)) (16#9)).
      + exact (QleT'_to_Qle _ _ Ht1).
      + apply abl9b_rhs_qeq_le. reflexivity. }
  assert (Hinvpos : Qabs (Qinv (a * b)) == Qinv (a * b)).
  { apply Qabs_pos. apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Habpos. }
  assert (Habsdiff : Qabs (b - a) == Qabs (a - b))
    by (apply qeqT_imp_qeq; apply abl9b_q_abs_minus).
  apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (abl9b_rhs_qinv_diff a b Ha Hb)).
  rewrite Qabs_Qmult. rewrite Hinvpos. rewrite Habsdiff.
  assert (Hsw : (16#9) * Qabs (a - b) == Qabs (a - b) * (16#9)) by ring.
  rewrite Hsw.
  rewrite (Qmult_comm (Qabs (a - b)) (Qinv (a * b))).
  rewrite (Qmult_comm (Qabs (a - b)) (16#9)).
  apply (Qmult_le_compat_r (Qinv (a * b)) (16#9) (Qabs (a - b))).
  - exact Hinvle.
  - apply Qabs_nonneg.
Defined.

(* ============================================================ *)
(* Section 5: the m -> infinity closure skeleton and its         *)
(* scaled-carrier instance.                                     *)
(* ============================================================ *)

(* Abstract skeleton: a band family u_m converging pointwise in   *)
(* the tail to v returns (M1,M2) with pointwise arctan distance   *)
(* < eps once m >= M1, n >= M2 (uniform-continuity selector +     *)
(* convergence certificate).                                      *)
Lemma abl9b_rhs_arctan_uniform_close :
  forall (u : nat -> Real) (v : Real)
    (Hu : forall (m n : nat), QleT' (Qabs (projT1 (u m) n)) 1)
    (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1)
    (Hconv : forall d : Q, QltT 0 d ->
      sigT (fun M : nat => sigT (fun Nv : nat =>
        forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
        QleT' (Qabs (projT1 (u m) n - projT1 v n)) d))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, NatLe M1 m -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (cauchy_real_arctan (u m) (Hu m)) n
                - projT1 (cauchy_real_arctan v Hv) n)) eps)).
Proof.
  intros u v Hu Hv Hconv eps Heps.
  destruct (b5b_ap_uniform eps (QltT_to_Qlt 0 eps Heps)) as [M2 [d0 [Hd0 Hcore]]].
  destruct (Hconv d0 Hd0) as [M1 [Nv HM1]].
  exists M1. exists (Nat.max M2 Nv).
  intros m Hm n Hn.
  assert (Hn2 : NatLe M2 n)
    by (apply NatLe_lift; apply Nat.le_trans with (Nat.max M2 Nv);
        [apply Nat.le_max_l | exact (NatLe_drop _ _ Hn)]).
  assert (Hnv : NatLe Nv n)
    by (apply NatLe_lift; apply Nat.le_trans with (Nat.max M2 Nv);
        [apply Nat.le_max_r | exact (NatLe_drop _ _ Hn)]).
  assert (HAB : projT1 (cauchy_real_arctan (u m) (Hu m)) n
                - projT1 (cauchy_real_arctan v Hv) n
                == arctan_partial n (projT1 (u m) n)
                   - arctan_partial n (projT1 v n)).
  { pose proof (abl9b_rhs_arctan_pt_congr (u m) (Hu m) n) as HA.
    pose proof (abl9b_rhs_arctan_pt_congr v Hv n) as HB.
    rewrite HA. rewrite HB. ring. }
  apply (abl9_QltT_transfer_l
           (Qabs (arctan_partial n (projT1 (u m) n)
                - arctan_partial n (projT1 v n)))
           (Qabs (projT1 (cauchy_real_arctan (u m) (Hu m)) n
                - projT1 (cauchy_real_arctan v Hv) n)) eps).
  - apply abl9b_rhs_qabs_wd. apply Qeq_sym. exact HAB.
  - exact (Hcore n (projT1 (u m) n) (projT1 v n) Hn2 (Hu m n) (Hv n)
                 (HM1 m Hm n Hnv)).
Defined.

(* Clamp instance: the band convergence certificate transports    *)
(* through the 1-Lipschitz clamp face, then the skeleton closes.  *)
Lemma abl9b_rhs_close :
  forall (w : nat -> Real) (w0 : Real)
    (Hconv : forall d : Q, QltT 0 d ->
      sigT (fun M : nat => sigT (fun Nv : nat =>
        forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
        QleT' (Qabs (projT1 (w m) n - projT1 w0 n)) d))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, NatLe M1 m -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (cauchy_real_arctan (abl9b_rhs_clamp1 (w m))
                          (abl9b_rhs_dom1 (w m))) n
                - projT1 (cauchy_real_arctan (abl9b_rhs_clamp1 w0)
                          (abl9b_rhs_dom1 w0)) n)) eps)).
Proof.
  intros w w0 Hconv eps Heps.
  assert (Hcl : forall d : Q, QltT 0 d ->
    sigT (fun M : nat => sigT (fun Nv : nat =>
      forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
      QleT' (Qabs (projT1 (abl9b_rhs_clamp1 (w m)) n
                  - projT1 (abl9b_rhs_clamp1 w0) n)) d))).
  { intros d Hd. destruct (Hconv d Hd) as [M1 [Nv HM1]].
    exists M1. exists Nv. intros m Hm n Hn.
    apply (qleT'_trans
             (Qabs (projT1 (abl9b_rhs_clamp1 (w m)) n
                    - projT1 (abl9b_rhs_clamp1 w0) n))
             (Qabs (projT1 (w m) n - projT1 w0 n)) d).
    - exact (abl9b_rhs_clamp1_lip (w m) w0 n).
    - exact (HM1 m Hm n Hn). }
  exact (abl9b_rhs_arctan_uniform_close
           (fun m : nat => abl9b_rhs_clamp1 (w m))
           (abl9b_rhs_clamp1 w0)
           (fun m n => abl9b_rhs_dom1 (w m) n)
           (fun n => abl9b_rhs_dom1 w0 n)
           Hcl eps Heps).
Defined.

(* Scaled RHS family: the m-th member lives on the scaled pair    *)
(* (k_m x, k_m h) with the landed scaled denominator certificate. *)
Definition abl9b_rhs_ws (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1) : Real :=
  abl9b_w (abl9b_xsc m x) (abl9b_hsc m h) (abl9b_sca_Hd m x h Hx Hxh).

Definition abl9b_rhs_val (w : Real) : Real :=
  cauchy_real_arctan (abl9b_rhs_clamp1 w) (abl9b_rhs_dom1 w).

Definition abl9b_rhs0 (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))) : Real :=
  abl9b_rhs_val (abl9b_w x h Hd).

Definition abl9b_rhs_sc (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1) : Real :=
  abl9b_rhs_val (abl9b_rhs_ws m x h Hx Hxh).

(* Scaled instance closure: given the tail certificate of the      *)
(* scaled family against the unscaled weight, the arctan values    *)
(* close pointwise in the (M1,M2) tail.                            *)
Lemma abl9b_rhs_sc_close : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
  (Hconv : forall d : Q, QltT 0 d ->
    sigT (fun M : nat => sigT (fun Nv : nat =>
      forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
      QleT' (Qabs (projT1 (abl9b_rhs_ws m x h Hx Hxh) n
                  - projT1 (abl9b_w x h Hd) n)) d))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, NatLe M1 m -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (abl9b_rhs_sc m x h Hx Hxh) n
                - projT1 (abl9b_rhs0 x h Hd) n)) eps)).
Proof.
  intros x h Hx Hxh Hd Hconv eps Heps.
  exact (abl9b_rhs_close (fun m : nat => abl9b_rhs_ws m x h Hx Hxh)
                         (abl9b_w x h Hd) Hconv eps Heps).
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per lemma.            *)
(* ============================================================ *)

Print Assumptions abl9b_rhs_qeq_le.
Print Assumptions abl9b_rhs_qabs_wd.
Print Assumptions abl9b_rhs_arctan_pt_congr.
Print Assumptions abl9b_rhs_q34_pos.
Print Assumptions abl9b_rhs_q916_pos.
Print Assumptions abl9b_rhs_q169_pos.
Print Assumptions abl9b_rhs_clamp1_proj.
Print Assumptions abl9b_rhs_wc_clamp1.
Print Assumptions abl9b_rhs_clamp1_lip.
Print Assumptions abl9b_rhs_arctan_contract.
Print Assumptions abl9b_rhs_wc1_w_real_eq.
Print Assumptions abl9b_rhs_arctan_arg_eq.
Print Assumptions abl9b_rhs_qmul_3434.
Print Assumptions abl9b_rhs_qinv_diff.
Print Assumptions abl9b_rhs_qinv_lip.
Print Assumptions abl9b_rhs_arctan_uniform_close.
Print Assumptions abl9b_rhs_close.
Print Assumptions abl9b_rhs_sc_close.
